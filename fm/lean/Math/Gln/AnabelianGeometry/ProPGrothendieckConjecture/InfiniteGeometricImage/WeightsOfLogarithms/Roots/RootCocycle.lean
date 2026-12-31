import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.SurjectivitySpecialization

noncomputable section
namespace ProPGrothendieck.SO.F
open Module MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Filter Topology
open scoped MvPowerSeries.WithPiTopology
theorem iterated_operator_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (a : R) {f : M → M} (h : ∀ v, f (a • v) = a • f v) (l : List R) (v) : trF f l (a • v) = a • trF f l v :=
  (tr_lin (a • LinearMap.id) (fun v => (h v).symm) l v).symm
variable {p h : ℕ} [Fact p.Prime] {U Γ I : Type} [Group U] [TopologicalSpace U] [Group Γ] [TopologicalSpace Γ] [MulDistribMulAction Γ U] [ContinuousSMul Γ U] [Fintype I] {ψ : U →* MvPowerSeries I ℤ_[p]} {z : I → U}
omit [TopologicalSpace U] [Fintype I] in
theorem continuous_ringHom_ext_of_eq_on_generators (hz : ∀ i, ψ (z i) = 1 + X i) {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] {e e' : MvPowerSeries I ℤ_[p] →+* R} (c : Continuous e) (c' : Continuous e') (h : ∀ i, e (ψ (z i)) = e' (ψ (z i))) : e = e' :=
  continuous_eval_mvPowerSeries_ext c c' fun i => by simpa [hz] using h i
theorem tr_act (cψ : Continuous ψ) (hz : ∀ i, ψ (z i) = 1 + X i) {B : Subgroup U} (b : B ≤ ψ.ker) (b' : ∀ g : Γ, ∀ y ∈ B, g • y ∈ B) (dn : ∀ H : Subgroup U, IsClosed (H : Set U) → B ≤ H → (∀ i, z i ∈ H) → ∀ y, y ∈ H) :
    ∃ _ : MulSemiringAction Γ (MvPowerSeries I ℤ_[p]), ContinuousSMul Γ (MvPowerSeries I ℤ_[p]) ∧ ∀ (g : Γ) y, g • ψ y = ψ (g • y) := by
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have c0 := dn ((constantCoeff.toMonoidHom.comp ψ).eqLocus 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp cψ) continuous_const) (fun y m => show constantCoeff (ψ y) = 1 by rw [b m, map_one]) fun i =>
    show constantCoeff (ψ _) = 1 by simp [hz]
  choose σ c e using fun g : Γ => exists_continuous_eval_mvPowerSeries (fun i => ψ (g • z i) - 1) fun i => by rw [map_sub, show constantCoeff (ψ _) = 1 from c0 _, map_one, sub_self]
  have s (g : Γ) : ∀ y, σ g (ψ y) = ψ (g • y) := dn (((σ g).toMonoidHom.comp ψ).eqLocus (ψ.comp (MulDistribMulAction.toMonoidHom U g))) (isClosed_eq ((c g).comp cψ) (cψ.comp (continuous_const_smul g)))
    (fun y m => show σ g (ψ y) = ψ (g • y) by rw [b m, b (b' g y m), map_one]) fun i => show σ g (ψ _) = ψ (g • z i) by simp [hz, e]
  refine ⟨{ smul g f := σ g f
            one_smul := DFunLike.congr_fun (continuous_ringHom_ext_of_eq_on_generators hz (c 1) (e' := .id _) continuous_id fun i => by simp [s])
            mul_smul g g' := DFunLike.congr_fun (continuous_ringHom_ext_of_eq_on_generators hz (c _) (e' := (σ g).comp (σ g')) ((c g).comp (c g')) fun i => by simp [s, mul_smul])
            smul_zero g := map_zero (σ g), smul_add g := map_add (σ g), smul_one g := map_one (σ g), smul_mul g := map_mul (σ g) }, @ContinuousSMul.mk _ _ (_) _ _ ?_, s⟩
  let T := {ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p] // Continuous ev ∧ ∃ n : ℕ, ∀ i, (1 + ev (X i)) ^ p ^ n = 1}
  refine ((continuous_pi fun ev : T => ev.2.1).isClosedEmbedding fun a a' o => sub_eq_zero.1 (mvPowerSeries_eq_zero_of_torsion_points fun ev u v => by rw [map_sub]; exact sub_eq_zero.2 (congrFun o ⟨ev, u, v⟩))).isInducing.continuous_iff.2
    (continuous_pi fun ⟨ev, k, n, t⟩ => continuous_iff_continuousAt.2 fun ⟨g, f⟩ => ((k.comp (c g)).comp continuous_snd).continuousAt.congr ?_)
  have r := dn (((powMonoidHom (p ^ n)).comp (ev.toMonoidHom.comp ψ)).eqLocus 1) (isClosed_eq ((k.comp cψ).pow _) continuous_const) (fun y m => show ev (ψ y) ^ _ = 1 by rw [b m, map_one, one_pow]) fun i =>
    show ev (ψ _) ^ _ = 1 by simp [hz, t]
  have fi : {a : ℂ_[p] | a ^ p ^ n = 1}.Finite := (Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).finite_toSet.subset fun a => (Polynomial.mem_nthRoots (NeZero.pos _)).2
  filter_upwards [eventually_all.2 fun i => (((k.comp cψ).comp (continuous_fst.smul (continuous_const (y := z i)))).tendsto (g, f)).eventually_mem ((fi.sdiff (t := {ev (ψ (g • z i))})).isClosed.isOpen_compl.mem_nhds fun o => o.2 rfl)] with a o
  exact DFunLike.congr_fun (continuous_ringHom_ext_of_eq_on_generators hz (e := ev.comp (σ g)) (e' := ev.comp (σ a.1)) (k.comp (c g)) (k.comp (c _)) fun i => by
    rw [RingHom.comp_apply, RingHom.comp_apply, s, s]; exact by_contra fun q => o i ⟨r _, Ne.symm q⟩) a.2
variable (ψ) in
def trV : Submodule (FractionRing (MvPowerSeries I ℤ_[p])) (U → FractionRing (MvPowerSeries I ℤ_[p])) where
  carrier := {v | ∃ b ≠ 0, ∃ c ∈ ContinuousTwistedCocycles ψ, ∀ y, algebraMap _ _ (c y) = algebraMap (MvPowerSeries I ℤ_[p]) _ b * v y}
  zero_mem' := ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨b, b0, c, m, e⟩ ⟨b', b1, c', m', e'⟩ => ⟨_, mul_ne_zero b0 b1, b' • c + b • c', add_mem (Submodule.smul_mem _ _ m) (Submodule.smul_mem _ _ m'), fun y => by simp [e, e']; ring⟩
  smul_mem' f v := fun ⟨b, b0, c, m, e⟩ => by
    obtain ⟨x, y, y0, rfl⟩ := IsFractionRing.div_surjective (MvPowerSeries I ℤ_[p]) f
    have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing (MvPowerSeries I ℤ_[p])) y0
    exact ⟨_, mul_ne_zero b0 (nonZeroDivisors.ne_zero y0), x • c, Submodule.smul_mem _ _ m, fun y => by simp [e]; field_simp⟩
variable [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U] [IsTopologicalGroup Γ] [MulSemiringAction Γ (MvPowerSeries I ℤ_[p])] [ContinuousSMul Γ (MvPowerSeries I ℤ_[p])]
theorem tr_root {x : Fin h ⊕ Fin h → U} (pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p U) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (cψ : Continuous ψ) (hz : ∀ i, ψ (z i) = 1 + X i) (eq : ∀ (g : Γ) y, g • ψ y = ψ (g • y)) {j} (n : symplecticRow (fun i => ψ (x i) - 1) j ≠ 0)
    {D : Subgroup Γ} [D.Normal] (tv : ∀ d ∈ D, ∀ y, ψ (d • y) = ψ y) {S : Set Γ} (sD : S ⊆ D) (cl : ∀ K : Subgroup Γ, IsClosed (K : Set Γ) → S ⊆ K → D ≤ K)
    (nl : ∀ c ∈ ⁅D, D⁆, ∀ ev : _ →+* ℂ_[p], Continuous ev → ∀ a ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp ψ), ∃ n, (fun d => d ∘ (c⁻¹ • ·) - d)^[n] a = 0)
    (R : Γ → ∀ r, (Fin r → U) → Prop) (hR : ∀ e r t, R e r t → ∀ ev : _ →+* ℂ_[p], Continuous ev → ev.toMonoidHom.comp ψ ≠ 1 → ∀ A a, IsActionOnCohomology (ev.toMonoidHom.comp ψ) (e⁻¹ • ·) A → LinearMap.det (a • 1 - A) = ∏ i, (a - ev (ψ (t i))))
    (sp : ∀ e ∈ S, ∃ r t, R e r t) {k} (m : k ∈ D) {r t} (rk : R k r t) (i) : ∃ (K : Subgroup Γ) (u : Γ → MvPowerSeries I ℤ_[p]) (d : ℕ), IsOpen (K : Set Γ) ∧ d ≠ 0 ∧ k ∈ K ∧ ContinuousOn u K ∧ u k = ψ (t i) ^ d ∧
      ∀ g ∈ K, IsUnit (u g) ∧ (∀ g' ∈ K, u (g * g') = u g * g • u g') ∧ ∀ q, (∀ y, g⁻¹ • y = q * y * q⁻¹) → u g = ψ q ^ d := by
  let Λ := MvPowerSeries I ℤ_[p]
  let F := FractionRing Λ
  let ι := algebraMap Λ F
  have ij : Function.Injective ι := IsFractionRing.injective _ _
  have : CompactSpace Λ := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : UniqueFactorizationMonoid Λ := completeDVRSeries_holds _ I
  have : CharZero Λ := ((C : ℤ_[p] →+* Λ).charZero_iff C_injective).1 inferInstance
  have : CharZero F := (ι.charZero_iff ij).1 inferInstance
  let _ := IsFractionRing.mulSemiringAction Γ Λ F
  have al (g : Γ) (a : Λ) : ι (g • a) = g • ι a := algebraMap.coe_smul' g a F
  have zc (g : Γ) c (o : c ∈ ContinuousTwistedCocycles ψ) : (fun y => g • c (g⁻¹ • y)) ∈ ContinuousTwistedCocycles ψ := mem_Zc_iff_continuous_cocycle.2 ⟨((mem_Zc_iff_continuous_cocycle.1 o).1.comp (continuous_const_smul _)).const_smul g, fun u v => by rw [smul_mul', (mem_Zc_iff_continuous_cocycle.1 o).2, smul_add, smul_mul', eq, smul_inv_smul]⟩
  let _ : DistribMulAction Γ (trV ψ) :=
    { smul g v := ⟨fun y => g • v.1 (g⁻¹ • y), let ⟨b, b0, c, o, e⟩ := v.2; ⟨g • b, (smul_ne_zero_iff_ne g).2 b0, _, zc g c o, fun y => by rw [al, al, e, smul_mul']⟩⟩
      one_smul v := Subtype.ext (funext fun y => show (1 : Γ) • v.1 ((1 : Γ)⁻¹ • y) = _ by simp)
      mul_smul g g' v := Subtype.ext (funext fun y => show (g * g') • v.1 ((g * g')⁻¹ • y) = g • g' • v.1 (g'⁻¹ • g⁻¹ • y) by simp [mul_smul])
      smul_zero g := Subtype.ext (funext fun _ => smul_zero g)
      smul_add g _ _ := Subtype.ext (funext fun _ => smul_add g _ _) }
  have ap (g : Γ) (v : trV ψ) y : (g • v).1 y = g • v.1 (g⁻¹ • y) := rfl
  have : SMulDistribClass Γ F (trV ψ) := ⟨fun g _ _ => Subtype.ext (funext fun _ => smul_mul' g _ _)⟩
  have : FiniteDimensional F (trV ψ) := .of_injective (LinearMap.funLeft F F x ∘ₗ (trV ψ).subtype) ((injective_iff_map_eq_zero _).2 fun ⟨v, b, b0, c, o, e⟩ q => Subtype.ext (funext fun y => by
    have := e y
    rw [tr_z pp sf o fun i => ij ((e _).trans (by rw [show v (x i) = 0 from congrFun q i, mul_zero, map_zero]))] at this
    exact (mul_eq_zero.1 (this.symm.trans (map_zero _))).resolve_left ((map_ne_zero_iff _ ij).2 b0)))
  have t1 (g : Γ) (o : ∀ y, ψ (g • y) = ψ y) : ∀ a : Λ, g • a = a := DFunLike.congr_fun (continuous_ringHom_ext_of_eq_on_generators hz (e := MulSemiringAction.toRingHom Γ Λ g) (e' := .id _) (continuous_const_smul g) continuous_id fun i => (eq g _).trans (o _))
  have t2 (g : Γ) (o : ∀ y, ψ (g • y) = ψ y) (f : F) : g • f = f := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective Λ f
    rw [smul_div₀', ← al, ← al, t1 g o, t1 g o]
  have n1 (ev : Λ →+* ℂ_[p]) (o : ev (symplecticRow (fun i => ψ (x i) - 1) j) ≠ 0) : ev.toMonoidHom.comp ψ ≠ 1 := fun q => o (by
    have : ∀ y, ev (ψ y) = 1 := DFunLike.congr_fun q
    cases j <;> simp [symplecticRow, this])
  have tf g (o : g ∈ D) (l : List Λ) (H : ∀ ev : Λ →+* ℂ_[p], Continuous ev → ev.toMonoidHom.comp ψ ≠ 1 → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp ψ), trF (· ∘ (g⁻¹ • ·)) (l.map ev) c = 0) (v : trV ψ) : trF (g • ·) (l.map ι) v = 0 := by
    obtain ⟨b, b0, c, w, e⟩ := v.2
    have a := tr_lin (trV ψ).subtype (f := (g • ·)) (g := (· ∘ (g⁻¹ • ·))) (fun v => funext fun y => t2 g (tv g o) _) (l.map ι) (ι b • v)
    rw [show (trV ψ).subtype (ι b • v) = ι ∘ c from funext fun y => (e y).symm, ← tr_map, show trF (· ∘ (g⁻¹ • ·)) l c = 0 from funext fun y => (mul_eq_zero.1 (mvPowerSeries_eq_zero_of_torsion_points fun ev k _ => by
      rw [map_mul]; exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun q => (congrFun (tr_map ev _ l c) y).trans (congrFun (H ev k (n1 ev q) _ (eval_comp_mem_cocycles₂ w k)) y)))).resolve_right n,
      iterated_operator_smul (ι b) (f := (g • ·)) fun v => by rw [smul_distrib_smul g, t2 g (tv g o)]] at a
    exact (smul_eq_zero.1 (Subtype.ext (a.trans (funext fun _ => map_zero ι)) : ι b • trF (g • ·) (l.map ι) v = 0)).resolve_left ((map_ne_zero_iff _ ij).2 b0)
  have κ (g : Γ) (o : g ∈ D) (ev : Λ →+* ℂ_[p]) y : ev.toMonoidHom.comp ψ (g⁻¹ • y) = ev.toMonoidHom.comp ψ y := congrArg ev (tv _ (inv_mem o) y)
  let b : trV ψ := ⟨fun y => ι (ψ y - 1), 1, one_ne_zero, _, character_sub_one_mem_Zc cψ, fun _ => by rw [map_one]; exact (one_mul _).symm⟩
  obtain ⟨K, u, d, k1, k2, k3, k4, k5, k6⟩ := tr_main (Λ := Λ) (ev := fun y => LinearMap.proj y ∘ₗ (trV ψ).subtype) ⟨al, fun v o => Function.ne_iff.1 fun q => o (Subtype.ext q), fun _ _ _ => rfl,
      fun v => let ⟨b, b0, c, o, e⟩ := v.2; ⟨b, b0, c, (mem_Zc_iff_continuous_cocycle.1 o).1, e⟩⟩ (fun d o => t1 d (tv d o)) sD cl (fun c o => ⟨h + h, fun v => by
        have o' := Subgroup.commutator_le_left D D o
        simpa using tf c o' (.replicate (h + h) 1) (fun ev k _ => by simpa using tr_nil pp sf (continuous_const_smul _) (smul_mul' _) (κ c o' ev) (nl c o ev k)) v⟩)
    (fun e o => let ⟨r, t, q⟩ := sp e o; ⟨_, tf e (sD o) (1 :: .ofFn fun i => ψ (t i)) fun ev k w => by
      simpa [List.map_ofFn, Function.comp_def] using (tr_spl pp sf (continuous_const_smul _) (smul_mul' _) (κ e (sD o) ev) (hR e r t q ev k w)).1⟩) m (ψ (t i)) (b := b)
    (fun g => Subtype.ext (funext fun y => by rw [ap, ← al, smul_sub, eq, smul_inv_smul, smul_one])) (by
      by_contra! q
      obtain ⟨ev, k, w, a⟩ := exists_point_surjective_of_generic_surjective pp sf cψ n (κ := (k⁻¹ • ·)) (τ := ψ (t i)) fun c o => by
        obtain ⟨⟨w, b, b0, a, a1, e⟩, q⟩ := q ⟨ι ∘ c, 1, one_ne_zero, c, o, fun _ => by rw [map_one]; exact (one_mul _).symm⟩
        obtain ⟨β, q⟩ := Submodule.mem_span_singleton.1 q
        obtain ⟨β, γ, γ0, rfl⟩ := IsFractionRing.div_surjective Λ β
        have g1 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := F) γ0
        refine ⟨_, mul_ne_zero b0 (nonZeroDivisors.ne_zero γ0), γ • a, Submodule.smul_mem _ _ a1, b * β, fun y => ij ?_⟩
        have : ι β / ι γ * ι (ψ y - 1) = ι (c y) - (k • w (k⁻¹ • y) - ι (ψ (t i)) * w y) := congrFun (congrArg Subtype.val q) y
        rw [t2 k (tv k m), div_mul_eq_mul_div, div_eq_iff g1] at this
        replace e : ∀ y, ι (a y) = ι b * w y := e
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_add, map_sub, map_one, e] at this ⊢
        linear_combination -ι b * this
      exact (tr_spl pp sf (continuous_const_smul _) (smul_mul' _) (κ _ m ev) (hR _ r t rk ev k (n1 ev w))).2 i a)
  refine ⟨K, u, d, k1, k2, k3, k4, k5, fun g o => ⟨(k6 g o).1, (k6 g o).2.1, fun q e => ?_⟩⟩
  have f y : ψ (g • y) = ψ y := by conv_rhs => rw [← inv_smul_smul g y, e, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  refine (k6 g o).2.2 _ (t1 g f) (fun ⟨v, a, a0, c, w, s⟩ => Submodule.mem_span_singleton.2 ⟨-v q, Subtype.ext (funext fun y => mul_left_cancel₀ ((map_ne_zero_iff _ ij).2 a0) ?_)⟩) ((Group.isUnit q).map ψ).ne_zero
  change _ * (-v q * ι (ψ y - 1)) = _ * (g • v (g⁻¹ • y) - ι (ψ q) * v y)
  have : ψ q * ψ q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [t2 g f, e, mul_sub, ← s, mul_left_comm _ (ι (ψ q)), ← s, neg_mul, mul_neg, ← mul_assoc, ← s, (mem_Zc_iff_continuous_cocycle.1 w).2, (mem_Zc_iff_continuous_cocycle.1 w).2, twistedCocycle_inv (mem_Zc_iff_continuous_cocycle.1 w).2, ← map_mul, ← map_mul, ← map_neg, ← map_sub, map_mul]
  congr 1
  linear_combination ψ y * c q * this
end ProPGrothendieck.SO.F
