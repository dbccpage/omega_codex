import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {Q I : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U : OpenSubgroup Q} (x : I → U.toSubgroup) (n : I → ℕ)
theorem lt_le : Kx x n ≤ U.toSubgroup := Subgroup.topologicalClosure_minimal _ (Subgroup.map_subtype_le _) U.isClosed
theorem lt_cl : IsClosed (Kx x n : Set Q) := Subgroup.isClosed_topologicalClosure _
theorem conj_mem_normal_closure_powers {u k : Q} (hu : u ∈ U) (hk : k ∈ Kx x n) : u * k * u⁻¹ ∈ Kx x n := by
  refine map_mem_closure (f := fun k => u * k * u⁻¹) (by fun_prop) hk ?_
  rintro _ ⟨y, m, rfl⟩
  exact ⟨_, Subgroup.normalClosure_normal.conj_mem y m ⟨u, hu⟩, rfl⟩
theorem normal_subgroupOf_closure_powers : ((Kx x n).subgroupOf U.toSubgroup).Normal := ⟨fun _ m u => conj_mem_normal_closure_powers x n u.2 m⟩
end
theorem mem_fixedField_iff_forall_action {k F G : Type} [Field k] [Field F] [Algebra k F] [Group G] [TopologicalSpace G] {af : G →* RingAut F} (h : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Lin k af) (V : Subgroup G) (z : F) : z ∈ fx k af V ↔ ∀ d ∈ V, af d z = z :=
  ⟨fun m d o => adjoin_induction k (p := fun z _ => af d z = z) (s := {z | ∀ d ∈ V, af d z = z}) (fun _ a => a d o) (h.1 d) (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a]) (fun _ _ _ _ a b => by rw [map_mul, a, b]) m,
    fun m => subset_adjoin _ _ m⟩
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
theorem lt_pro (I : Subgroup Y.Q) (V : Subgroup I) (o : IsOpen (V : Set I)) : ∃ e, V.index = p ^ e := by
  obtain ⟨W, w, e⟩ := isOpen_induced_iff.1 o
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w (show (1 : Y.Q) ∈ W from (e.ge V.one_mem :))
  obtain ⟨a, ha⟩ := Y.pro M.toOpenSubgroup
  have : V.index ∣ p ^ a := (Subgroup.index_dvd_of_le (H := M.toSubgroup.subgroupOf I) fun d m => e.le (hM m)).trans (ha ▸ Subgroup.relIndex_dvd_index_of_normal M.toSubgroup I)
  exact ((Nat.dvd_prime_pow Fact.out).1 this).imp fun _ h => h.2
theorem lt_gal {K : Subgroup Y.Q} (c : IsClosed (K : Set Y.Q)) {d : Y.Q} (h : ∀ a ∈ fx (Qb p) T.af K, T.af d a = a) : d ∈ K := by
  obtain ⟨k, m, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 K c (T.af d) fun z hz => h z ((tower_mem_fixedField_iff T _ z).2 hz)
  exact T.inj e ▸ m
theorem lt_act {I : Subgroup Y.Q} (F : IntermediateField (Qb p) T.KK) (st : ∀ (d : I) (a : F), T.af d a ∈ F) : ∃ ρ : I →* RingAut F, ∀ d a, (ρ d a).1 = T.af d a := by
  have iv : ∀ (d : I) (a : T.KK), T.af (d⁻¹ : I) (T.af d a) = a := fun d a => by rw [← RingAut.mul_apply, ← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one, RingAut.one_apply]
  exact ⟨MonoidHom.mk' (fun d => ⟨⟨fun a => ⟨_, st d a⟩, fun a => ⟨_, st d⁻¹ a⟩, fun a => Subtype.ext (iv d a), fun a => Subtype.ext (by simpa using iv d⁻¹ a)⟩,
    fun a b => Subtype.ext (map_mul (T.af d) a.1 b.1), fun a b => Subtype.ext (map_add (T.af d) a.1 b.1)⟩) fun a b => RingEquiv.ext fun z => Subtype.ext (show T.af (a.1 * b.1) z = T.af a (T.af b z) by rw [map_mul]; rfl), fun _ _ => rfl⟩
theorem lt_top {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field F] (ρ : G →* RingAut F) (h : ∀ a, IsOpen {g | ρ g a = a}) :
    T2Space (G ⧸ ρ.ker) ∧ TotallyDisconnectedSpace (G ⧸ ρ.ker) ∧ ∀ a, IsOpen {g | QuotientGroup.kerLift ρ g a = a} := by
  have op : ∀ a b : F, IsOpen {g : G ⧸ ρ.ker | QuotientGroup.kerLift ρ g a = b} := fun a b => (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1 (isOpen_iff_forall_mem_open.2 fun d m =>
    ⟨(d⁻¹ * ·) ⁻¹' {g | ρ g a = a}, fun g o => by
      have : ρ (d⁻¹ * g) a = a := o
      rw [map_mul, map_inv, RingAut.mul_apply] at this
      exact ((RingEquiv.symm_apply_eq _).1 this).trans m, (h a).preimage (continuous_const_mul _), show ρ (d⁻¹ * d) a = a by rw [inv_mul_cancel, map_one]; rfl⟩)
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  have cF : Continuous fun (g : G ⧸ ρ.ker) (a : F) => QuotientGroup.kerLift ρ g a := continuous_pi fun a => continuous_discrete_rng.2 (op a)
  have iF : Function.Injective fun (g : G ⧸ ρ.ker) (a : F) => QuotientGroup.kerLift ρ g a := fun g g' e => QuotientGroup.kerLift_injective ρ (RingEquiv.ext (congrFun e))
  exact ⟨.of_injective_continuous iF cF, ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩, fun a => op a a⟩
theorem lt_alg {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] (ι : E →ₐ[k] F) (x : E) (h : Algebra.IsAlgebraic k⟮ι x⟯ F) : Algebra.IsAlgebraic k⟮x⟯ E := ⟨fun a => by
  have e : (k⟮x⟯).map ι = k⟮ι x⟯ := by rw [adjoin_map, Set.image_singleton]
  let f := ((k⟮x⟯.equivMap ι).trans (equivOfEq e)).toRingEquiv
  exact IsAlgebraic.of_ringHom_of_comp_eq f.toRingHom ι.toRingHom (h.1 (ι a)) f.surjective ι.toRingHom.injective (RingHom.ext fun _ => rfl)⟩
theorem lt_der {k E : Type} [Field k] [Field E] [Algebra k E] (D : Derivation k E E) (F : IntermediateField k E) (h : ∀ a ∈ F, D a ∈ F) : ∃ D' : Derivation k F F, ∀ a, (D' a).1 = D a :=
  ⟨.mk' ⟨⟨fun a => ⟨D a, h a a.2⟩, fun a b => Subtype.ext (map_add D a.1 b.1)⟩, fun c a => Subtype.ext (D.map_smul c a.1)⟩ fun a b => Subtype.ext (D.leibniz a.1 b.1), fun _ => rfl⟩
theorem lt_grp {E F : Type} [Field E] [Field F] (ι : E → F) (Z : Subgroup (RingAut F)) : ∃ Γ : Subgroup (RingAut E), ∀ γ, γ ∈ Γ ↔ ∃ σ ∈ Z, ∀ a, ι (γ a) = σ (ι a) :=
  ⟨⟨⟨⟨{γ | ∃ σ ∈ Z, ∀ a, ι (γ a) = σ (ι a)}, fun ⟨σ, s, e⟩ ⟨τ, t, g⟩ => ⟨σ * τ, mul_mem s t, fun z => by rw [RingAut.mul_apply, RingAut.mul_apply, e, g]⟩⟩, 1, one_mem _, fun _ => rfl⟩,
    fun {a} ⟨σ, s, e⟩ => ⟨σ⁻¹, inv_mem s, fun z => ((RingEquiv.symm_apply_eq σ).2 ((congrArg ι (a.apply_symm_apply z)).symm.trans (e _))).symm⟩⟩, fun _ => Iff.rfl⟩
theorem lt_ex (N : Subfield T.KK) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) {K I : Subgroup Y.Q} (ci : IsClosed (I : Set Y.Q)) (cj : ∀ u ∈ I, ∀ k ∈ K, u * k * u⁻¹ ∈ K)
    (hD : ∀ d ∈ K, ∀ a, D (T.af d a) = T.af d (D a)) {x : T.KK} (hx : x ∈ fx (Qb p) T.af ⊤) (ht : Transcendental (Qb p) x) (f : ℕ → ℕ) : ∃ c : Lc T N v D K I, ∀ O, c.Y'.nn O = max 2 (f O.index) := by
  obtain ⟨F, hF⟩ : ∃ F, F = fx (Qb p) T.af K := ⟨_, rfl⟩
  have mF : ∀ z, z ∈ F ↔ ∀ d ∈ K, T.af d z = z := fun z => hF ▸ tower_mem_fixedField_iff T K z
  obtain ⟨ρ, hρ⟩ := lt_act (I := I) F fun d a => (mF _).2 fun k m => by
    have := (mF _).1 a.2 _ (cj _ (inv_mem d.2) k m)
    rw [inv_inv, map_mul, map_mul, map_inv, RingAut.mul_apply, RingAut.mul_apply] at this
    exact (RingEquiv.symm_apply_eq _).1 this
  have : CompactSpace I := isCompact_iff_compactSpace.1 ci.isCompact
  obtain ⟨_, _, op⟩ := lt_top ρ fun a => by
    simp only [Subtype.ext_iff, hρ]
    exact (T.lin.2 a.1).preimage continuous_subtype_val
  have lin : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Lin (Qb p) (QuotientGroup.kerLift ρ) := ⟨fun g c => QuotientGroup.induction_on g fun d => Subtype.ext ((hρ d _).trans (T.lin.1 d c)), op⟩
  have hx' := (tower_mem_fixedField_iff T _ _).1 hx
  let x' : F := ⟨x, (mF x).2 fun d _ => hx' d trivial⟩
  obtain ⟨D', hD'⟩ := lt_der D F fun a m => (mF _).2 fun k o => by rw [← hD k o, (mF _).1 m k o]
  obtain ⟨Γ, hΓ⟩ := lt_grp F.val (InertialCentralizer T N ∅)
  let Z : L.Su p :=
    { Q := I ⧸ ρ.ker, nn O := max 2 (f O.index), odd := Y.odd, sf _ := le_max_left _ _
      pro V := by
        rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective ρ.ker)]
        exact lt_pro I _ (V.isOpen.preimage QuotientGroup.continuous_mk) }
  let T' : L.LocalGaloisTower (Qb p) Z.Q :=
    { KK := F, af := QuotientGroup.kerLift ρ, lin := lin, inj := QuotientGroup.kerLift_injective ρ
      alg := ⟨x', (mem_fixedField_iff_forall_action lin _ _).2 fun g _ => QuotientGroup.induction_on g fun d => Subtype.ext ((hρ d _).trans (hx' d trivial)), lt_alg F.val x' (A.P.k0_alg T hx ht)⟩ }
  exact ⟨{ Y' := Z, T' := T', π := QuotientGroup.mk' _, ι := F.val, v' := v.comp F.val.toRingHom.injective, D' := D', Γ := Γ
           ok := ⟨QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _, (fieldRange_val F).trans hF, fun a => ⟨fun d => hρ d a, rfl, hD' a⟩, hΓ⟩ }, fun _ => rfl⟩
theorem lt_of (lu : K.SmoothLayersFormModPower) : GenusOneLocalTowerLemma := by
  intro p _ Y T v D ζ U X na vc hζ sm r S l N I hU _ _ hI dx
  obtain rfl : U = l.U := OpenSubgroup.toSubgroup_injective hU
  obtain ⟨⟨I₀, i1, i2, -⟩, dc, ly, -⟩ := lu p Y T v D ζ _ X na vc hζ sm
  have mI : ∀ d, d ∈ I ↔ d ∈ DistinguishedElements T v ∧ d ∈ l.U := fun d => Set.ext_iff.1 hI d
  have ci : IsClosed (I : Set Y.Q) := by rw [hI, ← i1]; exact i2.inter l.U.isClosed
  have : CompactSpace I := isCompact_iff_compactSpace.1 ci.isCompact
  refine ⟨fun f => ?_, fun c => ?_⟩
  · obtain ⟨g, _, _, _, -⟩ := T.curveCondition
    let x : fx (Qb p) T.af ⊤ := algebraMap (RatFunc (Qb p)) _ RatFunc.X
    exact lt_ex N v D ci (fun u m k => conj_mem_normal_closure_powers _ _ ((mI u).1 m).2) (fun d m => dc d (lt_le _ _ m)) x.2
      ((transcendental_algebraMap_iff (algebraMap (fx (Qb p) T.af ⊤) T.KK).injective).2 ((transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X)) f
  obtain ⟨c1, c2, c3, c4, -⟩ := c.ok
  have rg : ∀ z, z ∈ fx (Qb p) T.af l.K ↔ ∃ a, c.ι a = z := fun z => by rw [← c3]; rfl
  have ke : ∀ d, c.π d = 1 → d.1 ∈ l.K := fun d e => lt_gal (T := T) (lt_cl _ _) fun z m => by
    obtain ⟨a, rfl⟩ := (rg z).1 m
    rw [← (c4 a).1, e, map_one, RingAut.one_apply]
  refine ⟨c2.forall.2 fun d a h => ?_, SetLike.ext fun z => ⟨?_, fun m => ?_⟩, fun H e O hH kl hO => ?_⟩
  · rw [(c4 _).2.1, map_sub, (c4 a).1]
    exact ((mI d).1 d.2).1 _ ((c4 a).2.1 ▸ h)
  · rintro ⟨a, m, rfl⟩
    exact (tower_mem_fixedField_iff T _ _).2 (sup_le (c := (MulAction.stabilizer _ (c.ι a)).comap T.af) (fun d o => ((c4 a).1 ⟨d, o⟩).symm.trans (congrArg c.ι ((mem_fixedField_iff_forall_action c.T'.lin _ _).1 m _ trivial)))
      fun d o => (tower_mem_fixedField_iff T _ _).1 ((rg _).2 ⟨a, rfl⟩) d o)
  · rw [tower_mem_fixedField_iff] at m
    obtain ⟨a, rfl⟩ := (rg z).1 ((tower_mem_fixedField_iff T _ _).2 fun d o => m d (Subgroup.mem_sup_right o))
    exact ⟨a, (mem_fixedField_iff_forall_action c.T'.lin _ _).2 (c2.forall.2 fun d _ => c.ι.injective (((c4 a).1 d).trans (m d (Subgroup.mem_sup_left d.2)))), rfl⟩
  have kh : c.π.ker ≤ H.toSubgroup.subgroupOf I := fun d o => kl.1 (ke d o)
  have mO : ∀ d, d ∈ H.toSubgroup.subgroupOf I ↔ c.π d ∈ O := fun d => by rw [hO, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self kh]
  let j : H.toSubgroup.subgroupOf I →* H.toSubgroup := (I.subtype.comp (Subgroup.subtype _)).codRestrict _ fun d => d.2
  obtain ⟨e', ce, he⟩ := A.P.exists_continuous_hom_descend c1 c2 (H.isClosed.preimage continuous_subtype_val) mO (e.comp j) (kl.2.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) fun d o => kl.2.2 _ (ke _ o)
  have on : ∀ d' : O, ∃ d : H.toSubgroup.subgroupOf I, d'.1 = c.π d := fun d' => (c2 d').elim fun d o => ⟨⟨d, (mO d).2 (o ▸ d'.2)⟩, o.symm⟩
  have km : ∀ m y, Km T ζ e m y → ∃ y', c.ι y' = y ∧ L.Km c.T' ζ e' m y' := fun m y h => by
    obtain ⟨a, rfl⟩ := (rg y).1 ((tower_mem_fixedField_iff T _ _).2 fun d o => (h.2 ⟨d, kl.1 o⟩).trans (by rw [kl.2.2 _ o, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hζ m).1.pow_eq_one (by simp), pow_zero, one_smul]))
    refine ⟨a, rfl, fun o => h.1 (by rw [o, map_zero]), fun d' => c.ι.injective ?_⟩
    obtain ⟨d, o⟩ := on d'
    show c.ι _ = c.ι _
    rw [he d d' o, o, (c4 a).1, map_smul]
    exact h.2 (j d)
  refine ⟨hO ▸ A.P.isOpen_map_of_ker_le c1 c2 (H.comap I.subtype continuous_subtype_val) kh, by rw [hO, Subgroup.index_map_eq _ c2 kh]; rfl, e', ce, fun d d' h a b => (he ⟨d, show d.1 ∈ H from b ▸ h.2⟩ d' a).trans (congrArg e (Subtype.ext b.symm)), km, fun ξ ρ ld => ?_⟩
  obtain ⟨s, hs⟩ := (ly H hH).1
  obtain ⟨-, -, lz, ku⟩ := lu p Y T v D ζ H s na vc hζ hs
  obtain ⟨m₀, h₀⟩ := ld.2.exists
  obtain ⟨y₀, k₀⟩ := (ku e m₀ ld.1).1
  obtain ⟨a₀, rfl, -⟩ := km _ _ k₀
  have im : ∀ (m : ℕ) a, c.ι (p ^ m * c.D' a / a) = p ^ m * D (c.ι a) / c.ι a := fun m a => by rw [map_div₀, map_mul, map_pow, map_natCast, (c4 a).2.2]
  have l₀ := h₀ _ k₀
  have hp : v p < 1 := by
    rw [← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have tz := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg p) hp).mul_const (v (D s))
  rw [zero_mul] at tz
  refine ⟨_, (im m₀ a₀).symm ▸ l₀, ce, (ld.2.and (tz.eventually_lt_const ((v.nonneg _).trans_lt l₀))).mono fun m ⟨h1, h2⟩ y' hy => ?_⟩
  obtain ⟨y, ky⟩ := (ku e m ld.1).1
  have y0 := ky.1
  have w0 : c.ι y' ≠ 0 := (map_ne_zero _).2 hy.1
  let W : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer _ (c.ι y' / y)).comap T.af, T.lin.2 _⟩
  have sw := (lz (H ⊓ W) inf_le_left).2 fun d o => ⟨o.2, show T.af d _ = _ by
    let d₁ : H.toSubgroup.subgroupOf I := ⟨⟨d, (mI d).2 ⟨o.1, hH o.2⟩⟩, o.2⟩
    have := congrArg c.ι (hy.2 ⟨_, (mO _).1 d₁.2⟩)
    rw [(c4 _).1, map_smul, he d₁ _ rfl] at this
    rw [map_div₀, ky.2 ⟨d, o.2⟩]
    refine (congrArg (· / _) this).trans ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    exact mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((hζ m).1.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))))⟩
  have g := (kummerBound_le sw ((tower_mem_fixedField_iff T _ _).2 fun d o => o.2) (div_ne_zero w0 y0) (p ^ m)).trans_lt (by rwa [map_mul, map_pow])
  rw [(c4 _).2.1, map_sub, im, im]
  have e1 : (p : T.KK) ^ m * D (c.ι y') / c.ι y' - p ^ m₀ * D (c.ι a₀) / c.ι a₀ = p ^ m * D (c.ι y' / y) / (c.ι y' / y) + ((p ^ m * D y / y - ξ) + -(p ^ m₀ * D (c.ι a₀) / c.ι a₀ - ξ)) := by
    rw [D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e1]
  exact (na _ _).trans_lt (max_lt g ((na _ _).trans_lt (max_lt (h1 y ky) (by rwa [v.map_neg]))))
end ProPGrothendieck.CurveTowers.T.B
