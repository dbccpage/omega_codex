import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
open ProPGrothendieck.CurveTowers.A.P (functionsByActingGroup continuous_hom_of_isOpen_ker transfer_eq_prod_of_section)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {G X Z : Type} [Group G]
def fkC [MulAction G X] (F : G → X → ℤ_[p]) : Prop := ∀ u v x, F (u * v) x = F u x + F v (u⁻¹ • x)
section
variable [MulAction G Z] {E : G → Z → ℤ_[p]} (h : fkC E)
include h
theorem cocycle_one_apply (z : Z) : E 1 z = 0 := by simpa using h 1 1 z
theorem cocycle_eq_coboundary_of_pow_eq_zero {y : G} {n : ℕ} (n0 : n ≠ 0) (a : ∀ z : Z, y ^ n • z = z) (b : E (y ^ n) = 0) : ∃ u : Z → ℤ_[p], ∀ z, E y z = u z - u (y⁻¹ • z) := by
  have st : ∀ t ∈ Subgroup.zpowers y, ∀ z, t • z = z → E t z = 0 := by
    rintro _ ⟨m, rfl⟩ z o
    let φ : MulAction.stabilizer G z →* Multiplicative ℤ_[p] := .mk' (fun t => ofAdd (E t z)) fun s t => by
      rw [Subgroup.coe_mul, h, show s.1⁻¹ • z = z from (s⁻¹).2, ofAdd_add]
    have : φ ⟨_, o⟩ ^ n = φ ⟨_, a z⟩ ^ m := by
      rw [← map_pow, ← map_zpow]
      exact congrArg φ (Subtype.ext (by simp [← zpow_natCast, ← zpow_mul, mul_comm]))
    simpa [φ, b, n0] using congrArg toAdd this
  let s := MulAction.orbitRel (Subgroup.zpowers y) Z
  choose c hc using fun z : Z => (MulAction.orbitRel_apply.1 (s.symm (Quotient.mk_out (s := s) z)) : ∃ c : Subgroup.zpowers y, c • (Quotient.mk s z).out = z)
  refine ⟨fun z => E (c z) z, fun z => ?_⟩
  have e : Quotient.mk s (y⁻¹ • z) = Quotient.mk s z := Quotient.sound ⟨⟨_, inv_mem (Subgroup.mem_zpowers y)⟩, rfl⟩
  have t : (y * c (y⁻¹ • z) * (c z).1⁻¹) • z = z := by
    rw [mul_smul, mul_smul, show (c z).1⁻¹ • z = _ from inv_smul_eq_iff.2 (hc z).symm, ← e, show (c (y⁻¹ • z)).1 • _ = _ from hc _, smul_inv_smul]
  have := h (y * c (y⁻¹ • z) * (c z).1⁻¹) (c z) z
  rw [st _ (mul_mem (mul_mem (Subgroup.mem_zpowers y) (c _).2) (inv_mem (c z).2)) z t, inv_smul_eq_iff.2 t.symm, inv_mul_cancel_right, h] at this
  linear_combination this
end
variable [TopologicalSpace G] [Pf G] {r : ℕ} {x : Fin (r + 2) → G} (fe : A.IsFreeProPOn₂ p x)
include fe
theorem exists_cocycle_basis_values_closed_kernel {Γ : Type} [Group Γ] [MulAction Γ X] [Finite Γ] (hΓ : IsPGroup p Γ) (π : G →* Γ) (o : IsOpen (π.ker : Set G)) (φ : Fin (r + 2) → X → ℤ_[p]) : ∃ F : G → X → ℤ_[p], Continuous F ∧
    (∀ u v x, F (u * v) x = F u x + F v ((π u)⁻¹ • x)) ∧ (∀ i, F (x i) = φ i) ∧ ∃ K : Subgroup G, K.Normal ∧ IsClosed (K : Set G) ∧ ∀ g, g ∈ K ↔ F g = 0 ∧ π g = 1 := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  let _ : TopologicalSpace (functionsByActingGroup p X Γ) := inferInstanceAs (TopologicalSpace (_ × _))
  have c1 : Continuous fun a : functionsByActingGroup p X Γ => a.1 := continuous_fst
  have c2 : Continuous fun a : functionsByActingGroup p X Γ => a.2 := continuous_snd
  have c3 : ∀ x, Continuous fun z : Γ × (X → ℤ_[p]) => z.2 (z.1 • x) := fun x => continuous_prod_of_discrete_left.2 fun γ => continuous_apply (γ • x)
  have : IsTopologicalGroup (functionsByActingGroup p X Γ) :=
    { continuous_mul := (continuous_pi fun x => ((continuous_apply x).comp (c1.comp continuous_fst)).add ((c3 x).comp ((c2.comp continuous_fst).inv.prodMk (c1.comp continuous_snd)))).prodMk
        ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := (continuous_pi fun x => ((c3 x).comp (c2.prodMk c1)).neg).prodMk c2.inv }
  have : CompactSpace (functionsByActingGroup p X Γ) := inferInstanceAs (CompactSpace (_ × _))
  have : T2Space (functionsByActingGroup p X Γ) := inferInstanceAs (T2Space (_ × _))
  have : TotallyDisconnectedSpace (functionsByActingGroup p X Γ) := inferInstanceAs (TotallyDisconnectedSpace (_ × _))
  have : Pf (functionsByActingGroup p X Γ) := {}
  let ρ : functionsByActingGroup p X Γ →* Γ := .mk' (·.2) fun _ _ => rfl
  let κ : Multiplicative (X → ℤ_[p]) →* functionsByActingGroup p X Γ := .mk' (fun a => (a.toAdd, 1)) fun u v => Prod.ext (funext fun x => show _ = u.toAdd x + v.toAdd ((1 : Γ)⁻¹ • x) by simp) (mul_one _).symm
  have pp : CuspidalExtension.IsProPGroup₃ p (functionsByActingGroup p X Γ) := Pp_of_pow_prime_pow_mem_nhds fun z O hO => by
    obtain ⟨e, he⟩ := hΓ (ρ z)
    obtain ⟨b, hb⟩ : ∃ b, z ^ p ^ e = κ b := ⟨ofAdd (z ^ p ^ e).1, Prod.ext rfl ((map_pow ρ _ _).trans he)⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun x => by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))).mul_const (b.toAdd x)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually hO).exists
    exact ⟨e + m, by rwa [pow_add, pow_mul, hb, ← map_pow]⟩
  have dn : Dense (Subgroup.closure (Set.range x) : Set G) := A.mem_closed_subgroup_of_free_generators_mem fe (Subgroup.closure (Set.range x)).topologicalClosure (Subgroup.isClosed_topologicalClosure _)
    fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  let s : Fin (r + 2) → functionsByActingGroup p X Γ := fun i => (φ i, π (x i))
  choose t₀ t1 t2 using fun V : OpenNormalSubgroup (functionsByActingGroup p X Γ) => have := finite_quotient_openNormalSubgroup V; (fe.2 _ (isPGroup_quotient_of_Pp pp V) fun i => QuotientGroup.mk' V.toSubgroup (s i)).exists
  obtain ⟨t, ht⟩ := exists_lift_of_maps_to_finite_quotients dn t₀ t1 (by rintro _ ⟨i, rfl⟩; exact ⟨s i, fun V => congrFun (t2 V) i⟩)
  have ts : ∀ i, t (x i) = s i := fun i => eq_of_forall_openNormal_quotient_eq fun V => (ht V _).trans (congrFun (t2 V) i)
  have e := continuous_hom_ext_of_topological_generators dn (ρ.comp t.toMonoidHom) π (c2.comp t.continuous) (continuous_hom_of_isOpen_ker π o) (by rintro _ ⟨i, rfl⟩; exact congrArg ρ (ts i))
  exact ⟨fun y => (t y).1, c1.comp t.continuous, fun u v x => (congrArg (fun z : functionsByActingGroup p X Γ => z.1 x) (map_mul t u v)).trans (by rw [← e]; rfl), fun i => congrArg (·.1) (ts i),
    t.toMonoidHom.ker, inferInstance, isClosed_eq t.continuous continuous_const, fun g => by rw [← e]; exact Prod.ext_iff⟩
theorem exists_cocycle_lift [MulAction G X] [MulAction G Z] [Fintype X] (o : IsOpen ((MulAction.toPermHom G X).ker : Set G)) (π : X → Z) (πs : Function.Surjective π) (πe : ∀ (g : G) ξ, π (g • ξ) = g • π ξ)
    {E : G → Z → ℤ_[p]} (ec : Continuous E) (h : fkC E) (n : Fin (r + 2) → ℕ) (a : ∀ i (ξ : X), x i ^ n i • ξ = ξ) (b : ∀ i, E (x i ^ n i) = 0) : ∃ F : G → X → ℤ_[p], Continuous F ∧ fkC F ∧
      (∀ g z, ∑ ξ, (if π ξ = z then F g ξ else 0) = E g z) ∧ ∃ K : Subgroup G, K.Normal ∧ IsClosed (K : Set G) ∧ (∀ i, x i ^ n i ∈ K) ∧ ∀ g ∈ K, F g = 0 := by
  choose σ hσ using πs
  have L : ∀ u : Z → ℤ_[p], ∃ w : X → ℤ_[p], ∀ z, ∑ ξ, (if π ξ = z then w ξ else 0) = u z := fun u => ⟨fun ξ => if ξ = σ (π ξ) then u (π ξ) else 0, fun z =>
    (Finset.sum_eq_single (σ z) (fun ξ _ m => by split_ifs <;> simp_all) (by simp)).trans (by simp [hσ])⟩
  have sm : ∀ (g : G) (w : X → ℤ_[p]) z, ∑ ξ, (if π ξ = z then w (g • ξ) else 0) = ∑ ξ, if π ξ = g • z then w ξ else 0 := fun g w z =>
    Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ξ => by simp [πe]
  have ad : ∀ (w w' : X → ℤ_[p]) z, ∑ ξ, (if π ξ = z then w ξ + w' ξ else 0) = (∑ ξ, if π ξ = z then w ξ else 0) + ∑ ξ, if π ξ = z then w' ξ else 0 := fun w w' z => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ξ _ => by split_ifs <;> simp
  have : ∀ i, ∃ φ : X → ℤ_[p], (∀ z, ∑ ξ, (if π ξ = z then φ ξ else 0) = E (x i) z) ∧ (n i = 0 ∨ ∃ w : X → ℤ_[p], ∀ ξ, φ ξ = w ξ - w ((x i)⁻¹ • ξ)) := fun i => by
    by_cases n0 : n i = 0
    · exact (L _).imp fun _ o => ⟨o, .inl n0⟩
    obtain ⟨u, hu⟩ := cocycle_eq_coboundary_of_pow_eq_zero h n0 (fun z => by rw [← hσ z, ← πe, a]) (b i)
    obtain ⟨w, hw⟩ := L u
    refine ⟨_, fun z => ?_, .inr ⟨w, fun _ => rfl⟩⟩
    have := ad (fun ξ => w ξ - w ((x i)⁻¹ • ξ)) (fun ξ => w ((x i)⁻¹ • ξ)) z
    simp only [sub_add_cancel] at this
    rw [sm, hw, hw] at this
    rw [hu]
    linear_combination -this
  choose φ p1 p2 using this
  obtain ⟨m, hm⟩ := fe.1 ⟨_, o⟩
  obtain ⟨F, f1, f2, f3, K, k1, k2, k3⟩ := exists_cocycle_basis_values_closed_kernel fe (X := X) (.of_card ((Subgroup.index_ker _).symm.trans hm)) (MulAction.toPermHom G X).rangeRestrict (by rwa [MonoidHom.ker_rangeRestrict]) φ
  replace f2 : fkC F := fun u v x => by rw [f2, ← map_inv]; rfl
  have sc : fkC fun g z => (∑ ξ, if π ξ = z then F g ξ else 0) - E g z := fun u v z => by
    simp only [f2 u v, h u v]
    rw [ad (F u) fun ξ => F v (u⁻¹ • ξ), sm]
    ring
  refine ⟨F, f1, f2, fun g z => sub_eq_zero.1 (A.mem_closed_subgroup_of_free_generators_mem fe
    { carrier := {g | ∀ z, (∑ ξ, if π ξ = z then F g ξ else 0) - E g z = 0}
      one_mem' := cocycle_one_apply sc
      mul_mem' := fun {u v} c d z => (sc u v z).trans (by simp only [c _, d _, add_zero])
      inv_mem' := fun {u} c z => by
        have := (cocycle_one_apply sc z).symm.trans ((congrArg (fun g => (∑ ξ, if π ξ = z then F g ξ else 0) - E g z) (inv_mul_cancel u)).symm.trans (sc u⁻¹ u z))
        simp only [c _, add_zero] at this
        exact this.symm } ?_ (fun i z => by rw [f3, p1, sub_self]) g z), K, k1, k2, fun i => (k3 _).2 ⟨?_, Subtype.ext (Equiv.ext (a i))⟩, fun g m => ((k3 g).1 m).1⟩
  · change IsClosed {g | ∀ z, _}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun z => isClosed_eq ((continuous_finsetSum _ fun ξ _ => ?_).sub ((continuous_apply z).comp ec)) continuous_const
    split_ifs
    exacts [(continuous_apply ξ).comp f1, continuous_const]
  obtain n0 | ⟨w, hw⟩ := p2 i
  · rw [n0, pow_zero]; exact funext (cocycle_one_apply f2)
  have : ∀ k ξ, F (x i ^ k) ξ = w ξ - w ((x i ^ k)⁻¹ • ξ) := fun k => by
    induction k with
    | zero => simp [cocycle_one_apply f2]
    | succ k o => exact fun ξ => by rw [pow_succ, f2, o, f3, hw, mul_inv_rev, mul_smul]; ring
  exact funext fun ξ => by rw [this, inv_smul_eq_iff.2 (a i ξ).symm]; exact sub_self _
theorem exists_transfer_eq_killing_powers {H : Type} [Group H] [TopologicalSpace H] (j : H →* G) (je : IsOpenEmbedding j) (W : Subgroup H) [W.FiniteIndex] (o : IsOpen (W : Set H)) (e : H →* Multiplicative ℤ_[p]) (c : Continuous e)
    (n : Fin (r + 2) → ℕ) (a : ∀ i g, ∃ w ∈ W, j w = g⁻¹ * x i ^ n i * g ∧ e w = 1) : ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e ∧
      ∃ K : Subgroup G, K.Normal ∧ IsClosed (K : Set G) ∧ (∀ i, x i ^ n i ∈ K) ∧ ∀ d : W, j d ∈ K → l d = 1 := by
  have o' : IsOpen (W.map j : Set G) := je.isOpenMap _ o
  have : Finite (G ⧸ W.map j) := Subgroup.quotient_finite_of_isOpen _ o'
  have : (W.map j).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let _ := Fintype.ofFinite (G ⧸ W.map j)
  let _ := W.fintypeQuotientOfFiniteIndex
  have : DiscreteTopology (G ⧸ j.range) := QuotientGroup.discreteTopology je.isOpen_range
  have km : ∀ {G : Type} [Group G] (H : Subgroup G) (g : G) (q : G ⧸ H), q.out⁻¹ * (g * (g⁻¹ • q).out) ∈ H := fun H g q =>
    QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', smul_inv_smul])
  choose k hk using km j.range
  have tr : ∀ B ≥ W.map j, ∀ i (ξ : G ⧸ B), x i ^ n i • ξ = ξ := fun B l i => QuotientGroup.mk_surjective.forall.2 fun g => by
    obtain ⟨w, m, f, -⟩ := a i g
    exact (QuotientGroup.eq.2 (l ⟨w, m, f.trans (mul_assoc _ _ _)⟩)).symm
  obtain ⟨F, f1, f2, f3, K, k1, k2, k3, k4⟩ := exists_cocycle_lift fe ((W.map j).normalCore_eq_ker ▸ Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((W.map j).normalCore_isClosed (Subgroup.isClosed_of_isOpen _ o')))
    (Subgroup.quotientMapOfLE (Subgroup.map_le_range j W)) (QuotientGroup.mk_surjective.forall.2 fun g => ⟨g, rfl⟩) (fun g => QuotientGroup.mk_surjective.forall.2 fun _ => rfl)
    (E := fun g z => (e (k g z)).toAdd) (continuous_pi fun z => continuous_toAdd.comp (c.comp (je.isInducing.continuous_iff.2 (by
      simp only [Function.comp_def, hk]
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
      exact continuous_const.mul (continuous_id.mul ((continuous_of_discreteTopology (f := fun q : G ⧸ j.range => q.out)).comp (QuotientGroup.continuous_mk.comp (continuous_inv.mul (continuous_const (y := z))))))))))
    (fun u v z => by
      rw [← toAdd_mul, ← map_mul]
      exact congrArg (fun y => (e y).toAdd) (je.injective (by simp only [map_mul, hk, mul_inv_rev, mul_smul]; group))) n (tr _ le_rfl) fun i => funext fun z => by
      obtain ⟨w, -, f, f'⟩ := a i z.out
      rw [show k _ z = w from je.injective (by rw [hk, f, inv_smul_eq_iff.2 (tr _ (Subgroup.map_le_range j W) i z).symm, mul_assoc]), f']
      rfl
  let J : H ⧸ W → G ⧸ W.map j := fun q => (j q.out : G)
  have Jm : ∀ y : H, J y = (j y : G) := fun y => QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : H ⧸ W)), by simp⟩
  have Je : ∀ (y : H) q, J (y • q) = j y • J q := fun y => QuotientGroup.mk_surjective.forall.2 fun z => by
    rw [MulAction.Quotient.smul_mk, Jm, Jm, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, map_mul]
  have f6 : ∀ (q : H ⧸ W) z, F (j (q.out⁻¹ * z)) (1 : G) = F (j z) (J q) - F (j q.out) (J q) := fun q z => by
    have := f2 (j q.out)⁻¹ (j q.out) (1 : G)
    rw [inv_mul_cancel, cocycle_one_apply f2] at this
    rw [map_mul, map_inv, f2]
    simp only [inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this ⊢
    linear_combination -this
  refine ⟨.mk' (fun w => ofAdd (F (j w) (1 : G))) fun u v => ?_, continuous_ofAdd.comp ((continuous_apply _).comp (f1.comp (je.continuous.comp continuous_subtype_val))), MonoidHom.ext fun y => ?_,
    K, k1, k2, k3, fun d m => congrArg ofAdd (congrFun (k4 _ m) _)⟩
  · rw [Subgroup.coe_mul, map_mul, f2, MulAction.Quotient.smul_mk, show (((j u)⁻¹ • (1 : G) : G) : G ⧸ W.map j) = (1 : G) from QuotientGroup.eq.2 ⟨u, u.2, by simp⟩, ofAdd_add]
  rw [transfer_eq_prod_of_section _ _ QuotientGroup.out_eq' y (km W y)]
  simp only [MonoidHom.mk'_apply, f6, ← ofAdd_sum]
  simp only [map_mul, f2 (j y), ← map_inv, ← Je, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show ∑ q : H ⧸ W, F (j (y⁻¹ • q).out) (J (y⁻¹ • q)) = _ from Equiv.sum_comp (MulAction.toPerm y⁻¹) fun q => F (j q.out) (J q), add_sub_cancel_right]
  obtain ⟨s, hs⟩ : ((1 : G) : G ⧸ j.range).out ∈ j.range := by simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : G) : G ⧸ j.range))
  have e1 : e (k (j y) (1 : G)) = e y := by
    rw [show k (j y) (1 : G) = s⁻¹ * (y * s) from je.injective (by
      rw [hk, MulAction.Quotient.smul_mk, show (((j y)⁻¹ • (1 : G) : G) : G ⧸ j.range) = (1 : G) from QuotientGroup.eq.2 ⟨y, by simp⟩, ← hs]; simp)]
    simp
  rw [← e1, ← ofAdd_toAdd (e _), ← f3]
  refine congrArg ofAdd (Fintype.sum_of_injective J (fun q q' f => ?_) _ _ (fun ξ o => if_neg fun m => o ?_) fun q =>
    (if_pos (show ((j q.out : G) : G ⧸ j.range) = (1 : G) from QuotientGroup.eq.2 ⟨q.out⁻¹, by simp⟩)).symm)
  · obtain ⟨w, m, f⟩ := QuotientGroup.eq.1 f
    rw [← map_inv, ← map_mul] at f
    rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (je.injective f ▸ m)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ξ
    obtain ⟨y, f⟩ := QuotientGroup.eq.1 m.symm
    exact ⟨y, (Jm y).trans (by simp [f])⟩
omit fe hp in
theorem killingClassNormLemma_holds : KillingClassNormLemma := by
  intro p _ Y U r x n fe V le W _ e oV oW nW ⟨nV, ec, en⟩
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have : Pf U.toSubgroup := {}
  obtain ⟨l, l1, l2, K, k1, k2, k3, k4⟩ := exists_transfer_eq_killing_powers fe (Subgroup.inclusion le) (IsOpenEmbedding.inclusion le (oV.preimage continuous_subtype_val)) W oW e ec n fun i g => by
    have m : (g⁻¹ * x i ^ n i * g).1 ∈ Kx x n := Subgroup.le_topologicalClosure _ ⟨_, Subgroup.normalClosure_normal.conj_mem' _ (Subgroup.subset_normalClosure (Set.mem_range_self i)) g, rfl⟩
    exact ⟨⟨_, nV m⟩, nW m, rfl, en _ m⟩
  refine ⟨l, l1, fun d m => k4 d ?_, l2⟩
  obtain ⟨g, a, b⟩ := Subgroup.topologicalClosure_minimal _ (Subgroup.map_mono (f := U.toSubgroup.subtype) (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 k3))) (U.isClosed.isClosedMap_subtype_val _ k2) m
  exact (Subtype.ext b : g = Subgroup.inclusion le d) ▸ a
omit fe hp in
theorem killingClassNormLemma_proof : KillingClassNormLemma := killingClassNormLemma_holds
end ProPGrothendieck.CurveTowers.T.K
