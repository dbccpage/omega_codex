import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.SimplePolesAtCusps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
theorem eval_sum_const_mul {ι : Type} [Fintype ι] {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (a : ι → Qb p) {G : ι → X.Ω} (h : ∀ i, G i ∈ V) : X.ev V (∑ i, X.c (a i) * G i) = ∑ i, a i * X.ev V (G i) := by
  rw [place_ev_sum v _ _ fun i _ => mul_mem (c_mem_valuationSubring v _) (h i)]
  simp only [place_ev_c_mul v _ (h _)]
theorem linearIndependent_ev_of_linearIndependent (hp : p ≠ 2) {d : ℕ} {G : Fin d → X.Ω} (li : LinearIndependent (Qb p) G) (h : ∀ i, ∀ V : A.P, G i ∈ V.1) :
    LinearIndependent ℂ_[p] fun i (V : A.P) => (X.ev V (G i) : ℂ_[p]) := by
  obtain ⟨-, ne, fin⟩ := (ev_holds₂ p X hp).2 A.t A.mp.rc.1
  refine Fintype.linearIndependent_iff.2 fun a e i => (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun l => ?_
  refine Fintype.linearIndependent_iff.1 li (fun i => l (a i)) (by_contra fun z => ?_) i
  obtain ⟨z, k, zB⟩ := ((fin _ z).and A.mp.rc.2.1.eventually_cofinite_notMem).exists
  obtain ⟨W, hW⟩ := (ne z).1
  let V : A.P := ⟨W, PP_mono (Set.singleton_subset_iff.2 zB) hW⟩
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero hW.1).1 (k W hW)).2 ?_
  have : _ = l 0 := congrArg l (congrFun e V)
  simp only [Algebra.smul_def, ← c_eq_algebraMap₂]
  rw [eval_sum_const_mul hW.1 _ fun i => h i V, ← map_zero l, ← this, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, PadicComplex.coe_eq, mul_comm (a i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
def cwT {s : X.Au} (hs : s ∈ A.J) (W : A.P) : A.P := ⟨s⁻¹ • W.1, smul_mem_PP_of_mem_Fx_insert_Cs (mem_fixing_coordinate_and_constants (inv_mem hs)) W.2⟩
theorem eval_translate_place {s : X.Au} (hs : s ∈ A.J) (W : A.P) {f : X.Ω} (h : cwR A f) : X.ev (cwT hs W) f = X.ev W (s f) := by
  rw [← ev_smul_apply_of_fixes_c (cwT hs W).2.1 (mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_and_constants hs)).2 (h.1 _), cwT, smul_inv_smul]
section
variable {O : Subgroup Q} {N : OpenNormalSubgroup Q} {ι : Type} [Fintype ι] {s : ι → X.Au} {σ : Q → Equiv.Perm ι} {η : Q → Qb p}
theorem curveGroupMap_inv_mul_mul {a b c : X.Au} (ha : a ∈ A.J) (hb : b ∈ A.J) (hc : c ∈ A.J) : A.π (a⁻¹ * b * c) = (A.π a)⁻¹ * A.π b * A.π c := by
  rw [A.mp.mul _ (mul_mem (inv_mem ha) hb) _ hc, A.mp.mul _ (inv_mem ha) _ hb, co_inv A.mp ha]
theorem lw_map_of_mem_J {g : X.Au} (hg : g ∈ A.J) {G : X.Ω} (h : A.Lw N.toSubgroup G) : A.Lw N.toSubgroup (g G) := ⟨fun γ m => by
  have := h.1 (g⁻¹ * γ * g) ⟨mul_mem (mul_mem (inv_mem hg) m.1) hg, by rw [curveGroupMap_inv_mul_mul hg m.1 hg]; exact N.isNormal'.conj_mem' _ m.2 _⟩
  conv_rhs => rw [← this]
  simp, simplePolesAtCusps_apply hg h.2⟩
variable (hs : ∀ i, s i ∈ A.LayerAutomorphismSet O) (hσ : ∀ u ∈ O, ∀ i j, σ u i = j ↔ (A.π (s j))⁻¹ * u * A.π (s i) ∈ N)
include hs hσ
theorem resolvent_eigenvector (hη : ∀ a ∈ O, ∀ b ∈ O, η (a * b) = η a * η b) (hN : ∀ u ∈ N, η u = 1) {G : X.Ω} (h : G ∈ A.LayerFunctionSet N.toSubgroup) {γ : X.Au} (m : γ ∈ A.LayerAutomorphismSet O) :
    X.c (η (A.π γ)) * γ (∑ i, X.c (η (A.π (s i))) * s i G) = ∑ i, X.c (η (A.π (s i))) * s i G := by
  rw [map_sum, Finset.mul_sum, ← Equiv.sum_comp (σ (A.π γ)) fun i => X.c (η (A.π (s i))) * s i G]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨j, hj⟩ : ∃ j, σ (A.π γ) i = j := ⟨_, rfl⟩
  have k := (hσ _ m.2 _ _).1 hj
  have := h ((s j)⁻¹ * γ * s i) ⟨mul_mem (mul_mem (inv_mem (hs j).1) m.1) (hs i).1, by rw [curveGroupMap_inv_mul_mul (hs j).1 m.1 (hs i).1]; exact k⟩
  have e := hη _ (hs j).2 _ (mul_mem (mul_mem (inv_mem (hs j).2) m.2) (hs i).2)
  rw [hN _ k, mul_one, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, hη _ m.2 _ (hs i).2] at e
  rw [hj, map_mul, (mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_and_constants m.1)).2, ← mul_assoc, ← map_mul, e]
  conv_rhs => rw [← this]
  simp
theorem exists_resolvent_ne_zero₃ (hp : p ≠ 2) [Nonempty ι] (σ1 : σ 1 = 1) (h0 : ∀ u ∈ O, η u ≠ 0) : ∃ G ∈ A.LayerFunctionSet N.toSubgroup, ∑ i, X.c (η (A.π (s i))) * s i G ≠ 0 := by
  let S : Submonoid X.Ω := ⟨⟨A.LayerFunctionSet N.toSubgroup, fun a b γ m => by rw [map_mul, a γ m, b γ m]⟩, fun γ _ => map_one γ⟩
  by_contra! z
  have li := (linearIndependent_monoidHom S X.Ω).comp (fun i => (s i : X.Ω →* X.Ω).comp S.subtype) fun i j e => by
    have : (s j)⁻¹ * 1 * s i ∈ X.PointwiseFixingSubgroup (A.LayerFunctionSet N.toOpenSubgroup.toSubgroup) := mem_Fx_iff_forall_apply_eq.2 fun f hf => by
      have : s i f = s j f := DFunLike.congr_fun e ⟨f, hf⟩
      simp [this]
    rw [fx_LO_eq_co_sub hp] at this
    have k := this.2
    rw [curveGroupMap_inv_mul_mul (hs j).1 (one_mem _) (hs i).1, co_one A.mp] at k
    simpa [σ1] using (hσ 1 (one_mem _) i j).2 k
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine h0 _ (hs i).2 (X.c.injective ((Fintype.linearIndependent_iff.1 li (fun i => X.c (η (A.π (s i)))) (funext fun f => ?_) i).trans (map_zero _).symm))
  simpa using z f f.2
end
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) (N : OpenSubgroup Q)
include hp
theorem cocycle_sum_smul_and_form_sum {ι : Type} (T : Finset ι) (a : ι → ℂ_[p]) {l : ι → Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 (l i)) :
    NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 (∑ i ∈ T, a i • l i) ∧ A.bz 1 (∑ i ∈ T, a i • l i) = ∑ i ∈ T, a i • A.bz 1 (l i) := by
  classical
  have C := (co_holds p X hp _ _ _ Q _ A.mp N).2
  induction T using Finset.induction_on with
  | empty => exact ⟨d1_zero _, by simpa using (C 1 0 (d1_zero _)).2.1 1 0 (d1_zero _)⟩
  | insert i T h ih =>
    simp only [Finset.sum_insert h]
    exact ⟨d1_lin _ (z i) ih.1, ih.2 ▸ (C 1 _ (z i)).2.1 _ _ ih.1⟩
theorem bz_eq_sum_of_eq_sum_conj (N : OpenNormalSubgroup Q) {ι : Type} [Fintype ι] {s : ι → X.Au} (hs : ∀ i, s i ∈ A.J) (a : ι → ℂ_[p]) {l c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l)
    (e : ∀ u ∈ N, c u = ∑ i, a i * l ((A.π (s i))⁻¹ * u * A.π (s i))) (W : A.P) : A.bz 1 c W = ∑ i, a i * A.bz 1 l (cwT (hs i) W) := by
  have C := (co_holds p X hp _ _ _ Q _ A.mp N.toOpenSubgroup).2
  have nm : ∀ u ∈ N, ∀ q, q⁻¹ * u * q ∈ N := fun u hu q => N.isNormal'.conj_mem' u hu q
  obtain ⟨z1, z2⟩ := cocycle_sum_smul_and_form_sum (A := A) hp N.toOpenSubgroup Finset.univ a (l := fun i u => l ((A.π (s i))⁻¹ * u * A.π (s i))) fun i =>
    ⟨continuousOn_const, z.2.1.comp (by fun_prop) fun u hu => nm u hu _, rfl, fun u hu v hv => ⟨by simp, by
      refine Eq.trans (congrArg l ?_) (z.2.2.2 _ (nm u hu _) _ (nm v hv _)).2
      group⟩⟩
  have k := (C 1 _ z1).1 1 c (fun _ _ => rfl) fun u hu => by
    rw [e u hu, Finset.sum_apply]; rfl
  unfold Cu.bz at *
  rw [← k, z2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← (C 1 l z).2.2.2 (s i) (hs i) (cwT (hs i) W) W (smul_inv_smul _ _).symm]
  rfl
end ProPGrothendieck.HyperbolicCurves
