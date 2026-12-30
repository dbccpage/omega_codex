import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.ConjugateTowerZeros
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.TwistedDifferences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointDeduction.LargerGroup


namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem eq_of_fix_of_trivial_stabilizer_atEveryPrime (T : Pre0AtEveryPrime A) {O : Place (Qb p) T.KK} (hD : ∀ d, T.MapsPlaceTo₃ d O O → d = 1) {e e' : T.E}
    (h : FixAtEveryPrime T O e) (h' : FixAtEveryPrime T O e') (hg : glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = glAtEveryPrime (e' : ArithSemidirectProduct₂AtEveryPrime A)) : e = e' := by
  have h1 : ((e * e'⁻¹ : T.E) : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl ((e * e'⁻¹ : T.E) : ArithSemidirectProduct₂AtEveryPrime A).left :=
    SemidirectProduct.ext rfl (by simp [Subtype.ext hg])
  have h2 : ((e * e'⁻¹ : T.E) : ArithSemidirectProduct₂AtEveryPrime A).left ∈ T.D := by
    change SemidirectProduct.inl _ ∈ T.E
    rw [← h1]
    exact (e * e'⁻¹).2
  have h3 := hD _ ⟨h2, fun a => by
    rw [geometricAction_eq_act_inl_atEveryPrime T h2, show (⟨_, h2⟩ : T.E) = e * e'⁻¹ from Subtype.ext h1.symm, map_mul, RingAut.mul_apply, ← h,
      h' (T.act e'⁻¹ a), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl⟩
  rw [h3, map_one] at h1
  exact mul_inv_eq_one.mp (Subtype.ext h1)

theorem form_ab_left_eq_twisted_coboundary_atEveryPrime {T T1 : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T1.KK} (hc : IsConjugateTower₂AtEveryPrime T T1 f φ) {O : Place (Qb p) T.KK}
    {O1 : Place (Qb p) T1.KK} (hO : ∀ a, φ a ∈ O1.1 ↔ a ∈ O.1) (hD : ∀ d, T.MapsPlaceTo₃ d O O → d = 1) {z : PtAtEveryPrime M}
    (hz : z.Alg A) {a : Fin (M.d + 1) → ℂ_[p]} (hS : SectAtEveryPrime T.toPre0AtEveryPrime O z a) (hf : f ∈ M.V) :
    ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∀ e : T1.E, glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = (u : padicAbsGaloisGroup p) →
      FixAtEveryPrime T1.toPre0AtEveryPrime O1 e → ∀ j, form (z.c j) (M.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left) = (a j + form (z.c j) (M.ab f)) -
        chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • (a j + form (z.c j) (M.ab f)) := by
  obtain ⟨H, h1, h2⟩ := hS
  obtain ⟨U, hU, h3⟩ := hz
  have := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨H ⊓ U.subgroupOf (padicInertiaSubgroup p), inferInstance, fun u hu e e1 e2 j => ?_⟩
  obtain ⟨e0, a1, a2, a3, a4⟩ := h2 u hu.1
  have b0 : SemidirectProduct.inl f * ((SemidirectProduct.inl f)⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A) * SemidirectProduct.inl f) *
      (SemidirectProduct.inl f)⁻¹ = (e : ArithSemidirectProduct₂AtEveryPrime A) := by group
  let e' : T.E := ⟨_, (hc.2.2.1 _).mp (b0.symm ▸ e.2)⟩
  have b1 : e' = e0 := eq_of_fix_of_trivial_stabilizer_atEveryPrime T.toPre0AtEveryPrime hD (fun b => by rw [← hO, ← hO, ← hc.2.2.2.1 e' e b0.symm]; exact e2 _) a3
    (by rw [a2, ← e1]; simp [e', glAtEveryPrime])
  have b2 : (e : ArithSemidirectProduct₂AtEveryPrime A).left = f * (e0 : ArithSemidirectProduct₂AtEveryPrime A).left * (A.ρ1 (e0 : ArithSemidirectProduct₂AtEveryPrime A).right f)⁻¹ := by
    rw [← b0, ← b1]
    simp [e']
  obtain ⟨b3, b4⟩ := h3 (e0 : ArithSemidirectProduct₂AtEveryPrime A).right (by rw [show (((e0 : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = u from a2]; exact hu.2)
    f hf
  have b5 : (u : padicAbsGaloisGroup p) • (a j + form (z.c j) (M.ab f)) =
      (u : padicAbsGaloisGroup p) • a j + (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab f) := smul_add _ _ _
  rw [b2, (ab_mul_and_continuousOn_atEveryPrime M).1 _ (M.V.mul_mem hf a1) _ (M.V.inv_mem b3), (ab_mul_and_continuousOn_atEveryPrime M).1 _ hf _ a1, ab_inv₂_atEveryPrime M b3, form_apply_add,
    form_apply_add, form_apply_neg, a4, b4, show (((e0 : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = u from a2, b5]
  ring

theorem exists_conjugate_tower_zeros_near_place_atEveryPrime (h : InAtEveryPrime p) (h3 : PointClassEigensectionValuesAtEveryPrime p) (hls : LimitClassHasPlaceCocycleAtEveryPrime p) (T : PreAtEveryPrime A)
    (O : Place (Qb p) T.KK) (hD : ∀ d, T.MapsPlaceTo₃ d O O → d = 1) {z : PtAtEveryPrime M} (hz : z.Alg A) {a : Fin (M.d + 1) → ℂ_[p]}
    (hS : SectAtEveryPrime T.toPre0AtEveryPrime O z a) (hO : HasFormsOfLargerOrderAtEveryPrime T.toPre0AtEveryPrime O z) {z' : PtAtEveryPrime M'} (hz' : z'.Alg A) (hf' : M'.IsFull)
    (hle : M'.V ≤ M.V) (κ : Fin (M.d + 1) ↪ Fin (M'.d + 1)) (hfm : ∀ i, ∀ v ∈ M'.V, fmAtEveryPrime z' (κ i) v = fmAtEveryPrime z i v)
    (zn : ℕ → PtAtEveryPrime M') (e : ℕ → Fin (M'.d + 1) → ℕ) (𝒰 : Ultrafilter ℕ) (hsc : SclAtEveryPrime z' zn e)
    (hsh : Shr 𝒰 (Finset.univ.map κ : Finset _) e)
    (hnt : ZerosTendToPlaceWithExponents₂AtEveryPrime p (Finset.univ.map κ : Finset _) e 𝒰) {f : X.F} (hf : f ∈ M.V) :
    ∃ (T1 : PreAtEveryPrime A) (φ : T.KK ≃+* T1.KK) (g : Fin (M'.d + 1) → T1.KK) (B : Finset T1.KK) (U : Subgroup (padicInertiaSubgroup p))
      (io : ℕ → (T1.KK →+* z'.G.CC)) (x : ℕ → z'.G.CC) (q : ℕ → z'.G.De → X.F) (O1 : Place (Qb p) T1.KK),
      IsConjugateTower₂AtEveryPrime T T1 f φ ∧ DatAtEveryPrime T1.toPre0AtEveryPrime z' g B U ∧ (∃ i, g (κ i) ≠ 0) ∧
      (∀ a b, O1.1.valuation (φ a) < O1.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b) ∧
      TendsToPlace 𝒰 (fun N => io N) O1 ∧ TendsToPlace 𝒰 (fun N a => io N (φ a)) O ∧
      (∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClass₂AtEveryPrime T1.toPre0AtEveryPrime (onAtEveryPrime z' (zn N)) (fun j => (p : T1.KK) ^ e N j * g j) B U (io N) (x N) (q N)) ∧
      ∀ y, Tendsto x 𝒰 (𝓝 y) → y = ∑ i, z'.G.θ (κ i) * z'.G.io (a i + form (z.c i) (M.ab f)) := by
  obtain ⟨T1, φ, hc⟩ := exists_isConjugateTower₂_atEveryPrime h T f
  obtain ⟨O1, o1, o2, o3⟩ := exists_place_valuation_map_lt_iff φ hc.1 O
  obtain ⟨g, hg⟩ := Cm.exists_omZ_of_alg₂_atEveryPrime h T1 z' hz'
  have hw := (h.span X A M z hz).1
  have hw' := (h.span X A M' z' hz').1
  have t : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M.V, ∀ γ, T.IsFormOfHomomorphism M.V w γ → w ∈ WeightOneHomomorphismsAtEveryPrime A M'.V ∧ T1.IsFormOfHomomorphism M'.V w (φ γ) := fun w a1 γ a2 =>
    characterDifferential_restrict_atEveryPrime h.h.gal h.h.om T1 M.ex.1 a1 (characterDifferential_congr_atEveryPrime _ (((hc.2.2.2.2 M.V M.V w (fun v => w (f⁻¹ * v * f)) M.ex.1 fun v => ⟨⟨fun b => by
      simpa [mul_assoc] using M.V.mul_mem (M.V.mul_mem (M.V.inv_mem hf) b) hf, fun b =>
      M.V.mul_mem (M.V.mul_mem hf b) (M.V.inv_mem hf)⟩, congrArg w (by group)⟩).2.2 γ).mpr a2)
      fun v hv => BranchPointDeduction.weightOneForm_conj_atEveryPrime a1 hf hv) M'.ex.1 hle
  have t2 : ∀ i γ, T.IsFormOfHomomorphism M.V (fmAtEveryPrime z i) γ → g (κ i) = φ γ := fun i γ a1 =>
    characterDifferential_unique_atEveryPrime h.h.gal h.h.om T1 M'.ex.1 (t _ (hw i) γ a1).1 (characterDifferential_congr_atEveryPrime _ (hg _) (hfm i)) (t _ (hw i) γ a1).2
  obtain ⟨⟨i0, γ0, a1, a2⟩, w0, a3, g0, a4, a5⟩ := hO
  have h0 : g (κ i0) ≠ 0 := by rw [t2 i0 γ0 a1]; exact (map_ne_zero φ).mpr a2
  have h1 : ∃ l, ∀ j ∈ ((Finset.univ.map κ : Finset _) : Set _), O1.1.valuation (g j) < O1.1.valuation (g l) := by
    obtain ⟨b, hb⟩ := exists_eq_sum_of_mem_forms_atEveryPrime h.h h.span T1 z' hf' hz' hg ⟨w0, t w0 a3 g0 a4⟩
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => O1.1.valuation (g l)) Finset.univ_nonempty
    refine ⟨l, fun j hj => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨γ, hγ⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om T M.ex.1 (hw i)
    rw [t2 i γ hγ]
    refine ((o3 _ _).mpr (a5 i γ hγ)).trans_le ?_
    rw [hb]
    exact Valuation.map_sum_le _ fun l' _ => (place_valuation_const_mul_le O1 _ _).trans (hl l' (Finset.mem_univ _))
  obtain ⟨io, b1, b2, b3⟩ := hnt X A T1 M'.V z'.G g O1 M'.ex.1
    (fun j => characterDifferential_mem_atEveryPrime h.h.gal h.h.om T1 M'.ex.1 (hw' j) (hg j))
    ⟨κ i0, Finset.mem_map_of_mem κ (Finset.mem_univ i0), h0⟩ h1
  obtain ⟨B, U, hd⟩ := Cm.cm_dat_ex_atEveryPrime h T1 hz' hg fun e => h0 (congrFun e _)
  obtain ⟨x, hx⟩ := Eventually.choice (β := z'.G.CC)
    (b3.mono fun N c => Cm.exists_isZeroWithClass_scaled₂_atEveryPrime h h3 T1 hd (zn N) (e N) (hsc N) (io N) (b1 N) c)
  obtain ⟨q, hq⟩ := Eventually.choice (β := z'.G.De → X.F) hx
  refine ⟨T1, φ, g, B, U, io, x, q, O1, hc, hd, ⟨i0, h0⟩, o3, b2, fun a => (o2 a).symm.trans (b2 _), hq,
    fun y hy => ?_⟩
  obtain ⟨H, c1, c2⟩ := form_ab_left_eq_twisted_coboundary_atEveryPrime hc o1 hD hz hS hf
  rw [(hls X A T1 M' z' zn e _ 𝒰 g B U io x q y O1 (Function.extend κ (fun i => a i + form (z.c i) (M.ab f)) 0)
    hd hsc hsh b2 hy hq).2 H c1 fun u hu e1 d1 d2 d3 j hj => ?_, Finset.sum_map]
  · simp only [κ.injective.extend_apply]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    rw [κ.injective.extend_apply]
    exact (hfm i _ d1).trans (c2 u hu e1 d2 d3 i)

end

end AbsoluteGrothendieck.W82.G3
