import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ZeroLimitPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ScaledFormData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ZeroCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.LargerGroup


section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints Filter Topology AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem exists_isConjugateTower_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (g : X.F) : ∃ (T' : PreAtEveryPrime A) (φ : T.KK ≃+* T'.KK), IsConjugateTowerAtEveryPrime T T' g φ := by
  obtain ⟨T', φ, a1, a2, a3, a4, a5, -⟩ := h.h.conj X A T (CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl g)
  refine ⟨T', φ, a1, a2, a3, a4, fun V V' w w' hV hw => a5 V V' w w' hV fun v v' e => ?_⟩
  have e1 : v' = g * v * g⁻¹ := CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl_injective (by rw [e, map_mul, map_mul, map_inv])
  rw [e1, (hw v).2]
  refine ⟨(hw v).1, ?_⟩
  have e2 : chi p (1 : padicAbsGaloisGroup p) = 1 := by simp [chi]
  change _ = chi p (1 : padicAbsGaloisGroup p) * (1 : padicAbsGaloisGroup p) • w v
  rw [e2, one_mul]
  exact (one_smul (padicAbsGaloisGroup p) (w v)).symm

theorem exists_form_eq_mul_of_mem_cyc_atEveryPrime (h : InAtEveryPrime p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {y y1 : X.F} (hy : y ∈ Cyc y1) (h1 : y1 ∈ V)
    (h2 : y ∈ V) : ∃ a : ℂ_[p], ∀ w ∈ WeightOneHoms₃AtEveryPrime A V, w y = a * w y1 := by
  obtain ⟨a, ha⟩ := (h.pow X y1 y).1.mp hy
  exact ⟨_, fun w hw => by simpa using (h.pow X y1 y).2.2 a V w ha hV hw.1 hw.2.1 1 (by simpa using h1) h2⟩

theorem lead_of_valuation_lt_atEveryPrime (h : InAtEveryPrime p) (hwa : WeightOneFormsAlgebraicAtCuspsAtEveryPrime p) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}
    (s : StepAtEveryPrime z z') (hk : s.k = 0) (hz : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A) (hz' : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z') A) {g : Fin (M'.d + 1) → T.KK}
    (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) {y : X.F} (hy : y ∈ M'.V) (hc : y ∈ Cusp X.x)
    (hkill : ∀ w ∈ WeightOneHoms₃AtEveryPrime A M.V, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) (l : Fin (M'.d + 1))
    (hl : ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l)) : LeadAtEveryPrime T.toPre0AtEveryPrime O M'.V y := by
  have hV := Cm.step_V_eq_of_depth_zero_atEveryPrime s hk
  have hw := (h.span X A M' z' hz').1
  have h1 : ∀ w ∈ WeightOneHoms₃AtEveryPrime A M'.V, ∀ γ, T.IsFormOfHom₃ M'.V w γ → w y = 0 → O.1.valuation γ < O.1.valuation (g l) := by
    intro w a1 γ a2 a3
    obtain ⟨b, hb⟩ := (h.span X A M z hz).2 w (hV ▸ a1) (Or.inr (hkill w (hV ▸ a1) a3))
    have h5 := (isDifferential_sum_atEveryPrime h.h.gal h.h.om T M'.ex.1 (fun j => hw (s.ι j)) (fun j => hg (s.ι j)) b Finset.univ).2
    rw [isDifferential_unique_atEveryPrime h.h.gal h.h.om T M'.ex.1 a1 a2 (isDifferential_congr_atEveryPrime _ h5 fun u hu => by
      rw [hb u (hV ▸ hu)]
      exact Finset.sum_congr rfl fun j _ => by rw [s.hc, ← s.hπ _ hu])]
    exact Valuation.map_sum_lt _ (ne_of_gt (zero_le.trans_lt (hl 0))) fun j _ => (place_valuation_const_mul_le O _ _).trans_lt (hl j)
  intro w a1 w' a2 γ γ' a3 a4 a5 a6
  obtain ⟨a, ha⟩ := hwa X A M'.V M'.ex.1 _ (hw l) y hy hc
  obtain ⟨a', ha'⟩ := hwa X A M'.V M'.ex.1 _ a2 y hy hc
  have h2 : a ≠ 0 := fun e => (h1 _ (hw l) _ (hg l) (by rw [ha, e, map_zero, mul_zero])).false
  have h3 : a' ≠ 0 := fun e => a6 (by rw [ha', e, map_zero, mul_zero])
  obtain ⟨b1, b2⟩ := isDifferential_add_smul_atEveryPrime h.h.gal h.h.om T M'.ex.1 a2 (hw l) a4 (hg l) (-(a' / a))
  have h4 := h1 _ b1 _ b2 (by
    have : algebraMap (Qb p) ℂ_[p] a ≠ 0 := (map_ne_zero _).mpr h2
    simp only [ha', ha, map_neg, map_div₀]
    field_simp
    ring)
  refine (h1 w a1 γ a3 a5).trans_le (not_lt.mp fun h5 => ?_)
  have h6 := Valuation.map_sub_lt _ h4 h5
  rw [add_sub_cancel_left, place_valuation_const_mul O (neg_ne_zero.mpr (div_ne_zero h3 h2))] at h6
  exact h6.false

theorem lead_conj_of_lead_conjugateTower_atEveryPrime (h : InAtEveryPrime p) {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTowerAtEveryPrime T T' f φ)
    {O : Place (Qb p) T.KK} {O' : Place (Qb p) T'.KK}
    (hO : ∀ a b, O'.1.valuation (φ a) < O'.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b)
    {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) (hn : ∀ v, f * v * f⁻¹ ∈ W ↔ v ∈ W) {y1 y : X.F} (h1 : y1 ∈ W)
    (h2 : y ∈ W) (hy : y ∈ Cyc y1) (hl : LeadAtEveryPrime T'.toPre0AtEveryPrime O' W y1) : LeadAtEveryPrime T.toPre0AtEveryPrime O W (f⁻¹ * y * f) := by
  intro w a1 w' a2 γ γ' a3 a4 a5 a6
  have t := fun w : X.F → ℂ_[p] => hc.2.2.2.2 W W w (fun v => w (f⁻¹ * v * f)) hW fun v => ⟨hn v, congrArg w (by group)⟩
  obtain ⟨a, ha⟩ := exists_form_eq_mul_of_mem_cyc_atEveryPrime (A := A) h hW hy h1 h2
  have b1 := ha _ ((t w).2.1.mpr a1)
  have b2 := ha _ ((t w').2.1.mpr a2)
  refine (hO _ _).mp (hl _ ((t w).2.1.mpr a1) _ ((t w').2.1.mpr a2) _ _ (((t w).2.2 γ).mpr a3) (((t w').2.2 γ').mpr a4)
    ((mul_eq_zero.mp (b1.symm.trans a5)).resolve_left fun e => a6 ?_) fun e => a6 ?_)
  · rw [b2, e, zero_mul]
  · rw [b2, e, mul_zero]

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.G3

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints Filter Topology AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem eq_of_fix_of_gl_eq_atEveryPrime (T : Pre0AtEveryPrime A) {O : Place (Qb p) T.KK} (hD : ∀ d, T.GaussTowerMapsPlace d O O → d = 1) {e e' : T.E}
    (h : FixAtEveryPrime T O e) (h' : FixAtEveryPrime T O e') (hg : glAtEveryPrime (e : CrossedProductGroupAtEveryPrime A) = glAtEveryPrime (e' : CrossedProductGroupAtEveryPrime A)) : e = e' := by
  have h1 : ((e * e'⁻¹ : T.E) : CrossedProductGroupAtEveryPrime A) = CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl ((e * e'⁻¹ : T.E) : CrossedProductGroupAtEveryPrime A).left :=
    CrossedProductTowers.CrossedProductGroupAtEveryPrime.ext rfl (by simp [Subtype.ext hg])
  have h2 : ((e * e'⁻¹ : T.E) : CrossedProductGroupAtEveryPrime A).left ∈ T.D := by
    change CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl _ ∈ T.E
    rw [← h1]
    exact (e * e'⁻¹).2
  have h3 := hD _ ⟨h2, fun a => by
    rw [extendedAction_eq_act_of_mem_geomGroup_atEveryPrime T h2, show (⟨_, h2⟩ : T.E) = e * e'⁻¹ from Subtype.ext h1.symm, map_mul, RingAut.mul_apply, ← h,
      h' (T.act e'⁻¹ a), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl⟩
  rw [h3, map_one] at h1
  exact mul_inv_eq_one.mp (Subtype.ext h1)

theorem exists_section_coboundary_eq_atEveryPrime {T T1 : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T1.KK} (hc : IsConjugateTowerAtEveryPrime T T1 f φ) {O : Place (Qb p) T.KK}
    {O1 : Place (Qb p) T1.KK} (hO : ∀ a, φ a ∈ O1.1 ↔ a ∈ O.1) (hD : ∀ d, T.GaussTowerMapsPlace d O O → d = 1) {z : PtAtEveryPrime M}
    (hz : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A) {a : Fin (M.d + 1) → ℂ_[p]} (hS : SectAtEveryPrime T.toPre0AtEveryPrime O z a) (hf : f ∈ M.V) :
    ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∀ e : T1.E, glAtEveryPrime (e : CrossedProductGroupAtEveryPrime A) = (u : padicAbsGaloisGroup p) →
      FixAtEveryPrime T1.toPre0AtEveryPrime O1 e → ∀ j, form (z.c j) (M.ab (e : CrossedProductGroupAtEveryPrime A).left) = (a j + form (z.c j) (M.ab f)) -
        chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • (a j + form (z.c j) (M.ab f)) := by
  obtain ⟨H, h1, h2⟩ := hS
  obtain ⟨U, hU, h3⟩ := hz
  have := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨H ⊓ U.subgroupOf (padicInertiaSubgroup p), inferInstance, fun u hu e e1 e2 j => ?_⟩
  obtain ⟨e0, a1, a2, a3, a4⟩ := h2 u hu.1
  have b0 : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl f * ((CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl f)⁻¹ * (e : CrossedProductGroupAtEveryPrime A) * CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl f) *
      (CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl f)⁻¹ = (e : CrossedProductGroupAtEveryPrime A) := by group
  let e' : T.E := ⟨_, (hc.2.2.1 _).mp (b0.symm ▸ e.2)⟩
  have b1 : e' = e0 := eq_of_fix_of_gl_eq_atEveryPrime T.toPre0AtEveryPrime hD (fun b => by rw [← hO, ← hO, ← hc.2.2.2.1 e' e b0.symm]; exact e2 _) a3
    (by rw [a2, ← e1]; simp [e', glAtEveryPrime])
  have b2 : (e : CrossedProductGroupAtEveryPrime A).left = f * (e0 : CrossedProductGroupAtEveryPrime A).left * (A.ρ1 (e0 : CrossedProductGroupAtEveryPrime A).right f)⁻¹ := by
    rw [← b0, ← b1]
    simp [e']
  obtain ⟨b3, b4⟩ := h3 (e0 : CrossedProductGroupAtEveryPrime A).right (by rw [show (((e0 : CrossedProductGroupAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = u from a2]; exact hu.2)
    f hf
  have b5 : (u : padicAbsGaloisGroup p) • (a j + form (z.c j) (M.ab f)) =
      (u : padicAbsGaloisGroup p) • a j + (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab f) := smul_add _ _ _
  rw [b2, (ab_mul_and_continuousOn_atEveryPrime M).1 _ (M.V.mul_mem hf a1) _ (M.V.inv_mem b3), (ab_mul_and_continuousOn_atEveryPrime M).1 _ hf _ a1, ab_inv₂_atEveryPrime M b3, form_apply_add,
    form_apply_add, form_apply_neg, a4, b4, show (((e0 : CrossedProductGroupAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = u from a2, b5]
  ring

theorem exists_conjugateTower_zeros_class_limit_atEveryPrime (h : InAtEveryPrime p) (h3 : PointClassEigensectionValuesAtEveryPrime p) (hls : LimitClassHasPlaceCocycleAtEveryPrime p) (T : PreAtEveryPrime A)
    (O : Place (Qb p) T.KK) (hD : ∀ d, T.GaussTowerMapsPlace d O O → d = 1) {z : PtAtEveryPrime M} (hz : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A) {a : Fin (M.d + 1) → ℂ_[p]}
    (hS : SectAtEveryPrime T.toPre0AtEveryPrime O z a) (hO : HasLargerOrderAtPlaceAtEveryPrime T.toPre0AtEveryPrime O z) {z' : PtAtEveryPrime M'} (hz' : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z') A) (hf' : M'.IsFull)
    (hle : M'.V ≤ M.V) (κ : Fin (M.d + 1) ↪ Fin (M'.d + 1)) (hfm : ∀ i, ∀ v ∈ M'.V, fmAtEveryPrime z' (κ i) v = fmAtEveryPrime z i v)
    (zn : ℕ → PtAtEveryPrime M') (e : ℕ → Fin (M'.d + 1) → ℕ) (𝒰 : Ultrafilter ℕ) (hsc : SclAtEveryPrime z' zn e)
    (hsh : Shr 𝒰 (Finset.univ.map κ : Finset _) e)
    (hnt : ZerosTendToPlaceWithExponentsAtEveryPrime p (Finset.univ.map κ : Finset _) e 𝒰) {f : X.F} (hf : f ∈ M.V) :
    ∃ (T1 : PreAtEveryPrime A) (φ : T.KK ≃+* T1.KK) (g : Fin (M'.d + 1) → T1.KK) (B : Finset T1.KK) (U : Subgroup (padicInertiaSubgroup p))
      (io : ℕ → (T1.KK →+* z'.G.CC)) (x : ℕ → z'.G.CC) (q : ℕ → z'.G.De → X.F) (O1 : Place (Qb p) T1.KK),
      IsConjugateTowerAtEveryPrime T T1 f φ ∧ DatAtEveryPrime T1.toPre0AtEveryPrime z' g B U ∧ (∃ i, g (κ i) ≠ 0) ∧
      (∀ a b, O1.1.valuation (φ a) < O1.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b) ∧
      TendsToPlace 𝒰 (fun N => io N) O1 ∧ TendsToPlace 𝒰 (fun N a => io N (φ a)) O ∧
      (∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClassAtEveryPrime T1.toPre0AtEveryPrime (onAtEveryPrime z' (zn N)) (fun j => (p : T1.KK) ^ e N j * g j) B U (io N) (x N) (q N)) ∧
      ∀ y, Tendsto x 𝒰 (𝓝 y) → y = ∑ i, z'.G.θ (κ i) * z'.G.io (a i + form (z.c i) (M.ab f)) := by
  obtain ⟨T1, φ, hc⟩ := exists_isConjugateTower_atEveryPrime h T f
  obtain ⟨O1, o1, o2, o3⟩ := exists_place_valuation_map_lt_iff φ hc.1 O
  obtain ⟨g, hg⟩ := Cm.exists_omZ_of_alg_atEveryPrime h T1 z' hz'
  have hw := (h.span X A M z hz).1
  have hw' := (h.span X A M' z' hz').1
  have t : ∀ w ∈ WeightOneHoms₃AtEveryPrime A M.V, ∀ γ, T.IsFormOfHom₃ M.V w γ → w ∈ WeightOneHoms₃AtEveryPrime A M'.V ∧ T1.IsFormOfHom₃ M'.V w (φ γ) := fun w a1 γ a2 =>
    isDifferential_restrict_atEveryPrime h.h.gal h.h.om T1 M.ex.1 a1 (isDifferential_congr_atEveryPrime _ (((hc.2.2.2.2 M.V M.V w (fun v => w (f⁻¹ * v * f)) M.ex.1 fun v => ⟨⟨fun b => by
      simpa [mul_assoc] using M.V.mul_mem (M.V.mul_mem (M.V.inv_mem hf) b) hf, fun b =>
      M.V.mul_mem (M.V.mul_mem hf b) (M.V.inv_mem hf)⟩, congrArg w (by group)⟩).2.2 γ).mpr a2)
      fun v hv => LargerGroup.wk_apply_conj_atEveryPrime a1 hf hv) M'.ex.1 hle
  have t2 : ∀ i γ, T.IsFormOfHom₃ M.V (fmAtEveryPrime z i) γ → g (κ i) = φ γ := fun i γ a1 =>
    isDifferential_unique_atEveryPrime h.h.gal h.h.om T1 M'.ex.1 (t _ (hw i) γ a1).1 (isDifferential_congr_atEveryPrime _ (hg _) (hfm i)) (t _ (hw i) γ a1).2
  obtain ⟨⟨i0, γ0, a1, a2⟩, w0, a3, g0, a4, a5⟩ := hO
  have h0 : g (κ i0) ≠ 0 := by rw [t2 i0 γ0 a1]; exact (map_ne_zero φ).mpr a2
  have h1 : ∃ l, ∀ j ∈ ((Finset.univ.map κ : Finset _) : Set _), O1.1.valuation (g j) < O1.1.valuation (g l) := by
    obtain ⟨b, hb⟩ := form_eq_sum_point_differentials_atEveryPrime h.h h.span T1 z' hf' hz' hg ⟨w0, t w0 a3 g0 a4⟩
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => O1.1.valuation (g l)) Finset.univ_nonempty
    refine ⟨l, fun j hj => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨γ, hγ⟩ := exists_isDifferential_atEveryPrime h.h.gal h.h.om T M.ex.1 (hw i)
    rw [t2 i γ hγ]
    refine ((o3 _ _).mpr (a5 i γ hγ)).trans_le ?_
    rw [hb]
    exact Valuation.map_sum_le _ fun l' _ => (place_valuation_const_mul_le O1 _ _).trans (hl l' (Finset.mem_univ _))
  obtain ⟨io, b1, b2, b3⟩ := hnt X A T1 M'.V z'.G g O1 M'.ex.1
    (fun j => mem_fixedField_of_isDifferential_atEveryPrime h.h.gal h.h.om T1 M'.ex.1 (hw' j) (hg j))
    ⟨κ i0, Finset.mem_map_of_mem κ (Finset.mem_univ i0), h0⟩ h1
  obtain ⟨B, U, hd⟩ := Cm.cm_dat_ex_atEveryPrime h T1 hz' hg fun e => h0 (congrFun e _)
  obtain ⟨x, hx⟩ := Eventually.choice (β := z'.G.CC)
    (b3.mono fun N c => Cm.exists_isZeroWithClass_scaled_atEveryPrime h h3 T1 hd (zn N) (e N) (hsc N) (io N) (b1 N) c)
  obtain ⟨q, hq⟩ := Eventually.choice (β := z'.G.De → X.F) hx
  refine ⟨T1, φ, g, B, U, io, x, q, O1, hc, hd, ⟨i0, h0⟩, o3, b2, fun a => (o2 a).symm.trans (b2 _), hq,
    fun y hy => ?_⟩
  obtain ⟨H, c1, c2⟩ := exists_section_coboundary_eq_atEveryPrime hc o1 hD hz hS hf
  rw [(hls X A T1 M' z' zn e _ 𝒰 g B U io x q y O1 (Function.extend κ (fun i => a i + form (z.c i) (M.ab f)) 0)
    hd hsc hsh b2 hy hq).2 H c1 fun u hu e1 d1 d2 d3 j hj => ?_, Finset.sum_map]
  · simp only [κ.injective.extend_apply]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    rw [κ.injective.extend_apply]
    exact (hfm i _ d1).trans (c2 u hu e1 d2 d3 i)

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.G3

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints Filter Topology AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M1 M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} {z' : PtAtEveryPrime M'}
  {j : M1.B →ₗ[ℤ_[p]] M.B} {ι : Fin (M.d + 1) ≃ Fin (M1.d + 1)} {φ : z.G.CC ≃+* z1.G.CC}

theorem ab_eq_zero_of_mem_cusp_of_cuspY_atEveryPrime (h : InAtEveryPrime p) (hs : SubAtEveryPrime z z1 j ι φ) (hz : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z) A) {c : Fin X.n} {t y : X.F} {U : Subgroup X.F}
    (hY : IsCuspGeneratorAtLevelAtEveryPrime M c t y U) (y1 : X.F) (h1 : y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ M1.V) : M1.ab y1 = 0 := by
  obtain ⟨a, ha⟩ := exists_form_eq_mul_of_mem_cyc_atEveryPrime (A := A) h M.ex.1 (y := y1) (hY.2.2.1 ▸ ⟨h1.1, hY.2.1 (hs.1 h1.2)⟩) hY.2.2.2.1 (hs.1 h1.2)
  refine Cm.cm_beta_inj_atEveryPrime h.h.cl z1 ?_
  rw [sub_beta_eq_map_atEveryPrime hs, ← hs.2.1 _ h1.2, map_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := ha _ ((h.span X A M z hz).1 i)
  simp only [hY.2.2.2.2] at this
  rw [this]
  simp [form]

theorem exists_cuspF_comp_symm_atEveryPrime (h : InAtEveryPrime p) (A : ArithAtEveryPrime X) (hs : SubAtEveryPrime z z1 j ι φ) {c : Fin X.n} {t y y1 : X.F} {U U1 : Subgroup X.F}
    (hY : IsCuspGeneratorAtLevelAtEveryPrime M c t y U) (hY1 : IsCuspGeneratorAtLevelAtEveryPrime M1 c t y1 U1) {α : Fin (M.d + 1) → ℂ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
    (hα : CuspCocycleIsCoboundaryAtEveryPrime z y α H) : ∃ H', CuspCocycleIsCoboundaryAtEveryPrime z1 y1 (α ∘ ι.symm) H' := by
  obtain ⟨U2, hU2, -⟩ := (h.h.cl X M z).2.2.2.2.2.2.2.1
  refine ⟨H ⊓ U2, hα.1.inter hU2.1, fun σ hσ v hv h1 i => ?_⟩
  obtain ⟨i, rfl⟩ := ι.surjective i
  rw [Function.comp_apply, ι.symm_apply_apply]
  refine (sub_form_apply_eq_atEveryPrime hs i v hv).trans (hα.2 σ hσ.1 v (hs.1 hv) ?_ i)
  have hI : y1 ∈ Cyc (t * X.x c * t⁻¹) := (hY1.2.2.1 ▸ self_cyc y1 : y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ U1).1
  have h2 : y1 ∈ Cyc y := hY.2.2.1 ▸ ⟨hI, hY.2.1 (hs.1 hY1.2.2.2.1)⟩
  let σ1 : A.G1 := ⟨_, (A.mem σ).mp σ.2⟩
  have hc : Continuous (X.ρ σ) := by
    rw [← A.res σ σ1 rfl]
    exact A.cont.comp (continuous_const.prodMk continuous_id)
  have h3 : v * X.ρ σ y1 * v⁻¹ ∈ Cyc (v * X.ρ σ y * v⁻¹) :=
    conj_mem_cyc_conj_of_mem₄ v (map_mem_cyc_map₂ (X.ρ σ).toMonoidHom hc h2)
  have h4 : v * X.ρ σ y1 * v⁻¹ ∈ Cyc (t * X.x c * t⁻¹) :=
    (hY1.2.2.1 ▸ h1 : _ ∈ Cyc (t * X.x c * t⁻¹) ⊓ U1).1
  have h5 := (h.cen X c t _ h4 (conj_ne_one_of_ne_one_atEveryPrime ((map_ne_one_iff _ (X.ρ σ).injective).mpr (Cm.cm_y_ne_atEveryPrime h hY1).1))).2.1 _ h3
  rw [hY.2.2.1]
  exact ⟨h5 (self_cyc _), hY.2.1 (M.V.mul_mem (M.V.mul_mem (hs.1 hv) ((hU2.2.2.1 σ hσ.2 y).mpr hY.2.2.2.1))
    (M.V.inv_mem (hs.1 hv)))⟩

theorem exists_cusp_classes_tendsto_atEveryPrime (h : InAtEveryPrime p) (hei : VanishingCuspClassAtEveryPrime p) (hn : 2 ≤ X.n) (s : StepAtEveryPrime z1 z') (hk : s.k = 0) (hz1 : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z1) A)
    (hz' : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z') A) {c : Fin X.n} {t y1 : X.F} (hY1 : IsCuspGeneratorAtLevelAtEveryPrime M1 c t y1 M1.V) (hY' : IsCuspGeneratorAtLevelAtEveryPrime M' c t y1 M1.V)
    {α : Fin (M1.d + 1) → ℂ_[p]} {H : Subgroup (padicInertiaSubgroup p)} (hα : CuspCocycleIsCoboundaryAtEveryPrime z1 y1 α H) :
    ∃ x : ℕ → z'.G.CC, (∀ N, (s.pt N).Cl (x N) ∧ (s.pt N).eta (x N) = 0) ∧ Tendsto x atTop (𝓝 (s.φ (linAtEveryPrime z1 α))) := by
  classical
  obtain ⟨a, H', ha⟩ := (hei X A M' z' c t y1 _ hn hz' hY').1
  have hV := Cm.step_V_eq_of_depth_zero_atEveryPrime s hk
  have h1 : a ∘ s.ι = α := ((hei X A M1 z1 c t y1 _ hn hz1 hY1).2 α H hα).1 _ H' ⟨ha.1, fun σ hσ v hv h2 i => by
    rw [s.hπ v (hV ▸ hv), ← s.hc]
    exact ha.2 σ hσ v (hV ▸ hv) h2 _⟩
  refine ⟨fun N => linAtEveryPrime (s.pt N) fun l => (p : ℂ_[p]) ^ Cm.cm_ex (Set.range s.ι) N l * a l, fun N =>
    ⟨((hei X A M' (s.pt N) c t y1 _ hn (algebraic_point_scale_atEveryPrime z' _ N hz') hY').2 _ H' ⟨ha.1, fun σ hσ v hv h2 l => ?_⟩).2.1,
      Cm.cm_eta_lin_atEveryPrime h _ _⟩, ?_⟩
  · have h3 : ∀ (u : padicAbsGaloisGroup p) (k : ℕ) (b : ℂ_[p]), u • ((p : ℂ_[p]) ^ k * b) = (p : ℂ_[p]) ^ k * u • b :=
      fun u k b => by
        change MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] u _ = _
        rw [map_mul, map_pow, map_natCast]
        rfl
    rw [Cm.cm_scale_c_atEveryPrime, W77.form_smul, ha.2 σ hσ v hv h2 l, h3]
    ring
  · have h2 : s.φ (linAtEveryPrime z1 α) = ∑ l, z'.G.θ l * z'.G.io (if l ∈ Set.range s.ι then a l else 0) := by
      rw [linAtEveryPrime, map_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map s.ι)) fun l _ hl => by
        rw [if_neg (by simpa using hl), map_zero, mul_zero], Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, if_pos ⟨i, rfl⟩, ← h1]; rfl
    rw [h2]
    refine tendsto_finsetSum _ fun l _ => Tendsto.const_mul _ (((continuous_gaussField_io z'.G).tendsto _).comp ?_)
    unfold Cm.cm_ex
    by_cases hl : l ∈ Set.range s.ι
    · simp [hl]
    · simp only [if_neg hl]
      have h3 : ‖(p : ℂ_[p])‖ < 1 := by
        rw [← z'.G.io_norm, map_natCast, z'.G.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h3).mul_const (a l)

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.G3

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints Filter Topology AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' M'' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z'' : PtAtEveryPrime M''}

theorem exists_eventually_fine_scale_atEveryPrime (h : InAtEveryPrime p) (s : StepAtEveryPrime z z') (s' : StepAtEveryPrime z' z'') : ∃ μ C : ℕ → ℝ, Tendsto μ atTop (𝓝 0) ∧ ∀ N,
    0 < μ N ∧ ∀ m, 0 < m → m ≤ μ N → ∀ᶠ N' in (hyperfilter ℕ : Filter ℕ), ((scaledSecondStepAtEveryPrime s s' N).scale N').Fine m (C N) := by
  choose μ C h1 h2 using fun N => Cm.cm_fine_atEveryPrime h.h.step (scaledSecondStepAtEveryPrime s s' N)
  refine ⟨fun N => min (μ N) (1 / ((N : ℝ) + 1)), C, ?_, fun N => ⟨lt_min (h1 N) Nat.one_div_pos_of_nat,
    fun m a b => (h2 N m a (b.trans (min_le_left _ _))).filter_mono Nat.hyperfilter_le_atTop⟩⟩
  exact squeeze_zero (fun N => (lt_min (h1 N) Nat.one_div_pos_of_nat).le) (fun N => min_le_right _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_class_limit_two_steps_atEveryPrime (h : InAtEveryPrime p) (s : StepAtEveryPrime z z') (s' : StepAtEveryPrime z' z'') (x : ℕ → z''.G.CC)
    (hx : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), ((scaledSecondStepAtEveryPrime s s' (unpairFst n)).pt (unpairSnd n)).Cl (x n)) :
    ∃ κ : z.G.CC, Tendsto x iteratedHyperfilter (𝓝 (s'.φ (s.φ κ))) ∧ ∀ᶠ n in (iteratedHyperfilter : Filter ℕ),
      isClassOverSetAtEveryPrime ((scaledSecondStepAtEveryPrime s s' (unpairFst n)).scale (unpairSnd n))
        (isClassOverSetAtEveryPrime (z' := s.pt (unpairFst n)) (s.scale (unpairFst n)) fun a : z.G.CC => a = κ) (x n) := by
  obtain ⟨μ, C, h1, h2⟩ := exists_eventually_fine_scale_atEveryPrime h s s'
  obtain ⟨μ0, C0, h0, hF⟩ := Cm.cm_fine_atEveryPrime h.h.step s
  have hW := tendsto_unpairFst_hyperfilter.mono_right Nat.hyperfilter_le_atTop
  have h3 : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), ((scaledSecondStepAtEveryPrime s s' (unpairFst n)).scale (unpairSnd n)).Fine (μ (unpairFst n)) (C (unpairFst n)) :=
    (eventually_iteratedHyperfilter_unpair_iff fun N N' _ => ((scaledSecondStepAtEveryPrime s s' N).scale N').Fine (μ N) (C N)).mpr
      (Eventually.of_forall fun N => (h2 N).2 _ (h2 N).1 le_rfl)
  have h4 : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), ∃ y : z'.G.CC, (s.pt (unpairFst n)).Cl y ∧ ‖x n - s'.φ y‖ ≤ μ (unpairFst n) := by
    filter_upwards [hx, h3] with n a b
    obtain ⟨y, c, d⟩ := b.2.2.2.1 _ a
    exact ⟨y, c.1, d⟩
  obtain ⟨y, hy⟩ := h4.choice
  obtain ⟨κ, -, k2, k3⟩ := Cm.exists_limit_class_eventually_clu_atEveryPrime h.h.cl s h0 iteratedHyperfilter (fun n => (unpairFst n)) (fun m a b => hW.eventually (hF m a b)) y
    (hy.mono fun n a => a.1)
  refine ⟨κ, ?_, ?_⟩
  · have hφ : Continuous s'.φ := (AddMonoidHomClass.isometry_of_norm s'.φ s'.φ_norm).continuous
    have h5 : Tendsto (fun n => x n - s'.φ (y n)) iteratedHyperfilter (𝓝 0) :=
      squeeze_zero_norm' (hy.mono fun n a => a.2) (h1.comp hW)
    simpa using h5.add ((hφ.tendsto _).comp k2)
  · filter_upwards [hx, h3, hy, k3] with n a b c d
    exact ⟨a, y n, ⟨c.1, κ, rfl, d⟩, Cm.clu_of_norm_sub_le_atEveryPrime _ b a c.1 c.2⟩

theorem exists_valuation_lt_of_constant_classes_atEveryPrime (h : InAtEveryPrime p) (hef : PointFormValueAtZeroAtEveryPrime p) (hr : ThirdPartStatementAtEveryPrime p) (s : StepAtEveryPrime z z') (s' : StepAtEveryPrime z' z'') (hz' : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z') A)
    (hz'' : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z'') A) (T : PreAtEveryPrime A) {g : Fin (M''.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z'' g) (h0 : ∃ j, g (s'.ι j) ≠ 0)
    (io : ℕ → (T.KK →+* z''.G.CC)) (x : ℕ → z''.G.CC) (q : ℕ → z''.G.De → X.F) (O : Place (Qb p) T.KK)
    (hO : TendsToPlace iteratedHyperfilter (fun n => io n) O) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ᶠ n in (iteratedHyperfilter : Filter ℕ), P (unpairFst n) (unpairSnd n) n)
    (hP' : ∀ N N' n, P N N' n → IsPtAtEveryPrime T.toPre0AtEveryPrime M''.V z''.G (io n) (q n) ∧
      ((scaledSecondStepAtEveryPrime s s' N).pt N').eta (x n) = - z''.G.hy (fun δ => M''.ab (q n δ)) ∧ ((scaledSecondStepAtEveryPrime s s' N).pt N').Cl (x n) ∧
      ∃ κ, ((scaledSecondStepAtEveryPrime s s' N).scale N').Par (x n) κ ∧ (s.pt N).eta κ = 0) :
    ∃ l, ∀ j, O.1.valuation (g (s'.ι j)) < O.1.valuation (g l) := by
  obtain ⟨μ, C, -, h2⟩ := exists_eventually_fine_scale_atEveryPrime h s s'
  have h1 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∃ l ∈ (Set.univ : Set (Fin (M''.d + 1))), g l ≠ 0 ∧ ∀ j,
      Tendsto (fun N' => ‖io (Nat.pair N N') (g (s'.ι j) / g l)‖) (hyperfilter ℕ) (𝓝 0) := by
    filter_upwards [(eventually_iteratedHyperfilter_unpair_iff P).mp hP] with N a
    have a := a.mono fun N' b => hP' _ _ _ b
    obtain ⟨b1, b2, -⟩ := Cm.cm_dat_atEveryPrime h T hz'' hg (z''.scale (unscaledFormIndicesAtEveryPrime s s') N) _ (Cm.cm_scale_c_atEveryPrime z'' _ N)
    have b3 := Cm.cm_E_lim_atEveryPrime (scaledSecondStepAtEveryPrime s s' N) (h2 N).1 _ id (h2 N).2 (fun N' => x (Nat.pair N N')) 0 (a.mono fun _ b => b.2.2)
    rcases hr X A T M' M'' _ _ (scaledSecondStepAtEveryPrime s s' N) _ (hyperfilter ℕ) (fun N' => io (Nat.pair N N'))
      (fun N' => q (Nat.pair N N')) (algebraic_point_scale_atEveryPrime z' _ N hz') b1 b2 (h0.imp fun j hj e => hj (by
        have := congrArg O.1.valuation e
        rwa [place_valuation_prime_pow_mul, map_zero, Valuation.zero_iff] at this)) Nat.hyperfilter_le_atTop (a.mono fun N' b => ⟨b.1, fun k => by
        simp only [Cm.ept_eq_neg_E_atEveryPrime (onAtEveryPrime (onAtEveryPrime z'' (z''.scale (unscaledFormIndicesAtEveryPrime s s') N)) ((scaledSecondStepAtEveryPrime s s' N).pt N')) b.2.1, mul_neg,
          Finset.sum_neg_distrib, neg_eq_zero]
        exact ((h.h.cl X M'' ((scaledSecondStepAtEveryPrime s s' N).pt N')).2.2.2.2.2.2.2.2 _ b.2.2.1).2.1 k⟩)
      with ⟨io0, q0, -, ⟨j, k, c1⟩, c2⟩ | ⟨-, O', c1, l, c2⟩
    · have c4 := tendsto_nhds_unique (c2 j k) ((b3 j k).neg.congr' (a.mono fun N' b =>
        (Cm.ept_eq_neg_E_atEveryPrime (onAtEveryPrime (onAtEveryPrime z'' (z''.scale (unscaledFormIndicesAtEveryPrime s s') N)) ((scaledSecondStepAtEveryPrime s s' N).pt N')) b.2.1 _ _).symm))
      exact absurd (by simpa [GF.frm] using c4) c1
    · simp only [place_valuation_prime_pow_mul] at c2
      exact ⟨l, trivial, ((valuation_lt_iff_valuation_div_lt_one _ _ _).mp (c2 0)).1, fun j => (c1 _).mp ((valuation_lt_iff_valuation_div_lt_one _ _ _).mp (c2 j)).2⟩
  obtain ⟨l, -, hl⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp h1
  exact ⟨l, fun j => (valuation_lt_iff_valuation_div_lt_one _ _ _).mpr ⟨hl.exists.choose_spec.1, (hO _).mpr
    (tendsto_iteratedHyperfilter_of_eventually (f := fun n => ‖io n (g (s'.ι j) / g l)‖) (hl.mono fun N a => a.2 j))⟩⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.G3

end
