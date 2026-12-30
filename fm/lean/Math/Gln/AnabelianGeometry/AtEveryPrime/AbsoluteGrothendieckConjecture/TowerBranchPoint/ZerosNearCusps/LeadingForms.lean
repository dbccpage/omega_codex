import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents


namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem exists_isConjugateTower₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (g : X.F) : ∃ (T' : PreAtEveryPrime A) (φ : T.KK ≃+* T'.KK), IsConjugateTower₂AtEveryPrime T T' g φ := by
  obtain ⟨T', φ, a1, a2, a3, a4, a5, -⟩ := h.h.conj X A T (SemidirectProduct.inl g)
  refine ⟨T', φ, a1, a2, a3, a4, fun V V' w w' hV hw => a5 V V' w w' hV fun v v' e => ?_⟩
  have e1 : v' = g * v * g⁻¹ := SemidirectProduct.inl_injective (by rw [e, map_mul, map_mul, map_inv])
  rw [e1, (hw v).2]
  refine ⟨(hw v).1, ?_⟩
  have e2 : chi p (1 : padicAbsGaloisGroup p) = 1 := by simp [chi]
  change _ = chi p (1 : padicAbsGaloisGroup p) * (1 : padicAbsGaloisGroup p) • w v
  rw [e2, one_mul]
  exact (one_smul (padicAbsGaloisGroup p) (w v)).symm

theorem exists_form_apply_eq_mul_of_mem_cyc_atEveryPrime (h : InAtEveryPrime p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {y y1 : X.F} (hy : y ∈ Cyc y1) (h1 : y1 ∈ V)
    (h2 : y ∈ V) : ∃ a : ℂ_[p], ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, w y = a * w y1 := by
  obtain ⟨a, ha⟩ := (h.pow X y1 y).1.mp hy
  exact ⟨_, fun w hw => by simpa using (h.pow X y1 y).2.2 a V w ha hV hw.1 hw.2.1 1 (by simpa using h1) h2⟩

theorem lead_of_valuation_lt₂_atEveryPrime (h : InAtEveryPrime p) (hwa : WeightOneFormsAlgebraicAtCuspsAtEveryPrime p) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}
    (s : StepAtEveryPrime z z') (hk : s.k = 0) (hz : z.Alg A) (hz' : z'.Alg A) {g : Fin (M'.d + 1) → T.KK}
    (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) {y : X.F} (hy : y ∈ M'.V) (hc : y ∈ Cusp X.x)
    (hkill : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M.V, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) (l : Fin (M'.d + 1))
    (hl : ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l)) : LeadAtEveryPrime T.toPre0AtEveryPrime O M'.V y := by
  have hV := Cm.step_V_eq_of_depth_zero_atEveryPrime s hk
  have hw := (h.span X A M' z' hz').1
  have h1 : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M'.V, ∀ γ, T.IsFormOfHomomorphism M'.V w γ → w y = 0 → O.1.valuation γ < O.1.valuation (g l) := by
    intro w a1 γ a2 a3
    obtain ⟨b, hb⟩ := (h.span X A M z hz).2 w (hV ▸ a1) (Or.inr (hkill w (hV ▸ a1) a3))
    have h5 := (characterDifferential_sum_atEveryPrime h.h.gal h.h.om T M'.ex.1 (fun j => hw (s.ι j)) (fun j => hg (s.ι j)) b Finset.univ).2
    rw [characterDifferential_unique_atEveryPrime h.h.gal h.h.om T M'.ex.1 a1 a2 (characterDifferential_congr_atEveryPrime _ h5 fun u hu => by
      rw [hb u (hV ▸ hu)]
      exact Finset.sum_congr rfl fun j _ => by rw [s.hc, ← s.hπ _ hu])]
    exact Valuation.map_sum_lt _ (ne_of_gt (zero_le.trans_lt (hl 0))) fun j _ => (place_valuation_const_mul_le O _ _).trans_lt (hl j)
  intro w a1 w' a2 γ γ' a3 a4 a5 a6
  obtain ⟨a, ha⟩ := hwa X A M'.V M'.ex.1 _ (hw l) y hy hc
  obtain ⟨a', ha'⟩ := hwa X A M'.V M'.ex.1 _ a2 y hy hc
  have h2 : a ≠ 0 := fun e => (h1 _ (hw l) _ (hg l) (by rw [ha, e, map_zero])).false
  have h3 : a' ≠ 0 := fun e => a6 (by rw [ha', e, map_zero])
  obtain ⟨b1, b2⟩ := characterDifferential_add_smul_atEveryPrime h.h.gal h.h.om T M'.ex.1 a2 (hw l) a4 (hg l) (-(a' / a))
  have h4 := h1 _ b1 _ b2 (by
    have : algebraMap (Qb p) ℂ_[p] a ≠ 0 := (map_ne_zero _).mpr h2
    simp only [ha', ha, map_neg, map_div₀]
    field_simp
    ring)
  refine (h1 w a1 γ a3 a5).trans_le (not_lt.mp fun h5 => ?_)
  have h6 := Valuation.map_sub_lt _ h4 h5
  rw [add_sub_cancel_left, place_valuation_const_mul O (neg_ne_zero.mpr (div_ne_zero h3 h2))] at h6
  exact h6.false

theorem lead_conj_of_conjugate_tower_atEveryPrime (h : InAtEveryPrime p) {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₂AtEveryPrime T T' f φ)
    {O : Place (Qb p) T.KK} {O' : Place (Qb p) T'.KK}
    (hO : ∀ a b, O'.1.valuation (φ a) < O'.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b)
    {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) (hn : ∀ v, f * v * f⁻¹ ∈ W ↔ v ∈ W) {y1 y : X.F} (h1 : y1 ∈ W)
    (h2 : y ∈ W) (hy : y ∈ Cyc y1) (hl : LeadAtEveryPrime T'.toPre0AtEveryPrime O' W y1) : LeadAtEveryPrime T.toPre0AtEveryPrime O W (f⁻¹ * y * f) := by
  intro w a1 w' a2 γ γ' a3 a4 a5 a6
  have t := fun w : X.F → ℂ_[p] => hc.2.2.2.2 W W w (fun v => w (f⁻¹ * v * f)) hW fun v => ⟨hn v, congrArg w (by group)⟩
  obtain ⟨a, ha⟩ := exists_form_apply_eq_mul_of_mem_cyc_atEveryPrime (A := A) h hW hy h1 h2
  have b1 := ha _ ((t w).2.1.mpr a1)
  have b2 := ha _ ((t w').2.1.mpr a2)
  refine (hO _ _).mp (hl _ ((t w).2.1.mpr a1) _ ((t w').2.1.mpr a2) _ _ (((t w).2.2 γ).mpr a3) (((t w').2.2 γ').mpr a4)
    ((mul_eq_zero.mp (b1.symm.trans a5)).resolve_left fun e => a6 ?_) fun e => a6 ?_)
  · rw [b2, e, zero_mul]
  · rw [b2, e, mul_zero]

end

end AbsoluteGrothendieck.W82.G3
