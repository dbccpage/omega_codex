import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnitProducts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ConstantNormalization
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace ConstantReductionOnComponent
theorem exists_const_of_no_pole {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (hF : IsFunField K L) (g : L)
    (h : ∀ W : HPlace K L, g ∈ W.1) : ∃ c : K, g = algebraMap K L c := by
  obtain ⟨-, -, -, h1, -⟩ := PadicSections.V.CBaseT_base K L hF
  have hin : ∀ x : L, (∀ W : HPlace K L, x ∈ W.1) → x ∈ LSp (0 : HDiv K L) := fun x hx =>
    PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 fun V t _ => by
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
      exact (V.1.valuation_le_one_iff x).2 (hx V)
  have h1m : (1 : L) ∈ LSp (0 : HDiv K L) := hin 1 fun W => W.1.one_mem
  have hne : (⟨1, h1m⟩ : LSp (0 : HDiv K L)) ≠ 0 := fun h0 => one_ne_zero (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨g, hin g h⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]
theorem sum_divisor_indicator_eq {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {r : ℕ}
    (Q : Fin (r + 1) → Ω → HPlace Ω F) (m : DiscPoint b r →₀ ℤ) (Pr : HPlace Ω F → Prop) :
    (DiscPointDivisor Q m).sum (fun P n => if Pr P then n else 0) =
      ∑ p ∈ m.support, m p * ((if Pr (Q p.1.1 p.1.2) then 1 else 0) - (if Pr (Q p.1.1 0) then 1 else 0)) := by
  let φ : HDiv Ω F →+ ℤ := Finsupp.liftAddHom fun P => if Pr P then AddMonoidHom.id ℤ else 0
  have hφ : ∀ E : HDiv Ω F, φ E = E.sum (fun P n => if Pr P then n else 0) := by
    intro E
    simp only [φ, Finsupp.liftAddHom_apply]
    apply Finsupp.sum_congr
    intro P _
    split_ifs <;> simp
  rw [← hφ, DiscPointDivisor, Finsupp.linearCombination_apply, map_finsuppSum]
  simp only [Finsupp.sum, map_zsmul, map_sub, φ, Finsupp.liftAddHom_apply_single, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  split_ifs <;> simp
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
theorem disc_eq_of_over (hM2 : M2) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) (P : HPlace Ω F) (w : M.SpecialFibrePlace)
    (h1 : M.PlaceReducesTo₂ P (X.w j)) (h2 : M.PlaceReducesTo₂ P w) : w = X.w j :=
  (X.pl.2.2.2 j).1.1 w ((((hM2 l Ω κ F b M).2.2 (X.w j)).2.1 P w h1).1 h2)
theorem mem_place_of_off_discs (hM2 : M2) (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q)
    (m : DiscPoint b r →₀ ℤ) (f : F) (hDv : IsPrincipalDivisorOf f (DiscPointDivisor Q m)) (w : M.SpecialFibrePlace) (hw : ∀ j, X.w j ≠ w)
    (P : HPlace Ω F) (hP : M.PlaceReducesTo₂ P w) : f ∈ P.1 := by
  by_contra hf
  obtain ⟨t, ht⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex M.ff.1 P
  have h00 : ‖b.j (0 : Ω)‖ < 1 := by simp
  have hD : DiscPointDivisor Q m P ≠ 0 := by
    intro h0
    have := hDv.2 P t ht
    rw [h0, zpow_zero] at this
    exact hf ((P.1.valuation_le_one_iff f).1 this.le)
  rw [LinearFactorCoefficients.dvP] at hD
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
  have hor : Q p.1.1 p.1.2 = P ∨ Q p.1.1 0 = P := by
    by_contra hno
    push Not at hno
    apply hp
    simp [hno.1, hno.2]
  rcases hor with h | h
  · exact hw p.1.1 (disc_eq_of_over hM2 X p.1.1 P w (h ▸ (((hQ p.1.1 p.1.2 p.2).1 _).1 rfl).1) hP).symm
  · exact hw p.1.1 (disc_eq_of_over hM2 X p.1.1 P w (h ▸ (((hQ p.1.1 0 h00).1 _).1 rfl).1) hP).symm
theorem reduction_ne_zero_of_valuation_eq_one (i : Fin M.n) (x : F) (hx : x ∈ M.V i) (hv : (M.V i).valuation x = 1) : M.red i x ≠ 0 := by
  have hu : IsUnit (⟨x, hx⟩ : M.V i) := ((M.V i).valuation_eq_one_iff _).2 hv
  unfold GaussModel.red
  rw [dif_pos hx]
  exact (hu.map (M.R i)).ne_zero
theorem reduction_eq_const (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q)
    (m : DiscPoint b r →₀ ℤ) (g : F) (hDv : IsPrincipalDivisorOf g (DiscPointDivisor Q m)) (hall : ∀ i, g ∈ M.V i) (i : Fin M.n) (hi : M.red i g ≠ 0) :
    ∃ c0 : κ, M.red i g = algebraMap κ (M.Fb i) c0 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have h00 : ‖b.j (0 : Ω)‖ < 1 := by simp
  apply exists_const_of_no_pole (M.rd i).1
  intro W
  by_cases hj : ∃ j, X.w j = ⟨i, W⟩
  · obtain ⟨j, hj⟩ := hj
    have hc1 : ∀ i', ∃ c : Ω, (M.V i').valuation (algebraMap Ω F c * g) = 1 := fun i' =>
      (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i' g hDv.1
    choose c1 hc1 using hc1
    let cc : Fin M.n → Ω := fun i' => if i' = i then 1 else c1 i'
    have hne : ∀ i', M.red i' (algebraMap Ω F (cc i') * g) ≠ 0 := by
      intro i'
      by_cases h : i' = i
      · subst h; simpa [cc] using hi
      · simp only [cc, if_neg h]
        exact reduction_ne_zero_of_valuation_eq_one i' _ (((M.V i').valuation_le_one_iff _).1 (hc1 i').le) (hc1 i')
    have hE : ∀ i', ∃ E : HDiv κ (M.Fb i'), IsDivOf κ (M.Fb i') (M.red i' (algebraMap Ω F (cc i') * g)) E := by
      intro i'
      have : IsAlgClosed κ := b.ok.1.2.1
      exact (PadicSections.V.CBaseT_base κ (M.Fb i') (M.rd i').1).2.2.1 _ (hne i')
    choose E' hE' using hE
    have hcn := hCn l Ω κ F b M g (DiscPointDivisor Q m) cc E' ⟨i, W⟩ hDv fun i' => ⟨hne i', hE' i'⟩
    have hl : ((DiscPointDivisor Q m).sum fun P n => if M.PlaceReducesTo₂ P ⟨i, W⟩ then n else 0) = 0 := by
      rw [sum_divisor_indicator_eq]
      apply Finset.sum_eq_zero
      intro p _
      have e1 : M.PlaceReducesTo₂ (Q p.1.1 p.1.2) ⟨i, W⟩ ↔ p.1.1 = j := by
        constructor
        · intro h
          have := disc_eq_of_over hM2 X p.1.1 _ _ (((hQ p.1.1 p.1.2 p.2).1 _).1 rfl).1 h
          rw [← hj] at this
          exact (X.pl.2.1 this).symm
        · intro h; rw [← hj, ← h]; exact (((hQ p.1.1 p.1.2 p.2).1 _).1 rfl).1
      have e0 : M.PlaceReducesTo₂ (Q p.1.1 0) ⟨i, W⟩ ↔ p.1.1 = j := by
        constructor
        · intro h
          have := disc_eq_of_over hM2 X p.1.1 _ _ (((hQ p.1.1 0 h00).1 _).1 rfl).1 h
          rw [← hj] at this
          exact (X.pl.2.1 this).symm
        · intro h; rw [← hj, ← h]; exact (((hQ p.1.1 0 h00).1 _).1 rfl).1
      simp only [e1, e0, sub_self, mul_zero]
    have hgd : M.Gd ⟨i, W⟩ := hj ▸ (X.pl.2.2.2 j).1
    have hsm : ∀ w' : M.SpecialFibrePlace, M.SameChartValues ⟨i, W⟩ w' ↔ w' = ⟨i, W⟩ := fun w' =>
      ⟨hgd.1 w', fun h => h ▸ ((hM2 l Ω κ F b M).1.refl _)⟩
    have hr : (∑ i', (E' i').sum fun W' n => if M.SameChartValues ⟨i, W⟩ ⟨i', W'⟩ then n else 0) = E' i W := by
      rw [Fintype.sum_eq_single i]
      · simp only [hsm]
        have : ∀ W' : HPlace κ (M.Fb i), ((⟨i, W'⟩ : M.SpecialFibrePlace) = ⟨i, W⟩) ↔ W' = W := fun W' => by
          constructor
          · intro h; cases h; rfl
          · intro h; rw [h]
        simp only [this]
        rw [Finsupp.sum_ite_eq']
        split_ifs with hW
        · rfl
        · exact (Finsupp.notMem_support_iff.1 hW).symm
      · intro i' hi'
        apply Finset.sum_eq_zero
        intro W' _
        dsimp only
        rw [if_neg]
        intro h
        exact hi' (congrArg Sigma.fst ((hsm _).1 h))
    have h0 : E' i W = 0 := by rw [← hr, ← hcn, hl]
    obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.1 W
    have hv := hE' i W t ht
    rw [h0, zpow_zero] at hv
    simp only [cc, if_pos rfl, map_one, one_mul] at hv
    exact (W.1.valuation_le_one_iff _).1 hv.le
  · push Not at hj
    obtain ⟨c, hc, -⟩ := ((hM2 l Ω κ F b M).2.2 ⟨i, W⟩).2.2 g (mem_place_of_off_discs hM2 X Q hQ m g hDv ⟨i, W⟩ hj) (fun w' _ => hall w'.1)
    have hv := hc ⟨i, W⟩ ((hM2 l Ω κ F b M).1.refl _)
    have e : M.red i g = (M.red i g - algebraMap κ (M.Fb i) c) + algebraMap κ (M.Fb i) c := by ring
    rw [e]
    exact W.1.add_mem _ _ ((W.1.valuation_le_one_iff _).1 hv.le) (W.2.1 c)
end ConstantReductionOnComponent
end PadicSections.G.LocalCurveModels
