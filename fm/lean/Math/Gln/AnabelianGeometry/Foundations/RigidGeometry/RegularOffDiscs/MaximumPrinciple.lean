import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Decomposition
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.PullbackPlace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section DiscMaximumPrinciple
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem maximumPrincipleOffDiscs_t (i : Fin M.n) : M.t ∈ M.V i := by
  have hGs : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).mpr ⟨i, rfl⟩
  have := hGs.2 0 (zero_mem _)
  rw [map_zero, sub_zero] at this
  exact ((M.V i).valuation_le_one_iff _).mp this.le

theorem maximumPrincipleOffDiscs_cst (i : Fin M.n) (x : F) (hx : x ∈ M.V i)
    (hW : ∀ W : HPlace κ (M.Fb i), M.red i x ∈ W.1) : ∃ c : b.O, M.R i ⟨x - algebraMap Ω F c, sub_mem hx (((M.ff.2.2.2 (M.V i)).mpr ⟨i, rfl⟩).1 c |>.mpr c.2)⟩ = 0 := by
  haveI : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨cb, hcb⟩ := PadicSections.G.PlacePullbackByAutomorphism.const_of ((PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.2.1) (M.red i x)
    (fun W => ((W.1.valuation_le_one_iff _).mpr (hW W)))
  obtain ⟨c, hc⟩ := b.ok.2.1 cb
  refine ⟨c, ?_⟩
  have hcV : algebraMap Ω F c ∈ M.V i := (((M.ff.2.2.2 (M.V i)).mpr ⟨i, rfl⟩).1 c).mpr c.2
  have hs : (⟨x - algebraMap Ω F c, sub_mem hx hcV⟩ : M.V i) = ⟨x, hx⟩ - ⟨algebraMap Ω F c, hcV⟩ := rfl
  rw [hs, map_sub, (M.rd i).2.2.2 c hcV, hc]
  have : M.red i x = M.R i ⟨x, hx⟩ := by simp only [GaussModel.red, dif_pos hx]
  rw [← this, hcb, sub_self]

theorem maximumPrincipleOffDiscs_comp (X : DiscExpansionDatum M k τ r) (i : Fin M.n) : ∃ j, (X.w j).1 = i := by
  by_contra hno
  push_neg at hno
  have hGs : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).mpr ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := maximumPrincipleOffDiscs_cst i M.t (maximumPrincipleOffDiscs_t i) (fun W => by
    by_contra hW
    obtain ⟨j, hj⟩ := (X.pl.2.2.1 ⟨i, W⟩).mp hW
    exact hno j (by rw [hj]))
  have hcV : algebraMap Ω F c ∈ M.V i := (hGs.1 c).mpr c.2
  have hnu : ¬ IsUnit (⟨M.t - algebraMap Ω F c, sub_mem (maximumPrincipleOffDiscs_t i) hcV⟩ : M.V i) := fun hu => by
    have := hu.map (M.R i)
    rw [hc] at this
    exact not_isUnit_zero this
  apply hnu
  rw [ValuationSubring.valuation_eq_one_iff]
  exact hGs.2 c c.2

theorem eq_of_value_algebraMap {i : Fin M.n} (W : HPlace κ (M.Fb i)) (x y : κ)
    (h : Val W (algebraMap κ (M.Fb i) x) y) : x = y := by
  by_contra hne
  have hu : W.1.valuation (algebraMap κ (M.Fb i) (x - y)) = 1 := by
    have h1 : algebraMap κ (M.Fb i) (x - y) ∈ W.1 := W.2.1 _
    have h2 : algebraMap κ (M.Fb i) (x - y)⁻¹ ∈ W.1 := W.2.1 _
    have hne' : algebraMap κ (M.Fb i) (x - y) ≠ 0 := fun h0 =>
      hne (sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap κ (M.Fb i)).injective).mp h0))
    rw [map_inv₀] at h2
    have hunit : IsUnit (⟨_, h1⟩ : W.1) :=
      ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ hne'), Subtype.ext (inv_mul_cancel₀ hne')⟩, rfl⟩
    exact (W.1.valuation_eq_one_iff _).mp hunit
  have hv : W.1.valuation (algebraMap κ (M.Fb i) x - algebraMap κ (M.Fb i) y) < 1 := h
  rw [← map_sub, hu] at hv
  exact lt_irrefl _ hv

theorem maximumPrincipleOffDiscs_memW {i : Fin M.n} (W : HPlace κ (M.Fb i)) (x : M.Fb i) (y : κ) (h : Val W x y) : x ∈ W.1 := by
  have hm : x - algebraMap κ (M.Fb i) y ∈ W.1 := (W.1.valuation_le_one_iff _).mp (le_of_lt h)
  have := add_mem hm (W.2.1 y)
  simpa using this

theorem maximumPrincipleOffDiscs_off (h2 : M2) (X : DiscExpansionDatum M k τ r) (w : M.SpecialFibrePlace) (hw : ∀ j, X.w j ≠ w) (Q : HPlace Ω F)
    (hQ : M.PlaceReducesTo₂ Q w) (j : Fin (r + 1)) : ¬ M.PlaceReducesTo₂ Q (X.w j) := by
  intro hj
  have hSm := (((h2 l Ω κ F b M).2.2 w).2.1 Q (X.w j) hQ).mp hj
  have := (X.pl.2.2.2 j).1.1 w ((h2 l Ω κ F b M).1.symm hSm)
  exact hw j this.symm

end DiscMaximumPrinciple

theorem maximumPrincipleOffDiscs_isAwayFromConstantTerms (h0 : L0) (hM1 : M1) (h2 : M2) (h4 : M4) : MaximumPrincipleOffDiscs := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X a ha hle polarization_condition
  have hV : ∀ i, a ∈ M.V i := fun i => by
    obtain ⟨j, hj⟩ := maximumPrincipleOffDiscs_comp X i
    rw [← hj]; exact ((X.xp.2 a).2.2 j).1.mpr (hle j)
  have hregQ : ∀ w : M.SpecialFibrePlace, (∀ j, X.w j ≠ w) → ∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1 := fun w hw Q hQ => by
    by_contra hq
    obtain ⟨j, hj⟩ := ha Q hq
    exact maximumPrincipleOffDiscs_off h2 X w hw Q hQ j hj
  have hM2c : ∀ w : M.SpecialFibrePlace, (∀ j, X.w j ≠ w) → ∃ c, ∀ w', M.SameChartValues w w' → Val w'.2 (M.red w'.1 a) c :=
    fun w hw => by
      obtain ⟨c, hc, -⟩ := ((h2 l Ω κ F b M).2.2 w).2.2 a (hregQ w hw) (fun w' _ => hV w'.1)
      exact ⟨c, hc⟩
  have hinf : ∀ j, ∃ c : b.O, Val (X.w j).2 (M.red (X.w j).1 a) (b.r c) := by
    intro j
    obtain ⟨c, hc, -⟩ := (echelonSpanning_alg X a).choose_spec j 0
    have hcO : c ∈ b.O := (b.ok.2.2.1 c).mpr (by rw [hc]; exact hle j 0)
    refine ⟨⟨c, hcO⟩, (((X.xp.2 a).2.2 j).2.2 (hV _) ⟨c, hcO⟩).mpr ⟨?_, fun n hn => ?_⟩⟩
    · show ‖X.e a j 0 - b.j c‖ < 1
      rw [hc, sub_self, norm_zero]; exact one_pos
    · have := polarization_condition (j, (-n - 1).toNat)
      simp only [po] at this
      rwa [show -((((-n - 1).toNat : ℕ) : ℤ) + 1) = n by omega] at this
  have hreg : ∀ i (W : HPlace κ (M.Fb i)), M.red i a ∈ W.1 := by
    intro i W
    by_cases hw : ∃ j, X.w j = ⟨i, W⟩
    · obtain ⟨j, hj⟩ := hw
      obtain ⟨c, hc⟩ := hinf j
      rw [hj] at hc
      exact maximumPrincipleOffDiscs_memW W _ _ hc
    · push_neg at hw
      obtain ⟨c, hc⟩ := hM2c ⟨i, W⟩ hw
      exact maximumPrincipleOffDiscs_memW W _ _ (hc ⟨i, W⟩ ((h2 l Ω κ F b M).1.refl _))
  choose d hd using fun i => maximumPrincipleOffDiscs_cst i a (hV i) (hreg i)
  have hred : ∀ i, M.red i a = algebraMap κ (M.Fb i) (b.r (d i)) := by
    intro i
    have hcV : algebraMap Ω F (d i) ∈ M.V i := (((M.ff.2.2.2 (M.V i)).mpr ⟨i, rfl⟩).1 (d i)).mpr (d i).2
    have h1 := hd i
    have hs : (⟨a - algebraMap Ω F (d i), sub_mem (hV i) hcV⟩ : M.V i) = ⟨a, hV i⟩ - ⟨algebraMap Ω F (d i), hcV⟩ := rfl
    rw [hs, map_sub, (M.rd i).2.2.2 (d i) hcV, sub_eq_zero] at h1
    have : M.red i a = M.R i ⟨a, hV i⟩ := by simp only [GaussModel.red, dif_pos (hV i)]
    rw [this, h1]
  let i0 := (X.w 0).1
  have hS := h4 l Ω κ F b M {i | b.r (d i) = b.r (d i0)} (fun w w' hSm hw => by
    by_cases hwj : ∃ j, X.w j = w
    · obtain ⟨j, hj⟩ := hwj
      have := (X.pl.2.2.2 j).1.1 w' (hj ▸ hSm)
      rw [this, hj]; exact hw
    · push_neg at hwj
      obtain ⟨c, hc⟩ := hM2c w hwj
      have e1 := eq_of_value_algebraMap w.2 _ _ (by rw [← hred]; exact hc w ((h2 l Ω κ F b M).1.refl _))
      have e2 := eq_of_value_algebraMap w'.2 _ _ (by rw [← hred]; exact hc w' hSm)
      show b.r (d w'.1) = b.r (d i0)
      rw [e2, ← e1]; exact hw)
  have hall : ∀ i, b.r (d i) = b.r (d i0) := by
    rcases hS with hS | hS
    · exact absurd (show i0 ∈ ({i | b.r (d i) = b.r (d i0)} : Set (Fin M.n)) from rfl) (by rw [hS]; exact id)
    · intro i; have : i ∈ ({i | b.r (d i) = b.r (d i0)} : Set (Fin M.n)) := by rw [hS]; trivial
      exact this
  refine ⟨d i0, fun j n => ?_⟩
  have hE : X.e (a - algebraMap Ω F (d i0)) j n = X.e a j n - (if n = 0 then b.j (d i0) else 0) := by
    rw [echelonSpanning_sub h0, X.xp.1]; rfl
  rw [← hE]
  have hcV : algebraMap Ω F (d i0) ∈ M.V (X.w j).1 :=
    (((M.ff.2.2.2 (M.V (X.w j).1)).mpr ⟨(X.w j).1, rfl⟩).1 (d i0)).mpr (d i0).2
  have hx : a - algebraMap Ω F (d i0) ∈ M.V (X.w j).1 := sub_mem (hV _) hcV
  have hz : M.R (X.w j).1 ⟨_, hx⟩ = 0 := by
    have hs : (⟨_, hx⟩ : M.V (X.w j).1) = ⟨a, hV _⟩ - ⟨_, hcV⟩ := rfl
    rw [hs, map_sub, (M.rd _).2.2.2 _ hcV]
    have : M.R (X.w j).1 ⟨a, hV _⟩ = algebraMap κ _ (b.r (d (X.w j).1)) := by
      rw [← hred]; simp only [GaussModel.red, dif_pos (hV _)]
    rw [this, hall, sub_self]
  have hlt : (M.V (X.w j).1).valuation (a - algebraMap Ω F (d i0)) < 1 := by
    have hnu : ¬ IsUnit (⟨_, hx⟩ : M.V (X.w j).1) := fun hu => by
      have := hu.map (M.R (X.w j).1)
      rw [hz] at this
      exact not_isUnit_zero this
    rw [ValuationSubring.valuation_eq_one_iff] at hnu
    exact lt_of_le_of_ne ((M.V (X.w j).1).valuation_le_one ⟨_, hx⟩) hnu
  by_cases h00 : a - algebraMap Ω F (d i0) = 0
  · have he0 : X.e 0 = 0 := by
      have := echelonSpanning_sub h0 X 0 0
      rwa [sub_self, sub_self] at this
    rw [h00, he0]; simp
  · obtain ⟨c', hc'⟩ := (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 (X.w j).1 _ h00
    have hmem : algebraMap Ω F c' * (a - algebraMap Ω F (d i0)) ∈ M.V (X.w j).1 :=
      ((M.V (X.w j).1).valuation_le_one_iff _).mp hc'.le
    have hb1 := ((X.xp.2 _).2.2 j).1.mp hmem
    have hc'O : c' ∉ b.O := by
      intro hO
      have hcv : algebraMap Ω F c' ∈ M.V (X.w j).1 :=
        (((M.ff.2.2.2 (M.V (X.w j).1)).mpr ⟨(X.w j).1, rfl⟩).1 c').mpr hO
      have h1 := ((M.V (X.w j).1).valuation_le_one_iff _).mpr hcv
      rw [map_mul] at hc'
      have hh : (M.V (X.w j).1).valuation (algebraMap Ω F c') *
          (M.V (X.w j).1).valuation (a - algebraMap Ω F (d i0)) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' h1) hlt
      rw [hc'] at hh
      exact lt_irrefl _ hh
    have hgt : 1 < ‖b.j c'‖ := by
      by_contra hh
      push_neg at hh
      exact hc'O ((b.ok.2.2.1 c').mpr hh)
    have hb := hb1 n
    rw [echelonSpanning_smul h0, norm_mul] at hb
    by_contra hge
    push_neg at hge
    nlinarith [norm_nonneg (X.e (a - algebraMap Ω F (d i0)) j n)]
end PadicSections.G.LocalCurveModels
