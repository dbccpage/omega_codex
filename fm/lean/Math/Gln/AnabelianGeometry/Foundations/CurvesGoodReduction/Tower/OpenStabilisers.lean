import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.SmallFixedClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Parts.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.EmbeddingValuationRing
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.NonSpecialPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

namespace PadicSections
namespace V

open B

def AlgClosureValuationOverPrimeRankOne : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℕ), p.Prime →
    ∀ O : ValuationSubring (AlgebraicClosure L), O.valuation (p : AlgebraicClosure L) < 1 →
      ∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x}

section Fix

variable {L FL F : Type} [Field L] [Field FL] [Field F] [Algebra (AlgebraicClosure L) F]
  [Algebra FL F] (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F)

theorem TowBase_fix_fun
    (h1 : ∀ (γ : AbsGaloisGroup L) (z : AlgebraicClosure L),
      (act γ).σ (algebraMap (AlgebraicClosure L) F z) = algebraMap (AlgebraicClosure L) F (γ z))
    (h2 : ∀ (γ : AbsGaloisGroup L) (f : FL), (act γ).σ (algebraMap FL F f) = algebraMap FL F f)
    (hgen : IntermediateField.adjoin (AlgebraicClosure L) (Set.range (algebraMap FL F)) = ⊤)
    (t : F) : ∃ H : Subgroup (AbsGaloisGroup L), IsOpen (H : Set (AbsGaloisGroup L)) ∧
      ∀ γ ∈ H, (act γ).σ t = t := by
  let S : Subfield F :=
    { carrier := {t | ∃ H : Subgroup (AbsGaloisGroup L), IsOpen (H : Set (AbsGaloisGroup L)) ∧
        ∀ γ ∈ H, (act γ).σ t = t}
      zero_mem' := ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun γ _ => map_zero _⟩
      one_mem' := ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun γ _ => map_one _⟩
      add_mem' := by
        rintro a b ⟨H₁, o₁, e₁⟩ ⟨H₂, o₂, e₂⟩
        refine ⟨H₁ ⊓ H₂, by rw [Subgroup.coe_inf]; exact o₁.inter o₂, fun γ hγ => ?_⟩
        rw [map_add, e₁ γ hγ.1, e₂ γ hγ.2]
      mul_mem' := by
        rintro a b ⟨H₁, o₁, e₁⟩ ⟨H₂, o₂, e₂⟩
        refine ⟨H₁ ⊓ H₂, by rw [Subgroup.coe_inf]; exact o₁.inter o₂, fun γ hγ => ?_⟩
        rw [map_mul, e₁ γ hγ.1, e₂ γ hγ.2]
      neg_mem' := by
        rintro a ⟨H, o, e⟩
        exact ⟨H, o, fun γ hγ => by rw [map_neg, e γ hγ]⟩
      inv_mem' := by
        rintro a ⟨H, o, e⟩
        exact ⟨H, o, fun γ hγ => by rw [map_inv₀, e γ hγ]⟩ }
  have hle : Subfield.closure (Set.range (algebraMap (AlgebraicClosure L) F) ∪
      Set.range (algebraMap FL F)) ≤ S := by
    rw [Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | ⟨b, rfl⟩)
    · have hi : IsIntegral L c := Algebra.IsIntegral.isIntegral c
      have : FiniteDimensional L (IntermediateField.adjoin L {c}) :=
        IntermediateField.adjoin.finiteDimensional hi
      refine ⟨(IntermediateField.adjoin L {c}).fixingSubgroup,
        IntermediateField.fixingSubgroup_isOpen _, fun γ hγ => ?_⟩
      rw [h1]
      congr 1
      exact (IntermediateField.mem_fixingSubgroup_iff _ γ).1 hγ c
        (IntermediateField.mem_adjoin_simple_self L c)
    · exact ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun γ _ => h2 γ b⟩
  have htop : Subfield.closure (Set.range (algebraMap (AlgebraicClosure L) F) ∪
      Set.range (algebraMap FL F)) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubfield, hgen]
    rfl
  exact hle (htop ▸ Subfield.mem_top t)

end Fix

end V
end PadicSections

namespace PadicSections
namespace V

open B

section Pl

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]

theorem TowBase_pole (hF : IsFunField Ω F) {g : ℕ} (hg : IsGenus Ω F (g : ℤ)) (P : HPlace Ω F) :
    ∃ f : F, f ∉ P.1 ∧ ∀ Q : HPlace Ω F, f ∉ Q.1 → Q = P := by
  have hP1 : P.deg = 1 := CPDeg1_all.{0} Ω F hF P
  set D : HDiv Ω F := Finsupp.single P ((g : ℤ) + 1) with hDdef
  have hR := (hg.1 D).2
  rw [PadicSections.K.RiemannRochDimensionChain.deg_single P hP1] at hR
  have h0 := LocCh_finrank_zero hF hg
  have hfD : FiniteDimensional Ω (LSp D) := (hg.1 D).1
  have hf0 : FiniteDimensional Ω (LSp (0 : HDiv Ω F)) := (hg.1 0).1
  obtain ⟨f, hfD', hf0'⟩ : ∃ f ∈ LSp D, f ∉ LSp (0 : HDiv Ω F) := by
    by_contra hne
    push Not at hne
    have hle : LSp D ≤ LSp (0 : HDiv Ω F) := fun f hf => hne f hf
    have := Submodule.finrank_mono hle
    omega
  have hInD := (CPMove_mem D f).1 hfD'
  refine ⟨f, fun hfP => hf0' (mem_of_InL fun V t ht => ?_), fun Q hQ => ?_⟩
  · by_cases hVP : V = P
    · subst hVP
      simpa using (V.1.valuation_le_one_iff f).2 hfP
    · simpa [hDdef, Finsupp.single_eq_of_ne hVP] using hInD V t ht
  · by_contra hQP
    obtain ⟨s, hs⟩ := LocCh_unif hF hg Q (CPDeg1_all.{0} Ω F hF Q)
    have := hInD Q s hs
    rw [hDdef, Finsupp.single_eq_of_ne hQP, neg_zero, zpow_zero] at this
    exact hQ ((Q.1.valuation_le_one_iff f).1 this)

end Pl

section FixPl

variable {L FL F : Type} [Field L] [Field FL] [Field F] [Algebra (AlgebraicClosure L) F]
  [Algebra FL F] (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F)

theorem TowBase_fix_place
    (h1 : ∀ (γ : AbsGaloisGroup L) (z : AlgebraicClosure L),
      (act γ).σ (algebraMap (AlgebraicClosure L) F z) = algebraMap (AlgebraicClosure L) F (γ z))
    (h2 : ∀ (γ : AbsGaloisGroup L) (f : FL), (act γ).σ (algebraMap FL F f) = algebraMap FL F f)
    (hgen : IntermediateField.adjoin (AlgebraicClosure L) (Set.range (algebraMap FL F)) = ⊤)
    (hF : IsFunField (AlgebraicClosure L) F) {g : ℕ} (hg : IsGenus (AlgebraicClosure L) F (g : ℤ))
    (P : HPlace (AlgebraicClosure L) F) : ∃ H : Subgroup (AbsGaloisGroup L),
      IsOpen (H : Set (AbsGaloisGroup L)) ∧ ∀ γ ∈ H, HPlace.push (act γ) P = P := by
  obtain ⟨f, hfP, huniq⟩ := TowBase_pole hF hg P
  obtain ⟨H, hH, hfix⟩ := TowBase_fix_fun act h1 h2 hgen f
  refine ⟨H, hH, fun γ hγ => huniq _ ?_⟩
  intro hmem
  apply hfP
  have e : (act γ).σ.symm f = f := by
    rw [RingEquiv.symm_apply_eq]
    exact (hfix γ hγ).symm
  have : (act γ).σ.symm f ∈ P.1 := hmem
  rwa [e] at this

end FixPl

theorem TowBase_base (hCh : PartsDef38) (hRk : AlgClosureValuationOverPrimeRankOne) : FixedDiscBaseExists₂ := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hTw p hp g act O Fb _ _ G hvp hgn hND U hset h _hd _hp
    G' hG'U hG'o
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  have hne : O ≠ ⊤ := by
    intro hO
    have hp0 : (p : AlgebraicClosure L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hinv : ((p : AlgebraicClosure L))⁻¹ ∈ O := by rw [hO]; trivial
    have h1 := (O.valuation_le_one_iff _).2 hinv
    rw [map_inv₀] at h1
    have h2 : O.valuation (p : AlgebraicClosure L) ≠ 0 := (Valuation.ne_zero_iff _).2 hp0
    have h3 : 1 ≤ O.valuation (p : AlgebraicClosure L) := by
      by_contra hlt
      push Not at hlt
      have := one_lt_inv₀ (zero_lt_iff.2 h2) |>.2 hlt
      exact absurd h1 (not_le.2 this)
    exact absurd hvp (not_lt.2 h3)
  have hC : ClosedRk1 (AlgebraicClosure L) O :=
    ⟨inferInstance, inferInstance, hne, TowRedPtC_res O, hRk L p hp O hvp⟩
  obtain ⟨P0, hP0, t, hB⟩ := hCh (AlgebraicClosure L) O F Fb hC G hND h g hgn
  have hg : IsGenus (AlgebraicClosure L) F (g : ℤ) := hgn ▸ G.genus_F
  have ht : ∀ i, ∃ H : Subgroup (AbsGaloisGroup L), IsOpen (H : Set (AbsGaloisGroup L)) ∧
      ∀ γ ∈ H, (act γ).σ (t i) = t i :=
    fun i => TowBase_fix_fun act hset.1 hset.2.1 hTw.gen (t i)
  have hP : ∀ i, ∃ H : Subgroup (AbsGaloisGroup L), IsOpen (H : Set (AbsGaloisGroup L)) ∧
      ∀ γ ∈ H, HPlace.push (act γ) (P0 i) = P0 i :=
    fun i => TowBase_fix_place act hset.1 hset.2.1 hTw.gen G.fun_F hg (P0 i)
  choose Ht hHt using ht
  choose Hp hHp using hP
  refine ⟨G' ⊓ ⨅ i, (Ht i ⊓ Hp i), inf_le_left, ?_, P0, hP0, t, hB, fun γ hγ i => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    refine hG'o.inter (isOpen_iInter_of_finite fun i => ?_)
    rw [Subgroup.coe_inf]
    exact (hHt i).1.inter (hHp i).1
  · have hi := (Subgroup.mem_iInf.1 hγ.2) i
    exact ⟨(hHp i).2 γ hi.2, (hHt i).2 γ hi.1⟩

end V
end PadicSections
