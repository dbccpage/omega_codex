import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Transcendence
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.ValuationRingLemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

theorem GrdNineCIdD_cS (O : ValuationSubring k₁) (z t : L) (c : O) :
    algebraMap k₁ L c ∈ integralGaussSubring O z t := by
  show algebraMap k₁ L (c : k₁) ∈ adjoinIntegralClosure (k₁ := k₁) t ∩ gaussIntegralFunctions O z
  refine ⟨GrdNineCGlue_A_alg t (c : k₁), fun W' hW' => ?_⟩
  have h : (c : k₁) ∈ W'.comap (algebraMap k₁ L) := by rw [hW'.1]; exact c.2
  exact ValuationSubring.mem_comap.1 h

theorem GrdNineCIdD_place (hac : IsAlgClosed k₁) (O : ValuationSubring k₁) (z t : L)
    {W : ValuationSubring L} (hW : GrdGauss O z W) {F : Type} [Field F]
    [Algebra (IsLocalRing.ResidueField O) F] (hF : IsFunField (IsLocalRing.ResidueField O) F)
    (r : W →+* F)
    (hcomp : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ L c ∈ W),
      r ⟨_, h⟩ = algebraMap _ F (IsLocalRing.residue O ⟨c, hc⟩))
    (htS : t ∈ integralGaussSubring O z t)
    (htr : Transcendental (IsLocalRing.ResidueField O) (grdNineCPhi O z t hW r ⟨t, htS⟩))
    (hint : ∀ b ∈ integralGaussSubring O z t, ∃ (m : ℕ) (s : Fin m → L), (∀ j, s j ∈ valuationRingAdjoinSubring O t) ∧
      b ^ m + ∑ j, s j * b ^ (j : ℕ) = 0)
    (n : Ideal (integralGaussSubring O z t)) (hn : n.IsMaximal)
    (hker : RingHom.ker (grdNineCPhi O z t hW r) ≤ n) :
    ∃ x : HPlace (IsLocalRing.ResidueField O) F, ∀ b : integralGaussSubring O z t, ∃ c : O,
      b - ⟨_, GrdNineCIdD_cS O z t c⟩ ∈ n ∧
      x.1.valuation (r ⟨b, integralGaussSubring_le hW b.2⟩ - algebraMap _ F (IsLocalRing.residue O c)) < 1 := by
  haveI := hac
  haveI := GrdNineCIdA_algCl O
  set φ := grdNineCPhi O z t hW r with hφ
  have hφc : ∀ c : O, φ ⟨_, GrdNineCIdD_cS O z t c⟩ = algebraMap _ F (IsLocalRing.residue O c) :=
    fun c => hcomp c.1 c.2 _
  have hk : ∀ c : IsLocalRing.ResidueField O, ∃ s, φ s = algebraMap _ F c := by
    intro c
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨_, hφc c'⟩
  have hint' : ∀ s, ∀ V : ValuationSubring F, (∀ c, algebraMap (IsLocalRing.ResidueField O) F c ∈ V) →
      φ ⟨t, htS⟩ ∈ V → φ s ∈ V := by
    intro s V hV htV
    obtain ⟨m, sj, hsj, hrel⟩ := hint s s.2
    let T : Subring L :=
      { carrier := {y | ∃ h : y ∈ W, r ⟨y, h⟩ ∈ V}
        mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨W.mul_mem _ _ ha hb, by
          show r (⟨a, ha⟩ * ⟨b, hb⟩) ∈ V
          rw [map_mul]; exact V.mul_mem _ _ ha' hb'⟩
        one_mem' := ⟨W.one_mem, by
          show r 1 ∈ V
          rw [map_one]; exact V.one_mem⟩
        add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨W.add_mem _ _ ha hb, by
          show r (⟨a, ha⟩ + ⟨b, hb⟩) ∈ V
          rw [map_add]; exact V.add_mem _ _ ha' hb'⟩
        zero_mem' := ⟨W.zero_mem, by
          show r 0 ∈ V
          rw [map_zero]; exact V.zero_mem⟩
        neg_mem' := fun {a} ⟨ha, ha'⟩ => ⟨W.neg_mem _ ha, by
          show r (-⟨a, ha⟩) ∈ V
          rw [map_neg]; exact V.neg_mem _ ha'⟩ }
    have hgen : Set.range (fun c : O => algebraMap k₁ L (c : k₁)) ∪ {t} ⊆ T := by
      rintro y (⟨c, rfl⟩ | hy)
      · exact ⟨integralGaussSubring_le hW (GrdNineCIdD_cS O z t c), by rw [hcomp c.1 c.2]; exact hV _⟩
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨integralGaussSubring_le hW htS, htV⟩
    have hsjT : ∀ j, sj j ∈ T := fun j => (Subring.closure_le.2 hgen) (hsj j)
    have hsW : (s : L) ∈ W := integralGaussSubring_le hW s.2
    apply GrdNineCIdA_monic V (φ s) m (fun j => r ⟨sj j, (hsjT j).1⟩) (fun j => (hsjT j).2)
    have e : (⟨s, hsW⟩ : W) ^ m + ∑ j, (⟨sj j, (hsjT j).1⟩ : W) * ⟨s, hsW⟩ ^ (j : ℕ) = 0 := by
      apply Subtype.ext
      push_cast
      exact hrel
    have e2 := congrArg r e
    rw [map_add, map_pow, map_sum, map_zero] at e2
    simp only [map_mul, map_pow] at e2
    exact e2
  obtain ⟨x, hx⟩ := exists_place_over_maximal_ideal φ ⟨t, htS⟩ htr hint' hk n hn (fun s hs => hker hs)
  refine ⟨x, fun b => ?_⟩
  have hb1 : x.1.valuation (φ b) ≤ 1 := (x.1.valuation_le_one_iff _).2 (hx b).1
  obtain ⟨cb, hcb⟩ := exists_valuation_sub_const_lt_one x (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF x) (φ b) hb1
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective cb
  refine ⟨c, ?_, hcb⟩
  apply ((hx _).2).2
  rw [map_sub, hφc]
  exact hcb

end G
end PadicSections
