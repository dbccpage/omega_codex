import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

private theorem place_valuation_algebraMap_eq_one₇ {κ F : Type} [Field κ] [Field F] [Algebra κ F] (x : HPlace κ F)
    {a : κ} (ha : a ≠ 0) : x.1.valuation (algebraMap κ F a) = 1 := by
  have h1 : x.1.valuation (algebraMap κ F a) ≤ 1 := (x.1.valuation_le_one_iff _).2 (x.2.1 a)
  have h2 : x.1.valuation (algebraMap κ F a⁻¹) ≤ 1 := (x.1.valuation_le_one_iff _).2 (x.2.1 a⁻¹)
  have h3 : x.1.valuation (algebraMap κ F a) * x.1.valuation (algebraMap κ F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  have h4 : x.1.valuation (algebraMap κ F a) * x.1.valuation (algebraMap κ F a⁻¹) ≤
      x.1.valuation (algebraMap κ F a) * 1 := mul_le_mul' le_rfl h2
  rw [h3, mul_one] at h4
  exact le_antisymm h1 h4

private theorem hasValueAtPlace_unique₂ {κ F : Type} [Field κ] [Field F] [Algebra κ F] (x : HPlace κ F)
    {f : F} {c c' : κ} (h : HasValueAtPlace x f c) (h' : HasValueAtPlace x f c') : c = c' := by
  by_contra hne
  have hs : algebraMap κ F (c' - c) = (f - algebraMap κ F c) - (f - algebraMap κ F c') := by
    rw [map_sub]; ring
  have h5 : x.1.valuation (algebraMap κ F (c' - c)) < 1 := by
    rw [hs]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [place_valuation_algebraMap_eq_one₇ x (sub_ne_zero.2 (fun e => hne e.symm))] at h5
  exact lt_irrefl _ h5

theorem GrdNineBGlue_main (hLow : IntegralSubspaceDimensionLowerBound) (hLift : IndependentReductionsExist)
    (hInt : ReductionsIntegral) (hUp : EvaluationOntoFinitePlaces) (hTr : ReductionTranscendental)
    (hDeg : ReductionDegreeSumLe) (hLin : EvaluationLinearAlgebraBound) (hAC : ResidueFieldAlgClosed) :
    GenusLowerBoundFromReductions := by
  intro k₁ L _ _ _ p O z hS ι _ Wv Fb _ _ res hD g hg gv hgv cl hcl hsame
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hAC k₁ O hS.1
  have hzW : ∀ W, GrdGauss O z W → W.valuation z = 1 := fun W hW => by
    have h := hW.2 Polynomial.X (fun j => by
      rw [Polynomial.coeff_X]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem) ⟨1, by simp⟩
    simpa using h
  have hzm : ∀ i, z ∈ Wv i := fun i =>
    (ValuationSubring.valuation_le_one_iff _ _).1 (hzW _ (hD.2.1 i)).le
  have hzim : ∀ W, GrdGauss O z W → z⁻¹ ∈ W := fun W hW =>
    (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hzW W hW, inv_one])
  have hz0 : ∀ i, z ≠ 0 := fun i h0 => by
    have h := hzW _ (hD.2.1 i); rw [h0, map_zero] at h; exact zero_ne_one h
  have hAlg : ∀ i, IsFunField (IsLocalRing.ResidueField O) (Fb i) := fun i => (hD.2.2.2 i).2.2.2
  have hU := fun i => hUp (IsLocalRing.ResidueField O) (Fb i) this (hAlg i) (gv i) (hgv i)
    (res i ⟨z, hzm i⟩) (hTr k₁ L p O z hS ι Wv Fb res hD i (hzm i))
    ((cl.biUnion id).preimage (fun x : HPlace (IsLocalRing.ResidueField O) (Fb i) => (⟨i, x⟩ : GrdPt O Fb))
      (fun a _ b _ h => by simpa using h))
  choose N0 hN0 using hU
  set N : ℕ := Finset.univ.sup N0 with hNdef
  have hNi : ∀ i, N0 i ≤ N := fun i => Finset.le_sup (Finset.mem_univ i)
  choose S ev hSmem hfd hrk hval hsurj using fun i => hN0 i N (hNi i)
  obtain ⟨U, hUfd, hUmem, hUrk⟩ := hLow k₁ L p z hS g hg N
  obtain ⟨y, hy, hyU, hind⟩ :=
    hLift k₁ L p O z hS ι Wv Fb res hD U hUfd (fun x hx => (hUmem x hx).1)
  have hyB : ∀ j, y j ∈ gaussIntegralClosure O z := fun j => ⟨(hUmem _ (hyU j).1).1, (hyU j).2⟩
  have hyB' : ∀ j, y j * z⁻¹ ^ N ∈ gaussIntegralClosureInv O z := fun j =>
    ⟨(hUmem _ (hyU j).1).2, fun W hW => W.mul_mem _ _ ((hyU j).2 W hW) (W.pow_mem (hzim W hW) N)⟩
  have hred : ∀ j i (hb : y j * z⁻¹ ^ N ∈ Wv i),
      res i ⟨y j * z⁻¹ ^ N, hb⟩ = res i ⟨y j, hy j i⟩ * (res i ⟨z, hzm i⟩)⁻¹ ^ N := by
    intro j i hb
    have hzi : z⁻¹ ∈ Wv i := hzim _ (hD.2.1 i)
    have e : (⟨y j * z⁻¹ ^ N, hb⟩ : Wv i) = ⟨y j, hy j i⟩ * (⟨z⁻¹, hzi⟩ : Wv i) ^ N :=
      Subtype.ext (by simp)
    have e2 : res i ⟨z⁻¹, hzi⟩ = (res i ⟨z, hzm i⟩)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      have e3 : (⟨z⁻¹, hzi⟩ : Wv i) * ⟨z, hzm i⟩ = 1 := Subtype.ext (by simp [hz0 i])
      rw [e3, map_one]
    rw [e, map_mul, map_pow, e2]
  have hmem : ∀ j i, res i ⟨y j, hy j i⟩ ∈ S i := fun j i => (hSmem i _).2
    ⟨(hInt k₁ L p O z hS ι Wv Fb res hD i (hzm i)).1 _ (hyB j) (hy j i), by
      rw [← hred j i ((hyB' j).2 _ (hD.2.1 i))]
      exact (hInt k₁ L p O z hS ι Wv Fb res hD i (hzm i)).2 _ (hyB' j) _⟩
  let M := (i : ι) → ↥(S i)
  let v : Fin (Module.finrank k₁ U) → M := fun j i => ⟨res i ⟨y j, hy j i⟩, hmem j i⟩
  let φ : M →ₗ[IsLocalRing.ResidueField O] ((i : ι) → Fb i) :=
    LinearMap.pi (fun i => (S i).subtype ∘ₗ LinearMap.proj i)
  have hindv : LinearIndependent (IsLocalRing.ResidueField O) v :=
    LinearIndependent.of_comp φ (by convert hind using 1; ext j i; rfl)
  let ev' : GrdPt O Fb → (M →ₗ[IsLocalRing.ResidueField O] IsLocalRing.ResidueField O) :=
    fun P => ev P.1 P.2 ∘ₗ LinearMap.proj P.1
  have hsurj' : ∀ a : GrdPt O Fb → IsLocalRing.ResidueField O, ∃ w : M,
      ∀ K ∈ cl, ∀ P ∈ K, ev' P w = a P := by
    intro a
    choose f hf using fun i => hsurj i (fun x => a ⟨i, x⟩)
    exact ⟨f, fun K hK P hP => hf P.1 P.2 (Finset.mem_preimage.2 (Finset.mem_biUnion.2 ⟨K, hK, hP⟩))⟩
  have hkey : ∀ j, ∀ K ∈ cl, ∀ P ∈ K,
      (GrdFin O z Wv Fb res P → ∀ c, GrdAt O Wv Fb res P.1 P.2 (y j) c →
        ev' P (v j) = IsLocalRing.residue O c) ∧
      (¬ GrdFin O z Wv Fb res P → ∀ c, GrdAt O Wv Fb res P.1 P.2 (y j * z⁻¹ ^ N) c →
        ev' P (v j) = IsLocalRing.residue O c) := by
    intro j K hK P hP
    have hv := hval P.1 P.2 (Finset.mem_preimage.2 (Finset.mem_biUnion.2 ⟨K, hK, hP⟩)) (v j P.1)
    constructor
    · rintro ⟨c0, h0, hv0⟩ c ⟨h1, hv1⟩
      exact hasValueAtPlace_unique₂ P.2 (hv.1 ⟨_, hv0⟩) hv1
    · intro hnf c ⟨h1, hv1⟩
      have hnr : ¬ ∃ c, HasValueAtPlace P.2 (res P.1 ⟨z, hzm P.1⟩) c := by
        rintro ⟨c, hc⟩
        obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
        exact hnf ⟨c', hzm P.1, hc⟩
      have h2 := hv.2 hnr
      rw [hred j P.1 h1] at hv1
      exact hasValueAtPlace_unique₂ P.2 h2 hv1
  have hconst : ∀ j, ∀ K ∈ cl, ∀ P ∈ K, ∀ Q ∈ K, ev' P (v j) = ev' Q (v j) := by
    intro j K hK P hP Q hQ
    rcases hsame K hK P hP Q hQ with ⟨hfP, hfQ, hB⟩ | ⟨hfP, hfQ, hB⟩
    · obtain ⟨c, hcP, hcQ⟩ := hB (y j) (hyB j)
      rw [(hkey j K hK P hP).1 hfP c hcP, (hkey j K hK Q hQ).1 hfQ c hcQ]
    · obtain ⟨c, hcP, hcQ⟩ := hB _ (hyB' j)
      rw [(hkey j K hK P hP).2 hfP c hcP, (hkey j K hK Q hQ).2 hfQ c hcQ]
  have hL := hLin (IsLocalRing.ResidueField O) M (GrdPt O Fb) ev' cl hcl hsurj' _ v hindv hconst
  have hfr : Module.finrank (IsLocalRing.ResidueField O) M =
      ∑ i, Module.finrank (IsLocalRing.ResidueField O) (S i) := Module.finrank_pi_fintype _
  have hdeg := hDeg k₁ L p O z hS ι Wv Fb res hD hzm
  have hsum : (∑ i, (Module.finrank (IsLocalRing.ResidueField O) (S i) : ℤ)) ≤
      N * ∑ i, (Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O)
        {res i ⟨z, hzm i⟩}) (Fb i) : ℤ) - ∑ i, gv i + Fintype.card ι := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrk i)
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum] using h
  have hdeg' : (N : ℤ) * ∑ i, (Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O)
        {res i ⟨z, hzm i⟩}) (Fb i) : ℤ) ≤
      N * (Module.finrank (IntermediateField.adjoin k₁ {z}) L : ℤ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hdeg
  rw [hfr] at hL
  push_cast at hL
  linarith
