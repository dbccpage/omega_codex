import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.LeastBidegree
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.WhittakerType
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.TorusValues
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.UnipotentDecomposition

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.ShintaniRecursionProof GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.WhittakerBasePoint
open GeneralLinearForms.Proofs₂.HeckeWhittakerAction (chi localChar_eq_one_of_integer exists_localChar_div_uniformizer_ne_one superdiagSum_finEmbed)
open GeneralLinearForms.Proofs₂.WhittakerTwoPlaces (pz uniformiserPower_comm localComponent_pw_eq_one_of_ne fold_T Es_mul_const adelicBlockEmbed_localEmbed_eq comm_v uniformiserPower_zero_eq_one)
open GeneralLinearForms.Proofs₂.NewformTheorem (blockEmbedding_succ_diagonal_eq_diagonal blockEmbedding_integral_subgroup_lemma)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem kh_ep_and_kh_ep (hcm : St_cmp) (hepR : HeckeSumsFiniteRepresentatives) {u u' : Pl k} (hne : u ≠ u') (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (i : ℕ) (hi : i ≤ m) (F : G k (m + 1) → ℂ)
    (h1 : IsSmallerCompactInvariant u F) (h2 : IsSmallerCompactInvariant u' F) : IsSmallerCompactInvariant u (ep u ϖ i F) ∧ IsSmallerCompactInvariant u' (ep u ϖ i F) := by
  obtain ⟨s, s', -, -, H⟩ := hepR k m u ϖ i hϖ hi
  have e : ep u ϖ i F = fun g => ((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * ∑ x ∈ s, F (g * uh (finitePlaceEmbedding u x)) :=
    funext fun g => by unfold ep; rw [((H F h1).2.2 g).1]
  refine ⟨(H F h1).1, ?_⟩
  rw [e]; intro κ hκ g
  simp only
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc, ← map_mul, ← comm_ne hcm hne, map_mul, ← mul_assoc, h2 κ hκ]

def TwoPlaceClass (S : Finset (Pl k)) (u u' : Pl k) (A : G k (m + 1) → ℂ) : Prop := IsSmallerCompactInvariant u A ∧ IsSmallerCompactInvariant u' A ∧ IsLeftWhittakerTypeAway S A

def TT (u u' : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (A : G k (m + 1) → ℂ) : ExponentVectorPair m → ℂ :=
  fun l => A (pw u' ϖ' l.2 * pw u ϖ l.1) * pz u l.1 * pz u' l.2

abbrev ee (u u' : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) : Fin m ⊕ Fin m → (G k (m + 1) → ℂ) → G k (m + 1) → ℂ :=
  Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)

theorem twoPlaceClass_hecke_eq_bidegreeShift (kit : AdelicBasicFacts) (hepR : HeckeSumsFiniteRepresentatives) {S : Finset (Pl k)} {u u' : Pl k} (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') {ϖ : (u.adicCompletion k)ˣ} {ϖ' : (u'.adicCompletion k)ˣ}
    (hϖ : Unif u ϖ) (hϖ' : Unif u' ϖ') (hUn : IsUnramifiedCharacterOff (1 : k) S) (i : Fin m ⊕ Fin m) (A : G k (m + 1) → ℂ) (hA : TwoPlaceClass S u u' A) :
    TwoPlaceClass S u u' (ee u u' ϖ ϖ' i A) ∧ TT u u' ϖ ϖ' (ee u u' ϖ ϖ' i A) = BidegreeShiftOperator m i (TT u u' ϖ ϖ' A) := by
  obtain ⟨f1, f2, f3⟩ := hA
  have hcm := kit.cmp
  rcases i with i | i
  · obtain ⟨a1, a2⟩ := kh_ep_and_kh_ep hcm hepR hne ϖ hϖ _ i.2 A f1 f2
    obtain ⟨b1, b2⟩ := (hecke_eq_esymmShift kit hepR hu hϖ hUn A f3 f1).2 _ i.2
    refine ⟨⟨a1, a2, b1⟩, funext fun l => ?_⟩
    have := congrFun (b2 (pw u' ϖ' l.2) (localComponent_pw_eq_one_of_ne hcm hne ϖ' l.2)) l.1
    simp only [Sum.elim_inl]
    unfold TT EsL
    simp only
    rw [this, ← Es_mul_const]
  · obtain ⟨a1, a2⟩ := kh_ep_and_kh_ep hcm hepR hne.symm ϖ' hϖ' _ i.2 A f2 f1
    obtain ⟨b1, b2⟩ := (hecke_eq_esymmShift kit hepR hu' hϖ' hUn A f3 f2).2 _ i.2
    refine ⟨⟨a2, a1, b1⟩, funext fun l => ?_⟩
    have := congrFun (b2 (pw u ϖ l.1) (localComponent_pw_eq_one_of_ne hcm hne.symm ϖ l.1)) l.2
    have e : (fun x => TT u u' ϖ ϖ' A (l.1, x)) = fun x => A (pw u ϖ l.1 * pw u' ϖ' x) * pz u' x * pz u l.1 :=
      funext fun x => by unfold TT; simp only; rw [uniformiserPower_comm hcm hne]; ring
    show ep u' ϖ' (i.val + 1) A (pw u' ϖ' l.2 * pw u ϖ l.1) * pz u l.1 * pz u' l.2 = ElementaryShiftOnSequences (i.val + 1) (fun x => TT u u' ϖ ϖ' A (l.1, x)) l.2
    rw [e, Es_mul_const, ← this, uniformiserPower_comm hcm hne]
    ring

theorem hecke_polynomial_eq_bidegreeShift (kit : AdelicBasicFacts) (hepR : HeckeSumsFiniteRepresentatives) {S : Finset (Pl k)} {u u' : Pl k} (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') {ϖ : (u.adicCompletion k)ˣ} {ϖ' : (u'.adicCompletion k)ˣ}
    (hϖ : Unif u ϖ) (hϖ' : Unif u' ϖ') (hUn : IsUnramifiedCharacterOff (1 : k) S) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (A : G k (m + 1) → ℂ) (hA : TwoPlaceClass S u u' A) :
    TT u u' ϖ ϖ' (peL (L2 m) (ee u u' ϖ ϖ') P A) = peL (L2 m) (BidegreeShiftOperator m) P (TT u u' ϖ ϖ' A) := by
  funext l
  unfold peL
  show (∑ n ∈ P.support, _) * _ * _ = _
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← (fold_T (TwoPlaceClass S u u') (TT u u' ϖ ϖ') (ee u u' ϖ ϖ') (BidegreeShiftOperator m) (twoPlaceClass_hecke_eq_bidegreeShift kit hepR hu hu' hne hϖ hϖ' hUn) (L2 m) n A hA).2]
  unfold TT
  ring

theorem neg_zero (kit : AdelicBasicFacts) {S : Finset (Pl k)} {v : Pl k} (hv : v ∉ S) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hUn : IsUnramifiedCharacterOff (1 : k) S)
    (A : G k (m + 1) → ℂ) (le : IsLeftWhittakerTypeAway S A) (kA : ∀ x ∈ KO v (m + 1), ∀ g, A (g * finitePlaceEmbedding v x) = A g) (y : G k (m + 1)) (hy : gv v y = 1)
    (l : Fin m → ℤ) (hl : ∃ i, l i < 0) : A (y * pw v ϖ l) = 0 := by
  have B := kit.bas k
  obtain ⟨D, hD⟩ := kit.dif k
  have hc := hUn.2 D hD v (by simpa using hv)
  have x2 := exists_localChar_div_uniformizer_ne_one B kit.psi ((kit.q1 k).1 v) hD hc hϖ
  set L : Fin (m + 1) → ℤ := fun j => if h : j.val < m then l ⟨j, h⟩ else 0 with hL
  have e : pw v ϖ l = finitePlaceEmbedding v (dg fun j => ϖ ^ L j) := by
    unfold pw
    rw [adelicBlockEmbed_localEmbed_eq (kit.cmp k (m + 1)) (kit.cmp k m), blockEmbedding_succ_diagonal_eq_diagonal (kit.mat _ (m + 1))]
    congr 2
    funext j
    simp only [hL]
    split_ifs <;> simp
  rw [e]
  refine zero_part (chi v B kit.psi 1) (fun x => A (y * finitePlaceEmbedding v x)) hϖ x2 (fun n g hn => ?_) (fun x hx g => ?_) L fun ha => ?_
  · show _ = psi (algebraMap k (Ad k) 1 * ev v (sup 0 n)) * _
    rw [map_mul, ← mul_assoc, ← comm_v (kit.cmp k (m + 1)) v n y hy, mul_assoc,
      le _ _ (uni_jFin B (kit.cmp k (m + 1)) v n hn) ((kit.cmp k (m + 1)).jF v n).1
        (fun w hw => ((kit.cmp k (m + 1)).jF v n).2.2 w fun e => hv (e ▸ hw)), superdiagSum_finEmbed v B]
  · show A (y * finitePlaceEmbedding v (g * x)) = _
    rw [map_mul, ← mul_assoc, kA x hx]
  · obtain ⟨i, hi⟩ := hl
    have := ha (show (⟨i.val, i.2.trans (Nat.lt_succ_self m)⟩ : Fin (m + 1)) ≤ Fin.last m from Fin.le_last _)
    simp only [hL, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true, i.2, dif_pos] at this
    exact absurd this (not_le.2 hi)

theorem blockCompactInvariant_of_invariant (kit : AdelicBasicFacts) {v : Pl k} (A : G k (m + 1) → ℂ) (kA : ∀ x ∈ KO v (m + 1), ∀ g, A (g * finitePlaceEmbedding v x) = A g) : IsSmallerCompactInvariant v A := fun κ hκ g => by
  rw [adelicBlockEmbed_localEmbed_eq (kit.cmp k (m + 1)) (kit.cmp k m)]
  exact kA _ (blockEmbedding_integral_subgroup_lemma (kit.mat _ (m + 1)) (kit.cmp k m) (kit.cmp k (m + 1)) hκ) g

end GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
