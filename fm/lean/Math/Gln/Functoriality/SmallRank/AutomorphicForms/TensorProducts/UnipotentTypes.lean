import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ParahoricStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChoiceOfPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.PatchingBaseChanges
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.SumOfTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KhareWintenberger
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace CMBaseChange
open PolarisedDeformation PolarisedDeformation.mt1

namespace UnipotentTypeTransfer
def TensorTransferUnipotentType : Prop := ∀ m m' k : ℕ, PrimeRankParameters m m' k → ∃ C : ℕ, ∀ (l u : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (πa πb : Cusp K (Fin m)) (πa' πb' : Cusp K (Fin m')) (ra rb : Rep m (Ol l)) (ra' rb' : Rep m' (Ol l)) D U,
  (u = 1 ∨ u = m * k) → Lrg C l K → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → (∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * m' * k) ≡ 1 [MOD l]) →
  IsSplitPlaceSetAwayFromEll l K U → Disjoint D U → IsTypedIwahoriForm πa u l D U → IsTypedIwahoriForm πb u l D ∅ → IsTypedIwahoriForm πa' (m ^ 2 * k) l D U →
  IsTypedIwahoriForm πb' (m ^ 2 * k) l D ∅ → IsAttachedIntegerExponent πa ι (hf m) ra → IsAttachedIntegerExponent πb ι (hf m) rb → IsAttachedIntegerExponent πa' ι (hf m') ra' →
  IsAttachedIntegerExponent πb' ι (hf m') rb' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra') → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb') → Iso (Gal K) (red ra) (red rb) →
  Iso (Gal K) (red ra') (red rb') → Ims 1 K ra ra' → PT πb πb' →
  ∃ (L : Fld) (_ : NumberField L) (π₁ : Cusp L (Fin m)) (π₁' : Cusp L (Fin m')) (A₁ : Cusp L (Fin (m * m'))),
    FieldTower₃ K L ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧ π₁.Unitary ∧ π₁'.Unitary ∧ IsWeakBaseChangeOf πa π₁ ∧ IsWeakBaseChangeOf πa' π₁' ∧
    PTa π₁ π₁' A₁ ∧ ∀ P hP, P ∉ D → (P ∉ U → Sph A₁ P) ∧
      ParCl2 (pt L P hP).v (π₁.loc _) (π₁'.loc _) (A₁.loc _)
def Main2 : Prop := ∀ (m m' k : ℕ) (K₀ K : Fld) [NumberField K₀] [NumberField K] (π₀ : Cusp K₀ (Fin m))
  (τ : Cusp K (Fin m)) (τ' : Cusp K (Fin m')) D U, PrimeRankParameters m m' k → Fd K₀ → FieldTower₃ K₀ K → W0 π₀ → IsDivisionPlaceSet 1 m K D → (∀ P ∈ D, (k : Zb) ∉ P) →
  (∀ P ∈ D, loc K₀ P ≤ Gal K ∧ HasLargePrimeOrderType π₀ 1 P) → (∃ P ∈ D, PSeed π₀ P) →
  (∃ P ∈ D, HaveTypesOfSameOrder π₀ τ P) → IsPotentiallySphericalOutside π₀ D → IsSplitPlaceSetAwayFromEll 1 K U → Disjoint D U →
  IsTypedIwahoriForm τ (m * k) 1 D U → IsTypedIwahoriForm τ' (m ^ 2 * k) 1 D U →
  ∃ (A : Cusp K (Fin (m * m'))) (L : Fld) (_ : NumberField L) (π₁ : Cusp L (Fin m))
    (π₁' : Cusp L (Fin m')) (A₁ : Cusp L (Fin (m * m'))), PTa τ τ' A ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A P) ∧ FieldTower₃ K L ∧
    (∀ P ∈ D, loc K P ≤ Gal L) ∧ π₁.Unitary ∧ π₁'.Unitary ∧ A₁.Unitary ∧ IsWeakBaseChangeOf τ π₁ ∧ IsWeakBaseChangeOf τ' π₁' ∧ IsWeakBaseChangeOf A A₁ ∧
    ∀ P hP, P ∉ D → ParCl2 (pt L P hP).v (π₁.loc _) (π₁'.loc _) (A₁.loc _)
end UnipotentTypeTransfer

section mat
variable {F : Type} [Field F] {a s : ℕ}

theorem tt_sum {f : ℕ → ℕ} (hf : Antitone f) {n T : ℕ} (h : ∑ i ∈ Finset.range T, f i = n)
    (hT : ∀ T', ∑ i ∈ Finset.range T', f i ≤ n) : ∑ i ∈ Finset.range n, f i = n := by
  have z : f n = 0 := by
    by_contra h0
    have h1 : ∀ i ∈ Finset.range (n + 1), 1 ≤ f i := fun i hi => by
      have := hf (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      omega
    have h2 : n + 1 ≤ ∑ i ∈ Finset.range (n + 1), f i := by
      simpa using Finset.card_nsmul_le_sum (Finset.range (n + 1)) f 1 h1
    have := hT (n + 1)
    omega
  have z' : ∀ i, n ≤ i → f i = 0 := fun i hi => by
    have := hf hi
    omega
  refine le_antisymm (hT n) ?_
  rcases le_total T n with c | c
  · rw [← h]
    nth_rw 2 [h]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (h ▸ c))
  · refine h.symm.le.trans (le_of_eq ?_)
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 c) fun i _ hi => z' i ?_
    simpa using hi

theorem sum_range_extend_eq_sum_range_min (n : Fin s → ℕ) (t : ℕ) : ∑ i ∈ Finset.range t, xt n i = ∑ i ∈ Finset.range (min t s), xt n i := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 (min_le_left _ _)) fun i hi hn => ?_
  have h1 := Finset.mem_range.1 hi
  have h2 : ¬ i < min t s := by simpa using hn
  have h3 : ¬ i < s := fun z => h2 (lt_min h1 z)
  simp [xt, h3]

theorem sum_range_extend_eq_sum_filter (n : Fin s → ℕ) (t : ℕ) :
    ∑ i ∈ Finset.range t, xt n i = ∑ j ∈ Finset.univ.filter (fun j : Fin s => (j : ℕ) < t), n j := by
  rw [sum_range_extend_eq_sum_range_min, sum_range_xt_eq_sum_filter n (min_le_right t s)]
  refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
  have := j.2
  simp only [lt_min_iff]
  tauto

theorem unipotentType_rank_bounds {n : Fin s → ℕ} {A : Matrix (Fin a) (Fin a) F} (h : TameTaylorWilesSystems.JordanTypeEquations n (fun _ => (1 : F)) A) (an : Antitone n) :
    ∑ i ∈ Finset.range a, xt n i = a ∧ ∀ j, ((A - 1) ^ j).rank + ∑ i ∈ Finset.range j, xt n i ≤ a := by
  obtain ⟨h1, h2⟩ := (jordanTypeEquations_iff _ _).1 h
  have hs := sum_eq h1
  have e : ∑ i ∈ Finset.range s, xt n i = a := by
    rw [sum_range_xt_eq_sum_filter n le_rfl, ← hs]
    refine Finset.sum_congr (Finset.filter_true_of_mem fun j _ => j.2) fun _ _ => rfl
  have le : ∀ T, ∑ i ∈ Finset.range T, xt n i ≤ a := fun T => by
    rw [sum_range_extend_eq_sum_filter, ← hs]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine ⟨tt_sum (antitone_xt an) e le, fun j => ?_⟩
  have h3 := h2 (Finset.univ.filter fun i : Fin s => (i : ℕ) < min j s)
  rw [card_lt (min_le_right j s), ← sum_range_extend_eq_sum_filter, ← sum_range_extend_eq_sum_range_min] at h3
  have h4 : ((A - 1) ^ j).rank ≤ ((A - 1) ^ (min j s)).rank := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (min_le_left j s)
    conv_lhs => rw [hu, pow_add]
    exact Matrix.rank_mul_le_left _ _
  have := le j
  omega

theorem tt_type {l : ℕ} [Fact l.Prime] {M : Matrix (Fin a) (Fin a) (AutomorphyLiftingStatement.Ql l)} (ha : 0 < a)
    (hM : IsNilpotent (M - 1)) : ∃ (s : ℕ) (n : Fin (s + 1) → ℕ), (∀ j, 0 < n j) ∧ ∑ j, n j = a ∧
      TameTaylorWilesSystems.JordanTypeEquations n (fun _ => 1) M ∧ TameTaylorWilesSystems.Exact n M ∧ Antitone n ∧ ∀ t, a ≤ ∑ i ∈ Finset.range t, xt n i + ((M - 1) ^ t).rank := by
  classical
  have hex : ∃ t, (M - 1) ^ t = 0 := hM
  let t := Nat.find hex
  have ht : (M - 1) ^ t = 0 := Nat.find_spec hex
  have hmin : ∀ j < t, (M - 1) ^ j ≠ 0 := fun j hj => Nat.find_min hex hj
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, pow_zero] at ht
    exact one_ne_zero ht
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have rk : ∀ j, ((M - 1) ^ j).rank ≤ a := fun j => Matrix.rank_le_width _
  have dks : dk M t = a := by simp [dk, ht]
  have hpos : ∀ j < t, 0 < df M j := by
    intro j hj
    by_contra h0
    have z : ∀ i, j ≤ i → df M i = 0 := fun i hi => by
      have := df_anti M hi
      omega
    have e : dk M t = dk M j := by
      rw [← df_sum, ← df_sum]
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hj.le
      rw [hu, Finset.sum_range_add]
      simp only [add_eq_left]
      exact Finset.sum_eq_zero fun i _ => z _ (by omega)
    have hr : 0 < ((M - 1) ^ j).rank := by
      rw [Nat.pos_iff_ne_zero]
      intro h
      refine hmin j hj ?_
      have h' : Module.finrank (AutomorphyLiftingStatement.Ql l) (LinearMap.range (Matrix.toLin' ((M - 1) ^ j))) = 0 := h
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h'
      exact Matrix.toLin'.injective (by rw [h', map_zero])
    have := rk j
    simp only [dk] at e dks
    omega
  let n : Fin (s + 1) → ℕ := fun j => df M j
  have sum_eq_sum_sum_graded : ∑ j, n j = a := by
    rw [Fin.sum_univ_eq_sum_range (fun i => df M i) (s + 1), ← hs, df_sum, dks]
  have pre : ∀ j, j ≤ s + 1 → ∑ i ∈ Finset.range j, xt n i = dk M j := fun j hj => by
    rw [← df_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i < s + 1 := by have := Finset.mem_range.1 hi; omega
    simp [xt, n, this]
  refine ⟨s, n, fun j => hpos j (by have := j.2; omega), sum_eq_sum_sum_graded, ?_, ?_, fun i j h => df_anti M h, fun u => ?_⟩
  · refine (jordanTypeEquations_iff n M).2 ⟨by rw [sum_eq_sum_sum_graded]; exact charpoly_of_nil hM, fun I => ?_⟩
    have h1 : ∑ j ∈ I, n j = ∑ i ∈ I.map Fin.valEmbedding, df M i := by
      rw [Finset.sum_map]; rfl
    have h2 := top_sum (df M) (df_anti M) (I.map Fin.valEmbedding)
    rw [Finset.card_map, df_sum, ← h1] at h2
    have := rk I.card
    simp only [dk] at h2
    omega
  · intro j hj
    refine ⟨Finset.univ.filter (fun i : Fin (s + 1) => (i : ℕ) < j), card_lt hj, ?_⟩
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) => (i : ℕ) < j), n i = dk M j := by
      rw [← sum_range_extend_eq_sum_filter, pre j hj]
    rw [h1]
    have := rk j
    simp only [dk]; omega
  · rcases le_total u (s + 1) with c | c
    · rw [pre u c]
      have := rk u
      simp only [dk]; omega
    · have h1 : ∑ i ∈ Finset.range (s + 1), xt n i ≤ ∑ i ∈ Finset.range u, xt n i :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 c)
      have dks' : dk M (s + 1) = a := hs ▸ dks
      rw [pre _ le_rfl, dks'] at h1
      omega
end mat

variable {l : ℕ} [Fact l.Prime] {m m' c : ℕ}

theorem tt_place_num (cg : CgKer) {A : Matrix (Fin m) (Fin m) (Ql l)} {B : Matrix (Fin m') (Fin m') (Ql l)}
    (hA : IsNilpotent (A - 1)) (hB : IsNilpotent (B - 1)) (m0 : 0 < m) (m0' : 0 < m') (c0 : 0 < c) :
    ∃ (s : ℕ) (n : Fin (s + 1) → ℕ), (∀ j, 0 < n j) ∧ ∑ j, n j = m * m' * c ∧
      TameTaylorWilesSystems.JordanTypeEquations n (fun _ => 1) (rx (rx (A ⊗ₖ B) ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l)))) ∧
      TameTaylorWilesSystems.Exact n (rx (rx (A ⊗ₖ B) ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l)))) ∧ Antitone n ∧
      ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) A → TameTaylorWilesSystems.JordanTypeEquations b' (fun _ => 1) B →
        Antitone b → Antitone b' → ∀ t, c * cgF m m' t (xt b) (xt b') ≤ ∑ i ∈ Finset.range t, xt n i := by
  set Y := rx (A ⊗ₖ B) with hY
  have nY : IsNilpotent (Y - 1) := by
    obtain ⟨k, hk⟩ := nil_kron hA hB
    exact ⟨k, by rw [hY, rx_sub_one_pow, hk]; simp⟩
  have nR : IsNilpotent (rx (Y ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l))) - 1) := by
    obtain ⟨k, hk⟩ := nY
    exact ⟨k, by rw [rx_sub_one_pow, kron_one_pow, hk]; simp⟩
  have hN : 0 < m * m' * c := by positivity
  obtain ⟨s, n, pos, sum, ty, ex, an, h0⟩ := tt_type hN nR
  refine ⟨s, n, pos, sum, ty, ex, an, fun s₁ s₂ b b' h h' a a' t => ?_⟩
  obtain ⟨e1, r1⟩ := unipotentType_rank_bounds h a
  obtain ⟨e2, r2⟩ := unipotentType_rank_bounds h' a'
  have k1 := cg (Ql l) m m' A B (xt b) (xt b') hA hB (antitone_xt a) (antitone_xt a') e1 e2 (fun j _ => r1 j) (fun j _ => r2 j) t
  have k3 := rank_kronecker_one_sub_one_pow (c := c) Y t
  have k4 : ((Y - 1) ^ t).rank = ((A ⊗ₖ B - 1) ^ t).rank := by
    rw [hY, rx_sub_one_pow, rank_reindex_prod]
  have k5 := h0 t
  rw [k3, k4] at k5
  have k6 := Nat.mul_le_mul_left c k1
  rw [mul_add] at k6
  have k7 : c * (m * m') = m * m' * c := mul_comm _ _
  omega

end CMBaseChange
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace CMBaseChange
open PolarisedDeformation PolarisedDeformation.mt1
variable {l : ℕ} [Fact l.Prime] {m m' c : ℕ}

theorem tt_at_place (cg : CgKer) (hTG : TameTaylorWilesSystems.T.TameGal) {L : Fld} {P : Ideal Zb} {K : Fld} [NumberField K] {πa : Cusp K (Fin m)}
    {πa' : Cusp K (Fin m')} {ra : Rep m (Ol l)} {ra' : Rep m' (Ol l)} {W : Rep c (Ol l)} (fd : FiniteDimensional ℚ L)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (m0 : 0 < m) (m0' : 0 < m') (c0 : 0 < c) (hN : m * m' * c < l)
    (iw : HasIwahoriFixedVector πa P) (iw' : HasIwahoriFixedVector πa' P)
    (ty : ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (ty' : ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val)
    (uW : Unram L P W) (cU : loc L P ≤ Gal (cyc l)) :
    ∃ (sf : ℕ) (nf : Fin (sf + 1) → ℕ) (τ : G) (cc : Fin (sf + 1) → Ql l), TameTaylorWilesSystems.GeneratesProLInertia l L P τ ∧ ∑ j, nf j = m * m' * c ∧
      (∀ j, 0 < nf j) ∧ Function.Injective cc ∧ (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ L P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen (tn (tn ra ra') W) τ).val ∧ TameTaylorWilesSystems.Exact nf (gen (tn (tn ra ra') W) τ).val ∧
      Antitone nf ∧ ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), HasParahoricFixedVector πa P b → HasParahoricFixedVector πa' P b' → Antitone b → Antitone b' →
        ∀ t, c * cgF m m' t (xt b) (xt b') ≤ ∑ i ∈ Finset.range t, xt nf i := by
  have lp : l.Prime := Fact.out
  obtain ⟨τ, hτ⟩ := (hTG l 1 ⊥ L P ⟨fd, hP, hl⟩ inferInstance).1
  have t1 := ty τ hτ _ _ (parF_one_of_hasIwahoriFixedVector iw)
  have t2 := ty' τ hτ _ _ (parF_one_of_hasIwahoriFixedVector iw')
  have e : (gen (tn (tn ra ra') W) τ).val = rx (rx ((gen ra τ).val ⊗ₖ (gen ra' τ).val) ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l))) := by
    rw [gen_tensor_val_of_eq_one (uW τ hτ.1), gen_tensor_val]
  obtain ⟨s, n, pos, sum, t, ex, an, hk⟩ := tt_place_num (c := c) cg (isNilpotent_sub_one_of_jordanTypeEquations t1) (isNilpotent_sub_one_of_jordanTypeEquations t2) m0 m0' c0
  have hs : s + 1 ≤ l := by
    have : ∑ _j : Fin (s + 1), 1 ≤ ∑ j, n j := Finset.sum_le_sum fun j _ => pos j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨cc, ci, cr⟩ := roots (l := l) (s + 1) hs
  have hq := th3.q_mod fd hP hl cU
  refine ⟨s, n, τ, cc, hτ, sum, pos, ci, fun j => ⟨?_, (cr j).2⟩, e ▸ t, e ▸ ex, an,
    fun s₁ s₂ b b' p p' a a' => hk s₁ s₂ b b' (ty τ hτ _ _ p) (ty' τ hτ _ _ p') a a'⟩
  have h1 : TameTaylorWilesSystems.residueFieldCard₃ L P % l = 1 := by
    have : TameTaylorWilesSystems.residueFieldCard₃ L P % l = 1 % l := hq
    rwa [Nat.mod_eq_of_lt lp.one_lt] at this
  rw [pow_eq_pow_mod _ (cr j).1, h1, pow_one]

theorem exists_unipotentType_data (cg : CgKer) (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : K.Fl) {L K : Fld} [NumberField K] {πa : Cusp K (Fin m)}
    {πa' : Cusp K (Fin m')} {ra : Rep m (Ol l)} {ra' : Rep m' (Ol l)} {W : Rep c (Ol l)} {D U : Set (Ideal Zb)}
    {R' : Rep (m * m' * c) (Ol l)} (fd : Fd L) (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (m0 : 0 < m) (m0' : 0 < m') (c0 : 0 < c)
    (hN : m * m' * c < l) (iw : ∀ P ∈ U, HasIwahoriFixedVector πa P) (iw' : ∀ P ∈ U, HasIwahoriFixedVector πa' P)
    (ty : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (ty' : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val)
    (uW : ∀ P ∈ U, Unram L P W) (cU : ∀ P ∈ U, loc L P ≤ Gal (cyc l)) (tR : ∀ P ∈ U, ∀ g ∈ loc L P, red R' g = 1)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * m' * c) (m * m' * c - 1) L P (tn (tn ra ra') W)) :
    ∃ (T : Finset (Ideal Zb)) (sf : Ideal Zb → ℕ) (nf : ∀ P, Fin (sf P + 1) → ℕ) (τ : Ideal Zb → G)
      (cc : ∀ P, Fin (sf P + 1) → Ql l), (mkY T sf nf τ cc : TameTypeData l (m * m' * c)).Ok L D (red R') ∧
      (mkY T sf nf τ cc : TameTypeData l (m * m' * c)).U L = U ∧ (∀ P ∈ T, P ∈ U) ∧
      (∀ P ∈ U, ∃ Q ∈ T, ∃ g ∈ Gal (kp L), P = g • Q) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (mkY T sf nf τ cc : TameTypeData l (m * m' * c)).S L true P (tn (tn ra ra') W)) ∧
      (∀ P ∈ T, TameTaylorWilesSystems.Exact (nf P) (gen (tn (tn ra ra') W) (τ P)).val) ∧
      ∀ P ∈ T, Antitone (nf P) ∧ ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), HasParahoricFixedVector πa P b → HasParahoricFixedVector πa' P b' → Antitone b → Antitone b' →
        ∀ t, c * cgF m m' t (xt b) (xt b') ≤ ∑ i ∈ Finset.range t, xt (nf P) i := by
  obtain ⟨B, hB⟩ := dU.fin
  obtain ⟨T, rT, tT, cT⟩ := mh1.reps_of hFl (F := kp L) (S := U) (B := B) fd.1.tr.1
    (fun P hP => ⟨dU.max P hP, hB P hP⟩)
  have place : ∀ P, ∃ (sf : ℕ) (nf : Fin (sf + 1) → ℕ) (τ : G) (cc : Fin (sf + 1) → Ql l), P ∈ U → TameTaylorWilesSystems.GeneratesProLInertia l L P τ ∧
      ∑ j, nf j = m * m' * c ∧ (∀ j, 0 < nf j) ∧ Function.Injective cc ∧
      (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ L P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen (tn (tn ra ra') W) τ).val ∧ TameTaylorWilesSystems.Exact nf (gen (tn (tn ra ra') W) τ).val ∧
      Antitone nf ∧ ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), HasParahoricFixedVector πa P b → HasParahoricFixedVector πa' P b' → Antitone b → Antitone b' →
        ∀ t, c * cgF m m' t (xt b) (xt b') ≤ ∑ i ∈ Finset.range t, xt nf i := fun P => by
    by_cases h : P ∈ U
    · obtain ⟨s, n, τ, cc, p⟩ := tt_at_place cg hTG (W := W) (πa := πa) (πa' := πa') (ra := ra) (ra' := ra') fd.1.fd
        (dU.max _ h) (dU.ne _ h) m0 m0' c0 hN (iw P h) (iw' P h) (ty P h) (ty' P h) (uW P h) (cU P h)
      exact ⟨s, n, τ, cc, fun _ => p⟩
    · exact ⟨0, 0, 1, 0, fun z => (h z).elim⟩
  choose sf nf τ cc hY using place
  have hU : (mkY T sf nf τ cc : TameTypeData l (m * m' * c)).U L = U := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dU.inv Q (tT Q hQ) g hg
    · exact cT P
  refine ⟨T, sf, nf, τ, cc, ⟨rT, hU.symm ▸ dU, hU.symm ▸ dis, fun P hP => cU P (tT P hP), fun P hP => tR P (tT P hP),
    fun P hP => (hY P (tT P hP)).2.1, fun P hP => (hY P (tT P hP)).2.2.1, fun P hP => (hY P (tT P hP)).1,
    fun P hP => (hY P (tT P hP)).2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.1⟩, hU, tT,
    fun P hP => mh1.not_out (cT P hP), fun P hP => ⟨box P hP, fun h => ?_⟩,
    fun P hP => (hY P (tT P hP)).2.2.2.2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.2.2.2⟩
  exact (hY P (tT P h)).2.2.2.2.2.1

end CMBaseChange
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace CMBaseChange
open PolarisedDeformation PolarisedDeformation.mt1

def UnD : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField L] [NumberField M] σ ι e' w D θ
  (W : Rep c (Ol l)) χ (B : Cusp L (Fin (n * c))) (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)),
  HarrisFields c L M Mt L₂ σ → Fil L M Mt L₂ σ ι e' w D θ W χ → 0 < n → (e + e' : ℤ) = hf (n * c) → A.Unitary → B.Unitary →
  IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) → IsAttachedIntegerExponent A ι e ρ → ∀ P : Ideal Zb, P.IsMaximal → loc L P ≤ Gal Mt → P ∉ D →
    ∀ s (b : Fin s → ℕ), HasParahoricFixedVector B P b → ∃ (s' : ℕ) (b' : Fin s' → ℕ), HasParahoricFixedVector A P b' ∧ ∀ t,
      ∑ j ∈ Finset.univ.filter (fun j : Fin s => (j : ℕ) < t), b j ≤
        c * ∑ j ∈ Finset.univ.filter (fun j : Fin s' => (j : ℕ) < t), b' j

theorem unD_of_unP (h : UnP) : UnD := fun l n c e _ L M Mt L₂ _ _ σ ι e' w D θ W χ B A ρ a b c' d f g i j P k m _ =>
  h l n c e L M Mt L₂ σ ι e' w D θ W χ B A ρ a b c' d f g i j P k m

section
variable {l m m' k u s e' : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin (m ^ 1 * k) → G} {ι : Ql l ≃+* ℂ} {w : Fin (m ^ 1 * k) → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep (m ^ 1 * k) (Ol l)} {χ : Cusp M (Fin 1)} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')}
  {ra rb : Rep m (Ol l)} {ra' rb' : Rep m' (Ol l)} {p₁ q₁ : Cusp L (Fin m)} {p₁' q₁' : Cusp L (Fin m')}

variable (x : Cx l m m' k u s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁')
include x

theorem tt_last₁ (cg : CgKer) (un : UnD) (hInd : H.Ind) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hAt : PolarisedDeformation.K.At)
    (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hLg : PolarisedDeformation.K.WeakTensorLocalConsequences) (hPbc : PolarisedDeformation.M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : PolarisedDeformation.K.Fl)
    {C : ℕ} (hC : L2a (m * m' * (m ^ 1 * k)) C) (lrg : Lrg C l L) (hN : m * m' * (m ^ 1 * k) < l)
    (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (cU : ∀ P ∈ U, loc L P ≤ Gal (cyc l))
    (rU : ∀ P ∈ U, ∀ g ∈ loc L P, red ra g = 1) (rU' : ∀ P ∈ U, ∀ g ∈ loc L P, red ra' g = 1)
    (WU : ∀ P ∈ U, loc L P ≤ Gal Mt ∧ ∀ g ∈ loc L P, red W g = 1)
    (ty : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (ty' : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * m' * (m ^ 1 * k)) (m * m' * (m ^ 1 * k) - 1) L P (tn (tn ra ra') W)) :
    ∃ (A₁ : Cusp L (Fin (m * m'))) (T : Finset (Ideal Zb)),
      Rg A₁ ∧ IsAttachedIntegerExponent A₁ ι (((m - 1) / 2 + (m' - 1) / 2 : ℕ) : ℤ) (tn ra ra') ∧
      (∀ φ, multisetSumset (A₁.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (m * m' * (m ^ 1 * k)) 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A₁ P) ∧
      (∀ P ∈ T, P ∈ U) ∧ (∀ P ∈ U, ∃ Q ∈ T, ∃ g ∈ Gal (kp L), P = g • Q) ∧
      ∀ P ∈ T, ∀ g ∈ Gal (kp L), ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), HasParahoricFixedVector πa P b → HasParahoricFixedVector πa' P b' → Antitone b → Antitone b' →
        ∃ (s'' : ℕ) (b'' : Fin s'' → ℕ), HasParahoricFixedVector A₁ (g • P) b'' ∧
          ∀ t, cgF m m' t (xt b) (xt b') ≤ ∑ i ∈ Finset.range t, xt b'' i := by
  have m0 := x.m0
  have m0' := x.m0'
  have c0 := x.c0
  have fL := x.fL
  have kL := x.kL
  have dvL := x.dvL
  obtain ⟨A, B', conjSelfDual₂, attA, kn, big, div, tyD⟩ := x.known_side hInd hLo hG hShp hUp hAt hGt hLg hPbc hAdq
  have notD : ∀ P ∈ U, P ∉ D := fun P hP z => Set.disjoint_left.1 dis z hP
  obtain ⟨T, sf, nf, τ, cc, ok, eU, tT, cT, hS, ex, hk⟩ := exists_unipotentType_data cg (W := W) (R' := tn (tn rb rb') W) (πa := πa) (πa' := πa')
    (ra := ra) (ra' := ra') (D := D) hTG hFl fL dU dis m0 m0' c0 hN x.fa.iwa x.fa'.iwa ty ty'
    (fun P hP => (x.fil.out P (dU.max _ hP) (notD P hP)).2.2 (dU.ne _ hP)) cU
    (fun P hP g hg => by
      rw [← x.red_tensor_eq₂ g hg.2, red_tensor]
      exact tensor_eq_one_of_eq_one₂ _ _ g (by rw [red_tensor]; exact tensor_eq_one_of_eq_one₂ _ _ g (rU P hP g hg) (rU' P hP g hg)) ((WU P hP).2 g hg)) box
  have onm : Odd (m * m') := x.om.mul x.om'
  have n1 : 1 < m * m' := by
    have := x.pm.pm.one_lt
    nlinarith [x.pm.lt]
  have oN : Odd (m * m' * (m ^ 1 * k)) := onm.mul x.odd_pow_one_mul_of_setting
  have isρ : IsRep (Gal L) (tn ra ra') := isRep_tensor₂ (x.aa.1.mono (Gal_anti kL)) (x.aa'.1.mono (Gal_anti kL))
  have polρ := x.polarised_gen_tensor hLo hG
  have e3 : 2 * ((m - 1) / 2 + (m' - 1) / 2) + 2 * e' = m * m' * (m ^ 1 * k) - 1 := by
    have := x.hE
    obtain ⟨t, ht⟩ := oN
    omega
  have pol : Pol (kp L) L (eps l) (gen (tn (tn ra ra') W)) := fun s hs hn g hg => by
    have := polarisation_tensor₂ polρ x.fil.pol s hs hn g hg
    rwa [e3] at this
  have tgt : Tgt L (tn (tn ra ra') W) (tn (tn rb rb') W) (D ∪ (mkY T sf nf τ cc : TameTypeData l (m * m' * (m ^ 1 * k))).U L) := by
    refine ⟨isRep_tensor₂ isρ x.fil.rep, pol, ⟨1, fun g hg => ?_⟩, fun P hP h hl g hg => ?_⟩
    · rw [← x.red_tensor_eq₂ g hg]; simp
    · rw [eU] at h
      have d : P ∉ D := fun z => h (.inl z)
      have d' : P ∉ U := fun z => h (.inr z)
      refine tensor_eq_one_of_eq_one₂ _ _ g (tensor_eq_one_of_eq_one₂ _ _ g (x.unr_of hLo hG x.fa m0 x.aa x.sa hP d d' hl g hg)
        (x.unr_of hLo hG x.fa' m0' x.aa' x.sa' hP d d' hl g hg)) ((x.fil.out P hP d).2.2 hl g hg)
  obtain ⟨B, ⟨w0, aB, sB, ut⟩, lev⟩ := hC l L ι B' (tn (tn rb rb') W) D (mkY T sf nf τ cc) kn x.two lrg ok big div true _ tgt hS
    (fun _ => ex)
  rw [eU] at sB
  have hE : (((m - 1) / 2 + (m' - 1) / 2 : ℕ) + e' : ℤ) = hf (m * m' * (m ^ 1 * k)) := by
    exact_mod_cast x.hE
  have ellL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P := fun P hP h =>
    mh1.spl_mono x.fK.1 fL.1 kL (x.ell P hP h)
  have gd : PolarisedDeformation.Gd B := fun P hP => by
    by_cases h : P ∈ D
    · exact .inl (dvL.spl P h)
    · by_cases h' : P ∈ U
      · exact .inl (dU.spl P h')
      · exact .inr (sB P hP h h')
  obtain ⟨A₁, rgA, attA₁, infA, lA⟩ := hUn l (m * m') (m ^ 1 * k) ((m - 1) / 2 + (m' - 1) / 2) L M Mt L₂ σ ι e' w D ∅ θ W χ B B' A
    (tn ra ra') (tn rb rb') x.har x.fil onm n1 dvL x.two ellL hE w0 gd aB isρ polρ conjSelfDual₂.1 kn.w0.1.1 attA
    ⟨W, θ, χ, w, x.fil, kn.att, fun _ _ _ _ _ _ => rfl⟩ (fun P hP => by
      obtain ⟨t, i1, i2⟩ := tyD P hP
      refine ⟨t, TensorProductLifting.irr_gen (irr_congr (fun g hg => (x.red_tensor_eq_tensor g (Gal_anti kL (x.leM hg.2))).symm) i1),
        TensorProductLifting.irr_gen (irr_congr (fun g hg => (x.red_tensor_eq₂ g hg.2).symm) i2), fun _ => ut P hP (Set.notMem_empty _)⟩)
  refine ⟨A₁, T, rgA, attA₁, infA, fun P hP d d' => (lA P hP).1 d (sB P hP d d'), tT, cT,
    fun P hP g hg s₁ s₂ b b' pa pa' a a' => ?_⟩
  have hU := tT P hP
  have lv : HasParahoricFixedVector B P (nf P) := by
    have := lev P hP
    rwa [if_pos rfl] at this
  have hgU : g • P ∈ U := dU.inv P hU g hg
  have tr : HasParahoricFixedVector B (g • P) (nf P) := ((hLo _ L B P oN.pos fL w0.1.1).2.2.2.2.2.2.2.2.2.2 g hg w0.1).2.2.2.2.2.2.1 _ _ lv (hk P hP).1
  obtain ⟨s'', b'', pf, le⟩ := un l (m * m') (m ^ 1 * k) ((m - 1) / 2 + (m' - 1) / 2) L M Mt L₂ σ ι e' w D θ W χ B A₁ (tn ra ra')
    x.har x.fil (Nat.mul_pos m0 m0') hE rgA.conjSelfDual₂.1 w0.1.1 aB attA₁ (g • P) (dU.max _ hgU) (WU _ hgU).1 (notD _ hgU) _ (nf P) tr
  refine ⟨s'', b'', pf, fun t => ?_⟩
  have h1 := (hk P hP).2 s₁ s₂ b b' pa pa' a a' t
  have h2 := le t
  rw [← sum_range_extend_eq_sum_filter, ← sum_range_extend_eq_sum_filter] at h2
  exact Nat.le_of_mul_le_mul_left (h1.trans h2) c0

end

end CMBaseChange
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace CMBaseChange
open PolarisedDeformation PolarisedDeformation.mt1

theorem tt_cg_sum {a b p : ℕ} (h : p ≤ a) (h' : p ≤ b) :
    ∑ i ∈ Finset.range p, (a + b - 1 - 2 * i) + (a - p) * (b - p) = a * b := by
  induction p with
  | zero => simp
  | succ p ih =>
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h'
    have := ih (by omega) (by omega)
    rw [Finset.sum_range_succ]
    have e1 : p + 1 + x - p = x + 1 := by omega
    have e2 : p + 1 + y - p = y + 1 := by omega
    have e3 : p + 1 + x - (p + 1) = x := by omega
    have e4 : p + 1 + y - (p + 1) = y := by omega
    have e5 : p + 1 + x + (p + 1 + y) - 1 - 2 * p = x + y + 1 := by omega
    rw [e1, e2] at this
    rw [e3, e4, e5]
    nlinarith

theorem tt_cgf_le (t a b : ℕ) : cgf t a b ≤ a * b := by
  have h := tt_cg_sum (a := a) (b := b) (p := min a b) (min_le_left _ _) (min_le_right _ _)
  have h2 : cgf t a b ≤ ∑ i ∈ Finset.range (min a b), (a + b - 1 - 2 * i) :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  omega

theorem sum_trp_le_sum (n : ℕ) (b : ℕ → ℕ) : ∑ r ∈ Finset.range n, transposedPartition n b r ≤ ∑ i ∈ Finset.range n, b i := by
  simp only [transposedPartition, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.card_filter]
  calc _ ≤ (Finset.range (b i)).card := Finset.card_le_card fun r hr => Finset.mem_range.2 (Finset.mem_filter.1 hr).2
    _ = b i := Finset.card_range _

theorem clebschGordanCount_le_mul {n m : ℕ} {b b' : ℕ → ℕ} (h : ∑ i ∈ Finset.range n, b i ≤ n) (h' : ∑ i ∈ Finset.range m, b' i ≤ m) (t : ℕ) :
    cgF n m t b b' ≤ n * m := by
  calc cgF n m t b b' ≤ ∑ r ∈ Finset.range n, ∑ r' ∈ Finset.range m, transposedPartition n b r * transposedPartition m b' r' :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => tt_cgf_le _ _ _
    _ = (∑ r ∈ Finset.range n, transposedPartition n b r) * ∑ r' ∈ Finset.range m, transposedPartition m b' r' := by rw [Finset.sum_mul_sum]
    _ ≤ n * m := Nat.mul_le_mul ((sum_trp_le_sum n b).trans h) ((sum_trp_le_sum m b').trans h')

theorem tt_one_block {n m : ℕ} {b b' f : ℕ → ℕ} (h : ∑ i ∈ Finset.range n, b i ≤ n) (h' : ∑ i ∈ Finset.range m, b' i ≤ m)
    (h0 : f 0 = n * m) (t : ℕ) : cgF n m t b b' ≤ ∑ i ∈ Finset.range t, f i := by
  cases t with
  | zero => simp [cgF, cgf]
  | succ t =>
    calc _ ≤ n * m := clebschGordanCount_le_mul h h' _
      _ = f 0 := h0.symm
      _ ≤ _ := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos t))

section
variable {l m m' k u s e' : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin (m ^ 1 * k) → G} {ι : Ql l ≃+* ℂ} {w : Fin (m ^ 1 * k) → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep (m ^ 1 * k) (Ol l)} {χ : Cusp M (Fin 1)} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')}
  {ra rb : Rep m (Ol l)} {ra' rb' : Rep m' (Ol l)} {p₁ q₁ : Cusp L (Fin m)} {p₁' q₁' : Cusp L (Fin m')}

variable (x : Cx l m m' k u s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁')
include x

theorem tt_last₂ (cg : CgKer) (un : UnD) (hInd : H.Ind) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hAt : PolarisedDeformation.K.At)
    (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hLg : PolarisedDeformation.K.WeakTensorLocalConsequences) (hPbc : PolarisedDeformation.M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : PolarisedDeformation.K.Fl)
    {C : ℕ} (hC : L2a (m * m' * (m ^ 1 * k)) C) (lrg : Lrg C l L) (hN : m * m' * (m ^ 1 * k) < l)
    (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (cU : ∀ P ∈ U, loc L P ≤ Gal (cyc l))
    (rU : ∀ P ∈ U, ∀ g ∈ loc L P, red ra g = 1) (rU' : ∀ P ∈ U, ∀ g ∈ loc L P, red ra' g = 1)
    (WU : ∀ P ∈ U, loc L P ≤ Gal Mt ∧ ∀ g ∈ loc L P, red W g = 1)
    (ty : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (ty' : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * m' * (m ^ 1 * k)) (m * m' * (m ^ 1 * k) - 1) L P (tn (tn ra ra') W)) :
    ∃ A₁ : Cusp L (Fin (m * m')), PTa p₁ p₁' A₁ ∧ ∀ P hP, P ∉ D → (P ∉ U → Sph A₁ P) ∧
      ParCl2 (PolarisedDeformation.pt L P hP).v (p₁.loc _) (p₁'.loc _) (A₁.loc _) := by
  have m0 := x.m0
  have m0' := x.m0'
  have c0 := x.c0
  have fL := x.fL
  have fK := x.fK
  have kL := x.kL
  obtain ⟨A₁, T, rgA, attA, infA, sphA, tT, cT, hk⟩ := tt_last₁ x cg un hInd hLo hG hShp hUp hAt hGt hLg hPbc hAdq hUn hTG hFl hC lrg hN
    dU dis cU rU rU' WU ty ty' box
  have ua := x.fa.rg.conjSelfDual₂.1
  have ua' := x.fa'.rg.conjSelfDual₂.1
  have upa := hUp m K L πa p₁ fK x.twr ua x.up x.bp
  have upa' := hUp m' K L πa' p₁' fK x.twr ua' x.up' x.bp'
  have ap : IsAttachedIntegerExponent p₁ ι (hf m) ra := ((hAt l m K ι πa (hf m) ra m0 ua x.aa).1 L p₁ kL).1 x.bp
  have ap' : IsAttachedIntegerExponent p₁' ι (hf m') ra' := ((hAt l m' K ι πa' (hf m') ra' m0' ua' x.aa').1 L p₁' kL).1 x.bp'
  have wt : IsWeakTensorProduct₃ p₁ p₁' A₁ := ((hAt l m L ι p₁ (hf m) ra m0 x.up ap).2.1 m' p₁' (hf m') ra' A₁ m0' ap').2 (by
    push_cast at attA
    exact attA)
  have csdA := rgA.conjSelfDual₂
  have uA := csdA.1
  have csd1 : IsUnitaryConjSelfDual p₁ := upa.2.1 x.fa.rg.conjSelfDual₂
  have csd1' : IsUnitaryConjSelfDual p₁' := upa'.2.1 x.fa'.rg.conjSelfDual₂
  have inf : ∀ φ, A₁.inf φ = multisetSumset (p₁.inf φ) (p₁'.inf φ) := fun φ => by
    refine PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) (fun h => ?_) ?_
    · have := congrArg Multiset.card h
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.card_zero] at this
      omega
    · rw [infA φ, (upa.2.2.2.2.2.1 u).1 x.fa.ap φ, (upa'.2.2.2.2.2.1 _).1 x.fa'.ap φ, weights_centred_eq_apM x.odd_pow_one_mul_of_setting x.hw]
      exact x.tile.symm
  refine ⟨A₁, ⟨csdA, wt, inf⟩, fun P hP hD => ⟨fun hU => sphA P hP hD hU, ?_⟩⟩
  by_cases hU : P ∈ U
  · have iw := (upa.2.2.2.2.2.2 P).2.2.1 (x.fa.iwa P hU)
    have iw' := (upa'.2.2.2.2.2.2 P).2.2.1 (x.fa'.iwa P hU)
    have iA := (hLg m m' L p₁ p₁' A₁ P fL x.up x.up' uA wt).2.1 iw iw'
    obtain ⟨_, f1⟩ := iw
    obtain ⟨_, f2⟩ := iw'
    obtain ⟨_, f3⟩ := iA
    refine ⟨f1, f2, f3, fun β β' a a' f f' => ?_⟩
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cT P hU
    have hQU := tT Q hQ
    have hg' := inv_mem hg
    have conj := fun {n : ℕ} (π : Cusp L (Fin n)) (n0 : 0 < n) (c : IsUnitaryConjSelfDual π) =>
      (hLo n L π (g • Q) n0 fL c.1).2.2.2.2.2.2.2.2.2.2 g⁻¹ hg' c
    have b1 : HasParahoricFixedVector p₁ Q (fun j : Fin β.r => AutomorphicTensorProduct.sz β j) := by
      have := (conj p₁ m0 csd1).2.2.2.2.2.2.1 β.r _ ⟨hP, β, rfl, fun _ => rfl, f⟩ (anti_b (fun _ => rfl) a)
      simpa using this
    have b2 : HasParahoricFixedVector p₁' Q (fun j : Fin β'.r => AutomorphicTensorProduct.sz β' j) := by
      have := (conj p₁' m0' csd1').2.2.2.2.2.2.1 β'.r _ ⟨hP, β', rfl, fun _ => rfl, f'⟩ (anti_b (fun _ => rfl) a')
      simpa using this
    have c1 : HasParahoricFixedVector πa Q (fun j : Fin β.r => AutomorphicTensorProduct.sz β j) :=
      (((upa.2.2.2.2.2.2 Q).2.2.2.2.1 (x.fa.iwa Q hQU)).1 _ _).2 b1
    have c2 : HasParahoricFixedVector πa' Q (fun j : Fin β'.r => AutomorphicTensorProduct.sz β' j) :=
      (((upa'.2.2.2.2.2.2 Q).2.2.2.2.1 (x.fa'.iwa Q hQU)).1 _ _).2 b2
    obtain ⟨s'', b'', ⟨hP', β'', h1, h2, h3⟩, le⟩ := hk Q hQ g hg _ _ _ _ c1 c2 (anti_b (fun _ => rfl) a) (anti_b (fun _ => rfl) a')
    refine ⟨β'', h3, fun t => ?_⟩
    have e1 : xt (fun j : Fin β.r => AutomorphicTensorProduct.sz β j) = AutomorphicTensorProduct.sz β := funext (xt_eq_sz rfl fun _ => rfl)
    have e2 : xt (fun j : Fin β'.r => AutomorphicTensorProduct.sz β' j) = AutomorphicTensorProduct.sz β' := funext (xt_eq_sz rfl fun _ => rfl)
    have e3 : xt b'' = AutomorphicTensorProduct.sz β'' := funext (xt_eq_sz h1 h2)
    have := le t
    rwa [e1, e2, e3] at this
  · have s1 := (upa.2.2.2.2.2.2 P).2.1 (x.fa.sph P hP hD hU)
    have s2 := (upa'.2.2.2.2.2.2 P).2.1 (x.fa'.sph P hP hD hU)
    obtain ⟨_, f1⟩ := kb.iwa_of_sph₂ s1
    obtain ⟨_, f2⟩ := kb.iwa_of_sph₂ s2
    obtain ⟨_, f3⟩ := kb.iwa_of_sph₂ (sphA P hP hD hU)
    refine ⟨f1, f2, f3, fun β β' _ _ _ _ => ?_⟩
    obtain ⟨_, h⟩ := sphA P hP hD hU
    have mm := Nat.mul_pos m0 m0'
    refine ⟨kb.hk (m * m') (m * m') mm le_rfl, kb.fixes_mono ((Subgroup.closure_le _).2 fun _ hg => hg.1) h, fun t => ?_⟩
    exact tt_one_block (sz_sum β m) (sz_sum β' m') (kb.hook_hk _ _ mm le_rfl).1 t

end

end CMBaseChange
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace CMBaseChange
open PolarisedDeformation PolarisedDeformation.mt1
variable {l : ℕ} [Fact l.Prime]

theorem tensor_transfer_unipotent_type_aux (cg : CgKer) (un : UnD) (hF : H.Fill) (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hIm : H.ImUp) (hInd : H.Ind) (hLg : PolarisedDeformation.K.WeakTensorLocalConsequences)
    (hPbc : PolarisedDeformation.M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal)
    {m m' k a₀ k₀ s C₁ C₂ C₃ : ℕ} (pm : PrimeRankParameters m m' k)
    (g1 : G4a (m * (m ^ a₀ * k₀)) C₁) (g2 : G4a (m' * (m ^ 2 * k)) C₂) (g3 : L2a (m * m' * (m ^ 1 * k)) C₃)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')} {ra rb : Rep m (Ol l)}
    {ra' rb' : Rep m' (Ol l)} {D U : Set (Ideal Zb)}
    (pk : k₀ = 1 ∨ k₀.Prime) (ok : Odd k₀) (km : k₀ ≠ m) (a2 : a₀ ≤ 2) (cop : (m ^ (a₀ - 1) * k₀).Coprime m)
    (jb : m ^ min a₀ 1 ≤ PrimeOrderBound m) (lr1 : Lrg C₁ l K) (lr2 : Lrg C₂ l K) (lr3 : Lrg C₃ l K) (hl1 : ¬ l ∣ m ^ a₀ * k₀)
    (hl2 : ¬ l ∣ m ^ 2 * k) (hN : m * m' * (m ^ 1 * k) < l)
    (tile : multisetSumset (multisetSumset (apM m (m ^ a₀ * k₀)) (apM m' (m ^ 2 * k))) (apM (m ^ 1 * k) s) = apM (m * m' * (m ^ 1 * k)) 1)
    (hwid : ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m + ((m ^ 2 * k : ℕ) : ℤ) * hf m' + (s : ℤ) * hf (m ^ 1 * k) = hf (m * m' * (m ^ 1 * k)))
    (dg : IsDivisionPlaceSet l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P) (kD₀ : ∀ P ∈ D, (k₀ : Zb) ∉ P)
    (residueCard_pow_not_modEq_one : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * m' * k) ≡ 1 [MOD l]) (dU : IsSplitPlaceSetAwayFromEll l K U) (dis : Disjoint D U)
    (fa : IsTypedIwahoriForm πa (m ^ a₀ * k₀) l D U) (fb : IsTypedIwahoriForm πb (m ^ a₀ * k₀) l D ∅) (fa' : IsTypedIwahoriForm πa' (m ^ 2 * k) l D U)
    (fb' : IsTypedIwahoriForm πb' (m ^ 2 * k) l D ∅) (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (ab : IsAttachedIntegerExponent πb ι (hf m) rb) (aa' : IsAttachedIntegerExponent πa' ι (hf m') ra')
    (ab' : IsAttachedIntegerExponent πb' ι (hf m') rb') (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb))
    (sa' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra')) (sb' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb')) (eqr : ∀ g ∈ Gal K, red ra g = red rb g)
    (red_eq_second : ∀ g ∈ Gal K, red ra' g = red rb' g) (ims : Ims 1 K ra ra') (pt' : PT πb πb') :
    ∃ (L : Fld) (_ : NumberField L) (π₁ : Cusp L (Fin m)) (π₁' : Cusp L (Fin m')) (A₁ : Cusp L (Fin (m * m'))),
      FieldTower₃ K L ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧ π₁.Unitary ∧ π₁'.Unitary ∧ IsWeakBaseChangeOf πa π₁ ∧ IsWeakBaseChangeOf πa' π₁' ∧
      PTa π₁ π₁' A₁ ∧ ∀ P hP, P ∉ D → (P ∉ U → Sph A₁ P) ∧
        ParCl2 (pt L P hP).v (π₁.loc _) (π₁'.loc _) (A₁.loc _) := by
  have lp : l.Prime := Fact.out
  have fK := fa.rg.fd
  have dv := dg.1
  have two := dg.2.1
  have m0 := pm.pm.pos
  have m0' := pm.pm'.pos
  have om : Odd m := pm.pm.odd_of_ne_two pm.m2
  have om' : Odd m' := pm.pm'.odd_of_ne_two fun z => by have := pm.lt; have := pm.pm.two_le; omega
  have ok' : Odd k := pm.pk.odd_of_ne_two pm.k2
  have oc : Odd (m ^ 1 * k) := by simpa using om.mul ok'
  have c0 : 0 < m ^ 1 * k := oc.pos
  have oN : Odd (m * m' * (m ^ 1 * k)) := (om.mul om').mul oc
  have i1 : IsRep (Gal K) ra := aa.1
  have i2 : IsRep (Gal K) ra' := aa'.1
  obtain ⟨X₁, f₁, g₁, k₁, t₁, c₁, u₁⟩ := hIm l m K ra fK i1
  obtain ⟨X₂, f₂, g₂, k₂, t₂, c₂, u₂⟩ := hIm l m' K ra' fK i2
  obtain ⟨X₃, f₃, g₃, k₃, t₃, c₃, u₃⟩ := hIm l (m * m') K (tn ra ra') fK (isRep_tensor₂ i1 i2)
  have l1 : X₁ ≤ X₁ ⊔ X₂ ⊔ X₃ := le_sup_left.trans le_sup_left
  have l2 : X₂ ≤ X₁ ⊔ X₂ ⊔ X₃ := le_sup_right.trans le_sup_left
  have l3 : X₃ ≤ X₁ ⊔ X₂ ⊔ X₃ := le_sup_right
  obtain ⟨K₁, tw, f1, dk, lD, lL, dU1, kil, ty, ty', cr, cr'⟩ := pre hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm pm g1 g2 pk ok km a2 cop
    jb lr1 lr2 hl1 hl2 dg kD kD₀ dU dis fa fa' aa aa' sa sa' (X₁ ⊔ X₂ ⊔ X₃) inferInstance
    (galOver_bot_sup (galOver_bot_sup g₁ g₂) g₃) (k₁.trans l1) (c₁.trans l1) (fun g hg => t₁ g (Gal_anti l1 hg))
    (fun g hg => t₂ g (Gal_anti l2 hg))
  have k1 := mh1.le_of_fieldTower₃ tw
  have := nf f1
  obtain ⟨X₄, f₄, g₄, k₄, -⟩ := hIm l m K₁ ra f1 (i1.mono (Gal_anti k1))
  have hle : (m - 1) / 2 + (m' - 1) / 2 ≤ (m * m' * (m ^ 1 * k) - 1) / 2 := by
    have a1 : m + m' ≤ m * m' + 1 := by nlinarith [pm.pm.one_lt, pm.pm'.one_lt]
    have a2' : m * m' ≤ m * m' * (m ^ 1 * k) := Nat.le_mul_of_pos_right _ c0
    omega
  let e' := (m * m' * (m ^ 1 * k) - 1) / 2 - ((m - 1) / 2 + (m' - 1) / 2)
  have hE : (m - 1) / 2 + (m' - 1) / 2 + e' = (m * m' * (m ^ 1 * k) - 1) / 2 := Nat.add_sub_of_le hle
  let w : Fin (m ^ 1 * k) → ℤ := fun j => e' + s * j - s * hf (m ^ 1 * k)
  have qD1 : ∀ P ∈ D, GaloisComparison.qq K₁ P ≡ 1 [MOD m] := fun P hP => by
    rw [mh1.residueCard_eq_of_split₂ k1 (dv.max _ hP) (lD P hP)]
    exact (dg.2.2 P hP).of_dvd (Dvd.dvd.mul_left (dvd_pow_self m (by norm_num)) 4)
  have dv1 := isSplitPlaceSetAwayFromEll_of_le fK f1 k1 dv
  have nD : D.Nonempty := by
    obtain ⟨P, h, -⟩ := two
    exact ⟨P, h⟩
  obtain ⟨L, M, Mt, L₂, iM, σ, θ, W, χ, h1, -, h3, h4, har, h6, h7, h8, fil, imW⟩ :=
    fillW (a := 1) (e := e') (w₀ := w) (X := (X₁ ⊔ X₂ ⊔ X₃) ⊔ X₄) hF hS hFl ι (Z := U) pm.pm pm.m2 (.inr pm.pk) ok' pm.km (by norm_num)
      (fun _ => rfl) f1 inferInstance (galOver_kp_of_galOver_bot (galOver_bot_sup (galOver_bot_sup (galOver_bot_sup g₁ g₂) g₃) g₄) (k₄.trans le_sup_right))
      dv1 qD1 kD nD dU1 dis (fun P hP hl' => mh1.spl_mono fK.1 f1.1 k1 (ell_of lr1 P hP hl')) (weights_reflect_eq_self oc fun _ => rfl)
  have tL : FieldTower₃ K L := tw.trans h1
  have kL := mh1.le_of_fieldTower₃ tL
  have k1L := mh1.le_of_fieldTower₃ h1
  have fL := har.fdL
  have := nf fL
  have locD : ∀ P ∈ D, loc K P ≤ Gal L := fun P hP g hg => h6 P (.inl hP) ⟨hg.1, lD P hP hg⟩
  have locl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L := fun P hP hl' g hg =>
    h6 P (.inr ⟨hP, hl'⟩) ⟨hg.1, lL P hP hl' hg⟩
  have dLd : LinearlyDisjointFromGalois K L (X₁ ⊔ X₂ ⊔ X₃) := disj_tr dk h3 le_sup_left
  have dMd : LinearlyDisjointFromGalois K Mt (X₁ ⊔ X₂ ⊔ X₃) := disj_tr dk h4 le_sup_left
  have kM : K ≤ Mt := kL.trans (le_of_harrisFields har)
  have sc : ∀ {n uu : ℕ} {U' : Set (Ideal Zb)} {π : Cusp K (Fin n)}, IsTypedIwahoriForm π uu l D U' → 0 < n → ∀ P ∈ D, IsSupercuspidalAt₂ π P :=
    fun {n uu U' π} h n0 P hP => by
      obtain ⟨e, ϑ, -, -, -, it⟩ := h.ty P hP
      exact (hLo n K π P n0 h.rg.fd h.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ it
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨p₁, up, bp⟩ := hBc m K L πa P₀ m0 fK tL fa.rg.conjSelfDual₂.1 (sc fa m0 _ h0) (locD _ h0)
  obtain ⟨q₁, uq, bq⟩ := hBc m K L πb P₀ m0 fK tL fb.rg.conjSelfDual₂.1 (sc fb m0 _ h0) (locD _ h0)
  obtain ⟨p₁', up', bp'⟩ := hBc m' K L πa' P₀ m0' fK tL fa'.rg.conjSelfDual₂.1 (sc fa' m0' _ h0) (locD _ h0)
  obtain ⟨q₁', uq', bq'⟩ := hBc m' K L πb' P₀ m0' fK tL fb'.rg.conjSelfDual₂.1 (sc fb' m0' _ h0) (locD _ h0)
  have cN : m ^ 1 * k ≤ m * m' * (m ^ 1 * k) := Nat.le_mul_of_pos_left _ (Nat.mul_pos m0 m0')
  have x : Cx l m m' k (m ^ a₀ * k₀) s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁' :=
    { pm := pm, dv := dv, two := two, fa := fa, fb := fb, fa' := fa', fb' := fb', aa := aa, ab := ab, aa' := aa', ab' := ab',
      sa := sa, sb := sb, sa' := sa', sb' := sb', eqr := eqr, red_eq_second := red_eq_second, pt := pt', twr := tL, har := har, fil := fil,
      imW := imW, locD := locD, localGroupLeGaloisGroup := locl,
      qD := fun P hP => by
        rw [mh1.residueCard_eq_of_split₂ k1L (dv.max _ hP) (h6 P (.inl hP))]
        simpa using (h8 P hP).1
      iD := fun P hP => by
        rw [mh1.inertia_inf_gal_eq_of_decomposition_le k1L (h6 P (.inl hP))]
        simpa using (h8 P hP).2
      residueCard_pow_not_modEq_one := residueCard_pow_not_modEq_one, im := (u₁ _ L l1 kL dLd).2.1 ims.1, im' := (u₂ _ L l2 kL dLd).2.1 ims.2.1,
      irL := (u₃ _ L l3 kL dLd).2.2 ims.2.2.1, irM := (u₃ _ Mt l3 kM dMd).2.2 ims.2.2.1,
      lc := fun z => by
        have := Nat.le_of_dvd c0 z
        omega
      l2 := fun z => by
        have : m ≤ m * m' * (m ^ 1 * k) := by
          calc m ≤ m * (m' * (m ^ 1 * k)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos m0' c0)
            _ = _ := by ring
        have := pm.pm.two_le
        omega
      ell := ell_of lr1, tile := tile, hE := hE, hw := fun _ => rfl, up := up, uq := uq, up' := up', uq' := uq',
      bp := bp, bq := bq, bp' := bp', bq' := bq' }
  have ie : ∀ P ∈ U, Ine P ⊓ Gal K₁ = Ine P ⊓ Gal L := fun P hP =>
    le_antisymm (fun g hg => ⟨hg.1, (h7 P hP).1 hg⟩) (inf_le_inf_left _ (Gal_anti k1L))
  have locU : ∀ P ∈ U, loc L P ≤ Gal (X₁ ⊔ X₂ ⊔ X₃) := fun P hP => (loc_mono k1L).trans (kil P hP)
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * m' * (m ^ 1 * k)) (m * m' * (m ^ 1 * k) - 1) L P (tn (tn ra ra') W) := fun P hP hl => by
    obtain ⟨c1, h, d1, b1⟩ := cr P hP hl
    obtain ⟨c2, h', d2, b2⟩ := cr' P hP hl
    have eL : loc K P = loc L P := (mh1.loc_eq kL (locl P hP hl)).symm
    obtain ⟨-, crW, dRW⟩ := fil.ell P hP hl
    have hc := mh1.hf2 oc
    have hNn := mh1.hf2 oN
    have hE' : (hf m + hf m' + (e' : ℤ)) = hf (m * m' * (m ^ 1 * k)) := by exact_mod_cast hE
    have hpos : 0 < m * m' * (m ^ 1 * k) := oN.pos
    refine box_R hS (x₀ := hf m - ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m) (x₁ := hf m + ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m)
      (x₀' := hf m' - ((m ^ 2 * k : ℕ) : ℤ) * hf m') (x₁' := hf m' + ((m ^ 2 * k : ℕ) : ℤ) * hf m')
      (y₀ := e' - s * hf (m ^ 1 * k)) (y₁ := e' + s * hf (m ^ 1 * k)) ⟨fL.1.fd, hP, hl⟩
      ((i1.mono (Gal_anti kL)).mono loc_le) ((i2.mono (Gal_anti kL)).mono loc_le) (fil.rep.mono loc_le)
      (cris_loc eL inferInstance c1) (cris_loc eL inferInstance c2) crW
      (deRham_of_loc_eq₂ eL inferInstance d1) (deRham_of_loc_eq₂ eL inferInstance d2) dRW b1 b2 ?_ ?_ ?_
    · intro y hy
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
      have j0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
      have j1 : ((j : ℕ) : ℤ) ≤ (((m ^ 1 * k : ℕ)) : ℤ) - 1 := by
        have := j.2
        omega
      have s0 : (0 : ℤ) ≤ (s : ℤ) := by positivity
      have q1 := mul_nonneg s0 j0
      have q2 := mul_le_mul_of_nonneg_left j1 s0
      rw [← hc] at q2
      simp only [w]
      constructor <;> linarith
    · linarith
    · rw [Nat.cast_pred hpos]
      linarith
  obtain ⟨A₁, pta, fin⟩ := tt_last₂ x cg un hInd hLo hG hShp hUp hAt hGt hLg hPbc hAdq hUn hTG hFl g3 (lrg_of_loc_le lr3 locl) hN
    (isSplitPlaceSetAwayFromEll_of_le f1 fL k1L dU1) dis (fun P hP => (locU P hP).trans (Gal_anti (c₁.trans l1)))
    (fun P hP g hg => t₁ g (Gal_anti l1 (locU P hP hg))) (fun P hP g hg => t₂ g (Gal_anti l2 (locU P hP hg)))
    (fun P hP => ⟨(h7 P hP).2.1, (h7 P hP).2.2⟩)
    (fun P hP τ g s b pf => ty P hP τ (lgen_of_inertia_eq (ie P hP).symm g) s b pf)
    (fun P hP τ g s b pf => ty' P hP τ (lgen_of_inertia_eq (ie P hP).symm g) s b pf) box
  exact ⟨L, inferInstance, p₁, p₁', A₁, tL, locD, up, up', bp, bp', pta, fin⟩

end CMBaseChange
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace CMBaseChange
open PolarisedDeformation PolarisedDeformation.mt1
theorem tensorTransferUnipotentType_of_hypotheses (cg : CgKer) (un : UnD) (hF : H.Fill) (hS : K.Sim) (hFl : K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hGt : K.InertialTypeCompatibility) (hIm : H.ImUp) (hInd : H.Ind) (hLg : K.WeakTensorLocalConsequences)
    (hPbc : M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hG4 : G4) (hL2 : L2) : UnipotentTypeTransfer.TensorTransferUnipotentType := by
  intro m m' k pm
  obtain ⟨Ca, ga⟩ : ∃ C, mt1.G4a (m * (m ^ 0 * 1)) C := hG4 _
  obtain ⟨Cb, gb⟩ : ∃ C, mt1.G4a (m * (m ^ 1 * k)) C := hG4 _
  obtain ⟨C2, g2⟩ : ∃ C, mt1.G4a (m' * (m ^ 2 * k)) C := hG4 _
  obtain ⟨C3, g3⟩ := mt1.l2a hL2 (m * m' * (m ^ 1 * k))
  refine ⟨Ca + Cb + C2 + C3 + m * m' * (m ^ 1 * k) + m ^ 2 * k + m + 1,
    fun l u _ K _ ι πa πb πa' πb' ra rb ra' rb' D U hu lrg dg kD residueCard_pow_not_modEq_one dU dis fa fb fa' fb' aa ab aa' ab' sa sb sa' sb' isoa isoa' ims pt => ?_⟩
  have lp : l.Prime := Fact.out
  obtain ⟨r₂, a₂, s₂, e₂⟩ := mt1.same_red ab sb isoa
  obtain ⟨r₂', a₂', s₂', e₂'⟩ := mt1.same_red ab' sb' isoa'
  have hl0 := lrg.1
  have kp0 : 0 < k := pm.pk.pos
  have m0 := pm.pm.pos
  have m0' := pm.pm'.pos
  have hN : m * m' * (m ^ 1 * k) < l := by omega
  have nd2 : ¬ l ∣ m ^ 2 * k := fun z => by
    have := Nat.le_of_dvd (by positivity) z
    omega
  have lr : ∀ {C' : ℕ}, C' ≤ Ca + Cb + C2 + C3 + m * m' * (m ^ 1 * k) + m ^ 2 * k + m + 1 → Lrg C' l K := fun h => ⟨by omega, lrg.2⟩
  have ha := mh1.hf2 (pm.pm.odd_of_ne_two pm.m2)
  have hb := mh1.hf2 (pm.pm'.odd_of_ne_two fun z => by have := pm.lt; have := pm.pm.two_le; omega)
  have oc : Odd (m ^ 1 * k) := by simpa using (pm.pm.odd_of_ne_two pm.m2).mul (pm.pk.odd_of_ne_two pm.k2)
  have hc := mh1.hf2 oc
  have hd := mh1.hf2 (((pm.pm.odd_of_ne_two pm.m2).mul (pm.pm'.odd_of_ne_two fun z => by have := pm.lt; have := pm.pm.two_le; omega)).mul oc)
  have c1 : ((m ^ 1 * k : ℕ) : ℤ) = (m : ℤ) * k := by push_cast; ring
  have c2 : ((m * m' * (m ^ 1 * k) : ℕ) : ℤ) = (m : ℤ) * m' * (m * k) := by push_cast; ring
  have c3 : ((m ^ 2 * k : ℕ) : ℤ) = (m : ℤ) ^ 2 * k := by push_cast; ring
  rw [c1] at hc
  rw [c2] at hd
  rcases hu with rfl | rfl
  · have e : m ^ 0 * 1 = 1 := by simp
    have fa0 : IsTypedIwahoriForm πa (m ^ 0 * 1) l D U := by rw [e]; exact fa
    have fb0 : IsTypedIwahoriForm πb (m ^ 0 * 1) l D ∅ := by rw [e]; exact fb
    refine tensor_transfer_unipotent_type_aux cg un hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm hInd hLg hPbc hAdq hUn hTG (a₀ := 0) (k₀ := 1) (s := m) pm ga g2 g3
      (.inl rfl) odd_one (fun z => by have := pm.pm.one_lt; omega) (by norm_num) (by simp)
      (by simpa using Nat.succ_le_of_lt (m0.trans_le (mt1.le_primeOrderBound m))) (lr (by omega)) (lr (by omega)) (lr (by omega))
      (by rw [e]; exact fun z => lp.one_lt.ne' (Nat.dvd_one.1 z)) nd2 hN (by rw [e]; exact mt1.sumM_apM_one_tiling m m' k) ?_ dg kD
      (fun P hP => by simpa using (Ideal.ne_top_iff_one _).1 (dg.1.max P hP).ne_top) residueCard_pow_not_modEq_one dU dis fa0 fb0 fa' fb' aa a₂ aa' a₂' sa s₂ sa' s₂' e₂ e₂' ims pt
    rw [e, c3]
    have : 2 * ((1 : ℕ) * hf m + (m : ℤ) ^ 2 * k * hf m' + (m : ℤ) * hf (m ^ 1 * k)) = 2 * hf (m * m' * (m ^ 1 * k)) := by
      linear_combination ha + (m : ℤ) ^ 2 * k * hb + (m : ℤ) * hc - hd
    exact mul_left_cancel₀ two_ne_zero this
  · have e : m ^ 1 * k = m * k := by simp
    have fa0 : IsTypedIwahoriForm πa (m ^ 1 * k) l D U := by rw [e]; exact fa
    have fb0 : IsTypedIwahoriForm πb (m ^ 1 * k) l D ∅ := by rw [e]; exact fb
    refine tensor_transfer_unipotent_type_aux cg un hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm hInd hLg hPbc hAdq hUn hTG (a₀ := 1) (k₀ := k) (s := 1) pm gb g2 g3
      (.inr pm.pk) (pm.pk.odd_of_ne_two pm.k2) pm.km (by norm_num)
      (by simpa using (Nat.coprime_primes pm.pk pm.pm).2 pm.km)
      (by simpa using mt1.le_primeOrderBound m) (lr (by omega)) (lr (by omega)) (lr (by omega))
      (fun z => by
        have := Nat.le_of_dvd (by positivity) z
        have : m ^ 1 * k ≤ m * m' * (m ^ 1 * k) := Nat.le_mul_of_pos_left _ (Nat.mul_pos m0 m0')
        omega) nd2 hN (by have := mt1.sumM_apM_mul_tiling m m' k; rwa [← e] at this) ?_ dg kD kD residueCard_pow_not_modEq_one dU dis fa0 fb0 fa' fb' aa a₂ aa' a₂' sa s₂ sa' s₂' e₂ e₂' ims pt
    rw [c1, c3, Nat.cast_one, one_mul]
    have : 2 * ((m : ℤ) * k * hf m + (m : ℤ) ^ 2 * k * hf m' + hf (m ^ 1 * k)) = 2 * hf (m * m' * (m ^ 1 * k)) := by
      linear_combination (m : ℤ) * k * ha + (m : ℤ) ^ 2 * k * hb + hc - hd
    exact mul_left_cancel₀ two_ne_zero this

end CMBaseChange
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace CMBaseChange
open PolarisedDeformation PolarisedDeformation.mm1

theorem tt_main (hy : mm1.Hy) (hT2 : UnipotentTypeTransfer.TensorTransferUnipotentType) : UnipotentTypeTransfer.Main2 := by
  intro m m' k K₀ K _ _ π₀ τ τ' D U pm fd₀ twK w0 dg hk keepK seed same pots dvU dj fτ fτ'
  have fdK : Fd K := fτ.rg.fd
  have m0 : 0 < m := pm.pm.pos
  have m0' : 0 < m' := pm.pm'.pos
  have k0' : 0 < k := pm.pk.pos
  have mlt := pm.lt
  have m2 := pm.pm.two_le
  have N0 : 0 < m * m' * k := by positivity
  have dm := dg.1.max
  obtain ⟨C₀, hC₀⟩ := big_l (K := K) m m' k N0 dg.1
  obtain ⟨Ct, hT⟩ := hT2 m m' k pm
  obtain ⟨BU, hBU⟩ := dvU.fin
  obtain ⟨B₀, hB₀⟩ := (hy.lo m K₀ π₀ ⊥ m0 fd₀ w0.1.1).2.2.1
  obtain ⟨N₀, fN₀, gN₀, hN₀⟩ := pots
  obtain ⟨l, hl, Cl, lr⟩ := exists_large_prime_split_completely K inferInstance (C₀ + Ct + Classical.choose (hy.cong1 m (m * k)) +
    Classical.choose (hy.cong1 m' (m ^ 2 * k)) + BU.sup id + B₀.sup id)
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨nD, nq, b1, b2, b3, b4⟩ := hC₀ l hl (by omega)
  have l2 : ¬ l ∣ m ^ 2 * k := fun h => by have := Nat.le_of_dvd (by positivity) h; omega
  have nU : ∀ P ∈ U, (l : Zb) ∉ P := fun P hP => not_mem_of_big (dvU.max P hP) (hBU P hP) hl (by omega)
  haveI := fN₀
  haveI := fd_cyc (n := l) hl.pos
  obtain ⟨K₁, t01, fd1, kD1, lr1, kZ1⟩ := exists_tower_split_local hy.fl fdK (N := N₀ ⊔ cyc l) inferInstance
    (galOver_sup gN₀ (galOver_cyc l)) (D := D) (Z := U ∪ {P | P.IsMaximal ∧ ¬ Off B₀ P ∧ P ∉ D})
    (BZ := BU ∪ B₀) hl dg.1 lr
    (fun P hP => hP.elim (fun h => ⟨dvU.max P h, not_off_mono Finset.subset_union_left (hBU P h)⟩)
      fun h => ⟨h.1, not_off_mono Finset.subset_union_right h.2.1⟩)
    (fun P hP => hP.elim (fun h hD => Set.disjoint_left.1 dj hD h) fun h => h.2.2)
    (fun P hP => hP.elim (nU P) fun h => not_mem_of_big h.1 h.2.1 hl (by omega))
  haveI : NumberField K₁ := mt1.nf fd1
  have le01 := mh1.le_of_fieldTower₃ t01
  have keep01 : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P hP => by rw [← (kD1 P hP).2]; exact inf_le_right
  obtain ⟨P₀, hP₀, -⟩ := dg.2.1
  obtain ⟨τa, va, bca⟩ := hy.baseChangeSupercuspidal₂ m K K₁ τ P₀ m0 fdK t01 fτ.rg.conjSelfDual₂.1 (lo_sc hy.lo fτ.rg (fτ.ty P₀ hP₀)) (keep01 P₀ hP₀)
  obtain ⟨τa', va', bca'⟩ := hy.baseChangeSupercuspidal₂ m' K K₁ τ' P₀ m0' fdK t01 fτ'.rg.conjSelfDual₂.1 (lo_sc hy.lo fτ'.rg (fτ'.ty P₀ hP₀))
    (keep01 P₀ hP₀)
  have fτl : IsTypedIwahoriForm τ (m * k) l D U := typedForm_l fτ ⟨m' * k, by ring⟩ nq
  have fτl' : IsTypedIwahoriForm τ' (m ^ 2 * k) l D U := typedForm_l fτ' ⟨m * k, by ring⟩ nq
  have fa : IsTypedIwahoriForm τa (m * k) l D U := isTypedIwahoriForm_baseChange hy.up fdK t01 fτ.rg.conjSelfDual₂.1 va bca dm keep01 fτl
  have fa' : IsTypedIwahoriForm τa' (m ^ 2 * k) l D U := isTypedIwahoriForm_baseChange hy.up fdK t01 fτ'.rg.conjSelfDual₂.1 va' bca' dm keep01 fτl'
  have dgl1 : IsDivisionPlaceSet l m K₁ D := isDivisionPlaceSet_of_notMem (degreeSet_up fdK fd1 le01 keep01 dg) nD
  have dvU1 : IsSplitPlaceSetAwayFromEll l K₁ U := ⟨dvU.max, fun P hP => mh1.spl_mono fdK.1 fd1.1 le01 (dvU.spl P hP), nU, dvU.fin,
    fun P hP g hg => dvU.inv P hP g (Gal_anti (mh1.maximalReal_mono le01) hg)⟩
  have cy : ∀ P ∈ U, loc K₁ P ≤ Gal (cyc l) := fun P hP => (kZ1 P (Or.inl hP)).trans (Gal_anti le_sup_right)
  obtain ⟨τ₁, rg1, ap1, cg1, tyT1, ty1, ps1, sp1⟩ :=
    cong_step hy ι fa ⟨by omega, lr1⟩ dgl1.1 dvU1 ⟨P₀, hP₀⟩ dj cy (by positivity)
  obtain ⟨τ₁', rg1', ap1', cg1', -, ty1', ps1', sp1'⟩ :=
    cong_step hy ι fa' ⟨by omega, lr1⟩ dgl1.1 dvU1 ⟨P₀, hP₀⟩ dj cy (by positivity)
  obtain ⟨N₁, fN₁, gN₁, k1⟩ := hy.kill m K₁ τ₁ U BU fd1 rg1.conjSelfDual₂.1 hBU
  obtain ⟨N₁', fN₁', gN₁', k1'⟩ := hy.kill m' K₁ τ₁' U BU fd1 rg1'.conjSelfDual₂.1 hBU
  haveI := fN₁
  haveI := fN₁'
  obtain ⟨E₁, t12, fd2, kD2, lr2, kZ2⟩ := exists_tower_split_local hy.fl fd1 (N := N₁ ⊔ N₁') inferInstance (galOver_sup gN₁ gN₁')
    (D := D) (Z := U) (BZ := BU) hl (degreeSet_up fdK fd1 le01 keep01 dg).1 lr1 (fun P hP => ⟨dvU.max P hP, hBU P hP⟩)
    (fun P hP hD => Set.disjoint_left.1 dj hD hP) nU
  haveI : NumberField E₁ := mt1.nf fd2
  have le12 := mh1.le_of_fieldTower₃ t12
  have keep12 : ∀ P ∈ D, loc K₁ P ≤ Gal E₁ := fun P hP => by rw [← (kD2 P hP).2]; exact inf_le_right
  obtain ⟨σ, v, bc⟩ := hy.baseChangeSupercuspidal₂ m K₁ E₁ τa P₀ m0 fd1 t12 va (lo_sc hy.lo fa.rg (fa.ty P₀ hP₀)) (keep12 P₀ hP₀)
  obtain ⟨σ', v', bc'⟩ := hy.baseChangeSupercuspidal₂ m' K₁ E₁ τa' P₀ m0' fd1 t12 va' (lo_sc hy.lo fa'.rg (fa'.ty P₀ hP₀)) (keep12 P₀ hP₀)
  obtain ⟨σ₁, v1, bc1⟩ := hy.baseChangeSupercuspidal₂ m K₁ E₁ τ₁ P₀ m0 fd1 t12 rg1.conjSelfDual₂.1 (lo_sc hy.lo rg1 (ty1 P₀ hP₀)) (keep12 P₀ hP₀)
  obtain ⟨σ₁', v1', bc1'⟩ := hy.baseChangeSupercuspidal₂ m' K₁ E₁ τ₁' P₀ m0' fd1 t12 rg1'.conjSelfDual₂.1 (lo_sc hy.lo rg1' (ty1' P₀ hP₀))
    (keep12 P₀ hP₀)
  have fσ : IsTypedIwahoriForm σ (m * k) l D U := isTypedIwahoriForm_baseChange hy.up fd1 t12 va v bc dm keep12 fa
  have fσ' : IsTypedIwahoriForm σ' (m ^ 2 * k) l D U := isTypedIwahoriForm_baseChange hy.up fd1 t12 va' v' bc' dm keep12 fa'
  have fσ₁ : IsTypedIwahoriForm σ₁ (m * k) l D ∅ := isTypedIwahoriForm_empty_of_spherical hy fd1 t12 rg1 ap1 ty1 sp1 ps1 v1 bc1 dm keep12
    fun P hP => (k1 E₁ σ₁ t12 v1 bc1 P hP ((kZ2 P hP).trans (Gal_anti le_sup_left))).1
  have fσ₁' : IsTypedIwahoriForm σ₁' (m ^ 2 * k) l D ∅ := isTypedIwahoriForm_empty_of_spherical hy fd1 t12 rg1' ap1' ty1' sp1' ps1' v1' bc1' dm keep12
    fun P hP => (k1' E₁ σ₁' t12 v1' bc1' P hP ((kZ2 P hP).trans (Gal_anti le_sup_right))).1
  have leKE := le01.trans le12
  have keep02 : ∀ P ∈ D, loc K P ≤ Gal E₁ := fun P hP => keep_tr le01 (keep01 P hP) (keep12 P hP)
  have twKE : FieldTower₃ K E₁ := t01.trans t12
  have dg2 : IsDivisionPlaceSet 1 m E₁ D := degreeSet_up fdK fd2 leKE keep02 dg
  have dgl2 : IsDivisionPlaceSet l m E₁ D := isDivisionPlaceSet_of_notMem dg2 nD
  have tw0E : FieldTower₃ K₀ E₁ := twK.trans twKE
  have keep0E : ∀ P ∈ D, loc K₀ P ≤ Gal E₁ ∧ HasLargePrimeOrderType π₀ 1 P := fun P hP =>
    ⟨keep_tr (mh1.le_of_fieldTower₃ twK) (keepK P hP).1 (keep02 P hP), (keepK P hP).2⟩
  have sph0 : ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin m)), FieldTower₃ E₁ K' → π'.Unitary → IsWeakBaseChangeOf π₀ π' →
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P := by
    intro K' _ π' t u b P hP hD
    have t0 : FieldTower₃ K₀ K' := tw0E.trans t
    by_cases o : Off B₀ P
    · exact sph_up hy.up fd₀ t0 w0.1.1 u b (hB₀ P hP o)
    · exact hN₀ K' π' t0 u b P hP hD (((loc_mono (le12.trans (mh1.le_of_fieldTower₃ t))).trans
        (kZ1 P (Or.inr ⟨hP, o, hD⟩))).trans (Gal_anti le_sup_left))
  have same' : ∃ P ∈ D, HaveTypesOfSameOrder π₀ σ₁ P := by
    obtain ⟨P, hP, e, ϑ, ϑ', pe, J, t0, t1⟩ := same
    exact ⟨P, hP, e, ϑ, ϑ', pe, J, t0, isDepthZeroSupercuspidalType_baseChange hy.up fd1 t12 rg1.conjSelfDual₂.1 v1 bc1 (dm P hP) (keep12 P hP)
      (tyT1 P hP e ϑ' (isDepthZeroSupercuspidalType_baseChange hy.up fdK t01 fτ.rg.conjSelfDual₂.1 va bca (dm P hP) (keep01 P hP) t1))⟩
  have pt1 : PT σ₁ σ₁' := stage2 hy pm fd₀ w0 tw0E dg2 hk keep0E seed sph0 same' (isTypedIwahoriForm_one₂ fσ₁) (isTypedIwahoriForm_one₂ fσ₁')
  obtain ⟨ra, rb, ra', rb', ara, arb, ara', arb', sra, srb, sra', srb', i, i', I⟩ :=
    reps_step hy pm ι fd1 le12 fa.rg fa'.rg rg1 rg1' fa.ty fa'.ty ty1 ty1' cg1 cg1' dgl1
      (fun P hP h g hg => lr1 P hP h hg.1) dgl2 hk lr2 fσ fσ₁ fσ' fσ₁' bc bc1 bc' bc1' b1 b2 l2
  have nq2 : ∀ P ∈ D, ¬ GaloisComparison.qq E₁ P ^ (m * m' * k) ≡ 1 [MOD l] := fun P hP => by
    rw [mh1.residueCard_eq_of_split₂ leKE (dm P hP) (keep02 P hP)]; exact nq P hP
  have dvU2 : IsSplitPlaceSetAwayFromEll l E₁ U := ⟨dvU.max, fun P hP => mh1.spl_mono fdK.1 fd2.1 leKE (dvU.spl P hP), nU, dvU.fin,
    fun P hP g hg => dvU.inv P hP g (Gal_anti (mh1.maximalReal_mono leKE) hg)⟩
  obtain ⟨L, _, π₁, π₁', A₁, tL, kL, u1, u1', bcL, bcL', pta, hs⟩ := hT l (m * k) E₁ ι σ σ₁ σ' σ₁' ra rb ra' rb' D U
    (Or.inr rfl) ⟨by omega, lr2⟩ dgl2 hk nq2 dvU2 dj fσ fσ₁ fσ' fσ₁' ara arb ara' arb' sra srb sra' srb' i i' I pt1
  have twKL : FieldTower₃ K L := twKE.trans tL
  have keepL : ∀ P ∈ D, loc K P ≤ Gal L := fun P hP => keep_tr leKE (keep02 P hP) (kL P hP)
  obtain ⟨Rτ, aRτ, -⟩ := exists_attached_semisimple_of_split hy ι fτ.rg fτl.ty (isDivisionPlaceSet_of_notMem dg nD) (fun P hP h g hg => lr P hP h hg.1)
  obtain ⟨Rτ', aRτ', -⟩ := exists_attached_semisimple_of_split hy ι fτ'.rg fτl'.ty (isDivisionPlaceSet_of_notMem dg nD) (fun P hP h g hg => lr P hP h hg.1)
  have bcτ : IsWeakBaseChangeOf τ π₁ := baseChange_trans_of_attached hy.att m0 fτ.rg.conjSelfDual₂.1 v aRτ leKE (mh1.le_of_fieldTower₃ tL)
    (baseChange_trans_of_attached hy.att m0 fτ.rg.conjSelfDual₂.1 va aRτ le01 le12 bca bc) bcL
  have bcτ' : IsWeakBaseChangeOf τ' π₁' := baseChange_trans_of_attached hy.att m0' fτ'.rg.conjSelfDual₂.1 v' aRτ' leKE (mh1.le_of_fieldTower₃ tL)
    (baseChange_trans_of_attached hy.att m0' fτ'.rg.conjSelfDual₂.1 va' aRτ' le01 le12 bca' bc') bcL'
  obtain ⟨Pa, hPa, Pb, hPb, far, -, -⟩ := dg.2.1
  have hP2 : ∀ P ∈ D, Spl K P ∧ loc K P ≤ Gal L ∧ HasLargePrimeOrderType τ 1 P ∧ HasLargePrimeOrderType τ' 1 P :=
    fun P hP => ⟨dg.1.spl P hP, keepL P hP, fτ.ty P hP, fτ'.ty P hP⟩
  obtain ⟨A, ptA, bcA⟩ := (hy.auxLiftingHypothesis m m' (m * k) (m ^ 2 * k) K L τ τ' π₁ π₁' ![Pa, Pb] pm.pm pm.pm' pm.lt.ne twKL
    fτ.rg fτ'.rg fτ.ap fτ'.ap (by positivity) (le_of_eq (by ring)) u1 u1' bcτ bcτ' (by simpa using far)
    (fun i => by fin_cases i; exacts [hP2 Pa hPa, hP2 Pb hPb])).1 A₁ pta
    (fun P ⟨hP, _⟩ _ ns => (hs P hP (fun h => ns (dg.1.spl P h))).1 (fun h => ns (dvU.spl P h)))
  refine ⟨A, L, inferInstance, π₁, π₁', A₁, ptA, fun P hP hD hU => ?_, twKL, keepL, u1, u1', pta.1.1, bcτ, bcτ',
    bcA, fun P hP hD => (hs P hP hD).2⟩
  exact (hy.lg m m' K τ τ' A P fdK fτ.rg.conjSelfDual₂.1 fτ'.rg.conjSelfDual₂.1 ptA.1.1 ptA.2.1).2.2.1 L A₁ twKL pta.1.1 bcA
    (fτ.sph P hP hD hU) (fτ'.sph P hP hD hU) ((hs P hP hD).1 hU)

end CMBaseChange
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct PolarisedDeformation PolarisedDeformation.mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem tt_stage (I : SIn) (main2 : UnipotentTypeTransfer.Main2) {k : Fld} [NumberField k] [IsCMField k] {m m' kk : ℕ} {D : Set (Ideal Zb)} (hp : PrimeRankParameters m m' kk) (hk : Fd k) (uk : IsUnramifiedCMField k)
    (hkD : ∀ P ∈ D, (kk : Zb) ∉ P)
    {S : Finset (AutomorphicTensorProduct.Pl k)} (hD : DD k m S D) {P₀ P₁ : Ideal Zb} (h0 : P₀ ∈ D) (h1 : P₁ ∈ D)
    (far : Far P₀ P₁) {π₀ : Cusp k (Fin m)} (w0 : W0 π₀) (t0 : ∀ P ∈ D, HasLargePrimeOrderType π₀ 1 P) (seed : ∃ P ∈ D, PSeed π₀ P)
    (pot : IsPotentiallySphericalOutside π₀ D) {τ : Cusp k (Fin m)} {τ' : Cusp k (Fin m')} (hm : 0 < m) (hm' : 0 < m') (hmm : 0 < m * m')
    (fτ : TypedForm (m * kk) τ D) (fτ' : TypedForm (m ^ 2 * kk) τ' D) (same : ∃ P ∈ D, HaveTypesOfSameOrder π₀ τ P)
    (hH : HilbertNinetyTowerProperty S {cf τ hm, cf τ' hm'}) (B : Finset (AutomorphicTensorProduct.Pl k)) :
    ∃ (k₁ : Fld) (_ : NumberField k₁) (_ : IsCMField k₁) (s₁ : G) (σ₁ : k₁ ≃+* k₁) (η₁ : Hecke k)
      (C : CycExt k k₁ 2 s₁ σ₁ η₁) (t : Cusp k₁ (Fin m)) (t' : Cusp k₁ (Fin m')) (Sg : Cusp k₁ (Fin (m * m'))),
      IsUnramifiedCMField k₁ ∧ (∀ v ∈ B, SplitIn C.le v) ∧
      QuadraticLiftData S (cf τ hm) (cf τ' hm') C.le (cf t hm) (cf t' hm') (cf Sg hmm) ∧
      ∃ (L : Fld) (_ : NumberField L) (hL : k₁ ≤ L) (x : Cusp L (Fin m)) (x' : Cusp L (Fin m')) (y : Cusp L (Fin (m * m'))),
        Tower (ovr {v | ¬ SphI {cf τ hm, cf τ' hm'} v}) k L ∧ x.Unitary ∧ x'.Unitary ∧ y.Unitary ∧
        WBC (C.le.trans hL) {cf τ hm} {cf x hm} ∧ WBC (C.le.trans hL) {cf τ' hm'} {cf x' hm'} ∧
        WBC hL {cf Sg hmm} {cf y hmm} ∧
        ∀ w, und (C.le.trans hL) w ∉ S → ParCl2 w (x.loc w) (x'.loc w) (y.loc w) := by
  have fk : FiniteDimensional ℚ k := inferInstance
  have gk : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have uτ := fτ.conjSelfDual₂.1
  have uτ' := fτ'.conjSelfDual₂.1
  have odd : Odd m := hp.pm.odd_of_ne_two hp.m2
  have odd' : Odd m' := hp.pm'.odd_of_ne_two (by have := hp.pm.two_le; have := hp.lt; omega)
  have one := hp.pm.one_lt
  have one' := hp.pm'.one_lt
  have hu : 0 < m * kk := Nat.mul_pos hm hp.pk.pos
  have hu' : 0 < m ^ 2 * kk := Nat.mul_pos (by positivity) hp.pk.pos
  obtain ⟨A, hA⟩ : ∃ A : Isob k, A = {cf τ hm, cf τ' hm'} := ⟨_, rfl⟩
  rw [← hA] at hH ⊢
  have Bfin : {v | ¬ SphI A v}.Finite := Filter.eventually_cofinite.1 (sph_ae' A)
  obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, ok, -, hBs, hU⟩ := I.quad k k Bfin.toFinset (S ∪ B) uk fk gk
  have hBs' : ∀ v, ¬ SphI A v → SplitIn C.le v ∧ ∀ w, und C.le w = v → Split w :=
    fun v h => hBs v (Bfin.mem_toFinset.2 h)
  have l₁ : ∀ P ∈ D, loc k P ≤ Gal k₁ := fun P m => by
    have hP := hD.max P m
    have := (ke.splitIn_iff k k₁ P hP C.le).1 (hU _ (Finset.mem_union_left _ ((hD.iff P hP).1 m))) 1 (one_mem _)
    simpa using this
  have tw1 : Tower (ovr {v | ¬ SphI A v}) k k₁ := Tower.step k k k₁ 2 s₁ σ₁ η₁ C (Tower.refl k) Nat.prime_two ok.1 fun v => by
    by_cases hv : SphI A v
    · rcases ok.2 v with a | a
      · exact .inl a
      · refine .inr (.inr ⟨a, ?_⟩)
        rw [Set.disjoint_left]
        rintro P ⟨-, u, hu, e⟩ ⟨-, u', hu', e'⟩
        obtain rfl : u = v := hu
        have : u = u' := HeightOneSpectrum.ext (e.symm.trans e')
        exact hu' (this ▸ hv)
    · exact .inr (.inl (hBs' v hv).1)
  obtain ⟨tK1, f1⟩ := ke.tower_of_tower _ tw1 hk
  obtain ⟨k', _, _, hk', twk', -, splk', hf⟩ := hH k fk gk
  obtain ⟨tK', f'⟩ := ke.tower_of_tower _ twk' hk
  obtain ⟨u, uu, ub, ui⟩ := hf (cf τ hm) (by simp [hA])
  obtain ⟨u', uu', ub', ui'⟩ := hf (cf τ' hm') (by simp [hA])
  obtain ⟨K, hK⟩ : ∃ K, K = k₁ ⊔ k' := ⟨_, rfl⟩
  haveI : NumberField K := { to_finiteDimensional := hK ▸ fd_sup inferInstance inferInstance }
  have tK₁K : FieldTower₃ k₁ K := hK ▸ ke.fieldTower_sup_of_towers hk tK' tK1
  have tK'K : FieldTower₃ k' K := by
    have := ke.fieldTower_sup_of_towers hk tK1 tK'
    rw [sup_comm] at this; exact hK ▸ this
  have tkK : FieldTower₃ k K := tK1.trans tK₁K
  obtain ⟨fK, le₁⟩ := ke.fieldTower_isUnramifiedCMField_and_le tK₁K f1
  have leK := (ke.fieldTower_isUnramifiedCMField_and_le tkK hk).2
  have l' : ∀ P ∈ D, loc k P ≤ Gal k' := fun P m => by
    have hP := hD.max P m
    have := (ke.splitIn_iff k k' P hP hk').1 (splk' _ ((hD.iff P hP).1 m)) 1 (one_mem _)
    simpa using this
  have lK : ∀ P ∈ D, loc k P ≤ Gal K := fun P m g hg => by
    rw [hK, Gal_sup]; exact ⟨l₁ P m hg, l' P m hg⟩
  have lek₁ := (ke.fieldTower_isUnramifiedCMField_and_le tK1 hk).2
  have l₁K : ∀ P ∈ D, loc k₁ P ≤ Gal K := fun P m => (inf_le_inf_left _ (Gal_anti lek₁)).trans (lK P m)
  have sc : ∀ {n : ℕ} (hn : 0 < n) (z : Cusp k (Fin n)), z.Unitary → HasLargePrimeOrderType z 1 P₀ → IsSupercuspidalAt₂ z P₀ := fun hn z uz ⟨e, ϑ, _, _, _, ty⟩ =>
    (I.lo _ k z P₀ hn hk uz).2.2.2.2.2.2.2.2.1 e ϑ ty
  obtain ⟨t, x, ut, ux, bt, bx, bux⟩ := chain I hm hk uτ tK1 tK' tK₁K tK'K (sc hm τ uτ (fτ.ty P₀ h0)) (l₁ P₀ h0) (l' P₀ h0)
    (lK P₀ h0) uu ⟨hk', hm, ub⟩
  obtain ⟨t', x', ut', ux', bt', bx', bux'⟩ := chain I hm' hk uτ' tK1 tK' tK₁K tK'K (sc hm' τ' uτ' (fτ'.ty P₀ h0)) (l₁ P₀ h0)
    (l' P₀ h0) (lK P₀ h0) uu' ⟨hk', hm', ub'⟩
  have sA : ∀ v, SphI A v → (τ.loc v).Sph ∧ (τ'.loc v).Sph := fun v h => sphI_pair_iff.1 (hA ▸ h)
  have gdt : PolarisedDeformation.Gd t := gd_of_baseChange I.up hk tK1 uτ ut bt C.le fun v => by
    by_cases hv : SphI A v
    · exact .inl (sA v hv).1
    · exact .inr (hBs' v hv).2
  have gdt' : PolarisedDeformation.Gd t' := gd_of_baseChange I.up hk tK1 uτ' ut' bt' C.le fun v => by
    by_cases hv : SphI A v
    · exact .inl (sA v hv).2
    · exact .inr (hBs' v hv).2
  have rgt := inDefiniteUnitaryRangeOdd_baseChange I hk tK1 uτ ut bt hm odd one fτ.conjSelfDual₂ hu fτ.ap gdt
  have rgt' := inDefiniteUnitaryRangeOdd_baseChange I hk tK1 uτ' ut' bt' hm' odd' one' fτ'.conjSelfDual₂ hu' fτ'.ap gdt'
  have apt : HasArithmeticProgressionWeights t (m * kk) := ((I.up m k k₁ τ t hk tK1 uτ ut bt).2.2.2.2.2.1 _).1 fτ.ap
  have apt' : HasArithmeticProgressionWeights t' (m ^ 2 * kk) := ((I.up m' k k₁ τ' t' hk tK1 uτ' ut' bt').2.2.2.2.2.1 _).1 fτ'.ap
  have upx := I.up m k₁ K t x f1 tK₁K ut ux bx
  have upx' := I.up m' k₁ K t' x' f1 tK₁K ut' ux' bx'
  have rgx := upx.2.2.2.2.1 rgt
  have rgx' := upx'.2.2.2.2.1 rgt'
  have apx := (upx.2.2.2.2.2.1 _).1 apt
  have apx' := (upx'.2.2.2.2.2.1 _).1 apt'
  have tyt : ∀ P ∈ D, HasLargePrimeOrderType t 1 P := fun P m => ty1_up I.up hk tK1 uτ ut bt (hD.max P m) (l₁ P m) (fτ.ty P m)
  have tyt' : ∀ P ∈ D, HasLargePrimeOrderType t' 1 P := fun P m => ty1_up I.up hk tK1 uτ' ut' bt' (hD.max P m) (l₁ P m) (fτ'.ty P m)
  have tyx : ∀ P ∈ D, HasLargePrimeOrderType x 1 P := fun P m => ty1_up I.up f1 tK₁K ut ux bx (hD.max P m) (l₁K P m) (tyt P m)
  have tyx' : ∀ P ∈ D, HasLargePrimeOrderType x' 1 P := fun P m => ty1_up I.up f1 tK₁K ut' ux' bx' (hD.max P m) (l₁K P m) (tyt' P m)
  have hUd : IsSplitPlaceSetAwayFromEll 1 K (RamifiedPlacesOutside x x' D) := dv_one_UU I.lo fK hm hm' rgx.gd rgx'.gd rgx.conjSelfDual₂ rgx'.conjSelfDual₂
    fun P m g hg => hD.inv P m g (Gal_anti (ke.maximalReal_le_of_le leK) hg)
  have disj : Disjoint D (RamifiedPlacesOutside x x' D) := Set.disjoint_left.2 fun P a b => b.2.1 a
  have iw : ∀ {n : ℕ} {u : Cusp k' (Fin n)}, (∀ w, und hk' w ∉ S → Fixes (u.loc w) (AutomorphicRepresentationsGL.Iw w _) ∧ (Split w ∨ (u.loc w).Sph)) →
      ∀ P (hP : P.IsMaximal), P ∉ D → HasIwahoriFixedVector u P := fun h P hP a =>
    ⟨hP, (h (pt k' P hP).v (by rw [ke.under_place_point_of_le k k' P hP hk']; exact fun c => a ((hD.iff P hP).2 c))).1⟩
  have fm : IsTypedIwahoriForm x (m * kk) 1 D (RamifiedPlacesOutside x x' D) := ⟨rgx, apx, tyx, fun P hP a b => by_contra fun hn => b ⟨hP, a, .inl hn⟩,
    fun P h => iwa_baseChange_tower I.up f' tK'K uu ux bux (iw ui P h.1 h.2.1)⟩
  have fm' : IsTypedIwahoriForm x' (m ^ 2 * kk) 1 D (RamifiedPlacesOutside x x' D) := ⟨rgx', apx', tyx', fun P hP a b => by_contra fun hn => b ⟨hP, a, .inr hn⟩,
    fun P h => iwa_baseChange_tower I.up f' tK'K uu' ux' bux' (iw ui' P h.1 h.2.1)⟩
  have same' : ∃ P ∈ D, HaveTypesOfSameOrder π₀ x P := by
    obtain ⟨P, m, e, ϑ, ϑ', pe, je, a, b⟩ := same
    exact ⟨P, m, e, ϑ, ϑ', pe, je, a, isDepthZeroSupercuspidalType_of_loc_le I.up f1 tK₁K ut ux bx (hD.max P m) (l₁K P m)
      (isDepthZeroSupercuspidalType_of_loc_le I.up hk tK1 uτ ut bt (hD.max P m) (l₁ P m) b)⟩
  obtain ⟨A₀, L, _, π₁, π₁', A₁, pa, hs, tL, -, uπ, uπ', uA₁, bπ, bπ', bA, par⟩ := main2 m m' kk k K π₀ x x' D (RamifiedPlacesOutside x x' D) hp hk
    tkK w0 (degreeSet_up hD hk tkK fK lK h0 h1 far) hkD (fun P m => ⟨lK P m, t0 P m⟩) seed same' pot hUd disj fm fm'
  have spl₁ : ∀ P ∈ D, Spl k₁ P := fun P m => ke.spl_of_tower tK1 f1 (hD.spl P m)
  have sphK : ∀ P (hP : P.IsMaximal), P ∉ D → Sph t P → Sph t' P → Sph A₀ P := fun P hP a s1 s2 => hs P hP a fun c =>
    c.2.2.elim (· (sph_up I.up f1 tK₁K ut ux bx s1)) (· (sph_up I.up f1 tK₁K ut' ux' bx' s2))
  obtain ⟨Sg, pS, bS⟩ := (I.auxPatchingHypothesis m m' (m * kk) (m ^ 2 * kk) k₁ K t t' x x' ![P₀, P₁] hp.pm hp.pm' hp.lt.ne tK₁K rgt rgt' apt apt'
    hu (le_of_eq (by ring)) ux ux' bx bx' far (Fin.forall_fin_two.2 ⟨⟨spl₁ _ h0, l₁K _ h0, tyt _ h0, tyt' _ h0⟩,
      ⟨spl₁ _ h1, l₁K _ h1, tyt _ h1, tyt' _ h1⟩⟩)).1 A₀ pa fun P s1 s2 ns =>
    sphK P (s1.1) (fun m => ns (spl₁ P m)) s1 s2
  have wS : IsWeakTensorProduct₃ t t' Sg := pS.2.1
  have uS : Sg.Unitary := pS.1.1
  have uA₀ : A₀.Unitary := pa.1.1
  have tk₁L : FieldTower₃ k₁ L := tK₁K.trans tL
  have hL : k₁ ≤ L := (ke.fieldTower_isUnramifiedCMField_and_le tk₁L f1).2
  have hspB : ∀ P ∈ ovr {v | ¬ SphI A v}, Spl k₁ P := by
    rintro P ⟨hP, v, hv, e⟩
    have ev : (pt k P hP).v = v := HeightOneSpectrum.ext e
    exact (ke.spl_iff k₁ P hP).2 ((hBs' v hv).2 _ ((ke.under_place_point_of_le k k₁ P hP C.le).trans ev))
  have wb : ∀ {n : ℕ} {a : Cusp k (Fin n)} {b : Cusp k₁ (Fin n)}, IsWeakBaseChangeOf a b → ∀ hn : 0 < n, WBC C.le {cf a hn} {cf b hn} :=
    fun ⟨_, _, c⟩ _ => c
  have wb' : ∀ {K₁ K₂ : Fld} [NumberField K₁] [NumberField K₂] {n : ℕ} {a : Cusp K₁ (Fin n)} {b : Cusp K₂ (Fin n)} (h : K₁ ≤ K₂),
      IsWeakBaseChangeOf a b → ∀ hn : 0 < n, WBC h {cf a hn} {cf b hn} := fun _ ⟨_, _, c⟩ _ => c
  refine ⟨k₁, inferInstance, inferInstance, s₁, σ₁, η₁, C, t, t', Sg, ok.1, fun v hv => hU v (Finset.mem_union_right _ hv),
    ⟨ut, ut', uS, wb bt hm, wb bt' hm', ?_, rfl, fun w hw s1 s2 => ?_⟩, L, inferInstance, hL, π₁, π₁', A₁, ?_, uπ, uπ', uA₁,
    weakBaseChange_trans₂ I.wo (wb bt hm) (weakBaseChange_trans₂ I.wo (wb' le₁ bx hm) (wb' (ke.fieldTower_isUnramifiedCMField_and_le tL fK).2 bπ hm)),
    weakBaseChange_trans₂ I.wo (wb bt' hm') (weakBaseChange_trans₂ I.wo (wb' le₁ bx' hm') (wb' (ke.fieldTower_isUnramifiedCMField_and_le tL fK).2 bπ' hm')),
    weakBaseChange_trans₂ I.wo (wb' le₁ bS hmm) (wb' (ke.fieldTower_isUnramifiedCMField_and_le tL fK).2 bA hmm), fun w hw => ?_⟩
  · obtain ⟨_, _, _, c⟩ := wS; exact c
  · obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k₁ w
    obtain rfl : (pt k₁ P hP).v = w := HeightOneSpectrum.ext e
    rw [ke.under_place_point_of_le k k₁ P hP C.le] at hw
    have hnD : P ∉ D := fun m => hw ((hD.iff P hP).1 m)
    obtain ⟨_, r⟩ := (I.lg m m' k₁ t t' Sg P f1 ut ut' uS wS).2.2.1 K A₀ tK₁K uA₀ bS ⟨hP, s1⟩ ⟨hP, s2⟩
      (sphK P hP hnD ⟨hP, s1⟩ ⟨hP, s2⟩)
    exact r
  · exact (towerF _ k k₁ tw1).2.1 L (ke.tower_of_twr_of_spl _ tk₁L hspB)
  · obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over L w
    obtain rfl : (pt L P hP).v = w := HeightOneSpectrum.ext e
    rw [ke.under_place_point_of_le k L P hP] at hw
    exact par P hP fun m => hw ((hD.iff P hP).1 m)

end CMBaseChange
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct PolarisedDeformation PolarisedDeformation.mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem tt_core (I : SIn) (main2 : UnipotentTypeTransfer.Main2) (J : PIn) (seed : Seed) : ParahoricTensorTransfer := by
  intro k _ _ n n' bad hB hn hlt pm pm'
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have hk : Fd k := ke.isUnramifiedCMField_of_base k hB
  have uk : IsUnramifiedCMField k := hB.1
  have fk : FiniteDimensional ℚ k := inferInstance
  have m2 : 2 * n + 1 ≠ 2 := by omega
  have m2' : 2 * n' + 1 ≠ 2 := by omega
  have hm : 0 < 2 * n + 1 := Nat.succ_pos _
  have hm' : 0 < 2 * n' + 1 := Nat.succ_pos _
  have hmm : 0 < (2 * n + 1) * (2 * n' + 1) := Nat.mul_pos hm hm'
  have hpv : ∀ v : AutomorphicTensorProduct.Pl k, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have := hP
    obtain ⟨p, hp, hpP⟩ := exists_prime_under P
    exact ⟨p, hp, e ▸ (nat_mem_under k P p).2 hpP⟩
  choose pv' pv1 pv2 using hpv
  have hB₀ : ∀ p ∈ bad.image pv', p.Prime := fun p m => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 m; exact pv1 v
  obtain ⟨P₀, p₀, a0, b0, c0, d0, e0, f0, g0⟩ := place_ex hc k fk pm pm' (bad.image pv') hB₀
  obtain ⟨P₁, p₁, a1, b1, c1, d1, e1, f1, g1⟩ := place_ex hc k fk pm pm' (insert p₀ (bad.image pv')) fun p m => by
    rcases Finset.mem_insert.1 m with rfl | m
    · exact b0
    · exact hB₀ p m
  have h : DegreeOnePlacePair k (2 * n + 1) P₀ P₁ p₀ p₁ := ⟨a0, a1, b0, b1, c0, c1, fun e => d1 (e ▸ Finset.mem_insert_self _ _), e0, e1⟩
  obtain ⟨π₀, w0, y0, y1, ps, pot⟩ := seed_two seed pm m2 hk h f0 f1
  obtain ⟨π₀', w0', y0', y1', -, -⟩ := seed_two seed pm' m2' hk h g0 g1
  have t0 := ty1_of_mem_Dz I.lo hk hm w0.1 (ty1_of y0) (ty1_of y1)
  have exT : ∀ {r : ℕ} (hr : 0 < r) (π : Cusp k (Fin r)), π.Unitary →
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π P₀ e ϑ) →
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π P₁ e ϑ) →
      ∃ T : Types k r, T.S1 = S1z k h.h0 h.h1 ∧ ∀ w, T.τ0 w = localComponentClass π w := fun {r} hr π u q0 q1 => by
    have sc : ∀ {P : Ideal Zb} (hP : P.IsMaximal), (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π P e ϑ) →
        Cu (localComponentClass π (pv k P hP)) ∧ dm (localComponentClass π (pv k P hP)) = r := fun {P} hP ⟨e, ϑ, _, _, ty⟩ => by
      obtain ⟨_, c⟩ := (I.lo r k π P hr hk u).2.2.2.2.2.2.2.2.1 e ϑ ty
      exact ⟨c, BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent π _⟩
    refine ⟨⟨S1z k h.h0 h.h1, ⟨pv k P₀ h.h0, mem_S1z_iff.2 (.inl rfl)⟩, h.sp, fun w => localComponentClass π w, fun w hw => ?_⟩, rfl, fun _ => rfl⟩
    rcases mem_S1z_iff.1 hw with rfl | rfl
    · exact sc h.h0 q0
    · exact sc h.h1 q1
  obtain ⟨T, hT1, hT2⟩ := exT hm π₀ w0.1.1 y0 y1
  obtain ⟨T', hT1', hT2'⟩ := exT hm' π₀' w0'.1.1 y0' y1'
  have hS : T.S = S1z k h.h0 h.h1 ∪ (S1z k h.h0 h.h1).image cv := by rw [Types.S, hT1]
  have hD : DD k (2 * n + 1) T.S (PlacesOverPair k P₀ P₁) := hS ▸ h.dd
  refine ⟨T, T', hT1.trans hT1'.symm, ?_, fun Kb => ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hb
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have ev : pv k P hP = v := HeightOneSpectrum.ext e
    have hv' : pv k P hP ∈ T.S := by rw [ev]; exact hv
    have a : P ∈ PlacesOverPair k P₀ P₁ := (hD.iff P hP).2 hv'
    have q : (pv' v : Zb) ∈ P := (nat_mem_under k P _).1 (e ▸ pv2 v)
    rcases h.mem a with c | c
    · have := prime_uniq hP (pv1 v) b0 q c
      exact d0 (this ▸ Finset.mem_image_of_mem _ hb)
    · have := prime_uniq hP (pv1 v) b1 q c
      exact d1 (this ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))
  · obtain ⟨kk, kg, kq⟩ := Nat.exists_infinite_primes (Kb + (2 * n' + 1) + p₀ + p₁ + 3)
    have hp : PrimeRankParameters (2 * n + 1) (2 * n' + 1) kk := ⟨pm, pm', kq, m2, by omega, by omega, by omega, by omega⟩
    have hkD : ∀ P ∈ PlacesOverPair k P₀ P₁, (kk : Zb) ∉ P := fun P a c => by
      rcases h.mem a with x | x
      · have := prime_uniq (h.isMaximal_of_mem_primeSet a) kq b0 c x; omega
      · have := prime_uniq (h.isMaximal_of_mem_primeSet a) kq b1 c x; omega
    refine ⟨⟨fun _ => 0, fun _ => (2 * n + 1) * kk, by simp, fun _ => rfl⟩,
      ⟨fun _ => 0, fun _ => (2 * n + 1) ^ 2 * kk, by simp, fun _ => rfl⟩, fun φ => ⟨rfl, rfl, ?_, ?_⟩, fun τ τ' hτ hτ' hH => ?_⟩
    · show Kb ≤ (2 * n + 1) * kk
      nlinarith
    · show (2 * n + 1) * ((2 * n + 1) * kk) ≤ (2 * n + 1) ^ 2 * kk
      exact le_of_eq (by ring)
    obtain ⟨z, uτ, cjτ, wτ, clτ⟩ := hτ
    obtain ⟨z', uτ', cjτ', wτ', clτ'⟩ := hτ'
    have cτ : IsUnitaryConjSelfDual τ := ⟨uτ, inferInstance, cjτ⟩
    have cτ' : IsUnitaryConjSelfDual τ' := ⟨uτ', inferInstance, cjτ'⟩
    have s0 : pv k P₀ h.h0 ∈ T.S1 := hT1 ▸ mem_S1z_iff.2 (.inl rfl)
    have s1 : pv k P₁ h.h1 ∈ T.S1 := hT1 ▸ mem_S1z_iff.2 (.inr rfl)
    have s0' : pv k P₀ h.h0 ∈ T'.S1 := hT1' ▸ mem_S1z_iff.2 (.inl rfl)
    have s1' : pv k P₁ h.h1 ∈ T'.S1 := hT1' ▸ mem_S1z_iff.2 (.inr rfl)
    have ty0 : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀ P₀ e ϑ → IsDepthZeroSupercuspidalType τ P₀ e ϑ := fun y =>
      isDepthZeroSupercuspidalType_twist I.lo hk hm uτ w0.1.1 h.h0 ((clτ _ s0).trans (by rw [hT2])) y
    have ty1 : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀ P₁ e ϑ → IsDepthZeroSupercuspidalType τ P₁ e ϑ := fun y =>
      isDepthZeroSupercuspidalType_twist I.lo hk hm uτ w0.1.1 h.h1 ((clτ _ s1).trans (by rw [hT2])) y
    have ty0' : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀' P₀ e ϑ → IsDepthZeroSupercuspidalType τ' P₀ e ϑ := fun y =>
      isDepthZeroSupercuspidalType_twist I.lo hk hm' uτ' w0'.1.1 h.h0 ((clτ' _ s0').trans (by rw [hT2'])) y
    have ty1' : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀' P₁ e ϑ → IsDepthZeroSupercuspidalType τ' P₁ e ϑ := fun y =>
      isDepthZeroSupercuspidalType_twist I.lo hk hm' uτ' w0'.1.1 h.h1 ((clτ' _ s1').trans (by rw [hT2'])) y
    have up1 : ∀ {r : ℕ} {a b : Cusp k (Fin r)} {P : Ideal Zb}, (∀ {e ϑ}, IsDepthZeroSupercuspidalType a P e ϑ → IsDepthZeroSupercuspidalType b P e ϑ) →
        (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType a P e ϑ) → HasLargePrimeOrderType b 1 P := fun f ⟨e, ϑ, x, y, w⟩ =>
      ⟨e, ϑ, x, y, x.one_lt.ne', f w⟩
    have fτ : TypedForm ((2 * n + 1) * kk) τ (PlacesOverPair k P₀ P₁) := ⟨cτ, ap_of_wt _ (fun _ => rfl) (fun _ => rfl) wτ,
      ty1_of_mem_Dz I.lo hk hm cτ (up1 ty0 y0) (up1 ty1 y1)⟩
    have fτ' : TypedForm ((2 * n + 1) ^ 2 * kk) τ' (PlacesOverPair k P₀ P₁) := ⟨cτ', ap_of_wt _ (fun _ => rfl) (fun _ => rfl) wτ',
      ty1_of_mem_Dz I.lo hk hm' cτ' (up1 ty0' y0') (up1 ty1' y1')⟩
    have same : ∃ P ∈ PlacesOverPair k P₀ P₁, HaveTypesOfSameOrder π₀ τ P := by
      obtain ⟨e, ϑ, x, y, w⟩ := y0
      exact ⟨P₀, left_mem_placesOverPair h, e, ϑ, ϑ, x, y, w, ty0 w⟩
    have st := tt_stage I main2 hp hk uk hkD hD (left_mem_placesOverPair h) (mem1 h) h.far w0 t0 ⟨P₀, left_mem_placesOverPair h, ps⟩ pot hm hm' hmm fτ fτ' same hH
    obtain ⟨σ, uσ, wσ, sσ, bσ⟩ := end_patch J uk T.S (cf τ hm) (cf τ' hm') uτ uτ' fun B => by
      obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, t, t', Sg, u₁, hB, L, -⟩ := st B
      exact ⟨k₁, inferInstance, inferInstance, s₁, σ₁, η₁, C, cf t hm, cf t' hm', cf Sg hmm, u₁, hB, L⟩
    obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, t, t', Sg, u₁, -, L, Lf, _, hLe, x, x', y, tw, ux, ux', uy, bx, bx', by', par⟩ := st ∅
    have bs := bσ k₁ C.le _ _ _ L
    have rk : σ.rk = (2 * n + 1) * (2 * n' + 1) := by
      have := ((J.wo k k₁ C.le {σ} {σ} {cf Sg hmm} {cf Sg hmm}).2 bs).2.1
      simpa [rank] using this.symm
    obtain ⟨σ', rfl⟩ := AutomorphicTensorProduct.exists_cusp_cast_cf_eq σ hmm rk
    exact ⟨cf σ' hmm, uσ, wσ, Lf, inferInstance, C.le.trans hLe, x, x', y, tw, ⟨ux, bx⟩, ⟨ux', bx'⟩,
      ⟨uy, weakBaseChange_trans₂ J.wo bs by'⟩, par⟩

theorem tt2 (cg : CgKer) (un : UnD) (hF : H.Fill) (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll)
    (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hIm : H.ImUp) (hInd : H.Ind) (hLg : PolarisedDeformation.K.WeakTensorLocalConsequences)
    (hPbc : M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hG4 : G4) (hL2 : L2)
    (hHs : M.HarrisStepTensorProduct) (hHtw : M.Htw) (hPde : M.Pde) (hCore : M.Core) (hP92 : H.ResidualImageDichotomy) (hIrrT : H.IrreducibleOverCyclotomic) (hKill : PolarisedDeformation.K.Kill)
    (hC1 : IwahoriTamePrincipalCongruence) (hW2 : PolarisedDeformation.W2) (hGAL : GaloisRepresentationAtSplitPlace) (seed : Seed) (quad : AutomorphicTensorProduct.Quad) (lgn : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary) (cs : AutomorphicTensorProduct.SupportCharsFromGamma) (pl : AutomorphicTensorProduct.Places)
    (gl : BaseChangeAndInduction.Glob) (pt : BaseChangeAndInduction.PatchI) (ds : BaseChangeAndInduction.Desc) (bw : BaseChangeAndInduction.BCw) (ls : BaseChangeAndInduction.WeakLiftSplitExactness) (wo : BaseChangeAndInduction.WeakLiftFormalProperties) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) : ParahoricTensorTransfer := by
  have trn := M.tensor_product_transfer hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm hInd hLg hPbc hAdq hUn hTG hG4 hL2
  have hy : mm1.Hy := ⟨trn, hHs, hHtw, hPde, hCore, hP92, hIrrT, hIm, hFl, hAt, hBc, hUp, hLo, hGt, hKill, hLg, hC1, hW2, hGAL⟩
  have main := M.main trn hHs hHtw hPde hCore hP92 hIrrT hIm hFl hAt hBc hUp hLo hGt hKill hLg hC1 hW2 hGAL
  have t2 := tensorTransferUnipotentType_of_hypotheses cg un hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm hInd hLg hPbc hAdq hUn hTG hG4 hL2
  exact tt_core ⟨main, hPde, hUp, hLo, hLg, hBc, quad, wo, sm⟩ (tt_main hy t2) ⟨lgn, cs, gl, pt, ds, bw, ls, wo, sm, pl⟩ seed

end CMBaseChange
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC isobaricSupport und localComponentClass cf)
open BaseChangeAndInduction (tw nu ch cc)
open WeilDeligneTheory (ptV)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
variable {R r : ℕ}

theorem sum_column_counts_le_sum_min (l : Fin r → ℕ) (M : Fin r → Finset (Fin R)) (c : Fin R → ℕ) (h1 : ∀ j, (M j).card = l j)
    (h2 : ∀ i, (Finset.univ.filter fun j => i ∈ M j).card = c i) (t : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin R => (i : ℕ) < t), c i ≤ ∑ j, min t (l j) := by
  simp only [← h2, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.card_filter]
  refine le_min ?_ ?_
  · refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Fin.card_filter_val_lt]; exact min_le_right _ _
  · rw [← h1 j]; exact Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2

theorem sum_transposed_parts_eq_sum_min (l : Fin r → ℕ) (c : Fin R → ℕ) (hl : ∀ j, l j ≤ R)
    (h : ∀ i : Fin R, c i = (Finset.univ.filter fun j => (i : ℕ) < l j).card) (t : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin R => (i : ℕ) < t), c i = ∑ j, min t (l j) := by
  simp only [h, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter, Finset.filter_filter]
  have : (Finset.univ.filter fun i : Fin R => (i : ℕ) < t ∧ (i : ℕ) < l j) =
      Finset.univ.filter fun i : Fin R => (i : ℕ) < min t (l j) := by
    ext i; simp
  rw [this, Fin.card_filter_val_lt]
  exact min_eq_right ((min_le_right _ _).trans (hl j))

theorem exists_enumeration_multiset_nat (X : Multiset ℕ) : ∃ r, ∃ l : Fin r → ℕ, Finset.univ.val.map l = X := by
  induction X using Quotient.inductionOn with
  | h L => exact ⟨L.length, L.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

theorem multiset_finset_sum_bind {I α β : Type*} (s : Finset I) (X : I → Multiset α) (f : α → Multiset β) :
    (∑ j ∈ s, X j).bind f = ∑ j ∈ s, (X j).bind f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.add_bind, ih]

theorem multiset_sum_map_finset_sum {I α : Type*} (s : Finset I) (X : I → Multiset α) (f : α → ℕ) :
    ((∑ j ∈ s, X j).map f).sum = ∑ j ∈ s, ((X j).map f).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.map_add, Multiset.sum_add, ih]

section
variable {x : WeilDeligneTheory.Pt}
theorem exponent_unitary_twist {a : Cl x} {t : ℝ} {ψ : BaseChangeAndInduction.Chr x} (k : Continuous ψ) (n : ∀ u, ‖(ψ u : ℂ)‖ = 1) (h : 0 < dm a)
    (e : AutomorphicTensorProduct.Ex a t) : AutomorphicTensorProduct.Ex (tw ψ a) t := fun u => by
  rw [BaseChangeAndInduction.cc_tw k h, BaseChangeAndInduction.rank_class_twist k]
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, n, one_pow, one_mul]
  exact e u

theorem small_sum_unitary_twists {c : ℕ} {M : Multiset (Cl x × ℕ)} (h : AutomorphicTensorProduct.Sm M) (ψ : Fin c → BaseChangeAndInduction.Chr x) (k : ∀ j, Continuous (ψ j))
    (n : ∀ j u, ‖(ψ j u : ℂ)‖ = 1) : AutomorphicTensorProduct.Sm (∑ j, M.map fun p => (tw (ψ j) p.1, p.2)) := fun p m => by
  obtain ⟨j, -, m⟩ := Multiset.mem_sum.1 m
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨c', t, e, l⟩ := h q hq
  exact ⟨c'.tw (k j), t, exponent_unitary_twist (k j) (n j) c'.pos e, l⟩

theorem sum_twist_bind_str {c : ℕ} (M : Multiset (Cl x × ℕ)) (ψ : Fin c → BaseChangeAndInduction.Chr x) :
    (∑ j, M.map fun p => (tw (ψ j) p.1, p.2)).bind AutomorphicTensorProduct.str = ∑ j, (M.bind AutomorphicTensorProduct.str).map (tw (ψ j)) := by
  rw [multiset_finset_sum_bind]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun p _ => AutomorphicTensorProduct.str_tw _ _
end

theorem partial_sum_sz_le_mul_partial_sum (H : BaseChangeAndInduction.Glob) (E : BaseChangeAndInduction.LocalExponentBounds) {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    {A : Cusp k (Fin n)} {B : Cusp k (Fin (n * c))} (uA : A.Unitary) (ψ : Fin c → BaseChangeAndInduction.Chr (ptV k v))
    (kψ : ∀ j, Continuous (ψ j)) (nψ : ∀ j u, ‖(ψ j u : ℂ)‖ = 1)
    (e : supp (localComponentClass B v) = ∑ j, (supp (localComponentClass A v)).map (tw (ψ j))) (j₀ : Fin c) (z₀ : ℂ) (hj : ψ j₀ = nu _ z₀)
    {β : SymplecticTransfer.Blocks (n * c)} (f : AutomorphicRepresentationsGL.Fixes (B.loc v) (AutomorphicTensorProduct.Par v β)) :
    ∃ β' : SymplecticTransfer.Blocks n, AutomorphicRepresentationsGL.Fixes (A.loc v) (AutomorphicTensorProduct.Par v β') ∧ ∀ t,
      ∑ i ∈ Finset.univ.filter (fun i : Fin β.r => (i : ℕ) < t), AutomorphicTensorProduct.sz β i ≤
        c * ∑ i ∈ Finset.univ.filter (fun i : Fin β'.r => (i : ℕ) < t), AutomorphicTensorProduct.sz β' i := by
  have hnc : 0 < n * c := Nat.mul_pos hn hc
  obtain ⟨Ma, hMa, sma⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global H E k (cf A hn) v uA
  have hMa : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (localComponentClass A v) Ma := hMa
  obtain ⟨g, w, G, d, gp, -⟩ := H k n A v hn
  obtain ⟨g', w', G', d', gp', -⟩ := H k (n * c) B v hnc
  have hS : supp (localComponentClass A v) = Ma.bind AutomorphicTensorProduct.str := hMa.supp
  set N := ∑ j, Ma.map fun p => (tw (ψ j) p.1, p.2) with hNdef
  have hN : supp (localComponentClass B v) = N.bind AutomorphicTensorProduct.str := by rw [e, hNdef, sum_twist_bind_str, hS]
  have hN' : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (localComponentClass B v) N :=
    (AutomorphicTensorProduct.segment_first_statement_holds _ _ _ G' (d'.symm ▸ hnc) gp').2.2.1 _ (small_sum_unitary_twists sma ψ kψ nψ) hN
  have hIw : AutomorphicRepresentationsGL.Fixes (B.loc v) (AutomorphicRepresentationsGL.Iw v (n * c)) := PolarisedDeformation.kb.fixes_mono (PolarisedDeformation.kb.iwahori_le_parahoric₃ _ β) f
  have hU := (AutomorphicTensorProduct.iwc k v _ _ hnc g' w').1 hIw
  have hUA : ∀ a ∈ supp (localComponentClass A v), ∃ z, a = ch (nu _ z) := fun a m => by
    obtain ⟨z, hz⟩ := hU (tw (ψ j₀) a) (by
      rw [e]; exact Multiset.mem_sum.2 ⟨j₀, Finset.mem_univ _, Multiset.mem_map_of_mem _ m⟩)
    refine ⟨z - z₀, ?_⟩
    have := congrArg (tw (ψ j₀)⁻¹) hz
    rw [BaseChangeAndInduction.tw_inv, hj, BaseChangeAndInduction.twist_charClass] at this
    rw [this, sub_eq_add_neg, BaseChangeAndInduction.nu_add, BaseChangeAndInduction.nu_neg]; exact congrArg ch (MonoidHom.ext fun u => mul_comm _ _)
  have hIwA := (AutomorphicTensorProduct.iwc k v n _ hn g w).2 hUA
  obtain ⟨r, l, hl⟩ := exists_enumeration_multiset_nat (Ma.map fun p => p.2 + 1)
  obtain ⟨r', l', hl'⟩ := exists_enumeration_multiset_nat (N.map fun p => p.2 + 1)
  have sA := PolarisedDeformation.kb2.segL_of g hMa l hl
  have sB := PolarisedDeformation.kb2.segL_of g' hN' l' hl'
  obtain ⟨β', a, b⟩ := AutomorphicTensorProduct.tr_blocks l (sA.sum hIwA)
  refine ⟨β', (AutomorphicTensorProduct.iwahori_segment_product_holds k v n r _ l β' hn g sA hIwA).2 ⟨fun j => Finset.univ.filter fun i => (i : ℕ) < l j, fun j => ?_,
    fun i => by simp [b]⟩, fun t => ?_⟩
  · rw [Fin.card_filter_val_lt, min_eq_right (a j)]
  obtain ⟨Mx, m1, m2⟩ := (AutomorphicTensorProduct.iwahori_segment_product_holds k v _ _ _ l' β hnc g' sB hIw).1 f
  refine (sum_column_counts_le_sum_min l' Mx (fun i => AutomorphicTensorProduct.sz β i) m1 m2 t).trans (le_of_eq ?_)
  rw [sum_transposed_parts_eq_sum_min l (fun i => AutomorphicTensorProduct.sz β' i) a (fun i => b i) t]
  have s1 : ∀ {q : ℕ} (m : Fin q → ℕ), ∑ j, min t (m j) = ((Finset.univ.val.map m).map (min t)).sum := fun m => by
    rw [Multiset.map_map]; rfl
  rw [s1 l', s1 l, hl, hl', hNdef, Multiset.map_map, Multiset.map_map, multiset_sum_map_finset_sum]
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
end CMBaseChange
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC isobaricSupport und localComponentClass cf)
open BaseChangeAndInduction (tw nu ch cc pull cU lch)
open WeilDeligneTheory (ptV)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open PolarisedDeformation

def UnP' : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField L] [NumberField M] σ ι e' w D θ
  (W : Rep c (Ol l)) χ (B : Cusp L (Fin (n * c))) (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)),
  HarrisFields c L M Mt L₂ σ → Fil L M Mt L₂ σ ι e' w D θ W χ → 0 < n → (e + e' : ℤ) = hf (n * c) → A.Unitary → B.Unitary →
  IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) → IsAttachedIntegerExponent A ι e ρ → ∀ P : Ideal Zb, P.IsMaximal → loc L P ≤ Gal Mt → (1 < c ∨ P ∉ D) →
    ∀ s (b : Fin s → ℕ), HasParahoricFixedVector B P b → ∃ (s' : ℕ) (b' : Fin s' → ℕ), HasParahoricFixedVector A P b' ∧ ∀ t,
      ∑ j ∈ Finset.univ.filter (fun j : Fin s => (j : ℕ) < t), b j ≤
        c * ∑ j ∈ Finset.univ.filter (fun j : Fin s' => (j : ℕ) < t), b' j

theorem multiset_finset_sum_map {I α β : Type*} (s : Finset I) (X : I → Multiset α) (f : α → β) :
    (∑ j ∈ s, X j).map f = ∑ j ∈ s, (X j).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.map_add, ih]

variable {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} {l : ℕ} [Fact l.Prime]

theorem notMem_of_loc_le_gal [NumberField M] {ι : Ql l ≃+* ℂ} {e' w D θ} {W : Rep c (Ol l)} {χ} (har : HarrisFields c L M Mt L₂ σ)
    (fil : Fil L M Mt L₂ σ ι e' w D θ W χ) (h1 : 1 < c) {P : Ideal Zb} (hl : loc L P ≤ Gal Mt) : P ∉ D := fun hD => by
  have key : ∀ j, (σ j)⁻¹ * 1 ∈ Gal M := fun j => by
    obtain ⟨g, hg, m⟩ := (fil.wild P hD).2.1 j
    have := mul_mem m (inv_mem (hv.gal_le har (hl hg)))
    simpa [mul_assoc] using this
  have := (har.rep 1 (one_mem _)).unique (key ⟨0, by omega⟩) (key ⟨1, h1⟩)
  simp at this

theorem kj_eq_self_of_inv_mem_gal [NumberField Mt] (κ : Hecke Mt) {j : Fin c} (h : (σ j)⁻¹ ∈ Gal Mt) : hv.kj κ σ j = κ := by
  rw [hv.kj, da.restrictAut_eq_one h]
  exact AutomorphicRepresentationsGL.Hecke.hecke_cusp_injective ((LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp κ 1).symm.trans (BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_one _))

theorem heckeCharacter_spherical_eq_norm_pow (S : da.Sp) [NumberField Mt] {κ : Hecke Mt} (u : κ.cusp.Unitary) {P : Ideal Zb} (hP : P.IsMaximal) (h : Sph κ.cusp P) :
    ∃ z, lch κ (pt Mt P hP).v = nu _ z := by
  obtain ⟨_, hs⟩ := id h
  obtain ⟨Z, e, -⟩ := kb.sph_supp S.glob S.exp one_pos u hs
  have c := BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂ κ (pt Mt P hP).v
  rw [c, (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.continuous_heckeChar_localChar κ _)).supp] at e
  have m : ch (lch κ (pt Mt P hP).v) ∈ Z.map fun z => ch (nu (ptV Mt (pt Mt P hP).v) z) := by
    rw [← e]; exact Multiset.mem_singleton_self _
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 m
  exact ⟨z, (TameTaylorWilesSystems.S1.characterClass_injective hz).symm⟩

set_option maxHeartbeats 1600000 in
theorem unP' (S : da.Sp) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) : UnP' := by
  intro l n c e _ L M Mt L₂ _ _ σ ι e' w D θ W χ B A ρ har fil hn he uA uB attB attA P hP hloc hc1 s b hb
  have : NumberField Mt := hu.nf (hu.harrisFields_isUnramifiedCMField har)
  have : NumberField L₂ := hu.nf (hi.fd2 har)
  have hc : 0 < c := har.odd.pos
  have hnc := Nat.mul_pos hn hc
  have hPD : P ∉ D := hc1.elim (fun h => notMem_of_loc_le_gal har fil h hloc) id
  have t := hu.harrisFields_fieldTower har
  have h := hu.le_of_fieldTower₂ t
  obtain ⟨κ, uκ, aκ, bκ⟩ := hv.ex_kappa hBc hAt hUp har fil
  obtain ⟨A₀, uA₀, bA⟩ := da.exists_weakBaseChange_of_fieldTower S t h {cf A hn} (kb2.unitary_isobaric_singleton₂ hn uA)
  obtain ⟨C₀, uC₀, bC⟩ := da.exists_weakBaseChange_of_fieldTower S t h {cf B hnc} (kb2.unitary_isobaric_singleton₂ hnc uB)
  have fA : AutomorphicRepresentationsGL.HasFr Mt ι (gen ρ) (hv.tI A₀ e) := hv.hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre attA.1) (hv.hasFrobenius_of_isAttachedIntegerExponent hn attA) bA
  have fC : AutomorphicRepresentationsGL.HasFr Mt ι (gen (tn ρ W)) (hv.tI C₀ (e + e')) := by
    rw [he]; exact hv.hasFrobenius_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre attB.1) (hv.hasFrobenius_of_isAttachedIntegerExponent hnc attB) bC
  have dec := hv.dec S (hv.harrisField_normal_over_quadratic har) (fun j => (har.mem j).1) (hi.harrisFields_existsUnique_coset har) (hi.harrisFields_isInduced_intermediate har fil.ind) (hu.le_of_fieldTower₂ (hu.tower_of_odd_steps har.twr))
    (hu.isRep_mono (Gal_anti h) attA.1) (hu.isRep_mono (Gal_anti h) fil.rep) uκ aκ uA₀ uC₀ fA fC
  obtain ⟨ε, tp, E⟩ := da.support_baseChange_tower_of_split S t h P hP hloc
  have EA := E _ _ (kb2.unitary_isobaric_singleton₂ hn uA) uA₀ bA
  have EB := E _ _ (kb2.unitary_isobaric_singleton₂ hnc uB) uC₀ bC
  rw [kb2.support_isobaric_singleton hn] at EA
  rw [kb2.support_isobaric_singleton hnc, dec, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum] at EB
  simp only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_isobaricTwist, EA] at EB
  have hTT : ∀ a, pull ε.toRingHom (pull ε.symm.toRingHom a) = a := fun a => by
    rw [BaseChangeAndInduction.pull_pull, show ε.symm.toRingHom.comp ε.toRingHom = RingHom.id _ from RingHom.ext fun a => by simp, BaseChangeAndInduction.pull_id]
  set ψ : Fin c → BaseChangeAndInduction.Chr (ptV L (pt L P hP).v) := fun j => cU ε (lch (hv.kj κ σ j) (pt Mt P hP).v) with hψ
  have e1 : supp (localComponentClass B (pt L P hP).v) = ∑ j, (supp (localComponentClass A (pt L P hP).v)).map (tw (ψ j)) := by
    have := congrArg (Multiset.map (pull ε.toRingHom)) EB
    rw [Multiset.map_map, multiset_finset_sum_map] at this
    simp only [Function.comp_def, hTT, Multiset.map_id', Multiset.map_map] at this
    refine this.symm.trans (Finset.sum_congr rfl fun j _ => Multiset.map_congr rfl fun a _ => ?_)
    rw [BaseChangeAndInduction.tw_pull, hTT]
  have kψ : ∀ j, Continuous (ψ j) := fun j => (BaseChangeAndInduction.continuous_heckeChar_localChar _ _).comp (Continuous.units_map _ tp.cont)
  have nψ : ∀ j u, ‖(ψ j u : ℂ)‖ = 1 := fun j u => BaseChangeAndInduction.norm_localCharacter_eq_one (χ := hv.kj κ σ j) (fun x => uκ _) _ _
  obtain ⟨j₀, hj₀, -⟩ := har.rep 1 (one_mem _)
  have hj₁ : (σ j₀)⁻¹ ∈ Gal Mt := by
    rw [har.cap]; exact Subgroup.mem_inf.2 ⟨by simpa using hj₀, inv_mem (har.mem j₀).1⟩
  have Uχ := hUp 1 M Mt χ κ.cusp har.fdM (hi.tower_of_harrisField₂ har) fil.conjSelfDual₂.1 (κ.unitary_iff.2 uκ) bκ
  obtain ⟨z₀, hz₀⟩ := heckeCharacter_spherical_eq_norm_pow S (κ.unitary_iff.2 uκ) hP ((Uχ.2.2.2.2.2.2 P).2.1 (fil.out P hP hPD).1)
  have hj : ψ j₀ = nu _ z₀ := by
    simp only [hψ]; rw [kj_eq_self_of_inv_mem_gal κ hj₁, hz₀, BaseChangeAndInduction.nu_pull tp]
  obtain ⟨_, β, rfl, hsz, fix⟩ := hb
  obtain ⟨β', f', ineq⟩ := partial_sum_sz_le_mul_partial_sum S.glob S.exp hn hc uA ψ kψ nψ e1 j₀ z₀ hj fix
  refine ⟨β'.r, fun j => AutomorphicTensorProduct.sz β' j, ⟨hP, β', rfl, fun _ => rfl, f'⟩, fun t => ?_⟩
  simpa only [hsz] using ineq t
end CMBaseChange
end
end
section
namespace CMBaseChange
open PolarisedDeformation
theorem parahoricTensorTransfer_holds (X : ChainHypotheses) (c : M.Core) (s : Seed) (a : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary) (b : AutomorphicTensorProduct.SupportCharsFromGamma) (p : BaseChangeAndInduction.PatchI) : ParahoricTensorTransfer :=
  have h : UnP' := unP' X.S.sp X.S.baseChangeExists_holds X.attachedProperties_of_chain X.S.up
  tt2 clebschGordan_kernel (fun l n c e _ L M Mt L₂ _ _ σ ι e' w D θ W χ B A ρ a b c' d f g i j P k m q =>
      h l n c e L M Mt L₂ σ ι e' w D θ W χ B A ρ a b c' d f g i j P k m (.inr q))
    X.fill K.sim flMain X.inductionIwahoriLevel₂ X.S.lo X.galoisCompatibilityAwayFromEll₂ H.shp X.S.up X.S.baseChangeSupercuspidalSplit_holds X.attachedProperties_of_chain X.gt H.imUp X.ind X.lg X.pbc H.adequate₂ X.uninducing_holds
    TameTaylorWilesSystems.tameGal X.R.g4 (l2_main X.R.sys2 X.R.rw X.R.flirr X.R.ia) X.hs X.htw X.tensor_lifting_descent_of_inputs c H.p92 irrTMain X.S.kill X.R.cong1 X.R.w2
    X.g s AutomorphicTensorProduct.fl.quad a b AutomorphicTensorProduct.fl.places X.S.glob p X.S.desc X.S.bc X.S.locS X.S.wops X.S.smo
end CMBaseChange
end
