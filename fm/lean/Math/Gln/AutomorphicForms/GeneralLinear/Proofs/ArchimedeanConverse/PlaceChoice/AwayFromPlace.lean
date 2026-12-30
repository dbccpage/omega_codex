import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PlaceChoice.ParameterLists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k]

theorem hecke_mul {n : ℕ} (v : Pl k) (C sh : G k n → ℂ) (hC : ∀ g x, C (g * finitePlaceEmbedding v x) = C g) (t g) :
    hecke v t (fun g => C g * sh g) g = C g * hecke v t sh g := by
  unfold hecke
  simp only [hC]
  rw [← smul_eq_mul, smul_finsum]
  refine finsum_congr fun h => ?_
  rw [smul_finsum]
  rfl

theorem sat_mul {n : ℕ} (v : Pl k) (C sh : G k n → ℂ) (hC : ∀ g x, C (g * finitePlaceEmbedding v x) = C g) (a : Multiset ℂ) (h : Sat v sh a) :
    Sat v (fun g => C g * sh g) a := by
  refine ⟨h.1, fun κ hκ g => by show C _ * sh _ = C g * sh g; rw [hC, h.2.1 κ hκ], fun ϖ hϖ i hi g => ?_⟩
  rw [hecke_mul v C sh hC, h.2.2 ϖ hϖ i hi g]; ring

theorem gr_jFin [IsTotallyReal k] (hb : ConverseTheoremPreliminaries.St_base) {n : ℕ} (τ : k →+* ℂ) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : gr τ (finitePlaceEmbedding v x : G k n) = 1 := by
  have h := ((hb.cmp k n).jF v x).1
  have e : ∀ y : G k n, gr τ y = GeneralLinearGroup.map ((Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp (RingHom.fst _ _)) (glInfiniteComponent y) := fun y => rfl
  rw [e, h, map_one]

def FunctionAwayFromPlace [IsTotallyReal k] {n : ℕ} (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (τ : k →+* ℂ) (sh : G k n → ℂ) (g : G k n) : ℂ :=
  (∏ τ' ∈ Finset.univ.erase τ, w τ' (gr τ' g)) * sh g

theorem wp_sat [IsTotallyReal k] (hb : ConverseTheoremPreliminaries.St_base) {n : ℕ} (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (τ : k →+* ℂ) (sh : G k n → ℂ) (v : Pl k) (a : Multiset ℂ) (h : Sat v sh a) :
    Sat v (FunctionAwayFromPlace w τ sh) a :=
  sat_mul v (fun g => ∏ τ' ∈ Finset.univ.erase τ, w τ' (gr τ' g)) sh (fun g x => by simp only [map_mul, gr_jFin hb, mul_one]) a h

theorem wp_inv [IsTotallyReal k] {n : ℕ} (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (τ : k →+* ℂ) (sh : G k n → ℂ) {c : ℤ} {S a} (hs : IsSphericalWhittakerOff c S a sh) (g y : G k n)
    (h1 : ∀ τ' ≠ τ, gr τ' y = 1) (h2 : ∀ v, gv v y = 1) : FunctionAwayFromPlace w τ sh (g * y) = FunctionAwayFromPlace w τ sh g := by
  unfold FunctionAwayFromPlace
  rw [hs.dep (g * y) g fun v _ => by rw [map_mul, h2, mul_one]]
  congr 1
  exact Finset.prod_congr rfl fun τ' h' => by rw [map_mul, h1 τ' (Finset.ne_of_mem_erase h'), mul_one]

theorem wp_one [IsTotallyReal k] {n : ℕ} (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (τ : k →+* ℂ) (sh : G k n → ℂ) {c : ℤ} {S a} (hs : IsSphericalWhittakerOff c S a sh) (hw : ∀ τ', w τ' 1 ≠ 0) :
    FunctionAwayFromPlace w τ sh 1 ≠ 0 := by
  unfold FunctionAwayFromPlace
  rw [hs.one, mul_one]
  exact Finset.prod_ne_zero_iff.2 fun τ' _ => by rw [map_one]; exact hw τ'

theorem smul_mem_induced {n : ℕ} {L : List CharacterEntry} {f : GL (Fin n) ℝ → ℂ} (h : f ∈ NormalisedPrincipalSeries L) (c : ℂ) : c • f ∈ NormalisedPrincipalSeries L := by
  refine ⟨fun g => ?_, fun y t g hy => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := h.1 g
    exact ⟨fun x => c * Φ x, contDiffOn_const.mul h1, fun x => by simp only [Pi.smul_apply, smul_eq_mul, h2]⟩
  · simp only [Pi.smul_apply, smul_eq_mul, h.2 y t g hy]; ring

theorem Wf_smul {n : ℕ} (L : List CharacterEntry) (f : GL (Fin n) ℝ → ℂ) (c : ℂ) (g) : Wf volume (1 : ℝ) L (c • f) g = c * Wf volume (1 : ℝ) L f g := by
  unfold Wf
  have : (fun x => (c • f) (x * g)) = c • fun x => f (x * g) := rfl
  rw [this, map_smul, smul_eq_mul]

theorem clause [IsTotallyReal k] {m : ℕ} (R : (k →+* ℂ) → List (ℤ × ℂ)) (τ : k →+* ℂ) (shT : G k (m + 1) → ℂ) (L' : List CharacterEntry) (hsub : Sub volume (m + 1) (1 : ℝ) L' (bL (R τ)))
    (f₀ : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (hf₀ : ∀ τ', f₀ τ' ∈ NormalisedPrincipalSeries (bL (R τ'))) (l : (GL (Fin (m + 1)) ℝ → ℂ) →ₗ[ℂ] ℂ) (e : ℂ)
    (he : ∀ f ∈ NormalisedPrincipalSeries L', ∀ g, l (fun x => f (x * g)) = e * Wf volume 1 L' f g) (f) (hf : f ∈ NormalisedPrincipalSeries (n := m + 1) (𝕜 := ℝ) L') :
    (fun g => l (fun x => f (x * gr τ g)) * FunctionAwayFromPlace (fun τ' => Wf volume 1 (bL (R τ')) (f₀ τ')) τ shT g) ∈ FaT R shT := by
  obtain ⟨f₁, hf₁, e₁⟩ := hsub f hf
  refine ⟨Function.update f₀ τ (e • f₁), 1, fun τ' => ?_, map_one _, fun g => ?_⟩
  · by_cases h : τ' = τ
    · subst h; rw [Function.update_self]; exact smul_mem_induced hf₁ e
    · rw [Function.update_of_ne h]; exact hf₀ τ'
  · show l (fun x => f (x * gr τ g)) * FunctionAwayFromPlace _ τ shT g = _
    rw [mul_one, he f hf, e₁]
    unfold FunctionAwayFromPlace ArchimedeanConverse.WhittakerProduct₂
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
    beta_reduce
    rw [Function.update_self, Wf_smul, ← mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun τ' h' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase h')]

theorem exists_bounded_sequence_of_list (L : List CharacterEntry) (hnn : ∀ x ∈ L, 0 ≤ x.1) : ∃ c : ℕ → ℕ × ℂ, GodementJacquet.Bd c ∧ ∀ i, ((c i).1 : ℤ) = (L.getD i 0).1 ∧ (c i).2 = (L.getD i 0).2 := by
  have hm : ∀ i, L.getD i 0 ∈ L ∨ L.getD i 0 = 0 := fun i => by
    by_cases h : i < L.length
    · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    · right; exact List.getD_eq_default _ _ (not_lt.1 h)
  refine ⟨fun i => ((L.getD i 0).1.toNat, (L.getD i 0).2), ⟨(L.map fun x => |x.2.re|).sum, fun i => ?_⟩, fun i => ⟨?_, rfl⟩⟩
  · have hn : ∀ y ∈ L.map (fun x : CharacterEntry => |x.2.re|), 0 ≤ y := fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _
    rcases hm i with h | h
    · exact List.single_le_sum hn _ (List.mem_map_of_mem h)
    · simp only [h]; simpa using List.sum_nonneg hn
  · rcases hm i with h | h
    · exact Int.toNat_of_nonneg (hnn _ h)
    · show (((L.getD i 0).1.toNat : ℕ) : ℤ) = _
      rw [h]; rfl

theorem length_bL (L : List (ℤ × ℂ)) : (bL L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [bL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; rw [ih]; simp [pr]; ring

theorem fst_nonneg_of_mem_bL (L : List (ℤ × ℂ)) : ∀ x ∈ bL L, 0 ≤ x.1 := by
  intro x hx
  simp only [bL, List.mem_flatMap, pr, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨a, _, rfl | rfl⟩ := hx
  · positivity
  · exact le_rfl

end GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
