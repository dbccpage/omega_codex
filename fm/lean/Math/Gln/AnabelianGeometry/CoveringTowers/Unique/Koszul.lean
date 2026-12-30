import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic
import Gln.AnabelianGeometry.CoveringTowers.Unique.Matching

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Unique

open Matrix Iwasawa

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] (K : Crowell p T)

theorem mem_span_of_param_mul {s : Set (Fin K.rank)} {i : Fin K.rank} (hi : i ∉ s) {b : Iwasawa p T}
    (h : K.param i * b ∈ Ideal.span (K.param '' s)) : b ∈ Ideal.span (K.param '' s) :=
  ((K.isBasis.isPrime_span_image K.span_param s).mem_or_mem h).resolve_left fun h =>
    K.isBasis.notMem_span_insert_image K.span_param hi (Ideal.span_mono (Set.subset_insert _ _) h)

theorem mem_span_of_mul_relation {s : Set (Fin K.rank)} {i : Fin K.rank} (hi : i ∉ s) {b : Iwasawa p T}
    (h : ∀ l, b * K.relation l ∈ Ideal.span (K.param '' s)) : b ∈ Ideal.span (K.param '' s) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (K.span_relation ▸ K.param_mem i)
  refine mem_span_of_param_mul K hi ?_
  rw [← hc, Finset.sum_mul]
  exact Ideal.sum_mem _ fun l _ => by
    rw [mul_assoc, mul_comm _ b]; exact Ideal.mul_mem_left _ _ (h l)

theorem mem_span_pair {i j : Fin K.rank} {b : Iwasawa p T} :
    b ∈ Ideal.span (K.param '' {i, j}) ↔ ∃ u v, u * K.param i + v * K.param j = b := by
  rw [Set.image_pair, Ideal.mem_span_pair]

theorem param_ne_zero (i : Fin K.rank) : K.param i ≠ 0 :=
  (K.isBasis.prime_of_span K.span_param i).ne_zero

theorem exists_of_param_mul_eq {i j : Fin K.rank} (hij : i ≠ j) {u v : Iwasawa p T}
    (h : K.param i * v = K.param j * u) : ∃ m, u = K.param i * m ∧ v = K.param j * m := by
  have := K.isFree
  have := mem_span_of_param_mul K (s := {i}) hij.symm (b := u)
  simp only [Set.image_singleton, Ideal.mem_span_singleton] at this
  obtain ⟨m, rfl⟩ := this ⟨v, h.symm⟩
  exact ⟨m, rfl, mul_left_cancel₀ (param_ne_zero K i) (by linear_combination h)⟩

theorem exists_notMem (i j l : Fin K.rank) : ∃ m, m ∉ ({i, j, l} : Set (Fin K.rank)) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j, l}) (t := .univ)
    (Finset.card_le_three.trans_lt (by rw [Finset.card_fin]; exact K.four_le))
  exact ⟨m, by simpa using hm⟩

variable {i j : Fin K.rank} (hij : i ≠ j)

include hij

theorem isRegularPair : IsRegularPair K.module (K.param i) (K.param j) := by
  have := K.isFree
  refine ⟨smul_right_injective _ (param_ne_zero K i), K.mkQ_surjective.forall₂.2 fun u v h => ?_⟩
  rw [← map_smul, ← map_smul, K.mkQ_eq_mkQ_iff] at h
  obtain ⟨b, hb⟩ := h
  replace hb : ∀ l, K.param i * v.1 l = K.param j * u.1 l + b * K.relation l := congrFun hb
  obtain ⟨m, hm⟩ := exists_notMem K i i j
  obtain ⟨b₁, b₂, rfl⟩ := (mem_span_pair K).1 <| mem_span_of_mul_relation K (b := b)
    (fun h => hm (.inr h)) fun l => (mem_span_pair K).2 ⟨v.1 l, -u.1 l, by linear_combination hb l⟩
  choose w hw _ using fun l => exists_of_param_mul_eq K hij (u := u.1 l + b₂ * K.relation l)
    (v := v.1 l - b₁ * K.relation l) (by linear_combination hb l)
  replace hw : K.param i • w = u.1 + b₂ • K.relation := funext fun l => (hw l).symm
  refine ⟨K.mkQ ⟨w, K.mem_cycles.2 ?_⟩, ?_⟩
  · simpa [K.mem_cycles.1 u.2, K.relation_dotProduct, param_ne_zero] using congrArg (· ⬝ᵥ K.param) hw
  · rw [← map_smul, eq_comm, K.mkQ_eq_mkQ_iff]
    exact ⟨b₂, hw⟩

theorem exists_eq_smul_koszul (c : K.module)
    (h : ∀ l, ∃ u v, K.param l • c = K.param i • u - K.param j • v) :
    ∃ (l : ℤ_[p]) (u v : K.module), c = l • K.mkQ (K.koszul i j) + K.param i • u + K.param j • v := by
  obtain ⟨c, rfl⟩ := K.mkQ_surjective c
  set P := Ideal.span (K.param '' {i, j})
  have : ∀ l, ∃ b, ∀ n, K.param l * c.1 n - b * K.relation n ∈ P := fun l => by
    obtain ⟨u, v, e⟩ := K.mkQ_surjective.exists₂.1 (h l)
    rw [← map_smul, ← map_smul, ← map_smul, ← map_sub, K.mkQ_eq_mkQ_iff] at e
    obtain ⟨b, hb⟩ := e
    refine ⟨b, fun n => (mem_span_pair K).2 ⟨u.1 n, -v.1 n, ?_⟩⟩
    have : K.param l * c.1 n = K.param i * u.1 n - K.param j * v.1 n + b * K.relation n := congrFun hb n
    linear_combination -this
  choose b hb using this
  obtain ⟨l, hl⟩ := exists_notMem K i i j
  replace hl : l ∉ ({i, j} : Set _) := fun h => hl (.inr h)
  obtain ⟨m, hm⟩ := exists_notMem K l i j
  have cross : K.param m * b l - K.param l * b m ∈ P := mem_span_of_mul_relation K hl fun n => by
    convert P.sub_mem (P.mul_mem_left (K.param l) (hb m n)) (P.mul_mem_left (K.param m) (hb l n)) using 1
    ring
  have := mem_span_of_param_mul K hm (b := b l)
  rw [Set.image_insert_eq, Ideal.mem_span_insert, Ideal.mem_span_insert] at this
  obtain ⟨γ, δ, hδ, e⟩ := this ⟨b m, _, cross, by ring⟩
  have : ∀ n, c.1 n - γ * K.relation n ∈ P := fun n => mem_span_of_param_mul K hl <| by
    convert P.add_mem (hb l n) (P.mul_mem_right (K.relation n) hδ) using 1
    rw [e]; ring
  choose u v huv using fun n => (mem_span_pair K).1 (this n)
  replace huv : c.1 = K.param i • u + K.param j • v + γ • K.relation := funext fun n => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -huv n
  obtain ⟨a, hv, hu⟩ := exists_of_param_mul_eq K hij (u := v ⬝ᵥ K.param) (v := -(u ⬝ᵥ K.param)) <| by
    have := K.mem_cycles.1 c.2
    simp only [huv, add_dotProduct, smul_dotProduct, K.relation_dotProduct, smul_eq_mul] at this
    linear_combination -this
  obtain ⟨w, hw⟩ : ∃ w, w ⬝ᵥ K.param = a - algebraMap ℤ_[p] _ (augmentation p T a) :=
    Ideal.mem_span_range_iff_exists_fun.1 (K.span_param ▸ sub_augmentation_mem a)
  set a₀ := algebraMap ℤ_[p] (Iwasawa p T) (augmentation p T a) with ha₀
  refine ⟨augmentation p T a, K.mkQ ⟨u + a₀ • Pi.single j 1 + K.param j • w, K.mem_cycles.2 ?_⟩,
    K.mkQ ⟨v - a₀ • Pi.single i 1 - K.param i • w, K.mem_cycles.2 ?_⟩, ?_⟩
  · simp only [add_dotProduct, smul_dotProduct, single_dotProduct, hw, smul_eq_mul]
    linear_combination -hu
  · simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, hw, smul_eq_mul]
    linear_combination hv
  · rw [← algebraMap_smul (Iwasawa p T) (augmentation p T a), ← ha₀]
    simp only [← map_smul, ← map_add]
    refine (K.mkQ_eq_mkQ_iff _ _).2 ⟨γ, ?_⟩
    have : (K.koszul i j).1 = K.param j • Pi.single i 1 - K.param i • Pi.single j 1 := by
      simp only [← Pi.single_smul', smul_eq_mul, mul_one]; rfl
    simp only [Submodule.coe_add, Submodule.coe_smul, this, huv]
    module

theorem hasCyclicCohomology {S : Set (Iwasawa p T)} (hS : ∀ l, K.param l ∈ S)
    (hS' : S ⊆ augmentationIdeal p T) : HasCyclicCohomology ℤ_[p] S (K.param i) (K.param j)
      (augmentationIdeal p T • ⊤ : Submodule (Iwasawa p T) K.module) where
  regular := isRegularPair K hij
  cyclic := ⟨_, fun c h => exists_eq_smul_koszul K hij c fun l => h _ (hS l)⟩
  smul_mem _ hs _ := Submodule.smul_mem_smul (hS' hs) trivial
  faithful μ h := by
    obtain ⟨f, monic, -, coeff, zero⟩ :=
      LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero (Iwasawa p T)
        (algebraMap (Iwasawa p T) (Module.End (Iwasawa p T) K.module) (algebraMap ℤ_[p] _ μ))
        (augmentationIdeal p T) (by rintro _ ⟨m, rfl⟩; simpa using h m)
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at zero
    have : f.eval (algebraMap ℤ_[p] _ μ) = 0 :=
      eq_of_smul_eq_smul (α := K.module) fun m => by simpa using congr($zero m)
    replace := congrArg (augmentation p T) this
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, map_add, map_sum,
      Finset.sum_eq_zero fun n hn => by
        rw [map_mul, mem_augmentationIdeal.1
          (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hn)) (coeff n)), zero_mul]] at this
    exact (show μ = 0 ∧ _ by simpa [monic.coeff_natDegree] using this).1
  isUnit μ h := by
    have := K.isFree
    by_contra hμ
    have mem : algebraMap ℤ_[p] _ μ ∈ IsLocalRing.maximalIdeal (Iwasawa p T) := fun h =>
      hμ (by simpa using h.map (augmentation p T))
    refine top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _
      (⊤ : Submodule (Iwasawa p T) K.module) Module.Finite.fg_top (fun m _ => ?_)
      (IsLocalRing.maximalIdeal_le_jacobson _))
    obtain ⟨n, hn⟩ := h m
    simpa using add_mem (Submodule.smul_mono_left (augmentationIdeal_lt_maximalIdeal p T).le hn)
      (Submodule.smul_mem_smul mem (Submodule.mem_top (x := n)))

end MainClauses.AnabelianReciprocity.Tower.Unique
