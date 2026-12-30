import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Positive
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
open Submodule Matrix Eis
variable {Λ D U : Type} [CommRing Λ] [CommRing D] [Algebra Λ D] {S : Eis Λ U} {𝔶 : Ideal Λ}
  {γ : U → D} {C C' : Matrix (Fin 2) (Fin 2) Λ}
local notation "ψ" => algebraMap Λ D

theorem exists_axis {n : ℕ} {τ : Fin (n + 1) → Λ} (h : CoordAt 𝔶 τ) (i : Fin (n + 1)) :
    ∃ 𝔭 ≤ 𝔶, 𝔭.IsPrime ∧ τ i ∉ 𝔭 ∧ (∀ j ≠ i, τ j ∈ 𝔭) ∧
      ∀ r ∈ 𝔭, ∃ s ∉ 𝔶, ∃ c : Fin n → Λ, ∑ j, c j * τ (i.succAbove j) = s * r := by
  have ⟨_, co⟩ := h
  have prime := (co.comp (Fin.succAbove_right_injective (p := i))).isFrame.prime
  have H : ∀ r ∈ (ideal ((fun i => algebraMap Λ (Localization.AtPrime 𝔶) (τ i)) ∘ i.succAbove)).comap
      (algebraMap Λ _), ∃ s ∉ 𝔶, ∃ c : Fin n → Λ, ∑ j, c j * τ (i.succAbove j) = s * r := fun r hr => by
    obtain ⟨s, hs, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔶.primeCompl (Localization.AtPrime 𝔶)
      (ideal (τ ∘ i.succAbove)) r).1 (by rw [Ideal.map_span, ← Set.range_comp]; exact hr)
    exact ⟨s, hs, Ideal.mem_span_range_iff_exists_fun.1 e⟩
  refine ⟨_, fun r hr => ?_, prime.comap (algebraMap Λ _), fun hi => ?_, fun j hj => ?_, H⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔶) 𝔶 _).1
      (IsLocalRing.le_maximalIdeal prime.ne_top hr)
  · obtain ⟨s, hs, c, e⟩ := H _ hi
    exact hs (by simpa using coord_rel h (i.insertNth (-s) c) (by simp [Fin.sum_univ_succAbove _ i, e]) i)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    exact Ideal.subset_span ⟨j, rfl⟩

theorem coord_mul {p : Λ} (h : CoordAt 𝔶 ![p, C 0 0, C 0 1, C 1 0, C 1 1]) {E : Matrix (Fin 2) (Fin 2) Λ}
    (hE : E.det ∉ 𝔶) : CoordAt 𝔶 ![p, (E * C) 0 0, (E * C) 0 1, (E * C) 1 0, (E * C) 1 1] := by
  obtain ⟨_, reg, mem, ind⟩ := h
  have unit := IsLocalization.map_units (Localization.AtPrime 𝔶) (⟨_, hE⟩ : 𝔶.primeCompl)
  refine ⟨‹_›, reg, ?_⟩
  generalize algebraMap Λ (Localization.AtPrime 𝔶) = φ at *
  generalize IsLocalRing.maximalIdeal (Localization.AtPrime 𝔶) = 𝔪 at *
  have comb {x y : Localization.AtPrime 𝔶} (hx : x ∈ 𝔪) (hy : y ∈ 𝔪) (a b : Λ) {z} (e : z = φ a * x + φ b * y) :
      z ∈ 𝔪 := e ▸ add_mem (𝔪.mul_mem_left _ hx) (𝔪.mul_mem_left _ hy)
  have hC : ∀ i j, φ (C i j) ∈ 𝔪 := by simp only [Fin.forall_fin_two]; exact ⟨⟨mem 1, mem 2⟩, mem 3, mem 4⟩
  have hA i j : φ ((E * C) i j) ∈ 𝔪 := comb (hC 0 j) (hC 1 j) (E i 0) (E i 1) (by simp [mul_apply])
  refine ⟨fun i => ?_, fun c hc i => ?_⟩
  · fin_cases i
    exacts [mem 0, hA 0 0, hA 0 1, hA 1 0, hA 1 1]
  have := ind ![c 0, c 1 * φ (E 0 0) + c 3 * φ (E 1 0), c 2 * φ (E 0 0) + c 4 * φ (E 1 0),
    c 1 * φ (E 0 1) + c 3 * φ (E 1 1), c 2 * φ (E 0 1) + c 4 * φ (E 1 1)]
    (by convert hc using 1; simp [Fin.sum_univ_five, mul_apply]; ring)
  rw [← 𝔪.unit_mul_mem_iff_mem unit]
  fin_cases i
  · exact 𝔪.mul_mem_left _ (this 0)
  · exact comb (this 1) (this 3) (E 1 1) (-E 1 0) (by simp [det_fin_two]; ring)
  · exact comb (this 2) (this 4) (E 1 1) (-E 1 0) (by simp [det_fin_two]; ring)
  · exact comb (this 1) (this 3) (-E 0 1) (E 0 0) (by simp [det_fin_two]; ring)
  · exact comb (this 2) (this 4) (-E 0 1) (E 0 0) (by simp [det_fin_two]; ring)

section core
variable {x y z t : Λ} {u v : D}

theorem mul_pair_le (e : ψ x * u + ψ y * v = 0) : (Λ ∙ ψ y) * ((Λ ∙ u) ⊔ (Λ ∙ v)) ≤ Λ ∙ u := by
  simp only [Submodule.mul_sup, ← single_mul, sup_le_iff, span_singleton_le_iff_mem, mem_span_singleton,
    Algebra.smul_def]
  exact ⟨⟨y, rfl⟩, -x, by rw [_root_.map_neg]; linear_combination -e⟩

theorem sup_pow_le (A B : Submodule Λ D) (n : ℕ) : (A ⊔ B) ^ (n + 1) ≤ A ^ (n + 1) ⊔ B * (A ⊔ B) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.pow_succ' _ (n + 1), Submodule.sup_mul]
    refine sup_le ((mul_le_mul' le_rfl ih).trans ?_) le_sup_right
    rw [Submodule.mul_sup, ← _root_.pow_succ', mul_left_comm, _root_.pow_succ' (A ⊔ B)]
    exact sup_le_sup_left (mul_le_mul' le_rfl (mul_le_mul' le_sup_left le_rfl)) _

theorem sat_pair (site : S.Site 𝔶 ψ) (e₀ : ψ x * u + ψ y * v = 0) (hu : ¬ (S.p : D) ∣ u) (hv : ¬ (S.p : D) ∣ v)
    {𝔭 : Ideal Λ} (prime : 𝔭.IsPrime) (hx : x ∈ 𝔭) (hy : y ∉ 𝔭) (dvd : ∀ r, (S.p : D) ∣ ψ r → r ∈ 𝔭)
    (gen : ∀ r ∈ 𝔭, ∃ s ∉ 𝔶, ∃ a b : Λ, ψ s * ψ r * u = S.p * ψ a * u + ψ b * v) (n : ℕ) :
    Sat 𝔶 (S.p : D) (((Λ ∙ u) ⊔ (Λ ∙ v)) ^ n) := by
  have upow := pow_mem_pow ((Λ ∙ u) ⊔ (Λ ∙ v)) (mem_sup_left (mem_span_singleton_self u))
  induction n with
  | zero => exact sat_one site
  | succ n ih =>
    rintro f hf ⟨g, hg⟩
    obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := mem_sup.1 (sup_pow_le _ _ n hf)
    rw [← single_pow] at h₁
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 h₁
    obtain ⟨m, hm, rfl⟩ := mem_span_singleton_mul.1 h₂
    have := pow_le_pow_left' (mul_pair_le e₀) n
    rw [mul_pow, ← single_pow, ← single_pow] at this
    obtain ⟨r', hr'⟩ := mem_span_singleton.1 (this (mul_mem_mul (mem_span_singleton_self _) hm))
    rw [Algebra.smul_def] at hr' hg ⊢
    have := dvd (y ^ (n + 1) * r - x * r') ((site.prime.dvd_or_dvd (a := u ^ (n + 1)) ⟨ψ y ^ (n + 1) * g, by
      simp only [map_sub, map_mul, _root_.map_pow]
      linear_combination ψ y ^ (n + 1) * hg - ψ x * u * hr' - ψ y ^ n * m * e₀⟩).resolve_left
        fun e => hu (site.prime.dvd_of_dvd_pow e))
    obtain ⟨s, hs, a, b, e⟩ := gen r ((prime.mem_or_mem ((𝔭.sub_mem_iff_left (𝔭.mul_mem_right _ hx)).1
      this)).resolve_left fun e => hy (prime.mem_of_pow_mem _ e))
    obtain ⟨s', hs', m', hm', e'⟩ := ih _ (add_mem (map_mul_mem b (upow n)) (map_mul_mem s hm))
      ((site.prime.dvd_or_dvd (a := v) ⟨ψ s * g - ψ a * u ^ (n + 1), by
        linear_combination ψ s * hg - u ^ n * e⟩).resolve_left hv)
    refine ⟨_, site.isPrime.mul_notMem hs hs', ψ (s' * a) * u ^ (n + 1) + m' * v, add_mem (map_mul_mem _ (upow _))
      (by rw [_root_.pow_succ]; exact mul_mem_mul hm' (mem_sup_right (mem_span_singleton_self v))), ?_⟩
    simp only [map_mul]
    linear_combination ψ s' * u ^ n * e + v * e'

theorem approximatesSections_sup_span_pow [𝔶.IsPrime] (site : S.Site 𝔶 ψ) (nodal : S.Nodal 𝔶) (e₀ : ψ x * u + ψ y * v = 0)
    (e₁ : ψ z * u + ψ t * v = 0) (hu : ¬ (S.p : D) ∣ u) {δ : Λ} (hδ : δ ∉ 𝔶) {e : ℕ}
    (tr : ψ x + ψ t + (S.p : D) ^ e * ψ δ = 0) (n k : ℕ) (sat : Sat 𝔶 (S.p : D) (((Λ ∙ u) ⊔ (Λ ∙ v)) ^ n)) :
    ApproximatesSections S 𝔶 k (((Λ ∙ u) ⊔ (Λ ∙ v)) ^ n) := by
  have := site.dom
  obtain ⟨I, le, mem⟩ : ∃ I : Submodule Λ D, I * ((Λ ∙ u) ⊔ (Λ ∙ v)) ≤ (Λ ∙ u) ∧
      (S.p : D) ^ e * ψ δ * u ∈ I * ((Λ ∙ u) ⊔ (Λ ∙ v)) := by
    refine ⟨(Λ ∙ ψ y) ⊔ (Λ ∙ ψ t), by rw [Submodule.sup_mul]; exact sup_le (mul_pair_le e₀) (mul_pair_le e₁), ?_⟩
    rw [show (S.p : D) ^ e * ψ δ * u = ψ y * v - ψ t * u by linear_combination u * tr - e₀]
    exact sub_mem (mul_mem_mul (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)))
      (mul_mem_mul (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left (mem_span_singleton_self _)))
  generalize (Λ ∙ u) ⊔ (Λ ∙ v) = N at *
  have hu' : ¬ (S.p : D) ∣ u ^ n := fun e => hu (site.prime.dvd_of_dvd_pow e)
  refine ⟨k + e * n, fun d f hd sec => sat.div_pow (j := e * n) site.prime hd (cancel site.prime hu' ?_)⟩
  have H : (Λ ∙ f) * I ^ n ≤ loc 𝔶 ((S.p : D) ^ (k + e * n)) (Λ ∙ (u ^ n * d)) := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := mem_span_singleton_mul.1 hg
    refine hartogs site nodal (site.prime.not_dvd_mul hu' hd) fun 𝔤 _ l g =>
      loc_mono ?_ (mul_mem_loc (sec 𝔤 l g) (le_loc hi))
    rw [single_mul, single_pow]
    exact le_of_eq_of_le (by ring) (mul_le_mul' (pow_le_pow_left' le n) le_rfl)
  have H' := mul_le_loc H (le_loc (N := N ^ n))
  rw [single_mul, mul_assoc, mul_assoc, ← mul_pow] at H'
  refine mem_of_congr (s := δ ^ n) (fun e => hδ (site.isPrime.mem_of_pow_mem _ e))
    (H' (mul_mem_mul (mem_span_singleton_self f) (pow_mem_pow _ mem n))) ?_
  dvd_by dvd_zero _

end core

theorem approximatesSections_nullVector_pow [𝔶.IsPrime] (site : S.Site 𝔶 ψ) (h : S.Presents 𝔶 C C') (mem : ∀ i j, C i j ∈ 𝔶)
    (hδ : C'.det ∉ 𝔶) {b : Fin 2 → D} (hb : C.map ψ *ᵥ b = 0) (ne : ¬ ∀ i, (S.p : D) ∣ b i) :
    ¬ (S.p : D) ∣ b 0 ∧ ∀ n k : ℕ, ApproximatesSections S 𝔶 k (((Λ ∙ b 0) ⊔ (Λ ∙ b 1)) ^ n) := by
  have co := coord_mul (h.coord mem) (E := C'.adjugate) (by simpa [det_adjugate] using hδ)
  have null : (C'.adjugate * C).map ψ *ᵥ b = 0 := by rw [Matrix.map_mul, ← mulVec_mulVec, hb, mulVec_zero]
  have det : (C'.adjugate * C).det = C'.det * C.det := by simp [det_adjugate]
  have tr : trace (C.adjugate * C') = trace (C'.adjugate * C) := by rw [trace_adj, trace_adj]; ring
  generalize C'.adjugate * C = A at *
  rw [trace_fin_two A] at tr
  rw [det_fin_two A] at det
  have E (i : Fin 2) : ψ (A i 0) * b 0 + ψ (A i 1) * b 1 = 0 := by simpa [mulVec, dotProduct] using congrFun null i
  obtain ⟨e, he⟩ := S.pow
  have tr' : ψ (A 0 0) + ψ (A 1 1) + (S.p : D) ^ (e + 1) * ψ C'.det = 0 := by
    have := site.dom
    obtain ⟨s, hs, H⟩ := (h.memAt_eis mem (trace (C.adjugate * C') + S.q * C'.det)).2
      ⟨1, site.isPrime.one_notMem, Ideal.subset_span (by simp)⟩
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 H
    have hs' : ψ s ≠ 0 := fun e => not_dvd site hs (by simp [e])
    simpa [site.mapL, site.mapL', hs', tr, he] using congrArg ψ e.symm
  have dvd {𝔭 : Ideal Λ} (le : 𝔭 ≤ 𝔶) (prime : 𝔭.IsPrime) (hp : (S.p : Λ) ∈ 𝔭) (hx : A 0 0 ∈ 𝔭) (ht : A 1 1 ∈ 𝔭)
      (hyz : A 0 1 * A 1 0 ∈ 𝔭) (r : Λ) (d : (S.p : D) ∣ ψ r) : r ∈ 𝔭 := by
    obtain ⟨s, hs, a, b, c, e⟩ := exists_of_dvd site h mem d
    have := (prime.mem_or_mem (det ▸ sub_mem (𝔭.mul_mem_left _ ht) hyz)).resolve_left fun e => hδ (le e)
    refine (prime.mem_or_mem ?_).resolve_left fun e => hs (le e)
    rw [e, tr]
    exact add_mem (add_mem (𝔭.mul_mem_left _ hp) (𝔭.mul_mem_left _ this)) (𝔭.mul_mem_left _ (add_mem hx ht))
  obtain ⟨𝔭, le, prime, hy, m, gen⟩ := exists_axis co 2
  obtain ⟨𝔮, le', prime', hz, m', -⟩ := exists_axis co 3
  have d := dvd le prime (m 0 (by decide)) (m 1 (by decide)) (m 4 (by decide)) (𝔭.mul_mem_left _ (m 3 (by decide)))
  have d' := dvd le' prime' (m' 0 (by decide)) (m' 1 (by decide)) (m' 4 (by decide))
    (𝔮.mul_mem_right _ (m' 2 (by decide)))
  rw [Fin.forall_fin_two] at ne
  have hu : ¬ (S.p : D) ∣ b 0 := fun e => ne ⟨e, (site.prime.dvd_or_dvd
    ((dvd_add_right (e.mul_left _)).1 (E 0 ▸ dvd_zero _))).resolve_left fun e => hy (d _ e)⟩
  have hv : ¬ (S.p : D) ∣ b 1 := fun e => hu ((site.prime.dvd_or_dvd
    ((dvd_add_left (e.mul_left _)).1 (E 1 ▸ dvd_zero _))).resolve_left fun e => hz (d' _ e))
  refine ⟨hu, fun n k => approximatesSections_sup_span_pow site h.nodal (E 0) (E 1) hu hδ tr' n k
    (sat_pair site (E 0) hu hv prime (m 1 (by decide)) hy d (fun r hr => ?_) n)⟩
  obtain ⟨s, hs, c, H⟩ := gen r hr
  replace H : c 0 * S.p + c 1 * A 0 0 + c 2 * A 1 0 + c 3 * A 1 1 = s * r := by rwa [Fin.sum_univ_four] at H
  refine ⟨s, hs, c 0 - c 3 * S.p ^ e * C'.det, (c 3 - c 1) * A 0 1 - c 2 * A 1 1, ?_⟩
  rw [← map_mul, ← H]
  simp only [map_add, map_sub, map_mul, _root_.map_pow, map_natCast]
  linear_combination (ψ (c 1) - ψ (c 3)) * E 0 + ψ (c 2) * E 1 + ψ (c 3) * b 0 * tr'

theorem ample_node (site : S.Site 𝔶 ψ) (h : S.Positive 𝔶 ψ γ) (node : 𝔶 ∈ S.sing.minimalPrimes) :
    S.Ample 𝔶 ψ γ := by
  have := site.isPrime
  have bad : ¬ S.Good 𝔶 := fun g =>
    let ⟨a, ha⟩ := exists_dL_notMem_goodPrime g; ha (node.1.2 (mem_sup_right (subset_span ⟨a, rfl⟩)))
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨C, C', h, mem⟩ := two h bad
  have hδ : C'.det ∉ 𝔶 := fun e => by
    obtain ⟨𝔫, le, min, -, sing, -⟩ := h.presents.nodal.exists_node bad
    exact h.presents.node mem (sing _ (node.2 min.1 le e))
  obtain ⟨b, c, hb, hc, hγ, hT⟩ := exists_span site h mem
  have h₁ : span Λ (Set.range γ) ≤ loc 𝔶 0 (span Λ (Set.range b) * span Λ (Set.range c)) :=
    span_le.2 (Set.range_subset_iff.2 fun a => let ⟨s, hs, P, e⟩ := hγ a; ⟨s, hs, form b c P,
      form_mem fun k l => smul_mem _ _ (mul_mem_mul (subset_span ⟨k, rfl⟩) (subset_span ⟨l, rfl⟩)),
      by rw [e, form_eq, sub_self]⟩)
  have h₂ : span Λ (Set.range b) * span Λ (Set.range c) ≤ loc 𝔶 0 (span Λ (Set.range γ)) := by
    rw [span_mul_span, span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hT i j
  obtain ⟨a, ha⟩ := h.ne
  obtain ⟨hu, amp⟩ := approximatesSections_nullVector_pow site h.presents mem hδ hb fun d => by
    obtain ⟨s, hs, P, e⟩ := hγ a
    exact site.prime.not_dvd_mul (not_dvd site hs) ha
      (by simp only [e, dotProduct, mulVec]
          exact Finset.dvd_sum fun _ _ => (Finset.dvd_sum fun i _ => (d i).mul_left _).mul_left _)
  have hN : (Λ ∙ b 0) ⊔ (Λ ∙ b 1) = span Λ (Set.range b) := by
    rw [← span_insert]; congr 1; ext; simp [Fin.exists_fin_two, eq_comm]
  rw [hN] at amp
  have z := form_eq_zero site hb hc
  simp only [dotProduct, mulVec, Fin.sum_univ_two, map_apply] at z
  have comb (v : Fin 2 → D) (x y : Λ) : ψ x * v 0 + ψ y * v 1 ∈ span Λ (Set.range v) :=
    add_mem (map_mul_mem _ (subset_span ⟨0, rfl⟩)) (map_mul_mem _ (subset_span ⟨1, rfl⟩))
  obtain ⟨w, h₃, h₄⟩ : ∃ w : D, (Λ ∙ b 0) * span Λ (Set.range c) ≤ loc 𝔶 0 ((Λ ∙ w) * span Λ (Set.range b)) ∧
      (Λ ∙ w) * span Λ (Set.range b) ≤ loc 𝔶 0 ((Λ ∙ b 0) * span Λ (Set.range c)) := by
    refine ⟨c 0 * ψ (C' 0 1) + c 1 * ψ (C' 1 1), single_mul_le (Fin.forall_fin_two.2
      ⟨mem_single_mul.2 ⟨_, hδ, _, comb b (-C' 1 0) (-C' 1 1), ?_⟩,
        mem_single_mul.2 ⟨_, hδ, _, comb b (C' 0 0) (C' 0 1), ?_⟩⟩), single_mul_le (Fin.forall_fin_two.2
      ⟨mem_single_mul.2 ⟨_, this.one_notMem, _, comb c (C' 0 1) (C' 1 1), ?_⟩,
        mem_single_mul.2 ⟨_, this.one_notMem, _, comb c (-C' 0 0) (-C' 1 0), ?_⟩⟩)⟩
    · rw [det_fin_two]; dvd_by z.symm.dvd.mul_left (ψ (C' 1 1))
    · rw [det_fin_two]; dvd_by z.symm.dvd.mul_left (-ψ (C' 0 1))
    · dvd_by dvd_refl (0 : D)
    · dvd_by z.symm.dvd
  have forth : (Λ ∙ b 0) * span Λ (Set.range γ) ≤ loc 𝔶 0 ((Λ ∙ w) * span Λ (Set.range b) ^ 2) := by
    refine (mul_le_loc le_loc h₁).trans (loc_le ?_)
    rw [mul_left_comm, sq, mul_left_comm (Λ ∙ w)]; exact mul_le_loc le_loc h₃
  have back : (Λ ∙ w) * span Λ (Set.range b) ^ 2 ≤ loc 𝔶 0 ((Λ ∙ b 0) * span Λ (Set.range γ)) := by
    refine le_trans ?_ (loc_le (mul_le_loc le_loc h₂))
    rw [mul_left_comm, sq, mul_left_comm (Λ ∙ w)]; exact mul_le_loc le_loc h₄
  have hw : ¬ (S.p : D) ∣ w := fun d => by
    obtain ⟨s, hs, n, -, e⟩ := mem_single_mul.1 (forth (mul_mem_mul (mem_span_singleton_self _) (subset_span ⟨a, rfl⟩)))
    refine site.prime.not_dvd_mul (not_dvd site hs) (site.prime.not_dvd_mul hu ha) ?_
    dvd_by ((dvd_zero _).trans e).add (d.mul_right n)
  exact ample_of_one site (isLaw site h) fun j => ApproximatesSections.transfer site (pow_mul (span Λ (Set.range b)) 2 j ▸ amp (2 * j) 1)
    fun k => ⟨_, _, hu, hw, back.trans (loc_weak le_rfl (dvd_zero _)), fun 𝔤 _ le _ => forth.trans (loc_weak le (dvd_zero _))⟩

end ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
