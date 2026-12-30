import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.GoodPrimes
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.Main
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
open Submodule Eis
variable {Λ D U : Type} [CommRing Λ] [CommRing D] [Algebra Λ D] {S : Eis Λ U} {𝔶 : Ideal Λ} [𝔶.IsPrime]
  {γ γ' : U → D} {f d : D} {k : ℕ}
local notation "ψ" => algebraMap Λ D
variable (site : S.Site 𝔶 (algebraMap Λ D)) (nodal : S.Nodal 𝔶)
include site nodal

theorem hartogs (hd : ¬ (S.p : D) ∣ d) (h : Γ S 𝔶 k (Λ ∙ d) f) : f ∈ loc 𝔶 ((S.p : D) ^ k) (Λ ∙ d) :=
  mem_single.2 (nodal.hartogs site hd fun 𝔤 le g _ _ => have := g.prime; mem_single.1 (h 𝔤 le g))

theorem hartogs_one (hd : ¬ (S.p : D) ∣ d)
    (h : ∀ (𝔤 : Ideal Λ) [𝔤.IsPrime], 𝔤 ≤ 𝔶 → S.Good 𝔤 → f ∈ loc 𝔤 (S.p : D) (Λ ∙ d)) :
    f ∈ loc 𝔶 (S.p : D) (Λ ∙ d) := by
  have := hartogs site nodal (k := 1) (f := f) hd
  simp only [Γ, pow_one] at this
  exact this h

theorem ample_of_node (law : S.IsLaw 𝔶 ψ γ) (h : ∀ 𝔫 ≤ 𝔶, 𝔫 ∈ S.sing.minimalPrimes → S.Ample 𝔫 ψ γ) :
    S.Ample 𝔶 ψ γ := by
  have := site.dom
  refine ample_of_one site law fun j => ?_
  by_cases good : S.Good 𝔶
  · exact ⟨1, fun d f _ h => h 𝔶 le_rfl good⟩
  obtain ⟨𝔫, le, min, -, -, primary, -⟩ := nodal.exists_node good
  have h𝔫 : 𝔫.IsPrime := min.1.1
  obtain ⟨k, h⟩ := (ample_iff ⟨law.toModP, fun k a 𝔭 e => law.sec k a 𝔭 (e.trans le)⟩).1 (h 𝔫 le min) j 1
  obtain ⟨𝔢, le₀, g₀, -⟩ := nodal.exists_good
  obtain ⟨o, ho⟩ := exists_dL_notMem_goodPrime g₀
  have st := site_good site le₀ g₀
  set L := span Λ (Set.range fun a => ψ (S.dL a))
  have hL : L ^ j = Submodule.map (Algebra.ofId Λ D).toLinearMap (ideal S.dL ^ j) := by
    rw [Submodule.map_pow, ideal, Ideal.span, map_span, ← Set.range_comp]; rfl
  have forth (𝔤 : Ideal Λ) [𝔤.IsPrime] :
      (Λ ∙ ψ (S.dL o)) * span Λ (Set.range γ) ≤ loc 𝔤 ((S.p : D) ^ 1) ((Λ ∙ γ o) * L) :=
    single_mul_le fun a => mem_single_mul.2 ⟨1, Ideal.IsPrime.one_notMem ‹_›, _, subset_span ⟨a, rfl⟩, by
      rw [pow_one]; dvd_by law.prop a o⟩
  have back : (Λ ∙ γ o) * L ≤ loc 𝔶 ((S.p : D) ^ 1) ((Λ ∙ ψ (S.dL o)) * span Λ (Set.range γ)) :=
    single_mul_le fun a => mem_single_mul.2 ⟨1, site.isPrime.one_notMem, _, subset_span ⟨a, rfl⟩, by
      rw [pow_one]; dvd_by law.prop o a⟩
  refine ⟨k + 1, fun d f hd sec => transfer_back site.prime (not_dvd st ho) back ?_⟩
  have hd' : ¬ (S.p : D) ∣ d * γ o ^ j :=
    site.prime.not_dvd_mul hd fun e => ne st law.toModP ho (site.prime.dvd_of_dvd_pow e)
  obtain ⟨s, hs, r, e⟩ := mem_single.1 (hartogs site nodal (k := 1) (f := ψ (S.dL o) ^ j * f) hd'
    fun 𝔤 _ l g => loc_mono (mul_le_of_le_one_right' (by rw [hL]; rintro _ ⟨r, -, rfl⟩; exact algebraMap_mem r))
      (transfer (forth 𝔤) (sec.weak le_rfl (by omega) 𝔤 l g)))
  obtain ⟨s', hs', n, hn, e'⟩ := mem_single_mul.1 (transfer (forth 𝔫) (h d f hd (sec.weak le (by omega))))
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ ideal S.dL ^ j, ψ x = n := by rwa [hL] at hn
  rw [pow_one] at e e' ⊢
  obtain ⟨t, ht, hJ⟩ := site.generic (s' * r - s * x) ((site.prime.dvd_or_dvd (by
    dvd_by (e'.mul_left (ψ s)).sub (e.mul_left (ψ s')))).resolve_left hd')
  obtain ⟨u, hu, hr⟩ := primary j r ⟨t * s', h𝔫.mul_notMem (fun e => ht (le e)) hs',
    mem_sup.2 ⟨_, hJ, _, Ideal.mul_mem_left _ (t * s) hx, by ring⟩⟩
  obtain ⟨v, hv, w, hw, evw⟩ := mem_sup.1 hr
  refine mem_single_mul.2 ⟨_, site.isPrime.mul_notMem hu hs, ψ w, hL ▸ ⟨w, hw, rfl⟩, ?_⟩
  rw [eq_sub_of_add_eq' evw]
  dvd_by (e.mul_left (ψ u)).add ((dvd_of_mem site hv).mul_left (d * γ o ^ j))

variable (law : S.IsLaw 𝔶 (algebraMap Λ D) γ) (law' : S.IsLaw 𝔶 (algebraMap Λ D) γ')
  (h : S.Iso 𝔶 (algebraMap Λ D) γ γ')
include law law' h

theorem iso_normal (k : ℕ) : ∃ c c' : D, ¬ (S.p : D) ∣ c ∧ ¬ (S.p : D) ∣ c' ∧
    (∀ a, (S.p : D) ∣ c * γ a - c' * γ' a) ∧ ∀ a, Γ S 𝔶 k ((Λ ∙ c') * span Λ (Set.range γ')) (c * γ a) := by
  obtain ⟨c, c', hc, hc', h⟩ := h (k + 1)
  replace h : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Asc 𝔤 ((S.p : D) ^ (k + 1)) (c * γ a) (c' * γ' a) := by
    simpa only [Asc, mul_assoc] using h
  obtain ⟨𝔢, le₀, g₀, -⟩ := nodal.exists_good
  obtain ⟨o, ho⟩ := exists_dL_notMem_goodPrime g₀
  have st := site_good site le₀ g₀
  have X := cross st g₀ law.toModP law'.toModP
  have A (𝔤 : Ideal Λ) [𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) : Asc 𝔤 (S.p : D) (c * γ o) (c' * γ' o) := by
    obtain ⟨a, ha⟩ := exists_dL_notMem_goodPrime g
    obtain ⟨s, hs, t, ht, e⟩ := (h 𝔤 le g a ha).weak (dvd_pow_self _ k.succ_ne_zero)
    refine Asc.cancel site.prime (ne (site_good site le g) law'.toModP ha) ⟨s, hs, t, ht, ?_⟩
    dvd_by (e.mul_left (γ' o)).add ((X o a).mul_left (ψ s * c))
  have n₁ := site.prime.not_dvd_mul hc (ne st law.toModP ho)
  have n₂ := site.prime.not_dvd_mul hc' (ne st law'.toModP ho)
  obtain ⟨s, hs, t, ht, e⟩ := asc_of_mem site dvd_rfl n₁
    (hartogs_one site nodal n₂ fun 𝔤 _ le g => (A 𝔤 le g).mem)
    (hartogs_one site nodal n₁ fun 𝔤 _ le g => (A 𝔤 le g).symm.mem)
  refine ⟨ψ s * c, ψ t * c', site.prime.not_dvd_mul (not_dvd site hs) hc,
    site.prime.not_dvd_mul (not_dvd site ht) hc', fun a => ?_, fun a 𝔤 _ le g => ?_⟩
  · refine (site.prime.dvd_or_dvd ?_).resolve_left (ne st law'.toModP ho)
    dvd_by (e.mul_left (γ' a)).add ((X a o).mul_left (ψ s * c))
  · obtain ⟨b, hb⟩ := exists_dL_notMem_goodPrime g
    have := left_mem c (law_le law le g hb k (subset_span ⟨a, rfl⟩))
    rw [← single_mul] at this
    rw [mul_assoc]
    refine map_mul_mem s (mem_trans this (mem_trans (((h 𝔤 le g b hb).weak (pow_dvd_pow _ k.le_succ)).trans
      (Asc.unit fun e => ht (le e)).symm).mem ?_))
    rw [← mul_assoc]
    exact left_mem _ (le_loc (subset_span ⟨b, rfl⟩))

variable (amp : S.Ample 𝔶 (algebraMap Λ D) γ')
include amp

theorem iso_ample : S.Ample 𝔶 ψ γ :=
  ample_of_one site law fun j => ((ample_iff law').1 amp j 1).transfer site fun k => by
    obtain ⟨c, c', hc, hc', e, h⟩ := iso_normal site nodal law law' h k
    refine ⟨c, c', hc, hc', single_mul_le fun a => mem_single_mul.2
      ⟨1, site.isPrime.one_notMem, _, subset_span ⟨a, rfl⟩, ?_⟩, fun 𝔤 _ le g => single_mul_le fun a => h a 𝔤 le g⟩
    dvd_by (e a).neg_right

theorem iso_near (k : ℕ) : ∃ c c' : D, ¬ (S.p : D) ∣ c ∧ ∀ a,
    ∃ f ∈ loc 𝔶 ((S.p : D) ^ k) ((Λ ∙ c') * span Λ (Set.range γ')), c * γ a - c' * γ' a = S.p * f := by
  obtain ⟨k', amp⟩ := (ample_iff law').1 amp 1 k
  obtain ⟨c, c', hc, hc', e, h⟩ := iso_normal site nodal law law' h (k' + 1)
  refine ⟨c, c', hc, fun a => ?_⟩
  obtain ⟨f, e⟩ := e a
  have := amp c' f hc' (Γ.div site law' hc' fun 𝔤 _ le g => by
    rw [pow_one, ← e]; exact sub_mem (h a 𝔤 le g) (left_mem _ (le_loc (subset_span ⟨a, rfl⟩))))
  exact ⟨f, by rwa [pow_one] at this, e⟩

theorem iso_close : Close S.p 𝔶 ψ γ γ' := fun k => by
  have := site.dom
  obtain ⟨c, c', hc, h⟩ := iso_near site nodal law law' h amp k
  have (a : U) : ∃ s ∉ 𝔶, ∃ r : U →₀ Λ, (S.p : D) ^ k ∣
      c * (ψ s * γ a) - c' * (ψ s * γ' a + S.p * r.sum fun i x => ψ x * γ' i) := by
    obtain ⟨f, hf, e⟩ := h a
    obtain ⟨s, hs, n, hn, u, e'⟩ := mem_single_mul.1 hf
    obtain ⟨r, hr⟩ := mem_span_iff.1 hn
    exact ⟨s, hs, r, S.p * u, by rw [hr]; linear_combination ψ s * e + (S.p : D) * e'⟩
  choose s hs r e using this
  refine ⟨s, r, hs, fun a b => site.prime.pow_dvd_of_dvd_mul_left k hc ?_⟩
  dvd_by ((e a).mul_left (ψ (s b) * γ' b + S.p * (r b).sum fun i x => ψ x * γ' i)).sub
    ((e b).mul_left (ψ (s a) * γ' a + S.p * (r a).sum fun i x => ψ x * γ' i))

end ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
