import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.LocalisedSubmodules
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
open Submodule Eis
variable {Λ D U U' : Type} [CommRing Λ] [CommRing D] {S : Eis Λ U} {𝔶 𝔤 : Ideal Λ} {γ γ' : U → D}
  {m f d c c' x y : D} {k j : ℕ} {a b : U}

section hom
variable {ψ : Λ →+* D}

theorem not_dvd (site : S.Site 𝔶 ψ) {s : Λ} (hs : s ∉ 𝔶) : ¬ (S.p : D) ∣ ψ s := fun e =>
  let ⟨_, ht, h⟩ := site.generic s e; site.isPrime.mul_notMem ht hs (site.le h)

theorem site_mono (site : S.Site 𝔶 ψ) [h : 𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hJ : S.J ≤ 𝔤) : S.Site 𝔤 ψ :=
  ⟨h, site.dom, site.prime, site.mapL, site.mapL', hJ, fun x e =>
    let ⟨t, ht, h⟩ := site.generic x e; ⟨t, fun e => ht (le e), h⟩⟩

theorem site_good (site : S.Site 𝔶 ψ) (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) : S.Site 𝔤 ψ :=
  have := g.prime; site_mono site le g.le

theorem p_mem (le : S.J ≤ 𝔤) : (S.p : Λ) ∈ 𝔤 := le (Ideal.subset_span (by simp))

theorem dvd_of_mem (site : S.Site 𝔶 ψ) {r : Λ} (h : r ∈ S.J) : (S.p : D) ∣ ψ r := by
  obtain ⟨a, b, c, rfl⟩ := mem_span_triple.1 h
  simp [site.mapL, site.mapL']

theorem pow_dvd_iff (site : S.Site 𝔶 ψ) (k : ℕ) (r : Λ) :
    (S.p : D) ^ k ∣ ψ r ↔ MemAt 𝔶 (Ideal.span {(S.p : Λ) ^ k, S.L, S.L'}) r := by
  have := site.dom
  constructor
  · induction k with
    | zero => exact fun _ => ⟨1, site.isPrime.one_notMem, mem_span_triple.2 ⟨r, 0, 0, by simp⟩⟩
    | succ k ih =>
      rintro ⟨u, hu⟩
      obtain ⟨s, hs, h⟩ := ih ⟨S.p * u, by rw [hu]; ring⟩
      obtain ⟨a, b, c, e⟩ := mem_span_triple.1 h
      have e' : ψ a * S.p ^ k = ψ s * ψ r := by simpa [site.mapL, site.mapL'] using congrArg ψ e
      obtain ⟨t, ht, h⟩ := site.generic a ⟨ψ s * u,
        mul_left_cancel₀ (pow_ne_zero k site.prime.ne_zero) (by linear_combination e' + ψ s * hu)⟩
      obtain ⟨a', b', c', e''⟩ := mem_span_triple.1 h
      refine ⟨_, site.isPrime.mul_notMem hs ht,
        mem_span_triple.2 ⟨a', b' * S.p ^ k + t * b, c' * S.p ^ k + t * c, ?_⟩⟩
      simp only [smul_eq_mul] at e e'' ⊢
      linear_combination t * e + (S.p : Λ) ^ k * e''
  · rintro ⟨s, hs, h⟩
    obtain ⟨a, b, c, e⟩ := mem_span_triple.1 h
    have e' : ψ a * S.p ^ k = ψ s * ψ r := by simpa [site.mapL, site.mapL'] using congrArg ψ e
    exact site.prime.pow_dvd_of_dvd_mul_left k (not_dvd site hs) (Dvd.intro_left _ e')

theorem exists_dL_notMem_goodPrime (g : S.Good 𝔤) : ∃ a, S.dL a ∉ 𝔤 := by
  obtain ⟨a, b, h⟩ := g.indep
  by_contra! H
  exact h (𝔤.sub_mem (𝔤.mul_mem_right _ (H a)) (𝔤.mul_mem_right _ (H b)))

theorem ne (site : S.Site 𝔤 ψ) (h : S.ModP ψ γ) (ha : S.dL a ∉ 𝔤) : ¬ (S.p : D) ∣ γ a := fun e => by
  obtain ⟨b, hb⟩ := h.ne
  refine site.prime.not_dvd_mul hb (not_dvd site ha) ?_
  dvd_by (e.mul_right (ψ (S.dL b))).sub (h.prop a b)

theorem cross (site : S.Site 𝔤 ψ) (g : S.Good 𝔤) (h : S.ModP ψ γ) (h' : S.ModP ψ γ') (a b : U) :
    (S.p : D) ∣ γ a * γ' b - γ b * γ' a := by
  obtain ⟨o, ho⟩ := exists_dL_notMem_goodPrime g
  refine (site.prime.dvd_or_dvd ?_).resolve_left (not_dvd site ho)
  dvd_by (((h'.prop b o).mul_left (γ a)).sub ((h'.prop a o).mul_left (γ b))).add ((h.prop a b).mul_left (γ' o))

end hom

variable [Algebra Λ D]
local notation "ψ" => algebraMap Λ D

theorem asc_of_mem [𝔤.IsPrime] (site : S.Site 𝔤 ψ) (hm : (S.p : D) ∣ m) (hx : ¬ (S.p : D) ∣ x)
    (h : x ∈ loc 𝔤 m (Λ ∙ y)) (h' : y ∈ loc 𝔤 (S.p : D) (Λ ∙ x)) : Asc 𝔤 m x y := by
  obtain ⟨s, hs, r, e⟩ := mem_single.1 h
  obtain ⟨t, ht, r', e'⟩ := mem_single.1 h'
  refine ⟨s, hs, r, fun hr => site.prime.not_dvd_mul hx (not_dvd site (s := s * t - r * r') fun e =>
    site.isPrime.mul_notMem hs ht (by simpa using 𝔤.add_mem e (𝔤.mul_mem_right r' hr))) ?_, e⟩
  dvd_by ((hm.trans e).mul_left (ψ t)).add (e'.mul_left (ψ r))

theorem sat_one (site : S.Site 𝔤 ψ) : Sat 𝔤 (S.p : D) (1 : Submodule Λ D) := by
  intro x hx e
  obtain ⟨r, rfl⟩ := mem_one.1 hx
  obtain ⟨t, ht, h⟩ := site.generic r e
  obtain ⟨a, b, c, e⟩ := mem_span_triple.1 h
  exact ⟨t, ht, ψ a, algebraMap_mem a, by simpa [site.mapL, site.mapL', mul_comm] using congrArg ψ e.symm⟩

theorem law_le [𝔤.IsPrime] (law : S.IsLaw 𝔶 ψ γ) (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) (ha : S.dL a ∉ 𝔤) (k : ℕ) :
    span Λ (Set.range γ) ≤ loc 𝔤 ((S.p : D) ^ k) (Λ ∙ γ a) :=
  span_le.2 (Set.range_subset_iff.2 fun b => mem_single.2 (law.sec k b 𝔤 le g a ha))

theorem law_asc (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤)
    (ha : S.dL a ∉ 𝔤) (hb : S.dL b ∉ 𝔤) (k : ℕ) : Asc 𝔤 ((S.p : D) ^ k) (γ a) (γ b) :=
  have := g.prime
  have st := site_good site le g
  (asc_of_mem st (dvd_pow_self _ k.succ_ne_zero) (ne st law.toModP ha)
    (law_le law le g hb _ (subset_span ⟨a, rfl⟩))
    (by simpa using law_le law le g ha 1 (subset_span ⟨b, rfl⟩))).weak (pow_dvd_pow _ k.le_succ)

theorem good_iso (site : S.Site 𝔶 ψ) (good : S.Good 𝔶) (h : S.IsLaw 𝔶 ψ γ) (h' : S.IsLaw 𝔶 ψ γ') :
    S.Iso 𝔶 ψ γ γ' := fun k => by
  obtain ⟨o, ho⟩ := exists_dL_notMem_goodPrime good
  refine ⟨γ' o, γ o, ne site h'.toModP ho, ne site h.toModP ho, fun 𝔤 le g a ha => ?_⟩
  have := g.prime
  have ho' : S.dL o ∉ 𝔤 := fun e => ho (le e)
  obtain ⟨s, hs, t, ht, e⟩ := (law_asc site h le g ha ho' k).mul (law_asc site h' le g ho' ha k)
  exact ⟨s, hs, t, ht, by dvd_by e⟩

theorem iso_of_close (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (law' : S.IsLaw 𝔶 ψ γ')
    (ι : U' → U) (free : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∃ a, S.dL (ι a) ∉ 𝔤)
    (h : Close S.p 𝔶 ψ (γ ∘ ι) (γ' ∘ ι)) : S.Iso 𝔶 ψ γ γ' := fun k => by
  by_cases H : ∃ 𝔤 ≤ 𝔶, S.Good 𝔤
  swap
  · exact ⟨1, 1, site.prime.not_dvd_one, site.prime.not_dvd_one, fun 𝔤 le g => (H ⟨𝔤, le, g⟩).elim⟩
  obtain ⟨𝔢, le₀, g₀⟩ := H
  obtain ⟨o, ho⟩ := free 𝔢 le₀ g₀
  obtain ⟨s, r, hs, e⟩ := h k
  obtain ⟨R, hR, e⟩ : ∃ R : U' → D, (∀ a, R a ∈ span Λ (Set.range γ')) ∧ ∀ a b, (S.p : D) ^ k ∣
      ψ (s a) * γ (ι a) * (ψ (s b) * γ' (ι b) + S.p * R b) -
        ψ (s b) * γ (ι b) * (ψ (s a) * γ' (ι a) + S.p * R a) :=
    ⟨_, fun a => span_mono (Set.range_comp_subset_range ι γ') (mem_span_iff.2 ⟨r a, rfl⟩), e⟩
  have st := site_good site le₀ g₀
  refine ⟨ψ (s o) * γ' (ι o) + S.p * R o, ψ (s o) * γ (ι o), ?_,
    site.prime.not_dvd_mul (not_dvd site (hs o)) (ne st law.toModP ho), fun 𝔤 le g a ha => ?_⟩
  · rw [dvd_add_left (dvd_mul_right _ _)]
    exact site.prime.not_dvd_mul (not_dvd site (hs o)) (ne st law'.toModP ho)
  have := g.prime
  obtain ⟨b, hb⟩ := free 𝔤 le g
  have hsb : s b ∉ 𝔤 := fun e => hs b (le e)
  have A : Asc 𝔤 ((S.p : D) ^ k) (ψ (s b) * γ' (ι b) + S.p * R b) (γ' (ι b)) := by
    obtain ⟨t, ht, u, e⟩ := mem_single.1 (law_le law' le g hb k (hR b))
    refine ⟨t, ht, t * s b + S.p * u, fun e => this.mul_notMem ht hsb
      ((𝔤.add_mem_iff_left (𝔤.mul_mem_right u (p_mem g.le))).1 e), ?_⟩
    dvd_by e.mul_left (S.p : D)
  have B := (law_asc site law le g ha hb k).trans (Asc.unit hsb).symm
  obtain ⟨t, ht, t', ht', e'⟩ := ((B.mul_left (ψ (s o) * γ' (ι o) + S.p * R o)).trans
    (Asc.of_dvd (by dvd_by e b o))).trans
      ((A.trans (law_asc site law' le g hb ha k)).mul_left (ψ (s o) * γ (ι o)))
  exact ⟨t, ht, t', ht', by dvd_by e'⟩

def Γ (S : Eis Λ U) (𝔶 : Ideal Λ) (k : ℕ) (N : Submodule Λ D) (f : D) : Prop :=
  ∀ (𝔤 : Ideal Λ) [𝔤.IsPrime], 𝔤 ≤ 𝔶 → S.Good 𝔤 → f ∈ loc 𝔤 ((S.p : D) ^ k) N

theorem Γ.weak {N : Submodule Λ D} (h : Γ S 𝔶 k N f) (le : 𝔤 ≤ 𝔶) (e : j ≤ k) : Γ S 𝔤 j N f :=
  fun 𝔭 _ l g => loc_weak le_rfl (pow_dvd_pow _ e) (h 𝔭 (l.trans le) g)

theorem sec_iff (law : S.IsLaw 𝔶 ψ γ) :
    S.Sec 𝔶 ψ k (fun a => d * γ a ^ j) f ↔ Γ S 𝔶 k ((Λ ∙ d) * span Λ (Set.range γ) ^ j) f := by
  constructor
  · intro h 𝔤 _ le g
    obtain ⟨a, ha⟩ := exists_dL_notMem_goodPrime g
    exact mem_trans (mem_single.2 (h 𝔤 le g a ha))
      (left_mem d (le_loc (pow_mem_pow _ (subset_span (Set.mem_range_self a)) j)))
  · intro h 𝔤 le g a ha
    have := g.prime
    refine mem_single.1 (loc_le ?_ (h 𝔤 le g))
    rw [single_mul, single_pow]
    exact mul_le_loc le_loc (pow_le_loc (law_le law le g ha k) j)

theorem Γ.div (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (hd : ¬ (S.p : D) ∣ d)
    (h : Γ S 𝔶 (k + 1) ((Λ ∙ d) * span Λ (Set.range γ) ^ j) (S.p * f)) :
    Γ S 𝔶 k ((Λ ∙ d) * span Λ (Set.range γ) ^ j) f := (sec_iff law).1 fun 𝔤 le g a ha => by
  have := site.dom
  have := g.prime
  have st := site_good site le g
  have := (sat_one st).div (f := f) (k := k) site.prime (site.prime.not_dvd_mul hd
    fun e => ne st law.toModP ha (site.prime.dvd_of_dvd_pow (n := j) e))
  rw [mul_one, mem_single, mem_single] at this
  exact this ((sec_iff law).2 h 𝔤 le g a ha)

def ApproximatesSections (S : Eis Λ U) (𝔶 : Ideal Λ) [𝔶.IsPrime] (k : ℕ) (M : Submodule Λ D) : Prop :=
  ∃ k' : ℕ, ∀ d f : D, ¬ (S.p : D) ∣ d → Γ S 𝔶 k' ((Λ ∙ d) * M) f → f ∈ loc 𝔶 ((S.p : D) ^ k) ((Λ ∙ d) * M)

theorem ample_iff [𝔶.IsPrime] (law : S.IsLaw 𝔶 ψ γ) :
    S.Ample 𝔶 ψ γ ↔ ∀ j k : ℕ, ApproximatesSections S 𝔶 k (span Λ (Set.range γ) ^ j) := by
  simp only [Ample, ApproximatesSections, sec_iff law, mem_single_mul, mem_span_pow, exists_exists_and_eq_and]

theorem ample_of_one [𝔶.IsPrime] (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ)
    (h : ∀ j : ℕ, ApproximatesSections S 𝔶 1 (span Λ (Set.range γ) ^ j)) : S.Ample 𝔶 ψ γ := by
  have := site.dom
  refine (ample_iff law).2 fun j k => ?_
  obtain ⟨k₁, h⟩ := h j
  induction k with
  | zero => exact ⟨0, fun d f _ _ => ⟨1, site.isPrime.one_notMem, 0, zero_mem _, by simp⟩⟩
  | succ k ih =>
    obtain ⟨k', ih⟩ := ih
    refine ⟨k₁ + k' + 1, fun d f hd sec => ?_⟩
    obtain ⟨s, hs, n, hn, f', e⟩ := mem_single_mul.1 (h d f hd (sec.weak le_rfl (by omega)))
    rw [pow_one] at e
    have sec' : Γ S 𝔶 (k' + 1) ((Λ ∙ d) * span Λ (Set.range γ) ^ j) (S.p * f') := fun 𝔤 _ le g =>
      e ▸ sub_mem (map_mul_mem s (sec.weak le_rfl (by omega) 𝔤 le g)) (left_mem d (le_loc hn))
    obtain ⟨t, ht, n', hn', u, e'⟩ := mem_single_mul.1 (ih d f' hd (sec'.div site law hd))
    refine mem_single_mul.2 ⟨_, site.isPrime.mul_notMem hs ht, _,
      add_mem (map_mul_mem t hn) (map_mul_mem (S.p : Λ) hn'), u, ?_⟩
    rw [map_mul, map_natCast]; linear_combination ψ t * e + (S.p : D) * e'

theorem ApproximatesSections.transfer [𝔶.IsPrime] (site : S.Site 𝔶 ψ) {M M' : Submodule Λ D} (h : ApproximatesSections S 𝔶 1 (M' ^ j))
    (iso : ∀ k : ℕ, ∃ c c' : D, ¬ (S.p : D) ∣ c ∧ ¬ (S.p : D) ∣ c' ∧
      (Λ ∙ c') * M' ≤ loc 𝔶 (S.p : D) ((Λ ∙ c) * M) ∧ ∀ (𝔤 : Ideal Λ) [𝔤.IsPrime], 𝔤 ≤ 𝔶 → S.Good 𝔤 →
        (Λ ∙ c) * M ≤ loc 𝔤 ((S.p : D) ^ k) ((Λ ∙ c') * M')) : ApproximatesSections S 𝔶 1 (M ^ j) := by
  have := site.dom
  obtain ⟨k, h⟩ := h
  obtain ⟨c, c', hc, hc', back, iso⟩ := iso k
  exact ⟨k, fun d f hd sec => transfer_back site.prime hc (by rwa [pow_one])
    (h _ _ (site.prime.not_dvd_mul hd fun e => hc' (site.prime.dvd_of_dvd_pow e))
      fun 𝔤 _ le g => ContinuationLaws.transfer (iso 𝔤 le g) (sec 𝔤 le g))⟩

end ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
