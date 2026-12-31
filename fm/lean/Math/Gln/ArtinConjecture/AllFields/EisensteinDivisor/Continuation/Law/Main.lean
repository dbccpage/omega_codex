import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Node
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.LinearCompactness
namespace ArtinAllFields.EisensteinContinuation₃
open Matrix
open scoped ContinuationLaws
variable {Λ D U Λ' D' U' n : Type} [CommRing Λ] [CommRing D] [CommRing Λ'] [CommRing D']
  [Fintype n] [DecidableEq n]
namespace Eis
variable {S : Eis Λ U} {𝔶 𝔤 : Ideal Λ} {ψ : Λ →+* D} {γ γ' x y z : U → D} {B B' : Matrix n n Λ}

theorem Site.not_dvd (site : S.Site 𝔶 ψ) [𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hJ : S.J ≤ 𝔤) {s : Λ}
    (hs : s ∉ 𝔤) : ¬ (S.p : D) ∣ ψ s := by
  exact ContinuationLaws.not_dvd (ContinuationLaws.site_mono site le hJ) hs

theorem Site.mono (site : S.Site 𝔶 ψ) [𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hJ : S.J ≤ 𝔤) : S.Site 𝔤 ψ := by
  exact ContinuationLaws.site_mono site le hJ

theorem Site.pow_dvd_iff (site : S.Site 𝔶 ψ) (k : ℕ) (r : Λ) :
    (S.p : D) ^ k ∣ ψ r ↔ MemAt 𝔶 (Ideal.span {(S.p : Λ) ^ k, S.L, S.L'}) r := by
  exact ContinuationLaws.pow_dvd_iff site k r

theorem IsLaw.mono (h : S.IsLaw 𝔶 ψ γ) (le : 𝔤 ≤ 𝔶) : S.IsLaw 𝔤 ψ γ :=
  ⟨h.toModP, fun k a 𝔭 e => h.sec k a 𝔭 (e.trans le)⟩

theorem PositiveFor.positive (h : S.PositiveFor 𝔶 ψ B B' γ) : S.Positive 𝔶 ψ γ := by
  exact ContinuationLaws.positive h

theorem Positive.nodal (h : S.Positive 𝔶 ψ γ) : S.Nodal 𝔶 :=
  let ⟨_, _, _, h⟩ := h; h.presents.nodal

theorem Positive.mono (h : S.Positive 𝔶 ψ γ) [𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hJ : S.J ≤ 𝔤) :
    S.Positive 𝔤 ψ γ := by
  obtain ⟨m, B, B', mod, pres, b, c, P, hb, hc, hγ, hP⟩ := h
  exact ⟨m, B, B', mod, pres.mono le hJ, b, c, P, hb, hc,
    fun a => let ⟨s, hs, e⟩ := hγ a; ⟨s, fun x => hs (le x), e⟩, fun 𝔭 l => hP 𝔭 (l.trans le)⟩

theorem Positive.isLaw (site : S.Site 𝔶 ψ) (h : S.Positive 𝔶 ψ γ) : S.IsLaw 𝔶 ψ γ := by
  let := ψ.toAlgebra
  obtain ⟨_, _, _, h⟩ := h
  exact ContinuationLaws.isLaw site h

theorem Positive.two (site : S.Site 𝔶 ψ) (h : S.Positive 𝔶 ψ γ) (bad : ¬ S.Good 𝔶) :
    ∃ C C' : Matrix (Fin 2) (Fin 2) Λ, S.PositiveFor 𝔶 ψ C C' γ ∧ ∀ i j, C i j ∈ 𝔶 := by
  obtain ⟨_, _, _, h⟩ := h
  exact ContinuationLaws.two h bad

theorem PositiveFor.span (site : S.Site 𝔶 ψ) {C C' : Matrix (Fin 2) (Fin 2) Λ}
    (h : S.PositiveFor 𝔶 ψ C C' γ) (mem : ∀ i j, C i j ∈ 𝔶) :
    ∃ b c : Fin 2 → D, C.map ψ *ᵥ b = 0 ∧ c ᵥ* (C + S.q • C').map ψ = 0 ∧
      (∀ a, ∃ s ∉ 𝔶, ∃ P : Matrix (Fin 2) (Fin 2) Λ, ψ s * γ a = c ⬝ᵥ (P.map ψ *ᵥ b)) ∧
      ∀ i j, ∃ s ∉ 𝔶, ∃ r : U →₀ Λ, ψ s * (b i * c j) = r.sum fun a x => ψ x * γ a := by
  let := ψ.toAlgebra
  have := site.isPrime
  obtain ⟨b, c, hb, hc, hγ, hT⟩ := ContinuationLaws.exists_span site h mem
  refine ⟨b, c, hb, hc, hγ, fun i j => ?_⟩
  obtain ⟨s, hs, n, hn, e⟩ := hT i j
  obtain ⟨r, rfl⟩ := ContinuationLaws.mem_span_iff.1 hn
  exact ⟨s, hs, r, sub_eq_zero.1 (zero_dvd_iff.1 e)⟩

theorem Iso.symm (h : S.Iso 𝔶 ψ x y) : S.Iso 𝔶 ψ y x := by
  intro k
  obtain ⟨c, c', hc, hc', h⟩ := h k
  exact ⟨c', c, hc', hc, fun 𝔤 le g a ha =>
    let ⟨s, hs, t, ht, e⟩ := h 𝔤 le g a ha; ⟨t, ht, s, hs, dvd_sub_comm.1 e⟩⟩

theorem Iso.trans (site : S.Site 𝔶 ψ) (h : S.Iso 𝔶 ψ x y) (h' : S.Iso 𝔶 ψ y z) : S.Iso 𝔶 ψ x z := by
  intro k
  obtain ⟨c, c', hc, hc', h⟩ := h k
  obtain ⟨d, d', hd, hd', h'⟩ := h' k
  refine ⟨_, _, site.prime.not_dvd_mul hc hd, site.prime.not_dvd_mul hc' hd', fun 𝔤 le g a ha => ?_⟩
  obtain ⟨s, hs, s', hs', e⟩ := h 𝔤 le g a ha
  obtain ⟨t, ht, t', ht', e'⟩ := h' 𝔤 le g a ha
  refine ⟨_, g.prime.mul_notMem hs ht, _, g.prime.mul_notMem hs' ht', ?_⟩
  dvd_by (e.mul_left (ψ t * d)).add (e'.mul_left (ψ s' * c'))

theorem Iso.mul (site : S.Site 𝔶 ψ) (h : S.Iso 𝔶 ψ x y) (h' : S.Iso 𝔶 ψ γ γ') :
    S.Iso 𝔶 ψ (x * γ) (y * γ') := by
  intro k
  obtain ⟨c, c', hc, hc', h⟩ := h k
  obtain ⟨d, d', hd, hd', h'⟩ := h' k
  refine ⟨_, _, site.prime.not_dvd_mul hc hd, site.prime.not_dvd_mul hc' hd', fun 𝔤 le g a ha => ?_⟩
  obtain ⟨s, hs, s', hs', e⟩ := h 𝔤 le g a ha
  obtain ⟨t, ht, t', ht', e'⟩ := h' 𝔤 le g a ha
  refine ⟨_, g.prime.mul_notMem hs ht, _, g.prime.mul_notMem hs' ht', ?_⟩
  dvd_by (e.mul_left (ψ t * d * γ a)).add (e'.mul_left (ψ s' * c' * y a))

theorem Good.iso (site : S.Site 𝔶 ψ) (good : S.Good 𝔶) (h : S.IsLaw 𝔶 ψ γ) (h' : S.IsLaw 𝔶 ψ γ') :
    S.Iso 𝔶 ψ γ γ' := by
  let := ψ.toAlgebra
  exact ContinuationLaws.good_iso site good h h'

theorem Positive.ample_node (site : S.Site 𝔶 ψ) (h : S.Positive 𝔶 ψ γ)
    (node : 𝔶 ∈ S.sing.minimalPrimes) : S.Ample 𝔶 ψ γ := by
  let := ψ.toAlgebra
  exact ContinuationLaws.ample_node site h node

theorem ample_of_node (site : S.Site 𝔶 ψ) (nodal : S.Nodal 𝔶) (law : S.IsLaw 𝔶 ψ γ)
    (h : ∀ 𝔫 ≤ 𝔶, 𝔫 ∈ S.sing.minimalPrimes → S.Ample 𝔫 ψ γ) : S.Ample 𝔶 ψ γ := by
  let := ψ.toAlgebra
  have := site.isPrime
  exact ContinuationLaws.ample_of_node site nodal law h

theorem Positive.ample (site : S.Site 𝔶 ψ) (h : S.Positive 𝔶 ψ γ) : S.Ample 𝔶 ψ γ :=
  ample_of_node site h.nodal (h.isLaw site) fun _ le m =>
    have := m.1.1
    (h.mono le (le_sup_left.trans m.1.2)).ample_node (site.mono le (le_sup_left.trans m.1.2)) m

theorem Iso.close (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (pos : S.Positive 𝔶 ψ γ')
    (h : S.Iso 𝔶 ψ γ γ') : Close S.p 𝔶 ψ γ γ' := by
  let := ψ.toAlgebra
  have := site.isPrime
  exact ContinuationLaws.iso_close site pos.nodal law (pos.isLaw site) h (pos.ample site)

theorem Iso.ample (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (pos : S.Positive 𝔶 ψ γ')
    (h : S.Iso 𝔶 ψ γ γ') : S.Ample 𝔶 ψ γ := by
  let := ψ.toAlgebra
  have := site.isPrime
  exact ContinuationLaws.iso_ample site pos.nodal law (pos.isLaw site) h (pos.ample site)

theorem iso_of_close (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ) (law' : S.IsLaw 𝔶 ψ γ')
    (ι : U' → U) (free : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∃ a, S.dL (ι a) ∉ 𝔤)
    (h : Close S.p 𝔶 ψ (γ ∘ ι) (γ' ∘ ι)) : S.Iso 𝔶 ψ γ γ' := by
  let := ψ.toAlgebra
  exact ContinuationLaws.iso_of_close site law law' ι free h

theorem Iso.map (site : S.Site 𝔶 ψ) (h : S.Iso 𝔶 ψ γ γ') {S' : Eis Λ' U'} (hp : S'.p = S.p)
    {𝔶' : Ideal Λ'} {ψ' : Λ' →+* D'} (site' : S'.Site 𝔶' ψ') (f : Λ →+* Λ') (g : D →+* D')
    (comm : ∀ r, g (ψ r) = ψ' (f r)) (le : 𝔶'.comap f ≤ 𝔶) (ι : U' → U)
    (m : S'.ModP ψ' (g ∘ γ ∘ ι)) (m' : S'.ModP ψ' (g ∘ γ' ∘ ι))
    (good : ∀ 𝔤 ≤ 𝔶', S'.Good 𝔤 → S.Good (𝔤.comap f) ∧ ∀ a, S'.dL a ∉ 𝔤 → f (S.dL (ι a)) ∉ 𝔤) :
    S'.Iso 𝔶' ψ' (g ∘ γ ∘ ι) (g ∘ γ' ∘ ι) := by
  intro k
  have := site.dom
  by_cases H : ∃ 𝔤 ≤ 𝔶', S'.Good 𝔤
  swap
  · exact ⟨1, 1, site'.prime.not_dvd_one, site'.prime.not_dvd_one, fun 𝔤 l gd => (H ⟨𝔤, l, gd⟩).elim⟩
  obtain ⟨𝔢, l₀, g₀⟩ := H
  obtain ⟨o, ho⟩ := ContinuationLaws.exists_dL_notMem_goodPrime g₀
  obtain ⟨c, c', hc, -, h⟩ := h k
  replace h 𝔤 l gd a ha := h _ ((Ideal.comap_mono l).trans le) (good 𝔤 l gd).1 (ι a) ((good 𝔤 l gd).2 a ha)
  obtain ⟨s, hs, s', hs', e⟩ := h 𝔢 l₀ g₀ o ho
  have st := ContinuationLaws.site_good site' l₀ g₀
  refine ⟨_, _, site'.prime.not_dvd_mul (ContinuationLaws.not_dvd st (s := f s') hs') (ContinuationLaws.ne st m' ho),
    site'.prime.not_dvd_mul (ContinuationLaws.not_dvd st (s := f s) hs) (ContinuationLaws.ne st m ho), fun 𝔤 l gd a ha => ?_⟩
  obtain ⟨t, ht, t', ht', e'⟩ := h 𝔤 l gd a ha
  have : (S.p : D) ^ k ∣ ψ t * (ψ s' * γ' (ι o)) * γ (ι a) - ψ t' * (ψ s * γ (ι o)) * γ' (ι a) := by
    refine site.prime.pow_dvd_of_dvd_mul_left k hc ?_
    dvd_by (e'.mul_left (ψ s' * γ' (ι o))).sub (e.mul_left (ψ t' * γ' (ι a)))
  exact ⟨f t, ht, f t', ht', by simpa [hp, comm] using map_dvd g this⟩

theorem Iso.exact [IsLocalRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [IsNoetherianRing D]
    (h𝔶 : 𝔶 = IsLocalRing.maximalIdeal Λ) (site : S.Site 𝔶 ψ) (law : S.IsLaw 𝔶 ψ γ)
    {C C' : Matrix (Fin 2) (Fin 2) Λ} (pos : S.PositiveFor 𝔶 ψ C C' γ') (mem : ∀ i j, C i j ∈ 𝔶)
    (h : S.Iso 𝔶 ψ γ γ') :
    ∃ T : Matrix (Fin 2) (Fin 2) D, C.map ψ * T = 0 ∧ T * (C + S.q • C').map ψ = 0 ∧
      (∀ a, ∃ P : Matrix (Fin 2) (Fin 2) Λ, γ a = trace (P.map ψ * T)) ∧
      ∀ i j, ∃ r : U →₀ Λ, T i j = r.sum fun a x => ψ x * γ a := by
  subst h𝔶
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ D, ψ = algebraMap Λ D := ⟨ψ.toAlgebra, rfl⟩
  have := site.dom
  have := pos.presents.noeth
  obtain ⟨b, c, hb, hc, hγ, hT⟩ := ContinuationLaws.exists_span site pos mem
  obtain ⟨T, sp, rel⟩ := ContinuationLaws.exact_of_near site.prime (ContinuationLaws.p_mem site.le) (fun i : Fin 2 × Fin 2 => b i.1 * c i.2)
    (le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => let ⟨s, hs, P, e⟩ := hγ a;
      (ContinuationLaws.loc_zero _).le ⟨s, hs, ContinuationLaws.form b c P, ContinuationLaws.form_mem fun k l =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, l), rfl⟩), by rw [e, ContinuationLaws.form_eq, sub_self]⟩))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (ContinuationLaws.loc_zero _).le (hT i.1 i.2))))
    (ContinuationLaws.iso_near site pos.presents.nodal law (ContinuationLaws.isLaw site pos) h (pos.positive.ample site))
  generalize C + S.q • C' = C₁ at hc
  refine ⟨.of fun i j => T (i, j), ?_, ?_, fun a => ?_, fun i j => ?_⟩
  · ext i j
    have e := congrArg (· * c j) (congrFun hb i)
    have := rel fun x => if x.2 = j then C i x.1 else 0
    simp only [Fintype.sum_prod_type, apply_ite (algebraMap Λ D), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this (by simpa only [mulVec, dotProduct, Finset.sum_mul, map_apply, mul_assoc, Pi.zero_apply, zero_mul] using e)
  · ext i j
    have e := congrArg (b i * ·) (congrFun hc j)
    have := rel fun x => if x.1 = i then C₁ x.2 j else 0
    simp only [Fintype.sum_prod_type_right, apply_ite (algebraMap Λ D), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_comm (algebraMap Λ D (C₁ _ _))] at this
    exact this (by simpa only [vecMul, dotProduct, Finset.mul_sum, map_apply, mul_assoc, Pi.zero_apply, mul_zero] using e)
  · obtain ⟨P, e⟩ := (Submodule.mem_span_range_iff_exists_fun Λ).1 (sp.le (Submodule.subset_span ⟨a, rfl⟩))
    simp only [Fintype.sum_prod_type_right, Algebra.smul_def] at e
    exact ⟨.of fun i j => P (j, i), e.symm⟩
  · exact (ContinuationLaws.mem_span_iff.1 (sp.ge (Submodule.subset_span ⟨(i, j), rfl⟩))).imp fun _ => Eq.symm

end Eis

theorem Close.map {p : ℕ} {𝔶 : Ideal Λ} {ψ : Λ →+* D} {γ γ' : U → D} (h : Close p 𝔶 ψ γ γ')
    {𝔶' : Ideal Λ'} {ψ' : Λ' →+* D'} (f : Λ →+* Λ') (g : D →+* D') (comm : ∀ r, g (ψ r) = ψ' (f r))
    (le : 𝔶'.comap f ≤ 𝔶) (c c' : D') :
    Close p 𝔶' ψ' (fun a => c * g (γ a)) fun a => c' * g (γ' a) := by
  intro k
  obtain ⟨s, r, hs, e⟩ := h k
  refine ⟨fun a => f (s a), fun a => (r a).mapRange f f.map_zero, fun a x => hs a (le x), fun a b => ?_⟩
  have H (a : U) : (((r a).mapRange f f.map_zero).sum fun i x => ψ' x * (c' * g (γ' i))) =
      c' * g ((r a).sum fun i x => ψ x * γ' i) := by
    rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum, Finsupp.mul_sum]
    simp only [map_mul, comm, mul_left_comm]
  simp only [H]
  simp only [← comm]
  have := map_dvd g (e a b)
  rw [map_pow, map_natCast] at this
  dvd_by this.mul_left (c * c')

theorem Close.regAt {p : ℕ} {𝔶 : Ideal Λ} [𝔶.IsPrime] (hp : (p : Λ) ∈ 𝔶) {ψ : Λ →+* D} {γ : U → D}
    {γ' : U → Λ} (h : Close p 𝔶 ψ γ (ψ ∘ γ')) {a : U} (one : γ a = 1) (ha : γ' a ∉ 𝔶) (b : U) :
    RegAt ψ (Ideal.span {(p : D)}) 𝔶 (γ b) := by
  intro k
  obtain ⟨s, r, hs, e⟩ := h k
  refine ⟨s b * (s a * γ' a + p * (r a).sum fun i x => x * γ' i), Ideal.IsPrime.mul_notMem ‹_› (hs b) fun x =>
    Ideal.IsPrime.mul_notMem ‹_› (hs a) ha ((𝔶.add_mem_iff_left (𝔶.mul_mem_right _ hp)).1 x),
    s a * (s b * γ' b + p * (r b).sum fun i x => x * γ' i), ?_⟩
  have := e b a
  rw [one] at this
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_mul, map_add, map_finsuppSum]
  dvd_by this

end ArtinAllFields.EisensteinContinuation₃
