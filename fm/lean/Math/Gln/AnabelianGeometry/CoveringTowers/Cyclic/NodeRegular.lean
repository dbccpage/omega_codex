import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Node

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.IsNode

open IsLocalRing Ideal

variable {W L : Type} [CommRing W] [CommRing L]

theorem regular_insert [IsLocalRing W] {s : Set W} (h : IsRegularLocalRing (W ⧸ span s)) {a : W}
    (ha : a ∈ maximalIdeal W) (ha' : ∀ b ∈ span s, b + a ∉ maximalIdeal W ^ 2) :
    IsRegularLocalRing (W ⧸ span (insert a s)) := by
  have hm := map_maximalIdeal_of_surjective (Ideal.Quotient.mk (span s)) Quotient.mk_surjective
  have := RegularLocal.quotient_span_singleton (hm ▸ mem_map_of_mem _ ha) (by
    rw [← hm, ← Ideal.map_pow, mem_map_iff_of_surjective _ Quotient.mk_surjective]
    rintro ⟨b, hb, e⟩
    exact ha' _ (Ideal.Quotient.eq.1 e) (by simpa))
  rw [← Set.image_singleton, ← map_span] at this
  rw [span_insert, sup_comm]
  exact .of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ _)

theorem of_surjective [IsRegularLocalRing W] {ψ : W →+* L} (hψ : Function.Surjective ψ) {f δ G : W}
    (hker : RingHom.ker ψ = span {f, δ * G}) (hf : f ∈ maximalIdeal W) (hδ : δ ∈ maximalIdeal W)
    (hG : G ∈ maximalIdeal W) (hind : ∀ a b c, a * f + b * δ + c * G ∈ maximalIdeal W ^ 2 →
      a ∈ maximalIdeal W ∧ b ∈ maximalIdeal W ∧ c ∈ maximalIdeal W) : IsNode (ψ δ) (ψ G) := by
  have one : (1 : W) ∉ maximalIdeal W := by simp
  have h0 := RegularLocal.quotient_span_singleton hf fun h => one (hind 1 0 0 (by simpa)).1
  have h1 := regular_insert h0 hδ fun b hb h => by
    obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hb
    exact one (hind a 1 0 (by simpa)).2.1
  have h2 := regular_insert h0 hG fun b hb h => by
    obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hb
    exact one (hind a 0 1 (by simpa)).2.2
  have h3 := regular_insert h2 hδ fun b hb h => by
    obtain ⟨c, a, rfl⟩ := mem_span_pair.1 hb
    exact one (hind a 1 c (by convert h using 1; ring)).2.1
  have hc (s : Set W) (hs : δ ∈ s ∨ G ∈ s) : (span (ψ '' s)).comap ψ = span (s ∪ {f}) := by
    rw [← map_span, comap_map_of_surjective' _ hψ, hker, span_insert, ← sup_assoc, span_union,
      sup_eq_left, span_singleton_le_iff_mem]
    exact mem_sup_left (hs.elim (fun h => mul_mem_right _ _ (subset_span h))
      fun h => mul_mem_left _ _ (subset_span h))
  have hr (I : Ideal L) (J : Ideal W) (e : I.comap ψ = J) (h : IsRegularLocalRing (W ⧸ J)) :
      IsRegularLocalRing (L ⧸ I) := by
    subst e
    exact .of_ringEquiv (.ofBijective (quotientMap I ψ le_rfl)
      ⟨quotientMap_injective, quotientMap_surjective hψ⟩)
  have c1 := hc {δ} (by simp)
  have c2 := hc {G} (by simp)
  have c3 := hc {δ, G} (by simp)
  simp only [Set.image_singleton, Set.image_insert_eq, Set.singleton_union, Set.insert_union] at c1 c2 c3
  refine ⟨?_, fun h => ?_, fun h => ?_, hr _ _ c1 h1, hr _ _ c2 h2, hr _ _ c3 h3⟩
  · rw [← map_mul, ← RingHom.mem_ker, hker]; exact subset_span (by simp)
  · obtain ⟨b, a, e⟩ := mem_span_pair.1 (c1.le (mem_comap.2 (mem_span_singleton.2 h)))
    exact one (hind (-a) (-b) 1 (by convert Submodule.zero_mem _; linear_combination -e)).2.2
  · obtain ⟨c, a, e⟩ := mem_span_pair.1 (c2.le (mem_comap.2 (mem_span_singleton.2 h)))
    exact one (hind (-a) 1 (-c) (by convert Submodule.zero_mem _; linear_combination -e)).2.1

theorem localization [IsRegularRing W] {π : W →+* L} (hπ : Function.Surjective π) {f δ G : W}
    (hker : RingHom.ker π = span {f, δ * G}) (P : Ideal L) [P.IsPrime] {Q : Ideal W}
    (hQ : Q = P.comap π) (hf : f ∈ Q) (hδ : δ ∈ Q) (hG : G ∈ Q)
    (hind : ∀ a b c, a * f + b * δ + c * G ∈ Q ^ 2 → a ∈ Q ∧ b ∈ Q ∧ c ∈ Q) :
    IsNode (algebraMap L (Localization.AtPrime P) (π δ)) (algebraMap L _ (π G)) := by
  have : Q.IsPrime := hQ ▸ inferInstance
  have hM : Q.primeCompl.map π = P.primeCompl := by
    subst hQ; exact Submonoid.map_comap_eq_of_surjective hπ P.primeCompl
  have hm := IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q
  rw [← Localization.localRingHom_to_map Q P π hQ, ← Localization.localRingHom_to_map Q P π hQ]
  refine of_surjective ?_ ?_ ((hm f).2 hf) ((hm δ).2 hδ) ((hm G).2 hG) fun a b c h => ?_
  · subst hQ; exact RingHom.surjectiveOnStalks_of_surjective hπ P _
  · refine (IsLocalization.ker_map (S := Localization.AtPrime Q) (Localization.AtPrime P) π hM).trans ?_
    rw [hker, map_span, Set.image_pair, map_mul]
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite Q.primeCompl ![a, b, c]
  choose x hx using ht
  have h' : algebraMap W (Localization.AtPrime Q) (x 0 * f + x 1 * δ + x 2 * G) ∈
      (Q ^ 2).map (algebraMap W _) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    convert Submodule.smul_of_tower_mem _ t.1 h using 1
    simp [hx]
  obtain ⟨u, hu, h'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl _ _ _).1 h'
  have key (i) (h : u * x i ∈ Q) : ![a, b, c] i ∈ maximalIdeal _ := by
    have := (hm (x i)).2 ((this.mem_or_mem h).resolve_left hu)
    rwa [hx, Algebra.smul_def, unit_mul_mem_iff_mem _ (IsLocalization.map_units _ t)] at this
  exact (hind (u * x 0) (u * x 1) (u * x 2) (by convert h' using 1; ring)).imp (key 0)
    (.imp (key 1) (key 2))

end MainClauses.AnabelianReciprocity.Tower.Cyclic.IsNode
