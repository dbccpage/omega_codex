import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.StableSkeletonSize
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.SubquotientCharacters
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Decomposition
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
open NumberField Subgroup Weights
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {u : Place K} {q : ℕ} [Fact q.Prime]
  {ι : AlgebraicClosure K →+* PadicAlgCl q}

open Reduction.Decomposition in
theorem exists_isResidualPower (hι : Induces ι u) {Q : ℕ} (hQ : 0 < Q) {σ : GaloisGroup K}
    (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) [𝔓.IsPrime] [𝔓.LiesOver u.asIdeal]
    (hσ : ∀ x, σ • x - x ^ Q ∈ 𝔓) : ∃ (τ : GaloisGroup K) (s : LocalGalois q), ∀ n : ℕ,
      (∀ y, ι (((τ * σ * τ⁻¹) ^ n) y) = (s ^ n) (ι y)) ∧ IsResidualPower (s ^ n) (Q ^ n) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := .trans ℚ K _
  have : (prime ι).LiesOver u.asIdeal := ⟨Ideal.ext hι.mem_iff⟩
  obtain ⟨τ, hτ⟩ := Galois.exists_smul_eq_of_liesOver u 𝔓 (prime ι)
  have h (x) : (τ * σ * τ⁻¹) • x - x ^ Q ∈ prime ι := by
    rw [hτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul, mul_smul,
      inv_smul_smul]
    exact hσ _
  use τ
  generalize τ * σ * τ⁻¹ = σ at h
  have hprime : prime ι = prime (ι.comp (σ : AlgebraicClosure K →+* AlgebraicClosure K)) := by
    ext x
    rw [← isPrime_prime.pow_mem_iff_mem Q hQ, ← (prime ι).add_mem_iff_right (h x), sub_add_cancel]
    rfl
  obtain ⟨s, hs⟩ := exists_algEquiv (L := ℚ) (K := ℚ_[q]) (Padic.denseRange_ratCast q) (by simp)
    (by simp) (norm_lt_one_of_prime_eq hprime)
  refine ⟨s, fun n => ?_⟩
  have hn (y) : ι ((σ ^ n) y) = (s ^ n) (ι y) := by
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]
    exact Function.Semiconj.iterate_right (f := ι) (fun y => (hs y).symm) n y
  refine ⟨hn, actsAsPower_iff_norm.1 ((actsAsPower_iff (Embedding.denseRange ι)
    (.of_liesOver_isMaximal _ u.asIdeal) (s ^ n : LocalGalois q)
    (fun x => (spectralNorm_eq_of_equiv (s ^ n) x).symm) _).2 fun x => ?_)⟩
  rw [RingHom.coe_coe, ← hn, ← map_pow ι, ← map_sub ι]
  exact Galois.InductionPlaces.pow_smul_sub_mem h n x

variable {E G L : Type} [Group E] [Group G] {j : E →* X.E} {f : E →* G} {π : G →* LocalGalois q}

theorem exists_pow_eq (hι : Induces ι u) (hΔ : X.Δ ≤ j.range) (ho : IsOpen (Set.range (π.comp f)))
    (compat : ∀ z y, ι (X.proj (j z) y) = π (f z) (ι y)) {Q : ℕ} (hQ : 0 < Q) {e₀ : X.E}
    (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) [𝔓.IsPrime] [𝔓.LiesOver u.asIdeal]
    (h : ∀ x, X.proj e₀ • x - x ^ Q ∈ 𝔓) : ∃ e, IsConj e₀ e ∧ ∃ k > 0, ∃ z, j z = e ^ k ∧
      ∀ n : ℕ, IsResidualPower (π (f z ^ n)) (Q ^ (k * n)) := by
  obtain ⟨τ, s, hs⟩ := exists_isResidualPower hι hQ 𝔓 h
  obtain ⟨t, rfl⟩ := X.surjective τ
  have := (π.comp f).range.quotient_finite_of_isOpen ho
  obtain ⟨k, hk, -, w, hw⟩ :=
    exists_pow_mem_of_index_ne_zero (index_ne_zero_of_finite (H := (π.comp f).range)) s
  simp only [← map_inv, ← map_mul, ← map_pow X.proj] at hs
  obtain ⟨z, hz⟩ : (t * e₀ * t⁻¹) ^ k ∈ j.range :=
    (j.range.mul_mem_cancel_left (inv_mem ⟨w, rfl⟩)).1 (hΔ (X.proj.eq_iff.1 (AlgEquiv.ext fun y =>
      ι.injective (by rw [(hs k).1, compat, ← hw, π.comp_apply]))))
  refine ⟨_, isConj_iff.2 ⟨t, rfl⟩, k, hk, z, hz, fun n => ?_⟩
  rw [map_pow, show π (f z) = s ^ k from
    Embedding.algEquiv_ext ι fun y => by rw [← compat, hz, (hs k).1], ← pow_mul]
  exact (hs _).2

variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Finite L]
  {C : L → Subgroup G} {m : ℤ}

theorem exists_dualGraph (action : SkeletonAction) (hι : Induces ι u) (odd : q ≠ 2)
    (R : IsSubquotient q j f) (N : Matches j f X.Δ π.ker) (hπ : Continuous π)
    (ho : IsOpen (Set.range (π.comp f))) (compat : ∀ z y, ι (X.proj (j z) y) = π (f z) (ι y))
    (S : Skeleton π π.ker C m) (stable : S.IsStable) (exact : S.IsExact)
    (cusp : ∀ I ∈ X.cuspGroups, ∃ z, I = (zpowers (j z)).topologicalClosure ∧
      f z ∈ conjugates π.ker fun l => C l ⊓ π.ker)
    (closed : X.cuspGroups = ∅ → IsEmpty L ∧ (IsEmpty S.E → u ∈ X.curvePlaces)) :
    ∃ Γ : DualGraph X u, Γ.vertices = Fintype.card S.V ∧ Γ.edges = Fintype.card S.E := by
  let vertex := (Fintype.equivFin S.V).symm
  let edge := (Fintype.equivFin S.E).symm
  let D (v) := ((S.vertexGroup (vertex v)).comap f).map j
  have hD (v) : Matches j f (D v) _ := R.matches_preimage (isClosed_vertexGroup S hπ _)
  choose c hc using fun i => R.surjective.exists.1 (exists_generator S (edge i))
  have mem (i) : f (c i) ∈ π.ker := ((hc i).ge (le_topologicalClosure _ (mem_zpowers _))).2
  have hS : f ⁻¹' conjugates π.ker S.vertexGroup = j ⁻¹' conjugates X.Δ D := by
    simp only [preimage_conjugates R.le_range, preimage_conjugates N.le_range, N.comap_eq,
      ← fun v => (hD v).comap_eq]
    exact Set.ext fun _ => vertex.surjective.exists
  have ne {ℓ : ℕ} (h : (ℓ : 𝓞 K) ∉ u.asIdeal) : ℓ ≠ q := fun e => h (e ▸ hι.prime_mem)
  have tame {U ℓ} (h : IsTame X u U ℓ) := R.exists_matches N h.isOpenIn h.normal fun hd =>
    h.index (u.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hd) hι.prime_mem)
  refine ⟨⟨_, _, D, fun i => j (c i), fun v => (R.le_iff (hD v) N).1 inf_le_right,
    fun i => N.mem_iff.1 (mem i), ?cuspidal, ?trace, ?inertia, ?frobenius, ?primitive, ?cycles,
    ?smooth⟩, rfl, rfl⟩
  case cuspidal =>
    rintro x ⟨I, hI, hx⟩
    obtain ⟨z, rfl, hz⟩ := cusp I hI
    obtain ⟨v, d, hd, h⟩ := hS.le (conjugates_cusps_subset S hz)
    exact ⟨v, d, hd, topologicalClosure_minimal _ (zpowers_le.2 h)
      ((hD v).isClosed.preimage (IsTopologicalGroup.continuous_conj _)) hx⟩
  case trace =>
    intro U ℓ _ hU g hg T hT
    obtain ⟨U', M, hopen, _⟩ := tame hU
    obtain ⟨g, rfl⟩ := N.le_range hg
    obtain ⟨T', hT', e⟩ := R.exists_trace_eq M (ne hU.prime) hS hT
    rw [← e, exact.trace U' hopen inferInstance ℓ (ne hU.prime) _ (N.mem_iff.2 hg) T' hT',
      ← vertex.sum_comp, ← edge.sum_comp]
    simp only [D, ← j.map_zpowers, ← R.fixedCosets_eq M N, map_comap_eq_self R.le_range,
      f.map_zpowers, hc, fixedCosets_topologicalClosure S.isClosed hopen (zpowers_le.2 (mem _))]
  case inertia =>
    rintro e₀ ⟨𝔓, _, _, h⟩
    obtain ⟨e, he, k, hk, z, hz, hres⟩ :=
      exists_pow_eq hι N.le_range ho compat one_pos (e₀ := e₀) 𝔓 (by simpa using h)
    refine ⟨e, he, fun U ℓ _ hU => ?_⟩
    obtain ⟨U', M, hopen, hU'⟩ := tame hU
    obtain ⟨n, hn, H⟩ := (action q ℓ G L π C m S U' (f z) hπ hopen hU').2.1 (by simpa using hres 1)
    refine ⟨k * n, mul_pos hk hn, fun φ hφ => ?_⟩
    obtain ⟨ψ, hψ, -, h⟩ := R.exists_character M (ne hU.prime) hS hU.normal hU' hφ
    rw [pow_mul, ← hz]
    exact (h z n).2.1 (H ψ hψ)
  case frobenius =>
    rintro e₀ ⟨𝔓, _, _, h⟩
    have hQ := NumberField.HeightOneSpectrum.one_lt_absNorm u
    obtain ⟨e, he, k, hk, z, hz, hres⟩ := exists_pow_eq hι N.le_range ho compat hQ.le 𝔓 h
    refine ⟨e, he, fun U ℓ _ hU => ?_⟩
    obtain ⟨U', M, hopen, hU'⟩ := tame hU
    obtain ⟨a, ha, H⟩ := (action q ℓ G L π C m S U' (f z) hπ hopen hU').1
    have fix (φ) (hφ : φ ∈ homs ℚ_[ℓ] U (conjugates X.Δ D)) : φ ∘ MulAut.conj ((e ^ k) ^ a) = φ := by
      obtain ⟨ψ, -, hW, h⟩ := R.exists_character M (ne hU.prime) hS hU.normal hU' (mem_homs_empty hφ)
      exact hz ▸ (h z a).1 (H ψ (hW.2 hφ))
    refine ⟨⟨k * a, mul_pos hk ha, by rwa [pow_mul]⟩,
      mem_homs_of_periodic hU.normal ha fix fun n hn φ hφ hsub => ?_⟩
    obtain ⟨ψ, hψ, hW, h⟩ := R.exists_character M (ne hU.prime) hS hU.normal hU' hφ
    exact hW.1 ((action q ℓ G L π C m S U' _ hπ hopen hU').2.2 _
      (Nat.one_lt_pow (mul_pos hk hn).ne' hQ) (hres n) ψ hψ ((h z n).2.2 (hz ▸ hsub)))
  case primitive =>
    intro h ℓ _ hℓ i
    obtain ⟨y, hy, χ, hχ, h1⟩ := exact.edge (closed h).1 stable odd ℓ (ne hℓ) (edge i)
    obtain ⟨n, ψ, hψ, h1⟩ :=
      exists_pow_primitive isClosed_closure (sq_mem_squares (mem i)) ((hc i).le hy) hχ h1
    obtain ⟨φ, hφ, e⟩ := R.exists_lift (R.matches_squares N odd) hψ
    exact ⟨n, φ, hφ, by simpa [h1] using congrFun e (c i ^ n)⟩
  case cycles =>
    intro h h0 ℓ _ hℓ
    obtain ⟨e, -⟩ := R.exists_equiv (R.matches_squares N odd) (ne hℓ) hS
    exact (exact.cycles (closed h).1 stable odd ⟨edge ⟨0, Nat.pos_of_ne_zero h0⟩⟩ ℓ (ne hℓ)).trans
      e.finrank_eq.ge
  case smooth =>
    intro h h0
    have := Fintype.card_eq_zero_iff.1 h0
    refine ⟨(closed h).2 this, ⟨0, Fintype.card_pos⟩, ?_⟩
    simp only [D, vertexGroup_eq S hπ, N.comap_eq, map_comap_eq_self N.le_range]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
