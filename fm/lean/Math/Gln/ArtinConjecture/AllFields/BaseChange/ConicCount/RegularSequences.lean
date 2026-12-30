import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.CohenMacaulay
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.JacobiFormula
noncomputable section
namespace ArtinAllFields.BaseChange₃
open Matrix IsLocalRing

variable {R : Type} [CommRing R] {𝔓 : Ideal R} [𝔓.IsPrime]

theorem card_le_height [IsRegularRing R] {ι σ : Type} [Fintype ι] (D : σ → Derivation ℤ R R) {f : ι → R} (hf : ∀ i, f i ∈ 𝔓)
    (h : LinearIndependent 𝔓.ResidueField fun i s => algebraMap R 𝔓.ResidueField (D s (f i))) :
    Fintype.card ι ≤ 𝔓.height := by
  have sq (s) {x} (hx : x ∈ 𝔓 ^ 2) : D s x ∈ 𝔓 := by
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [Derivation.leibniz]
    exact add_mem (𝔓.mul_mem_right _ ha) (𝔓.mul_mem_right _ hb)
  have ind : RegularLocalRings.Indep fun i => algebraMap R (Localization.AtPrime 𝔓) (f i) := by
    refine ⟨fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔓 _).2 (hf i), fun c hc i => ?_⟩
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔓.primeCompl c
    choose d hd using ht
    obtain ⟨w, hw, m⟩ : MemAt 𝔓 (𝔓 ^ 2) (∑ i, d i * f i) := by
      rw [Near.memAt_iff, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
      simp only [map_sum, map_mul, hd, smul_mul_assoc, ← Finset.smul_sum]
      exact Submodule.smul_of_tower_mem _ _ hc
    have := Fintype.linearIndependent_iff.1 h (fun i => algebraMap R _ (w * d i)) (funext fun s => by
      have := Ideal.algebraMap_residueField_eq_zero.2 (sq s m)
      simp only [Finset.mul_sum, ← mul_assoc] at this
      simpa only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Ideal.algebraMap_residueField_eq_zero.2 (hf _),
        zero_mul, add_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using this) i
    have := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔓) 𝔓 _).2
      ((‹𝔓.IsPrime›.mem_or_mem (Ideal.algebraMap_residueField_eq_zero.1 this)).resolve_left hw)
    rwa [hd, Algebra.smul_def, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ t)] at this
  refine ind.height.ge.trans ((Ideal.height_mono (Ideal.span_le.2 (Set.range_subset_iff.2 ind.mem))).trans ?_)
  rw [← IsLocalization.height_under 𝔓.primeCompl, Localization.AtPrime.under_maximalIdeal]

theorem linearIndependent_of_ker_le {Ω Ω' ι σ : Type} [Field Ω] [Field Ω'] [Finite ι] {x : R →+* Ω} {y : R →+* Ω'}
    (hk : RingHom.ker y ≤ RingHom.ker x) {M : ι → σ → R} (h : LinearIndependent Ω fun i s => x (M i s)) :
    LinearIndependent Ω' fun i s => y (M i s) := by
  classical
  have := Fintype.ofFinite ι
  rw [Near.linearIndependent_iff_minor] at h ⊢
  exact h.imp fun e => mt fun he => (x.map_det (.of fun i j => M i (e j))).symm.trans (hk ((y.map_det _).trans he))

theorem exists_der_det_notMem [IsRegularRing R] {ι σ : Type} [Fintype ι] [DecidableEq ι] (D : σ → Derivation ℤ R R) {B : Matrix ι ι R}
    (h : LinearIndependent 𝔓.ResidueField fun (i : ι × ι) s => algebraMap R 𝔓.ResidueField (D s (B i.1 i.2)))
    (hB : B.det ∈ 𝔓) (h𝔓 : 𝔓.height ≤ 3) : ∃ s, D s B.det ∉ 𝔓 := by
  by_contra! hn
  have adj (i j) : B.adjugate i j ∈ 𝔓 := Ideal.algebraMap_residueField_eq_zero.1 <|
    Fintype.linearIndependent_iff.1 h (fun i => algebraMap R _ (B.adjugate i.2 i.1)) (funext fun s => by
      simpa only [Near.der_det, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        using Ideal.algebraMap_residueField_eq_zero.2 (hn s)) (j, i)
  obtain ⟨b, lb, hb⟩ := Near.exists_two_ker_lift hB adj
  obtain ⟨c, lc, hc⟩ := Near.exists_two_ker_lift (𝔓 := 𝔓) (B := Bᵀ) (by simpa) fun i j => by rw [← adjugate_transpose]; exact adj j i
  refine absurd ((card_le_height D (𝔓 := 𝔓) (f := fun a : Fin 2 × Fin 2 => ∑ i, c a.1 i * ∑ j, B i j * b a.2 j)
    (fun a => sum_mem fun i _ => 𝔓.mul_mem_left _ (hb _ _)) ?_).trans h𝔓) (by decide)
  simp only [← Ideal.algebraMap_residueField_eq_zero (I := 𝔓), transpose_apply] at hb hc
  generalize algebraMap R 𝔓.ResidueField = x at *
  have key (a a' s) : x (D s (∑ i, c a i * ∑ j, B i j * b a' j)) =
      ∑ i : ι × ι, x (b a' i.2) * x (c a i.1) * x (D s (B i.1 i.2)) := by
    have : D s (∑ i, c a i * ∑ j, B i j * b a' j) = ∑ j, (∑ i, B i j * c a i) * D s (b a' j) +
        ∑ i, (∑ j, B i j * b a' j) * D s (c a i) + ∑ i, ∑ j, b a' j * c a i * D s (B i j) := by
      simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
      conv_rhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib, Derivation.leibniz, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this, map_add, map_add, map_sum, map_sum]
    simp only [map_mul, hb, hc]
    simp [Fintype.sum_prod_type]
  simp only [key]
  rw [Fintype.linearIndependent_iff] at *
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h lb lc ⊢
  intro g hg a
  refine lb (fun a' => g (a.1, a')) (fun j => lc (fun a => ∑ a', g (a, a') * x (b a' j)) (fun i =>
    h (fun i => ∑ a, (∑ a', g (a, a') * x (b a' i.2)) * x (c a i.1)) (fun s => ?_) (i, j)) a.1) a.2
  rw [← hg s]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]

theorem memAt_of_minimal {A R₀ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsNoetherianRing R] [Algebra A R]
    [Module.Flat A R] [CommRing R₀] [IsRegularRing R₀] (π : R →+* R₀) (hπ : Function.Surjective π)
    (hk : RingHom.ker π = (maximalIdeal A).map (algebraMap A R)) {r : ℕ} (f : Fin r → R) (x : R) (𝔭 : Ideal R₀) [𝔭.IsPrime]
    (hr : ∀ 𝔮 ≤ 𝔭, 𝔮.IsPrime → (∀ i, π (f i) ∈ 𝔮) → r ≤ 𝔮.height)
    (h : ∀ 𝔮 ≤ 𝔭, 𝔮.IsPrime → (∀ i, π (f i) ∈ 𝔮) → 𝔮.height = r → MemAt (𝔮.comap π) (Ideal.span (Set.range f)) x) :
    MemAt (𝔭.comap π) (Ideal.span (Set.range f)) x := by
  have := Near.isCohenMacaulay_of_isRegularRing R₀
  rw [show Ideal.span (Set.range f) = Ideal.ofList (List.ofFn f) from congrArg _ (by ext; simp)] at h ⊢
  exact Near.HasExpectedHeight.memAt_flat hπ hk (fun Q a b c => by simpa using hr Q a b (by simpa using c))
    fun Q a b c d => h Q a b (by simpa using c) (by simpa using d)

theorem conic_height [IsRegularRing R] {ϖ : R} {u v : Fin 2 → R} {M G : Matrix (Fin 2) (Fin 2) R}
    (hmin : 𝔓 ∈ (Ideal.span {ϖ, M 1 1, u 0, u 1, v 0, v 1}).minimalPrimes) (hht : 𝔓.height = 6)
    (h01 : M 0 1 ∉ 𝔓) (h10 : M 1 0 ∉ 𝔓) (hG : G 1 1 ∉ 𝔓) {𝔔 : Ideal R} [𝔔.IsPrime] (h𝔔 : 𝔔 ≤ 𝔓) (hϖ : ϖ ∈ 𝔔)
    (hθ : u ⬝ᵥ M *ᵥ v ∈ 𝔔) (hg : u ⬝ᵥ G *ᵥ v ∈ 𝔔) :
    3 ≤ 𝔔.height ∧ (𝔔.height = 3 → (∀ i, u i ∈ 𝔔) → ∀ i, MemAt 𝔔 (Ideal.span {u ⬝ᵥ M *ᵥ v, u ⬝ᵥ G *ᵥ v}) (u i)) := by
  have := Near.isCohenMacaulay_of_isRegularRing R
  have mem := hmin.1.2
  simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at mem
  let Δ (M G : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) := (M *ᵥ v) 0 * (G *ᵥ v) 1 - (M *ᵥ v) 1 * (G *ᵥ v) 0
  have unit (M G : Matrix (Fin 2) (Fin 2) R) (v) (h1 : M 1 1 ∈ 𝔓) (h2 : M 0 1 ∉ 𝔓) (h3 : G 1 1 ∉ 𝔓) (Q : Ideal R) (le : Q ≤ 𝔓) (hQ : Q.IsPrime)
      (h : Δ M G v ∈ Q) (h0 : v 0 ∈ Q) : v 1 ∈ Q := by
    have : v 1 ^ 2 * (M 0 1 * G 1 1 - M 1 1 * G 0 1) ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h h0 ⊢
      simp only [Δ, mulVec, dotProduct, Fin.sum_univ_two, map_sub, map_add, map_mul, map_pow, h0] at h ⊢
      linear_combination h
    exact hQ.mem_of_pow_mem 2 ((hQ.mem_or_mem this).resolve_right fun k =>
      ‹𝔓.IsPrime›.mul_notMem h2 h3 ((Submodule.sub_mem_iff_left _ (𝔓.mul_mem_right _ h1)).1 (le k)))
  have cram (M G v) (u : Fin 2 → R) : ∀ i, Δ M G v * u i ∈ Ideal.span {u ⬝ᵥ M *ᵥ v, u ⬝ᵥ G *ᵥ v} := by
    simp only [Fin.forall_fin_two, Ideal.mem_span_pair, Δ, dotProduct, Fin.sum_univ_two]
    exact ⟨⟨(G *ᵥ v) 1, -(M *ᵥ v) 1, by ring⟩, ⟨-(G *ᵥ v) 0, (M *ᵥ v) 0, by ring⟩⟩
  have alt (M G v) (u : Fin 2 → R) (n : Δ M G v ∉ 𝔔) (h1 : u ⬝ᵥ M *ᵥ v ∈ 𝔔) (h2 : u ⬝ᵥ G *ᵥ v ∈ 𝔔) (i) : u i ∈ 𝔔 :=
    (‹𝔔.IsPrime›.mem_or_mem (Ideal.span_le.2 (Set.pair_subset h1 h2) (cram M G v u i))).resolve_left n
  have key (l : List R) (n : ℕ) (e : n + l.length = 6) (hl : ∀ a ∈ l, a ∈ 𝔓)
      (h : ∀ Q ≤ 𝔓, Q.IsPrime → 𝔔 ≤ Q → (∀ a ∈ l, a ∈ Q) → M 1 1 ∈ Q ∧ u 0 ∈ Q ∧ u 1 ∈ Q ∧ v 0 ∈ Q ∧ v 1 ∈ Q) : n ≤ 𝔔.height := by
    refine Near.le_height l hl h𝔔 n fun Q a b c d => ?_
    rw [e]
    refine hht.ge.trans (Ideal.height_mono (hmin.2 ⟨b, ?_⟩ a))
    simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨c hϖ, h Q a b c d⟩
  have hv := unit M G v mem.2.1 h01 hG
  have hu := unit Mᵀ Gᵀ u mem.2.1 h10 hG
  constructor
  · by_cases d : Δ M G v ∈ 𝔔
    · by_cases d' : Δ Mᵀ Gᵀ u ∈ 𝔔
      · exact key [M 1 1, u 0, v 0] 3 rfl (by simp [mem]) fun Q a b c => by simp +contextual [hv Q a b (c d), hu Q a b (c d')]
      · have := alt _ _ _ v d' (by rwa [dotProduct_transpose_mulVec]) (by rwa [dotProduct_transpose_mulVec])
        exact key [M 1 1, u 0, u 1] 3 rfl (by simp [mem]) fun Q a b c => by simp [c (this _)]
    · exact key [M 1 1, v 0, v 1] 3 rfl (by simp [mem]) fun Q a b c => by simp [c (alt _ _ _ u d hθ hg _)]
  · refine fun e h i => ⟨_, fun d => ?_, cram M G v u i⟩
    exact absurd ((key [M 1 1, v 0] 4 rfl (by simp [mem]) fun Q a b c => by
      simp +contextual [hv Q a b (c d), c (h _)]).trans e.le) (by decide)

theorem conic [IsRegularRing R] {ϖ : R} {u v : Fin 2 → R} {M G G' N : Matrix (Fin 2) (Fin 2) R}
    (hmin : 𝔓 ∈ (Ideal.span {ϖ, M 1 1, u 0, u 1, v 0, v 1}).minimalPrimes) (hht : 𝔓.height = 6)
    (h01 : M 0 1 ∉ 𝔓) (h10 : M 1 0 ∉ 𝔓) (hG : G 1 1 ∉ 𝔓) (hG' : G' 1 1 ∉ 𝔓)
    (hlink : ∀ 𝔔 ≤ 𝔓, 𝔔.IsPrime → 𝔔.height = 3 → ϖ ∈ 𝔔 → u ⬝ᵥ M *ᵥ v ∈ 𝔔 → (u ⬝ᵥ G *ᵥ v) * (u ⬝ᵥ G' *ᵥ v) ∈ 𝔔 →
      (∃ i, u i ∉ 𝔔) → (∃ i, v i ∉ 𝔔) →
      MemAt 𝔔 (Ideal.span {u ⬝ᵥ M *ᵥ v, (u ⬝ᵥ G *ᵥ v) * (u ⬝ᵥ G' *ᵥ v)}) (u ⬝ᵥ N *ᵥ v)) :
    MemAt 𝔓 (Ideal.span {M 1 1, u 0, u 1, v 0, v 1}) (N 1 1) := by
  have := Near.isCohenMacaulay_of_isRegularRing R
  have pr : 𝔓.IsPrime := ‹_›
  have mem := hmin.1.2
  simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at mem
  have pair (a b : R) : Ideal.ofList [a, b] = Ideal.span {b, a} := congrArg Ideal.span (by ext; simp [or_comm])
  have H : Near.HasExpectedHeight 𝔓 [ϖ, (u ⬝ᵥ G *ᵥ v) * (u ⬝ᵥ G' *ᵥ v), u ⬝ᵥ M *ᵥ v] := fun Q le hQ h => by
    simp only [List.forall_mem_cons] at h
    obtain k | k := hQ.mem_or_mem h.2.1
    exacts [(conic_height hmin hht h01 h10 hG le h.1 h.2.2.1 k).1, (conic_height hmin hht h01 h10 hG' le h.1 h.2.2.1 k).1]
  have prod {Q : Ideal R} (hQ : Q.IsPrime) {θ g g' : R} {u : Fin 2 → R} (h : ∀ i, MemAt Q (Ideal.span {θ, g}) (u i))
      (h' : ∀ i, MemAt Q (Ideal.span {θ, g'}) (u i)) (i) (r : R) (w) : MemAt Q (Ideal.span {θ, g * g'}) (u i * r * (u ⬝ᵥ w)) := by
    obtain ⟨s, hs, k⟩ := h i
    obtain ⟨s', hs', k'⟩ : MemAt Q (Ideal.span {θ, g'}) (u ⬝ᵥ w) := by
      simp only [Near.memAt_iff, dotProduct, map_sum, map_mul] at h' ⊢
      exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (h' i)
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 k
    obtain ⟨a', b', e'⟩ := Ideal.mem_span_pair.1 k'
    exact ⟨s * s', hQ.mul_notMem hs hs', Ideal.mem_span_pair.2 ⟨r * (a * a' * θ + a * b' * g' + a' * b * g), r * b * b', by
      linear_combination r * congrArg₂ (· * ·) e e'⟩⟩
  have main (i j) : MemAt 𝔓 (Ideal.span {u ⬝ᵥ M *ᵥ v, (u ⬝ᵥ G *ᵥ v) * (u ⬝ᵥ G' *ᵥ v)}) (u i * v j * (u ⬝ᵥ N *ᵥ v)) := by
    rw [← pair]
    refine H.memAt mem.1 fun Q le hQ h e => ?_
    simp only [List.forall_mem_cons] at h
    have dot {u : Fin 2 → R} (hu : ∀ i, u i ∈ Q) (w) : u ⬝ᵥ w ∈ Q := sum_mem fun i _ => Q.mul_mem_right _ (hu i)
    rw [pair]
    by_cases hu : ∀ i, u i ∈ Q
    · exact prod hQ ((conic_height hmin hht h01 h10 hG le h.1 (dot hu _) (dot hu _)).2 e hu)
        ((conic_height hmin hht h01 h10 hG' le h.1 (dot hu _) (dot hu _)).2 e hu) _ _ _
    by_cases hv : ∀ i, v i ∈ Q
    · have hm : 𝔓 ∈ (Ideal.span {ϖ, Mᵀ 1 1, v 0, v 1, u 0, u 1}).minimalPrimes := by
        have : ({v 0, v 1, u 0, u 1} : Set R) = {u 0, u 1, v 0, v 1} := by clear * -; ext; simp; tauto
        rwa [this]
      simpa only [dotProduct_transpose_mulVec, mul_comm (v j)] using
        prod hQ ((conic_height (G := Gᵀ) hm hht h10 h01 hG le h.1 (dot hv _) (dot hv _)).2 e hv)
          ((conic_height (G := G'ᵀ) hm hht h10 h01 hG' le h.1 (dot hv _) (dot hv _)).2 e hv) j (u i) (Nᵀ *ᵥ u)
    obtain ⟨s, hs, k⟩ := hlink Q le hQ e h.1 h.2.2.1 h.2.1 (not_forall.1 hu) (not_forall.1 hv)
    exact ⟨s, hs, by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ k⟩
  have key (l : List R) (e : l.length = 2) (hl : ∀ a ∈ l, a ∈ 𝔓) (Q : Ideal R) (le : Q ≤ 𝔓) (_ : Q.IsPrime)
      (h : ∀ a ∈ ({ϖ, M 1 1, u 0, u 1, v 0, v 1} : Set R), a ∈ Q ∨ a ∈ l) : (4 : ℕ) ≤ Q.height := by
    refine Near.le_height l hl le 4 fun Q a b c d => ?_
    rw [e]
    exact hht.ge.trans (Ideal.height_mono (hmin.2 ⟨b, Ideal.span_le.2 fun x hx => (h x hx).elim (c ·) (d x)⟩ a))
  have H1 : Near.HasExpectedHeight 𝔓 [u 0, u 1, v 0, v 1] := fun Q le hQ h => by
    simp only [List.forall_mem_cons] at h
    exact key [ϖ, M 1 1] rfl (by simp [mem]) Q le hQ (by simp [h])
  have H2 : Near.HasExpectedHeight 𝔓 [(u 1 * v 1) ^ 2, M 1 1, u 0, v 0] := fun Q le hQ h => by
    simp only [List.forall_mem_cons] at h
    obtain k | k := hQ.mem_or_mem (hQ.mem_of_pow_mem 2 h.1)
    exacts [key [ϖ, v 1] rfl (by simp [mem]) Q le hQ (by simp [h, k]), key [ϖ, u 1] rfl (by simp [mem]) Q le hQ (by simp [h, k])]
  simp only [MemAt, Ideal.mem_span_pair] at main
  obtain ⟨s, hs, a, B, e⟩ := main 1 1
  obtain ⟨s', hs', a', B', e'⟩ := main 0 1
  obtain ⟨t, ht, k⟩ := (H.tail mem.1).cancel (s' * u 0 * B - s * u 1 * B') (by
    rw [Ideal.ofList_singleton, Ideal.mem_span_singleton]
    exact ⟨s * u 1 * a' - s' * u 0 * a, by linear_combination s' * u 0 * e - s * u 1 * e'⟩)
  rw [Ideal.ofList_singleton, Ideal.mem_span_singleton] at k
  obtain ⟨c, k⟩ := k
  have test {l : List R} {x : R} (h : ∀ (S : Type) [CommRing S] (φ : R →+* S), (∀ a ∈ l, φ a = 0) → φ x = 0) : x ∈ Ideal.ofList l :=
    Ideal.Quotient.eq_zero_iff_mem.1 (h _ _ fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ha))
  obtain ⟨t₁, ht₁, k₁⟩ := H1.cancel (t * s' * B) (test fun S _ φ h => by
    simp only [List.forall_mem_cons] at h
    have := congrArg φ k
    simp only [mulVec, dotProduct, Fin.sum_univ_two, map_sub, map_add, map_mul, h.1, h.2.1, h.2.2.1] at this ⊢
    linear_combination this)
  obtain ⟨t₂, ht₂, k₂⟩ := H2.cancel (s * N 1 1 - B * G 1 1 * G' 1 1) (test fun S _ φ h => by
    simp only [List.forall_mem_cons] at h
    have := congrArg φ e
    simp only [mulVec, dotProduct, Fin.sum_univ_two, map_sub, map_add, map_mul, map_pow, h.1, h.2.1, h.2.2.1] at this ⊢
    linear_combination -this)
  have l₁ : Ideal.ofList [u 1, v 0, v 1] ≤ Ideal.span {M 1 1, u 0, u 1, v 0, v 1} := Ideal.span_mono (by simp [Set.subset_def])
  have l₂ : Ideal.ofList [M 1 1, u 0, v 0] ≤ Ideal.span {M 1 1, u 0, u 1, v 0, v 1} := Ideal.span_mono (by simp [Set.subset_def])
  refine ⟨t₁ * t * s' * t₂ * s, by simp [pr.mul_mem_iff_mem_or_mem, hs, hs', ht, ht₁, ht₂], ?_⟩
  convert add_mem (Ideal.mul_mem_left _ (t₂ * G 1 1 * G' 1 1) (l₁ k₁)) (Ideal.mul_mem_left _ (t₁ * t * s') (l₂ k₂)) using 1
  ring

theorem not_dvd_of_slope {p : ℕ} [Fact p.Prime] {κ σ : Type} [Field κ] [CharP κ p] [Finite σ] {f z : MvPowerSeries σ κ}
    (hz : z ≠ 0) (hF : MvPowerSeries.map (frobenius κ p) z = z) (h0 : MvPowerSeries.constantCoeff f = 0)
    (h : ∀ k > 0, LinearIndependent κ ![fun i => MvPowerSeries.coeff (Finsupp.single i 1) f,
      fun i => MvPowerSeries.coeff (Finsupp.single i 1) f ^ p ^ k]) : ¬ f ∣ z := by
  classical
  intro d
  have := RegularLocalRings.isDomain (MvPowerSeries σ κ)
  have := RegularLocalRings.ufd (MvPowerSeries σ κ)
  obtain ⟨t, ht⟩ : ∃ t, MvPowerSeries.coeff (Finsupp.single t 1) f ≠ 0 := Function.ne_iff.1 ((h 1 one_pos).ne_zero 0)
  let F (k : ℕ) := MvPowerSeries.map (σ := σ) (iterateFrobenius κ p k)
  have co (k n g) : MvPowerSeries.coeff n (F k g) = MvPowerSeries.coeff n g ^ p ^ k := rfl
  have fix (k) : F k z = z := by
    ext n
    rw [co, ← iterate_frobenius]
    exact Function.iterate_fixed (congrArg (MvPowerSeries.coeff n) hF) k
  have irr (k) : Irreducible (F k f) := by
    refine ⟨by simp [MvPowerSeries.isUnit_iff_constantCoeff, F, h0], fun a b e => ?_⟩
    simp only [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    by_contra! n
    simpa [co, Near.coeff_one_mul, n, ht] using congrArg (MvPowerSeries.coeff (Finsupp.single t 1)) e
  choose q hq ha using fun k => UniqueFactorizationMonoid.exists_mem_factors_of_dvd hz (irr k) (fix k ▸ map_dvd (F k) d)
  obtain ⟨i, j, lt, e⟩ := (UniqueFactorizationMonoid.factors z).finite_toSet.exists_lt_map_eq_of_forall_mem (f := q) hq
  obtain ⟨w, hw⟩ := ((ha i).trans (e ▸ (ha j).symm)).dvd
  obtain ⟨k, hk, rfl⟩ : ∃ k > 0, j = k + i := ⟨j - i, by omega, by omega⟩
  have c (s) : iterateFrobenius κ p i (MvPowerSeries.coeff (Finsupp.single s 1) f ^ p ^ k) =
      iterateFrobenius κ p i (MvPowerSeries.coeff (Finsupp.single s 1) f) * MvPowerSeries.constantCoeff w := by
    have := congrArg (MvPowerSeries.coeff (Finsupp.single s 1)) hw
    rwa [Near.coeff_one_mul, co, co, MvPowerSeries.constantCoeff_map, h0, map_zero, zero_mul, zero_add, pow_add, pow_mul] at this
  refine ht (LinearIndependent.pair_iff.1 (h k hk) (-MvPowerSeries.coeff (Finsupp.single t 1) f ^ p ^ k) _
    (funext fun s => (iterateFrobenius κ p i).injective ?_)).2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_neg, c, Pi.zero_apply, map_zero]
  ring

end ArtinAllFields.BaseChange₃
