module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Atlas.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Projective

variable {R K ι κ θ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]

omit [CharZero K] in
theorem isLocalization_away (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) :
    IsLocalization.Away h (away K h) := by
  have hK : algebraMap R K h ≠ 0 := fun e => hh (hinj (by rw [e, map_zero]))
  have hmem : (algebraMap R K h)⁻¹ ∈ away K h := Algebra.subset_adjoin rfl
  have key : ∀ x ∈ away K h, ∃ (n : ℕ) (a : R), x * algebraMap R K h ^ n = algebraMap R K a := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ hK, map_one]⟩
    | algebraMap r => exact ⟨0, r, by rw [pow_zero, mul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨k, b, hb⟩ := hy
      refine ⟨n + k, a * h ^ k + b * h ^ n, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨k, b, hb⟩ := hy
      refine ⟨n + k, a * b, ?_⟩
      rw [map_mul, ← ha, ← hb]
      ring
  refine IsLocalization.Away.mk h ?_ ?_ ?_
  · refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
    change algebraMap R K h * (algebraMap R K h)⁻¹ = 1
    exact mul_inv_cancel₀ hK
  · rintro ⟨x, hx⟩
    obtain ⟨n, a, ha⟩ := key x hx
    exact ⟨n, a, Subtype.ext ha⟩
  · intro a b hab
    refine ⟨0, ?_⟩
    rw [hinj (congrArg Subtype.val hab)]

omit [CharZero K] in
private theorem piece_le_span_monomialOf (B : Type) [CommRing B] [Algebra B K] (y : ι → K) (m : ℕ) :
    piece B y m ≤ Submodule.span B (Set.range (monomialOf (m := m) y)) := by
  induction m with
  | zero =>
    rw [piece, pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨Fin.elim0, by simp [monomialOf]⟩
  | succ m ih =>
    rw [piece, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [monomialOf, Fin.prod_univ_castSucc]⟩

omit [CharZero K] in
private theorem exists_coordinates (B : Type) [CommRing B] [Algebra B K] [Fintype ι] (y : ι → K) (m : ℕ)
    [Module.Projective B (piece B y m)] :
    ∃ s : piece B y m →ₗ[B] ((Fin m → ι) → B),
      ∀ u, ∑ γ, s u γ • (⟨monomialOf y γ, monomialOf_mem_piece B y γ⟩ : piece B y m) = u := by
  let f := Fintype.linearCombination B
    (fun γ : Fin m → ι => (⟨monomialOf y γ, monomialOf_mem_piece B y γ⟩ : piece B y m))
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (piece_le_span_monomialOf B y m hu)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [f, Fintype.linearCombination_apply] using hc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, fun u => by simpa [f, Fintype.linearCombination_apply] using LinearMap.congr_fun hs u⟩

private def KillsRelations [Fintype ι] (y : ι → K) (m : ℕ) (v : (Fin m → ι) → R) : Prop :=
  ∀ b : (Fin m → ι) → R, ∑ γ, algebraMap R K (b γ) * monomialOf y γ = 0 → ∑ γ, b γ * v γ = 0

omit [CharZero K] in
private theorem exists_pow_mul_eq_algebraMap {α : Type} [Fintype α] (hinj : Function.Injective (algebraMap R K)) {h : R}
    (hh : h ≠ 0) (f : α → away K h) :
    ∃ (e : ℕ) (r : α → R), ∀ a, algebraMap R K (r a) = algebraMap R K h ^ e * f a := by
  have := isLocalization_away hinj hh
  obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h) Finset.univ f
  choose r hr using fun a => he a (Finset.mem_univ a)
  exact ⟨e, r, fun a => by simpa [Algebra.smul_def] using congrArg Subtype.val (hr a)⟩

omit [CharZero K] in
private theorem sum_mul_eq_zero_of_killsRelations [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R}
    (hh : h ≠ 0) {y : ι → K} {m : ℕ} {v : (Fin m → ι) → R} (hv : KillsRelations y m v)
    (b : (Fin m → ι) → away K h) (hb : ∑ γ, (b γ : K) * monomialOf y γ = 0) :
    ∑ γ, (b γ : K) * algebraMap R K (v γ) = 0 := by
  rw [KillsRelations] at hv
  obtain ⟨e, r, hr'⟩ := exists_pow_mul_eq_algebraMap hinj hh b
  have hK : algebraMap R K h ^ e ≠ 0 := pow_ne_zero _ fun e => hh (hinj (by rw [e, map_zero]))
  have h1 : ∑ γ, r γ * v γ = 0 := hv r (by
    simp_rw [hr', mul_assoc, ← Finset.mul_sum, hb, mul_zero])
  have h2 : algebraMap R K h ^ e * ∑ γ, (b γ : K) * algebraMap R K (v γ) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, ← hr', ← map_mul, ← map_sum, h1, map_zero]
  exact (mul_eq_zero.1 h2).resolve_left hK

private def formOfValues {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    (s : piece B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) : piece B y m →ₗ[B] B :=
  ∑ δ, algebraMap R B (v δ) • (LinearMap.proj δ ∘ₗ s)

omit [CharZero K] [Algebra R K] in
private theorem formOfValues_apply {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K}
    {m : ℕ} (s : piece B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) (u : piece B y m) :
    formOfValues s v u = ∑ δ, algebraMap R B (v δ) * s u δ := by
  simp [formOfValues, LinearMap.sum_apply, Algebra.smul_def]

omit [CharZero K] in
private theorem formOfValues_monomialOf [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m : ℕ} {s : piece (away K h) y m →ₗ[away K h] ((Fin m → ι) → away K h)}
    (hs : ∀ u, ∑ γ, s u γ • (⟨monomialOf y γ, monomialOf_mem_piece _ y γ⟩ : piece (away K h) y m) = u)
    {v : (Fin m → ι) → R} (hv : KillsRelations y m v) (γ : Fin m → ι) :
    formOfValues s v ⟨monomialOf y γ, monomialOf_mem_piece _ y γ⟩ = algebraMap R _ (v γ) := by
  classical
  set x := s ⟨monomialOf y γ, monomialOf_mem_piece _ y γ⟩ with hx
  have h1 : ∑ δ, (x δ : K) * monomialOf y δ = monomialOf y γ := by
    have := congrArg Subtype.val (hs ⟨monomialOf y γ, monomialOf_mem_piece _ y γ⟩)
    simpa [Algebra.smul_def] using this
  have h2 := sum_mul_eq_zero_of_killsRelations hinj hh hv (x - Pi.single γ 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, h1, Pi.single_apply, apply_ite (fun z : away K h => (z : K))])
  apply Subtype.ext
  rw [formOfValues_apply]
  have h3 : ∀ δ, (((x - Pi.single γ (1 : away K h)) : (Fin m → ι) → away K h) δ : K) =
      x δ - if δ = γ then 1 else 0 := by
    intro δ
    by_cases e : δ = γ <;> simp [e]
  simp only [h3, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_eq_zero] at h2
  simpa [mul_comm] using h2

omit [Algebra R K] in
private theorem eq_zero_of_sum_eq_zero (σ : K →+* K) (e : ℕ) (x : ℕ → K) (hx : ∀ d, σ (x d) = 2 ^ (d + e) * x d)
    (D : ℕ) (hs : ∑ d ∈ Finset.range D, x d = 0) : ∀ d ∈ Finset.range D, x d = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨d₀, hd₀, hx₀⟩ := hne
  set S := (Finset.range D).filter fun d => x d ≠ 0 with hS
  have hsum : ∑ d ∈ S, x d = 0 := by rw [hS, Finset.sum_filter_ne_zero]; exact hs
  have hinj : Function.Injective fun d : S => (2 : ℚ) ^ ((d : ℕ) + e) := by
    intro a b hab
    have : ((2 ^ ((a : ℕ) + e) : ℕ) : ℚ) = ((2 ^ ((b : ℕ) + e) : ℕ) : ℚ) := by
      push_cast
      exact hab
    exact Subtype.ext (Nat.add_right_cancel (Nat.pow_right_injective le_rfl (Nat.cast_injective this)))
  have hli : LinearIndependent ℚ fun d : S => x d :=
    Module.End.eigenvectors_linearIndependent' σ.toRatAlgHom.toLinearMap _ hinj _ fun d =>
      Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by
        rw [AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply, hx, Rat.smul_def]
        push_cast
        rfl), (Finset.mem_filter.1 d.2).2⟩
  have h1 := Fintype.linearIndependent_iff.1 hli (fun _ => 1) (by
    simp only [one_smul]
    rw [Finset.sum_coe_sort S x]
    exact hsum) ⟨d₀, Finset.mem_filter.2 ⟨hd₀, hx₀⟩⟩
  exact one_ne_zero h1

omit [CharZero K] in
private theorem exists_components (σ : K →+* K) (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (r : R) : ∃ c : ℕ → R, (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧
      ∃ D, (∀ d, D ≤ d → c d = 0) ∧ r = ∑ d ∈ Finset.range D, c d := by
  obtain ⟨D, c, hc, hr⟩ := hR r
  refine ⟨fun d => if d < D then c d else 0, fun d => ?_, D, fun d hd => by simp [not_lt.2 hd], ?_⟩
  · dsimp only
    split_ifs
    · exact hc d
    · simp
  · rw [hr]
    exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.1 hd]

private theorem sum_range_eq_of_le {c : ℕ → R} {D D' : ℕ} (hc : ∀ d, D ≤ d → c d = 0) (h : D ≤ D') :
    ∑ d ∈ Finset.range D', c d = ∑ d ∈ Finset.range D, c d :=
  (Finset.sum_subset (Finset.range_subset_range.2 h) fun d _ hd =>
    hc d (not_lt.1 fun h' => hd (Finset.mem_range.2 h'))).symm

omit [CharZero K] in
private theorem scale_monomialOf (σ : K →+* K) {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ} (γ : Fin m → ι) :
    σ (monomialOf y γ) = monomialOf y γ := by
  simp [monomialOf, map_prod, hy]

private theorem sum_component_mul_eq_zero [Fintype ι] (σ : K →+* K) {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ}
    {b : (Fin m → ι) → R} (c : (Fin m → ι) → ℕ → R)
    (hc : ∀ γ d, σ (algebraMap R K (c γ d)) = 2 ^ d * algebraMap R K (c γ d)) {D : ℕ}
    (hcD : ∀ γ d, D ≤ d → c γ d = 0) (hb : ∀ γ, b γ = ∑ d ∈ Finset.range D, c γ d)
    (hrel : ∑ γ, algebraMap R K (b γ) * monomialOf y γ = 0) (d : ℕ) :
    ∑ γ, algebraMap R K (c γ d) * monomialOf y γ = 0 := by
  by_cases hd : d < D
  · refine eq_zero_of_sum_eq_zero σ 0 (fun d => ∑ γ, algebraMap R K (c γ d) * monomialOf y γ) (fun d => ?_) D
      ?_ d (Finset.mem_range.2 hd)
    · simp_rw [map_sum, map_mul, hc, scale_monomialOf σ hy, add_zero, Finset.mul_sum, mul_assoc]
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, ← hb]
      exact hrel
  · simp [hcD _ _ (not_lt.1 hd)]

private theorem killsRelations_component [Fintype ι] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ} {w : (Fin m → ι) → R} (hw : KillsRelations y m w)
    (c : (Fin m → ι) → ℕ → R) (hc : ∀ γ d, σ (algebraMap R K (c γ d)) = 2 ^ d * algebraMap R K (c γ d))
    {D : ℕ} (hcD : ∀ γ d, D ≤ d → c γ d = 0) (hwc : ∀ γ, w γ = ∑ d ∈ Finset.range D, c γ d) (d : ℕ) :
    KillsRelations y m fun γ => c γ d := by
  intro b hb
  by_cases hd : d < D
  swap
  · simp [hcD _ _ (not_lt.1 hd)]
  choose cb hcb E hE hbE using fun γ => exists_components σ hR (b γ)
  set E' := Finset.univ.sup E
  have hbE' : ∀ γ, b γ = ∑ e ∈ Finset.range E', cb γ e := fun γ => by
    rw [hbE γ, sum_range_eq_of_le (hE γ) (Finset.le_sup (Finset.mem_univ γ))]
  have he : ∀ e, ∑ γ, cb γ e * c γ d = 0 := by
    intro e
    have hrel := sum_component_mul_eq_zero σ hy cb hcb (fun γ e' he' => hE γ e' ((Finset.le_sup
      (Finset.mem_univ γ)).trans he')) hbE' hb e
    have hk := hw _ hrel
    refine hinj ?_
    rw [map_zero]
    refine eq_zero_of_sum_eq_zero σ e (fun d' => algebraMap R K (∑ γ, cb γ e * c γ d')) (fun d' => ?_) D ?_ d
      (Finset.mem_range.2 hd)
    · rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_mul, map_mul, hcb, hc, pow_add]
      ring
    · rw [← map_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← hwc]
      rw [hk, map_zero]
  calc ∑ γ, b γ * c γ d = ∑ γ, ∑ e ∈ Finset.range E', cb γ e * c γ d := by simp_rw [hbE', Finset.sum_mul]
    _ = 0 := by rw [Finset.sum_comm]; simp [he]

omit [CharZero K] in
private theorem killsRelations_coordinates [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R}
    {y : ι → K} {m : ℕ} (s : piece (away K h) y m →ₗ[away K h] ((Fin m → ι) → away K h)) (e : ℕ)
    (r : (Fin m → ι) → (Fin m → ι) → R)
    (hr : ∀ γ δ, algebraMap R K (r γ δ) =
      algebraMap R K h ^ e * (s ⟨monomialOf y δ, monomialOf_mem_piece _ y δ⟩ γ : K))
    (γ : Fin m → ι) : KillsRelations y m (r γ) := by
  intro b hb
  have h0 : ∑ δ, algebraMap R (away K h) (b δ) •
      (⟨monomialOf y δ, monomialOf_mem_piece _ y δ⟩ : piece (away K h) y m) = 0 :=
    Subtype.ext (by simpa [Algebra.smul_def] using hb)
  have h1 := congrArg (fun u => (s u γ : K)) h0
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, map_zero, Pi.zero_apply] at h1
  refine hinj ?_
  rw [map_sum, map_zero]
  simp_rw [map_mul, hr, mul_left_comm _ (algebraMap R K h ^ e), ← Finset.mul_sum]
  simp only [smul_eq_mul] at h1
  have h2 : ∑ δ, algebraMap R K (b δ) * (s ⟨monomialOf y δ, monomialOf_mem_piece _ y δ⟩ γ : K) = 0 := by
    simpa using h1
  rw [h2, mul_zero]

omit [CharZero K] in
private theorem sum_padded_forms [Fintype ι] [Fintype θ] {h : R} (hK : algebraMap R K h ≠ 0) {y : ι → K} {m : ℕ}
    (s : piece (away K h) y m →ₗ[away K h] ((Fin m → ι) → away K h))
    (hs : ∀ u, ∑ γ, s u γ • (⟨monomialOf y γ, monomialOf_mem_piece _ y γ⟩ : piece (away K h) y m) = u)
    (e : ℕ) (r : (Fin m → ι) × (Fin m → ι) → R)
    (hr : ∀ p, algebraMap R K (r p) =
      algebraMap R K h ^ e * (s ⟨monomialOf y p.2, monomialOf_mem_piece _ y p.2⟩ p.1 : K))
    (D : ℕ) (c : (Fin m → ι) × (Fin m → ι) → ℕ → R) (hrD : ∀ p, r p = ∑ d ∈ Finset.range D, c p d)
    (t : θ → R) (w : Fin D → θ → away K h)
    (hw : ∀ d : Fin D, ∑ a, (w d a : K) * algebraMap R K (t a) ^ (D - (d : ℕ)) = 1)
    (u : piece (away K h) y m) :
    (u : K) = ∑ γ, ∑ d : Fin D, ∑ a, (formOfValues s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) *
      ((algebraMap R K h)⁻¹ ^ e * w d a) * monomialOf y γ := by
  have hq : (algebraMap R K h)⁻¹ ^ e * algebraMap R K h ^ e = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hK)]
  have hlin : ∀ γ, ∑ δ, (s u δ : K) * (s ⟨monomialOf y δ, monomialOf_mem_piece _ y δ⟩ γ : K) = s u γ := by
    intro γ
    have := congrArg (fun x => (s x γ : K)) (hs u)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa using this
  have hfin : ∑ γ, (s u γ : K) * monomialOf y γ = u := by
    simpa [Algebra.smul_def] using congrArg Subtype.val (hs u)
  have hγ : ∀ γ, ∑ d : Fin D, ∑ a, (formOfValues s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) *
      ((algebraMap R K h)⁻¹ ^ e * w d a) = s u γ := by
    intro γ
    have hX : ∀ (d : Fin D) a, (formOfValues s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) =
        algebraMap R K (t a) ^ (D - (d : ℕ)) * ∑ δ, algebraMap R K (c (γ, δ) d) * s u δ := by
      intro d a
      rw [formOfValues_apply]
      simp [Finset.mul_sum, mul_assoc]
    calc _ = ∑ d : Fin D, (algebraMap R K h)⁻¹ ^ e * ∑ δ, algebraMap R K (c (γ, δ) d) * s u δ := by
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [hX]
          rw [← mul_one ((algebraMap R K h)⁻¹ ^ e * _), ← hw d, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = (algebraMap R K h)⁻¹ ^ e * ∑ δ, algebraMap R K (r (γ, δ)) * s u δ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [← Finset.sum_mul, hrD (γ, δ), map_sum]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun d => algebraMap R K (c (γ, δ) d)) D
      _ = ∑ δ, (s u δ : K) * (s ⟨monomialOf y δ, monomialOf_mem_piece _ y δ⟩ γ : K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [hr (γ, δ)]
          linear_combination (s u δ * s ⟨monomialOf y δ, monomialOf_mem_piece _ y δ⟩ γ : K) * hq
      _ = _ := hlin γ
  rw [← hfin]
  simp_rw [← Finset.sum_mul, hγ]

omit [Algebra R K] in
private theorem exists_sum_mul_pow_eq_one {A : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (hspan : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ w : θ → A, ∑ a, w a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ hspan n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)

omit [CharZero K] in
private theorem inv_pow_mem_away (h : R) (e : ℕ) : (algebraMap R K h)⁻¹ ^ e ∈ away K h := by
  have hmem : (algebraMap R K h)⁻¹ ∈ away K h := Algebra.subset_adjoin rfl
  exact pow_mem hmem e

omit [CharZero K] in
private theorem exists_padded_split [Fintype ι] [Fintype θ] {h : R} (hK : algebraMap R K h ≠ 0) {y : ι → K} {m : ℕ}
    (s : piece (away K h) y m →ₗ[away K h] ((Fin m → ι) → away K h))
    (hs : ∀ u, ∑ γ, s u γ • (⟨monomialOf y γ, monomialOf_mem_piece _ y γ⟩ : piece (away K h) y m) = u)
    (e : ℕ) (r : (Fin m → ι) × (Fin m → ι) → R)
    (hr : ∀ p, algebraMap R K (r p) =
      algebraMap R K h ^ e * (s ⟨monomialOf y p.2, monomialOf_mem_piece _ y p.2⟩ p.1 : K))
    (D : ℕ) (c : (Fin m → ι) × (Fin m → ι) → ℕ → R) (hrD : ∀ p, r p = ∑ d ∈ Finset.range D, c p d)
    (t : θ → R) (hspan : Ideal.span (Set.range fun a => algebraMap R (away K h) (t a)) = ⊤) :
    ∃ sT : (Fin m → ι) × Fin D × θ → piece (away K h) y m, ∀ u,
      u = ∑ x, formOfValues s (fun δ => t x.2.2 ^ (D - (x.2.1 : ℕ)) * c (x.1, δ) x.2.1) u • sT x := by
  choose w hw using fun d : Fin D => exists_sum_mul_pow_eq_one _ hspan (D - (d : ℕ))
  have hw' : ∀ d : Fin D, ∑ a, (w d a : K) * algebraMap R K (t a) ^ (D - (d : ℕ)) = 1 := fun d => by
    simpa using congrArg Subtype.val (hw d)
  refine ⟨fun x => (⟨(algebraMap R K h)⁻¹ ^ e, inv_pow_mem_away h e⟩ * w x.2.1 x.2.2) •
    ⟨monomialOf y x.1, monomialOf_mem_piece _ y x.1⟩, fun u => ?_⟩
  apply Subtype.ext
  rw [sum_padded_forms hK s hs e r hr D c hrD t w hw' u, Fintype.sum_prod_type, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_prod_type, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem exists_homogeneous_forms [Fintype ι] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K))
    (σ : K →+* K) (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, σ (y a) = y a) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (hspan : ∀ i, Ideal.span (Set.range fun a => algebraMap R (away K (h i)) (t a)) = ⊤) (m : ℕ)
    (hp : ∀ i, Module.Projective (away K (h i)) (piece (away K (h i)) y m)) :
    ∃ (n d : ℕ) (v : Fin n → (Fin m → ι) → R)
      (l : ∀ i, Fin n → piece (away K (h i)) y m →ₗ[away K (h i)] away K (h i)),
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨monomialOf y γ, monomialOf_mem_piece _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      ∀ i, ∃ s : Fin n → piece (away K (h i)) y m, ∀ u, u = ∑ j, l i j u • s j := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite θ
  choose s hs using fun i => by
    haveI := hp i
    exact exists_coordinates (away K (h i)) y m
  choose e r hr using fun i => exists_pow_mul_eq_algebraMap hinj (hh i)
    fun p : (Fin m → ι) × (Fin m → ι) => s i ⟨monomialOf y p.2, monomialOf_mem_piece _ y p.2⟩ p.1
  have hk : ∀ i γ, KillsRelations y m fun δ => r i (γ, δ) :=
    fun i γ => killsRelations_coordinates hinj (s i) (e i) (fun γ δ => r i (γ, δ)) (fun γ δ => hr i (γ, δ)) γ
  choose c hc Dc hDc hrc using fun p : κ × (Fin m → ι) × (Fin m → ι) => exists_components σ hR (r p.1 p.2)
  set D := Finset.univ.sup Dc with hD
  have hDc' : ∀ p d, D ≤ d → c p d = 0 := fun p d hd => hDc p d ((Finset.le_sup (Finset.mem_univ p)).trans hd)
  have hrD : ∀ p, r p.1 p.2 = ∑ d ∈ Finset.range D, c p d := fun p => by
    rw [hrc p, sum_range_eq_of_le (hDc p) (Finset.le_sup (Finset.mem_univ p))]
  have hkc : ∀ i γ d, KillsRelations y m fun δ => c (i, γ, δ) d := fun i γ d =>
    killsRelations_component hinj σ hR hy (hk i γ) (fun δ d => c (i, γ, δ) d) (fun δ d => hc _ d)
      (fun δ d hd => hDc' _ d hd) (fun δ => hrD (i, γ, δ)) d
  let T := κ × (Fin m → ι) × Fin D × θ
  let vT : T → (Fin m → ι) → R := fun x δ => t x.2.2.2 ^ (D - x.2.2.1) * c (x.1, x.2.1, δ) x.2.2.1
  have hvT : ∀ x, KillsRelations y m (vT x) := by
    intro x b hb
    have := hkc x.1 x.2.1 x.2.2.1 b hb
    simp only [vT, mul_left_comm _ (t x.2.2.2 ^ _), ← Finset.mul_sum, this, mul_zero]
  have hdeg : ∀ x γ, σ (algebraMap R K (vT x γ)) = 2 ^ D * algebraMap R K (vT x γ) := by
    intro x γ
    simp only [vT, map_mul, map_pow, ht, hc, mul_pow]
    rw [show (2 : K) ^ D = 2 ^ (D - x.2.2.1) * 2 ^ (x.2.2.1 : ℕ) by
      rw [← pow_add, Nat.sub_add_cancel x.2.2.1.2.le]]
    ring
  let eT := Fintype.equivFin T
  refine ⟨Fintype.card T, D, fun j => vT (eT.symm j), fun i j => formOfValues (s i) (vT (eT.symm j)),
    fun j γ => hdeg _ γ, fun i j γ => formOfValues_monomialOf hinj (hh i) (hs i) (hvT _) γ, fun i => ?_⟩
  have hK : algebraMap R K (h i) ≠ 0 := fun e => hh i (hinj (by rw [e, map_zero]))
  obtain ⟨sT, hsT⟩ := exists_padded_split hK (s i) (hs i) (e i) (r i) (hr i) D (fun p => c (i, p))
    (fun p => hrD (i, p)) t (hspan i)
  refine ⟨fun j => if (eT.symm j).1 = i then sT (eT.symm j).2 else 0, fun u0 => ?_⟩
  rw [Equiv.sum_comp eT.symm (fun x => formOfValues (s i) (vT x) u0 • if x.1 = i then sT x.2 else 0),
    Fintype.sum_prod_type, Fintype.sum_eq_single i fun i' hi' => Finset.sum_eq_zero fun x _ => by simp [hi']]
  refine (hsT u0).trans (Finset.sum_congr rfl fun x _ => ?_)
  simp [vT]

end AbcNumberFields.ThetaHeights
