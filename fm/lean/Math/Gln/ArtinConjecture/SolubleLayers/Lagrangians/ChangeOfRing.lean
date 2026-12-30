import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Pfaffian
set_option linter.unusedSectionVars false
namespace ArtinSoluble.T
open Finset
variable {ι A A' : Type} [LinearOrder ι] [CommRing A] [CommRing A'] {P P' F : Finset ι → A} {n r d : ℕ}

lemma IsSystem.map (h : IsSystem P) (f : A →+* A') : IsSystem (f ∘ P) := fun J hJ => by simp [h J hJ]
lemma Wick.map (h : Wick P) (f : A →+* A') : Wick (f ∘ P) := fun Q a b q c => by simpa using congrArg f (h Q a b q c)
lemma Within.map (h : Within r P' P) (f : A →+* A') : Within r (f ∘ P') (f ∘ P) :=
  fun Q a b => by simpa using congrArg f (h Q a b)

def rescale (a : A) (c : ι → A) (P : Finset ι → A) (J : Finset ι) : A := a * (∏ q ∈ J, c q) * P J
lemma rescale_one (a : A) (P : Finset ι → A) : rescale a 1 P = a • P := by ext; simp [rescale]
lemma sum_rescale (a a' : A) (c : ι → A) (Q : Finset ι) (s : Finset ι → Prop) [DecidablePred s] :
    ∑ J ∈ Q.powerset with s J, sg Q J • (rescale a' c P' (Q \ J) * rescale a c P J) =
      (a * a' * ∏ q ∈ Q, c q) * ∑ J ∈ Q.powerset with s J, sg Q J • (P' (Q \ J) * P J) := by
  rw [mul_sum]; refine sum_congr rfl fun J hJ => ?_
  rw [← prod_sdiff (mem_powerset.1 (mem_filter.1 hJ).1)]; simp [rescale]; ring
lemma Wick.rescale (h : Wick P) (a : A) (c : ι → A) : Wick (rescale a c P) :=
  fun Q x y q z => by rw [sum_rescale, h Q x y q z, mul_zero]
lemma Within.rescale (h : Within r P' P) (a' a : A) (c : ι → A) : Within r (rescale a' c P') (rescale a c P) :=
  fun Q x y => by rw [sum_rescale, h Q x y, mul_zero]
lemma IsSystem.smul (h : IsSystem P) (a : A) : IsSystem (a • P) := fun J hJ => by simp [h J hJ]
lemma Wick.smul (h : Wick P) (a : A) : Wick (a • P) := rescale_one a P ▸ h.rescale a 1
lemma Within.smul (h : Within r P' P) (a' a : A) : Within r (a' • P') (a • P) := by
  simpa only [rescale_one] using h.rescale a' a 1
lemma Wick.of_smul {a : A} (h : Wick (a • P)) (ha : ∀ x, a * x = 0 → x = 0) : Wick P := fun Q x y q z => by
  have := h Q x y q z
  rw [← rescale_one, sum_rescale] at this
  exact ha _ (ha _ (by simpa [mul_assoc] using this))
lemma Within.of_smul {a a' : A} (h : Within r (a' • P') (a • P)) (ha' : ∀ x, a' * x = 0 → x = 0)
    (ha : ∀ x, a * x = 0 → x = 0) : Within r P' P := fun Q x y => by
  have := h Q x y
  rw [← rescale_one, ← rescale_one, sum_rescale] at this
  exact ha' _ (ha _ (by simpa [mul_assoc] using this))

lemma red_eq_zero {x : A} : red n x = 0 ↔ (n : A) ∣ x := Ideal.Quotient.eq_zero_iff_dvd _ _
lemma red_smul (a : A) (P : Finset ι → A) : red n ∘ (a • P) = red n a • (red n ∘ P) := rfl
def redMap (n : ℕ) (f : A →+* A') : A ⧸ Ideal.span {(n : A)} →+* A' ⧸ Ideal.span {(n : A')} :=
  Ideal.quotientMap _ f (by simp [Ideal.span_le])

lemma KatzPair.map (h : KatzPair n r P P') (f : A →+* A') : KatzPair n r (f ∘ P) (f ∘ P') :=
  ⟨h.sys.map f, h.sys'.map f, h.wick.map (redMap n f), h.wick'.map (redMap n f), h.rank.map (redMap n f)⟩
lemma KatzPair.smul (h : KatzPair n r P P') (a a' : A) : KatzPair n r (a • P) (a' • P') :=
  ⟨h.sys.smul a, h.sys'.smul a', h.wick.smul (red n a), h.wick'.smul (red n a'), h.rank.smul (red n a') (red n a)⟩
lemma Triple.map (h : Triple n r d P P' F) (f : A →+* A') : Triple n r d (f ∘ P) (f ∘ P') (f ∘ F) :=
  ⟨h.toKatzPair.map f, h.sysF.map f, h.cross.map (redMap n f), h.cross'.map (redMap n f)⟩
lemma Triple.smul (h : Triple n r d P P' F) (a a' b : A) : Triple n r d (a • P) (a' • P') (b • F) :=
  ⟨h.toKatzPair.smul a a', h.sysF.smul b, h.cross.smul (red n b) (red n a), h.cross'.smul (red n b) (red n a')⟩

section Products
variable {κ : Type} {B : κ → Type} [∀ i, CommRing (B i)] {P P' F : ∀ i, Finset ι → B i}
lemma sum_red_pi (Q : Finset ι) (S : Finset (Finset ι))
    (h : ∀ i, ∑ J ∈ S, sg Q J • ((red n ∘ P' i) (Q \ J) * (red n ∘ P i) J) = 0) :
    ∑ J ∈ S, sg Q J • ((red n ∘ fun J i => P' i J) (Q \ J) * (red n ∘ fun J i => P i J) J) = 0 := by
  simp only [Function.comp, ← map_mul, ← map_zsmul, ← map_sum, red_eq_zero] at h ⊢
  choose c hc using h
  exact ⟨c, funext fun i => by simpa using hc i⟩
lemma KatzPair.pi (h : ∀ i, KatzPair n r (P i) (P' i)) : KatzPair n r (fun J i => P i J) (fun J i => P' i J) :=
  ⟨fun J a => funext fun i => (h i).sys J a, fun J a => funext fun i => (h i).sys' J a,
    fun Q a b q c => sum_red_pi _ _ fun i => (h i).wick Q a b q c,
    fun Q a b q c => sum_red_pi _ _ fun i => (h i).wick' Q a b q c, fun Q a b => sum_red_pi _ _ fun i => (h i).rank Q a b⟩
lemma Triple.pi (h : ∀ i, Triple n r d (P i) (P' i) (F i)) :
    Triple n r d (fun J i => P i J) (fun J i => P' i J) (fun J i => F i J) :=
  ⟨.pi fun i => (h i).toKatzPair, fun J a => funext fun i => (h i).sysF J a,
    fun Q a b => sum_red_pi _ _ fun i => (h i).cross Q a b, fun Q a b => sum_red_pi _ _ fun i => (h i).cross' Q a b⟩
lemma HasThreeRoots.pi {e : ι → ℤˣ} (h : ∀ i, HasThreeRoots n r d e (P i) (P' i) (F i)) :
    HasThreeRoots n r d e (fun J i => P i J) (fun J i => P' i J) (fun J i => F i J) := by
  choose a b c h k using h
  exact ⟨_, _, _, .pi h, fun J => ⟨funext fun i => (k i J).1, funext fun i => (k i J).2.1, funext fun i => (k i J).2.2⟩⟩
end Products

lemma HasThreeRoots.map {e : ι → ℤˣ} (h : HasThreeRoots n r d e P P' F) (f : A →+* A') :
    HasThreeRoots n r d e (f ∘ P) (f ∘ P') (f ∘ F) := by
  obtain ⟨a, b, c, h, k⟩ := h
  exact ⟨_, _, _, h.map f, fun J => by simp only [Function.comp, ← map_pow, k J, map_zsmul, and_self]⟩
lemma HasThreeRoots.smul {e : ι → ℤˣ} (h : HasThreeRoots n r d e P P' F) (x y z : A) :
    HasThreeRoots n r d e (x ^ 2 • P) (y ^ 2 • P') (z ^ 2 • F) := by
  obtain ⟨a, b, c, h, k⟩ := h
  exact ⟨_, _, _, h.smul x y z, fun J => by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, k J, mul_smul_comm, and_self]⟩

variable [Fintype ι]
lemma coeff_symm_pfaffian (M : Matrix ι ι A) : coeff.symm (pf M) = exp M := coeff.symm_apply_apply _

lemma Within.degLE {M M' : Matrix ι ι A} (hM : IsAlt M) (hM' : IsAlt M') (h : Within r (pf M') (pf M)) :
    GrassmannDegreeLE r (exp (M - M')) := by
  rw [within_pfaffian_iff hM (isSystem_pfaffian hM'), coeff_symm_pfaffian, ← exp_add, ← sub_eq_add_neg] at h
  intro J hJ
  rw [← neg_sub, ← pf, pfaffian_neg (hM'.sub hM), pf, h J hJ, mul_zero]

theorem Triple.exp_form (h : Triple n r d P P' F) (hu : IsUnit (P ∅)) (hu' : IsUnit (P' ∅)) :
    ∃ M M', IsExpForm r d (red n ∘ P) (red n ∘ P') (red n ∘ F) M M' := by
  obtain ⟨a, ha⟩ := hu.exists_left_inv
  obtain ⟨a', ha'⟩ := hu'.exists_left_inv
  have k := h.smul a a' 1
  rw [one_smul] at k
  have e := k.wick.eq_pfaffian_of_wick (k.sys.map _) (congrArg (red n) ha)
  have e' := k.wick'.eq_pfaffian_of_wick (k.sys'.map _) (congrArg (red n) ha')
  refine ⟨matOf (red n ∘ (a • P)), matOf (red n ∘ (a' • P')), isAlt_matOf _, isAlt_matOf _, ?_, ?_,
    Within.degLE (isAlt_matOf _) (isAlt_matOf _) (e ▸ e' ▸ k.rank),
    (within_pfaffian_iff (isAlt_matOf _) (k.sysF.map _) _).1 (e ▸ k.cross),
    (within_pfaffian_iff (isAlt_matOf _) (k.sysF.map _) _).1 (e' ▸ k.cross')⟩
  · rw [← coeff_symm_pfaffian, ← e, ← map_smul, red_smul, smul_smul, Function.comp_apply, ← map_mul, mul_comm, ha, map_one, one_smul]
  · rw [← coeff_symm_pfaffian, ← e', ← map_smul, red_smul, smul_smul, Function.comp_apply, ← map_mul, mul_comm, ha', map_one, one_smul]

lemma matOf_map (f : A →+* A') (P : Finset ι → A) : matOf (f ∘ P) = (matOf P).map f := by
  ext i j; simp [matOf, apply_ite f]
lemma matOf_sq (P : Finset ι → A) {i j : ι} (h : i ≠ j) : matOf P i j ^ 2 = P {i, j} ^ 2 := by
  rcases h.lt_or_gt with h | h <;> simp [matOf, h, h.not_gt, pair_comm]
lemma Equivariant.matOf {δ : Equiv.Perm ι} (h : Equivariant δ (RingHom.id A) P) (a : A) (i j : ι) :
    matOf (a • P) (δ i) (δ j) = matOf (a • P) i j := by
  wlog hij : i < j
  · rcases (not_lt.1 hij).eq_or_lt with rfl | hji
    · simp [T.matOf]
    · rw [(isAlt_matOf _).2, this h a j i hji, ← (isAlt_matOf _).2]
  have := h {i, j}
  simp only [permSign, prod_pair hij.ne] at this
  rcases (δ.injective.ne hij.ne).lt_or_gt with k | k <;> simp [hij, hij.not_gt, k, k.not_gt] at this <;>
    simp [T.matOf, hij, k, k.not_gt, this, pair_comm (δ j)]

theorem KatzPair.isMatrices (h : KatzPair n r P P') {U U' : A} {D D' : Finset ι → A} (hD : ∀ J, D J = U * P J ^ 2)
    (hD' : ∀ J, D' J = U' * P' J ^ 2) (hu : IsUnit (D ∅)) (hu' : IsUnit (D' ∅)) {Δ : Set (Equiv.Perm ι)}
    (hΔ : ∀ δ ∈ Δ, Equivariant δ (RingHom.id A) P ∧ Equivariant δ (RingHom.id A) P') :
    ∃ M M', IsMatrices n r Δ D D' M M' ∧ GrassmannDegreeLE r (exp ((M - M').map (red n))) := by
  obtain ⟨a, ha⟩ := (isUnit_of_dvd_unit (x := P ∅) ⟨U * P ∅, by rw [hD]; ring⟩ hu).exists_left_inv
  obtain ⟨a', ha'⟩ := (isUnit_of_dvd_unit (x := P' ∅) ⟨U' * P' ∅, by rw [hD']; ring⟩ hu').exists_left_inv
  have k := h.smul a a'
  have e := k.wick.eq_pfaffian_of_wick (k.sys.map _) (congrArg (red n) ha)
  have e' := k.wick'.eq_pfaffian_of_wick (k.sys'.map _) (congrArg (red n) ha')
  have s (J) : D J = D ∅ * (a • P) J ^ 2 := by
    simp only [hD, Pi.smul_apply, smul_eq_mul]; linear_combination (-U * P J ^ 2 * (a * P ∅ + 1)) * ha
  have s' (J) : D' J = D' ∅ * (a' • P') J ^ 2 := by
    simp only [hD', Pi.smul_apply, smul_eq_mul]; linear_combination (-U' * P' J ^ 2 * (a' * P' ∅ + 1)) * ha'
  have hd {P D : Finset ι → A} (e : red n ∘ P = pf (matOf (red n ∘ P))) (s : ∀ J, D J = D ∅ * P J ^ 2) (J : Finset ι) :
      (n : A) ∣ D J - D ∅ * ((matOf P).submatrix ((↑) : J → ι) (↑)).det := by
    rw [← red_eq_zero, map_sub, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, ← matOf_map,
      det_eq_pfaffian_sq (isAlt_matOf _), ← e, s J]; simp
  have hr : GrassmannDegreeLE r (exp (matOf (red n ∘ (a • P)) - matOf (red n ∘ (a' • P')))) :=
    Within.degLE (isAlt_matOf _) (isAlt_matOf _) (e ▸ e' ▸ k.rank)
  have hm : (matOf (a • P) - matOf (a' • P')).map (red n) = matOf (red n ∘ (a • P)) - matOf (red n ∘ (a' • P')) := by
    rw [matOf_map, matOf_map]; rfl
  refine ⟨matOf (a • P), matOf (a' • P'), ⟨isAlt_matOf _, isAlt_matOf _, hd e s, hd e' s', fun i j h => ?_, fun i j h => ?_,
    fun m hk x y => ?_, fun δ hδ i j => ⟨(hΔ δ hδ).1.matOf a i j, (hΔ δ hδ).2.matOf a' i j⟩⟩, hm ▸ hr⟩
  · rw [matOf_sq _ h, s]
  · rw [matOf_sq _ h, s']
  · rw [← red_eq_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hm]
    exact minor_eq_zero ((isAlt_matOf _).sub (isAlt_matOf _)) hr hk x y
end ArtinSoluble.T
