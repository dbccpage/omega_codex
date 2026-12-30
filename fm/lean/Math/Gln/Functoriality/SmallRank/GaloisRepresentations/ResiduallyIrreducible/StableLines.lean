import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.FermatFibre.StickelbergerWeight
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.RankTwoStableLines₂.RankTwoStableLines

section lin
variable {K : Type} [Field K]

def IsEigenvectorOrZero (A : GL (Fin 2) K) (x : Fin 2 → K) : Prop := ∃ t : K, A.val *ᵥ x = t • x

theorem indep_two {v u : Fin 2 → K} (v0 : v ≠ 0) (hu : ¬ ∃ t : K, u = t • v) {a b : K} (h : a • v + b • u = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero, smul_eq_zero] at h
    exact ⟨h.resolve_right v0, rfl⟩
  · refine absurd ⟨-a / b, ?_⟩ hu
    have e : b • u = (-a) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
    rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hb, one_smul]

theorem span_two {v u : Fin 2 → K} (v0 : v ≠ 0) (hu : ¬ ∃ t : K, u = t • v) (x : Fin 2 → K) :
    ∃ a b : K, x = a • v + b • u := by
  have D : v 0 * u 1 - v 1 * u 0 ≠ 0 := fun e => by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h => v0 (funext fun i => by fin_cases i <;> simp [h0, h])
      have e2 : u 0 = 0 := by
        rw [h0] at e
        have : v 1 * u 0 = 0 := by linear_combination -e
        exact (mul_eq_zero.1 this).resolve_left h1
      refine hu ⟨u 1 / v 1, funext fun i => ?_⟩
      fin_cases i
      · simp [e2, h0]
      · simp [h1]
    · refine hu ⟨u 0 / v 0, funext fun i => ?_⟩
      fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination e
  refine ⟨(x 0 * u 1 - x 1 * u 0) / (v 0 * u 1 - v 1 * u 0), (v 0 * x 1 - v 1 * x 0) / (v 0 * u 1 - v 1 * u 0),
    funext fun i => ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff D] <;> ring

theorem cayley_two (c : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    c *ᵥ (c *ᵥ v) = c.trace • (c *ᵥ v) - c.det • v := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem eig_mul {A B : GL (Fin 2) K} {x : Fin 2 → K} (a : IsEigenvectorOrZero A x) (b : IsEigenvectorOrZero B x) : IsEigenvectorOrZero (A * B) x := by
  obtain ⟨s, hs⟩ := a
  obtain ⟨t, ht⟩ := b
  exact ⟨t * s, by rw [Units.val_mul, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul, hs, smul_smul]⟩

theorem eig_pow {A : GL (Fin 2) K} {x : Fin 2 → K} (a : IsEigenvectorOrZero A x) : ∀ m : ℕ, IsEigenvectorOrZero (A ^ m) x
  | 0 => ⟨1, by simp⟩
  | m + 1 => by rw [pow_succ]; exact eig_mul (eig_pow a m) a

theorem scal_all {A c : GL (Fin 2) K} {v : Fin 2 → K} (v0 : v ≠ 0) (hu : ¬ ∃ t : K, c.val *ᵥ v = t • v)
    (tr : c.val.trace ≠ 0) (h1 : IsEigenvectorOrZero A v) (h2 : IsEigenvectorOrZero A (c.val *ᵥ v)) (h3 : IsEigenvectorOrZero A (c.val *ᵥ (c.val *ᵥ v))) :
    ∃ t : K, ∀ x, A.val *ᵥ x = t • x := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  obtain ⟨r, hr⟩ := h3
  have d0 : c.val.det ≠ 0 := c.det_ne_zero
  rw [cayley_two, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hp, hq] at hr
  have e : (c.val.det * (r - p)) • v + (c.val.trace * (q - r)) • (c.val *ᵥ v) = 0 := by
    have := sub_eq_zero.2 hr
    rw [← this]
    module
  obtain ⟨a, b⟩ := indep_two v0 hu e
  have rp : r = p := sub_eq_zero.1 ((mul_eq_zero.1 a).resolve_left d0)
  have qr : q = r := sub_eq_zero.1 ((mul_eq_zero.1 b).resolve_left tr)
  refine ⟨p, fun x => ?_⟩
  obtain ⟨a, b, rfl⟩ := span_two v0 hu x
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp, hq, qr, rp]
  module

theorem one_of_eig {l : ℕ} [Fact l.Prime] [CharP K l] {A : GL (Fin 2) K} {v u : Fin 2 → K} (v0 : v ≠ 0)
    (hu : ¬ ∃ t : K, u = t • v) (a : IsEigenvectorOrZero A v) (b : IsEigenvectorOrZero A u) (h : A ^ l = 1) : A = 1 := by
  have key : ∀ {x : Fin 2 → K} {t : K}, x ≠ 0 → A.val *ᵥ x = t • x → t = 1 := fun {x t} x0 e => by
    have p : ∀ m : ℕ, (A ^ m).val *ᵥ x = t ^ m • x := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    have := p l
    rw [h] at this
    simp only [Units.val_one, Matrix.one_mulVec] at this
    have e1 : (t ^ l - 1) • x = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
    have e2 : t ^ l - 1 = 0 := (smul_eq_zero.1 e1).resolve_right x0
    have e3 : (t - 1) ^ l = 0 := by rw [sub_pow_char, one_pow]; exact e2
    exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 e3)
  obtain ⟨p, hp⟩ := a
  obtain ⟨q, hq⟩ := b
  have u0 : u ≠ 0 := fun e => hu ⟨0, by simp [e]⟩
  have p1 := key v0 hp
  have q1 := key u0 hq
  rw [p1, one_smul] at hp
  rw [q1, one_smul] at hq
  refine Units.ext (Matrix.mulVec_injective (funext fun x => ?_))
  obtain ⟨a, b, rfl⟩ := span_two v0 hu x
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp, hq]
  simp

theorem exists_line {V : Submodule K (Fin 2 → K)} (b : V ≠ ⊥) (t : V ≠ ⊤) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ A : GL (Fin 2) K, (∀ y ∈ V, A.val *ᵥ y ∈ V) → IsEigenvectorOrZero A v := by
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  refine ⟨v, v0, fun A hA => ?_⟩
  by_contra hn
  refine t (Submodule.eq_top_iff'.2 fun x => ?_)
  obtain ⟨a, b, rfl⟩ := span_two v0 (u := A.val *ᵥ v) (fun ⟨s, e⟩ => hn ⟨s, e⟩) x
  exact V.add_mem (V.smul_mem _ hv) (V.smul_mem _ (hA v hv))

theorem tri_of {Γ : Type} {S : Set Γ} {r : Γ → GL (Fin 2) K} {x : Fin 2 → K} (x0 : x ≠ 0) (h : ∀ g ∈ S, IsEigenvectorOrZero (r g) x) :
    ∃ Y : GL (Fin 2) K, ∀ g ∈ S, (Y * r g * Y⁻¹).val 1 0 = 0 := by
  obtain ⟨Z, hZ⟩ : ∃ Z : GL (Fin 2) K, Z.val *ᵥ Pi.single 0 1 = x := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h => x0 (funext fun i => by fin_cases i <;> simp [h0, h])
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![x 0, 1; x 1, 0] (by simp [Matrix.det_fin_two, h1]), funext fun i => ?_⟩
      fin_cases i <;> simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![x 0, 0; x 1, 1] (by simp [Matrix.det_fin_two, h0]), funext fun i => ?_⟩
      fin_cases i <;> simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨Z⁻¹, fun g hg => ?_⟩
  obtain ⟨t, ht⟩ := h g hg
  have e : (Z⁻¹ * r g * Z⁻¹⁻¹).val *ᵥ Pi.single 0 1 = t • (Pi.single 0 1 : Fin 2 → K) := by
    have i1 : Z⁻¹.val *ᵥ x = Pi.single 0 1 := by
      rw [← hZ, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [inv_inv, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hZ, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul, i1]
  have := congrFun e 1
  simpa [Matrix.mulVec_single_one] using this

variable {Γ : Type} [Group Γ] {𝒢 H : Subgroup Γ} {r : Γ → GL (Fin 2) K}

theorem eig_conj (hr : ∀ a ∈ 𝒢, ∀ b ∈ 𝒢, r (a * b) = r a * r b) (hle : H ≤ 𝒢)
    (nrm : ∀ s ∈ 𝒢, ∀ h ∈ H, s⁻¹ * h * s ∈ H) {x : Fin 2 → K} (hx : ∀ h ∈ H, IsEigenvectorOrZero (r h) x) {s : Γ} (hs : s ∈ 𝒢) :
    ∀ h ∈ H, IsEigenvectorOrZero (r h) ((r s).val *ᵥ x) := fun h hh => by
  obtain ⟨t, ht⟩ := hx _ (nrm s hs h hh)
  have e : r h * r s = r s * r (s⁻¹ * h * s) := by
    rw [← hr _ (hle hh) _ hs, ← hr _ hs _ (hle (nrm s hs h hh))]
    congr 1
    group
  refine ⟨t, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, e, Units.val_mul, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul]

theorem stab_line [IsAlgClosed K] (hr : ∀ a ∈ 𝒢, ∀ b ∈ 𝒢, r (a * b) = r a * r b) (hle : H ≤ 𝒢)
    (nrm : ∀ s ∈ 𝒢, ∀ h ∈ H, s⁻¹ * h * s ∈ H) {g₁ : Γ} (hg₁ : g₁ ∈ 𝒢) (tr : (r g₁).val.trace ≠ 0)
    (gen : ∀ g ∈ 𝒢, ∃ m : ℕ, ∃ h ∈ H, r g = r g₁ ^ m * r h) {v : Fin 2 → K} (v0 : v ≠ 0)
    (hv : ∀ h ∈ H, IsEigenvectorOrZero (r h) v) (hn : ¬ ∀ g ∈ 𝒢, IsEigenvectorOrZero (r g) v) :
    ∃ x : Fin 2 → K, x ≠ 0 ∧ ∀ g ∈ 𝒢, IsEigenvectorOrZero (r g) x := by
  have hu : ¬ ∃ t : K, (r g₁).val *ᵥ v = t • v := fun ⟨t, e⟩ => hn fun g hg => by
    obtain ⟨m, h, hh, e'⟩ := gen g hg
    rw [e']
    exact eig_mul (eig_pow ⟨t, e⟩ m) (hv h hh)
  have h2 := eig_conj hr hle nrm hv hg₁
  have h3 := eig_conj hr hle nrm h2 hg₁
  have sc : ∀ h ∈ H, ∃ t : K, ∀ x, (r h).val *ᵥ x = t • x := fun h hh =>
    scal_all v0 hu tr (hv h hh) (h2 h hh) (h3 h hh)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (r g₁).val)
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have x0 : x ≠ 0 := hx.2
  have ex : IsEigenvectorOrZero (r g₁) x := ⟨μ, by simpa using hx.apply_eq_smul⟩
  refine ⟨x, x0, fun g hg => ?_⟩
  obtain ⟨m, h, hh, e⟩ := gen g hg
  obtain ⟨t, ht⟩ := sc h hh
  rw [e]
  exact eig_mul (eig_pow ex m) ⟨t, ht x⟩
end lin
end TotallyRealModularity.RankTwoStableLines₂.RankTwoStableLines
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence TotallyRealModularity.ResidualCompatibleSystem TotallyRealModularity.ResiduallyIrreducible
noncomputable section
namespace TotallyRealModularity.RankTwoStableLines₂.FrobeniusRootAvoidance

theorem pure_two {a q y : ℂ} {r : ℝ} {m : ℕ} (r0 : 0 < r) (hy : (starRingEnd ℂ) y = y)
    (hq : q ^ m = ((r ^ (2 * m) : ℝ) : ℂ)) (hp : ∀ α : ℂ, α ^ 2 - a * α + q = 0 → ‖α‖ = r)
    (h : y ^ 2 - ps a q m * y + q ^ m = 0) : ps a q m ^ 2 = 4 * q ^ m := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * q) two_pos
  have h1 : ((a + d) / 2) ^ 2 - a * ((a + d) / 2) + q = 0 := by linear_combination hd / 4
  generalize (a + d) / 2 = α at h1
  obtain ⟨e1, e2⟩ := ps_root h1 m
  have key : ∀ β : ℂ, β ^ 2 - a * β + q = 0 → y = β ^ m → y ^ 2 = q ^ m := fun β hβ e => by
    have n : ‖y‖ ^ 2 = r ^ (2 * m) := by
      rw [e, norm_pow, hp β hβ, ← pow_mul, mul_comm m 2]
    have := Complex.mul_conj' y
    rw [hy] at this
    rw [sq, this, hq, ← n]; push_cast; rfl
  have e3 : q ^ m = α ^ m * (a - α) ^ m := by rw [← mul_pow, ← e2]
  have hy2 : y ^ 2 = q ^ m := by
    have : (y - α ^ m) * (y - (a - α) ^ m) = 0 := by rw [e1, e3] at h; linear_combination h
    rcases mul_eq_zero.1 this with z | z
    · exact key α h1 (sub_eq_zero.1 z)
    · exact key (a - α) (by linear_combination h1) (sub_eq_zero.1 z)
  have y0 : y ≠ 0 := fun e => by
    have : q ^ m = 0 := by rw [← hy2, e]; ring
    rw [hq] at this
    exact (pow_pos r0 _).ne' (by exact_mod_cast this)
  have : ps a q m = 2 * y := mul_right_cancel₀ y0 (by linear_combination -h - hy2)
  rw [this, ← hy2]; ring

theorem avoid_two (k M : Fld) (hk : TR k) (hM : FiniteDimensional ℚ M) (π : 𝓞 k) (n₁ q m W : ℕ) (a dd : M)
    (ha : IsIntegral ℤ a) (hdd : IsIntegral ℤ dd) (q0 : 0 < q) (hd : dd ^ m = (q : M) ^ (W * m))
    (hp : ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ a * α + σ dd = 0 → ‖α‖ = √q ^ W) (h : ps a dd m ^ 2 ≠ 4 * dd ^ m) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime], b < l → ∀ (lam : M →+* ℚ_[l]) [Fintype (k →+* ℚ_[l])] (e : (k →+* ℚ_[l]) → ℕ)
      (u : (k →+* ℚ_[l]) → ℤ_[l]) (A D : ℤ_[l]), (∀ τ, e τ ≤ W) → (∀ τ, ((u τ : ℤ_[l]) : ℚ_[l]) = τ π) →
      (A : ℚ_[l]) = lam a → (D : ℚ_[l]) = lam dd →
      PadicInt.toZMod ((∏ τ, u τ ^ (n₁ * e τ)) ^ 2 - ps A D m * (∏ τ, u τ ^ (n₁ * e τ)) + D ^ m) ≠ 0 := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hk.1 }
  have : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := hM }
  have : NumberField.IsTotallyReal k := hk.2
  let y : ((k →+* ℂ) → Fin (W + 1)) → ℂ := fun S => ∏ σ, σ π ^ (n₁ * (S σ).val)
  let w : ((k →+* ℂ) → Fin (W + 1)) × (M →+* ℂ) → ℂ := fun S =>
    y S.1 ^ 2 - ps (S.2 a) (S.2 dd) m * y S.1 + S.2 dd ^ m
  have r0 : 0 < √(q : ℝ) ^ W := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast q0)) _
  have hw : ∀ S, w S ≠ 0 := fun S e => h (S.2.injective (by
    have : (starRingEnd ℂ) (y S.1) = y S.1 := by
      simp only [y, map_prod, map_pow]
      refine Finset.prod_congr rfl fun σ _ => ?_
      have := NumberField.IsTotallyReal.complexEmbedding_isReal σ
      rw [NumberField.ComplexEmbedding.isReal_iff] at this
      exact congrArg (· ^ _) (RingHom.congr_fun this (π : k))
    have hq : S.2 dd ^ m = (((√(q : ℝ) ^ W) ^ (2 * m) : ℝ) : ℂ) := by
      have hR : (√(q : ℝ) ^ W) ^ (2 * m) = (q : ℝ) ^ (W * m) := by
        rw [← pow_mul, show W * (2 * m) = 2 * (W * m) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [← map_pow, hd, map_pow, map_natCast, hR]
      push_cast; rfl
    rw [map_pow, ps_map, map_mul, map_pow, pure_two r0 this hq (hp S.2) e]
    exact congrArg (· * _) (map_ofNat _ 4).symm))
  obtain ⟨b, hb⟩ := avoid0 w hw fun S => by
    have h1 : IsIntegral ℤ (y S.1) := IsIntegral.prod _ fun σ _ =>
      ((NumberField.RingOfIntegers.isIntegral_coe π).map σ.toIntAlgHom).pow _
    have h2 := hdd.map S.2.toIntAlgHom
    exact ((h1.pow 2).sub ((ps_int (ha.map S.2.toIntAlgHom) h2 m).mul h1)).add (h2.pow m)
  refine ⟨b, fun l _ hl lam _ e u A D he hu hA hD => ?_⟩
  obtain ⟨j⟩ := ex_j l
  let J : ℤ_[l] →+* ℂ := j.comp PadicInt.Coe.ringHom
  have jinj : Function.Injective fun τ : k →+* ℚ_[l] => j.comp τ := fun a b e' =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun e' x)
  let S : (k →+* ℂ) → Fin (W + 1) := Function.extend (fun τ : k →+* ℚ_[l] => j.comp τ)
    (fun τ => ⟨e τ, Nat.lt_succ_of_le (he τ)⟩) 0
  refine hb l hl j _ (S, j.comp lam) ?_
  have hS : ∀ τ : k →+* ℚ_[l], (S (j.comp τ)).val = e τ := fun τ => by
    exact congrArg Fin.val (jinj.extend_apply (fun τ => (⟨e τ, Nat.lt_succ_of_le (he τ)⟩ : Fin (W + 1))) 0 τ)
  have hy : J (∏ τ, u τ ^ (n₁ * e τ)) = y S := by
    simp only [y, map_prod, map_pow]
    have e1 := Finset.prod_image (s := Finset.univ) (g := fun τ : k →+* ℚ_[l] => j.comp τ)
      (f := fun σ : k →+* ℂ => σ π ^ (n₁ * (S σ).val)) fun a _ b _ e' => jinj e'
    have e2 := Finset.prod_subset (Finset.subset_univ (Finset.univ.image fun τ : k →+* ℚ_[l] => j.comp τ))
      (f := fun σ : k →+* ℂ => σ π ^ (n₁ * (S σ).val)) fun σ _ hσ => by
        have : S σ = 0 := Function.extend_apply' _ _ _ fun ⟨τ, e'⟩ =>
          hσ (Finset.mem_image.2 ⟨τ, Finset.mem_univ _, e'⟩)
        simp [this]
    rw [← e2, e1]
    refine Finset.prod_congr rfl fun τ _ => ?_
    show j ((u τ : ℤ_[l]) : ℚ_[l]) ^ _ = _
    rw [hu, hS]; rfl
  have hA' : J A = j.comp lam a := congrArg j hA
  have hD' : J D = j.comp lam dd := congrArg j hD
  show J ((∏ τ, u τ ^ (n₁ * e τ)) ^ 2 - ps A D m * (∏ τ, u τ ^ (n₁ * e τ)) + D ^ m) = _
  rw [map_add, map_sub, map_mul, map_pow, map_pow, hy, ps_map, hA', hD']

variable {l : ℕ} [Fact l.Prime] {w : ℕ} {k M : Fld} {a d : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]}
  {ρ : Rep 2 ℤ_[l]}

theorem place_two (hk : FiniteDimensional ℚ k) (mb : CrystallineSystemMemberRegular w k M a d B lam ρ) {m : ℕ} {g : G} (hg : g ∈ Gal k)
    (ho : (md ρ g ^ m).val.trace ^ 2 ≠ 4 * (md ρ g ^ m).val.det) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ps (a P) (d P) m ^ 2 ≠ 4 * d P ^ m := by
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  have c : Continuous fun g : Gal k => (ρ g).val := (cont_of mb.rep).domRestrict
  have hZ : IsClosed {g : Gal k | ps (ρ g).val.trace (ρ g).val.det m ^ 2 = 4 * (ρ g).val.det ^ m} :=
    isClosed_eq ((ps_cont c.matrix_trace c.matrix_det m).pow 2) (continuous_const.mul (c.matrix_det.pow m))
  have := hk
  have all := EllipticTateModule.ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (insert l (B.filter Nat.Prime))
    (by simp +contextual [(Fact.out : l.Prime)]) hZ fun P hP off φ hφ => by
      have ho : Off B P := fun p h h' => off p (by simp [h, h'])
      have lP := off l (by simp)
      have e := congrArg lam (hn P hP ho)
      simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv]
      obtain ⟨e1, e2⟩ := (mb.frob P hP ho lP).2 φ hφ
      refine (show Function.Injective (PadicInt.Coe.ringHom (p := l)) from Subtype.val_injective) ?_
      rw [map_pow, ps_map, map_mul, map_pow, map_ofNat, ← e1, ← e2] at e
      rw [map_pow, ps_map, map_mul, map_pow, map_ofNat]
      exact e
  have := all (⟨g, hg⟩ : Gal k)
  simp only [Set.mem_ofPred_eq] at this
  have e := congrArg PadicInt.toZMod this
  refine ho ?_
  rw [map_pow, ps_map, map_mul, map_pow, map_ofNat, ← trace_md, ← det_md₂] at e
  rw [Units.val_pow_eq_pow_val, ps_tr, Matrix.det_pow]
  exact e
end TotallyRealModularity.RankTwoStableLines₂.FrobeniusRootAvoidance
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence TotallyRealModularity.ResidualCompatibleSystem TotallyRealModularity.ResiduallyIrreducible
noncomputable section
namespace TotallyRealModularity.RankTwoStableLines₂.CyclotomicTwistWeights
variable {l : ℕ} [Fact l.Prime]

def twEps (ρ : Rep 2 ℤ_[l]) (x : ℕ) : Rep 2 ℤ_[l] := TensorProductLifting.tw ρ fun g => ez l g ^ x

theorem twEps_val (ρ : Rep 2 ℤ_[l]) (x : ℕ) (g : G) :
    (twEps ρ x g).val = ((ez l g ^ x : ℤ_[l]ˣ) : ℤ_[l]) • (ρ g).val := by
  have s : (TensorProductLifting.dg (fun _ : Fin 2 => fun g => ez l g ^ x) g).val =
      ((ez l g ^ x : ℤ_[l]ˣ) : ℤ_[l]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) := by
    rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.smul_one_eq_diagonal]
  have t : (twEps ρ x g).val = (TensorProductLifting.dg (fun _ : Fin 2 => fun g => ez l g ^ x) g).val * (ρ g).val := rfl
  rw [t, s, Matrix.smul_mul, one_mul]

theorem zR_twEps_eq_tw_eu_pow (ρ : Rep 2 ℤ_[l]) (x : ℕ) : repOverIntegralClosure (twEps ρ x) = TensorProductLifting.tw (repOverIntegralClosure ρ) fun g => TotallyRealModularity.D.eu l g ^ x := by
  funext g
  have s : (TensorProductLifting.dg (fun _ : Fin 2 => fun g => TotallyRealModularity.D.eu l g ^ x) g).val =
      ((TotallyRealModularity.D.eu l g ^ x : (Ol l)ˣ) : Ol l) • (1 : Matrix (Fin 2) (Fin 2) (Ol l)) := by
    rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.smul_one_eq_diagonal]
  have t : (TensorProductLifting.tw (repOverIntegralClosure ρ) (fun g => TotallyRealModularity.D.eu l g ^ x) g).val =
      (TensorProductLifting.dg (fun _ : Fin 2 => fun g => TotallyRealModularity.D.eu l g ^ x) g).val * (repOverIntegralClosure ρ g).val := rfl
  have e : ((TotallyRealModularity.D.eu l g ^ x : (Ol l)ˣ) : Ol l) = zO l ((ez l g ^ x : ℤ_[l]ˣ) : ℤ_[l]) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow]; rfl
  refine Units.ext ?_
  rw [t, s, Matrix.smul_mul, one_mul, e]
  show ((twEps ρ x g).val).map (zO l) = _
  rw [twEps_val]
  ext i j
  simp [repOverIntegralClosure]

theorem md_twEps_val_eq_smul (ρ : Rep 2 ℤ_[l]) (x : ℕ) (g : G) :
    (md (twEps ρ x) g).val = ((um l (ez l g) : (ZMod l)ˣ) : ZMod l) ^ x • (md ρ g).val := by
  rw [reductionMod_val, reductionMod_val, twEps_val]
  ext i j
  simp [um]

theorem ord_smul {K : Type} [Field K] {A C : GL (Fin 2) K} {t : K} (h : A.val = t • C.val) {m₀ : ℕ}
    (ho : EigenvalueRatioOrderGt m₀ A) : EigenvalueRatioOrderGt m₀ C := fun m m0 m1 e => ho m m0 m1 (by
  have p : (A ^ m).val = t ^ m • (C ^ m).val := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h, _root_.smul_pow]
  rw [p, Matrix.trace_smul, Matrix.det_smul, smul_eq_mul, mul_pow, e]
  simp only [Fintype.card_fin]
  ring)

theorem emb_eq {k : Fld} {P : Ideal Zb} (hD : Dec P ≤ Gal k) {j j' : Qb →+* Ql l} (h : PadicHodge.Ind j P) (h' : PadicHodge.Ind j' P)
    {a : Qb} (ha : a ∈ k) : j a = j' a := by
  obtain ⟨γ, e⟩ := (PadicHodge.trans l).conj P j j' h h'
  have m : PadicHodge.res j γ ∈ Gal k := hD (((PadicHodge.trans l).range P j h).le ⟨γ, rfl⟩)
  rw [e, ← PadicHodge.res_spec, mem_Gal.1 m a ha]

theorem in_wt (hIn : CrystallineInertiaParallelWeight) (W m₀ : ℕ) : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep 2 ℤ_[l])
    (h : HodgeTateWeightFamily l), C < l → FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k →
    PadicHodge.D.cris 2 l k P (repOverIntegralClosure ρ) → PadicHodge.D.dR 2 l k P (repOverIntegralClosure ρ) h →
    (∀ j, ∃ x y : ℤ, 0 ≤ x ∧ x < y ∧ x + y = W ∧ h j = {x, y}) →
    ∃ x y : ℕ, x < y ∧ x + y = W ∧
      (∃ g ∈ Ine P, EigenvalueRatioOrderGt m₀ (md (twEps ρ x) g) ∧ (¬ l ∣ Nat.card (md (twEps ρ x) '' (Ine P : Set G)) →
        ∀ z ∈ Ine P, ∃ m : ℕ, md (twEps ρ x) z = md (twEps ρ x) g ^ m)) ∧
      ∀ X : GL (Fin 2) (kl l), (∀ g ∈ loc k P, (X * red (repOverIntegralClosure ρ) g * X⁻¹).val 1 0 = 0) → ∀ g ∈ Ine P,
        (md ρ g).val.trace = (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) ^ x + (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) ^ y ∧
        (md ρ g).val.det = (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) ^ x * (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) ^ y := by
  choose! Cf hCf using fun (u : ℕ) (hu : 0 < u) => hIn u m₀ hu
  refine ⟨(Finset.range (W + 1)).sup Cf, fun l _ k P ρ h hlt fd hP hlP hD hc hdr hw => ?_⟩
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP hlP
  obtain ⟨x, y, x0, xy, s, hh⟩ := hw j
  lift x to ℕ using x0
  lift y to ℕ using (by omega)
  obtain ⟨u, rfl⟩ : ∃ u, y = x + u := ⟨y - x, by omega⟩
  have u0 : 0 < u := by omega
  have hW : x + (x + u) = W := by exact_mod_cast s
  have c' : PadicHodge.cris 2 l k P (repOverIntegralClosure ρ) := hc
  have d' : PadicHodge.deRhamWithHodgeTateWeights 2 l k P (repOverIntegralClosure ρ) h := hdr
  have dep := PadicHodge.dep_of_dR (PadicHodge.local_admissibility_laws l) d'
  have c2 : PadicHodge.cris 2 l k P (repOverIntegralClosure (twEps ρ x)) := by
    rw [zR_twEps_eq_tw_eu_pow]; exact TotallyRealModularity.D.w.tw_cris x c'
  have d2 : PadicHodge.deRhamWithHodgeTateWeights 2 l k P (repOverIntegralClosure (twEps ρ x)) (fun _ => {0, (u : ℤ)}) := by
    rw [zR_twEps_eq_tw_eu_pow]
    have d3 := TotallyRealModularity.D.w.deRham_twist_cyclotomic_pow x d'
    refine ⟨d3.1, fun j' hj' => ?_⟩
    have e : (h j').map (· - (x : ℤ)) = {0, (u : ℤ)} := by
      rw [dep j' j hj' hj fun a ha => emb_eq hD hj' hj ha, hh]
      simp [Multiset.insert_eq_cons]
    have := d3.2 j' hj'
    beta_reduce at this
    rwa [e] at this
  have hle : u ≤ W := by omega
  have hlt' : Cf u < l := lt_of_le_of_lt
    (Finset.le_sup (f := Cf) (Finset.mem_range.2 (Nat.lt_succ_of_le hle))) hlt
  obtain ⟨c1, cl2⟩ := hCf u u0 l k P (twEps ρ x) hlt' fd hP hlP hD c2.1.2.2.2 c2 d2
  refine ⟨x, x + u, by omega, hW, c1, fun X hX g hg => ?_⟩
  set c : ZMod l := (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) with hc'
  have hce : ((um l (ez l g) : (ZMod l)ˣ) : ZMod l) * c = 1 := by rw [hc']; exact Units.mul_inv _
  have hX' : ∀ g ∈ loc k P, (X * red (repOverIntegralClosure (twEps ρ x)) g * X⁻¹).val 1 0 = 0 := fun g hg => by
    have e : (red (repOverIntegralClosure (twEps ρ x)) g).val = zmodCastToCharField l (((um l (ez l g) : (ZMod l)ˣ) : ZMod l) ^ x) • (red (repOverIntegralClosure ρ) g).val := by
      rw [red_zR_eq_map_jz, red_zR_eq_map_jz]
      show (md (twEps ρ x) g).val.map (zmodCastToCharField l) = _ • (md ρ g).val.map (zmodCastToCharField l)
      rw [md_twEps_val_eq_smul]
      ext i j
      simp
    have := hX g hg
    rw [Units.val_mul, Units.val_mul] at this ⊢
    rw [e, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, this, smul_zero]
  obtain ⟨t1, t2⟩ := cp2 (cl2 X hX' g hg)
  rw [md_twEps_val_eq_smul, Matrix.trace_smul, smul_eq_mul, Units.val_pow_eq_pow_val] at t1
  rw [md_twEps_val_eq_smul, Matrix.det_smul, Units.val_pow_eq_pow_val, Fintype.card_fin] at t2
  set e₀ : ZMod l := ((um l (ez l g) : (ZMod l)ˣ) : ZMod l)
  have hp : e₀ ^ x * c ^ x = 1 := by rw [← mul_pow, hce, one_pow]
  constructor
  · have : (md ρ g).val.trace = c ^ x * (e₀ ^ x * (md ρ g).val.trace) := by
      rw [← mul_assoc, mul_comm (c ^ x), hp, one_mul]
    rw [this, t1, pow_add]; ring
  · have : (md ρ g).val.det = (c ^ x) ^ 2 * ((e₀ ^ x) ^ 2 * (md ρ g).val.det) := by
      rw [← mul_assoc, ← mul_pow, mul_comm (c ^ x), hp, one_pow, one_mul]
    rw [this, t2, pow_add]; ring
end TotallyRealModularity.RankTwoStableLines₂.CyclotomicTwistWeights
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence TotallyRealModularity.ResidualCompatibleSystem TotallyRealModularity.ResiduallyIrreducible
noncomputable section
namespace TotallyRealModularity.RankTwoStableLines₂.NoStableLineDichotomy
variable {l : ℕ} [Fact l.Prime]
variable {w : ℕ} {k M : Fld} {a d : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}

theorem hom_eq_left_or_right_of_pointwise {A : Type} [CommGroup A] {I : Subgroup G} {χ e₁ e₂ : G → A} (hχ : IsHom I χ) (h₁ : IsHom I e₁)
    (h₂ : IsHom I e₂) (key : ∀ g ∈ I, χ g = e₁ g ∨ χ g = e₂ g) : (∀ g ∈ I, χ g = e₁ g) ∨ ∀ g ∈ I, χ g = e₂ g := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨g, hg, n1⟩, y, hy, n2⟩ := hn
  have a1 := (key g hg).resolve_left n1
  have a2 := (key y hy).resolve_right n2
  rcases key _ (mul_mem hg hy) with a3 | a3
  · rw [hχ _ hg _ hy, h₁ _ hg _ hy, a1, a2] at a3
    exact n1 (a1.trans (mul_right_cancel a3))
  · rw [hχ _ hg _ hy, h₂ _ hg _ hy, a1, a2] at a3
    exact n2 (a2.trans (mul_left_cancel a3))

theorem noLine (hI : EllipticTateModule.T.AbelianInertiaImages) (hR : EllipticTateModule.T.CyclotomicPowerReciprocity) (mb : CrystallineSystemMemberRegular w k M a d B lam ρ) (hfd : FiniteDimensional ℚ k) (hsp : SplC l k)
    {P₀ : Ideal Zb} {h N c m W : ℕ} {π : 𝓞 k} (hm : m = 2 * N * h)
    (hP₀ : P₀.IsMaximal) (hg : Off B P₀) (hl₀ : (l : Zb) ∉ P₀)
    (hspan : Ideal.span {π} = P₀.under (𝓞 k) ^ h)
    (hA : ∀ [Fintype (k →+* ℚ_[l])] (e : (k →+* ℚ_[l]) → ℕ) (u : (k →+* ℚ_[l]) → ℤ_[l]) (A D : ℤ_[l]),
      (∀ τ, e τ ≤ W) → (∀ τ, ((u τ : ℤ_[l]) : ℚ_[l]) = τ π) → (A : ℚ_[l]) = lam (a P₀) → (D : ℚ_[l]) = lam (d P₀) →
      PadicInt.toZMod ((∏ τ, u τ ^ (2 * N * e τ)) ^ 2 - ps A D m * (∏ τ, u τ ^ (2 * N * e τ)) + D ^ m) ≠ 0)
    (hMB : ∀ p ∈ B, p.Prime → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (normOfPlaceUnder k P - 1) * p ^ c ∣ N)
    (hc : ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l ^ 2 - 1) (Y : GL (Fin 2) (kl l))
    (st : ∀ g ∈ Gal k, (ResidualCompatibleSystem.cj Y (md ρ g)).val 1 0 = 0)
    (hcp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ x y : ℕ, x ≤ W ∧ y ≤ W ∧ ∀ g ∈ Ine P,
      (md ρ g).val.trace = (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) ^ x + (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) ^ y ∧
      (md ρ g).val.det = (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) ^ x * (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) ^ y) :
    False := by
  have hρ := hom_of mb.rep
  have hmd := ResidualCompatibleSystem.isHom_md hρ
  let r : G → GL (Fin 2) (kl l) := fun g => ResidualCompatibleSystem.cj Y (md ρ g)
  have hrh : IsHom (Gal k) r := fun x hx y hy => by
    show ResidualCompatibleSystem.cj Y _ = _
    rw [hmd x hx y hy, ResidualCompatibleSystem.conjCoeffChange_mul]
  let χ : G → (kl l)ˣ := fun g => if h : (r g).val 0 0 = 0 then 1 else Units.mk0 _ h
  have hχ : ∀ g ∈ Gal k, (χ g : kl l) = (r g).val 0 0 := fun g hg => by
    have h0 : (r g).val 0 0 ≠ 0 := fun e => (r g).det_ne_zero (by
      rw [Matrix.det_fin_two, e, st g hg]; simp)
    simp [χ, h0]
  have hh : IsHom (Gal k) χ := fun x hx y hy => Units.ext (by
    have sy : (r y).val 1 0 = 0 := st y hy
    rw [Units.val_mul, hχ _ (mul_mem hx hy), hχ _ hx, hχ _ hy, hrh x hx y hy, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, sy, mul_zero, add_zero])
  have hF : IsOpenKernelHom (Gal k) χ := by
    obtain ⟨N, a, b⟩ := exists_finite_md_eq_one₂ hρ (cont_of mb.rep)
    exact ⟨hh, N, a, fun g hg => Units.ext (by
      rw [hχ g hg.1]
      show (ResidualCompatibleSystem.cj Y (md ρ g)).val 0 0 = _
      rw [b g hg, ResidualCompatibleSystem.conjCoeffChange_one]; simp)⟩
  let e : G → (kl l)ˣ := fun g => eu l 1 (ez l g)
  have he : IsHom (Gal k) e := fun x _ y _ => by
    show eu l 1 _ = _
    rw [cyclotomicMod_mul, map_mul]
  have hpw : ∀ n : ℕ, IsHom (Gal k) fun g => e g ^ n := fun n x hx y hy => by
    show e _ ^ n = _
    rw [he x hx y hy, mul_pow]
  have hIk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k := fun P a b =>
    (Ine_le_Dec P).trans (hsp P a b)
  have hex : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ n : ℕ, n ≤ W ∧ ∀ g ∈ Ine P, χ g = e g ^ n := by
    intro P hP hl
    obtain ⟨x, y, xW, yW, hxy⟩ := hcp P hP hl
    have key : ∀ g ∈ Ine P, χ g = e g ^ x ∨ χ g = e g ^ y := by
      intro g hg
      have hk := hIk P hP hl hg
      have t := tri (st g hk)
      obtain ⟨c1, c2⟩ := hxy g hg
      rw [ResidualCompatibleSystem.conjCoeffChange_trace, ResidualCompatibleSystem.conjCoeffChange_det, c1, c2, ← hχ g hk] at t
      have ev : ((e g : (kl l)ˣ) : kl l) = zmodCastToCharField l (((um l (ez l g))⁻¹ : (ZMod l)ˣ) : ZMod l) := by
        show ((eu l 1 (ez l g) : (kl l)ˣ) : kl l) = _
        rw [coe_eu_eq_jz, pow_one]
      have : ((χ g : kl l) - (e g : kl l) ^ x) * ((χ g : kl l) - (e g : kl l) ^ y) = 0 := by
        rw [ev, ← map_pow, ← map_pow]
        rw [map_add, map_mul] at t
        linear_combination t
      rcases mul_eq_zero.1 this with h | h
      · exact .inl (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact sub_eq_zero.1 h))
      · exact .inr (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact sub_eq_zero.1 h))
    have sub : ∀ {f : G → (kl l)ˣ}, IsHom (Gal k) f → IsHom (Ine P) f := fun h a ha b hb =>
      h a (hIk P hP hl ha) b (hIk P hP hl hb)
    rcases hom_eq_left_or_right_of_pointwise (sub hh) (sub (hpw x)) (sub (hpw y)) key with h | h
    · exact ⟨x, xW, h⟩
    · exact ⟨y, yW, h⟩
  let Mt : (k →+* ℚ_[l]) → Ideal Zb → Prop := fun τ P => P.IsMaximal ∧ (l : Zb) ∈ P ∧
    ∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1
  let n : (k →+* ℚ_[l]) → ℕ := fun τ => if hc : ∃ P, Mt τ P then
    (hex _ hc.choose_spec.1 hc.choose_spec.2.1).choose else 0
  have hnW : ∀ τ, n τ ≤ W := fun τ => by
    by_cases hc : ∃ P, Mt τ P
    · show dite _ _ _ ≤ _
      rw [dif_pos hc]
      exact (hex _ hc.choose_spec.1 hc.choose_spec.2.1).choose_spec.1
    · show dite _ _ _ ≤ _
      rw [dif_neg hc]
      exact Nat.zero_le _
  have hin : ∀ (τ : k →+* ℚ_[l]) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1) → ∀ g ∈ Ine P, χ g = eu l 1 (ez l g) ^ (n τ : ℤ) := by
    intro τ P hP hl hx g hg
    have hc : ∃ P, Mt τ P := ⟨P, hP, hl, hx⟩
    have e1 : n τ = (hex _ hc.choose_spec.1 hc.choose_spec.2.1).choose := dif_pos hc
    have all := (hex _ hc.choose_spec.1 hc.choose_spec.2.1).choose_spec.2
    rw [← e1] at all
    obtain ⟨hQ, hlQ, hxQ⟩ := hc.choose_spec
    generalize hc.choose = Q at all hQ hlQ hxQ
    have := hP.isPrime
    have := hQ.isPrime
    obtain ⟨t, ht, rfl⟩ := trans_primes k Q P (Ideal.ext fun x => by rw [hxQ, hx])
    have hgk := hIk _ hP hl hg
    have := all _ (mem_Ine_smul.1 hg)
    rw [hom_conj hh ht hgk, hom_conj he ht hgk] at this
    rw [zpow_natCast]
    exact this
  have l1 : 1 < l := (Fact.out : l.Prime).one_lt
  have hroot : ∀ g ∈ Gal k, χ g ^ (l ^ 2 - 1) = 1 := fun g hg => Units.ext (by
    have t := tri (st g hg)
    rw [ResidualCompatibleSystem.conjCoeffChange_trace, ResidualCompatibleSystem.conjCoeffChange_det, ← hχ g hg] at t
    have := root_pow t (md ρ g).det_ne_zero
    rw [Units.val_pow_eq_pow_val, this, Units.val_one])
  have hout : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N = 1 := by
    intro P hP hl g hg
    by_cases ho : Off B P
    · have : χ g = 1 := Units.ext (by
        rw [hχ g hg.2]
        show (ResidualCompatibleSystem.cj Y (md ρ g)).val 0 0 = _
        have : md ρ g = 1 := by
          show Matrix.GeneralLinearGroup.map _ _ = 1
          rw [(mb.frob P hP ho hl).1 g hg, map_one]
        rw [this, ResidualCompatibleSystem.conjCoeffChange_one]; simp)
      rw [this, one_pow]
    · simp only [Off, not_forall, not_not] at ho
      obtain ⟨p', hB, hp', hm'⟩ := ho
      obtain ⟨b, hb⟩ := hI.1 k _ χ p' P hfd hp' hP hm' ⟨fun x hx y hy => hh x hx.2 y hy.2, by
        obtain ⟨-, N, a, b⟩ := hF
        exact ⟨N, a, fun g hg => b g ⟨hg.1.2, hg.2⟩⟩⟩ g hg
      exact unit_pow' _ hp' (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero l1)) (hroot g hg.2) hb (hc p' hB hp')
        (hMB p' hB hp' P hP hm')
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P₀ hfd hP₀
  obtain ⟨u', hw, hrec⟩ := hR l k (kl l)ˣ (eu l 1) χ (fun τ => (n τ : ℤ)) N h π P₀ φ hfd hsp hF hin hout hP₀ hl₀ hφ hspan
  have := fin_emb (l := l) k hfd
  have := Fintype.ofFinite (k →+* ℚ_[l])
  have hprod : χ φ ^ (2 * N * h) = ∏ τ, eu l 1 (u' τ) ^ (2 * N * n τ) := by
    rw [hrec, finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun τ _ => ?_
    norm_cast
  have hinv : χ φ⁻¹ = (χ φ)⁻¹ := by
    have := hh φ hφ.1 _ (inv_mem hφ.1)
    rw [mul_inv_cancel, EllipticTateModule.ResidualFullImage.hom_one hh] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have hx := tri (st _ (inv_mem hφ.1))
  obtain ⟨f1, f2⟩ := (mb.frob P₀ hP₀ hg hl₀).2 φ hφ
  set A : ℤ_[l] := (ρ φ⁻¹).val.trace with hAd
  set D : ℤ_[l] := (ρ φ⁻¹).val.det with hDd
  let f : ℤ_[l] →+* kl l := (zmodCastToCharField l).comp PadicInt.toZMod
  have ft : (ResidualCompatibleSystem.cj Y (md ρ φ⁻¹)).val.trace = f A := by rw [ResidualCompatibleSystem.conjCoeffChange_trace, trace_md]; rfl
  have fd : (ResidualCompatibleSystem.cj Y (md ρ φ⁻¹)).val.det = f D := by rw [ResidualCompatibleSystem.conjCoeffChange_det, det_md₂]; rfl
  rw [ft, fd, ← hχ _ (inv_mem hφ.1), hinv] at hx
  obtain ⟨e3, e4⟩ := ps_root hx m
  refine hA n (fun τ => (u' τ : ℤ_[l])) A D hnW hw f1 f2 ?_
  have e2 : f (∏ τ, (u' τ : ℤ_[l]) ^ (2 * N * n τ)) = (((χ φ)⁻¹ : (kl l)ˣ) : kl l) ^ m := by
    rw [hm, ← Units.val_pow_eq_pow_val, inv_pow, hprod, ← Finset.prod_inv_distrib, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have : (eu l 1 (u' τ) ^ (2 * N * n τ))⁻¹ = Units.map (zmodCastToCharField l).toMonoidHom (um l (u' τ)) ^ (2 * N * n τ) := by
      show (((Units.map (zmodCastToCharField l).toMonoidHom (um l (u' τ)))⁻¹ ^ 1) ^ (2 * N * n τ))⁻¹ = _
      rw [pow_one, inv_pow, inv_inv]
    rw [this, map_pow, Units.val_pow_eq_pow_val]
    rfl
  refine (zmodCastToCharField l).injective ?_
  rw [map_zero]
  show f _ = 0
  rw [map_add, map_sub, map_mul, map_pow, map_pow, e2, ps_map, e3]
  rw [e4, mul_pow]
  ring
end TotallyRealModularity.RankTwoStableLines₂.NoStableLineDichotomy
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence TotallyRealModularity.ResidualCompatibleSystem TotallyRealModularity.ResiduallyIrreducible
open TotallyRealModularity.RankTwoStableLines₂.RankTwoStableLines TotallyRealModularity.RankTwoStableLines₂.FrobeniusRootAvoidance TotallyRealModularity.RankTwoStableLines₂.CyclotomicTwistWeights TotallyRealModularity.RankTwoStableLines₂.NoStableLineDichotomy
noncomputable section
namespace TotallyRealModularity.RankTwoStableLines₂.CyclotomicRestrictionIrreducible
variable {l : ℕ} [Fact l.Prime]

theorem mem_cyc {g : G} (h : modCyclotomicCharacter l g = 1) : g ∈ Gal (cyc l) := DworkFamily.M.MonodromyTraceIdentity.mem_Gal_cyc fun z hz => by
  have e := modCyclotomicCharacter_spec₂ g hz
  rw [h] at e
  have lp : l.Prime := Fact.out
  have : Fact (1 < l) := ⟨lp.one_lt⟩
  simpa [ZMod.val_one] using e

theorem cj_one_eq_map_jz (s : GL (Fin 2) (ZMod l)) : ResidualCompatibleSystem.cj 1 s = Matrix.GeneralLinearGroup.map (zmodCastToCharField l) s := by simp [ResidualCompatibleSystem.cj]

theorem generalLinearGroup_map_injective : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) (zmodCastToCharField l)) := fun a b e =>
  Units.ext (Matrix.ext fun i j => (zmodCastToCharField l).injective (by
    have : (Matrix.GeneralLinearGroup.map (n := Fin 2) (zmodCastToCharField l) a).val i j =
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (zmodCastToCharField l) b).val i j := by rw [e]
    exact this))

theorem not_dvd_card_inertia_image [CharP (kl l) l] {k : Fld} {P : Ideal Zb} {R : G → GL (Fin 2) (ZMod l)} (hR : IsHom (Gal k) R)
    (hIk : Ine P ≤ Gal k) {v u : Fin 2 → kl l} (v0 : v ≠ 0) (hu : ¬ ∃ t : kl l, u = t • v)
    (hv : ∀ h ∈ Gal k ⊓ Gal (cyc l), RankTwoStableLines.IsEigenvectorOrZero (ResidualCompatibleSystem.cj 1 (R h)) v) (hw : ∀ h ∈ Gal k ⊓ Gal (cyc l), RankTwoStableLines.IsEigenvectorOrZero (ResidualCompatibleSystem.cj 1 (R h)) u) :
    ¬ l ∣ Nat.card (R '' (Ine P : Set G)) := by
  intro dv
  have lp : l.Prime := Fact.out
  let φ : Ine P →* GL (Fin 2) (ZMod l) := MonoidHom.mk' (fun x => R x) fun a b => hR _ (hIk a.2) _ (hIk b.2)
  have ec : (φ.range : Set _) = R '' (Ine P : Set G) := Set.ext fun z =>
    ⟨fun ⟨x, e⟩ => ⟨x, x.2, e⟩, fun ⟨x, h, e⟩ => ⟨⟨x, h⟩, e⟩⟩
  have dv' : l ∣ Nat.card φ.range := by
    have : Nat.card φ.range = Nat.card (R '' (Ine P : Set G)) := by rw [← ec]; rfl
    rwa [this]
  obtain ⟨⟨_, z, rfl⟩, hz⟩ := exists_prime_orderOf_dvd_card' l dv'
  have hz' : orderOf (R z) = l := (Subgroup.orderOf_mk _ _).symm.trans hz
  have hRl : R z ^ l = 1 := by
    have := pow_orderOf_eq_one (R z)
    rwa [hz'] at this
  have zk := hIk z.2
  have hpow : ∀ m : ℕ, R ((z : G) ^ m) = R z ^ m := fun m => by
    induction m with
    | zero => simpa using r_one hR
    | succ m ih => rw [pow_succ, hR _ (pow_mem zk m) _ zk, ih, pow_succ]
  have mH : (z : G) ^ (l - 1) ∈ Gal k ⊓ Gal (cyc l) := ⟨pow_mem zk _, mem_cyc (by
    rw [map_pow]
    have := ZMod.units_pow_card_sub_one_eq_one l (modCyclotomicCharacter l (z : G))
    exact this)⟩
  have e1 : ResidualCompatibleSystem.cj 1 (R ((z : G) ^ (l - 1))) ^ l = 1 := by
    have : ResidualCompatibleSystem.cj 1 (R ((z : G) ^ (l - 1))) ^ l = ResidualCompatibleSystem.cj 1 ((R z ^ l) ^ (l - 1)) := by
      rw [cj_one_eq_map_jz, cj_one_eq_map_jz, hpow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [this, hRl, one_pow, cj_one_eq_map_jz, map_one]
  have e2 := one_of_eig v0 hu (hv _ mH) (hw _ mH) e1
  rw [cj_one_eq_map_jz, hpow] at e2
  have e3 : R z ^ (l - 1) = 1 := generalLinearGroup_map_injective (by rw [e2, map_one])
  have e4 : R z = 1 := by
    have h1 : R z ^ ((l - 1) + 1) = 1 := by rw [Nat.sub_add_cancel lp.one_le]; exact hRl
    rwa [pow_succ, e3, one_mul] at h1
  rw [e4, orderOf_one] at hz'
  exact lp.one_lt.ne hz'

theorem irr_of {k : Fld} {P : Ideal Zb} {ρ : Rep 2 ℤ_[l]} {x : ℕ} {g₁ : G} (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P)
    (hIk : Ine P ≤ Gal k) (hρ : IsHom (Gal k) (md ρ)) (hg₁ : g₁ ∈ Ine P) (ht : (md (twEps ρ x) g₁).val.trace ≠ 0)
    (hgen : ¬ l ∣ Nat.card (md (twEps ρ x) '' (Ine P : Set G)) → ∀ z ∈ Ine P, ∃ m : ℕ, md (twEps ρ x) z = md (twEps ρ x) g₁ ^ m)
    (noS : ∀ Y : GL (Fin 2) (kl l), (∀ g ∈ Gal k, (ResidualCompatibleSystem.cj Y (md ρ g)).val 1 0 = 0) → False) :
    Irr (Gal k ⊓ Gal (cyc l)) (red (repOverIntegralClosure ρ)) := by
  have hI := EllipticTateModule.ine
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  have : CharP (kl l) l := charP_of_injective_ringHom (zmodCastToCharField l).injective l
  have eb : ∀ g, ((um l (ez l g) : (ZMod l)ˣ) : ZMod l) = (modCyclotomicCharacter l g : (ZMod l)ˣ) := fun g => rfl
  have hR : IsHom (Gal k) (md (twEps ρ x)) := fun p hp q hq => Units.ext (by
    rw [Units.val_mul, md_twEps_val_eq_smul, md_twEps_val_eq_smul, md_twEps_val_eq_smul, hρ p hp q hq, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      eb, eb, eb, map_mul, Units.val_mul, mul_pow])
  let r : G → GL (Fin 2) (kl l) := fun g => ResidualCompatibleSystem.cj 1 (md (twEps ρ x) g)
  have hr : ∀ p ∈ Gal k, ∀ q ∈ Gal k, r (p * q) = r p * r q := fun p hp q hq => by
    show ResidualCompatibleSystem.cj 1 _ = ResidualCompatibleSystem.cj 1 _ * ResidualCompatibleSystem.cj 1 _
    rw [hR p hp q hq, ResidualCompatibleSystem.conjCoeffChange_mul]
  have Hle : Gal k ⊓ Gal (cyc l) ≤ Gal k := inf_le_left
  have nrm : ∀ s ∈ Gal k, ∀ h ∈ Gal k ⊓ Gal (cyc l), s⁻¹ * h * s ∈ Gal k ⊓ Gal (cyc l) := fun s hs h hh =>
    Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem hs) (Subgroup.mem_inf.1 hh).1) hs, mem_cyc (by
      rw [map_mul, map_mul, modCyclotomicCharacter_one (Subgroup.mem_inf.1 hh).2, mul_one, map_inv, inv_mul_cancel])⟩
  intro V hV
  by_contra hne
  push Not at hne
  obtain ⟨v, v0, hv⟩ := exists_line hne.1 hne.2
  have rEq : ∀ h ∈ Gal k ⊓ Gal (cyc l), r h = red (repOverIntegralClosure ρ) h := fun h hh => by
    show ResidualCompatibleSystem.cj 1 _ = _
    rw [cj_one_eq_map_jz, red_zR_eq_map_jz]
    congr 1
    refine Units.ext ?_
    rw [md_twEps_val_eq_smul, eb, modCyclotomicCharacter_one hh.2]
    simp
  have hvH : ∀ h ∈ Gal k ⊓ Gal (cyc l), RankTwoStableLines.IsEigenvectorOrZero (r h) v := fun h hh => by
    rw [rEq h hh]
    exact hv _ (hV h hh)
  obtain ⟨x₀, x0, hx⟩ : ∃ x₀ : Fin 2 → kl l, x₀ ≠ 0 ∧ ∀ g ∈ Gal k, RankTwoStableLines.IsEigenvectorOrZero (r g) x₀ := by
    by_cases hs : ∀ g ∈ Gal k, RankTwoStableLines.IsEigenvectorOrZero (r g) v
    · exact ⟨v, v0, hs⟩
    · have hs' := hs
      push Not at hs'
      obtain ⟨s, s1, s2⟩ := hs'
      have hu : ¬ ∃ t : kl l, (r s).val *ᵥ v = t • v := fun ⟨t, e⟩ => s2 ⟨t, e⟩
      have hcard := not_dvd_card_inertia_image hR hIk v0 hu hvH (eig_conj hr Hle nrm hvH s1)
      have gen := hgen hcard
      refine stab_line hr Hle nrm (hIk hg₁) ?_ (fun g hg => ?_) v0 hvH hs
      · show (ResidualCompatibleSystem.cj 1 _).val.trace ≠ 0
        rw [ResidualCompatibleSystem.conjCoeffChange_trace]
        exact (_root_.map_ne_zero _).2 ht
      · obtain ⟨z, hz, ez₁⟩ := hI.2.1 l P hP hlP (ez l g)
        obtain ⟨m, em⟩ := gen z hz
        have zk := hIk hz
        have e1 : modCyclotomicCharacter l z = modCyclotomicCharacter l g := by rw [← um_ez_eq_modCyclotomicCharacter, ← um_ez_eq_modCyclotomicCharacter, ez₁]
        refine ⟨m, z⁻¹ * g, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem zk) hg, mem_cyc (by rw [map_mul, map_inv, e1, inv_mul_cancel])⟩, ?_⟩
        have : r g = r z * r (z⁻¹ * g) := by
          rw [← hr _ zk _ (mul_mem (inv_mem zk) hg), mul_inv_cancel_left]
        have e0 : r z = r g₁ ^ m := by
          show ResidualCompatibleSystem.cj 1 _ = ResidualCompatibleSystem.cj 1 _ ^ m
          rw [em, cj_one_eq_map_jz, cj_one_eq_map_jz, map_pow]
        rw [this, e0]
  obtain ⟨Y, hY⟩ := tri_of (S := (Gal k : Set G)) (r := fun g => ResidualCompatibleSystem.cj 1 (md ρ g)) x0 fun g hg => by
    obtain ⟨t, ht⟩ := hx g hg
    have e : (r g).val = zmodCastToCharField l (((um l (ez l g) : (ZMod l)ˣ) : ZMod l) ^ x) • (ResidualCompatibleSystem.cj 1 (md ρ g)).val := by
      show (ResidualCompatibleSystem.cj 1 _).val = _
      rw [cj_one_eq_map_jz, cj_one_eq_map_jz]
      show (md (twEps ρ x) g).val.map (zmodCastToCharField l) = _ • (md ρ g).val.map (zmodCastToCharField l)
      rw [md_twEps_val_eq_smul]
      ext i j
      simp
    have u0 : zmodCastToCharField l (((um l (ez l g) : (ZMod l)ˣ) : ZMod l) ^ x) ≠ 0 :=
      (_root_.map_ne_zero _).2 (pow_ne_zero _ (Units.ne_zero _))
    refine ⟨(zmodCastToCharField l (((um l (ez l g) : (ZMod l)ˣ) : ZMod l) ^ x))⁻¹ * t, ?_⟩
    rw [e, Matrix.smul_mulVec] at ht
    rw [mul_smul, ← ht, smul_smul, inv_mul_cancel₀ u0, one_smul]
  refine noS (Y * 1) fun g hg => ?_
  have := hY g hg
  simpa [ResidualCompatibleSystem.cj] using this

theorem irr_two (hIn : CrystallineInertiaParallelWeight) : IrrW := by
  intro w n k M N a d B b hTR hM hN n0 hint hpure hex
  have hI := EllipticTateModule.ine
  have hfd := hTR.1
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  obtain ⟨h, h0, hprin⟩ := principal' k hfd
  let W₀ : ℕ := 4 * ∏ p ∈ B.filter Nat.Prime, p
  have W0 : 0 < W₀ := Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos)
  have hW : ∀ p ∈ B, p.Prime → 4 * p ∣ W₀ := fun p hp pp =>
    mul_dvd_mul_left 4 (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, pp⟩))
  have fdW := DworkFamily.M.MonodromyTraceIdentity.fd_cyc W0
  obtain ⟨c, hc⟩ := (EllipticTateModule.sel (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)).1 ((N ⊔ (k ⊔ M)) ⊔ cyc W₀) B
    (fd_sup (fd_sup hN (fd_sup hfd hM)) fdW)
  have spl : ∀ l, SplC l ((N ⊔ (k ⊔ M)) ⊔ cyc W₀) → SplC l N ∧ SplC l k ∧ SplC l M ∧ SplC l (cyc W₀) := fun l s =>
    ⟨fun P a b => (s P a b).trans (Gal_anti (le_sup_left.trans le_sup_left)),
      fun P a b => (s P a b).trans (Gal_anti ((le_sup_left.trans le_sup_right).trans le_sup_left)),
      fun P a b => (s P a b).trans (Gal_anti ((le_sup_right.trans le_sup_right).trans le_sup_left)),
      fun P a b => (s P a b).trans (Gal_anti le_sup_right)⟩
  obtain ⟨nn, nn0, hMB₀⟩ := bound k hfd B (c + 1)
  have hMB : ∀ p ∈ B, p.Prime → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (normOfPlaceUnder k P - 1) * p ^ (c + 1) ∣ nn * n :=
    fun p hp pp P hP hm => (hMB₀ p hp pp P hP hm).trans (dvd_mul_right _ _)
  have hm0 : 0 < 2 * (nn * n) * h := by positivity
  obtain ⟨C, hC⟩ := in_wt hIn w (max (2 * (nn * n) * h) 5)
  obtain ⟨P₀, hP₀, off₀, hne₀⟩ : ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧
      ps (a P) (d P) (2 * (nn * n) * h) ^ 2 ≠ 4 * d P ^ (2 * (nn * n) * h) := by
    obtain ⟨l, hl, hlb, hsp, -⟩ := hc (b + C)
    have fl : Fact l.Prime := ⟨hl⟩
    obtain ⟨s1, s2, s3, -⟩ := spl l hsp
    obtain ⟨lam⟩ := ex_lam hM s3
    obtain ⟨ρ, mb⟩ := hex l lam (by omega) s1
    obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over hl
    obtain ⟨hh, h1, h2⟩ := mb.cr
    obtain ⟨x, y, -, -, ⟨g, hg, ho, -⟩, -⟩ := hC l k P ρ hh (by omega) hfd hP hlP (s2 P hP hlP)
      (h2 P hP hlP).1 (h2 P hP hlP).2 h1
    have ho' := ord_smul (md_twEps_val_eq_smul ρ x g) ho
    exact place_two hfd mb ((Ine_le_Dec P).trans (s2 P hP hlP) hg) (ho' _ hm0 (le_max_left _ _))
  have hne' : P₀.under (𝓞 k) ≠ ⊥ := by
    have := (WeilDeligneTheory.ptP k inferInstance P₀ hP₀).ov
    exact this ▸ (WeilDeligneTheory.ptP k inferInstance P₀ hP₀).v.ne_bot
  obtain ⟨π, hspan⟩ := hprin (P₀.under (𝓞 k)) hne'
  have q0 : 0 < normOfPlaceUnder k P₀ := Nat.pos_of_ne_zero fun e => hne' (Ideal.absNorm_eq_zero_iff.1 (by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact e))
  obtain ⟨hd1, hp1⟩ := hpure P₀ hP₀ off₀
  have hdi : IsIntegral ℤ (d P₀) := IsIntegral.of_pow n0 (by
    rw [hd1]
    exact IsIntegral.pow (by simpa using isIntegral_algebraMap (R := ℤ) (A := M) (x := (normOfPlaceUnder k P₀ : ℤ))) _)
  have hdm : d P₀ ^ (2 * (nn * n) * h) = (normOfPlaceUnder k P₀ : M) ^ (w * (2 * (nn * n) * h)) := by
    have e1 : 2 * (nn * n) * h = n * (2 * nn * h) := by ring
    rw [e1, pow_mul, hd1, ← pow_mul]
    congr 1
    ring
  obtain ⟨ba, hba⟩ := avoid_two k M hTR hM π (2 * (nn * n)) (normOfPlaceUnder k P₀) (2 * (nn * n) * h) w (a P₀) (d P₀) (hint _) hdi q0
    hdm hp1 hne₀
  obtain ⟨b0, hb0⟩ := nat_bound hP₀
  obtain ⟨l, hl, hlb, hsp, hcl⟩ := hc (b + C + 7 + ba + b0 + W₀)
  have fl : Fact l.Prime := ⟨hl⟩
  obtain ⟨hspN, hspk, s3, s4⟩ := spl l hsp
  obtain ⟨lam⟩ := ex_lam hM s3
  refine ⟨l, fl, lam, by omega, hspN, hspk, fun ρ mb => ?_⟩
  have hWl : W₀ ∣ l - 1 := dvd_sub_one_of_splC_cyc s4 W0 fun d => by
    have := Nat.le_of_dvd W0 d
    omega
  have hc2 : ∀ p ∈ B, p.Prime → ¬ p ^ (c + 1) ∣ l ^ 2 - 1 := fun p hp pp =>
    not_dvd2 pp hl.one_lt ((hW p hp pp).trans hWl) (hcl p hp pp)
  obtain ⟨hh, h1, h2⟩ := mb.cr
  have hO := fun (P : Ideal Zb) (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) =>
    hC l k P ρ hh (by omega) hfd hP hlP (hspk P hP hlP) (h2 P hP hlP).1 (h2 P hP hlP).2 h1
  have noS : ∀ Y : GL (Fin 2) (kl l), (∀ g ∈ Gal k, (ResidualCompatibleSystem.cj Y (md ρ g)).val 1 0 = 0) → False := fun Y st =>
    noLine (W := w) hI EllipticTateModule.rec mb hfd hspk rfl hP₀ off₀ (hb0 l hl (by omega)) hspan
      (fun e u A D => hba l (by omega) lam e u A D) hMB hc2 Y st fun P hP hlP => by
        obtain ⟨x, y, xy, s, -, c2⟩ := hO P hP hlP
        exact ⟨x, y, by omega, by omega, c2 Y fun g hg => by rw [red_zR_eq_map_jz]; exact st g hg.2⟩
  obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over hl
  obtain ⟨x, y, -, -, ⟨g₁, hg₁, ho₁, hgen⟩, -⟩ := hO P hP hlP
  have hIk : Ine P ≤ Gal k := (Ine_le_Dec P).trans (hspk P hP hlP)
  exact irr_of hP hlP hIk (ResidualCompatibleSystem.isHom_md (hom_of mb.rep)) hg₁
    (tr_ne _ (ho₁ 2 two_pos ((by norm_num : 2 ≤ 5).trans (le_max_right _ _)))) hgen noS
end TotallyRealModularity.RankTwoStableLines₂.CyclotomicRestrictionIrreducible

namespace TotallyRealModularity
theorem irrWOf : ResiduallyIrreducible.IrrWOf := RankTwoStableLines₂.CyclotomicRestrictionIrreducible.irr_two
end TotallyRealModularity
end
end
