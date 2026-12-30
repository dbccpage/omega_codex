import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.TestFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Function Matrix Topology Filter
namespace KappaUniqueness
open ArtinAllFields.EF.Op ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec

variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem continuous_det {N : ℕ} : Continuous fun g : GL (Fin N) K => g.val.det := Units.continuous_val.matrix_det

theorem det_ne_zero {N : ℕ} (g : GL (Fin N) K) : g.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero

theorem cyc_det_near {N : ℕ} (g : GL (Fin N) K) (e : ℕ) :
    ∀ᶠ h in 𝓝 g, (p : ℤ_[p]) ^ e ∣ ArtinAllFields.EF.Op.cyc h.val.det - ArtinAllFields.EF.Op.cyc g.val.det := by
  have t : Tendsto (fun h : GL (Fin N) K => h.val.det / g.val.det) (𝓝 g) (𝓝 1) := by
    have := ((continuous_det (K := K) (N := N)).div_const g.val.det).tendsto g
    rwa [div_self (det_ne_zero g)] at this
  filter_upwards [t.eventually (cyc_near e)] with h hh
  have eq : h.val.det = g.val.det * (h.val.det / g.val.det) := by field_simp [det_ne_zero g]
  rw [eq, cyc_mul (det_ne_zero g) (div_ne_zero (det_ne_zero h) (det_ne_zero g)), ← mul_sub_one]
  exact Dvd.dvd.mul_left hh _

theorem map_toQuadraticIntegers_sub_mem_pow {B : Type} [CommRing B] (j : Z2 p →+* B) {I : Ideal B} (hI : (p : B) ∈ I) {x y : ℤ_[p]} {e : ℕ}
    (h : (p : ℤ_[p]) ^ e ∣ x - y) : j (toUnramifiedQuadraticIntegers x) - j (toUnramifiedQuadraticIntegers y) ∈ I ^ e := by
  obtain ⟨k, hk⟩ := h
  rw [← map_sub, ← map_sub, hk, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hI e)

theorem pow_dvd_pow_sub {x y : ℤ_[p]} {e : ℕ} (h : (p : ℤ_[p]) ^ e ∣ x - y) (a : ℕ) : (p : ℤ_[p]) ^ e ∣ x ^ a - y ^ a :=
  h.trans (sub_dvd_pow_sub_pow x y a)

theorem isCont_cyc_ind {N : ℕ} {B : Type} [CommRing B] (j : Z2 p →+* B) {I : Ideal B} (hI : (p : B) ∈ I) (a : ℕ)
    {T : Set (GL (Fin N) K)} (hT : IsClopen T) (hTc : T ⊆ cpt K N) :
    IsCont I fun l : GL (Fin N) K => j (toUnramifiedQuadraticIntegers (ArtinAllFields.EF.Op.cyc l.val.det ^ a)) * (if l ∈ T then 1 else 0) := by
  refine IsCont.of_near (HasCompactSupport.intro RationalInterpolation.isCompact_cpt fun l hl => ?_) fun e g => ?_
  · rw [if_neg fun h => hl (hTc h), mul_zero]
  by_cases hg : g ∈ T
  · filter_upwards [hT.isOpen.mem_nhds hg, cyc_det_near g e] with h hh d
    rw [if_pos hh, if_pos hg, mul_one, mul_one]
    exact map_toQuadraticIntegers_sub_mem_pow j hI (pow_dvd_pow_sub d a)
  · filter_upwards [hT.compl.isOpen.mem_nhds hg] with h hh
    have hh' : h ∉ T := hh
    simp [hh', hg]

theorem isCont_ind {N : ℕ} {B : Type} [CommRing B] (I : Ideal B) {T : Set (GL (Fin N) K)} (hT : IsClopen T) (hTc : T ⊆ cpt K N) :
    IsCont I fun l : GL (Fin N) K => if l ∈ T then (1 : B) else 0 :=
  ⟨HasCompactSupport.intro RationalInterpolation.isCompact_cpt fun l hl => if_neg fun h => hl (hTc h), fun _ => (isLocallyConstant_ind hT).comp _⟩

section Mu
variable [Fact (7 ≤ p)] {𝔈 : Curve p} (F : Model 𝔈 K) (s : Bool) {a b : ℕ} [NeZero a] [NeZero b] {G : Type} [CommGroup G]
  [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Z2 p) Λ]

variable (E) in
def ind₁ (N n : ℕ) [NeZero N] (t : Z2 p) (l : GL (Fin N) K) : E.𝔸 Λ := if l ∈ Slab p F N n t then 1 else 0

variable (E a) in
def cy₂ (N n : ℕ) [NeZero N] (t : Z2 p) (l : GL (Fin N) K) : E.𝔸 Λ :=
  algebraMap (Z2 p) (E.𝔸 Λ) (toUnramifiedQuadraticIntegers (ArtinAllFields.EF.Op.cyc l.val.det ^ a)) * (if l ∈ Slab p F N n t then 1 else 0)

variable (E a b) in
def cz (z : (Z2 p)ˣ) : E.𝔸 Λ := algebraMap (Z2 p) (E.𝔸 Λ) (toUnramifiedQuadraticIntegers (ArtinAllFields.EF.Op.cyc (cen b F z).val.det ^ a))

theorem isCont_ind₁ (N n : ℕ) [NeZero N] (t : Z2 p) : IsCont (E.𝕀 Λ) (ind₁ (F := F) (E := E) (Λ := Λ) N n t) :=
  isCont_ind _ (isClopen_slab F N n t) (slab_subset_cpt F N n t)

theorem isCont_cy₂ (N n : ℕ) [NeZero N] (t : Z2 p) : IsCont (E.𝕀 Λ) (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) N n t) :=
  isCont_cyc_ind _ (ArtinAllFields.EF.Op.Weak.p_mem Λ E) a (isClopen_slab F N n t) (slab_subset_cpt F N n t)

theorem cterm_cen (n : ℕ) (w : Z2 p × Z2 p) (z : (Z2 p)ˣ × (Z2 p)ˣ) (l₁ : GL (Fin a) K) (l₂ : GL (Fin b) K) :
    cterm (tf p F a b (E.𝔸 Λ) n w) (cen a F z.1 * l₁, cen b F z.2 * l₂) =
      (ind₁ (F := F) (E := E) (Λ := Λ) a n (w.1 * z.1) l₁ * cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z.2) *
        cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (w.2 * z.2) l₂ := by
  rw [cterm_testFunction_eq]
  simp only [cen_mul_mem_slab_iff, ind₁, cz, cy₂]
  rw [Algebra.smul_def, Units.val_mul, Matrix.det_mul, cyc_mul (det_ne_zero _) (det_ne_zero _), mul_pow, map_mul, map_mul]
  by_cases h1 : l₁ ∈ Slab p F a n (w.1 * z.1) <;> by_cases h2 : l₂ ∈ Slab p F b n (w.2 * z.2) <;> simp [h1, h2] <;> ring

theorem G_eq (n : ℕ) (w : Z2 p × Z2 p) (z : (Z2 p)ˣ × (Z2 p)ˣ) (β : ArtinSoluble.C.Rec.Pole p (F.Idx a) × ArtinSoluble.C.Rec.Pole p (F.Idx b)) :
    mu F s S Λ (fun l₁ => mu F s S Λ (fun l₂ => cterm (tf p F a b (E.𝔸 Λ) n w) (cen a F z.1 * l₁, cen b F z.2 * l₂)) β.2) β.1 =
      cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z.2 *
        (mu F s S Λ (ind₁ (F := F) (E := E) (Λ := Λ) a n (w.1 * z.1)) β.1 *
          mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (w.2 * z.2)) β.2) := by
  simp only [cterm_cen]
  have h2 (l₁ : GL (Fin a) K) : mu F s S Λ (fun l₂ => (ind₁ (F := F) (E := E) (Λ := Λ) a n (w.1 * z.1) l₁ *
      cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z.2) * cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (w.2 * z.2) l₂) β.2 =
      (ind₁ (F := F) (E := E) (Λ := Λ) a n (w.1 * z.1) l₁ * cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z.2) *
        mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (w.2 * z.2)) β.2 :=
    adic_const_mul ((isMeas F s b S Λ).dist β.2) (isCont_cy₂ F Λ b n _) _
  simp only [h2]
  have h1 := adic_mul_const ((isMeas F s a S Λ).dist β.1) (isCont_ind₁ F Λ a n (w.1 * z.1))
    (cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z.2 * mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (w.2 * z.2)) β.2)
  calc _ = mu F s S Λ (fun l₁ => ind₁ (F := F) (E := E) (Λ := Λ) a n (w.1 * z.1) l₁ *
        (cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z.2 * mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (w.2 * z.2)) β.2)) β.1 := by
          congr 1; funext l₁; ring
    _ = _ := by rw [mu, h1, ← mu]; ring

theorem ind₁_mul (N n : ℕ) [NeZero N] (t u : Z2 p) (hu : ‖ofUnramifiedQuadraticIntegers F u - 1‖ ≤ eps p n) :
    ind₁ (F := F) (E := E) (Λ := Λ) N n (t * u) = ind₁ (F := F) (E := E) (Λ := Λ) N n t := by
  funext l; simp only [ind₁, slab_mul_eq_of_norm_sub_one_le F t u hu]

theorem cy₂_mul (N n : ℕ) [NeZero N] (t u : Z2 p) (hu : ‖ofUnramifiedQuadraticIntegers F u - 1‖ ≤ eps p n) :
    cy₂ (F := F) (E := E) (Λ := Λ) (a := a) N n (t * u) = cy₂ (F := F) (E := E) (Λ := Λ) (a := a) N n t := by
  funext l; simp only [cy₂, slab_mul_eq_of_norm_sub_one_le F t u hu]

theorem det_cen (N : ℕ) (z : (Z2 p)ˣ) : (cen N F z).val.det = ofUnramifiedQuadraticIntegers F z ^ N := by
  change (algebraMap K (Matrix (Fin N) (Fin N) K) (ofUnramifiedQuadraticIntegers F z)).det = _
  rw [Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

omit [FiniteDimensional ℚ_[p] K] in
theorem ofQuadraticIntegers_ne_zero (z : (Z2 p)ˣ) : ofUnramifiedQuadraticIntegers F z ≠ 0 := fun h => by
  have := congrArg (ofUnramifiedQuadraticIntegers F) z.mul_inv
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem cz_congr_of_near_one (e : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z u : (Z2 p)ˣ, ‖ofUnramifiedQuadraticIntegers F u - 1‖ ≤ eps p n →
    cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) (z * u) - cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z ∈ E.𝕀 Λ ^ e := by
  have t : Tendsto (fun x : K => x ^ b) (𝓝 1) (𝓝 1) := by
    have := ((continuous_pow b).tendsto (1 : K)); rwa [one_pow] at this
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1 (t.eventually (cyc_near (K := K) e))
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, eps p n₀ < r := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt : (1 : ℝ) < p))
    exact ⟨k, by simpa [eps, _root_.zpow_neg, zpow_natCast, inv_pow] using hk⟩
  refine ⟨n₀, fun n hn z u hu => ?_⟩
  have hle : eps p n ≤ eps p n₀ := zpow_le_zpow_right₀ (by exact_mod_cast hp.1.one_lt.le) (by omega)
  have hd : (p : ℤ_[p]) ^ e ∣ ArtinAllFields.EF.Op.cyc ((ofUnramifiedQuadraticIntegers F u) ^ b) - 1 := hP (by rw [dist_eq_norm]; exact hu.trans_lt (hle.trans_lt hn₀))
  simp only [cz]
  refine map_toQuadraticIntegers_sub_mem_pow _ (ArtinAllFields.EF.Op.Weak.p_mem Λ E) ?_
  rw [map_mul, Units.val_mul, Matrix.det_mul, cyc_mul (det_ne_zero _) (det_ne_zero _), mul_pow, ← mul_sub_one, det_cen F b u]
  exact Dvd.dvd.mul_left (by simpa using pow_dvd_pow_sub hd a) _

end Mu

end KappaUniqueness
