import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.PeriodicFunctions
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Isotypic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tropical
open Matrix Family Reduction.Rosati Reduction.Fock
open Forms.Siegel (e e_add e_zero)
open Forms.Siegel.Theta (e_ne_zero e_eq_one_iff)

variable {K : Type} [NormedField K] (ι : ℂ →+* K) {d g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {k l m : ℕ}
  {a b : Fin (g + g) → ℚ} {f F G : (Fin (g + g) → ℝ) → ℂ}

theorem e_natCast_mul (k : ℕ) (z : ℂ) : e (k * z) = e z ^ k := by
  rw [e, e, ← Complex.exp_nat_mul]
  ring_nf

theorem norm_e (q : ℚ) : ‖ι (e q)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) q.den_nz, ← norm_pow, ← map_pow, ← e_natCast_mul,
    e_eq_one_iff.2 ⟨q.num, mod_cast q.den_mul_eq_num⟩, map_one, norm_one]

theorem norm_semicharacter (n : Fin (g + g) → ℤ) : ‖ι (semicharacter n)‖ = 1 := norm_e ι _

theorem semicharacter_nsmul (m : ℕ) (n : Fin (g + g) → ℤ) :
    semicharacter (m • n) = semicharacter n ^ m ^ 2 := by
  simp only [semicharacter, ← e_natCast_mul, Pi.smul_apply, smul_mul_smul_comm, ← Finset.smul_sum]
  exact congrArg e (by simp; ring)

theorem norm_weyl_weyl (B : Matrix (Fin d) (Fin d) ℚ) (a b : Fin d → ℚ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    ‖ι (weyl B (toReal a) (weyl B (toReal b) f) x)‖ = ‖ι (weyl B (toReal (a + b)) f x)‖ := by
  rw [weyl_weyl, phase_toReal, Pi.smul_apply, smul_eq_mul, ι.map_mul, norm_mul, norm_e, one_mul,
    map_add toReal]

theorem norm_weyl_toReal (B : Matrix (Fin d) (Fin d) ℚ) (a x : Fin d → ℚ) (f : (Fin d → ℝ) → ℂ) :
    ‖ι (weyl B (toReal a) f (toReal x))‖ = ‖ι (f (toReal (x + a)))‖ := by
  simpa only [weyl_apply_zero] using norm_weyl_weyl ι B x a f 0

variable (Ω k b F) in
structure IsTheta : Prop where
  mem : F ∈ sections Ω (k • riemannForm ℚ g)
  weyl_eq : ∀ n : Fin (g + g) → ℤ, weyl (k • riemannForm ℚ g) (toReal (Int.cast ∘ n)) F =
    (semicharacter n ^ k * e (b ⬝ᵥ riemannForm ℚ g *ᵥ (Int.cast ∘ n) : ℚ)) • F

theorem isTheta_theta (hΩ : IsPeriodMatrix Ω) : IsTheta Ω 1 0 (theta Ω) :=
  ⟨by simpa using theta_mem_sections hΩ, fun n => by simp [weyl_intCast_theta]⟩

theorem IsTheta.mul (h : IsTheta Ω k a F) (h' : IsTheta Ω l b G) : IsTheta Ω (k + l) (a + b) (F * G) := by
  refine ⟨add_smul k l (riemannForm ℚ g) ▸ SetLike.mul_mem_graded h.mem h'.mem, fun n => ?_⟩
  rw [add_smul, weyl_mul, h.weyl_eq, h'.weyl_eq, smul_mul_smul_comm, add_dotProduct, Rat.cast_add, e_add,
    pow_add, mul_mul_mul_comm]

theorem IsTheta.pow (h : IsTheta Ω k b F) (l : ℕ) : IsTheta Ω (l * k) ((l : ℚ) • b) (F ^ l) := by
  refine ⟨mul_smul l k (riemannForm ℚ g) ▸ SetLike.pow_mem_graded l h.mem, fun n => ?_⟩
  rw [mul_smul l, weyl_pow, h.weyl_eq, smul_pow, smul_dotProduct, smul_eq_mul, Rat.cast_mul,
    Rat.cast_natCast, e_natCast_mul, mul_pow, pow_mul']

theorem IsTheta.translate (h : IsTheta Ω k b F) (a : Fin (g + g) → ℚ) :
    IsTheta Ω k (b + (k : ℚ) • a) (weyl (k • riemannForm ℚ g) (toReal a) F) := by
  refine ⟨weyl_mem_sections h.mem _, fun n => ?_⟩
  rw [add_dotProduct, Rat.cast_add, e_add, ← mul_assoc, mul_comm, mul_smul, ← map_smul, ← h.weyl_eq,
    weyl_weyl, weyl_weyl, smul_smul, add_comm (toReal a), phase_toReal, phase_toReal, ← e_add]
  congr 2
  simp only [smul_mulVec, dotProduct_smul, smul_dotProduct, riemannForm_swap a (Int.cast ∘ n)]
  simp
  ring

variable (Ω) in
def weylAbs (x : Fin (g + g) → ℝ) (a : Fin (g + g) → ℚ) : ℝ := ‖ι (weylTheta Ω a x)‖

theorem weylAbs_zero : weylAbs ι Ω 0 = thetaAbs ι Ω := by
  ext
  simp [weylAbs, weylTheta, thetaAbs]

theorem weylAbs_nonneg (x : Fin (g + g) → ℝ) (a : Fin (g + g) → ℚ) : 0 ≤ weylAbs ι Ω x a := norm_nonneg _

theorem thetaAbs_nonneg (a : Fin (g + g) → ℚ) : 0 ≤ thetaAbs ι Ω a := norm_nonneg _

variable (Ω) in
theorem isPeriodic_weylAbs (x : Fin (g + g) → ℝ) : IsPeriodic (weylAbs ι Ω x) := fun a n => by
  rw [weylAbs, weylTheta, ← norm_weyl_weyl, weyl_intCast_theta]
  simp [norm_semicharacter, weylAbs, weylTheta]

variable (Ω) in
theorem isPeriodic_thetaAbs : IsPeriodic (thetaAbs ι Ω) := weylAbs_zero ι (Ω := Ω) ▸ isPeriodic_weylAbs ι Ω 0

variable (Ω k b) in
def IsThetaAbs (φ : (Fin (g + g) → ℝ) → (Fin (g + g) → ℚ) → ℝ) : Prop :=
  ∃ F, IsTheta Ω k b F ∧ ∀ x a, φ x a = ‖ι (weyl (k • riemannForm ℚ g) (toReal a) F x)‖

theorem isThetaAbs_weylAbs (hΩ : IsPeriodMatrix Ω) : IsThetaAbs ι Ω 1 0 (weylAbs ι Ω) :=
  ⟨_, isTheta_theta hΩ, fun x a => by rw [one_smul]; rfl⟩

namespace IsThetaAbs
variable {ι} {φ ψ : (Fin (g + g) → ℝ) → (Fin (g + g) → ℚ) → ℝ} (h : IsThetaAbs ι Ω k b φ)
include h

theorem of_eq (hk : k = l) (hb : b = a) : IsThetaAbs ι Ω l a φ := hk ▸ hb ▸ h

theorem nonneg (x : Fin (g + g) → ℝ) (a : Fin (g + g) → ℚ) : 0 ≤ φ x a :=
  h.elim fun _ H => H.2 x a ▸ norm_nonneg _

theorem mul (h' : IsThetaAbs ι Ω l a ψ) : IsThetaAbs ι Ω (k + l) (b + a) fun x u => φ x u * ψ x u := by
  obtain ⟨⟨F, hF, H⟩, G, hG, H'⟩ := And.intro h h'
  exact ⟨_, hF.mul hG, fun x u => by simp only [H, H', add_smul, weyl_mul, Pi.mul_apply, ι.map_mul, norm_mul]⟩

theorem pow (l : ℕ) : IsThetaAbs ι Ω (l * k) ((l : ℚ) • b) fun x u => φ x u ^ l := by
  obtain ⟨F, hF, H⟩ := h
  exact ⟨_, hF.pow l, fun x u => by simp only [H, mul_smul, weyl_pow, Pi.pow_apply, ι.map_pow, norm_pow]⟩

theorem translate (a : Fin (g + g) → ℚ) : IsThetaAbs ι Ω k (b + (k : ℚ) • a) fun x u => φ x (u + a) := by
  obtain ⟨F, hF, H⟩ := h
  exact ⟨_, hF.translate a, fun x u => by simp only [H, norm_weyl_weyl]⟩

theorem isPeriodic (x : Fin (g + g) → ℝ) : IsPeriodic (φ x) := fun a n => by
  obtain ⟨F, hF, H⟩ := h
  rw [H, H, ← norm_weyl_weyl, hF.weyl_eq]
  simp [norm_semicharacter, norm_e]

end IsThetaAbs

variable [IsUltrametricDist K]

theorem exists_norm_coeff_le {κ : Type} {ψ : κ → AddChar (Fin d → ℤ) ℂ} (hψ : ψ.Injective) {s : Finset κ}
    (u : κ → ℂ) {N : ℕ} [NeZero N] (hN : ‖(N : K)‖ = 1)
    (h : ∀ n m, ∑ j ∈ s, u j * ψ j (N • m) * ψ j n = ∑ j ∈ s, u j * ψ j n) {k : κ} (hk : k ∈ s) (hu : u k ≠ 0) :
    (∀ m, ψ k (N • m) = 1) ∧ ∃ n, ‖ι (u k)‖ ≤ ‖ι (∑ j ∈ s, u j * ψ j n)‖ := by
  have order (j) (hj : j ∈ s) (hu : u j ≠ 0) (m) : ψ j (N • m) = 1 :=
    (mul_eq_left₀ hu).1 <| linearIndependent_iff'ₛ.1 ((linearIndependent_monoidHom _ ℂ).comp _
      (AddChar.toMonoidHomEquiv.injective.comp hψ)) s (fun j => u j * ψ j (N • m)) u
      (funext fun n => by rw [Finset.sum_apply, Finset.sum_apply]; exact h n.toAdd m) j hj
  have unit (n) : ‖ι (ψ k n)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne N), ← norm_pow, ← map_pow,
      ← AddChar.map_nsmul_eq_pow, order k hk hu, map_one, norm_one]
  have mean : ∑ r : Fin d → ZMod N, (∑ j ∈ s, u j * ψ j (ZMod.cast ∘ r)) / ψ k (ZMod.cast ∘ r) = N ^ d * u k := by
    simp only [Finset.sum_div, mul_div_assoc, ← AddChar.div_apply']
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k hk fun j hj hjk => ?_]
    · simp
    obtain h₀ | h₀ := eq_or_ne (u j) 0
    · simp [h₀]
    obtain ⟨m, hm⟩ := AddChar.ne_one_iff.1 (div_ne_one.2 (hψ.ne hjk))
    rw [← Finset.mul_sum]
    refine mul_eq_zero_of_right _ (eq_zero_of_mul_eq_self_left hm ?_)
    simp only [Finset.mul_sum, ← AddChar.map_add_eq_mul]
    refine Fintype.sum_equiv (.addLeft (Int.cast ∘ m)) _ _ (apply_cast_add _ (fun n m => ?_) m)
    simp only [AddChar.map_add_eq_mul, AddChar.div_apply', order j hj h₀, order k hk hu, div_one, mul_one]
  obtain ⟨r, -, hr⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
    fun r : Fin d → ZMod N => ι ((∑ j ∈ s, u j * ψ j (ZMod.cast ∘ r)) / ψ k (ZMod.cast ∘ r))
  rw [← map_sum, mean] at hr
  exact ⟨order k hk hu, ZMod.cast ∘ r, by simpa [hN, unit] using hr⟩

theorem exists_norm_component_le [NeZero m] (hm : ‖(m : K)‖ = 1) (hi : ∀ n, shift (m • n) f = f) {κ : Type}
    {a : κ → Fin (g + g) → ℚ} {s : Finset κ} {c : κ → ℂ} (ha : (fun j => character (a j)).Injective)
    (hc : ∑ j ∈ s, c j • weyl (riemannForm ℚ g) (toReal (a j)) (theta Ω) = f) {k : κ} (hk : k ∈ s)
    (x : Fin (g + g) → ℝ) (v : Fin (g + g) → ℚ) (h₀ : ‖ι (c k)‖ * weylAbs ι Ω x (v + a k) ≠ 0) :
    ∃ l n : Fin (g + g) → ℤ, a k = (m⁻¹ : ℚ) • (Int.cast ∘ l) ∧
      ‖ι (c k)‖ * weylAbs ι Ω x (v + a k) ≤ ‖ι (weyl (riemannForm ℚ g) (toReal (v + Int.cast ∘ n)) f x)‖ := by
  let u (j) := c j * weyl (riemannForm ℚ g) (toReal v) (weyl (riemannForm ℚ g) (toReal (a j)) (theta Ω)) x
  have : ‖ι (u k)‖ = ‖ι (c k)‖ * weylAbs ι Ω x (v + a k) := by
    rw [ι.map_mul, norm_mul, norm_weyl_weyl]
    rfl
  rw [← this] at h₀ ⊢
  have expand (n l) : ∑ j ∈ s, u j * character (a j) (m • l) * character (a j) n =
      weyl (riemannForm ℚ g) (toReal v) (shift n f) x := by
    rw [← hi l, ← hc, map_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.map_smul, shift_weyl_theta, Pi.smul_apply, smul_eq_mul, u]
    ring
  have expand₀ (n) := expand n 0
  simp only [smul_zero, AddChar.map_zero_eq_one, mul_one] at expand₀
  obtain ⟨order, n, hn⟩ := exists_norm_coeff_le ι ha u hm
    (fun n l => (expand n l).trans (expand₀ n).symm) hk (by simpa using h₀)
  have integral (i) : ∃ l : ℤ, a k i * m = l := by
    have := order (Pi.single i 1)
    rw [← Pi.single_smul, character_single, e_eq_one_iff, nsmul_one] at this
    exact mod_cast this
  choose l hl using integral
  rw [expand₀, shift, LinearMap.smul_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
    ι.map_mul (_⁻¹), norm_mul, map_inv₀, norm_inv, norm_semicharacter, inv_one, one_mul, norm_weyl_weyl] at hn
  exact ⟨l, _, by ext i; simp [← hl, mul_comm (a k i), NeZero.ne], hn⟩

theorem exists_forall_norm_le (hΩ : IsPeriodMatrix Ω) [NeZero m] (hm : ‖(m : K)‖ = 1)
    (hf : f ∈ sections Ω (riemannForm ℚ g))
    (hi : ∀ n, weyl (riemannForm ℚ g) (toReal (Int.cast ∘ (m • n))) f = semicharacter (m • n) • f) :
    ∃ C ≥ 0, ∀ x v, ‖ι (weyl (riemannForm ℚ g) (toReal v) f x)‖ ≤ C * divisionMax m (weylAbs ι Ω x) ((m : ℚ) • v) ∧
      ∃ n : Fin (g + g) → ℤ, C * weylAbs ι Ω x v ≤
        ‖ι (weyl (riemannForm ℚ g) (toReal (v + (m⁻¹ : ℚ) • (Int.cast ∘ n))) f x)‖ := by
  have m₀ := NeZero.ne (m : ℚ)
  obtain ⟨κ, a, s, c, ha, hc⟩ := exists_sum_eq (N := m * 2) hΩ hf fun n => by
    rw [← intCast_comp_nsmul, mul_smul, hi, smul_comm m, semicharacter_two_nsmul, one_smul]
  have H := @exists_norm_component_le _ _ ι _ _ _ _ _ _ hm (fun n => by
    rw [shift, LinearMap.smul_apply, mulVec_smul, hi]; exact inv_smul_smul₀ (e_ne_zero _) _) _ _ _ _ ha hc
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact ⟨0, le_rfl, by simp [← hc]⟩
  obtain ⟨k, hk, large⟩ := s.exists_max_image (fun j => ‖ι (c j)‖) hs
  refine ⟨‖ι (c k)‖, norm_nonneg _, fun x v => ⟨?_, ?_⟩⟩
  · rw [← hc, map_sum, Finset.sum_apply, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty hs fun j hj => ?_
    rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, ι.map_mul, norm_mul, norm_weyl_weyl]
    obtain h₀ | h₀ := eq_or_ne (‖ι (c j)‖ * weylAbs ι Ω x (v + a j)) 0
    · exact h₀.trans_le (mul_nonneg (norm_nonneg _) (divisionMax_nonneg (weylAbs_nonneg ι x) _))
    obtain ⟨l, -, hl, -⟩ := H hj x v h₀
    exact mul_le_mul (large j hj) ((isPeriodic_weylAbs ι Ω x).le_divisionMax_of_mul_eq m l fun i => by
      simp [hl]; field_simp) (norm_nonneg _) (norm_nonneg _)
  · obtain h₀ | h₀ := eq_or_ne (‖ι (c k)‖ * weylAbs ι Ω x v) 0
    · exact ⟨0, h₀.trans_le (norm_nonneg _)⟩
    obtain ⟨l, n, hl, hn⟩ := H hk x (v - a k) (by rwa [sub_add_cancel])
    rw [sub_add_cancel, show v - a k + Int.cast ∘ n = v + (m⁻¹ : ℚ) • (Int.cast ∘ (m • n - l)) by
      ext i; simp [hl]; field_simp; ring] at hn
    exact ⟨_, hn⟩

variable {ι} in
theorem IsThetaAbs.exists_divisionMax_eq_mul_stoneVonNeumann {φ} (h : IsThetaAbs ι Ω (m ^ 2) b φ) (hΩ : IsPeriodMatrix Ω) [NeZero m]
    (hm : ‖(m : K)‖ = 1) :
    ∃ C ≥ 0, ∀ x y, divisionMax (m ^ 2) (φ x) y = C * divisionMax m (weylAbs ι Ω ((m : ℝ) • x)) (y + b) := by
  have m₀ := NeZero.ne (m : ℚ)
  obtain ⟨F, hF, H⟩ := (h.translate (-((m : ℚ) ^ 2)⁻¹ • b)).of_eq (a := 0) rfl (by simp [m₀])
  let α : Matrix (Fin (g + g)) (Fin (g + g)) ℚ := (m⁻¹ : ℚ) • 1
  have hα : αᵀ * (m ^ 2 • riemannForm ℚ g) * α = riemannForm ℚ g := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    simp [α, sq, mul_smul, m₀]
  have pull (v) : weyl (riemannForm ℚ g) (toReal v) (pullback α F) =
      pullback α (weyl (m ^ 2 • riemannForm ℚ g) (toReal ((m⁻¹ : ℚ) • v)) F) := by
    conv_lhs => rw [← hα, weyl_pullback, ← toReal_mulVec, smul_mulVec, one_mulVec]
  have value (x v) : ‖ι (weyl (riemannForm ℚ g) (toReal v) (pullback α F) ((m : ℝ) • x))‖ =
      φ x ((m⁻¹ : ℚ) • v + -((m : ℚ) ^ 2)⁻¹ • b) := by
    rw [pull, pullback, show α.map (Rat.castHom ℝ) *ᵥ (m : ℝ) • x = x by
      ext i; simp [α, smul_one_eq_diagonal, NeZero.ne], ← H]
  obtain ⟨C, hC, bound⟩ := exists_forall_norm_le ι hΩ hm (f := pullback α F)
    (hα ▸ pullback_mem_sections hF.mem (IsRationalHom.one.smul _)) fun n => by
      rw [pull, show (m⁻¹ : ℚ) • (Int.cast ∘ (m • n) : _ → ℚ) = Int.cast ∘ n by ext; simp [m₀], hF.weyl_eq,
        semicharacter_nsmul]
      ext
      simp [pullback]
  refine ⟨C, hC, fun x y => le_antisymm (ciSup_le fun n => ?_) ?_⟩
  · have := (bound ((m : ℝ) • x) ((m⁻¹ : ℚ) • (y + b + Int.cast ∘ n))).1
    rw [value, smul_inv_smul₀ m₀, isPeriodic_divisionMax] at this
    exact le_of_eq_of_le (congrArg _ (by module)) this
  · obtain ⟨l, hl⟩ := (isPeriodic_weylAbs ι Ω ((m : ℝ) • x)).exists_eq_divisionMax m (y + b)
    obtain ⟨n, hn⟩ := (bound ((m : ℝ) • x) ((m⁻¹ : ℚ) • (y + b + Int.cast ∘ l))).2
    rw [hl, value] at hn
    exact hn.trans ((h.isPeriodic x).le_divisionMax_of_mul_eq _ (l + n) fun i => by simp; field_simp; ring)

end MainClauses.AnabelianReciprocity.ProP.Two.Tropical
