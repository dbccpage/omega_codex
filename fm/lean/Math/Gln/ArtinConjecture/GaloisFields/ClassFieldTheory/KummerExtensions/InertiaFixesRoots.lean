import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.KummerInertia
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R
namespace ArtinGaloisProofs.KummerCharacter
variable {p : ℕ} [Fact p.Prime]

theorem xi_mul (D : Setting p) (j : ZMod p) {g h : 𝔾 p} (hg : g ∈ D.K1) (hh : h ∈ D.K1) :
    D.ξ j (g * h) = D.ξ j g * D.ξ j h := by
  have := D.ξ_mul' j g (D.K1_le_K hg) h (D.K1_le_K hh)
  have e := D.act_K1 hh j
  simp only [Setting.act] at e
  rw [this, e]

noncomputable def xiHom (D : Setting p) (j : ZMod p) : D.K1.toSubgroup →* D.W where
  toFun g := D.ξ j g
  map_one' := by
    have := xi_mul D j (one_mem D.K1) (one_mem D.K1)
    simpa using this
  map_mul' g h := xi_mul D j g.2 h.2

theorem eps_root {g : 𝔾 p} {a : ℕ} (h : ((eps p g : ℤ_[p]ˣ) : ℤ_[p]) = a) {n : ℕ} {t : Qb}
    (ht : t ^ p ^ n = 1) : toAbsoluteGalois p g t = t ^ a := by
  have e := cyclotomicCharacter.spec (L := Qb) p (n := n)
    ((MulSemiringAction.toRingAut GQ Qb) (toAbsoluteGalois p g)) t ht
  have e2 : ((cyclotomicCharacter Qb p) ((MulSemiringAction.toRingAut GQ Qb) (toAbsoluteGalois p g)) : ℤ_[p]) = a := h
  rw [e2, map_natCast, ZMod.val_natCast] at e
  refine e.trans ?_
  conv_rhs => rw [← Nat.div_add_mod a (p ^ n), pow_add, pow_mul, ht, one_pow, one_mul]

theorem comm_fix {τ σ : GQ} {a n : ℕ} (hτ : ∀ t : Qb, t ^ p ^ n = 1 → τ t = t ^ a)
    (hσ : ∀ t : Qb, t ^ p ^ n = 1 → σ t = t) {y : Qb} (hyτ : τ (y ^ p ^ n) = y ^ p ^ n)
    (hyσ : σ (y ^ p ^ n) = y ^ p ^ n) : (τ * σ * τ⁻¹ * (σ ^ a)⁻¹) y = y := by
  by_cases hy : y = 0
  · subst hy; simp
  set c := y ^ p ^ n with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ hy
  set ζ := σ y / y with hζ
  have hζp : ζ ^ p ^ n = 1 := by
    rw [hζ, div_pow, ← map_pow, hyσ, div_self hc0]
  have key : ∀ z : Qb, z ^ p ^ n = c → σ z = ζ * z := by
    intro z hz
    have hη : (z / y) ^ p ^ n = 1 := by rw [div_pow, hz, div_self hc0]
    have : z = (z / y) * y := by field_simp
    conv_lhs => rw [this]
    rw [map_mul, hσ _ hη, hζ]; field_simp
  have keypow : ∀ m : ℕ, ∀ z : Qb, z ^ p ^ n = c → (σ ^ m) z = ζ ^ m * z ∧ ((σ ^ m) z) ^ p ^ n = c := by
    intro m
    induction m with
    | zero => intro z hz; simp [hz]
    | succ m ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := ih z hz
      rw [pow_succ', AlgEquiv.mul_apply, key _ h2, h1]
      refine ⟨by ring, ?_⟩
      rw [mul_pow, ← h1, h2, hζp, one_mul]
  have hinvσ : ∀ z : Qb, z ^ p ^ n = c → ((σ ^ a)⁻¹ z) ^ p ^ n = c := by
    intro z hz
    have : (σ ^ a) (((σ ^ a)⁻¹ z) ^ p ^ n) = (σ ^ a) c := by
      rw [map_pow, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hz]
      have hfix : ∀ m : ℕ, (σ ^ m) c = c := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hc, hyσ]
      rw [hfix]
    exact (σ ^ a).injective this
  have hτinv : ∀ z : Qb, z ^ p ^ n = c → (τ⁻¹ z) ^ p ^ n = c := by
    intro z hz
    have : τ ((τ⁻¹ z) ^ p ^ n) = τ c := by
      rw [map_pow, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hz, hc, hyτ]
    exact τ.injective this
  set w := (σ ^ a)⁻¹ y with hw
  have hw1 : w ^ p ^ n = c := hinvσ y rfl
  have hw2 : ζ ^ a * w = y := by
    rw [← (keypow a w hw1).1, hw, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have hw3 := hτinv w hw1
  simp only [AlgEquiv.mul_apply]
  rw [← hw, key _ hw3, map_mul, hτ _ hζp, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hw2]

open ArtinGalois.ReciprocityTheoremAssembly in
theorem inertia_fixes_root_of_unitAt {v : QPlace} {σ : GQ} (hσ : σ ∈ v.I) (hp : v.char ≠ p) {n : ℕ} {y : Qb}
    (hfix : σ (y ^ p ^ n) = y ^ p ^ n) (hu : UnitAt v (y ^ p ^ n)) : σ y = y := by
  obtain ⟨hz0, ⟨a, b, hb, hab⟩, ⟨a', b', hb', hab'⟩⟩ := hu
  have hy : y ≠ 0 := fun h => hz0 (by rw [h]; exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  set z := y ^ p ^ n with hz
  have hP : v.ideal.IsPrime := v.isMaximal.isPrime
  have ha : a ∉ v.ideal := by
    intro h
    have e : (a : Qb) * a' = b * b' := by
      rw [← hab, ← hab']; field_simp
    have e' : a * a' = b * b' := Subtype.ext (by push_cast; exact e)
    exact hP.mul_notMem hb hb' (e' ▸ v.ideal.mul_mem_right a' h)
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hint : IsIntegral ℤ (y * b) := by
    refine IsIntegral.of_pow hN ?_
    have : (y * (b : Qb)) ^ p ^ n = (a : Qb) * (b : Qb) ^ (p ^ n - 1) := by
      rw [mul_pow, ← hz, ← hab]
      conv_lhs => rw [show p ^ n = (p ^ n - 1) + 1 by omega, pow_succ]
      ring
    rw [this]
    exact ((a * b ^ (p ^ n - 1) : AlgebraicIntegers₃)).2
  let Y : AlgebraicIntegers₃ := ⟨y * b, hint⟩
  have hYpow : Y ^ p ^ n = a * b ^ (p ^ n - 1) := by
    apply Subtype.ext
    show (y * (b : Qb)) ^ p ^ n = (a : Qb) * (b : Qb) ^ (p ^ n - 1)
    rw [mul_pow, ← hz, ← hab]
    conv_lhs => rw [show p ^ n = (p ^ n - 1) + 1 by omega, pow_succ]
    ring
  have hY : Y ∉ v.ideal := by
    intro h
    have h2 : Y ^ p ^ n ∈ v.ideal := v.ideal.pow_mem_of_mem h _ hN
    rw [hYpow] at h2
    rcases hP.mem_or_mem h2 with h3 | h3
    · exact ha h3
    · exact hb (hP.mem_of_pow_mem _ h3)
  set ζ := σ y / y with hζ
  have hζp : ζ ^ p ^ n = 1 := by
    rw [hζ, div_pow, ← map_pow, hfix, div_self hz0]
  have hζint : IsIntegral ℤ ζ := IsIntegral.of_pow hN (by rw [hζp]; exact isIntegral_one)
  let Z : AlgebraicIntegers₃ := ⟨ζ, hζint⟩
  have hσy : σ y = ζ * y := by rw [hζ]; field_simp
  have e1 : (σ • Y) * b = Z * Y * (σ • b) := by
    apply Subtype.ext
    show σ (y * (b : Qb)) * (b : Qb) = ζ * (y * (b : Qb)) * σ (b : Qb)
    rw [map_mul, hσy]; ring
  have i1 := (FrobeniusInertiaGalois₂.mem_Ine (P := v.ideal)).1 hσ Y
  have i2 := (FrobeniusInertiaGalois₂.mem_Ine (P := v.ideal)).1 hσ b
  have hm : (Z - 1) * (Y * b) ∈ v.ideal := by
    have : (Z - 1) * (Y * b) = (σ • Y - Y) * b - Z * Y * (σ • b - b) := by
      rw [mul_sub, e1.symm]; ring
    rw [this]
    exact v.ideal.sub_mem (v.ideal.mul_mem_right _ i1) (v.ideal.mul_mem_left _ i2)
  have h1 : Z - 1 ∈ v.ideal := by
    rcases hP.mem_or_mem hm with h | h
    · exact h
    · rcases hP.mem_or_mem h with h' | h'
      · exact (hY h').elim
      · exact (hb h').elim
  have hr : ((p ^ n : ℕ) : AlgebraicIntegers₃) ∉ v.ideal := by
    rw [v.natCast_mem_iff]
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq v.char_prime (Fact.out : p.Prime)).1
      (v.char_prime.dvd_of_dvd_pow hd)
    exact hp this
  have hZ : Z = 1 := FrobeniusInertiaGalois₂.kummer_eq hr (y := 1) (y' := Z)
    (fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)) (by rw [one_pow]; apply Subtype.ext; exact_mod_cast hζp) h1
  have : ζ = 1 := congrArg Subtype.val hZ
  rw [hσy, this, one_mul]
end ArtinGaloisProofs.KummerCharacter
