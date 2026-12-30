import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.AdjointSelmerVanishing
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.Agreement
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.BaerCriterion
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound

variable {p : ℕ} [Fact p.Prime] (E : Cf p)

abbrev TorsionMatrixModule (n : ℕ) : Type := Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E n)
abbrev TorsionMatrixDual (n : ℕ) : Type := TorsionMatrixModule E n →+ ZMod (p ^ n)

theorem span_le {k m : ℕ} (h : k ≤ m) :
    Ideal.span {(p : OE E) ^ m} ≤ Ideal.span {(p : OE E) ^ k} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)

def rdR {k m : ℕ} (h : k ≤ m) : IntegersModPrimePow₃ E m →+* IntegersModPrimePow₃ E k := Ideal.Quotient.factor (span_le E h)

theorem reductionRingHom_mk {k m : ℕ} (h : k ≤ m) (o : OE E) :
    rdR E h (Ideal.Quotient.mk _ o) = Ideal.Quotient.mk _ o := Ideal.Quotient.factor_mk _ _

theorem reductionRingHom_surjective {k m : ℕ} (h : k ≤ m) : Function.Surjective (rdR E h) :=
  Ideal.Quotient.factor_surjective _

theorem exists_eq_pow_mul_of_reductionRingHom_eq_zero {k m : ℕ} (h : k ≤ m) (x : IntegersModPrimePow₃ E m) (hx : rdR E h x = 0) :
    ∃ y, x = (p : IntegersModPrimePow₃ E m) ^ k * y := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [reductionRingHom_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨t, rfl⟩ := hx
  exact ⟨Ideal.Quotient.mk _ t, by simp⟩

theorem tors {m s : ℕ} (hs : s ≤ m) (x : IntegersModPrimePow₃ E m) (hx : (p : IntegersModPrimePow₃ E m) ^ s * x = 0) :
    ∃ y, x = (p : IntegersModPrimePow₃ E m) ^ (m - s) * y := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m}) ((p : OE E) ^ s * o) = 0 := by simpa using hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  obtain ⟨t, ht⟩ := h1
  have hp : (p : OE E) ^ s ≠ 0 := pow_ne_zero _ (by
    intro h0
    have : ((p : OE E) : Ql p) = 0 := by rw [h0]; rfl
    simp at this
    exact (Fact.out : p.Prime).ne_zero this)
  have : o = (p : OE E) ^ (m - s) * t := by
    apply mul_left_cancel₀ hp
    rw [ht, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hs]
  exact ⟨Ideal.Quotient.mk _ t, by rw [this]; simp⟩

def rdX {k m : ℕ} (h : k ≤ m) : TorsionMatrixModule E m →+ TorsionMatrixModule E k := (rdR E h).toAddMonoidHom.mapMatrix

theorem reductionMatrix_apply {k m : ℕ} (h : k ≤ m) (x : TorsionMatrixModule E m) (i j : Fin p) : rdX E h x i j = rdR E h (x i j) := rfl

theorem reductionMatrix_surjective {k m : ℕ} (h : k ≤ m) : Function.Surjective (rdX E h) := by
  intro y
  choose f hf using fun i j => reductionRingHom_surjective E h (y i j)
  exact ⟨Matrix.of f, by ext i j; simp [reductionMatrix_apply, hf]⟩

theorem nsmul_X {n c : ℕ} (x : TorsionMatrixModule E n) (i j : Fin p) : (c • x) i j = (c : IntegersModPrimePow₃ E n) * x i j := by
  simp [nsmul_eq_mul]

theorem exists_eq_pow_smul_of_reductionMatrix_eq_zero {k m : ℕ} (h : k ≤ m) (x : TorsionMatrixModule E m) (hx : rdX E h x = 0) : ∃ y, x = p ^ k • y := by
  choose f hf using fun i j => exists_eq_pow_mul_of_reductionRingHom_eq_zero E h (x i j) (by simpa [reductionMatrix_apply] using congrFun (congrFun hx i) j)
  exact ⟨Matrix.of f, by ext i j; rw [nsmul_X]; simp [hf]⟩

theorem torsion_exists_eq_pow_smul_of_pow_smul_eq_zero {m s : ℕ} (hs : s ≤ m) (x : TorsionMatrixModule E m) (hx : p ^ s • x = 0) : ∃ y, x = p ^ (m - s) • y := by
  choose f hf using fun i j => tors E hs (x i j) (by
    have := congrFun (congrFun hx i) j
    rw [nsmul_X] at this; simpa using this)
  exact ⟨Matrix.of f, by ext i j; rw [nsmul_X]; simp [hf]⟩

theorem torsionMatrixModule_pow_smul_eq_zero (n : ℕ) (x : TorsionMatrixModule E n) : p ^ n • x = 0 := by
  ext i j
  rw [nsmul_X]
  have : ((p ^ n : ℕ) : IntegersModPrimePow₃ E n) = 0 := by
    have e : ((p ^ n : ℕ) : IntegersModPrimePow₃ E n) = Ideal.Quotient.mk _ ((p : OE E) ^ n) := by
      rw [map_pow, map_natCast, Nat.cast_pow]
    rw [e, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  simp [this]

theorem zmultiplesHom_pow_sub_pow_eq_zero {k m : ℕ} (h : k ≤ m) :
    zmultiplesHom (ZMod (p ^ m)) ((p : ZMod (p ^ m)) ^ (m - k)) ((p ^ k : ℕ) : ℤ) = 0 := by
  simp only [zmultiplesHom_apply, Int.cast_natCast, zsmul_eq_mul]
  rw [Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' h, ← Nat.cast_pow, ZMod.natCast_self]

def up {k m : ℕ} (h : k ≤ m) : ZMod (p ^ k) →+ ZMod (p ^ m) :=
  ZMod.lift (p ^ k) ⟨zmultiplesHom _ ((p : ZMod (p ^ m)) ^ (m - k)), zmultiplesHom_pow_sub_pow_eq_zero h⟩

theorem up_nat {k m : ℕ} (h : k ≤ m) (N : ℕ) : up h (N : ZMod (p ^ k)) = (p : ZMod (p ^ m)) ^ (m - k) * N := by
  have := ZMod.lift_coe (p ^ k) ⟨zmultiplesHom _ ((p : ZMod (p ^ m)) ^ (m - k)), zmultiplesHom_pow_sub_pow_eq_zero h⟩ (N : ℤ)
  simp only [Int.cast_natCast] at this
  simp only [up]
  rw [this]
  simp [zsmul_eq_mul, mul_comm]

theorem up_cast {k m : ℕ} (h : k ≤ m) (v : ZMod (p ^ m)) :
    up h (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) v) = (p : ZMod (p ^ m)) ^ (m - k) * v := by
  conv_lhs => rw [← ZMod.natCast_zmod_val v]
  rw [map_natCast, up_nat, ZMod.natCast_zmod_val]

theorem up_mul {k m : ℕ} (h : k ≤ m) (v : ZMod (p ^ m)) (t : ZMod (p ^ k)) :
    up h (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) v * t) = v * up h t := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t]
  rw [← map_natCast (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k))) t.val, ← map_mul, up_cast]
  conv_rhs => rw [← ZMod.natCast_zmod_val t, up_nat]
  ring

theorem up_inj {k m : ℕ} (h : k ≤ m) (t : ZMod (p ^ k)) (ht : up h t = 0) : t = 0 := by
  rw [← ZMod.natCast_zmod_val t, up_nat] at ht
  rw [← ZMod.natCast_zmod_val t]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at ht
  rw [ZMod.natCast_eq_zero_iff]
  have : p ^ (m - k) * p ^ k ∣ p ^ (m - k) * t.val := by rwa [← pow_add, Nat.sub_add_cancel h]
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp _) this

def io {k m : ℕ} (h : k ≤ m) (f : TorsionMatrixDual E k) : TorsionMatrixDual E m := (up h).comp (f.comp (rdX E h))

theorem dualInclusion_apply {k m : ℕ} (h : k ≤ m) (f : TorsionMatrixDual E k) (x : TorsionMatrixModule E m) : io E h f x = up h (f (rdX E h x)) := rfl

theorem dualInclusion_injective {k m : ℕ} (h : k ≤ m) : Function.Injective (io E h) := by
  intro f f' e
  ext y
  obtain ⟨x, rfl⟩ := reductionMatrix_surjective E h y
  have := congrArg (fun F : TorsionMatrixDual E m => F x) e
  simp only [dualInclusion_apply] at this
  have h0 := up_inj h (f (rdX E h x) - f' (rdX E h x)) (by rw [map_sub, this, sub_self])
  exact sub_eq_zero.1 h0

theorem exists_dualInclusion_eq_of_pow_smul_eq_zero {k m : ℕ} (h : k ≤ m) (F : TorsionMatrixDual E m) (hF : ∀ x, p ^ k • F x = 0) : ∃ f, io E h f = F := by
  have hp : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨H, hH⟩ := divide (p ^ m) (p ^ (m - k)) (torsionMatrixModule_pow_smul_eq_zero E m) F (fun x hx => by
    obtain ⟨y, rfl⟩ := torsion_exists_eq_pow_smul_of_pow_smul_eq_zero E (Nat.sub_le m k) x hx
    rw [Nat.sub_sub_self h, map_nsmul, hF])
  let c := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k))
  let G : TorsionMatrixModule E m →+ ZMod (p ^ k) := c.toAddMonoidHom.comp H
  have hG : (rdX E h).ker ≤ G.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := exists_eq_pow_smul_of_reductionMatrix_eq_zero E h x hx
    show c (H (p ^ k • y)) = 0
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let f := (rdX E h).liftOfRightInverse (Function.surjInv (reductionMatrix_surjective E h)) (Function.rightInverse_surjInv _) ⟨G, hG⟩
  refine ⟨f, ?_⟩
  ext x
  rw [dualInclusion_apply]
  have e1 : f (rdX E h x) = G x := AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  rw [e1]
  show up h (c (H x)) = F x
  rw [up_cast, ← hH x, map_nsmul, nsmul_eq_mul, Nat.cast_pow]

end ArtinGaloisProofs.DualModuleBound
