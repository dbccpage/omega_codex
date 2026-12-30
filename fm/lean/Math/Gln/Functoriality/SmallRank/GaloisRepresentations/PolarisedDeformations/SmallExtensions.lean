import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df4
variable {a : ℕ} {A B k : Type} [CommRing A] [CommRing B] [CommRing k]

def θ : GL (Fin a) A →* GL (Fin a) A where
  toFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp only [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])
theorem θ_val (g : GL (Fin a) A) : (θ g).val = (g⁻¹).valᵀ := rfl
theorem θ_inv (g : GL (Fin a) A) : (θ g)⁻¹.val = g.valᵀ := rfl
theorem θθ (g : GL (Fin a) A) : θ (θ g) = g := Units.ext rfl
def th : Bool → GL (Fin a) A →* GL (Fin a) A
  | false => MonoidHom.id _
  | true => θ
theorem th_xor (b c : Bool) (g : GL (Fin a) A) : th (xor b c) g = th b (th c g) := by
  cases b <;> cases c <;> rfl

@[ext] structure GLSemidirectTwo (a : ℕ) (A : Type) [CommRing A] where
  g : GL (Fin a) A
  b : Bool

instance : Group (GLSemidirectTwo a A) where
  mul x y := ⟨x.g * th x.b y.g, xor x.b y.b⟩
  one := ⟨1, false⟩
  inv x := ⟨th x.b x.g⁻¹, x.b⟩
  mul_assoc x y z := GLSemidirectTwo.ext (by
    change x.g * th x.b y.g * th (xor x.b y.b) z.g = x.g * th x.b (y.g * th y.b z.g)
    rw [th_xor, map_mul, mul_assoc]) (Bool.xor_assoc _ _ _)
  one_mul x := GLSemidirectTwo.ext (one_mul _) (Bool.false_xor _)
  mul_one x := GLSemidirectTwo.ext (by change x.g * th x.b 1 = _; rw [map_one, mul_one]) (Bool.xor_false _)
  inv_mul_cancel x := GLSemidirectTwo.ext (by
    change th x.b x.g⁻¹ * th x.b x.g = 1
    rw [← map_mul, inv_mul_cancel, map_one]) (Bool.xor_self _)
theorem mul_g (x y : GLSemidirectTwo a A) : (x * y).g = x.g * th x.b y.g := rfl
theorem mul_b (x y : GLSemidirectTwo a A) : (x * y).b = xor x.b y.b := rfl
theorem inv_g (x : GLSemidirectTwo a A) : x⁻¹.g = th x.b x.g⁻¹ := rfl
theorem inv_b (x : GLSemidirectTwo a A) : x⁻¹.b = x.b := rfl
instance [Finite A] : Finite (GLSemidirectTwo a A) :=
  Finite.of_injective (fun x : GLSemidirectTwo a A => (x.g, x.b)) fun _ _ h =>
    GLSemidirectTwo.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
def inc : GL (Fin a) A →* GLSemidirectTwo a A where
  toFun g := ⟨g, false⟩
  map_one' := rfl
  map_mul' _ _ := rfl
theorem inc_inj {g h : GL (Fin a) A} (e : inc g = inc h) : g = h := congrArg GLSemidirectTwo.g e
theorem eq_inc {x : GLSemidirectTwo a A} (h : x.b = false) : x = inc x.g := GLSemidirectTwo.ext rfl h
abbrev gm (f : A →+* B) : GL (Fin a) A →* GL (Fin a) B := Matrix.GeneralLinearGroup.map f
theorem gm_th (f : A →+* B) (b : Bool) (g : GL (Fin a) A) : gm f (th b g) = th b (gm f g) := by
  cases b <;> rfl
def GLSemidirectTwo.map (f : A →+* B) : GLSemidirectTwo a A →* GLSemidirectTwo a B where
  toFun x := ⟨gm f x.g, x.b⟩
  map_one' := GLSemidirectTwo.ext (map_one _) rfl
  map_mul' x y := GLSemidirectTwo.ext (by simp only [mul_g, map_mul, gm_th]) rfl
theorem map_inc (f : A →+* B) (g : GL (Fin a) A) : GLSemidirectTwo.map f (inc g) = inc (gm f g) := rfl
theorem map_map (f : A →+* B) (f' : B →+* k) (x : GLSemidirectTwo a A) :
    GLSemidirectTwo.map f' (GLSemidirectTwo.map f x) = GLSemidirectTwo.map (f'.comp f) x := rfl
theorem jconj (X g : GL (Fin a) A) : (⟨X, true⟩ : GLSemidirectTwo a A) * inc g * ⟨X, true⟩⁻¹ = inc (X * θ g * X⁻¹) :=
  GLSemidirectTwo.ext (by simp only [mul_g, mul_b, inv_g]; rfl) rfl

def sg (b : Bool) (X : Matrix (Fin a) (Fin a) k) : Matrix (Fin a) (Fin a) k := if b then -Xᵀ else X
def SemidirectAdjointAction (γ : GLSemidirectTwo a k) (X : Matrix (Fin a) (Fin a) k) : Matrix (Fin a) (Fin a) k :=
  γ.g.val * sg γ.b X * γ.g⁻¹.val

theorem AG_mul_apply (x y : GLSemidirectTwo a k) (X) : SemidirectAdjointAction (x * y) X = SemidirectAdjointAction x (SemidirectAdjointAction y X) := by
  obtain ⟨g, _ | _⟩ := x <;> obtain ⟨h, _ | _⟩ := y <;>
    simp [-Matrix.coe_units_inv, SemidirectAdjointAction, mul_g, mul_b, th, sg, θ_val, θ_inv, mul_assoc, Matrix.transpose_mul]

structure SquareZeroExtension₄ (η : Type) (A k : Type) [CommRing A] [CommRing k] where
  ρ : A →+* k
  κ : (η → k) →+ A
  mul : ∀ x t, x * κ t = κ (ρ x • t)
  zero : ∀ t, ρ (κ t) = 0

namespace SquareZeroExtension₄
variable {η : Type} (S : SquareZeroExtension₄ η A k)
def KernelMatrixMap : (η → Matrix (Fin a) (Fin a) k) →+ Matrix (Fin a) (Fin a) A where
  toFun v := Matrix.of fun i j => S.κ fun m => v m i j
  map_zero' := by ext i j; exact map_zero S.κ
  map_add' v w := by ext i j; exact map_add S.κ _ _
theorem KM_apply_eq_kappa (v : η → Matrix (Fin a) (Fin a) k) (i j) : S.KernelMatrixMap v i j = S.κ fun m => v m i j := rfl
theorem mul_kernelMatrixMap (X : Matrix (Fin a) (Fin a) A) (v) : X * S.KernelMatrixMap v = S.KernelMatrixMap fun m => X.map S.ρ * v m := by
  ext i j
  simp only [Matrix.mul_apply, KM_apply_eq_kappa, S.mul, ← map_sum]
  congr 1; ext m; simp
theorem kernelMatrixMap_mul (X : Matrix (Fin a) (Fin a) A) (v) : S.KernelMatrixMap v * X = S.KernelMatrixMap fun m => v m * X.map S.ρ := by
  ext i j
  simp only [Matrix.mul_apply, KM_apply_eq_kappa, mul_comm (S.κ _), S.mul, ← map_sum]
  congr 1; ext m; simp [mul_comm]
theorem KM_map_rho_eq_zero (v : η → Matrix (Fin a) (Fin a) k) : (S.KernelMatrixMap v).map S.ρ = 0 := by
  ext i j; exact S.zero _
theorem KM_mul_KM_eq_zero (v w : η → Matrix (Fin a) (Fin a) k) : S.KernelMatrixMap v * S.KernelMatrixMap w = 0 := by
  rw [mul_kernelMatrixMap, KM_map_rho_eq_zero, ← map_zero S.KernelMatrixMap]; congr 1; ext m; simp
def I (v : η → Matrix (Fin a) (Fin a) k) : GL (Fin a) A :=
  ⟨1 + S.KernelMatrixMap v, 1 - S.KernelMatrixMap v, by simp [mul_sub, add_mul, KM_mul_KM_eq_zero], by simp [mul_add, sub_mul, KM_mul_KM_eq_zero]⟩
theorem I_val (v : η → Matrix (Fin a) (Fin a) k) : (S.I v).val = 1 + S.KernelMatrixMap v := rfl
theorem I_add (v w : η → Matrix (Fin a) (Fin a) k) : S.I (v + w) = S.I v * S.I w :=
  Units.ext (by simp [I_val, mul_add, add_mul, KM_mul_KM_eq_zero]; abel)
theorem I_zero : S.I (0 : η → Matrix (Fin a) (Fin a) k) = 1 := Units.ext (by simp [I_val])
theorem I_neg (v : η → Matrix (Fin a) (Fin a) k) : S.I (-v) = (S.I v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← I_add, neg_add_cancel, I_zero])
theorem I_ρ (v : η → Matrix (Fin a) (Fin a) k) : gm S.ρ (S.I v) = 1 := Units.ext (by
  change S.ρ.mapMatrix (1 + S.KernelMatrixMap v) = 1
  rw [map_add, map_one, RingHom.mapMatrix_apply, KM_map_rho_eq_zero, add_zero])
theorem th_I (b : Bool) (v : η → Matrix (Fin a) (Fin a) k) :
    th b (S.I v) = S.I fun m => sg b (v m) := by
  cases b
  · rfl
  · refine Units.ext ?_
    change (1 - S.KernelMatrixMap v)ᵀ = 1 + S.KernelMatrixMap (-fun m => (v m)ᵀ)
    rw [map_neg, Matrix.transpose_sub, Matrix.transpose_one, sub_eq_add_neg]; rfl
theorem conj_I (X : GL (Fin a) A) (v : η → Matrix (Fin a) (Fin a) k) :
    X * S.I v * X⁻¹ = S.I fun m => (gm S.ρ X).val * v m * (gm S.ρ X)⁻¹.val := Units.ext (by
  simp only [Units.val_mul, I_val, mul_add, add_mul, mul_one, Units.mul_inv, mul_kernelMatrixMap, kernelMatrixMap_mul]; rfl)
def io (v : η → Matrix (Fin a) (Fin a) k) : GLSemidirectTwo a A := inc (S.I v)
theorem kernelInclusion_add (v w : η → Matrix (Fin a) (Fin a) k) : S.io (v + w) = S.io v * S.io w := by
  rw [io, I_add, map_mul]; rfl
theorem kernelInclusion_zero : S.io (0 : η → Matrix (Fin a) (Fin a) k) = 1 := by rw [io, I_zero, map_one]
theorem io_neg_eq_inv (v : η → Matrix (Fin a) (Fin a) k) : S.io (-v) = (S.io v)⁻¹ := by
  rw [io, I_neg, map_inv]; rfl
theorem conj_kernelInclusion (γ : GLSemidirectTwo a A) (v : η → Matrix (Fin a) (Fin a) k) :
    γ * S.io v * γ⁻¹ = S.io fun m => SemidirectAdjointAction (GLSemidirectTwo.map S.ρ γ) (v m) := by
  refine GLSemidirectTwo.ext ?_ (by obtain ⟨X, _ | _⟩ := γ <;> rfl)
  have : (γ * S.io v * γ⁻¹).g = γ.g * th γ.b (S.I v) * γ.g⁻¹ := by obtain ⟨X, _ | _⟩ := γ <;> rfl
  rw [this, th_I, conj_I]; rfl
theorem I_inj (h : Function.Injective S.κ) :
    Function.Injective (S.I : (η → Matrix (Fin a) (Fin a) k) → _) := fun v w e => by
  have := add_left_cancel (congrArg Units.val e : 1 + S.KernelMatrixMap v = 1 + S.KernelMatrixMap w)
  ext m i j
  exact congrFun (h (congrFun (congrFun this i) j)) m
theorem io_injective₄ (h : Function.Injective S.κ) :
    Function.Injective (S.io : (η → Matrix (Fin a) (Fin a) k) → _) := fun _ _ e => S.I_inj h (inc_inj e)
theorem ker_I (p : A →+* B) (h : ∀ x, p x = 0 ↔ x ∈ Set.range S.κ) (g : GL (Fin a) A) :
    gm p g = 1 ↔ g ∈ Set.range S.I := by
  have e : gm p g = 1 ↔ ∀ i j, p ((g.val - 1) i j) = 0 := by
    rw [← map_one (gm p), ← LocalLiftingRing.A.cong_iff]; rfl
  rw [e]
  constructor
  · intro h1
    choose t ht using fun i j => (h _).1 (h1 i j)
    refine ⟨fun m => Matrix.of fun i j => t i j m, Units.ext ?_⟩
    rw [I_val, ← eq_sub_iff_add_eq']
    ext i j; exact ht i j
  · rintro ⟨v, rfl⟩ i j
    rw [I_val, add_sub_cancel_left]; exact (h _).2 ⟨_, rfl⟩
theorem map_eq_one_iff_mem_range_io (p : A →+* B) (h : ∀ x, p x = 0 ↔ x ∈ Set.range S.κ) (γ : GLSemidirectTwo a A) :
    GLSemidirectTwo.map p γ = 1 ↔ γ ∈ Set.range S.io := by
  constructor
  · intro e
    obtain ⟨v, hv⟩ := (S.ker_I p h γ.g).1 (congrArg GLSemidirectTwo.g e)
    exact ⟨v, GLSemidirectTwo.ext hv (congrArg GLSemidirectTwo.b e).symm⟩
  · rintro ⟨v, rfl⟩
    exact GLSemidirectTwo.ext ((S.ker_I p h _).2 ⟨v, rfl⟩) rfl
end SquareZeroExtension₄
end PolarisedDeformation.df4
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime]

lemma mem_Gal_cyc {n : ℕ} {g : G} : g ∈ Gal (AutomorphyLiftingStatement.cyc n) ↔ ∀ z : Qb, z ^ n = 1 → g z = z := by
  constructor
  · intro h z hz; exact mem_Gal.1 h z (IntermediateField.subset_adjoin _ _ hz)
  · intro h
    rw [mem_Gal]
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap x => exact g.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

variable (l) in
noncomputable def kap (j : ℕ) : G →* (ZMod (l ^ j))ˣ :=
  (Units.map (PadicInt.toZModPow (p := l) j).toMonoidHom).comp
    ((cyclotomicCharacter Qb l).comp (MulSemiringAction.toRingAut G Qb))

lemma kap_spec (j : ℕ) (g : G) {z : Qb} (hz : z ^ l ^ j = 1) : g z = z ^ ((kap l j g : ZMod (l ^ j))).val :=
  cyclotomicCharacter.spec l (n := j) g.toRingEquiv z hz

lemma kap_eq {j : ℕ} {g : G} {n : ℕ} (h : ∀ z : Qb, z ^ l ^ j = 1 → g z = z ^ n) :
    (kap l j g : ZMod (l ^ j)) = n := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ j)
  have h1 := (kap_spec j g hζ.pow_eq_one).symm.trans (h ζ hζ.pow_eq_one)
  have hl : l ^ j ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have h2 := (hζ.isUnit hl).unit_spec
  rw [← h2, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq, ← orderOf_units, h2, ← hζ.eq_orderOf] at h1
  rw [← ZMod.natCast_zmod_val (kap l j g : ZMod (l ^ j)), (ZMod.natCast_eq_natCast_iff _ _ _).2 h1]

lemma mem_cyc_iff {j : ℕ} {g : G} : g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ j)) ↔ kap l j g = 1 := by
  rw [mem_Gal_cyc]
  constructor
  · intro h
    apply Units.ext
    rw [kap_eq (n := 1) fun z hz => by rw [pow_one]; exact h z hz]
    simp
  · intro h z hz
    rw [kap_spec j g hz, h, Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz, pow_one]

lemma cyc_normal {n : ℕ} {g h : G} (hh : h ∈ Gal (AutomorphyLiftingStatement.cyc n)) : g * h * g⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc n) := by
  rw [mem_Gal_cyc] at hh ⊢
  intro z hz
  have : (g⁻¹ z) ^ n = 1 := by rw [← map_pow, hz, map_one]
  show g (h (g⁻¹ z)) = z
  rw [hh _ this]; simp

end PolarisedDeformation.df3
end
section

open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [hl : Fact l.Prime]

lemma val_mod_of_ker {e m : ℕ} (he : e ≠ 0) {u : (ZMod (l ^ (m + e)))ˣ}
    (hu : ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_left e m)) u = 1) :
    (u : ZMod (l ^ (m + e))).val % l ^ e = 1 := by
  have h1 := congrArg (fun v : (ZMod (l ^ e))ˣ => (v : ZMod (l ^ e))) hu
  simp only [ZMod.unitsMap_val, Units.val_one] at h1
  rw [ZMod.cast_eq_val] at h1
  have h2 : (1 : ℕ) < l ^ e := Nat.one_lt_pow he hl.out.one_lt
  have := (ZMod.natCast_eq_natCast_iff' _ 1 _).1 (by rw [h1, Nat.cast_one])
  rwa [Nat.mod_eq_of_lt h2] at this

lemma card_ker_le {e m : ℕ} (he : e ≠ 0) :
    Nat.card (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_left e m))).ker ≤ l ^ m := by
  have hpos : 0 < l ^ e := pow_pos hl.out.pos e
  haveI : NeZero (l ^ (m + e)) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  let f : (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_left e m))).ker → Fin (l ^ m) := fun u =>
    ⟨((u : (ZMod (l ^ (m + e)))ˣ) : ZMod (l ^ (m + e))).val / l ^ e, by
      rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]; exact ZMod.val_lt _⟩
  have hf : Function.Injective f := by
    intro u v huv
    have h1 := val_mod_of_ker he u.2
    have h2 := val_mod_of_ker he v.2
    have h3 : (((u : (ZMod (l ^ (m + e)))ˣ) : ZMod (l ^ (m + e))).val / l ^ e) =
        (((v : (ZMod (l ^ (m + e)))ˣ) : ZMod (l ^ (m + e))).val / l ^ e) := congrArg Fin.val huv
    apply Subtype.ext; apply Units.ext; apply ZMod.val_injective
    set x := ((u : (ZMod (l ^ (m + e)))ˣ) : ZMod (l ^ (m + e))).val
    set y := ((v : (ZMod (l ^ (m + e)))ˣ) : ZMod (l ^ (m + e))).val
    rw [← Nat.div_add_mod x (l ^ e), ← Nat.div_add_mod y (l ^ e), h1, h2, h3]
  simpa using Nat.card_le_card_of_injective f hf

lemma ker_le_zpowers {e m : ℕ} (he : e ≠ 0) (hle : e + 2 ≤ l * e)
    (hc : Nat.Coprime (1 + l ^ e) (l ^ (m + e))) :
    (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_left e m))).ker ≤
      Subgroup.zpowers (ZMod.unitOfCoprime (1 + l ^ e) hc) := by
  have ho : orderOf (ZMod.unitOfCoprime (1 + l ^ e) hc) = l ^ m := by
    rw [← orderOf_units]
    have := ZMod.orderOf_one_add_mul_prime_pow hl.out e he hle 1
      (by exact_mod_cast hl.out.not_dvd_one) m
    simpa using this
  have hmem : ZMod.unitOfCoprime (1 + l ^ e) hc ∈ (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_left e m))).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, Units.val_one]
    rw [ZMod.cast_natCast (pow_dvd_pow l (Nat.le_add_left e m)), Nat.cast_add, ZMod.natCast_self,
      add_zero, Nat.cast_one]
  have hle' : Subgroup.zpowers (ZMod.unitOfCoprime (1 + l ^ e) hc) ≤
      (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_left e m))).ker :=
    (Subgroup.zpowers_le).2 hmem
  have := Subgroup.eq_of_le_of_card_ge hle' (by
    rw [Nat.card_zpowers, ho]; exact card_ker_le he)
  rw [← this]

end PolarisedDeformation.df3
end
section

open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [hl : Fact l.Prime]

lemma unitsMap_kap_add {e m : ℕ} (g : G) :
    ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_left e m)) (kap l (m + e) g) = kap l e g := by
  apply Units.ext
  rw [ZMod.unitsMap_val]
  exact PadicInt.cast_toZModPow _ _ (Nat.le_add_left e m) _

lemma exists_gen {e m : ℕ} (he : e ≠ 0) (hle : e + 2 ≤ l * e) (Γ : Subgroup G)
    (hΓ : ∀ g ∈ Γ, g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ e))) :
    ∃ g₀ ∈ Γ, ∀ g ∈ Γ, ∃ k : ℤ, (g₀ ^ k)⁻¹ * g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ (m + e))) := by
  have hc : Nat.Coprime (1 + l ^ e) (l ^ (m + e)) := by
    refine Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hl.out).2 fun h => ?_).symm
    exact hl.out.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self l he)).1 (by rwa [add_comm] at h))
  let U := Γ.map (kap l (m + e))
  have hU : U ≤ Subgroup.zpowers (ZMod.unitOfCoprime (1 + l ^ e) hc) := by
    refine le_trans ?_ (ker_le_zpowers he hle hc)
    rintro _ ⟨g, hg, rfl⟩
    rw [MonoidHom.mem_ker, unitsMap_kap_add, ← mem_cyc_iff]
    exact hΓ g hg
  obtain ⟨n, hn⟩ := (Subgroup.le_zpowers_iff _ U).1 hU
  have h0 : ZMod.unitOfCoprime (1 + l ^ e) hc ^ n ∈ U := hn ▸ Subgroup.mem_zpowers _
  obtain ⟨g₀, hg₀, he₀⟩ := Subgroup.mem_map.1 h0
  refine ⟨g₀, hg₀, fun g hg => ?_⟩
  have : kap l (m + e) g ∈ U := Subgroup.mem_map_of_mem _ hg
  rw [hn, Subgroup.mem_zpowers_iff] at this
  obtain ⟨k, hk⟩ := this
  refine ⟨k, mem_cyc_iff.2 ?_⟩
  rw [map_mul, map_inv, map_zpow, he₀, hk, inv_mul_cancel]

end PolarisedDeformation.df3
end
section

open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}

noncomputable def CyclotomicLayerGaloisGroup (L : Fld) (l N : ℕ) : Subgroup G := Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc (l ^ (N + 2)))

lemma cyc_dvd {m n : ℕ} (h : m ∣ n) : Gal (AutomorphyLiftingStatement.cyc n) ≤ Gal (AutomorphyLiftingStatement.cyc m) := fun g hg => by
  rw [mem_Gal_cyc] at hg ⊢
  intro z hz; obtain ⟨k, rfl⟩ := h; exact hg z (by rw [pow_mul, hz, one_pow])

lemma cyclotomicLayerGaloisGroup_le (N : ℕ) : CyclotomicLayerGaloisGroup L l N ≤ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l) :=
  inf_le_inf_left _ (cyc_dvd (dvd_pow_self l (by omega)))

lemma conj_mem_cyclotomicLayerGaloisGroup (hR : Res F L T E ρb) {N : ℕ} {g h : G} (hg : g ∈ Gal F) (hh : h ∈ CyclotomicLayerGaloisGroup L l N) :
    g * h * g⁻¹ ∈ CyclotomicLayerGaloisGroup L l N := ⟨cm_conj hR.cm hg hh.1, cyc_normal hh.2⟩

variable (l) in
def ee : ℕ := if l = 2 then 2 else 1
lemma ee_ne_zero₄ : ee l ≠ 0 := by unfold ee; split_ifs <;> omega
lemma ee_le_two : ee l ≤ 2 := by unfold ee; split_ifs <;> omega
lemma ee_add_two_le_mul : ee l + 2 ≤ l * ee l := by
  unfold ee; split_ifs with h
  · subst h; norm_num
  · have := hl.out.two_le; omega

lemma gal_inf_le_gal_cyc_pow_ee (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) :
    Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l) ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ ee l)) := fun g hg => by
  unfold ee; split_ifs with h
  · subst h
    rw [mem_Gal_cyc]
    intro z hz
    have h4 : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by
      have : z ^ 4 = 1 := by simpa using hz
      linear_combination this
    rcases mul_eq_zero.1 h4 with h1 | h1
    · have h2 : (z - 1) * (z + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [sub_eq_zero.1 h3, map_one]
      · rw [eq_neg_of_add_eq_zero_left h3, map_neg, map_one]
    · exact mem_Gal.1 hg.1 z (hA.two rfl z (eq_neg_of_add_eq_zero_left h1))
  · simpa using hg.2

lemma exp_eq (N : ℕ) : N + 2 - ee l + ee l = N + 2 := Nat.sub_add_cancel (le_trans ee_le_two (by omega))

end PolarisedDeformation.df3
end
section

open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}

lemma pow_mem_cyc {e m : ℕ} (he : e ≠ 0) (hle : e + 2 ≤ l * e) {g : G}
    (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ e))) : g ^ l ^ m ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ (m + e))) := by
  have hc : Nat.Coprime (1 + l ^ e) (l ^ (m + e)) := by
    refine Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hl.out).2 fun h => ?_).symm
    exact hl.out.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self l he)).1 (by rwa [add_comm] at h))
  have ho : orderOf (ZMod.unitOfCoprime (1 + l ^ e) hc) = l ^ m := by
    rw [← orderOf_units]
    have := ZMod.orderOf_one_add_mul_prime_pow hl.out e he hle 1
      (by exact_mod_cast hl.out.not_dvd_one) m
    simpa using this
  have h1 : kap l (m + e) g ∈ Subgroup.zpowers (ZMod.unitOfCoprime (1 + l ^ e) hc) :=
    ker_le_zpowers he hle hc (by rw [MonoidHom.mem_ker, unitsMap_kap_add, ← mem_cyc_iff]; exact hg)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
  rw [mem_cyc_iff, map_pow, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    ← ho, pow_orderOf_eq_one, one_zpow]

variable (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb)
include hR hA

theorem im_eq (N : ℕ) : ∀ g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l), ∃ g' ∈ CyclotomicLayerGaloisGroup L l N, ρb g' = ρb g := by
  classical
  set m := N + 2 - ee l
  have hΓ := gal_inf_le_gal_cyc_pow_ee hR hA
  obtain ⟨g₀, hg₀, hgen⟩ := exists_gen (m := m) ee_ne_zero₄ ee_add_two_le_mul _ hΓ
  rw [exp_eq N] at hgen
  have hρ := hR.ovr.1
  let R : Gal L →* GL (Fin a) (kl l) :=
    { toFun := fun g => ρb g, map_one' := hρ.one, map_mul' := fun g h => hρ g g.2 h h.2 }
  let Un := ((CyclotomicLayerGaloisGroup L l N).subgroupOf (Gal L)).map R
  have mUn : ∀ {x}, x ∈ Un ↔ ∃ g ∈ CyclotomicLayerGaloisGroup L l N, ρb g = x := fun {x} => by
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg.1⟩, hg, rfl⟩
  let g₀' : Gal L := ⟨g₀, hg₀.1⟩
  set x₀ := R g₀'
  have hconj : ∀ (j : ℤ) {u}, u ∈ Un → x₀ ^ j * u * (x₀ ^ j)⁻¹ ∈ Un := fun j u hu => by
    obtain ⟨h, hh, rfl⟩ := hu
    refine ⟨g₀' ^ j * h * (g₀' ^ j)⁻¹, ?_, by simp [x₀]⟩
    show ((g₀' ^ j * h * (g₀' ^ j)⁻¹ : Gal L) : G) ∈ CyclotomicLayerGaloisGroup L l N
    simpa using conj_mem_cyclotomicLayerGaloisGroup hR (cm_sub hR.cm (g₀' ^ j).2) (h := (h : G)) hh
  have hrep : ∀ g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l), ∃ k : ℤ, (x₀ ^ k)⁻¹ * ρb g ∈ Un := fun g hg => by
    obtain ⟨k, hk⟩ := hgen g hg
    have hmem : (g₀ ^ k)⁻¹ * g ∈ Gal L := (Gal L).mul_mem ((Gal L).inv_mem ((Gal L).zpow_mem hg₀.1 k)) hg.1
    refine ⟨k, mUn.2 ⟨_, ⟨hmem, hk⟩, ?_⟩⟩
    have := map_mul R (g₀' ^ k)⁻¹ ⟨g, hg.1⟩
    rw [map_inv, map_zpow] at this
    exact this
  have hx₀ : x₀ ∈ Un := by
    by_contra hx
    have hpow : x₀ ^ ((l : ℤ) ^ m) ∈ Un := by
      rw [show x₀ ^ ((l : ℤ) ^ m) = R (g₀' ^ l ^ m) by rw [map_pow]; norm_cast]
      refine ⟨g₀' ^ l ^ m, ?_, rfl⟩
      show ((g₀' ^ l ^ m : Gal L) : G) ∈ CyclotomicLayerGaloisGroup L l N
      refine ⟨(g₀' ^ l ^ m).2, ?_⟩
      have := pow_mem_cyc (m := m) ee_ne_zero₄ ee_add_two_le_mul (hΓ hg₀)
      rw [exp_eq N] at this
      simpa [g₀'] using this
    have key : ∀ k : ℤ, x₀ ^ k ∈ Un → (l : ℤ) ∣ k := fun k hk => by
      by_contra hlk
      have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl.out
      obtain ⟨u, v, huv⟩ := IsCoprime.pow_left (m := m) ((Prime.coprime_iff_not_dvd hp).2 hlk)
      apply hx
      have : x₀ = (x₀ ^ ((l : ℤ) ^ m)) ^ u * (x₀ ^ k) ^ v := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ u, mul_comm _ v, huv, zpow_one]
      rw [this]; exact Un.mul_mem (Un.zpow_mem hpow u) (Un.zpow_mem hk v)
    let c : GL (Fin a) (kl l) → kl l := fun x =>
      if h : ∃ k : ℤ, (x₀ ^ k)⁻¹ * x ∈ Un then ((Classical.choose h : ℤ) : kl l) else 0
    have hc : ∀ x (k : ℤ), (x₀ ^ k)⁻¹ * x ∈ Un → c x = k := fun x k hk => by
      have h : ∃ k : ℤ, (x₀ ^ k)⁻¹ * x ∈ Un := ⟨k, hk⟩
      simp only [c, dif_pos h]
      have hk' := Classical.choose_spec h
      have : x₀ ^ (Classical.choose h - k) ∈ Un := by
        have := Un.mul_mem hk (Un.inv_mem hk')
        rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← zpow_neg, ← zpow_add,
          neg_add_eq_sub] at this
      rw [← sub_eq_zero, ← Int.cast_sub, (CharP.intCast_eq_zero_iff (kl l) l _).2 (key _ this)]
    have h1 := hA.adequate₂.1 c (by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
      obtain ⟨k, hk⟩ := hrep g hg
      obtain ⟨k', hk'⟩ := hrep h hh
      rw [hc _ k hk, hc _ k' hk', ← hρ g hg.1 h hh.1, hc _ (k + k')]
      · push_cast; ring
      have := Un.mul_mem (hconj (-k') hk) hk'
      convert this using 1
      rw [hρ g hg.1 h hh.1]
      simp only [zpow_neg, zpow_add, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]) (ρb g₀) ⟨g₀, hg₀, rfl⟩
    rw [hc _ 1 (by show (x₀ ^ (1:ℤ))⁻¹ * x₀ ∈ Un; rw [zpow_one, inv_mul_cancel]; exact Un.one_mem)] at h1
    simp at h1
  intro g hg
  obtain ⟨k, hk⟩ := hrep g hg
  have : ρb g ∈ Un := by
    have := Un.mul_mem (Un.zpow_mem hx₀ k) hk
    rwa [mul_inv_cancel_left] at this
  exact mUn.1 this

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {k K : Type} [Field k] [Field K] {a : ℕ}

lemma exists_retr (ι : k →+* K) {z : K} (hz : z ≠ 0) :
    ∃ π : K →+ k, (∀ r x, π (ι r * x) = r * π x) ∧ π 1 = 1 ∧ π z ≠ 0 := by
  letI : Module k K := Module.compHom K ι
  have hs : ∀ (r : k) (x : K), r • x = ι r * x := fun _ _ => rfl
  let ιL : k →ₗ[k] K :=
    { toFun := ι
      map_add' := map_add ι
      map_smul' := fun r s => by
        show ι (r * s) = ι r * ι s
        exact map_mul ι r s }
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective ιL
    (LinearMap.ker_eq_bot.2 ι.injective)
  have h1 : π₀ 1 = 1 := by
    have := LinearMap.congr_fun hπ₀ 1
    simpa [ιL] using this
  have hl : ∀ r x, π₀ (ι r * x) = r * π₀ x := fun r x => by rw [← hs, map_smul, smul_eq_mul]
  by_cases hz0 : π₀ z ≠ 0
  · exact ⟨π₀.toAddMonoidHom, hl, h1, hz0⟩
  have hnot : z ∉ LinearMap.range ιL := by
    rintro ⟨r, rfl⟩
    apply hz
    have := LinearMap.congr_fun hπ₀ r
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this] at hz0; simp at hz0; simp [ιL, hz0]
  obtain ⟨f, hf, hf'⟩ := (LinearMap.range ιL).exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hf0 : ∀ r, f (ι r) = 0 := fun r => by
    have : f (ιL r) ∈ (LinearMap.range ιL).map f := Submodule.mem_map_of_mem ⟨r, rfl⟩
    rw [hf'] at this; exact (Submodule.mem_bot k).1 this
  refine ⟨(π₀ + f).toAddMonoidHom, fun r x => ?_, ?_, ?_⟩
  · show (π₀ + f) (ι r * x) = r * (π₀ + f) x
    rw [← hs, map_smul, smul_eq_mul]
  · show π₀ 1 + f 1 = 1
    rw [h1, ← map_one ι, hf0, add_zero]
  · show π₀ z + f z ≠ 0
    rw [not_not.1 hz0, zero_add]; exact hf

lemma pi_map {π : K →+ k} (ι : k →+* K) (hπ : ∀ r x, π (ι r * x) = r * π x) (h1 : π 1 = 1) (r : k) : π (ι r) = r := by
  simpa [h1] using hπ r 1

section
variable {ι : k →+* K} {π : K →+ k} (hπ : ∀ r x, π (ι r * x) = r * π x)
include hπ

lemma pi3 (r s : k) (x : K) : π (ι r * x * ι s) = r * π x * s := by
  rw [mul_assoc, mul_comm x, ← mul_assoc, ← map_mul, hπ]; ring

lemma map_map_mul_mul_map (A B : Matrix (Fin a) (Fin a) k) (X : Matrix (Fin a) (Fin a) K) :
    (A.map ι * X * B.map ι).map π = A * X.map π * B := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => pi3 hπ _ _ _

lemma desc_r (X : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin a) (Fin a) k) :
    (X * B.map ι).map π = X.map π * B := by
  have := map_map_mul_mul_map hπ 1 B X
  rwa [Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.one_mul, Matrix.one_mul] at this

lemma desc_l (A : Matrix (Fin a) (Fin a) k) (X : Matrix (Fin a) (Fin a) K) :
    (A.map ι * X).map π = A * X.map π := by
  have := map_map_mul_mul_map hπ A 1 X
  rwa [Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.mul_one, Matrix.mul_one] at this

lemma desc_smul (r : k) (X : Matrix (Fin a) (Fin a) K) : (ι r • X).map π = r • X.map π := by
  ext i j; simp [hπ]

lemma desc_tr (X : Matrix (Fin a) (Fin a) K) (Y : Matrix (Fin a) (Fin a) k) :
    π (X * Y.map ι).trace = (X.map π * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm, hπ, mul_comm]

lemma desc_vec (h1 : π 1 = 1) (X : Matrix (Fin a) (Fin a) K) (v : Fin a → k) :
    X.map π *ᵥ v = fun i => π ((X *ᵥ fun j => ι (v j)) i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (X i j), hπ, mul_comm]
end

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb) (hR : Res F L T E ρb)
include hR

lemma e_eq_one_of_mem_gal_cyc {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc l)) : D.e g = 1 := by
  have := e_cyc D (n := 1) (g := g) fun z hz => by rw [pow_one]; exact mem_Gal_cyc.1 hg z hz
  simpa using this

lemma ad'_in {g : G} (hg : g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l)) (X : Matrix (Fin a) (Fin a) D.k) :
    D.ad' g X = (D.ρ g).val * X * (D.ρ g)⁻¹.val := by
  rw [D.tw g (cm_sub hR.cm hg.1), e_eq_one_of_mem_gal_cyc D hR hg.2, one_smul, D.inn g hg.1]

lemma rho_one_of {g : G} (hg : g ∈ Gal L) (h1 : ρb g = 1) : D.ρ g = 1 :=
  generalLinearGroup_map_injective₂ D.ι (by rw [map_one]; exact (D.ρ_eq g hg).trans h1)

lemma ad'_triv {g : G} (hg : g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : ρb g = 1)
    (X : Matrix (Fin a) (Fin a) D.k) : D.ad' g X = X := by
  rw [ad'_in D hR hg, rho_one_of D hR hg.1 h1]; simp

lemma ad'_hom {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal F) (X : Matrix (Fin a) (Fin a) D.k) :
    D.ad' (g * h) X = D.ad' g (D.ad' h X) := by
  rw [(setup D hR hR.odd.pos).hom' g hg h hh]; rfl

variable {c : Gal F → Matrix (Fin a) (Fin a) D.k}
  (hc : ∀ g h : Gal F, c (g * h) = c g + D.ad' g (c h))
include hc

lemma adjointCocycle_one : c 1 = 0 := by
  have := hc 1 1
  rw [mul_one] at this
  have h1 : D.ad' ((1 : Gal F) : G) (c 1) = c 1 := by
    rw [show ((1 : Gal F) : G) = 1 from rfl, ad'_triv D hR ⟨(Gal L).one_mem, (Gal _).one_mem⟩
      (hR.ovr.1.one)]
  rw [h1] at this
  simpa using this

lemma adjointCocycle_inv (g : Gal F) : D.ad' g (c g⁻¹) = -c g := by
  have := hc g g⁻¹
  rw [mul_inv_cancel, adjointCocycle_one D hR hc] at this
  rw [eq_neg_iff_add_eq_zero, add_comm, ← this]

lemma adjointCocycle_conj (g h : Gal F) (hh : (h : G) ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : ρb h = 1) :
    c (g * h * g⁻¹) = D.ad' g (c h) := by
  rw [hc, hc, show ((g * h : Gal F) : G) = g * h from rfl, ad'_hom D hR g.2 h.2,
    ad'_triv D hR hh h1, adjointCocycle_inv D hR hc]
  abel

lemma adjointCocycle_mul_of_trivial (g h : Gal F) (hh : (h : G) ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : ρb h = 1) :
    c (h * g) = c h + c g := by
  rw [hc, ad'_triv D hR hh h1]

end PolarisedDeformation.df3
end
section

open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df3
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb) (hR : Res F L T E ρb)

lemma rho_map {g : G} (hg : g ∈ Gal L) : (D.ρ g).val.map D.ι = (ρb g).val := by
  rw [← D.ρ_eq g hg]; rfl
lemma rho_inv_map {g : G} (hg : g ∈ Gal L) : (D.ρ g)⁻¹.val.map D.ι = (ρb g)⁻¹.val := by
  rw [← D.ρ_eq g hg]; simp only [push]; rfl

lemma conj_map {g : G} (hg : g ∈ Gal L) (X : Matrix (Fin a) (Fin a) D.k) :
    ((D.ρ g).val * X * (D.ρ g)⁻¹.val).map D.ι = (ρb g).val * X.map D.ι * (ρb g)⁻¹.val := by
  rw [Matrix.map_mul, Matrix.map_mul, rho_map D hg, rho_inv_map D hg]

variable (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
variable {c : Gal F → Matrix (Fin a) (Fin a) D.k}
  (hc : ∀ g h : Gal F, c (g * h) = c g + D.ad' g (c h))
include hR hA hc

theorem exists_trace_ne_zero_of_adequate {h₀ : Gal F} (hh₀ : (h₀ : G) ∈ CyclotomicLayerGaloisGroup L l N) (h₀1 : ρb h₀ = 1) (hch : c h₀ ≠ 0) :
    ∃ τ : Gal F, (τ : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ¬ l ∣ orderOf (ρb τ) ∧ ∃ (α : kl l) (e : Matrix (Fin a) (Fin a) (kl l)),
      (ρb τ).val * e = α • e ∧ e * (ρb τ).val = α • e ∧
      (∀ v, (ρb τ).val *ᵥ v = α • v → e *ᵥ v = v) ∧ (e * (c τ).map D.ι).trace ≠ 0 := by
  classical
  let S : Set (GL (Fin a) (kl l)) := ρb '' (Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l) : Subgroup G)
  let Stab : Submodule (kl l) (Matrix (Fin a) (Fin a) (kl l)) → Prop :=
    fun V => ∀ g ∈ S, ∀ x ∈ V, g.val * x * g⁻¹.val ∈ V
  let V₀ := Submodule.span (kl l) {Z | ∃ h : Gal F, ((h : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ρb h = 1) ∧ Z = (c h).map D.ι}
  have hGL : ∀ {g : G}, g ∈ CyclotomicLayerGaloisGroup L l N → g ∈ Gal L := fun hg => hg.1
  have hst : Stab V₀ := by
    rintro _ ⟨g₁, hg₁, rfl⟩ x hx
    obtain ⟨g, hg, hgx⟩ := im_eq hR hA N g₁ hg₁
    rw [← hgx]
    let g' : Gal F := ⟨g, cm_sub hR.cm (hGL hg)⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, ⟨hh, hh1⟩, rfl⟩ := hx
      refine Submodule.subset_span ⟨g' * h * g'⁻¹, ⟨conj_mem_cyclotomicLayerGaloisGroup hR g'.2 hh, ?_⟩, ?_⟩
      · show ρb (g * h * g⁻¹) = 1
        rw [hR.ovr.1 _ ((Gal L).mul_mem (hGL hg) hh.1) _ ((Gal L).inv_mem (hGL hg)),
          hR.ovr.1 _ (hGL hg) _ hh.1, hh1, mul_one, hR.ovr.1.inv (hGL hg), mul_inv_cancel]
      · rw [adjointCocycle_conj D hR hc g' h ⟨hh.1, (cyclotomicLayerGaloisGroup_le N hh).2⟩ hh1, ad'_in D hR (cyclotomicLayerGaloisGroup_le N hg), conj_map D (hGL hg)]
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  have hne : V₀ ≠ ⊥ := by
    intro h0
    have : (c h₀).map D.ι ∈ V₀ := Submodule.subset_span ⟨h₀, ⟨hh₀, h₀1⟩, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    apply hch; ext i j
    have := congrFun (congrFun this i) j
    simpa using this
  have hex : ∃ n, ∃ V : Submodule (kl l) (Matrix (Fin a) (Fin a) (kl l)), V ≤ V₀ ∧ V ≠ ⊥ ∧ Stab V ∧
      finrank (kl l) V = n := ⟨_, V₀, le_rfl, hne, hst, rfl⟩
  obtain ⟨V, hV, hVne, hVst, hVn⟩ := Nat.find_spec hex
  have hmin : ∀ V' ≤ V, Stab V' → V' = ⊥ ∨ V' = V := by
    intro V' hV' hst'
    by_cases h : V' = ⊥
    · left; exact h
    right; apply Submodule.eq_of_le_of_finrank_le hV'
    rw [hVn]; exact Nat.find_min' hex ⟨V', hV'.trans hV, h, hst', rfl⟩
  obtain ⟨σ, ⟨g₁, hg₁, rfl⟩, hord, α, e, -, he1, he2, he3, x, hxV, hx⟩ := hA.adequate₂.2.2 V hVne hVst hmin
  obtain ⟨h, ⟨hh, hh1⟩, hth⟩ : ∃ h : Gal F, ((h : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ρb h = 1) ∧
      (e * (c h).map D.ι).trace ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let Φ : Matrix (Fin a) (Fin a) (kl l) →ₗ[kl l] kl l :=
      Matrix.traceLinearMap (Fin a) (kl l) (kl l) ∘ₗ LinearMap.mulLeft (kl l) e
    have : V₀ ≤ LinearMap.ker Φ := Submodule.span_le.2 (by
      rintro _ ⟨h, hh, rfl⟩; exact hcon h hh)
    exact hx (this (hV hxV))
  obtain ⟨g₂, hg₂, hg₂e⟩ := im_eq hR hA N g₁ hg₁
  let t₂ : Gal F := ⟨g₂, cm_sub hR.cm (hGL hg₂)⟩
  by_cases h2 : (e * (c t₂).map D.ι).trace ≠ 0
  · exact ⟨t₂, hg₂, by rw [show ((t₂ : Gal F) : G) = g₂ from rfl, hg₂e]; exact hord, α, e,
      by rw [show ((t₂ : Gal F) : G) = g₂ from rfl, hg₂e]; exact he1,
      by rw [show ((t₂ : Gal F) : G) = g₂ from rfl, hg₂e]; exact he2,
      by rw [show ((t₂ : Gal F) : G) = g₂ from rfl, hg₂e]; exact he3, h2⟩
  push Not at h2
  have hρτ : ρb ((h * t₂ : Gal F) : G) = ρb g₁ := by
    show ρb (h * g₂) = _
    rw [hR.ovr.1 _ hh.1 _ (hGL hg₂), hh1, one_mul, hg₂e]
  refine ⟨h * t₂, (CyclotomicLayerGaloisGroup L l N).mul_mem hh hg₂, by rw [hρτ]; exact hord, α, e, by rw [hρτ]; exact he1,
    by rw [hρτ]; exact he2, by rw [hρτ]; exact he3, ?_⟩
  rw [adjointCocycle_mul_of_trivial D hR hc t₂ h ⟨hh.1, (cyclotomicLayerGaloisGroup_le N hh).2⟩ hh1, Matrix.map_add D.ι (map_add D.ι), Matrix.mul_add,
    Matrix.trace_add, h2, add_zero]
  exact hth

end PolarisedDeformation.df3
end
