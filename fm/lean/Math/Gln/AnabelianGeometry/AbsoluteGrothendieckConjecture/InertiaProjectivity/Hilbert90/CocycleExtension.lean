import Mathlib

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂

section
variable {Γ A : Type} [Group Γ] [CommGroup A] [MulDistribMulAction Γ A]

def IsMulTwoCocycle (c : Γ → Γ → A) : Prop :=
  ∀ g h k, c g h * c (g * h) k = g • c h k * c g (h * k)

@[ext] structure w34h9_E (c : Γ → Γ → A) where
  fst : A
  snd : Γ

variable (c : Γ → Γ → A)

instance : Mul (w34h9_E c) := ⟨fun x y => ⟨x.fst * x.snd • y.fst * c x.snd y.snd, x.snd * y.snd⟩⟩
instance : One (w34h9_E c) := ⟨⟨(c 1 1)⁻¹, 1⟩⟩
instance : Inv (w34h9_E c) :=
  ⟨fun x => ⟨(c 1 1)⁻¹ * (x.snd⁻¹ • x.fst)⁻¹ * (c x.snd⁻¹ x.snd)⁻¹, x.snd⁻¹⟩⟩

variable {c}

@[simp] theorem cocycleExtension_mul_fst (x y : w34h9_E c) :
    (x * y).fst = x.fst * x.snd • y.fst * c x.snd y.snd := rfl
@[simp] theorem cocycleExtension_mul_snd (x y : w34h9_E c) : (x * y).snd = x.snd * y.snd := rfl
@[simp] theorem cocycleExtension_one_fst : (1 : w34h9_E c).fst = (c 1 1)⁻¹ := rfl
@[simp] theorem cocycleExtension_one_snd : (1 : w34h9_E c).snd = 1 := rfl
@[simp] theorem cocycleExtension_inv_snd (x : w34h9_E c) : x⁻¹.snd = x.snd⁻¹ := rfl
theorem cocycleExtension_inv_fst (x : w34h9_E c) :
    x⁻¹.fst = (c 1 1)⁻¹ * (x.snd⁻¹ • x.fst)⁻¹ * (c x.snd⁻¹ x.snd)⁻¹ := rfl

theorem twoCocycle_one_left (hc : IsMulTwoCocycle c) (g : Γ) : c 1 g = c 1 1 := by
  have := hc 1 1 g
  simp only [one_mul, one_smul] at this
  exact (mul_right_cancel this).symm

theorem twoCocycle_apply_one_right (hc : IsMulTwoCocycle c) (g : Γ) : c g 1 = g • c 1 1 := by
  have := hc g 1 1
  simp only [mul_one] at this
  exact mul_right_cancel this

theorem mul_rearrange_of_mul_eq_mul (X Y Z C1 C2 C3 C4 : A) (h : C1 * C2 = C3 * C4) :
    X * Y * C1 * Z * C2 = X * (Y * Z * C3) * C4 := by
  calc X * Y * C1 * Z * C2 = X * Y * Z * (C1 * C2) := by ac_rfl
    _ = X * Y * Z * (C3 * C4) := by rw [h]
    _ = X * (Y * Z * C3) * C4 := by ac_rfl

instance cocycleExtension_group [hc : Fact (IsMulTwoCocycle c)] : Group (w34h9_E c) :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext
      · simp only [cocycleExtension_mul_fst, cocycleExtension_mul_snd, smul_mul', mul_smul]
        exact mul_rearrange_of_mul_eq_mul _ _ _ _ _ _ _ (hc.out x.snd y.snd z.snd)
      · simp only [cocycleExtension_mul_snd, mul_assoc])
    (fun x => by
      ext
      · simp only [cocycleExtension_mul_fst, cocycleExtension_one_fst, cocycleExtension_one_snd]
        rw [one_smul, twoCocycle_one_left hc.out x.snd, mul_right_comm, inv_mul_cancel, one_mul]
      · simp only [cocycleExtension_mul_snd, cocycleExtension_one_snd, one_mul])
    (fun x => by
      ext
      · simp only [cocycleExtension_mul_fst, cocycleExtension_one_fst, cocycleExtension_inv_snd, cocycleExtension_inv_fst]
        rw [mul_right_comm ((c 1 1)⁻¹ * (x.snd⁻¹ • x.fst)⁻¹), inv_mul_cancel_right,
          inv_mul_cancel_right]
      · simp only [cocycleExtension_mul_snd, cocycleExtension_one_snd, cocycleExtension_inv_snd, inv_mul_cancel])

variable (c) in
def cocycleExtensionInl (a : A) : w34h9_E c := ⟨a * (c 1 1)⁻¹, 1⟩

variable (c) in
def cocycleExtensionProj [Fact (IsMulTwoCocycle c)] : w34h9_E c →* Γ where
  toFun x := x.snd
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem cocycleExtensionProj_apply [Fact (IsMulTwoCocycle c)] (x : w34h9_E c) : cocycleExtensionProj c x = x.snd := rfl

theorem cocycleExtension_pow_snd [Fact (IsMulTwoCocycle c)] (x : w34h9_E c) (k : ℕ) : (x ^ k).snd = x.snd ^ k := by
  rw [← cocycleExtensionProj_apply, map_pow]; rfl

theorem inv_snd' [Fact (IsMulTwoCocycle c)] (x : w34h9_E c) : (x⁻¹).snd = x.snd⁻¹ := rfl

theorem cocycleExtensionInl_mul [Fact (IsMulTwoCocycle c)] (a b : A) :
    cocycleExtensionInl c (a * b) = cocycleExtensionInl c a * cocycleExtensionInl c b := by
  ext
  · simp only [cocycleExtensionInl, cocycleExtension_mul_fst, one_smul]
    rw [mul_assoc (a * (c 1 1)⁻¹), inv_mul_cancel_right, mul_right_comm]
  · simp [cocycleExtensionInl]

theorem cocycleExtensionInl_one [Fact (IsMulTwoCocycle c)] : cocycleExtensionInl c 1 = 1 := by
  ext
  · simp [cocycleExtensionInl]
  · rfl

theorem cocycleExtensionInl_inj [Fact (IsMulTwoCocycle c)] {a b : A} (h : cocycleExtensionInl c a = cocycleExtensionInl c b) : a = b :=
  mul_right_cancel (congrArg w34h9_E.fst h)

theorem cocycleExtension_mul_inl [hc : Fact (IsMulTwoCocycle c)] (y : w34h9_E c) (a : A) :
    y * cocycleExtensionInl c a = cocycleExtensionInl c (y.snd • a) * y := by
  ext
  · simp only [cocycleExtensionInl, cocycleExtension_mul_fst]
    rw [smul_mul', smul_inv', twoCocycle_apply_one_right hc.out y.snd, one_smul, twoCocycle_one_left hc.out y.snd, ← mul_assoc,
      inv_mul_cancel_right, mul_right_comm (y.snd • a * (c 1 1)⁻¹), inv_mul_cancel_right, mul_comm]
  · simp [cocycleExtensionInl]

theorem cocycleExtension_eq_inl_of_snd_eq_one [Fact (IsMulTwoCocycle c)] (y : w34h9_E c) (h : y.snd = 1) :
    y = cocycleExtensionInl c (y.fst * c 1 1) := by
  ext
  · simp [cocycleExtensionInl]
  · simpa [cocycleExtensionInl] using h

theorem exists_coboundary_of_hom_section [Fact (IsMulTwoCocycle c)] (Q : Subgroup Γ) (S : Γ → w34h9_E c)
    (hS1 : ∀ g ∈ Q, (S g).snd = g) (hS2 : ∀ g ∈ Q, ∀ h ∈ Q, S (g * h) = S g * S h) :
    ∃ f : Γ → A, ∀ g ∈ Q, ∀ h ∈ Q, c g h * f (g * h) = f g * g • f h := by
  refine ⟨fun g => ((S g).fst)⁻¹, fun g hg h hh => ?_⟩
  have e := congrArg w34h9_E.fst (hS2 g hg h hh)
  rw [cocycleExtension_mul_fst, hS1 g hg, hS1 h hh] at e
  show c g h * ((S (g * h)).fst)⁻¹ = ((S g).fst)⁻¹ * g • ((S h).fst)⁻¹
  rw [e, smul_inv', mul_inv, mul_inv, mul_comm (c g h), inv_mul_cancel_right]

end

end AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
