import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section

variable (p : ℕ) [Fact p.Prime]

@[ext] structure HeisenbergZModPow (k : ℕ) where
  a : ZMod (p ^ k)
  b : ZMod (p ^ k)
  c : ZMod (p ^ k)

variable {p} in
instance HeisenbergZModPow_mul (k : ℕ) : Mul (HeisenbergZModPow p k) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
variable {p} in
instance HeisenbergZModPow_one (k : ℕ) : One (HeisenbergZModPow p k) := ⟨⟨0, 0, 0⟩⟩
variable {p} in
instance HeisenbergZModPow_inv (k : ℕ) : _root_.Inv (HeisenbergZModPow p k) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

section
variable {p} {k : ℕ}
@[simp] theorem heisenbergZModPow_mul_a (x y : HeisenbergZModPow p k) : (x * y).a = x.a + y.a := rfl
@[simp] theorem heisenbergZModPow_mul_b (x y : HeisenbergZModPow p k) : (x * y).b = x.b + y.b := rfl
@[simp] theorem heisenbergZModPow_mul_c (x y : HeisenbergZModPow p k) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] theorem heisenbergZModPow_one_a : (1 : HeisenbergZModPow p k).a = 0 := rfl
@[simp] theorem heisenbergZModPow_one_b : (1 : HeisenbergZModPow p k).b = 0 := rfl
@[simp] theorem heisenbergZModPow_one_c : (1 : HeisenbergZModPow p k).c = 0 := rfl
@[simp] theorem heisenbergZModPow_inv_a (x : HeisenbergZModPow p k) : x⁻¹.a = -x.a := rfl
@[simp] theorem heisenbergZModPow_inv_b (x : HeisenbergZModPow p k) : x⁻¹.b = -x.b := rfl
@[simp] theorem heisenbergZModPow_inv_c (x : HeisenbergZModPow p k) : x⁻¹.c = -x.c + x.a * x.b := rfl
end

instance HeisenbergZModPow_group (k : ℕ) : Group (HeisenbergZModPow p k) where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp <;> ring

theorem heisenbergZModPow_comm {k : ℕ} (x y : HeisenbergZModPow p k) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  ext <;> simp <;> ring

theorem heisenbergZModPow_prod {k : ℕ} (n : ℕ) : ∀ f : Fin n → ZMod (p ^ k),
    (List.ofFn fun i => (⟨0, 0, f i⟩ : HeisenbergZModPow p k)).prod = ⟨0, 0, ∑ i, f i⟩ := by
  induction n with
  | zero => intro f; simp; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
    ext <;> simp

@[ext] structure FunctionSemidirect (k : ℕ) (Q Om : Type) where
  f : Om → ZMod (p ^ k)
  q : Q

section
variable {p} {k : ℕ} {Q Om : Type} [Group Q] [MulAction Q Om]
instance FunctionSemidirect_mul : Mul (FunctionSemidirect p k Q Om) :=
  ⟨fun x y => ⟨fun o => x.f o + y.f (x.q⁻¹ • o), x.q * y.q⟩⟩
instance FunctionSemidirect_one : One (FunctionSemidirect p k Q Om) := ⟨⟨0, 1⟩⟩
instance FunctionSemidirect_inv : _root_.Inv (FunctionSemidirect p k Q Om) := ⟨fun x => ⟨fun o => -x.f (x.q • o), x.q⁻¹⟩⟩
@[simp] theorem functionSemidirect_mul_f (x y : FunctionSemidirect p k Q Om) (o : Om) :
    (x * y).f o = x.f o + y.f (x.q⁻¹ • o) := rfl
@[simp] theorem functionSemidirect_mul_q (x y : FunctionSemidirect p k Q Om) : (x * y).q = x.q * y.q := rfl
@[simp] theorem functionSemidirect_one_f (o : Om) : (1 : FunctionSemidirect p k Q Om).f o = 0 := rfl
@[simp] theorem functionSemidirect_one_q : (1 : FunctionSemidirect p k Q Om).q = 1 := rfl
@[simp] theorem functionSemidirect_inv_f (x : FunctionSemidirect p k Q Om) (o : Om) : x⁻¹.f o = -x.f (x.q • o) := rfl
@[simp] theorem functionSemidirect_inv_q (x : FunctionSemidirect p k Q Om) : x⁻¹.q = x.q⁻¹ := rfl
end

instance FunctionSemidirect_group (k : ℕ) (Q Om : Type) [Group Q] [MulAction Q Om] : Group (FunctionSemidirect p k Q Om) where
  mul_assoc x y z := by
    refine FunctionSemidirect.ext ?_ ?_
    · funext o; simp [mul_inv_rev, mul_smul, add_assoc]
    · simp [mul_assoc]
  one_mul x := by
    refine FunctionSemidirect.ext ?_ ?_
    · funext o; simp
    · simp
  mul_one x := by
    refine FunctionSemidirect.ext ?_ ?_
    · funext o; simp
    · simp
  inv_mul_cancel x := by
    refine FunctionSemidirect.ext ?_ ?_
    · funext o; simp
    · simp

def functionSemidirectEquiv (k : ℕ) (Q Om : Type) : FunctionSemidirect p k Q Om ≃ (Om → ZMod (p ^ k)) × Q where
  toFun x := (x.f, x.q)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance FunctionSemidirect_finite (k : ℕ) (Q Om : Type) [Finite Q] [Finite Om] : Finite (FunctionSemidirect p k Q Om) :=
  Finite.of_equiv _ (functionSemidirectEquiv p k Q Om).symm

theorem functionSemidirect_pgroup (k : ℕ) (Q Om : Type) [Group Q] [MulAction Q Om] [Finite Q] [Finite Om]
    (hQ : IsPGroup p Q) : IsPGroup p (FunctionSemidirect p k Q Om) := by
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := Q)).mp hQ
  apply IsPGroup.of_card (n := k * Nat.card Om + m)
  rw [Nat.card_congr (functionSemidirectEquiv p k Q Om), Nat.card_prod, Nat.card_fun, Nat.card_zmod, hm,
    pow_add, pow_mul]

def functionSemidirectRight (k : ℕ) (Q Om : Type) [Group Q] [MulAction Q Om] : FunctionSemidirect p k Q Om →* Q where
  toFun x := x.q
  map_one' := rfl
  map_mul' _ _ := rfl

def functionSemidirectInr (k : ℕ) (Q Om : Type) [Group Q] [MulAction Q Om] : Q →* FunctionSemidirect p k Q Om where
  toFun q := ⟨0, q⟩
  map_one' := rfl
  map_mul' _ _ := by
    refine FunctionSemidirect.ext ?_ ?_
    · funext o; simp
    · rfl

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC
