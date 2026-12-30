import Gln.GaussianModel.AllRanks.Weight.Image
import Gln.GaussianModel.AllRanks.Weight.Quotient
import Gln.GaussianModel.AllRanks.Weight.Sections.Degree
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField

variable {E : Type} [VField E] {G : Maass.HaarGroup} {F : FunField (lin E) G} {γ : Type*} [MulAction 𝔖 γ] {z : γ} {g : 𝔖} {A B : F.K.Sub Unit}

theorem corank_pos : 0 < 1 - rk B ↔ B ≠ ⊤ :=
  ⟨fun h e => by simp [e] at h, fun h => by simpa using rk_strictMono h.lt_top⟩

theorem corank_sup (h : A ⫫ B) : 1 - rk (A ⊔ B) = (1 - rk A) * (1 - rk B) := by
  linarith [rk_sup_add_inf A B, Indep.rk_inf (apart_iff_indep.1 h)]

theorem sup_ne_top (h : A ⫫ B) (a : A ≠ ⊤) (b : B ≠ ⊤) : A ⊔ B ≠ ⊤ :=
  corank_pos.1 (corank_sup h ▸ mul_pos (corank_pos.2 a) (corank_pos.2 b))

variable (F) in
@[ext] structure Letter where
  B : F.K.Sub Unit
  op : 𝒪 E
  bdl : F.var.Subbundle₃ B
  ne_top : B ≠ ⊤
  within : ∃ r, Within 0 r (op : E)

namespace Letter

instance : SMul 𝔖 (Letter F) := ⟨fun g M => ⟨g • M.B, g • M.op, by simp [M.bdl], by simp [M.ne_top], M.within.imp fun _ h => h.smul g⟩⟩

variable {M N : Letter F}

@[simp] theorem smul_B : (g • M).B = g • M.B := rfl
@[simp] theorem smul_op : (g • M).op = g • M.op := rfl

instance : MulAction 𝔖 (Letter F) where
  one_smul _ := Letter.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := Letter.ext (mul_smul ..) (mul_smul ..)

instance : Nominal (Letter F) := ⟨fun M => (Nominal.lies (M.B, M.op)).of (by simp [Letter.ext_iff])⟩

theorem B_apart (h : M ⫫ z) : M.B ⫫ z := h.of fun _ => congrArg Letter.B
theorem op_apart (h : M ⫫ z) : M.op ⫫ z := h.of fun _ => congrArg op
theorem apart (h : M.B ⫫ z) (k : M.op ⫫ z) : M ⫫ z := h.of₂ k fun _ a b => Letter.ext a b

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply B_apart | apply op_apart)

theorem pos (M : Letter F) : 0 < 1 - rk M.B := corank_pos.2 M.ne_top

theorem isUnit (M : Letter F) : IsUnit (M.op : E) := M.within.elim fun _ h => h.unit

@[simps] def plain (B : F.K.Sub Unit) (b : F.var.Subbundle₃ B) (t : B ≠ ⊤) : Letter F := ⟨B, 1, b, t, 0, within_one⟩

@[simps] def mul (M N : Letter F) (h : M ⫫ N) : Letter F :=
  ⟨M.B ⊔ N.B, M.op * N.op, Class.sup _ M.bdl N.bdl, sup_ne_top (by apart) M.ne_top N.ne_top,
    let ⟨_, a⟩ := M.within; let ⟨_, b⟩ := N.within; ⟨_, by simpa using a.mul b⟩⟩

def sys (M : Letter F) : Letter F := plain M.B M.bdl M.ne_top

def twist (M : Letter F) : Letter F := plain (imageBy F.emb (Ring.inverse (M.op : E)) M.B) (bdl_imageBy_emb M.bdl _) <| by
  rw [← corank_pos, rk_imageBy _ M.isUnit.ringInverse]; exact M.pos

@[simp] theorem sys_B : M.sys.B = M.B := rfl
@[simp] theorem sys_op : M.sys.op = 1 := rfl
@[simp] theorem twist_op : M.twist.op = 1 := rfl
theorem twist_B : M.twist.B = imageBy F.emb (Ring.inverse (M.op : E)) M.B := rfl
@[simp] theorem rk_twist : rk M.twist.B = rk M.B := rk_imageBy _ M.isUnit.ringInverse _
@[simp] theorem imageBy_twist : imageBy F.emb (M.op : E) M.twist.B = M.B := by simp [twist_B, ← imageBy_mul, Ring.mul_inverse_cancel _ M.isUnit]
@[simp] theorem smul_sys : g • M.sys = (g • M).sys := Letter.ext rfl (by simp)
@[simp] theorem smul_twist : g • M.twist = (g • M).twist := Letter.ext (by simp [twist_B]) (by simp)

theorem sys_apart (h : M ⫫ z) : M.sys ⫫ z := h.of (by simp +contextual)
theorem twist_apart (h : M ⫫ z) : M.twist ⫫ z := h.of (by simp +contextual)
theorem mul_apart {o} (h : M ⫫ z) (k : N ⫫ z) : M.mul N o ⫫ z := apart (by simp only [mul_B]; apart) (by simp only [mul_op]; apart)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply sys_apart | apply twist_apart | apply Letter.mul_apart)

end Letter

variable (F) in
def Word : Type := Quotient (MulAction.orbitRel 𝔖 (Letter F))

def Letter.word (M : Letter F) : Word F := Quotient.mk _ M

namespace Word

variable {M N : Letter F} {P Q R : Word F}

@[induction_eliminator] theorem ind {p : Word F → Prop} (h : ∀ M : Letter F, p M.word) (Q) : p Q := Quotient.ind h Q

theorem word_eq : M.word = N.word ↔ ∃ g : 𝔖, g • N = M := Quotient.eq

@[simp] theorem word_smul : (g • M).word = M.word := word_eq.2 ⟨g, rfl⟩

theorem exists_apart [Nominal γ] (Q : Word F) (z : γ) : ∃ M : Letter F, M.word = Q ∧ M ⫫ z := by
  induction Q with | h M => exact let ⟨g, h⟩ := exists_apart_copy M z; ⟨_, word_smul, h⟩

def lift {α : Sort*} (f : Letter F → α) (h : ∀ (g : 𝔖) M, f (g • M) = f M) : Word F → α := Quotient.lift f fun _ M ⟨g, e⟩ => e ▸ h g M

@[simp] theorem lift_word {α : Sort*} (f : Letter F → α) (h) : lift f h M.word = f M := rfl

theorem exists_mul (P Q : Word F) : ∃ R, ∀ (M N : Letter F) h, M.word = P → N.word = Q → (M.mul N h).word = R := by
  induction Q with | h N =>
  obtain ⟨M, rfl, h⟩ := P.exists_apart N
  refine ⟨(M.mul N h).word, fun _ _ k a b => ?_⟩
  obtain ⟨g, rfl⟩ := word_eq.1 a
  obtain ⟨g', rfl⟩ := word_eq.1 b
  obtain ⟨f, a, b⟩ := h.exists_glue k
  simp only [Letter.ext_iff, Letter.smul_B, Letter.smul_op] at a b
  exact word_eq.2 ⟨f, by simp [Letter.ext_iff, a, b]⟩

instance instMul : Mul (Word F) := ⟨fun P Q => (exists_mul P Q).choose⟩

instance instOne : One (Word F) := ⟨(Letter.plain ⊥ (Class.bot _) (corank_pos.1 (by simp))).word⟩

theorem word_mul (h : M ⫫ N) : (M.mul N h).word = M.word * N.word := (exists_mul ..).choose_spec M N h rfl rfl

theorem one_def : (1 : Word F) = (Letter.plain ⊥ (Class.bot _) (corank_pos.1 (by simp))).word := rfl

theorem ind₂ {p : Word F → Word F → Prop} (h : ∀ M N : Letter F, M ⫫ N → p M.word N.word) (P Q) : p P Q := by
  induction Q with | h N => obtain ⟨M, rfl, k⟩ := P.exists_apart N; exact h M N k

private theorem comm (P Q : Word F) : P * Q = Q * P := by
  induction P, Q using ind₂ with | h M N h =>
  rw [← word_mul h, ← word_mul h.symm]
  exact congrArg _ (Letter.ext (sup_comm ..) (Apart.comm (by apart)))

private theorem one (Q : Word F) : 1 * Q = Q := by
  induction Q with | h M =>
  rw [one_def, ← word_mul (Letter.apart (by simp) (by simp))]
  exact congrArg _ (by simp [Letter.ext_iff])

instance : CommMonoid (Word F) where
  mul_comm := private comm
  one_mul := private one
  mul_one Q := private (comm ..).trans (one Q)
  mul_assoc P Q R := by
    induction P, Q using ind₂ with | h M N h =>
    obtain ⟨L, rfl, k⟩ := R.exists_apart (M, N)
    obtain ⟨_, k⟩ := apart_prod.1 k
    rw [← word_mul h, ← word_mul k.symm, ← word_mul (by apart), ← word_mul (by apart)]
    exact congrArg _ (Letter.ext (sup_assoc ..) (mul_assoc ..))

def deg : Word F → ℝ := lift (fun M => F.var.ht M.B / (1 - rk M.B)) (by simp)

theorem deg_word : M.word.deg = F.var.ht M.B / (1 - rk M.B) := rfl

@[simp] theorem deg_nonneg (Q : Word F) : 0 ≤ Q.deg := by induction Q with | h M => exact div_nonneg (F.var.ht_nonneg M.bdl) M.pos.le

@[simp] theorem deg_mul (P Q : Word F) : (P * Q).deg = P.deg + Q.deg := by
  induction P, Q using ind₂ with | h M N h =>
  have k : M.B ⫫ N.B := by apart
  simp only [← word_mul h, deg_word, Letter.mul_B, corank_sup k, ht_sup_of_indep M.bdl N.bdl k]
  field_simp [M.pos.ne', N.pos.ne']

@[simp] theorem deg_one : (1 : Word F).deg = 0 := by have := deg_mul (1 : Word F) 1; rw [one_mul] at this; linarith

@[simp] theorem deg_pow (Q : Word F) (n : ℕ) : (Q ^ n).deg = n * Q.deg := by induction n <;> simp [*, pow_succ, add_mul]

def sys : Word F →* Word F := ⟨⟨lift (·.sys.word) fun g M => by rw [← M.smul_sys, word_smul], rfl⟩, ind₂ fun M N h => by
  simp only [← word_mul h, lift_word]
  rw [← word_mul (by apart)]; exact congrArg _ (by simp [Letter.ext_iff])⟩

def twist : Word F →* Word F where
  toFun := lift (·.twist.word) fun g M => by rw [← M.smul_twist, word_smul]
  map_one' := congrArg Letter.word (by simp [Letter.ext_iff, Letter.twist_B])
  map_mul' := ind₂ fun M N h => by
    simp only [← word_mul h, lift_word]
    rw [← word_mul (by apart)]
    refine congrArg _ (Letter.ext ?_ (by simp))
    simp only [Letter.twist_B, Letter.mul_B, Letter.mul_op, 𝒪.coe_mul]
    rw [Ring.mul_inverse_rev' (Apart.commute (by apart)), imageBy_mul, imageBy_sup, imageBy_of_apart (B := N.B) M.isUnit.ringInverse (by apart),
      imageBy_sup, imageBy_of_apart N.isUnit.ringInverse (by apart)]

theorem sys_word : M.word.sys = M.sys.word := rfl
theorem twist_word : M.word.twist = M.twist.word := rfl

@[simp] theorem sys_sys (Q : Word F) : Q.sys.sys = Q.sys := by induction Q; rfl
@[simp] theorem sys_twist (Q : Word F) : Q.twist.sys = Q.twist := by induction Q; rfl
@[simp] theorem twist_sys (Q : Word F) : Q.sys.twist = Q.sys := by induction Q; exact congrArg Letter.word (by simp [Letter.ext_iff, Letter.twist_B])
@[simp] theorem twist_twist (Q : Word F) : Q.twist.twist = Q.twist := by rw [← Q.sys_twist, twist_sys]
@[simp] theorem deg_sys (Q : Word F) : Q.sys.deg = Q.deg := by induction Q; rfl

@[simp] theorem deg_twist (Q : Word F) : Q.twist.deg = Q.deg := by
  induction Q with | h M => rw [twist_word, deg_word, deg_word, M.rk_twist, M.twist_B, ht_imageBy M.bdl M.isUnit.ringInverse]

theorem exists_same (h : Q.sys = M.word.sys) : ∃ N : Letter F, N.word = Q ∧ N.B = M.B := by
  induction Q with | h N =>
  obtain ⟨g, e⟩ := word_eq.1 h.symm
  exact ⟨g • N, word_smul, (congrArg Letter.B e :)⟩

theorem exists_untwist (h : P.sys = Q.twist) : ∃ R : Word F, R.sys = Q.sys ∧ R.twist = P.twist := by
  induction Q with | h M =>
  obtain ⟨N, rfl, e⟩ := exists_same (M := M.twist) h
  obtain ⟨_, a⟩ := M.within
  obtain ⟨_, b⟩ := N.within
  refine ⟨Letter.word ⟨M.B, M.op * N.op, M.bdl, M.ne_top, _, (a.mul b).mono (by simp) le_rfl⟩, rfl, ?_⟩
  rw [twist_word, twist_word]
  exact congrArg _ (by simp [Letter.ext_iff, Letter.twist_B, e, ← imageBy_mul, Ring.inverse_mul (.inl M.isUnit)])

def Bounded (Q : Word F) (r : ℝ) : Prop := Q.lift (fun M => Within 0 r (M.op : E)) (by simp [within_iff_rks])

theorem exists_bounded (Q : Word F) : ∃ r, Q.Bounded r := by induction Q with | h M => exact M.within

theorem Bounded.mono {r s : ℝ} (h : Q.Bounded r) (l : r ≤ s) : Q.Bounded s := by induction Q; exact Within.mono h le_rfl l

theorem Bounded.nonneg {r : ℝ} (h : Q.Bounded r) : 0 ≤ r := by induction Q; exact Within.le_bound h

theorem Bounded.mul {r s : ℝ} (p : P.Bounded r) (q : Q.Bounded s) : (P * Q).Bounded (r + s) := by
  induction P, Q using ind₂ with | h M N h => simpa [← word_mul h, Bounded] using Within.mul p q

theorem bounded_sys (Q : Word F) : Q.sys.Bounded 0 := by induction Q; exact within_one

theorem Bounded.pow {r : ℝ} (h : Q.Bounded r) (n : ℕ) : (Q ^ n).Bounded (n * r) := by
  induction n with
  | zero => simpa using bounded_sys (1 : Word F)
  | succ n k => simpa [pow_succ, add_mul] using k.mul h

end Word

end Grand.Weight
