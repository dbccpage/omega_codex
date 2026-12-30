import Mathlib
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultilinearCocycle
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.CupProductCocycles
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.ConnectingMap
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AntisymmetrizedCoboundary
open Equiv
variable {Λ M G : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [CommGroup G]

def antisymmetrize {b : ℕ} (f : (Fin b → G) → M) (g : Fin b → G) : M :=
  ∑ σ : Perm (Fin b), (Perm.sign σ : ℤ) • f (g ∘ σ)

omit [CommGroup G] in
theorem neg_one_pow_smul' (n : ℕ) (x : M) : ((-1 : Λ) ^ n) • x = ((-1 : ℤ) ^ n) • x := by
  rw [← Int.cast_smul_eq_zsmul Λ]; push_cast; rfl

theorem d_triv (n : ℕ) (ψ : (Fin n → G) → M) (g : Fin (n + 1) → G) :
    (inhomogeneousCochains.d (Rep.trivial Λ G M) n).hom ψ g =
      ψ (fun i => g i.succ) + ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • ψ (Fin.contractNth j (· * ·) g) := by
  simp [inhomogeneousCochains.d_hom_apply, neg_one_pow_smul']

theorem contract_swap {n : ℕ} (h : Fin (n + 1) → G) (j : Fin n) :
    Fin.contractNth (Fin.castSucc j) (· * ·) (h ∘ swap j.castSucc j.succ) =
      Fin.contractNth (Fin.castSucc j) (· * ·) h := by
  funext k
  simp only [Fin.contractNth, Function.comp_apply, Fin.val_castSucc]
  have h1 : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  split_ifs with ha hb
  · rw [swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
  · have e1 : k.castSucc = j.castSucc := Fin.ext (by simp [hb])
    have e2 : k.succ = j.succ := Fin.ext (by simp [hb])
    rw [e1, e2, swap_apply_left, swap_apply_right, mul_comm]
  · rw [swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega

theorem antisymmetrize_d_eq_zero (n : ℕ) (ψ : (Fin n → G) → M) (g : Fin (n + 1) → G) :
    antisymmetrize ((inhomogeneousCochains.d (Rep.trivial Λ G M) n).hom ψ) g = 0 := by
  have key : antisymmetrize ((inhomogeneousCochains.d (Rep.trivial Λ G M) n).hom ψ) g =
      ∑ σ : Perm (Fin (n + 1)), (Perm.sign σ : ℤ) • (ψ (fun i => (g ∘ σ) i.succ) +
        ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • ψ (Fin.contractNth j (· * ·) (g ∘ σ))) :=
    Finset.sum_congr rfl fun σ _ => congrArg _ (d_triv n ψ (g ∘ σ))
  rw [key]
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun σ (j : Fin (n + 1)) =>
    (Perm.sign σ : ℤ) • ((-1 : ℤ) ^ ((j : ℕ) + 1)) • ψ (Fin.contractNth j (· * ·) (g ∘ σ))), Fin.sum_univ_castSucc]
  have hmid : ∀ j : Fin n, ∑ σ : Perm (Fin (n + 1)), (Perm.sign σ : ℤ) • ((-1 : ℤ) ^ ((j.castSucc : ℕ) + 1)) •
      ψ (Fin.contractNth j.castSucc (· * ·) (g ∘ σ)) = 0 := by
    intro j
    have hne : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
    refine Finset.sum_involution (fun σ _ => σ * swap j.castSucc j.succ) (fun σ _ => ?_) (fun σ _ _ => ?_)
      (fun _ _ => Finset.mem_univ _) (fun σ _ => by simp [mul_assoc])
    · rw [Perm.coe_mul, ← Function.comp_assoc, contract_swap, Perm.sign_mul, Perm.sign_swap hne]
      simp
    · intro hσ
      have := congrArg (fun τ => (σ⁻¹ * τ) j.castSucc) hσ
      simp [swap_apply_left] at this
      exact hne this.symm
  simp only [hmid, Finset.sum_const_zero, zero_add]
  have hlast : ∀ σ : Perm (Fin (n + 1)), Fin.contractNth (Fin.last n) (· * ·) (g ∘ σ) = fun k => g (σ k.castSucc) := by
    intro σ; funext k
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]; rfl
  simp only [hlast]
  have hrot : ∀ k : Fin n, finRotate (n + 1) k.castSucc = k.succ := by
    intro k; apply Fin.ext
    rw [coe_finRotate_of_ne_last (by rw [Ne, Fin.ext_iff]; simp; omega)]; simp
  have hrot' : ∀ k : Fin n, (finRotate (n + 1))⁻¹ k.succ = k.castSucc := by
    intro k; rw [Perm.inv_eq_iff_eq, hrot]
  rw [← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1))⁻¹)]
  simp only [Equiv.coe_mulRight, Perm.coe_mul, Function.comp_apply, hrot', Perm.sign_mul, Perm.sign_inv,
    sign_finRotate, Fin.val_last]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have : ((Perm.sign σ * (-1) ^ (n + 1 - 1) : ℤˣ) : ℤ) + (Perm.sign σ : ℤ) * (-1) ^ (n + 1) = 0 := by
    simp only [Nat.add_sub_cancel, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]; ring
  rw [smul_smul, ← add_smul, this, zero_smul]

end ArithmeticGroupCohomology.AntisymmetrizedCoboundary
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AntisymmetrizedCoboundary
variable {V M : Type} [AddCommGroup M]

def cobd : (m : ℕ) → ((Fin m → V) → M) → (Fin (m + 1) → V) → M
  | 0, Φ => fun _ => Φ Fin.elim0
  | m + 1, Φ => fun x => Φ (Fin.tail x) - cobd m (fun y => Φ (Fin.cons (x 0) y)) (Fin.tail x)

def prismOp (π : V → V) : (m : ℕ) → ((Fin (m + 1) → V) → M) → (Fin m → V) → M
  | 0, _ => fun _ => 0
  | m + 1, Φ => fun x =>
      Φ (Fin.cons (x 0) (π ∘ x)) - prismOp π m (fun y => Φ (Fin.cons (x 0) y)) (Fin.tail x)

theorem cobd_cons₂ (m : ℕ) (Φ : (Fin (m + 1) → V) → M) (a : V) (y : Fin (m + 1) → V) :
    cobd (m + 1) Φ (Fin.cons a y) = Φ y - cobd m (fun z => Φ (Fin.cons a z)) y := by
  simp [cobd]

theorem prismOp_cons (π : V → V) (m : ℕ) (Φ : (Fin (m + 2) → V) → M) (a : V) (y : Fin m → V) :
    prismOp π (m + 1) Φ (Fin.cons a y) =
      Φ (Fin.cons a (Fin.cons (π a) (π ∘ y))) - prismOp π m (fun z => Φ (Fin.cons a z)) y := by
  simp [prismOp, Fin.comp_cons]

theorem exists_cons {m : ℕ} (x : Fin (m + 1) → V) : ∃ a y, x = Fin.cons a y :=
  ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩

theorem cobd_smul_add_smul (a b : ℤ) : ∀ (m : ℕ) (Φ Ψ : (Fin m → V) → M) (x : Fin (m + 1) → V),
    cobd m (fun y => a • Φ y + b • Ψ y) x = a • cobd m Φ x + b • cobd m Ψ x := by
  intro m
  induction m with
  | zero => intro Φ Ψ x; rfl
  | succ m ih =>
    intro Φ Ψ x
    obtain ⟨c, y, rfl⟩ := exists_cons x
    rw [cobd_cons₂, cobd_cons₂, cobd_cons₂, ih]
    simp only [smul_sub]; abel

theorem cobd_sub₂ (m : ℕ) (Φ Ψ : (Fin m → V) → M) (x : Fin (m + 1) → V) :
    cobd m (fun y => Φ y - Ψ y) x = cobd m Φ x - cobd m Ψ x := by
  have := cobd_smul_add_smul 1 (-1) m Φ Ψ x
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at this
  exact this

theorem cobd_add₂ (m : ℕ) (Φ Ψ : (Fin m → V) → M) (x : Fin (m + 1) → V) :
    cobd m (fun y => Φ y + Ψ y) x = cobd m Φ x + cobd m Ψ x := by
  simpa using cobd_smul_add_smul 1 1 m Φ Ψ x

theorem cobd_zero (m : ℕ) (x : Fin (m + 1) → V) : cobd m (fun _ => (0 : M)) x = 0 := by
  simpa using cobd_smul_add_smul 0 0 m (fun _ => (0 : M)) (fun _ => (0 : M)) x

theorem cobd_neg (m : ℕ) (Φ : (Fin m → V) → M) (x : Fin (m + 1) → V) :
    cobd m (fun y => -Φ y) x = -cobd m Φ x := by
  simpa using cobd_smul_add_smul (-1) 0 m Φ Φ x

theorem cobd_comp (f : V → V) : ∀ (m : ℕ) (Φ : (Fin m → V) → M) (x : Fin (m + 1) → V),
    cobd m (fun y => Φ (f ∘ y)) x = cobd m Φ (f ∘ x) := by
  intro m
  induction m with
  | zero =>
    intro Φ x
    simp only [cobd]
    congr 1; funext i; exact i.elim0
  | succ m ih =>
    intro Φ x
    obtain ⟨c, y, rfl⟩ := exists_cons x
    rw [cobd_cons₂, Fin.comp_cons, cobd_cons₂]
    simp only [Fin.comp_cons]
    rw [← ih (fun z => Φ (Fin.cons (f c) z)) y]

theorem cobd_cobd_eq_zero : ∀ (m : ℕ) (Φ : (Fin m → V) → M) (x : Fin (m + 2) → V), cobd (m + 1) (cobd m Φ) x = 0 := by
  intro m
  induction m with
  | zero => intro Φ x; simp [cobd]
  | succ m ih =>
    intro Φ x
    obtain ⟨c, y, rfl⟩ := exists_cons x
    rw [cobd_cons₂]
    simp only [cobd_cons₂]
    rw [cobd_sub₂, ih, sub_zero, sub_self]

theorem prismOp_smul_add_smul (π : V → V) (a b : ℤ) : ∀ (m : ℕ) (Φ Ψ : (Fin (m + 1) → V) → M) (x : Fin m → V),
    prismOp π m (fun y => a • Φ y + b • Ψ y) x = a • prismOp π m Φ x + b • prismOp π m Ψ x := by
  intro m
  induction m with
  | zero => intro Φ Ψ x; simp [prismOp]
  | succ m ih =>
    intro Φ Ψ x
    obtain ⟨c, y, rfl⟩ := exists_cons x
    rw [prismOp_cons, prismOp_cons, prismOp_cons, ih]
    simp only [smul_sub]; abel

theorem prismOp_sub (π : V → V) (m : ℕ) (Φ Ψ : (Fin (m + 1) → V) → M) (x : Fin m → V) :
    prismOp π m (fun y => Φ y - Ψ y) x = prismOp π m Φ x - prismOp π m Ψ x := by
  have := prismOp_smul_add_smul π 1 (-1) m Φ Ψ x
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at this
  exact this

theorem prismOp_comp (π f : V → V) (h : ∀ v, f (π v) = π (f v)) : ∀ (m : ℕ) (Φ : (Fin (m + 1) → V) → M)
    (x : Fin m → V), prismOp π m (fun y => Φ (f ∘ y)) x = prismOp π m Φ (f ∘ x) := by
  intro m
  induction m with
  | zero => intro Φ x; rfl
  | succ m ih =>
    intro Φ x
    obtain ⟨c, y, rfl⟩ := exists_cons x
    rw [prismOp_cons]
    simp only [Fin.comp_cons]
    rw [prismOp_cons, ← ih (fun z => Φ (Fin.cons (f c) z)) y, h]
    have hy : f ∘ π ∘ y = π ∘ f ∘ y := funext fun i => h (y i)
    rw [hy]

theorem prism (π : V → V) : ∀ (m : ℕ) (Φ : (Fin (m + 1) → V) → M) (x : Fin (m + 1) → V),
    cobd m (prismOp π m Φ) x + prismOp π (m + 1) (cobd (m + 1) Φ) x = Φ (π ∘ x) - Φ x := by
  intro m
  induction m with
  | zero =>
    intro Φ x
    obtain ⟨c, y, rfl⟩ := exists_cons x
    have hy : y = Fin.elim0 := funext fun i => i.elim0
    subst hy
    simp [cobd, prismOp, Fin.comp_cons]
  | succ m ih =>
    intro Φ x
    obtain ⟨c, y, rfl⟩ := exists_cons x
    rw [cobd_cons₂, prismOp_cons]
    simp only [prismOp_cons, cobd_cons₂]
    rw [cobd_sub₂, prismOp_sub, cobd_comp π m (fun z => Φ (Fin.cons c (Fin.cons (π c) z)))]
    rw [eq_sub_of_add_eq (ih (fun z => Φ (Fin.cons c z)) y), Fin.comp_cons]
    abel

end ArithmeticGroupCohomology.AntisymmetrizedCoboundary
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AntisymmetrizedCoboundary
variable {V M : Type} [AddCommGroup V] [AddCommGroup M]

structure Split (p π : V →+ V) (e : V →+ ℤ) (t : V) : Prop where
  idem_p : ∀ v, p (p v) = p v
  pi_p : ∀ v, π (p v) = π v
  p_pi : ∀ v, p (π v) = π v
  idem_pi : ∀ v, π (π v) = π v
  e_p : ∀ v, e (p v) = e v
  e_pi : ∀ v, e (π v) = 0
  e_t : e t = 1
  p_t : p t = t
  pi_t : π t = 0
  decomp : ∀ v, p v = π v + e v • t

def FacThru (q : V → V) {m : ℕ} (Φ : (Fin m → V) → M) : Prop := ∀ x, Φ (q ∘ x) = Φ x
def ShiftInv (P : V → Prop) {m : ℕ} (Φ : (Fin m → V) → M) : Prop := ∀ c x, P c → Φ ((· + c) ∘ x) = Φ x
def GrpLev (q : V → V) {m : ℕ} (Φ : (Fin m → V) → M) : Prop := FacThru q Φ ∧ ShiftInv (fun _ => True) Φ
def IsCoinducedLevelCochain (p π : V → V) {m : ℕ} (Φ : (Fin m → V) → M) : Prop := FacThru p Φ ∧ ShiftInv (fun c => π c = c) Φ
def ExactAt (P : (m : ℕ) → ((Fin m → V) → M) → Prop) : (n : ℕ) → ((Fin (n + 1) → V) → M) → Prop
  | 0, Φ => ∀ x, Φ x = 0
  | n + 1, Φ => ∃ E, P (n + 1) E ∧ ∀ x, cobd (n + 1) E x = Φ x
def dTrans (t : V) {m : ℕ} (Y : (Fin m → V) → M) : (Fin m → V) → M := fun x => Y ((· + t) ∘ x) - Y x
def cupWithAddHom (e : V →+ ℤ) {m : ℕ} (W : (Fin (m + 1) → V) → M) (x : Fin (m + 2) → V) : M :=
  (e (x 1) - e (x 0)) • W (Fin.tail x)

theorem shift_shift {m : ℕ} (a b : V) (x : Fin m → V) :
    (· + a) ∘ ((· + b) ∘ x) = (· + (b + a)) ∘ x := by
  funext i; simp [add_assoc]

theorem prismOp_eq_zero_of_forall_eq_zero (π : V → V) (m : ℕ) (Φ : (Fin (m + 1) → V) → M) (h : ∀ x, Φ x = 0) (x : Fin m → V) :
    prismOp π m Φ x = 0 := by
  have := prismOp_smul_add_smul π 0 0 m Φ Φ x
  simp only [zero_smul, add_zero] at this
  rw [← this]
  congr 1; funext y; simp [h]

theorem cobd_congr {m : ℕ} {Φ Ψ : (Fin m → V) → M} (h : ∀ x, Φ x = Ψ x) (x : Fin (m + 1) → V) :
    cobd m Φ x = cobd m Ψ x := by
  rw [show Φ = Ψ from funext h]

theorem facThru_cobd (q : V → V) {m : ℕ} {Φ : (Fin m → V) → M} (h : FacThru q Φ) : FacThru q (cobd m Φ) := by
  intro x; rw [← cobd_comp]; exact cobd_congr h x

theorem shiftInv_cobd (P : V → Prop) {m : ℕ} {Φ : (Fin m → V) → M} (h : ShiftInv P Φ) : ShiftInv P (cobd m Φ) := by
  intro c x hc; rw [← cobd_comp]; exact cobd_congr (fun y => h c y hc) x

theorem cobd_dTrans_comm (t : V) (m : ℕ) (Y : (Fin m → V) → M) (x : Fin (m + 1) → V) :
    cobd m (dTrans t Y) x = dTrans t (cobd m Y) x := by
  rw [show dTrans t Y = fun y => Y ((· + t) ∘ y) - Y y from rfl, cobd_sub₂, cobd_comp]; rfl

variable {p π : V →+ V} {e : V →+ ℤ} {t : V}

theorem isCoinducedLevelCochain_of_grpLev (hs : Split p π e t) {m : ℕ} {Φ : (Fin m → V) → M} (h : GrpLev π Φ) : IsCoinducedLevelCochain p π Φ := by
  refine ⟨fun x => ?_, fun c x _ => h.2 c x trivial⟩
  rw [← h.1, ← h.1 x]; congr 1; funext i; simp [hs.pi_p]

theorem isCoinducedLevelCochain_sub {m : ℕ} {Φ Ψ : (Fin m → V) → M} (h1 : IsCoinducedLevelCochain p π Φ) (h2 : IsCoinducedLevelCochain p π Ψ) :
    IsCoinducedLevelCochain p π (fun x => Φ x - Ψ x) :=
  ⟨fun x => by simp only [h1.1 x, h2.1 x], fun c x hc => by simp only [h1.2 c x hc, h2.2 c x hc]⟩

theorem isCoinducedLevelCochain_cobd {m : ℕ} {Φ : (Fin m → V) → M} (h : IsCoinducedLevelCochain p π Φ) : IsCoinducedLevelCochain p π (cobd m Φ) :=
  ⟨facThru_cobd _ h.1, shiftInv_cobd _ h.2⟩

theorem isCoinducedLevelCochain_prismOp (hs : Split p π e t) {m : ℕ} {Φ : (Fin (m + 1) → V) → M} (h : IsCoinducedLevelCochain p π Φ) :
    IsCoinducedLevelCochain p π (prismOp π m Φ) := by
  refine ⟨fun x => ?_, fun c x hc => ?_⟩
  · rw [← prismOp_comp π p (fun v => by simp [hs.p_pi, hs.pi_p])]
    congr 1; funext y; exact h.1 y
  · rw [← prismOp_comp π (· + c) (fun v => by simp [hc])]
    congr 1; funext y; exact h.2 c y hc

theorem isCoinducedLevelCochain_dTrans (hs : Split p π e t) {m : ℕ} {Φ : (Fin m → V) → M} (h : IsCoinducedLevelCochain p π Φ) : IsCoinducedLevelCochain p π (dTrans t Φ) := by
  refine ⟨fun x => ?_, fun c x hc => ?_⟩
  · simp only [dTrans]
    rw [← h.1 ((· + t) ∘ (p ∘ x)), ← h.1 x, ← h.1 ((· + t) ∘ x)]
    congr 2; funext i; simp [hs.idem_p, hs.p_t]
  · simp only [dTrans]
    rw [shift_shift, add_comm c t, ← shift_shift, h.2 c _ hc, h.2 c _ hc]

theorem grpLev_of_dTrans_eq_zero (hs : Split p π e t) {m : ℕ} {Y : (Fin m → V) → M} (h : IsCoinducedLevelCochain p π Y)
    (hd : ∀ x, dTrans t Y x = 0) : GrpLev p Y := by
  have ht : ∀ (k : ℤ) x, Y ((· + k • t) ∘ x) = Y x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp; rfl
    | succ k ih =>
      intro x
      rw [add_smul, one_smul, ← shift_shift]
      have := hd ((· + (k : ℤ) • t) ∘ x); rw [dTrans, sub_eq_zero] at this; rw [this, ih]
    | pred k ih =>
      intro x
      have := hd ((· + (-(k : ℤ) - 1) • t) ∘ x); rw [dTrans, sub_eq_zero, shift_shift] at this
      rw [← this, sub_smul, one_smul, sub_add_cancel, ih]
  refine ⟨h.1, fun c x _ => ?_⟩
  rw [← h.1, ← h.1 x]
  have : p ∘ ((· + c) ∘ x) = (· + e c • t) ∘ ((· + π c) ∘ (p ∘ x)) := by
    funext i; simp [hs.decomp c, add_assoc]
  rw [this, ht, h.2 _ _ (hs.idem_pi c)]

def intIntervalSum (f : ℤ → M) : ℤ → M
  | .ofNat n => ∑ j ∈ Finset.range n, f j
  | .negSucc n => -∑ j ∈ Finset.range (n + 1), f (Int.negSucc n + j)

theorem isum_add_one_sub_isum (f : ℤ → M) (a : ℤ) : intIntervalSum f (a + 1) - intIntervalSum f a = f a := by
  rcases a with n | n
  · have : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
    rw [this]; simp [intIntervalSum, Finset.sum_range_succ]
  · rcases n with _ | n
    · have : (Int.negSucc 0 + 1 : ℤ) = Int.ofNat 0 := rfl
      rw [this]; simp [intIntervalSum]
    · have : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      rw [this]; simp only [intIntervalSum]
      rw [Finset.sum_range_succ' _ (n + 1)]
      have h2 : ∀ j : ℕ, (Int.negSucc (n + 1) + ((j + 1 : ℕ) : ℤ)) = Int.negSucc n + j := by
        intro j; rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      simp only [h2, Nat.cast_zero, add_zero]
      abel

theorem exists_dTrans_eq (hs : Split p π e t) {m : ℕ} {E : (Fin (m + 1) → V) → M} (h : IsCoinducedLevelCochain p π E) :
    ∃ F : (Fin (m + 1) → V) → M, IsCoinducedLevelCochain p π F ∧ ∀ x, dTrans t F x = E x := by
  refine ⟨fun x => intIntervalSum (fun j => E ((· + (j - e (x 0)) • t) ∘ x)) (e (x 0)), ⟨fun x => ?_, fun c x hc => ?_⟩,
    fun x => ?_⟩
  · simp only [Function.comp_apply, hs.e_p]
    congr 1; funext j; rw [← h.1 ((· + (j - e (x 0)) • t) ∘ x)]
    congr 1; funext i; simp [hs.p_t]
  · have hec : e c = 0 := by rw [← hc, hs.e_pi]
    have h0 : e (((· + c) ∘ x) 0) = e (x 0) := by simp [hec]
    beta_reduce
    rw [h0]; congr 1; funext j; rw [shift_shift, add_comm c, ← shift_shift, h.2 c _ hc]
  · have h0 : e (((· + t) ∘ x) 0) = e (x 0) + 1 := by simp [hs.e_t]
    have hf : (fun j : ℤ => E ((· + (j - (e (x 0) + 1)) • t) ∘ ((· + t) ∘ x))) =
        fun j => E ((· + (j - e (x 0)) • t) ∘ x) := by
      funext j
      have key : t + (j - (e (x 0) + 1)) • t = (j - e (x 0)) • t := by
        rw [show j - (e (x 0) + 1) = (j - e (x 0)) - 1 by ring, sub_smul, one_smul]; abel
      rw [shift_shift, key]
    simp only [dTrans]
    rw [h0, hf, isum_add_one_sub_isum]
    congr 1; funext i; simp

theorem cobd_smul_eq_cupWithAddHom (m : ℕ) (W : (Fin (m + 1) → V) → M) (hW : ∀ x, cobd (m + 1) W x = 0) (x : Fin (m + 2) → V) :
    cobd (m + 1) (fun y => e (y 0) • W y) x = cupWithAddHom e W x := by
  obtain ⟨a, y, rfl⟩ := exists_cons x
  have h1 := hW (Fin.cons a y)
  rw [cobd_cons₂, sub_eq_zero] at h1
  rw [cobd_cons₂]
  simp only [Fin.cons_zero]
  have := cobd_smul_add_smul (e a) 0 m (fun z => W (Fin.cons a z)) (fun z => W (Fin.cons a z)) y
  simp only [zero_smul, add_zero] at this
  rw [this, ← h1, cupWithAddHom, sub_smul]
  simp

end ArithmeticGroupCohomology.AntisymmetrizedCoboundary
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AntisymmetrizedCoboundary
variable {V M : Type} [AddCommGroup V] [AddCommGroup M]
variable {p π : V →+ V} {e : V →+ ℤ} {t : V}

theorem step0 {Φ : (Fin 1 → V) → M} (h : GrpLev p Φ) (x : Fin 1 → V) : Φ (π ∘ x) = Φ x := by
  have : π ∘ x = (· + (π (x 0) - x 0)) ∘ x := by
    funext i; fin_cases i; simp
  rw [this, h.2 _ _ trivial]

theorem step (hs : Split p π e t) (n : ℕ) (Φ : (Fin (n + 2) → V) → M) (hΦ : GrpLev p Φ)
    (hc : ∀ x, cobd (n + 2) Φ x = 0) :
    ∃ W : (Fin (n + 1) → V) → M, GrpLev π W ∧ (∀ x, cobd (n + 1) W x = 0) ∧
      ∀ W' : (Fin (n + 1) → V) → M, GrpLev π W' → (∀ x, cobd (n + 1) W' x = 0) →
        ExactAt (fun _ Ψ => GrpLev π Ψ) n (fun x => W x - W' x) →
        ∃ Y, GrpLev p Y ∧ ∀ x, cobd (n + 1) Y x = Φ x - Φ (π ∘ x) - cupWithAddHom e W' x := by
  have hΦH : IsCoinducedLevelCochain p π Φ := ⟨hΦ.1, fun c x _ => hΦ.2 c x trivial⟩
  obtain ⟨Y0, hY0, cY0⟩ : ∃ Y0 : (Fin (n + 1) → V) → M, IsCoinducedLevelCochain p π Y0 ∧
      ∀ x, cobd (n + 1) Y0 x = Φ x - Φ (π ∘ x) := by
    have hk := isCoinducedLevelCochain_prismOp hs hΦH
    refine ⟨fun x => -prismOp π (n + 1) Φ x, ⟨fun x => congrArg Neg.neg (hk.1 x),
      fun c x hc => congrArg Neg.neg (hk.2 c x hc)⟩, fun x => ?_⟩
    have h1 := prism π (n + 1) Φ x
    rw [prismOp_eq_zero_of_forall_eq_zero π _ _ hc, add_zero] at h1
    rw [cobd_neg, h1, neg_sub]
  have hZ : IsCoinducedLevelCochain p π (dTrans t Y0) := isCoinducedLevelCochain_dTrans hs hY0
  have cZ : ∀ x, cobd (n + 1) (dTrans t Y0) x = 0 := by
    intro x
    rw [cobd_dTrans_comm]; simp only [dTrans, cY0]
    have : π ∘ ((· + t) ∘ x) = π ∘ x := by funext i; simp [hs.pi_t]
    rw [this, hΦ.2 t x trivial, sub_self]
  have hW : GrpLev π (fun x => dTrans t Y0 (π ∘ x)) := by
    refine ⟨fun x => ?_, fun c x _ => ?_⟩
    · have : π ∘ (π ∘ x) = π ∘ x := by funext i; simp [hs.idem_pi]
      simp only [this]
    · have : π ∘ ((· + c) ∘ x) = (· + π c) ∘ (π ∘ x) := by funext i; simp
      simp only [this]; exact hZ.2 _ _ (hs.idem_pi c)
  have cW : ∀ x, cobd (n + 1) (fun x => dTrans t Y0 (π ∘ x)) x = 0 := by
    intro x; rw [cobd_comp, cZ]
  have ZW : ∀ x, cobd n (prismOp π n (dTrans t Y0)) x = dTrans t Y0 (π ∘ x) - dTrans t Y0 x := by
    intro x
    have h1 := prism π n (dTrans t Y0) x
    rwa [prismOp_eq_zero_of_forall_eq_zero π _ _ cZ, add_zero] at h1
  refine ⟨_, hW, cW, fun W' hW' cW' hex => ?_⟩
  obtain ⟨Y1, hY1, cY1, dY1⟩ : ∃ Y1 : (Fin (n + 1) → V) → M, IsCoinducedLevelCochain p π Y1 ∧
      (∀ x, cobd (n + 1) Y1 x = Φ x - Φ (π ∘ x)) ∧ ∀ x, dTrans t Y1 x = W' x := by
    cases n with
    | zero =>
      refine ⟨Y0, hY0, cY0, fun x => ?_⟩
      have h1 := ZW x
      have h2 := hex x
      simp only [cobd, prismOp] at h1
      exact (sub_eq_zero.mp h1.symm).symm.trans (sub_eq_zero.mp h2)
    | succ n =>
      obtain ⟨E', hE', cE'⟩ := hex
      obtain ⟨F, hF, dF⟩ := exists_dTrans_eq hs (E := fun y => E' y - prismOp π (n + 1) (dTrans t Y0) y)
        (isCoinducedLevelCochain_sub (isCoinducedLevelCochain_of_grpLev hs hE') (isCoinducedLevelCochain_prismOp hs hZ))
      refine ⟨fun x => Y0 x - cobd (n + 1) F x, isCoinducedLevelCochain_sub hY0 (isCoinducedLevelCochain_cobd hF), fun x => ?_, fun x => ?_⟩
      · rw [cobd_sub₂, cobd_cobd_eq_zero, sub_zero, cY0]
      · have e1 : dTrans t (fun x => Y0 x - cobd (n + 1) F x) x = dTrans t Y0 x - dTrans t (cobd (n + 1) F) x := by
          simp only [dTrans]; abel
        rw [e1, ← cobd_dTrans_comm, cobd_congr dF, cobd_sub₂, cE', ZW]; beta_reduce; abel
  have hX : IsCoinducedLevelCochain p π (fun x : Fin (n + 1) → V => e (x 0) • W' x) := by
    refine ⟨fun x => ?_, fun c x hc => ?_⟩
    · simp only [Function.comp_apply, hs.e_p, (isCoinducedLevelCochain_of_grpLev hs hW').1 x]
    · have hec : e c = 0 := by rw [← hc, hs.e_pi]
      simp only [Function.comp_apply, map_add, hec, add_zero, hW'.2 c x trivial]
  refine ⟨fun x => Y1 x - e (x 0) • W' x, grpLev_of_dTrans_eq_zero hs (isCoinducedLevelCochain_sub hY1 hX) (fun x => ?_), fun x => ?_⟩
  · have h1 := dY1 x
    simp only [dTrans] at h1 ⊢
    rw [hW'.2 t x trivial]
    simp only [Function.comp_apply, map_add, hs.e_t, add_smul, one_smul]
    rw [show Y1 ((· + t) ∘ x) = W' x + Y1 x by rw [← h1]; abel]
    abel
  · rw [cobd_sub₂, cY1, cobd_smul_eq_cupWithAddHom n W' cW' x]

end ArithmeticGroupCohomology.AntisymmetrizedCoboundary
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AntisymmetrizedCoboundary
variable {M : Type} [AddCommGroup M] {r : ℕ}

def projAbove (r k : ℕ) : (Fin r → ℤ) →+ (Fin r → ℤ) where
  toFun v j := if k ≤ (j : ℕ) then v j else 0
  map_zero' := by funext j; simp
  map_add' a b := by funext j; simp only [Pi.add_apply]; split_ifs <;> simp

theorem projAbove_apply (k : ℕ) (v : Fin r → ℤ) (j : Fin r) : projAbove r k v j = if k ≤ (j : ℕ) then v j else 0 := rfl

theorem split_projAbove (k : ℕ) (hk : k < r) :
    Split (projAbove r k) (projAbove r (k + 1)) (Pi.evalAddMonoidHom (fun _ => ℤ) ⟨k, hk⟩) (Pi.single ⟨k, hk⟩ 1) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, ?_, ?_, ?_, fun v => ?_⟩ <;>
    (try funext j) <;> simp only [projAbove_apply, Pi.evalAddMonoidHom_apply, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, Fin.ext_iff, smul_eq_mul] <;> (try split_ifs) <;> (try simp_all) <;> (try omega) <;>
    (try (congr 1; exact Fin.ext (by simp_all)))

def StandardCocycle {n : ℕ} (m : (Fin n → Fin r) → M) (x : Fin (n + 1) → (Fin r → ℤ)) : M :=
  ∑ I, (∏ j, (x j.succ - x (Fin.castSucc j)) (I j)) • m I

def Good (k : ℕ) {n : ℕ} (m : (Fin n → Fin r) → M) : Prop :=
  ∀ I, m I ≠ 0 → StrictMono I ∧ ∀ j, k ≤ (I j : ℕ)

theorem Std_add {n : ℕ} (m m' : (Fin n → Fin r) → M) (x : Fin (n + 1) → (Fin r → ℤ)) :
    StandardCocycle (m + m') x = StandardCocycle m x + StandardCocycle m' x := by
  simp [StandardCocycle, smul_add, Finset.sum_add_distrib]

theorem Std_Gl (k : ℕ) {n : ℕ} {m : (Fin n → Fin r) → M} (hm : Good k m) : GrpLev (projAbove r k) (StandardCocycle m) := by
  refine ⟨fun x => ?_, fun c x _ => ?_⟩
  · refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : m I = 0
    · simp [h]
    · congr 1; refine Finset.prod_congr rfl fun j _ => ?_
      simp [projAbove_apply, (hm I h).2 j]
  · simp [StandardCocycle]

theorem cobd_const (c : M) : ∀ (m : ℕ) (x : Fin (m + 1) → (Fin r → ℤ)),
    cobd m (fun _ => c) x = if Even m then c else 0 := by
  intro m
  induction m with
  | zero => intro x; simp [cobd]
  | succ m ih =>
    intro x
    obtain ⟨a, y, rfl⟩ := exists_cons x
    rw [cobd_cons₂, ih]
    by_cases h : Even m
    · simp [h, Nat.even_add_one]
    · simp [h, Nat.even_add_one]

def StandardCocycleAtLevel (M : Type) [AddCommGroup M] (r k : ℕ) : Prop :=
  ∀ (n : ℕ) (Φ : (Fin (n + 1) → (Fin r → ℤ)) → M), GrpLev (projAbove r k) Φ → (∀ x, cobd (n + 1) Φ x = 0) →
    ∃ m : (Fin n → Fin r) → M, Good k m ∧ ExactAt (fun _ Ψ => GrpLev (projAbove r k) Ψ) n (fun x => Φ x - StandardCocycle m x)

theorem lev_top : StandardCocycleAtLevel M r r := by
  intro n Φ hΦ hc
  have hconst : ∀ x, Φ x = Φ (fun _ => 0) := by
    intro x; rw [← hΦ.1 x]; congr 1; funext i j; simp [projAbove_apply, j.2.not_ge]
  cases n with
  | zero =>
    refine ⟨fun _ => Φ (fun _ => 0), fun I _ => ⟨fun a => a.elim0, fun j => j.elim0⟩, fun x => ?_⟩
    simp [StandardCocycle, hconst x]
  | succ n =>
    refine ⟨0, fun I h => absurd rfl h, ?_⟩
    have h2 := hc (fun _ => 0)
    rw [cobd_congr hconst, cobd_const] at h2
    by_cases he : Even (n + 1)
    · refine ⟨fun _ => Φ (fun _ => 0), ⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun x => ?_⟩
      show _ = Φ x - StandardCocycle 0 x
      rw [cobd_const, if_pos he, hconst x]; simp [StandardCocycle]
    · have h0 : Φ (fun _ => 0) = 0 := by
        rw [if_pos (by rcases Nat.not_even_iff_odd.1 he with ⟨a, ha⟩; exact ⟨a + 1, by omega⟩)] at h2
        exact h2
      refine ⟨fun _ => 0, ⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun x => ?_⟩
      show _ = Φ x - StandardCocycle 0 x
      rw [cobd_zero, hconst x, h0]; simp [StandardCocycle]

theorem ex_cocycle {P : (m : ℕ) → ((Fin m → (Fin r → ℤ)) → M) → Prop} {n : ℕ}
    {W W' : (Fin (n + 1) → (Fin r → ℤ)) → M} (hW : ∀ x, cobd (n + 1) W x = 0)
    (h : ExactAt P n (fun x => W x - W' x)) (x : Fin (n + 2) → (Fin r → ℤ)) : cobd (n + 1) W' x = 0 := by
  cases n with
  | zero =>
    rw [← hW x]; exact cobd_congr (fun y => (sub_eq_zero.1 (h y)).symm) x
  | succ n =>
    obtain ⟨E, -, hE⟩ := h
    have : ∀ y, W' y = W y - cobd (n + 1) E y := fun y => by rw [hE]; beta_reduce; abel
    rw [cobd_congr this, cobd_sub₂, hW, cobd_cobd_eq_zero, sub_zero]

theorem Gl_mono {k : ℕ} {m : ℕ} {Ψ : (Fin m → (Fin r → ℤ)) → M} (h : GrpLev (projAbove r (k + 1)) Ψ) :
    GrpLev (projAbove r k) Ψ := by
  refine ⟨fun x => ?_, h.2⟩
  rw [← h.1, ← h.1 x]; congr 1; funext i j; simp only [Function.comp_apply, projAbove_apply]
  split_ifs <;> first | rfl | omega

theorem Good_mono {k n : ℕ} {m : (Fin n → Fin r) → M} (h : Good (k + 1) m) : Good k m :=
  fun I hI => ⟨(h I hI).1, fun j => by have := (h I hI).2 j; omega⟩

end ArithmeticGroupCohomology.AntisymmetrizedCoboundary
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AntisymmetrizedCoboundary
variable {M : Type} [AddCommGroup M] {r : ℕ}

theorem cupWithAddHom_standardCocycle (k : ℕ) (hk : k < r) {n : ℕ} (m : (Fin n → Fin r) → M) (x : Fin (n + 2) → (Fin r → ℤ)) :
    cupWithAddHom (Pi.evalAddMonoidHom (fun _ => ℤ) ⟨k, hk⟩) (StandardCocycle m) x =
      StandardCocycle (fun I : Fin (n + 1) → Fin r => if I 0 = ⟨k, hk⟩ then m (Fin.tail I) else 0) x := by
  simp only [cupWithAddHom, StandardCocycle]
  rw [← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ, Fin.cons_succ,
    smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.smul_sum, mul_smul, Pi.evalAddMonoidHom_apply, Fin.tail, Fin.succ_zero_eq_one,
    Fin.castSucc_zero, Pi.sub_apply, Fin.succ_castSucc]

theorem Gl_add {q : (Fin r → ℤ) → (Fin r → ℤ)} {m : ℕ} {Φ Ψ : (Fin m → (Fin r → ℤ)) → M} (h1 : GrpLev q Φ)
    (h2 : GrpLev q Ψ) : GrpLev q (fun x => Φ x + Ψ x) :=
  ⟨fun x => by simp only [h1.1 x, h2.1 x], fun c x hc => by simp only [h1.2 c x hc, h2.2 c x hc]⟩

theorem lev_step (k : ℕ) (hk : k < r) (h : StandardCocycleAtLevel M r (k + 1)) : StandardCocycleAtLevel M r k := by
  intro n Φ hΦ hc
  have hs := split_projAbove (r := r) k hk
  have hΦπ : GrpLev (projAbove r (k + 1)) (fun x => Φ (projAbove r (k + 1) ∘ x)) := by
    refine ⟨fun x => ?_, fun c x _ => ?_⟩
    · have : ⇑(projAbove r (k + 1)) ∘ (⇑(projAbove r (k + 1)) ∘ x) = ⇑(projAbove r (k + 1)) ∘ x := funext fun i => hs.idem_pi (x i)
      simp only [this]
    · have : ⇑(projAbove r (k + 1)) ∘ ((· + c) ∘ x) = (· + projAbove r (k + 1) c) ∘ (⇑(projAbove r (k + 1)) ∘ x) := by
        funext i; simp
      simp only [this]; exact hΦ.2 _ _ trivial
  have cΦπ : ∀ x, cobd (n + 1) (fun x => Φ (projAbove r (k + 1) ∘ x)) x = 0 := fun x => by rw [cobd_comp, hc]
  obtain ⟨m2, g2, e2⟩ := h n _ hΦπ cΦπ
  cases n with
  | zero =>
    refine ⟨m2, Good_mono g2, fun x => ?_⟩
    have := e2 x
    beta_reduce at this ⊢
    rwa [step0 (π := projAbove r (k + 1)) hΦ x] at this
  | succ n =>
    obtain ⟨W, hW, cW, hst⟩ := step hs n Φ hΦ hc
    obtain ⟨m1, g1, e1⟩ := h n W hW cW
    obtain ⟨Y, hY, cY⟩ := hst (StandardCocycle m1) (Std_Gl _ g1) (ex_cocycle cW e1) e1
    obtain ⟨Ψ, hΨ, cΨ⟩ := e2
    refine ⟨m2 + fun I => if I 0 = ⟨k, hk⟩ then m1 (Fin.tail I) else 0, fun I hI => ?_,
      fun x => Y x + Ψ x, Gl_add hY (Gl_mono hΨ), fun x => ?_⟩
    · by_cases h2 : m2 I = 0
      · simp only [Pi.add_apply, h2, zero_add, ne_eq, ite_eq_right_iff, Classical.not_imp] at hI
        obtain ⟨hI0, hne⟩ := hI
        have ht := g1 (Fin.tail I) hne
        refine ⟨fun a b hab => ?_, fun j => ?_⟩
        · induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ b =>
              have := ht.2 b
              rw [Fin.lt_def, hI0]; simp only [Fin.tail] at this; simp only; omega
          | succ a =>
            induction b using Fin.cases with
            | zero => exact absurd hab (Fin.not_lt_zero _)
            | succ b => exact ht.1 (Fin.succ_lt_succ_iff.1 hab)
        · induction j using Fin.cases with
          | zero => rw [hI0]
          | succ j => have := ht.2 j; simp only [Fin.tail] at this; omega
      · exact Good_mono g2 I h2
    · rw [cobd_add₂, cY, cΨ]; beta_reduce; rw [Std_add, cupWithAddHom_standardCocycle]; abel

theorem lev_zero : StandardCocycleAtLevel M r 0 := by
  have : ∀ d, d ≤ r → StandardCocycleAtLevel M r (r - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using lev_top
    | succ d ih =>
      intro hd
      have hk : r - (d + 1) < r := by omega
      have e : r - (d + 1) + 1 = r - d := by omega
      have ih' := ih (by omega)
      rw [← e] at ih'
      exact lev_step _ hk ih'
  simpa using this r le_rfl

end ArithmeticGroupCohomology.AntisymmetrizedCoboundary
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AntisymmetrizedCoboundary
open Equiv
variable {M : Type} [AddCommGroup M] {r b : ℕ}

def standardCochain (m : (Fin b → Fin r) → M) (g : Fin b → Multiplicative (Fin r → ℤ)) : M :=
  ∑ I, (∏ j, (Multiplicative.toAdd (g j)) (I j)) • m I

def standardAlternatingMap (m : (Fin b → Fin r) → M) : (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M :=
  ∑ I, (LinearMap.toSpanSingleton ℤ M (m I)).compAlternatingMap
    ((Matrix.detRowAlternating (R := ℤ) (n := Fin b)).compLinearMap (LinearMap.funLeft ℤ ℤ I))

theorem alt_sum_apply {A : Type} (s : Finset A) (f : A → (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M)
    (v : Fin b → (Fin r → ℤ)) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem alt_standardCochain (m : (Fin b → Fin r) → M) (v : Fin b → (Fin r → ℤ)) :
    antisymmetrize (standardCochain m) (fun i => Multiplicative.ofAdd (v i)) = standardAlternatingMap m v := by
  rw [standardAlternatingMap, alt_sum_apply]
  simp only [antisymmetrize, standardCochain, LinearMap.compAlternatingMap_apply,
    AlternatingMap.compLinearMap_apply, LinearMap.toSpanSingleton_apply, Function.comp_apply,
    toAdd_ofAdd, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have : (Matrix.detRowAlternating (R := ℤ) (n := Fin b)) (fun j => LinearMap.funLeft ℤ ℤ I (v j)) =
      ∑ σ : Perm (Fin b), (Perm.sign σ : ℤ) * ∏ j, v (σ j) (I j) := by
    exact Matrix.det_apply' _
  rw [this, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul]

theorem alt_standardCochain_single (m : (Fin b → Fin r) → M) (gm : Good 0 m) (J : Fin b → Fin r) (hJ : StrictMono J) :
    antisymmetrize (standardCochain m) (fun i => Multiplicative.ofAdd (Pi.single (J i) 1 : Fin r → ℤ)) = m J := by
  have h1 : ∀ σ : Perm (Fin b), standardCochain m ((fun i => Multiplicative.ofAdd (Pi.single (J i) 1 : Fin r → ℤ)) ∘ σ) =
      m (J ∘ σ) := by
    intro σ
    simp only [standardCochain, Function.comp_apply, toAdd_ofAdd, Pi.single_apply]
    rw [Finset.sum_eq_single (J ∘ σ)]
    · simp
    · intro I _ hI
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hI
      simp only [Function.comp_apply] at hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_smul]
    · simp
  simp only [antisymmetrize, h1]
  rw [Finset.sum_eq_single (1 : Perm (Fin b))]
  · simp
  · intro σ _ hσ
    have : m (J ∘ σ) = 0 := by
      by_contra hne
      have hs := (gm _ hne).1
      have hr : Set.range (J ∘ σ) = Set.range J := by rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]
      have := (hs.range_inj hJ).1 hr
      apply hσ
      ext i
      exact congrArg _ (hJ.injective (congrFun this i))
    simp [this]
  · simp

theorem cobd_eq_sum_succAbove {V : Type} : ∀ (m : ℕ) (Φ : (Fin m → V) → M) (x : Fin (m + 1) → V),
    cobd m Φ x = ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i : ℕ)) • Φ (x ∘ i.succAbove) := by
  intro m
  induction m with
  | zero =>
    intro Φ x
    simp only [cobd, Finset.univ_unique, Finset.sum_singleton]
    simp
    congr 1; funext i; exact i.elim0
  | succ m ih =>
    intro Φ x
    obtain ⟨a, y, rfl⟩ := exists_cons x
    rw [cobd_cons₂, ih, Fin.sum_univ_succ (n := m + 1)]
    have h0 : (Fin.cons a y : Fin (m + 2) → V) ∘ (0 : Fin (m + 2)).succAbove = y := by
      funext k; simp
    have hs : ∀ i : Fin (m + 1), (Fin.cons a y : Fin (m + 2) → V) ∘ i.succ.succAbove =
        Fin.cons a (y ∘ i.succAbove) := by
      intro i; funext k
      refine Fin.cases ?_ (fun k' => ?_) k
      · simp
      · simp [Fin.succ_succAbove_succ]
    simp only [h0, hs, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
      Finset.sum_neg_distrib, sub_eq_add_neg]

end ArithmeticGroupCohomology.AntisymmetrizedCoboundary
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.AntisymmetrizedCoboundary
open Multiplicative
variable {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] {r b : ℕ}

def toHomogeneousCochain (z : (Fin b → Multiplicative (Fin r → ℤ)) → M) (x : Fin (b + 1) → (Fin r → ℤ)) : M :=
  z fun j => ofAdd (x j.succ - x (Fin.castSucc j))

def vert (g : Fin b → Multiplicative (Fin r → ℤ)) (i : Fin (b + 1)) : Fin r → ℤ :=
  toAdd (Fin.partialProd g i)

def toInhomogeneousCochain (Ψ : (Fin (b + 1) → (Fin r → ℤ)) → M) (g : Fin b → Multiplicative (Fin r → ℤ)) : M := Ψ (vert g)

theorem vert_diff (g : Fin b → Multiplicative (Fin r → ℤ)) (j : Fin b) :
    vert g j.succ - vert g (Fin.castSucc j) = toAdd (g j) := by
  simp [vert, Fin.partialProd_succ]

theorem inv_hom (z : (Fin b → Multiplicative (Fin r → ℤ)) → M) : toInhomogeneousCochain (toHomogeneousCochain z) = z := by
  funext g
  simp only [toInhomogeneousCochain, toHomogeneousCochain, vert_diff, ofAdd_toAdd]

theorem hom_Inv (z : (Fin b → Multiplicative (Fin r → ℤ)) → M) : ShiftInv (fun _ => True) (toHomogeneousCochain z) := by
  intro c x _
  simp [toHomogeneousCochain]

theorem vert_hom (x : Fin (b + 1) → (Fin r → ℤ)) (i : Fin (b + 1)) :
    vert (fun j => ofAdd (x j.succ - x (Fin.castSucc j))) i = x i - x 0 := by
  induction i using Fin.induction with
  | zero => simp [vert]
  | succ i ih =>
    have := vert_diff (fun j => ofAdd (x j.succ - x (Fin.castSucc j))) i
    rw [sub_eq_iff_eq_add, ih] at this
    rw [this]; simp

theorem hom_inv {Ψ : (Fin (b + 1) → (Fin r → ℤ)) → M} (h : ShiftInv (fun _ => True) Ψ) : toHomogeneousCochain (toInhomogeneousCochain Ψ) = Ψ := by
  funext x
  have : vert (fun j => ofAdd (x j.succ - x (Fin.castSucc j))) = (· + -x 0) ∘ x := by
    funext i; rw [vert_hom]; simp [sub_eq_add_neg]
  simp only [toHomogeneousCochain, toInhomogeneousCochain, this]
  exact h _ _ trivial

theorem d_inv {Ψ : (Fin (b + 1) → (Fin r → ℤ)) → M} (h : ShiftInv (fun _ => True) Ψ)
    (g : Fin (b + 1) → Multiplicative (Fin r → ℤ)) :
    (inhomogeneousCochains.d (Rep.trivial Λ _ M) b).hom (toInhomogeneousCochain Ψ) g = toInhomogeneousCochain (cobd (b + 1) Ψ) g := by
  rw [d_triv]
  simp only [toInhomogeneousCochain]
  rw [cobd_eq_sum_succAbove, Fin.sum_univ_succ (n := b + 1)]
  have h0 : vert g ∘ (0 : Fin (b + 2)).succAbove = (· + toAdd (g 0)) ∘ vert fun i => g i.succ := by
    funext i
    simp only [Function.comp_apply, Fin.succAbove_zero, vert, Fin.partialProd_succ']
    simp [add_comm, Fin.tail_def]
  have hs : ∀ j : Fin (b + 1), vert g ∘ j.succ.succAbove = vert (Fin.contractNth j (· * ·) g) := by
    intro j; funext i
    simp only [vert, Fin.partialProd_contractNth, Function.comp_apply]
  simp only [h0, hs, h _ _ trivial, Fin.val_zero, pow_zero, one_smul, Fin.val_succ]

theorem cobd_toHomogeneousCochain_eq_zero (z : (Fin b → Multiplicative (Fin r → ℤ)) → M)
    (hz : (inhomogeneousCochains.d (Rep.trivial Λ _ M) b).hom z = 0) (x : Fin (b + 2) → (Fin r → ℤ)) :
    cobd (b + 1) (toHomogeneousCochain z) x = 0 := by
  have hI := shiftInv_cobd _ (hom_Inv z)
  rw [← hom_inv hI]
  have : toInhomogeneousCochain (cobd (b + 1) (toHomogeneousCochain z)) = 0 := by
    funext g
    rw [← d_inv (Λ := Λ) (hom_Inv z), inv_hom, hz]
  rw [this]; rfl

theorem Std_vert (m : (Fin b → Fin r) → M) (g : Fin b → Multiplicative (Fin r → ℤ)) :
    StandardCocycle m (vert g) = standardCochain m g := by
  simp only [StandardCocycle, standardCochain, vert_diff]

theorem norm_form (z : (Fin b → Multiplicative (Fin r → ℤ)) → M) (hz : IsCoc (Rep.trivial Λ _ M) b z) :
    ∃ m : (Fin b → Fin r) → M, Good 0 m ∧ IsCob (Rep.trivial Λ _ M) b (fun g => z g - standardCochain m g) := by
  have hG : GrpLev (projAbove r 0) (toHomogeneousCochain z) := by
    refine ⟨fun x => ?_, hom_Inv z⟩
    have : ⇑(projAbove r 0) ∘ x = x := by funext i j; simp [projAbove_apply]
    rw [this]
  obtain ⟨m, gm, hex⟩ := lev_zero b (toHomogeneousCochain z) hG (cobd_toHomogeneousCochain_eq_zero (Λ := Λ) z hz)
  refine ⟨m, gm, ?_⟩
  have hzg : ∀ g, toHomogeneousCochain z (vert g) = z g := fun g => congrFun (inv_hom z) g
  cases b with
  | zero =>
    funext g
    have := hex (vert g)
    beta_reduce at this
    rw [hzg, Std_vert] at this
    exact this
  | succ n =>
    obtain ⟨E, hE, cE⟩ := hex
    refine ⟨toInhomogeneousCochain E, ?_⟩
    funext g
    rw [d_inv hE.2]
    simp only [toInhomogeneousCochain]
    rw [cE (vert g)]
    beta_reduce
    rw [hzg, Std_vert]

end ArithmeticGroupCohomology.AntisymmetrizedCoboundary
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open AntisymmetrizedCoboundary

theorem AntisymmetrizedCoboundary.antisymmetrize_sub {M G : Type} [AddCommGroup M] [CommGroup G] {b : ℕ} (f f' : (Fin b → G) → M)
    (g : Fin b → G) : antisymmetrize (fun y => f y - f' y) g = antisymmetrize f g - antisymmetrize f' g := by
  simp [antisymmetrize, smul_sub, Finset.sum_sub_distrib]

theorem AntisymmetrizedCoboundary.antisymmetrize_eq_zero_of_isCob {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] {r b : ℕ}
    (f : (Fin b → Multiplicative (Fin r → ℤ)) → M) (h : IsCob (Rep.trivial Λ _ M) b f)
    (g : Fin b → Multiplicative (Fin r → ℤ)) : antisymmetrize f g = 0 := by
  cases b with
  | zero =>
    have h' : f = 0 := h
    simp [antisymmetrize, h']
  | succ n =>
    obtain ⟨ψ, rfl⟩ := h
    exact antisymmetrize_d_eq_zero n ψ g

theorem zrAlt : FreeAbelianAlternatingCohomology := by
  intro Λ M _ _ _ r b z hz
  obtain ⟨m, gm, hcob⟩ := norm_form z hz
  have hA : ∀ g, antisymmetrize z g = antisymmetrize (standardCochain m) g := fun g => by
    have := AntisymmetrizedCoboundary.antisymmetrize_eq_zero_of_isCob _ hcob g
    rw [AntisymmetrizedCoboundary.antisymmetrize_sub, sub_eq_zero] at this
    exact this
  refine ⟨⟨standardAlternatingMap m, fun v => ?_⟩, ⟨fun h v => ?_, fun h => ?_⟩⟩
  · rw [← alt_standardCochain, ← hA]; rfl
  · exact AntisymmetrizedCoboundary.antisymmetrize_eq_zero_of_isCob z h _
  · have hm : m = 0 := by
      funext I
      by_contra hne
      apply hne
      have h1 := h (fun i => Pi.single (I i) 1)
      have h2 : antisymmetrize z (fun i => Multiplicative.ofAdd (Pi.single (I i) 1 : Fin r → ℤ)) = 0 := h1
      rw [hA, alt_standardCochain_single m gm I (gm I hne).1] at h2
      exact h2
    have : (fun g => z g - standardCochain m g) = z := by
      funext g; simp [standardCochain, hm]
    rwa [this] at hcob

end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LerayHirschCup
variable {Γ : Type} [Group Γ]

theorem hp_zero {n : ℕ} (γ : Fin n → Γ) : headProd γ 0 = 1 := by simp [headProd]

theorem hp_succ {n : ℕ} (γ : Fin n → Γ) (j : ℕ) (hj : j < n) :
    headProd γ (j + 1) = headProd γ j * γ ⟨j, hj⟩ := by
  unfold headProd
  rw [List.prod_take_succ _ _ (by simpa using hj)]
  simp

theorem hp_cons {n : ℕ} (γ : Fin (n + 1) → Γ) (j : ℕ) :
    headProd γ (j + 1) = γ 0 * headProd (Fin.tail γ) j := by
  unfold headProd
  rw [List.ofFn_succ, List.take_succ_cons, List.prod_cons]
  rfl

theorem hp_congr {n m : ℕ} (γ : Fin n → Γ) (δ : Fin m → Γ) (j : ℕ) (hn : j ≤ n) (hm : j ≤ m)
    (h : ∀ i (h1 : i < n) (h2 : i < m), i < j → γ ⟨i, h1⟩ = δ ⟨i, h2⟩) : headProd γ j = headProd δ j := by
  induction j with
  | zero => simp [hp_zero]
  | succ j ih =>
    rw [hp_succ γ j (by omega), hp_succ δ j (by omega), ih (by omega) (by omega)
      (fun i h1 h2 hi => h i h1 h2 (by omega)), h j _ _ (by omega)]

theorem contractNth_mul_of_lt {n : ℕ} (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) (k : Fin n) (hk : k.val < j.val) :
    Fin.contractNth j (· * ·) γ k = γ ⟨k, by omega⟩ := by
  simp [Fin.contractNth, hk]; rfl

theorem contractNth_mul_of_eq {n : ℕ} (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) (k : Fin n) (hk : k.val = j.val) :
    Fin.contractNth j (· * ·) γ k = γ ⟨k, by omega⟩ * γ ⟨k + 1, by omega⟩ := by
  simp only [Fin.contractNth, hk, lt_self_iff_false, if_false, if_true]
  congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [hk]

theorem contractNth_mul_of_gt {n : ℕ} (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) (k : Fin n) (hk : j.val < k.val) :
    Fin.contractNth j (· * ·) γ k = γ ⟨k + 1, by omega⟩ := by
  simp [Fin.contractNth, show ¬ k.val < j.val by omega, show k.val ≠ j.val by omega]; rfl

theorem headProd_contractNth_of_lt {n : ℕ} (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) (b : ℕ) (hj : j.val < b) (hb : b ≤ n) :
    headProd (Fin.contractNth j (· * ·) γ) b = headProd γ (b + 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge j.val b with h | h
    · rw [hp_succ _ b (by omega), ih h (by omega), hp_succ γ (b + 1) (by omega), contractNth_mul_of_gt γ j ⟨b, by omega⟩ h]
    · have hjb : j.val = b := by omega
      rw [hp_succ _ b (by omega), hp_succ γ (b + 1) (by omega), hp_succ γ b (by omega),
        contractNth_mul_of_eq γ j ⟨b, by omega⟩ hjb.symm, mul_assoc]
      congr 1
      exact hp_congr _ _ b (by omega) (by omega) fun i h1 h2 hi => contractNth_mul_of_lt γ j ⟨i, h1⟩ (by simp; omega)

theorem headProd_contractNth_of_le {n : ℕ} (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) (b : ℕ) (hj : b ≤ j.val) (hb : b ≤ n) :
    headProd (Fin.contractNth j (· * ·) γ) b = headProd γ b :=
  hp_congr _ _ b hb (by omega) fun i h1 h2 hi => contractNth_mul_of_lt γ j ⟨i, h1⟩ (by simp; omega)


variable {Λ : Type} [CommRing Λ]

def dG {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (f : (Fin n → G) → A) (g : Fin (n + 1) → G) : A :=
  ρ (g 0) (f fun i => g i.succ) + ∑ j : Fin (n + 1), (-1 : Λ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)

theorem d_eq {G : Type} [Group G] (A : Rep Λ G) (n : ℕ) (f : (Fin n → G) → A.V) :
    (inhomogeneousCochains.d A n).hom f = dG A.ρ n f := rfl

variable {Q W M : Type} [Group Q] [AddCommGroup W] [Module Λ W] [AddCommGroup M] [Module Λ M]
  (π : Γ →* Q) (ρW : Representation Λ Q W) (ρM : Representation Λ Q M)

def cupHomCochain {b q : ℕ} (ω : (Fin b → Γ) → W) (u : (Fin q → Q) → (W →ₗ[Λ] M)) (γ : Fin (b + q) → Γ) : M :=
  ρM (π (headProd γ b)) (u (fun i => π (γ (Fin.natAdd b i))) (ρW (π (headProd γ b))⁻¹ (ω fun j => γ (Fin.castAdd q j))))

theorem fin_congr {n : ℕ} {α : Type} (γ : Fin n → α) {x y : Fin n} (h : x.val = y.val) : γ x = γ y :=
  congrArg γ (Fin.ext h)

theorem contractNth_restrict_front {n b : ℕ} (γ : Fin (n + 1) → Γ) (hb : b + 1 ≤ n + 1) (i : Fin (b + 1)) (j : Fin (n + 1))
    (hij : i.val = j.val) (k : Fin b) (hk : k.val < n) :
    Fin.contractNth i (· * ·) (fun l : Fin (b + 1) => γ ⟨l, by omega⟩) k = Fin.contractNth j (· * ·) γ ⟨k, hk⟩ := by
  rcases lt_trichotomy k.val i.val with h | h | h
  · rw [contractNth_mul_of_lt _ _ _ h, contractNth_mul_of_lt _ _ _ (by simp; omega)]
  · rw [contractNth_mul_of_eq _ _ _ h, contractNth_mul_of_eq _ _ _ (by simp; omega)]
  · rw [contractNth_mul_of_gt _ _ _ h, contractNth_mul_of_gt _ _ _ (by simp; omega)]

theorem map_contractNth_mul {n : ℕ} (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) (k : Fin n) :
    π (Fin.contractNth j (· * ·) γ k) = Fin.contractNth j (· * ·) (fun i => π (γ i)) k := by
  rcases lt_trichotomy k.val j.val with h | h | h
  · rw [contractNth_mul_of_lt _ _ _ h, contractNth_mul_of_lt _ _ _ h]
  · rw [contractNth_mul_of_eq _ _ _ h, contractNth_mul_of_eq _ _ _ h, map_mul]
  · rw [contractNth_mul_of_gt _ _ _ h, contractNth_mul_of_gt _ _ _ h]

theorem rho_mul_apply {G V : Type} [Group G] [AddCommGroup V] [Module Λ V] (ρ : Representation Λ G V) (x y : G) (v : V) :
    ρ x (ρ y v) = ρ (x * y) v := by rw [map_mul, Module.End.mul_apply]

theorem cup_d {b q : ℕ} (ω : (Fin b → Γ) → W) (hω : ∀ g, dG (ρW.comp π) b ω g = 0)
    (u : (Fin q → Q) → (W →ₗ[Λ] M)) (γ : Fin (b + q + 1) → Γ) :
    dG (ρM.comp π) (b + q) (cupHomCochain π ρW ρM ω u) γ =
      (-1 : Λ) ^ b • cupHomCochain (q := q + 1) π ρW ρM ω (dG (Representation.linHom ρW ρM) q u) γ := by
  have hsplit : ∀ F : Fin (b + q + 1) → M, ∑ j, F j =
      ∑ i : Fin b, F (Fin.castAdd (q + 1) i) + ∑ k : Fin (q + 1), F (Fin.natAdd b k) :=
    fun F => Fin.sum_univ_add (a := b) (b := q + 1) F
  set h := π (headProd γ b) with hh
  set H := π (headProd γ (b + 1)) with hH
  have hH' : H = h * π (γ ⟨b, by omega⟩) := by rw [hH, hh, hp_succ γ b (by omega), map_mul]
  set ua : W →ₗ[Λ] M := u (fun i : Fin q => π (γ ⟨b + 1 + i, by omega⟩)) with hua
  set Ψ : W →ₗ[Λ] M := ρM H ∘ₗ ua ∘ₗ ρW H⁻¹ with hΨ
  set γ' : Fin (b + 1) → Γ := fun i => γ ⟨i, by omega⟩ with hγ'
  set args : Fin (q + 1) → Q := fun i => π (γ (Fin.natAdd b i)) with hargs
  set ω0 := ω fun j => γ (Fin.castAdd (q + 1) j) with hω0
  have h0 : Ψ (ρW (π (γ' 0)) (ω fun i => γ' i.succ)) + (∑ i : Fin b, (-1 : Λ) ^ ((i.castSucc : ℕ) + 1) •
      Ψ (ω (Fin.contractNth i.castSucc (· * ·) γ')) + (-1 : Λ) ^ ((Fin.last b : ℕ) + 1) •
      Ψ (ω (Fin.contractNth (Fin.last b) (· * ·) γ'))) = 0 := by
    have := congrArg Ψ (hω γ')
    simp only [dG, map_add, map_sum, map_smul, map_zero, Fin.sum_univ_castSucc, MonoidHom.comp_apply] at this
    exact this
  have pa : (ρM.comp π) (γ 0) (cupHomCochain π ρW ρM ω u fun i => γ i.succ) = Ψ (ρW (π (γ' 0)) (ω fun i => γ' i.succ)) := by
    have e0 : γ' 0 = γ 0 := fin_congr γ (by simp)
    have e1 : H = π (γ 0) * π (headProd (fun i => γ i.succ) b) := by rw [hH, hp_cons, map_mul]; rfl
    have e2 : (fun i => π ((fun i => γ i.succ) (Fin.natAdd b i))) = fun i : Fin q => π (γ ⟨b + 1 + i, by omega⟩) :=
      funext fun i => congrArg π (fin_congr γ (by simp; omega))
    have e3 : (fun j => (fun i => γ i.succ) (Fin.castAdd q j)) = fun i => γ' i.succ :=
      funext fun j => fin_congr γ (by simp)
    simp only [cupHomCochain, MonoidHom.comp_apply, hΨ, LinearMap.coe_comp, Function.comp_apply, e0, e2, e3, ← hua,
      rho_mul_apply, ← e1]
    congr 2
    rw [e1, mul_inv_rev, inv_mul_cancel_right]
  have pb : ∀ i : Fin b, (-1 : Λ) ^ (((Fin.castAdd (q + 1) i : Fin (b + q + 1)) : ℕ) + 1) •
      cupHomCochain π ρW ρM ω u (Fin.contractNth (Fin.castAdd (q + 1) i) (· * ·) γ) =
      (-1 : Λ) ^ ((i.castSucc : ℕ) + 1) • Ψ (ω (Fin.contractNth i.castSucc (· * ·) γ')) := by
    intro i
    have e1 : headProd (Fin.contractNth (Fin.castAdd (q + 1) i : Fin (b + q + 1)) (· * ·) γ) b = headProd γ (b + 1) :=
      headProd_contractNth_of_lt γ _ b (by simp) (by omega)
    have e2 : (fun i' => π (Fin.contractNth (Fin.castAdd (q + 1) i : Fin (b + q + 1)) (· * ·) γ (Fin.natAdd b i'))) =
        fun i' : Fin q => π (γ ⟨b + 1 + i', by omega⟩) :=
      funext fun i' => congrArg π ((contractNth_mul_of_gt γ _ _ (by simp; omega)).trans (fin_congr γ (by simp; omega)))
    have e3 : (fun j => Fin.contractNth (Fin.castAdd (q + 1) i : Fin (b + q + 1)) (· * ·) γ (Fin.castAdd q j)) =
        Fin.contractNth i.castSucc (· * ·) γ' :=
      funext fun j => (contractNth_restrict_front γ (by omega) i.castSucc _ (by simp) j (by omega)).symm
    have e4 : ((Fin.castAdd (q + 1) i : Fin (b + q + 1)) : ℕ) = (i.castSucc : ℕ) := by simp
    simp only [cupHomCochain, e1, e2, e3, e4]
    rfl
  have pc : ∀ k : Fin (q + 1), (-1 : Λ) ^ (((Fin.natAdd b k : Fin (b + q + 1)) : ℕ) + 1) •
      cupHomCochain π ρW ρM ω u (Fin.contractNth (Fin.natAdd b k) (· * ·) γ) =
      (-1 : Λ) ^ b • ((-1 : Λ) ^ ((k : ℕ) + 1) • ρM h (u (Fin.contractNth k (· * ·) args) (ρW h⁻¹ ω0))) := by
    intro k
    have e1 : headProd (Fin.contractNth (Fin.natAdd b k : Fin (b + q + 1)) (· * ·) γ) b = headProd γ b :=
      headProd_contractNth_of_le γ _ b (by simp) (by omega)
    have e2 : (fun i => π (Fin.contractNth (Fin.natAdd b k : Fin (b + q + 1)) (· * ·) γ (Fin.natAdd b i))) =
        Fin.contractNth k (· * ·) args := funext fun i => by
      rcases lt_trichotomy i.val k.val with hi | hi | hi
      · rw [contractNth_mul_of_lt _ _ _ (by simp; omega), contractNth_mul_of_lt _ _ _ hi]; exact congrArg π (fin_congr γ (by simp))
      · rw [contractNth_mul_of_eq _ _ _ (by simp; omega), contractNth_mul_of_eq _ _ _ hi, map_mul]
        congr 1 <;> exact congrArg π (fin_congr γ (by simp))
      · rw [contractNth_mul_of_gt _ _ _ (by simp; omega), contractNth_mul_of_gt _ _ _ hi]; exact congrArg π (fin_congr γ (by simp; omega))
    have e3 : (fun j => Fin.contractNth (Fin.natAdd b k : Fin (b + q + 1)) (· * ·) γ (Fin.castAdd q j)) =
        fun j => γ (Fin.castAdd (q + 1) j) :=
      funext fun j => (contractNth_mul_of_lt _ _ _ (by simp; omega)).trans (fin_congr γ (by simp))
    have e4 : ((Fin.natAdd b k : Fin (b + q + 1)) : ℕ) + 1 = b + ((k : ℕ) + 1) := by simp; omega
    simp only [cupHomCochain, e1, e2, e3, e4, pow_add, mul_smul]
    rfl
  have pd : Ψ (ω (Fin.contractNth (Fin.last b) (· * ·) γ')) =
      ρM h ((Representation.linHom ρW ρM) (args 0) (u fun i => args i.succ) (ρW h⁻¹ ω0)) := by
    have e1 : Fin.contractNth (Fin.last b) (· * ·) γ' = fun j => γ (Fin.castAdd (q + 1) j) :=
      funext fun j => (contractNth_mul_of_lt _ _ _ (by simp)).trans (fin_congr γ (by simp))
    have e2 : (fun i => args i.succ) = fun i : Fin q => π (γ ⟨b + 1 + i, by omega⟩) :=
      funext fun i => congrArg π (fin_congr γ (by simp; omega))
    have e3 : args 0 = π (γ ⟨b, by omega⟩) := congrArg π (fin_congr γ (by simp))
    rw [Representation.linHom_apply, e1, e2, e3]
    simp only [hΨ, LinearMap.comp_apply, ← hua, rho_mul_apply]
    rw [hH', mul_inv_rev]
  have pR : (-1 : Λ) ^ b • cupHomCochain (q := q + 1) π ρW ρM ω (dG (Representation.linHom ρW ρM) q u) γ =
      (-1 : Λ) ^ b • Ψ (ω (Fin.contractNth (Fin.last b) (· * ·) γ')) + ∑ k : Fin (q + 1), (-1 : Λ) ^ b •
        ((-1 : Λ) ^ ((k : ℕ) + 1) • ρM h (u (Fin.contractNth k (· * ·) args) (ρW h⁻¹ ω0))) := by
    rw [pd, ← Finset.smul_sum, ← smul_add]
    congr 1
    show ρM h ((dG (Representation.linHom ρW ρM) q u args) (ρW h⁻¹ ω0)) = _
    simp only [dG, LinearMap.add_apply, map_add]
    congr 1
    rw [LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smul_apply, map_smul]
  have pL : dG (ρM.comp π) (b + q) (cupHomCochain π ρW ρM ω u) γ = Ψ (ρW (π (γ' 0)) (ω fun i => γ' i.succ)) +
      (∑ i : Fin b, (-1 : Λ) ^ ((i.castSucc : ℕ) + 1) • Ψ (ω (Fin.contractNth i.castSucc (· * ·) γ')) +
      ∑ k : Fin (q + 1), (-1 : Λ) ^ b •
        ((-1 : Λ) ^ ((k : ℕ) + 1) • ρM h (u (Fin.contractNth k (· * ·) args) (ρW h⁻¹ ω0)))) := by
    unfold dG
    rw [hsplit, pa]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => pb i
    · exact Finset.sum_congr rfl fun k _ => pc k
  rw [← add_assoc] at h0
  rw [pL, pR, ← add_assoc, eq_neg_of_add_eq_zero_left h0]
  congr 1
  simp [pow_succ]

end ArithmeticGroupCohomology.LerayHirschCup
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.LerayHirschCup
variable {Λ : Type} [CommRing Λ]

def Cob {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) :
    (n : ℕ) → ((Fin n → G) → A) → Prop
  | 0, f => f = 0
  | n + 1, f => ∃ g, dG ρ n g = f

theorem isCob_iff {G : Type} [Group G] (A : Rep Λ G) (n : ℕ) (f : (Fin n → G) → A.V) :
    IsCob A n f ↔ Cob A.ρ n f := by cases n <;> rfl

theorem isCoc_iff {G : Type} [Group G] (A : Rep Λ G) (n : ℕ) (f : (Fin n → G) → A.V) :
    IsCoc A n f ↔ dG A.ρ n f = 0 := Iff.rfl

theorem pi_eq_zero {G : Type} [Group G] (A : Rep Λ G) (n : ℕ) (z : cocycles A (n + 1)) (b : (Fin n → G) → A.V)
    (h : inhomogeneousCochains.d A n b = iCocycles A (n + 1) z) : π A (n + 1) z = 0 := by
  have h1 : toCocycles A n (n + 1) b = z := by
    apply (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance
    have := congr($(HomologicalComplex.toCycles_i (inhomogeneousCochains A) n (n + 1)).hom b)
    rw [inhomogeneousCochains.d_def] at this
    exact Eq.trans this h
  rw [← h1]
  exact congr($(HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1)).hom b)

theorem cob_of_pi {G : Type} [Group G] (A : Rep Λ G) (n : ℕ) (z : cocycles A (n + 1)) (h : π A (n + 1) z = 0) :
    ∃ b : (Fin n → G) → A.V, inhomogeneousCochains.d A n b = iCocycles A (n + 1) z := by
  set K := inhomogeneousCochains A
  set S := K.sc (n + 1)
  have h1 : S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom z) = 0 := by
    have := congr($(S.π_moduleCatCyclesIso_hom).hom z)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
    rw [← this]
    have h' : S.homologyπ z = 0 := h
    rw [h', map_zero]
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  have hy' := congrArg (LinearMap.ker S.g.hom).subtype hy
  have hi := congr($(S.moduleCatCyclesIso_hom_i).hom z)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hi
  change S.f.hom y = _ at hy'
  rw [show (LinearMap.ker S.g.hom).subtype (S.moduleCatCyclesIso.hom z) = S.iCycles z from hi] at hy'
  have e : (ComplexShape.up ℕ).prev (n + 1) = n := CochainComplex.prev_nat_succ n
  refine ⟨(K.XIsoOfEq e).hom y, ?_⟩
  rw [← inhomogeneousCochains.d_def]
  have := congr($(K.XIsoOfEq_hom_comp_d e (n + 1)).hom y)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  rw [this]
  exact hy'

variable {Γ Q : Type} [Group Γ] [Group Q]

theorem cob_zero_iff {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A)
    (f : (Fin 0 → G) → A) : Cob ρ 0 f ↔ f = 0 := Iff.rfl

theorem shapiro_injective (π : Γ →* Q) (hπ : Function.Surjective π) (M : Rep Λ Q) (k : ℕ)
    (Y : (Fin k → Γ) → (Q → M.V)) (hY : dG ((funRho Q M).comp π) k Y = 0)
    (hev : Cob (Representation.trivial Λ π.ker M.V) k (fun ν => Y (fun i => (ν i : Γ)) 1)) :
    Cob ((funRho Q M).comp π) k Y := by
  cases k with
  | zero =>
    show Y = 0
    have hev' : Y (fun i => i.elim0) 1 = 0 :=
      (congrArg (fun f => Y f 1) (funext fun i => i.elim0)).trans (congrFun hev (fun i => i.elim0))
    funext e x
    obtain ⟨g, rfl⟩ := hπ x
    set y0 := Y (fun i => i.elim0) with hy0
    have hYall : ∀ f, Y f = y0 := fun f => congrArg Y (funext fun i => i.elim0)
    have h1 : M.ρ (π g) (y0 ((π g)⁻¹ * π g)) + -y0 (π g) = 0 := by
      have := congrFun (congrFun hY (fun _ => g)) (π g)
      simp only [dG, hYall, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fin.sum_univ_one] at this
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at this
      simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul] at this
      exact this
    rw [hYall e]
    rw [inv_mul_cancel, hev', map_zero, zero_add, neg_eq_zero] at h1
    exact h1
  | succ k =>
    let _ : MulAction Γ Q := MulAction.compHom Q π
    let A := funRep Q (Rep.res π M)
    have hρ : A.ρ = (funRho Q M).comp π := by
      refine MonoidHom.ext fun g => LinearMap.ext fun F => funext fun x => ?_
      show M.ρ (π g) (F (π g⁻¹ * x)) = M.ρ (π g) (F ((π g)⁻¹ * x))
      rw [map_inv]
    have hP : ∀ γ, γ ∈ π.ker ↔ γ • (1 : Q) = 1 := fun γ => by
      show _ ↔ π γ * 1 = 1
      simp [MonoidHom.mem_ker]
    have htr : ∀ y : Q, ∃ γ : Γ, γ • (1 : Q) = y := fun y => by
      obtain ⟨γ, rfl⟩ := hπ y
      exact ⟨γ, mul_one _⟩
    have bij := ShapiroFreeRep.bij_all Q (1 : Q) π.ker hP htr (k + 1) (Rep.res π M)
    have hYA : inhomogeneousCochains.d A (k + 1) Y = 0 := by
      show dG A.ρ (k + 1) Y = 0
      rw [hρ]; exact hY
    set z := cocyclesMk (A := A) Y hYA
    let B := Rep.res π.ker.subtype (Rep.res π M)
    have hB : B.ρ = Representation.trivial Λ π.ker M.V := by
      refine MonoidHom.ext fun g => LinearMap.ext fun v => ?_
      show M.ρ (π g) v = v
      rw [MonoidHom.mem_ker.1 g.2, map_one, Module.End.one_apply]
    have h2 : (groupCohomology.map π.ker.subtype (ShapiroFreeRep.evHom Q (1 : Q) π.ker hP (Rep.res π M)) (k + 1)).hom
        (groupCohomology.π A (k + 1) z) = 0 := by
      rw [groupCohomology.π_map_apply]
      obtain ⟨g, hg⟩ := hev
      refine pi_eq_zero B k _ g ?_
      have := congr($(HomologicalComplex.cyclesMap_i
        (cochainsMap π.ker.subtype (ShapiroFreeRep.evHom Q (1 : Q) π.ker hP (Rep.res π M))) (k + 1)).hom z)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
      refine Eq.trans ?_ this.symm
      show dG B.ρ k g = _
      rw [hB, hg]
      funext ν
      show _ = (iCocycles A (k + 1) z) _ 1
      rw [iCocycles_mk]
      rfl
    have h3 : groupCohomology.π A (k + 1) z = 0 := bij.1 (h2.trans (map_zero _).symm)
    obtain ⟨b, hb⟩ := cob_of_pi A k z h3
    refine ⟨b, ?_⟩
    rw [iCocycles_mk] at hb
    rw [← hρ]
    exact hb

end ArithmeticGroupCohomology.LerayHirschCup
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LerayHirschCup
variable {Λ Γ Q W : Type} [CommRing Λ] [Group Γ] [Group Q] [AddCommGroup W] [Module Λ W]

theorem funRho_apply {G : Type} [Group G] (X : Type) [MulAction G X] (M : Rep Λ G) (g : G) (F : X → M.V) (x : X) :
    funRho X M g F x = M.ρ g (F (g⁻¹ • x)) := rfl

theorem contractNth_zero_cons {n : ℕ} (a : Q) (g : Fin (n + 1) → Q) :
    Fin.contractNth (0 : Fin (n + 2)) (· * ·) (Fin.cons a g : Fin (n + 2) → Q) =
      Fin.cons (a * g 0) (fun i => g i.succ) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.contractNth]

theorem contractNth_succ_cons {n : ℕ} (a : Q) (g : Fin (n + 1) → Q) (j : Fin (n + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons a g : Fin (n + 2) → Q) =
      Fin.cons a (Fin.contractNth j (· * ·) g) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Fin.contractNth]
  · simp only [Fin.contractNth, Fin.val_succ, Fin.cons_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
      ← Fin.succ_castSucc]

def hmt (ρW : Representation Λ Q W) (M : Rep.{0} Λ Q) {k : ℕ} (c : (Fin (k + 1) → Q) → (W →ₗ[Λ] (Q → M.V)))
    (g : Fin k → Q) : W →ₗ[Λ] (Q → M.V) :=
  LinearMap.pi fun x => M.ρ x ∘ₗ LinearMap.proj 1 ∘ₗ c (Fin.cons x⁻¹ g) ∘ₗ ρW x⁻¹

theorem acyc_hom (ρW : Representation Λ Q W) (M : Rep.{0} Λ Q) (k : ℕ)
    (c : (Fin (k + 1) → Q) → (W →ₗ[Λ] (Q → M.V))) (hc : dG (Representation.linHom ρW (funRho Q M)) (k + 1) c = 0) :
    dG (Representation.linHom ρW (funRho Q M)) k (hmt ρW M c) = c := by
  funext g
  refine LinearMap.ext fun w => funext fun x => ?_
  have h := congrArg (fun φ : W →ₗ[Λ] (Q → M.V) => M.ρ x (φ (ρW x⁻¹ w) 1)) (congrFun hc (Fin.cons x⁻¹ g))
  simp only [dG] at h
  rw [Fin.sum_univ_succ] at h
  simp only [contractNth_zero_cons, contractNth_succ_cons, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, map_smul, Pi.zero_apply,
    LinearMap.zero_apply, map_zero, Fin.cons_zero, Fin.cons_succ, Representation.linHom_apply, LinearMap.comp_apply,
    funRho_apply, Fin.val_zero, Fin.val_succ, smul_eq_mul, rho_mul_apply, mul_inv_cancel, inv_inv, mul_one, map_one,
    Module.End.one_apply] at h
  simp only [dG, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Representation.linHom_apply,
    LinearMap.comp_apply, funRho_apply, hmt, LinearMap.pi_apply, LinearMap.proj_apply, smul_eq_mul, rho_mul_apply]
  have e1 : g 0 * ((g 0)⁻¹ * x) = x := mul_inv_cancel_left _ _
  have e2 : ((g 0)⁻¹ * x)⁻¹ * (g 0)⁻¹ = x⁻¹ := by group
  have e3 : ((g 0)⁻¹ * x)⁻¹ = x⁻¹ * g 0 := by group
  rw [e1, e2, e3]
  have e4 : ∀ j : Fin (k + 1), (-1 : Λ) ^ ((j : ℕ) + 1 + 1) = -(-1) ^ ((j : ℕ) + 1) := fun j => by ring
  simp only [e4, neg_smul, Finset.sum_neg_distrib, zero_add, pow_one, one_smul] at h
  rw [eq_comm, ← sub_eq_zero, ← h]
  abel


def invMap (ρW : Representation Λ Q W) (M : Rep.{0} Λ Q) (f : W →ₗ[Λ] M.V) : W →ₗ[Λ] (Q → M.V) :=
  LinearMap.pi fun x => M.ρ x ∘ₗ f ∘ₗ ρW x⁻¹

theorem invMap_inv (ρW : Representation Λ Q W) (M : Rep.{0} Λ Q) (f : W →ₗ[Λ] M.V) (q : Q) :
    Representation.linHom ρW (funRho Q M) q (invMap ρW M f) = invMap ρW M f := by
  refine LinearMap.ext fun w => funext fun x => ?_
  simp only [Representation.linHom_apply, LinearMap.comp_apply, funRho_apply, invMap, LinearMap.pi_apply,
    smul_eq_mul]
  rw [rho_mul_apply ρW, rho_mul_apply M.ρ, show (q⁻¹ * x)⁻¹ * q⁻¹ = x⁻¹ by group, mul_inv_cancel_left]

theorem invMap_one (ρW : Representation Λ Q W) (M : Rep.{0} Λ Q) (f : W →ₗ[Λ] M.V) (w : W) :
    invMap ρW M f w 1 = f w := by simp [invMap]

theorem dG_const_eq_zero_of_invariant {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (a : A)
    (ha : ∀ g, ρ g a = a) : dG ρ 0 (fun _ => a) = 0 := by
  funext g
  simp [dG, ha]

def constL (M : Rep.{0} Λ Q) : M.V →ₗ[Λ] (Q → M.V) := LinearMap.pi fun _ => LinearMap.id

theorem constL_equiv (M : Rep.{0} Λ Q) (q : Q) (m : M.V) : constL M (M.ρ q m) = funRho Q M q (constL M m) := rfl

theorem constL_inj (M : Rep.{0} Λ Q) : Function.Injective (constL M) := fun a b h => congrFun h 1

theorem dG_postcomp_equivariant {G A B : Type} [Group G] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    (ρA : Representation Λ G A) (ρB : Representation Λ G B) (t : A →ₗ[Λ] B) (ht : ∀ g a, t (ρA g a) = ρB g (t a))
    (n : ℕ) (f : (Fin n → G) → A) : dG ρB n (fun g => t (f g)) = fun g => t (dG ρA n f g) := by
  funext g
  simp [dG, map_add, map_sum, map_smul, ht]

def postcompHom {A B : Type} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] (t : A →ₗ[Λ] B) :
    (W →ₗ[Λ] A) →ₗ[Λ] (W →ₗ[Λ] B) := LinearMap.llcomp Λ W A B t

theorem postcompHom_linHom {A B : Type} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    (ρW : Representation Λ Q W) (ρA : Representation Λ Q A) (ρB : Representation Λ Q B) (t : A →ₗ[Λ] B)
    (ht : ∀ g a, t (ρA g a) = ρB g (t a)) (g : Q) (φ : W →ₗ[Λ] A) :
    postcompHom t (Representation.linHom ρW ρA g φ) = Representation.linHom ρW ρB g (postcompHom t φ) := by
  refine LinearMap.ext fun w => ?_
  simp [postcompHom, ht]

variable {M A B : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
  (π : Γ →* Q) (ρW : Representation Λ Q W)

theorem cupHomCochain_postcompHom (ρA : Representation Λ Q A) (ρB : Representation Λ Q B) (t : A →ₗ[Λ] B)
    (ht : ∀ g a, t (ρA g a) = ρB g (t a)) {b q : ℕ} (ω : (Fin b → Γ) → W) (u : (Fin q → Q) → (W →ₗ[Λ] A))
    (γ : Fin (b + q) → Γ) : cupHomCochain π ρW ρB ω (fun g => postcompHom t (u g)) γ = t (cupHomCochain π ρW ρA ω u γ) := by
  simp [cupHomCochain, postcompHom, ht]

theorem cupHomCochain_add (ρM : Representation Λ Q M) {b q : ℕ} (ω : (Fin b → Γ) → W) (u v : (Fin q → Q) → (W →ₗ[Λ] M))
    (γ : Fin (b + q) → Γ) : cupHomCochain π ρW ρM ω (u + v) γ = cupHomCochain π ρW ρM ω u γ + cupHomCochain π ρW ρM ω v γ := by
  simp [cupHomCochain]

theorem cupHomCochain_smul (ρM : Representation Λ Q M) {b q : ℕ} (ω : (Fin b → Γ) → W) (c : Λ) (u : (Fin q → Q) → (W →ₗ[Λ] M))
    (γ : Fin (b + q) → Γ) : cupHomCochain π ρW ρM ω (c • u) γ = c • cupHomCochain π ρW ρM ω u γ := by
  simp [cupHomCochain]

theorem cupHomCochain_zero (ρM : Representation Λ Q M) {b q : ℕ} (ω : (Fin b → Γ) → W) (γ : Fin (b + q) → Γ) :
    cupHomCochain π ρW ρM ω (0 : (Fin q → Q) → (W →ₗ[Λ] M)) γ = 0 := by
  simp [cupHomCochain]

theorem hp_map {n : ℕ} (γ : Fin n → Γ) (j : ℕ) : π (headProd γ j) = headProd (fun i => π (γ i)) j := by
  simp [headProd, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def]

theorem hp_one {n : ℕ} (j : ℕ) : headProd (fun _ : Fin n => (1 : Q)) j = 1 := by
  simp [headProd]

variable (M' : Rep.{0} Λ Q)

theorem cup_ev {b q : ℕ} (ω : (Fin b → Γ) → W) (u : (Fin q → Q) → (W →ₗ[Λ] (Q → M'.V)))
    (ν : Fin (b + q) → π.ker) : cupHomCochain π ρW (funRho Q M') ω u (fun i => (ν i : Γ)) 1 =
      u (fun _ => 1) (ω fun j => (ν (Fin.castAdd q j) : Γ)) 1 := by
  have h1 : π (headProd (fun i => (ν i : Γ)) b) = 1 := by
    rw [hp_map]
    have : (fun i => π (ν i : Γ)) = fun _ => (1 : Q) := funext fun i => (ν i).2
    rw [this, hp_one]
  have h2 : (fun i => π ((ν (Fin.natAdd b i)) : Γ)) = fun _ => 1 := funext fun i => (ν _).2
  simp only [cupHomCochain, h1, h2, inv_one, map_one, Module.End.one_apply, funRho_apply, one_smul]

theorem ev_d (k : ℕ) (Y : (Fin k → Γ) → (Q → M'.V)) (ν : Fin (k + 1) → π.ker) :
    dG ((funRho Q M').comp π) k Y (fun i => (ν i : Γ)) 1 =
      dG (Representation.trivial Λ π.ker M'.V) k (fun μ => Y (fun i => (μ i : Γ)) 1) ν := by
  have h0 : π (ν 0 : Γ) = 1 := (ν 0).2
  have hc : ∀ j : Fin (k + 1), (fun i => ((Fin.contractNth j (· * ·) ν i : π.ker) : Γ)) =
      Fin.contractNth j (· * ·) (fun i => (ν i : Γ)) := fun j => funext fun i => map_contractNth_mul π.ker.subtype ν j i
  simp only [dG, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, MonoidHom.comp_apply, funRho_apply, h0, inv_one,
    one_smul, map_one, Module.End.one_apply, Representation.trivial_apply, hc]

theorem cob_ev (k : ℕ) (Z : (Fin k → Γ) → (Q → M'.V)) (h : Cob ((funRho Q M').comp π) k Z) :
    Cob (Representation.trivial Λ π.ker M'.V) k (fun μ => Z (fun i => (μ i : Γ)) 1) := by
  cases k with
  | zero =>
    show _ = _
    rw [show Z = 0 from h]
    rfl
  | succ k =>
    obtain ⟨Y, rfl⟩ := h
    exact ⟨fun μ => Y (fun i => (μ i : Γ)) 1, funext fun ν => (ev_d π M' k Y ν).symm⟩

end ArithmeticGroupCohomology.LerayHirschCup
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LerayHirschCup
variable {Λ Γ Q W : Type} [CommRing Λ] [Group Γ] [Group Q] [AddCommGroup W] [Module Λ W]

def inhomogeneousDifferential₂ {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ) :
    ((Fin n → G) → A) →ₗ[Λ] ((Fin (n + 1) → G) → A) := (inhomogeneousCochains.d (Rep.of ρ) n).hom

theorem inhomogeneousDifferential_apply {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (f : (Fin n → G) → A) : inhomogeneousDifferential₂ ρ n f = dG ρ n f := rfl

theorem dG_dG_eq_zero {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (f : (Fin n → G) → A) : dG ρ (n + 1) (dG ρ n f) = 0 := by
  have := congr($(groupCohomology.inhomogeneousCochains.d_comp_d n (Rep.of ρ)).hom f)
  exact this

theorem groupCoboundary_add {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (f g : (Fin n → G) → A) : dG ρ n (f + g) = dG ρ n f + dG ρ n g := map_add (inhomogeneousDifferential₂ ρ n) f g

theorem cochain_differential_sub {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (f g : (Fin n → G) → A) : dG ρ n (f - g) = dG ρ n f - dG ρ n g := map_sub (inhomogeneousDifferential₂ ρ n) f g

theorem cochain_differential_neg {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (f : (Fin n → G) → A) : dG ρ n (-f) = -dG ρ n f := map_neg (inhomogeneousDifferential₂ ρ n) f

theorem cochain_differential_smul {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (c : Λ) (f : (Fin n → G) → A) : dG ρ n (c • f) = c • dG ρ n f := map_smul (inhomogeneousDifferential₂ ρ n) c f

theorem groupCoboundary_zero {G A : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ) :
    dG ρ n (0 : (Fin n → G) → A) = 0 := map_zero (inhomogeneousDifferential₂ ρ n)

theorem cochain_differential_sum {G A ι : Type} [Group G] [AddCommGroup A] [Module Λ A] (ρ : Representation Λ G A) (n : ℕ)
    (s : Finset ι) (f : ι → (Fin n → G) → A) : dG ρ n (∑ i ∈ s, f i) = ∑ i ∈ s, dG ρ n (f i) :=
  map_sum (inhomogeneousDifferential₂ ρ n) f s

variable {M : Type} [AddCommGroup M] [Module Λ M] (π : Γ →* Q) (ρW : Representation Λ Q W)
  (ρM : Representation Λ Q M)

def cupHomCochainCast {b q n : ℕ} (h : b + q = n) (ω : (Fin b → Γ) → W) (u : (Fin q → Q) → (W →ₗ[Λ] M)) :
    (Fin n → Γ) → M := fun γ => cupHomCochain π ρW ρM ω u (fun i => γ (Fin.cast h i))

theorem cupHomCochainCast_congr {b q q' n : ℕ} (hq : q = q') (F : ∀ q, b + q = n → (Fin q → Q) → (W →ₗ[Λ] M))
    (h : b + q = n) (h' : b + q' = n) (ω : (Fin b → Γ) → W) :
    cupHomCochainCast π ρW ρM h ω (F q h) = cupHomCochainCast π ρW ρM h' ω (F q' h') := by
  subst hq; rfl

theorem cupHomCochainCast_dG {b q n : ℕ} (h : b + q = n) (ω : (Fin b → Γ) → W) (hω : ∀ g, dG (ρW.comp π) b ω g = 0)
    (u : (Fin q → Q) → (W →ₗ[Λ] M)) :
    cupHomCochainCast π ρW ρM (show b + (q + 1) = n + 1 by omega) ω (dG (Representation.linHom ρW ρM) q u) =
      (-1 : Λ) ^ b • dG (ρM.comp π) n (cupHomCochainCast π ρW ρM h ω u) := by
  subst h
  have e' : cupHomCochainCast π ρW ρM (rfl : b + q = b + q) ω u = cupHomCochain π ρW ρM ω u := rfl
  rw [e']
  funext γ
  rw [Pi.smul_apply, cup_d π ρW ρM ω hω u γ, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul]
  rfl

theorem cupHomCochainCast_postcompHom {A B : Type} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    (ρA : Representation Λ Q A) (ρB : Representation Λ Q B) (t : A →ₗ[Λ] B)
    (ht : ∀ g a, t (ρA g a) = ρB g (t a)) {b q n : ℕ} (h : b + q = n) (ω : (Fin b → Γ) → W)
    (u : (Fin q → Q) → (W →ₗ[Λ] A)) :
    cupHomCochainCast π ρW ρB h ω (fun g => postcompHom t (u g)) = fun γ => t (cupHomCochainCast π ρW ρA h ω u γ) :=
  funext fun γ => cupHomCochain_postcompHom π ρW ρA ρB t ht ω u _

theorem cupHomCochainCast_add {b q n : ℕ} (h : b + q = n) (ω : (Fin b → Γ) → W) (u v : (Fin q → Q) → (W →ₗ[Λ] M)) :
    cupHomCochainCast π ρW ρM h ω (u + v) = cupHomCochainCast π ρW ρM h ω u + cupHomCochainCast π ρW ρM h ω v :=
  funext fun γ => cupHomCochain_add π ρW ρM ω u v _

theorem cupHomCochainCast_smul {b q n : ℕ} (h : b + q = n) (ω : (Fin b → Γ) → W) (c : Λ) (u : (Fin q → Q) → (W →ₗ[Λ] M)) :
    cupHomCochainCast π ρW ρM h ω (c • u) = c • cupHomCochainCast π ρW ρM h ω u :=
  funext fun γ => cupHomCochain_smul π ρW ρM ω c u _

theorem cupHomCochainCast_zero {b q n : ℕ} (h : b + q = n) (ω : (Fin b → Γ) → W) :
    cupHomCochainCast π ρW ρM h ω (0 : (Fin q → Q) → (W →ₗ[Λ] M)) = 0 :=
  funext fun γ => cupHomCochain_zero π ρW ρM ω _

end ArithmeticGroupCohomology.LerayHirschCup
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LerayHirschCup
variable {Λ Γ Q W : Type} [CommRing Λ] [Group Γ] [Group Q] [AddCommGroup W] [Module Λ W]

def qU (M : Rep.{0} Λ Q) : Submodule Λ (Q → M.V) := LinearMap.range (constL M)

theorem qU_le_comap_funRho (M : Rep.{0} Λ Q) (g : Q) : qU M ≤ (qU M).comap (funRho Q M g) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨M.ρ g m, constL_equiv M g m⟩

def FunctionsModConstants (M : Rep.{0} Λ Q) : Rep.{0} Λ Q := Rep.of ((funRho Q M).quotient (qU M) (qU_le_comap_funRho M))

def pq (M : Rep.{0} Λ Q) : (Q → M.V) →ₗ[Λ] (FunctionsModConstants M).V := (qU M).mkQ

theorem pq_funRho_equivariant (M : Rep.{0} Λ Q) (g : Q) (F : Q → M.V) : pq M (funRho Q M g F) = (FunctionsModConstants M).ρ g (pq M F) := rfl

theorem pq_surjective (M : Rep.{0} Λ Q) : Function.Surjective (pq M) := Submodule.mkQ_surjective _

theorem pq_constL_eq_zero (M : Rep.{0} Λ Q) (m : M.V) : pq M (constL M m) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩

theorem mem_range_constL_of_pq_eq_zero (M : Rep.{0} Λ Q) (F : Q → M.V) (h : pq M F = 0) : F ∈ LinearMap.range (constL M) :=
  (Submodule.Quotient.mk_eq_zero _).1 h

theorem postcompHom_apply {A B : Type} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] (t : A →ₗ[Λ] B)
    (φ : W →ₗ[Λ] A) (w : W) : postcompHom t φ w = t (φ w) := rfl

theorem lift_pt (hW : Module.Projective Λ W) (M : Rep.{0} Λ Q) (v : W →ₗ[Λ] (FunctionsModConstants M).V) :
    ∃ v' : W →ₗ[Λ] (Q → M.V), postcompHom (pq M) v' = v := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (pq M) v (pq_surjective M)
  exact ⟨h, hh⟩

theorem factor_pt (M : Rep.{0} Λ Q) (D : W →ₗ[Λ] (Q → M.V)) (h : postcompHom (pq M) D = 0) :
    ∃ w : W →ₗ[Λ] M.V, postcompHom (constL M) w = D := by
  have hr : ∀ x, D x ∈ LinearMap.range (constL M) := fun x => mem_range_constL_of_pq_eq_zero M _ (LinearMap.congr_fun h x)
  let e := LinearEquiv.ofInjective (constL M) (constL_inj M)
  refine ⟨e.symm.toLinearMap ∘ₗ D.codRestrict _ hr, LinearMap.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨D x, hr x⟩)

theorem postcompHom_const_injective (M : Rep.{0} Λ Q) : Function.Injective (postcompHom (W := W) (constL M)) := fun a b h =>
  LinearMap.ext fun x => constL_inj M (LinearMap.congr_fun h x)

theorem lift_cob (hW : Module.Projective Λ W) (ρW : Representation Λ Q W) (M : Rep.{0} Λ Q) (q : ℕ)
    (X : (Fin q → Q) → (W →ₗ[Λ] (Q → M.V)))
    (h : Cob (Representation.linHom ρW (FunctionsModConstants M).ρ) q (fun g => postcompHom (pq M) (X g))) :
    ∃ E : (Fin q → Q) → (W →ₗ[Λ] (Q → M.V)), (∀ g, postcompHom (pq M) (X g - E g) = 0) ∧
      dG (Representation.linHom ρW (funRho Q M)) q E = 0 := by
  cases q with
  | zero =>
    refine ⟨0, fun g => ?_, groupCoboundary_zero _ _⟩
    simpa using congrFun h g
  | succ k =>
    obtain ⟨v, hv⟩ := h
    choose v' hv' using fun g => lift_pt hW M (v g)
    refine ⟨dG (Representation.linHom ρW (funRho Q M)) k v', fun g => ?_, dG_dG_eq_zero _ _ _⟩
    have h1 := congrFun (dG_postcomp_equivariant (Representation.linHom ρW (funRho Q M)) (Representation.linHom ρW (FunctionsModConstants M).ρ)
      (postcompHom (pq M)) (postcompHom_linHom ρW _ _ _ (pq_funRho_equivariant M)) k v') g
    have h2 : (fun g => postcompHom (pq M) (v' g)) = v := funext hv'
    rw [h2, hv] at h1
    rw [map_sub, ← h1, sub_self]

theorem back (hW : Module.Projective Λ W) (ρW : Representation Λ Q W) (M : Rep.{0} Λ Q) (q : ℕ)
    (X : (Fin q → Q) → (W →ₗ[Λ] (Q → M.V))) (z : (Fin (q + 1) → Q) → (W →ₗ[Λ] M.V)) (c : Λ) (hc : c * c = 1)
    (hX : dG (Representation.linHom ρW (funRho Q M)) q X = c • fun g => postcompHom (constL M) (z g))
    (hcob : Cob (Representation.linHom ρW (FunctionsModConstants M).ρ) q (fun g => postcompHom (pq M) (X g))) :
    Cob (Representation.linHom ρW M.ρ) (q + 1) z := by
  obtain ⟨E, hE1, hE2⟩ := lift_cob hW ρW M q X hcob
  choose w hw using fun g => factor_pt M (X g - E g) (hE1 g)
  have h1 : dG (Representation.linHom ρW (funRho Q M)) q (fun g => postcompHom (constL M) (w g)) =
      c • fun g => postcompHom (constL M) (z g) := by
    have : (fun g => postcompHom (constL M) (w g)) = X - E := funext hw
    rw [this, cochain_differential_sub, hE2, sub_zero, hX]
  rw [dG_postcomp_equivariant (Representation.linHom ρW M.ρ) (Representation.linHom ρW (funRho Q M)) (postcompHom (constL M))
    (postcompHom_linHom ρW _ _ _ (constL_equiv M)) q w] at h1
  have h2 : dG (Representation.linHom ρW M.ρ) q w = c • z := by
    funext g
    apply postcompHom_const_injective M
    have := congrFun h1 g
    simp only [Pi.smul_apply] at this ⊢
    rw [this, map_smul]
  refine ⟨c • w, ?_⟩
  rw [cochain_differential_smul, h2, smul_smul, hc, one_smul]

end ArithmeticGroupCohomology.LerayHirschCup
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LerayHirschCup
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q]

structure Hyp (π : Γ →* Q) (W : ℕ → Rep.{0} Λ Q) (ω : ∀ b, (Fin b → Γ) → (W b).V) : Prop where
  surj : Function.Surjective π
  proj : ∀ b, Module.Projective Λ (W b).V
  cocycleCondition₃ : ∀ b g, dG ((W b).ρ.comp π) b (ω b) g = 0
  inj : ∀ (M : Rep.{0} Λ Q) b (f : (W b).V →ₗ[Λ] M.V), Cob (Representation.trivial Λ π.ker M.V) b
    (fun γ => f (ω b fun i => (γ i : Γ))) → f = 0
  srj : ∀ (M : Rep.{0} Λ Q) b (z : (Fin b → π.ker) → M.V), dG (Representation.trivial Λ π.ker M.V) b z = 0 →
    ∃ f : (W b).V →ₗ[Λ] M.V, Cob (Representation.trivial Λ π.ker M.V) b (z - fun γ => f (ω b fun i => (γ i : Γ)))

theorem hb {n : ℕ} (b : Fin (n + 1)) : (b : ℕ) + (n - b) = n := by have := b.2; omega

variable (π : Γ →* Q) (W : ℕ → Rep.{0} Λ Q) (ω : ∀ b, (Fin b → Γ) → (W b).V)

def tot (M : Rep.{0} Λ Q) (n : ℕ) (z : ∀ b q, b + q = n → (Fin q → Q) → ((W b).V →ₗ[Λ] M.V)) : (Fin n → Γ) → M.V :=
  ∑ b : Fin (n + 1), cupHomCochainCast π (W b).ρ M.ρ (hb b) (ω b) (z b (n - b) (hb b))

def Stmt (n : ℕ) : Prop := ∀ (M : Rep.{0} Λ Q) (z : ∀ b q, b + q = n → (Fin q → Q) → ((W b).V →ₗ[Λ] M.V)),
  (∀ b q h, dG (Representation.linHom (W b).ρ M.ρ) q (z b q h) = 0) → Cob (M.ρ.comp π) n (tot π W ω M n z) →
  ∀ b q h, Cob (Representation.linHom (W b).ρ M.ρ) q (z b q h)

theorem tot_split (M : Rep.{0} Λ Q) (n : ℕ) (z : ∀ b q, b + q = n → (Fin q → Q) → ((W b).V →ₗ[Λ] M.V)) :
    tot π W ω M n z = ∑ b : Fin n, cupHomCochainCast π (W b).ρ M.ρ (hb b.castSucc) (ω b) (z b (n - b) (hb b.castSucc)) +
      cupHomCochainCast π (W n).ρ M.ρ (Nat.add_zero n) (ω n) (z n 0 (Nat.add_zero n)) := by
  unfold tot
  rw [Fin.sum_univ_castSucc]
  congr 1
  exact cupHomCochainCast_congr π (W n).ρ M.ρ (by simp) (z n) _ _ (ω n)

variable {π W ω}
variable (M : Rep.{0} Λ Q)

theorem ev_cup (n : ℕ) (ψ : (W n).V →ₗ[Λ] (Q → M.V)) :
    (fun ν : Fin n → π.ker => cupHomCochainCast π (W n).ρ (funRho Q M) (Nat.add_zero n) (ω n)
      (fun _ : Fin 0 → Q => ψ) (fun i => (ν i : Γ)) 1) = fun ν => ψ (ω n fun j => (ν j : Γ)) 1 := by
  funext ν
  exact cup_ev π (W n).ρ M (ω n) (fun _ => ψ) (fun i => ν (Fin.cast (Nat.add_zero n) i))

theorem top_zero (H : Hyp π W ω) (n : ℕ) (f : (Fin 0 → Q) → ((W n).V →ₗ[Λ] M.V))
    (hC : Cob ((funRho Q M).comp π) n (cupHomCochainCast π (W n).ρ (funRho Q M) (Nat.add_zero n) (ω n)
      (fun g => postcompHom (constL M) (f g)))) : f = 0 := by
  have e : ∀ g : Fin 0 → Q, g = fun _ => 1 := fun g => funext fun i => i.elim0
  have e1 : (fun g => postcompHom (constL M) (f g)) = fun _ : Fin 0 → Q => postcompHom (constL M) (f fun _ => 1) :=
    funext fun g => by rw [e g]
  rw [e1] at hC
  have h1 := cob_ev π M n _ hC
  rw [ev_cup M n] at h1
  have h2 := H.inj M n (f fun _ => 1) h1
  funext g
  rw [e g, h2]
  rfl

theorem dG_cupC_invariant_eq_zero (H : Hyp π W ω) (n : ℕ) (ψ : (W n).V →ₗ[Λ] (Q → M.V))
    (hψ : ∀ q, Representation.linHom (W n).ρ (funRho Q M) q ψ = ψ) :
    dG ((funRho Q M).comp π) n (cupHomCochainCast π (W n).ρ (funRho Q M) (Nat.add_zero n) (ω n) (fun _ => ψ)) = 0 := by
  have h1 := cupHomCochainCast_dG π (W n).ρ (funRho Q M) (Nat.add_zero n) (ω n) (H.cocycleCondition₃ n) (fun _ => ψ)
  rw [dG_const_eq_zero_of_invariant _ ψ hψ, cupHomCochainCast_zero] at h1
  have h2 := congrArg (fun t => (-1 : Λ) ^ n • t) h1
  simp only [smul_zero, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
  exact h2.symm

theorem surj_C (H : Hyp π W ω) (m : ℕ) (Y : (Fin m → Γ) → (Q → M.V))
    (hY : dG ((funRho Q M).comp π) m Y = 0) : ∃ f : (W m).V →ₗ[Λ] M.V, Cob ((funRho Q M).comp π) m
      (Y - cupHomCochainCast π (W m).ρ (funRho Q M) (Nat.add_zero m) (ω m) (fun _ => invMap (W m).ρ M f)) := by
  have h0 : dG (Representation.trivial Λ π.ker M.V) m (fun ν => Y (fun i => (ν i : Γ)) 1) = 0 := by
    funext ν
    rw [← ev_d π M m Y ν, hY]
    rfl
  obtain ⟨f, hf⟩ := H.srj M m _ h0
  refine ⟨f, ?_⟩
  have h1 := dG_cupC_invariant_eq_zero M H m (invMap (W m).ρ M f) (invMap_inv _ M f)
  refine shapiro_injective π H.surj M m _ (by rw [cochain_differential_sub, hY, h1, sub_zero]) ?_
  have e := ev_cup (π := π) (W := W) (ω := ω) M m (invMap (W m).ρ M f)
  have e2 : (fun ν : Fin m → π.ker => (Y - cupHomCochainCast π (W m).ρ (funRho Q M) (Nat.add_zero m) (ω m)
      (fun _ => invMap (W m).ρ M f)) (fun i => (ν i : Γ)) 1) =
      (fun ν => Y (fun i => (ν i : Γ)) 1) - fun γ => f (ω m fun i => (γ i : Γ)) := by
    funext ν
    have := congrFun e ν
    simp only [invMap_one] at this
    simp only [Pi.sub_apply, this]
  rw [e2]
  exact hf

end ArithmeticGroupCohomology.LerayHirschCup
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LerayHirschCup
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q]

theorem cob_map {G A B : Type} [Group G] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    (ρA : Representation Λ G A) (ρB : Representation Λ G B) (t : A →ₗ[Λ] B) (ht : ∀ g a, t (ρA g a) = ρB g (t a))
    (n : ℕ) (f : (Fin n → G) → A) (h : Cob ρA n f) : Cob ρB n (fun g => t (f g)) := by
  cases n with
  | zero =>
    show _ = _
    rw [show f = 0 from h]
    funext g
    simp
  | succ n =>
    obtain ⟨y, rfl⟩ := h
    exact ⟨fun g => t (y g), dG_postcomp_equivariant ρA ρB t ht n y⟩

variable {π : Γ →* Q} {W : ℕ → Rep.{0} Λ Q} {ω : ∀ b, (Fin b → Γ) → (W b).V}

def corr (W : ℕ → Rep.{0} Λ Q) (M : Rep.{0} Λ Q) (m : ℕ) (φ : (W m).V →ₗ[Λ] (Q → M.V)) (b : ℕ) :
    (W b).V →ₗ[Λ] (Q → M.V) := if h : b = m then h ▸ φ else 0

variable (M : Rep.{0} Λ Q) {m : ℕ} (φ : (W m).V →ₗ[Λ] (Q → M.V))

theorem corr_apply_self : corr W M m φ m = φ := dif_pos rfl

theorem corr_eq_zero_of_ne {b : ℕ} (h : b ≠ m) : corr W M m φ b = 0 := dif_neg h

theorem corr_invariant (hφ : ∀ q, Representation.linHom (W m).ρ (funRho Q M) q φ = φ) (b : ℕ) (q : Q) :
    Representation.linHom (W b).ρ (funRho Q M) q (corr W M m φ b) = corr W M m φ b := by
  by_cases h : m = b
  · subst h
    rw [corr_apply_self]
    exact hφ q
  · rw [corr_eq_zero_of_ne M φ (Ne.symm h), map_zero]

theorem dG_const_corr_eq_zero (hφ : ∀ q, Representation.linHom (W m).ρ (funRho Q M) q φ = φ) (b q : ℕ) (h : b + q = m) :
    dG (Representation.linHom (W b).ρ (funRho Q M)) q (fun _ => corr W M m φ b) = 0 := by
  cases q with
  | zero => exact dG_const_eq_zero_of_invariant _ _ (corr_invariant M φ hφ b)
  | succ q =>
    rw [corr_eq_zero_of_ne M φ (by omega : b ≠ m)]
    exact groupCoboundary_zero _ _

theorem sum_cupC_corr_eq_cupC : ∑ b : Fin (m + 1), cupHomCochainCast π (W b).ρ (funRho Q M) (hb b) (ω b)
      (fun _ : Fin (m - b) → Q => corr W M m φ b) =
    cupHomCochainCast π (W m).ρ (funRho Q M) (Nat.add_zero m) (ω m) (fun _ => φ) := by
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · have := cupHomCochainCast_congr π (W m).ρ (funRho Q M) (by simp : m - (Fin.last m : ℕ) = 0)
      (fun q _ _ => corr W M m φ m) (hb (Fin.last m)) (Nat.add_zero m) (ω m)
    refine Eq.trans this ?_
    rw [corr_apply_self]
  · intro b _
    have hne : ((b.castSucc : Fin (m + 1)) : ℕ) ≠ m := by simp; omega
    rw [corr_eq_zero_of_ne M φ hne]
    exact cupHomCochainCast_zero π _ _ _ _

theorem step (H : Hyp π W ω) (m : ℕ) (ih : Stmt π W ω m) : Stmt π W ω (m + 1) := by
  intro M z hz hS
  obtain ⟨y, hy⟩ := hS
  have hi := fun b => postcompHom_linHom (W b).ρ M.ρ (funRho Q M) (constL M) (constL_equiv M)
  have hcoc : ∀ b q (h : b + q = m), dG (Representation.linHom (W b).ρ (funRho Q M)) (q + 1)
      (fun g => postcompHom (constL M) (z b (q + 1) (by omega) g)) = 0 := by
    intro b q h
    rw [dG_postcomp_equivariant _ _ (postcompHom (constL M)) (hi b) (q + 1), hz]
    funext g
    exact map_zero _
  let u : ∀ b q, b + q = m → (Fin q → Q) → ((W b).V →ₗ[Λ] (Q → M.V)) := fun b q h =>
    hmt (W b).ρ M (fun g => postcompHom (constL M) (z b (q + 1) (by omega) g))
  have hu : ∀ b q (h : b + q = m), dG (Representation.linHom (W b).ρ (funRho Q M)) q (u b q h) =
      fun g => postcompHom (constL M) (z b (q + 1) (by omega) g) := fun b q h => acyc_hom _ M q _ (hcoc b q h)
  let Su : (Fin m → Γ) → (Q → M.V) := ∑ b : Fin (m + 1), (-1 : Λ) ^ (b : ℕ) •
    cupHomCochainCast π (W b).ρ (funRho Q M) (hb b) (ω b) (u b (m - b) (hb b))
  let top := cupHomCochainCast π (W (m + 1)).ρ (funRho Q M) (Nat.add_zero (m + 1)) (ω (m + 1))
    (fun g => postcompHom (constL M) (z (m + 1) 0 (Nat.add_zero _) g))
  have hterm : ∀ b : Fin (m + 1), (-1 : Λ) ^ (b : ℕ) • dG ((funRho Q M).comp π) m
      (cupHomCochainCast π (W b).ρ (funRho Q M) (hb b) (ω b) (u b (m - b) (hb b))) =
      fun γ => constL M (cupHomCochainCast π (W b).ρ M.ρ (hb b.castSucc) (ω b) (z b (m + 1 - b) (hb b.castSucc)) γ) := by
    intro b
    have h1 := cupHomCochainCast_dG π (W b).ρ (funRho Q M) (hb b) (ω b) (H.cocycleCondition₃ b) (u b (m - b) (hb b))
    rw [← h1, hu b (m - b) (hb b), ← cupHomCochainCast_postcompHom π (W b).ρ M.ρ (funRho Q M) (constL M) (constL_equiv M)]
    exact cupHomCochainCast_congr π (W b).ρ (funRho Q M) (by have := b.2; simp; omega)
      (fun q h g => postcompHom (constL M) (z b q h g)) _ _ (ω b)
  have hdS : dG ((funRho Q M).comp π) m Su + top = fun γ => constL M (tot π W ω M (m + 1) z γ) := by
    have e1 : dG ((funRho Q M).comp π) m Su = ∑ b : Fin (m + 1), fun γ => constL M
        (cupHomCochainCast π (W b).ρ M.ρ (hb b.castSucc) (ω b) (z b (m + 1 - b) (hb b.castSucc)) γ) := by
      rw [cochain_differential_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [cochain_differential_smul]
      exact hterm b
    have e2 : top = fun γ => constL M (cupHomCochainCast π (W (m + 1)).ρ M.ρ (Nat.add_zero (m + 1)) (ω (m + 1))
        (z (m + 1) 0 (Nat.add_zero _)) γ) :=
      cupHomCochainCast_postcompHom π (W (m + 1)).ρ M.ρ (funRho Q M) (constL M) (constL_equiv M) _ _ _
    rw [e1, e2, tot_split]
    funext γ
    simp only [Pi.add_apply, Finset.sum_apply, map_add, map_sum]
  let Y : (Fin m → Γ) → (Q → M.V) := (fun γ => constL M (y γ)) - Su
  have hY : dG ((funRho Q M).comp π) m Y = top := by
    show dG _ m (_ - _) = _
    rw [cochain_differential_sub, dG_postcomp_equivariant (M.ρ.comp π) ((funRho Q M).comp π) (constL M) (fun g a => constL_equiv M (π g) a) m y,
      hy, ← hdS, add_sub_cancel_left]
  have hz0 : z (m + 1) 0 (Nat.add_zero _) = 0 := top_zero M H (m + 1) _ ⟨Y, hY⟩
  have htop0 : top = 0 := by
    show cupHomCochainCast _ _ _ _ _ _ = 0
    rw [hz0]
    have : (fun g => postcompHom (constL M) ((0 : (Fin 0 → Q) → ((W (m + 1)).V →ₗ[Λ] M.V)) g)) = 0 :=
      funext fun g => map_zero _
    rw [this, cupHomCochainCast_zero]
  obtain ⟨f, hf⟩ := surj_C M H m Y (hY.trans htop0)
  let φ := invMap (W m).ρ M f
  have hφ : ∀ q, Representation.linHom (W m).ρ (funRho Q M) q φ = φ := invMap_inv _ M f
  let X : ∀ b q, b + q = m → (Fin q → Q) → ((W b).V →ₗ[Λ] (Q → M.V)) := fun b q h =>
    (-1 : Λ) ^ b • u b q h + fun _ => corr W M m φ b
  have hX : ∀ b q (h : b + q = m), dG (Representation.linHom (W b).ρ (funRho Q M)) q (X b q h) =
      (-1 : Λ) ^ b • fun g => postcompHom (constL M) (z b (q + 1) (by omega) g) := by
    intro b q h
    show dG _ q (_ + _) = _
    rw [groupCoboundary_add, cochain_differential_smul, hu b q h, dG_const_corr_eq_zero M φ hφ b q h, add_zero]
  have hcobM : Cob ((FunctionsModConstants M).ρ.comp π) m (tot π W ω (FunctionsModConstants M) m fun b q h g => postcompHom (pq M) (X b q h g)) := by
    have e1 : tot π W ω (FunctionsModConstants M) m (fun b q h g => postcompHom (pq M) (X b q h g)) = fun γ => (-pq M) ((Y -
        cupHomCochainCast π (W m).ρ (funRho Q M) (Nat.add_zero m) (ω m) (fun _ => invMap (W m).ρ M f)) γ) := by
      have e2 : ∀ b : Fin (m + 1), cupHomCochainCast π (W b).ρ (FunctionsModConstants M).ρ (hb b) (ω b)
          (fun g => postcompHom (pq M) (X b (m - b) (hb b) g)) = fun γ => pq M (((-1 : Λ) ^ (b : ℕ) •
            cupHomCochainCast π (W b).ρ (funRho Q M) (hb b) (ω b) (u b (m - b) (hb b)) +
            cupHomCochainCast π (W b).ρ (funRho Q M) (hb b) (ω b) (fun _ => corr W M m φ b)) γ) := by
        intro b
        rw [cupHomCochainCast_postcompHom π (W b).ρ (funRho Q M) (FunctionsModConstants M).ρ (pq M) (pq_funRho_equivariant M), cupHomCochainCast_add, cupHomCochainCast_smul]
      have e3 : tot π W ω (FunctionsModConstants M) m (fun b q h g => postcompHom (pq M) (X b q h g)) = fun γ => pq M ((Su +
          cupHomCochainCast π (W m).ρ (funRho Q M) (Nat.add_zero m) (ω m) (fun _ => φ)) γ) := by
        rw [← sum_cupC_corr_eq_cupC M φ]
        show ∑ b : Fin (m + 1), _ = _
        rw [Finset.sum_congr rfl fun b _ => e2 b]
        funext γ
        simp only [Su, Pi.add_apply, Finset.sum_apply, map_add, map_sum, Pi.smul_apply, map_smul]
        rw [Finset.sum_add_distrib]
      rw [e3]
      funext γ
      simp only [Y, Pi.sub_apply, Pi.add_apply, LinearMap.neg_apply, map_add, map_sub, pq_constL_eq_zero]
      simp only [φ]
      abel
    rw [e1]
    exact cob_map ((funRho Q M).comp π) ((FunctionsModConstants M).ρ.comp π) (-pq M)
      (fun g a => by simp only [LinearMap.neg_apply, MonoidHom.comp_apply, map_neg]; rw [pq_funRho_equivariant]) m _ hf
  have hcocM : ∀ b q (h : b + q = m), dG (Representation.linHom (W b).ρ (FunctionsModConstants M).ρ) q
      (fun g => postcompHom (pq M) (X b q h g)) = 0 := by
    intro b q h
    rw [dG_postcomp_equivariant _ _ (postcompHom (pq M)) (postcompHom_linHom _ _ _ _ (pq_funRho_equivariant M)) q (X b q h), hX b q h]
    funext g
    refine LinearMap.ext fun w => ?_
    simp [postcompHom_apply, pq_constL_eq_zero]
  have hih := ih (FunctionsModConstants M) (fun b q h g => postcompHom (pq M) (X b q h g)) hcocM hcobM
  intro b q h
  cases q with
  | zero =>
    have hb' : b = m + 1 := h
    subst hb'
    exact hz0
  | succ q =>
    have h0 : b + q = m := by omega
    exact back (H.proj b) (W b).ρ M q (X b q h0) (z b (q + 1) h) ((-1 : Λ) ^ b)
      (by rw [← mul_pow]; simp) (hX b q h0) (hih b q h0)

theorem lerayHirsch_zero (H : Hyp π W ω) : Stmt π W ω 0 := by
  intro M z hz hS b q h
  obtain rfl : b = 0 := by omega
  obtain rfl : q = 0 := by omega
  have h1 : cupHomCochainCast π (W 0).ρ M.ρ (Nat.add_zero 0) (ω 0) (z 0 0 (Nat.add_zero 0)) = 0 := by
    have : tot π W ω M 0 z = 0 := hS
    rw [tot_split] at this
    simpa using this
  have h2 : Cob ((funRho Q M).comp π) 0 (cupHomCochainCast π (W 0).ρ (funRho Q M) (Nat.add_zero 0) (ω 0)
      (fun g => postcompHom (constL M) (z 0 0 (Nat.add_zero 0) g))) := by
    rw [cupHomCochainCast_postcompHom π (W 0).ρ M.ρ (funRho Q M) (constL M) (constL_equiv M), h1]
    funext γ
    exact map_zero _
  exact top_zero M H 0 _ h2

theorem lerayHirsch_all (H : Hyp π W ω) (n : ℕ) : Stmt π W ω n := by
  induction n with
  | zero => exact lerayHirsch_zero H
  | succ m ih => exact step H m ih

end ArithmeticGroupCohomology.LerayHirschCup
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LerayHirschCup
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q]

def single (W : ℕ → Rep.{0} Λ Q) (M : Rep.{0} Λ Q) (b q : ℕ) (z : (Fin q → Q) → ((W b).V →ₗ[Λ] M.V)) (b' q' : ℕ)
    (h : b' + q' = b + q) : (Fin q' → Q) → ((W b').V →ₗ[Λ] M.V) :=
  if hb : b' = b then fun g => hb ▸ z (fun i => g (Fin.cast (by omega) i)) else 0

variable (W : ℕ → Rep.{0} Λ Q) (M : Rep.{0} Λ Q) (b q : ℕ) (z : (Fin q → Q) → ((W b).V →ₗ[Λ] M.V))

theorem single_self (h : b + q = b + q) : single W M b q z b q h = z := by
  unfold single
  rw [dif_pos rfl]
  rfl

theorem single_ne {b' q' : ℕ} (h : b' + q' = b + q) (hb : b' ≠ b) : single W M b q z b' q' h = 0 := dif_neg hb

theorem dG_single_eq_zero (hz : dG (Representation.linHom (W b).ρ M.ρ) q z = 0) (b' q' : ℕ) (h : b' + q' = b + q) :
    dG (Representation.linHom (W b').ρ M.ρ) q' (single W M b q z b' q' h) = 0 := by
  by_cases hb : b = b'
  · subst hb
    obtain rfl : q' = q := by omega
    rw [single_self]
    exact hz
  · rw [single_ne W M b q z h (Ne.symm hb)]
    exact groupCoboundary_zero _ _

theorem tot_single (π : Γ →* Q) (ω : ∀ b, (Fin b → Γ) → (W b).V) :
    tot π W ω M (b + q) (single W M b q z) = cupHomCochain π (W b).ρ M.ρ (ω b) z := by
  unfold tot
  rw [Finset.sum_eq_single (⟨b, by omega⟩ : Fin (b + q + 1))]
  · have := cupHomCochainCast_congr π (W b).ρ M.ρ (by simp : b + q - b = q) (single W M b q z b) (by simp) rfl (ω b)
    refine Eq.trans this ?_
    rw [single_self]
    rfl
  · intro c _ hc
    have hne : (c : ℕ) ≠ b := fun e => hc (Fin.ext e)
    rw [single_ne W M b q z _ hne]
    exact cupHomCochainCast_zero π _ _ _ _
  · intro hc
    exact absurd (Finset.mem_univ _) hc

end LerayHirschCup

open LerayHirschCup in
theorem lerayH : LerayH := by
  intro Λ Γ Q _ _ _ π W ω hπ hproj hcoc hyp M b q z hz cupProductCompat
  have H : Hyp π W ω := by
    refine ⟨hπ, hproj, fun b g => congrFun (hcoc b) g, fun M b f hf => ?_, fun M b z hz => ?_⟩
    · exact (hyp M.V b).1 f ((isCob_iff _ _ _).2 hf)
    · obtain ⟨f, hf⟩ := (hyp M.V b).2 z hz
      exact ⟨f, (isCob_iff _ _ _).1 hf⟩
  have e : (fun γ : Fin (b + q) → Γ => Representation.linHom (W b).ρ M.ρ (π (headProd γ b))
      (z fun i => π (γ (Fin.natAdd b i))) (ω b fun j => γ (Fin.castAdd q j))) = cupHomCochain π (W b).ρ M.ρ (ω b) z := rfl
  rw [e] at cupProductCompat
  have h1 : Cob (M.ρ.comp π) (b + q) (tot π W ω M (b + q) (single W M b q z)) := by
    rw [tot_single]
    exact (isCob_iff _ _ _).1 cupProductCompat
  have h2 := lerayHirsch_all H (b + q) M (single W M b q z) (dG_single_eq_zero W M b q z hz) h1 b q rfl
  rw [single_self] at h2
  exact (isCob_iff _ _ _).2 h2

end ArithmeticGroupCohomology
end
end
section
namespace ArithmeticGroupCohomology
theorem grpInj_holds : GrpInj := grpInj zrAlt lerayH
theorem emb_holds : Emb := emb cupMap (cupInj grpInj_holds compTest)
end ArithmeticGroupCohomology
end
