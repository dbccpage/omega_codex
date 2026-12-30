import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM

@[ext] structure r1_H {A C : Type} [AddCommGroup A] [AddCommGroup C] (B : A →+ A →+ C) where
  x : A
  z : C

section
variable {A C : Type} [AddCommGroup A] [AddCommGroup C] {B : A →+ A →+ C}

instance r1_HMul : Mul (r1_H B) := ⟨fun a b => ⟨a.x + b.x, a.z + b.z + B a.x b.x⟩⟩
instance r1_HOne : One (r1_H B) := ⟨⟨0, 0⟩⟩
instance r1_HInv : Inv (r1_H B) := ⟨fun a => ⟨-a.x, -a.z + B a.x a.x⟩⟩

@[simp] theorem r1_Hmul_x (a b : r1_H B) : (a * b).x = a.x + b.x := rfl
@[simp] theorem r1_Hmul_z (a b : r1_H B) : (a * b).z = a.z + b.z + B a.x b.x := rfl
@[simp] theorem centralExtension_one_x : (1 : r1_H B).x = 0 := rfl
@[simp] theorem centralExtension_one_z : (1 : r1_H B).z = 0 := rfl
@[simp] theorem centralExtension_inv_x (a : r1_H B) : (a⁻¹).x = -a.x := rfl
@[simp] theorem centralExtension_inv_z (a : r1_H B) : (a⁻¹).z = -a.z + B a.x a.x := rfl

instance r1_HGroup : Group (r1_H B) :=
  Group.ofLeftAxioms (fun a b c => by ext <;> simp <;> abel) (fun a => by ext <;> simp)
    (fun a => by ext <;> simp)

theorem r1_H_comm (a b : r1_H B) : a * b * a⁻¹ * b⁻¹ = ⟨0, B a.x b.x - B b.x a.x⟩ := by
  ext <;> simp <;> abel

theorem r1_H_conj (g w : r1_H B) (hx : w.x = 0) : g * w * g⁻¹ = w := by
  ext <;> simp [hx] <;> abel

theorem r1_H_prod (n : ℕ) : ∀ f : Fin n → C,
    (List.ofFn fun i => (⟨0, f i⟩ : r1_H B)).prod = ⟨0, ∑ i, f i⟩ := by
  induction n with
  | zero => intro f; simp; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ]
    ext <;> simp

def centralExtensionEquivProd (B : A →+ A →+ C) : r1_H B ≃ A × C where
  toFun a := (a.x, a.z)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end

variable {p : ℕ} [Fact p.Prime] {h k : ℕ}

instance r1_HFin (B : (Fin h → ZMod (p ^ k)) →+ (Fin h → ZMod (p ^ k)) →+ ZMod (p ^ k)) : Finite (r1_H B) :=
  Finite.of_equiv _ (centralExtensionEquivProd B).symm

theorem r1_H_card (B : (Fin h → ZMod (p ^ k)) →+ (Fin h → ZMod (p ^ k)) →+ ZMod (p ^ k)) :
    Nat.card (r1_H B) = p ^ (k * h + k) := by
  rw [Nat.card_congr (centralExtensionEquivProd B), Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, ← pow_add]

def r1_B {R : Type} [CommRing R] (ψ : Fin h → Fin h → R) : (Fin h → R) →+ (Fin h → R) →+ R :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ∑ i, ∑ l, if l < i then ψ i l * (x i * y l) else 0)
    fun y y' => by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp [mul_add])
    fun x x' => by
      refine AddMonoidHom.ext fun y => ?_
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp [mul_add, add_mul]

theorem r1_B_apply {R : Type} [CommRing R] (ψ : Fin h → Fin h → R) (x y : Fin h → R) :
    r1_B ψ x y = ∑ i, ∑ l, if l < i then ψ i l * (x i * y l) else 0 := rfl

theorem r1_B_single {R : Type} [CommRing R] (ψ : Fin h → Fin h → R) (i l : Fin h) :
    r1_B ψ (Pi.single i 1) (Pi.single l 1) = if l < i then ψ i l else 0 := by
  rw [r1_B_apply, Finset.sum_eq_single i, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem r1_T_ex {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : ℕ} {a b : Fin g → V}
    (hS : SurfSys p V g a b) (ab : F → Fin h → ℤ_[p]) (hab : ∀ i, IsHom p V fun y => ab y i)
    (ψ : Fin h → Fin h → ℤ_[p])
    (hψ : ∑ i, ∑ l, (if l < i then ψ i l * AbsoluteGrothendieck.SecondMomentModules.om p a b (fun y => ab y i) (fun y => ab y l) else 0) = 0)
    (k : ℕ) : ∃ T : V →* r1_H (r1_B fun i l => PadicInt.toZModPow k (ψ i l)), IsLocallyConstant T ∧
      ∀ (v : V) i, (T v).x i = PadicInt.toZModPow k (ab v i) := by
  obtain ⟨T, ⟨hT, ha, hb⟩, -⟩ := hS.2.2 (r1_H (r1_B fun i l => PadicInt.toZModPow k (ψ i l)))
    (IsPGroup.of_card (r1_H_card _)) (fun n => ⟨fun i => PadicInt.toZModPow k (ab (a n) i), 0⟩)
    (fun n => ⟨fun i => PadicInt.toZModPow k (ab (b n) i), 0⟩) (by
      simp only [r1_H_comm]
      rw [r1_H_prod]
      refine r1_H.ext rfl ?_
      have h1 := congrArg (PadicInt.toZModPow k) hψ
      simp only [AbsoluteGrothendieck.SecondMomentModules.om, map_sum, apply_ite (PadicInt.toZModPow k), map_zero, map_mul, map_sub] at h1
      simp only [r1_B_apply, ← Finset.sum_sub_distrib, centralExtension_one_z]
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      · simp)
  refine ⟨T, hT, fun v i => ?_⟩
  let c : r1_H (r1_B fun i l => PadicInt.toZModPow k (ψ i l)) →* Multiplicative (ZMod (p ^ k)) :=
    { toFun := fun t => Multiplicative.ofAdd (t.x i), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hu := zmodHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p hS) (t := c.comp T) (t' := homReductionModPow p (hab i) k) (hT.comp c)
    (red_lc p (hab i) k) (by
      rintro (n | n)
      · show c (T (a n)) = _
        rw [ha]; rfl
      · show c (T (b n)) = _
        rw [hb]; rfl)
  exact congrArg (fun φ : V →* Multiplicative (ZMod (p ^ k)) => Multiplicative.toAdd (φ v)) hu

theorem exists_padic_lift_of_isLocallyConstant {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} (hS : Surf p V) (n : ℕ)
    (t : V →* Multiplicative (ZMod (p ^ n))) (ht : IsLocallyConstant t) :
    ∃ l : F → ℤ_[p], IsHom p V l ∧ ∀ v : V, PadicInt.toZModPow n (l v) = Multiplicative.toAdd (t v) := by
  obtain ⟨g, a, b, hS⟩ := hS
  have hG := gen_of_surf p hS
  obtain ⟨l, hl, he⟩ := exists_isHom_of_isAbelianPPowerBasis p hG fun i => ((Multiplicative.toAdd (t (Sum.elim a b i))).val : ℤ_[p])
  have hu := zmodHom_ext_of_isAbelianPPowerBasis p hG (red_lc p hl n) ht fun i => by
    rw [homReductionModPow_apply, he, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  exact ⟨l, hl, fun v =>
    congrArg (fun φ : V →* Multiplicative (ZMod (p ^ n)) => Multiplicative.toAdd (φ v)) hu⟩

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
