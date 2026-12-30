import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedQuotient.FormCharacter

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

@[ext] structure cv_H (R : Type) where
  a : R
  b : R
  a' : R
  b' : R
  c : R

section
variable {R : Type} [CommRing R]
instance : Mul (cv_H R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.a' + y.a', x.b' + y.b', x.c + y.c + x.a * y.b + x.a' * y.b'⟩⟩
instance : One (cv_H R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : _root_.Inv (cv_H R) := ⟨fun x => ⟨-x.a, -x.b, -x.a', -x.b', -x.c + x.a * x.b + x.a' * x.b'⟩⟩
theorem doubleHeisenberg_mul (x y : cv_H R) : x * y =
  ⟨x.a + y.a, x.b + y.b, x.a' + y.a', x.b' + y.b', x.c + y.c + x.a * y.b + x.a' * y.b'⟩ := rfl
theorem doubleHeisenberg_one : (1 : cv_H R) = ⟨0, 0, 0, 0, 0⟩ := rfl
theorem doubleHeisenberg_inv (x : cv_H R) : x⁻¹ = ⟨-x.a, -x.b, -x.a', -x.b', -x.c + x.a * x.b + x.a' * x.b'⟩ := rfl
instance NotationPart03 : Group (cv_H R) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp only [doubleHeisenberg_mul] <;> ring)
  (fun x => by ext <;> simp only [doubleHeisenberg_mul, doubleHeisenberg_one] <;> ring)
  (fun x => by ext <;> simp only [doubleHeisenberg_mul, doubleHeisenberg_one, doubleHeisenberg_inv] <;> ring)
def doubleHeisenbergEquivProd : cv_H R ≃ R × R × R × R × R where
  toFun x := (x.a, x.b, x.a', x.b', x.c)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance [Finite R] : Finite (cv_H R) := Finite.of_equiv _ doubleHeisenbergEquivProd.symm

theorem doubleHeisenberg_commutator (x y : cv_H R) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, 0, 0, 0, x.a * y.b - y.a * x.b + (x.a' * y.b' - y.a' * x.b')⟩ := by
  ext <;> simp only [doubleHeisenberg_mul, doubleHeisenberg_inv] <;> ring

theorem doubleHeisenberg_prod_central (n : ℕ) : ∀ f : Fin n → R,
    (List.ofFn fun i => (⟨0, 0, 0, 0, f i⟩ : cv_H R)).prod = ⟨0, 0, 0, 0, ∑ i, f i⟩ := by
  induction n with
  | zero => intro f; simp; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
    ext <;> simp [doubleHeisenberg_mul]
end

theorem isPGroup_doubleHeisenberg (k : ℕ) : IsPGroup p (cv_H (ZMod (p ^ k))) := by
  apply IsPGroup.of_card (n := 5 * k)
  rw [Nat.card_congr doubleHeisenbergEquivProd, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem coord_eq_toZModPow_of_generators {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : CurveSurfaceGroup.Pre p α β x) {k : ℕ} {P : Type} [Group P]
    (T : F →* P) (hT : IsLocallyConstant T) (w : P → ZMod (p ^ k)) (hw : ∀ y z, w (y * z) = w y + w z)
    (L : F → ℤ_[p]) (hL : IsHom p ⊤ L) (ha : ∀ i, w (T (α i)) = PadicInt.toZModPow k (L (α i)))
    (hb : ∀ i, w (T (β i)) = PadicInt.toZModPow k (L (β i)))
    (hx : ∀ c, w (T (x c)) = PadicInt.toZModPow k (L (x c))) (z : F) : w (T z) = PadicInt.toZModPow k (L z) := by
  have hLc : Continuous L := by simpa using hL.1
  let f : F →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk' (fun z => Multiplicative.ofAdd (PadicInt.toZModPow k (L z)))
    fun y z => by rw [hL.2 y trivial z trivial, map_add]; rfl
  let f' : F →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk' (fun z => Multiplicative.ofAdd (w (T z)))
    fun y z => by rw [map_mul, hw]; rfl
  have hf : IsLocallyConstant f := ((isLocallyConstant_toZModPow₄ p k).comp_continuous hLc).comp Multiplicative.ofAdd
  have hf' : IsLocallyConstant f' := hT.comp fun y => Multiplicative.ofAdd (w y)
  have h := locallyConstant_hom_ext_of_generators hM (UniformWeights.CapQ.isPGroup_multiplicative_zmod_pow₅ k) f' f hf' hf (fun i => congrArg Multiplicative.ofAdd (ha i))
    (fun i => congrArg Multiplicative.ofAdd (hb i)) (fun i => congrArg Multiplicative.ofAdd (hx i))
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun h z)

theorem toZModPow_form_eq_zero_of_change_system {g g' : ℕ} {α β : Fin g → F} {α' β' : Fin g' → F} (h : CurveSurfaceGroup.Pre p α β (nil F))
    (h' : rel α' β' (nil F) = 1) {l m l' m' : F → ℤ_[p]} (hl : IsHom p ⊤ l) (hm : IsHom p ⊤ m) (hl' : IsHom p ⊤ l')
    (hm' : IsHom p ⊤ m') (k : ℕ)
    (h0 : PadicInt.toZModPow k (∑ i, (l (α i) * m (β i) - l (β i) * m (α i) +
      (l' (α i) * m' (β i) - l' (β i) * m' (α i)))) = 0) :
    PadicInt.toZModPow k (∑ i, (l (α' i) * m (β' i) - l (β' i) * m (α' i) +
      (l' (α' i) * m' (β' i) - l' (β' i) * m' (α' i)))) = 0 := by
  let A : F → cv_H (ZMod (p ^ k)) := fun z => ⟨PadicInt.toZModPow k (l z), PadicInt.toZModPow k (m z),
    PadicInt.toZModPow k (l' z), PadicInt.toZModPow k (m' z), 0⟩
  obtain ⟨T, ⟨hT, ha, hb, -⟩, -⟩ := h.2 _ (isPGroup_doubleHeisenberg k) (fun i => A (α i)) (fun i => A (β i)) Fin.elim0 (by
    rw [rel_nil_eq_prod_commutators]
    simp only [doubleHeisenberg_commutator, doubleHeisenberg_prod_central, A]
    simp only [map_sum, map_add, map_sub, map_mul] at h0
    rw [h0]
    rfl)
  have k1 := coord_eq_toZModPow_of_generators h T hT (·.a) (fun _ _ => rfl) l hl (fun i => by rw [ha]) (fun i => by rw [hb]) (·.elim0)
  have k2 := coord_eq_toZModPow_of_generators h T hT (·.b) (fun _ _ => rfl) m hm (fun i => by rw [ha]) (fun i => by rw [hb]) (·.elim0)
  have k3 := coord_eq_toZModPow_of_generators h T hT (·.a') (fun _ _ => rfl) l' hl' (fun i => by rw [ha]) (fun i => by rw [hb]) (·.elim0)
  have k4 := coord_eq_toZModPow_of_generators h T hT (·.b') (fun _ _ => rfl) m' hm' (fun i => by rw [ha]) (fun i => by rw [hb]) (·.elim0)
  have e := as_rel_map T α' β' (nil F)
  rw [h', map_one, rel_nil_eq_prod_commutators] at e
  simp only [doubleHeisenberg_commutator, doubleHeisenberg_prod_central] at e
  have e2 := congrArg cv_H.c e
  simp only [k1, k2, k3, k4] at e2
  simp only [map_sum, map_add, map_sub, map_mul]
  exact e2.symm

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
