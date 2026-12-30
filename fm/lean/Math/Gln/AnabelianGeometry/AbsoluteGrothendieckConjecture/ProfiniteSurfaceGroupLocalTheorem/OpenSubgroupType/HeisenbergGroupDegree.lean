import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.FreeProfiniteGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveGroupType
noncomputable section

@[ext] structure heisenbergGroup (R : Type) where
  a : R
  b : R
  c : R

section
variable {R : Type} [CommRing R]
instance instMulHeisenbergGroup : Mul (heisenbergGroup R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance instOneHeisenbergGroup : One (heisenbergGroup R) := ⟨⟨0, 0, 0⟩⟩
instance instInvHeisenbergGroup : _root_.Inv (heisenbergGroup R) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩
theorem heisenbergGroup_mul (x y : heisenbergGroup R) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
theorem heisenbergGroup_one : (1 : heisenbergGroup R) = ⟨0, 0, 0⟩ := rfl
theorem heisenbergGroup_inv (x : heisenbergGroup R) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl
instance instGroupHeisenbergGroup : Group (heisenbergGroup R) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp only [heisenbergGroup_mul] <;> ring)
  (fun x => by ext <;> simp only [heisenbergGroup_mul, heisenbergGroup_one] <;> ring)
  (fun x => by ext <;> simp only [heisenbergGroup_mul, heisenbergGroup_one, heisenbergGroup_inv] <;> ring)
instance instFiniteHeisenbergGroup [Finite R] : Finite (heisenbergGroup R) := Finite.of_injective (fun x : heisenbergGroup R => (x.a, x.b, x.c))
  fun x y h => by
    simp only [Prod.mk.injEq] at h
    exact heisenbergGroup.ext h.1 h.2.1 h.2.2

theorem heisenbergGroup_commutator (x y : heisenbergGroup R) : x * y * x⁻¹ * y⁻¹ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  ext <;> simp only [heisenbergGroup_mul, heisenbergGroup_inv] <;> ring

theorem heisenbergGroup_conj_central (x : heisenbergGroup R) (c : R) : x * ⟨0, 0, c⟩ * x⁻¹ = ⟨0, 0, c⟩ := by
  ext <;> simp only [heisenbergGroup_mul, heisenbergGroup_inv] <;> ring

theorem heisenbergGroup_prod_central (n : ℕ) : ∀ f : Fin n → R, (List.ofFn fun i => (⟨0, 0, f i⟩ : heisenbergGroup R)).prod = ⟨0, 0, ∑ i, f i⟩ := by
  induction n with
  | zero => intro f; simp; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
    ext <;> simp [heisenbergGroup_mul]

theorem heisenbergGroup_surface_relation {g n : ℕ} (a b : Fin g → heisenbergGroup R) (c : R) :
    rel a b (fun _ : Fin n => (⟨0, 0, c⟩ : heisenbergGroup R)) =
      ⟨0, 0, ∑ i, ((a i).a * (b i).b - (b i).a * (a i).b) + n * c⟩ := by
  unfold rel
  simp only [heisenbergGroup_commutator]
  rw [heisenbergGroup_prod_central, heisenbergGroup_prod_central n fun _ => c]
  ext <;> simp [heisenbergGroup_mul]
end

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

theorem coord_eq_toZModPow_of_generators₂ {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : PreAll α β x) {k : ℕ} {P : Type} [Group P]
    (T : F →* P) (hT : IsLocallyConstant T) (w : P → ZMod (p ^ k)) (hw : ∀ y z, w (y * z) = w y + w z)
    (L : F → ℤ_[p]) (hLc : Continuous L) (hL : ∀ y z, L (y * z) = L y + L z)
    (ha : ∀ i, w (T (α i)) = PadicInt.toZModPow k (L (α i))) (hb : ∀ i, w (T (β i)) = PadicInt.toZModPow k (L (β i)))
    (hx : ∀ c, w (T (x c)) = PadicInt.toZModPow k (L (x c))) (z : F) : w (T z) = PadicInt.toZModPow k (L z) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let f : F →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk' (fun z => Multiplicative.ofAdd (PadicInt.toZModPow k (L z)))
    fun y z => by rw [hL, map_add]; rfl
  let f' : F →* Multiplicative (ZMod (p ^ k)) := MonoidHom.mk' (fun z => Multiplicative.ofAdd (w (T z)))
    fun y z => by rw [map_mul, hw]; rfl
  have hf : IsLocallyConstant f := ((isLocallyConstant_toZModPow₄ p k).comp_continuous hLc).comp Multiplicative.ofAdd
  have hf' : IsLocallyConstant f' := hT.comp fun y => Multiplicative.ofAdd (w y)
  have h := locallyConstant_hom_ext_marked_surface hM f' f hf' hf (fun i => congrArg Multiplicative.ofAdd (ha i))
    (fun i => congrArg Multiplicative.ofAdd (hb i)) (fun i => congrArg Multiplicative.ofAdd (hx i))
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun h z)

theorem symplectic_sum_subgroup_eq_degree_mul {g g1 M : ℕ} {a b : Fin g → F} {x : F} (h : PreAll a b fun _ : Fin 1 => x) {a1 b1 : Fin g1 → F}
    {y : Fin M → F} (h1 : rel a1 b1 y = 1) (hy : ∀ j, ∃ s : F, y j = s * x * s⁻¹) {L L' : F → ℤ_[p]}
    (c : Continuous L) (c' : Continuous L') (hL : ∀ y z, L (y * z) = L y + L z) (hL' : ∀ y z, L' (y * z) = L' y + L' z)
    (hx : L x = 0) (hx' : L' x = 0) :
    ∑ i, (L (a1 i) * L' (b1 i) - L (b1 i) * L' (a1 i)) = M * ∑ i, (L (a i) * L' (b i) - L (b i) * L' (a i)) := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let A : F → heisenbergGroup (ZMod (p ^ k)) := fun z => ⟨PadicInt.toZModPow k (L z), PadicInt.toZModPow k (L' z), 0⟩
  let ω : ZMod (p ^ k) := ∑ i, ((A (a i)).a * (A (b i)).b - (A (b i)).a * (A (a i)).b)
  obtain ⟨T, ⟨hT, ha, hb, hc⟩, -⟩ := h.2 _ (fun i => A (a i)) (fun i => A (b i)) (fun _ => ⟨0, 0, -ω⟩) (by
    rw [heisenbergGroup_surface_relation, heisenbergGroup_one]
    simp [ω])
  have hc' : T x = ⟨0, 0, -ω⟩ := hc 0
  have k1 := coord_eq_toZModPow_of_generators₂ h T hT (·.a) (fun _ _ => rfl) L c hL (fun i => by rw [ha]) (fun i => by rw [hb])
    (fun _ => by rw [hc', hx, map_zero])
  have k2 := coord_eq_toZModPow_of_generators₂ h T hT (·.b) (fun _ _ => rfl) L' c' hL' (fun i => by rw [ha]) (fun i => by rw [hb])
    (fun _ => by rw [hc', hx', map_zero])
  have e := ProLQuotients.gr_map_rel T a1 b1 y
  have ey : (fun j => T (y j)) = fun _ : Fin M => ⟨0, 0, -ω⟩ := funext fun j => by
    obtain ⟨s, hs⟩ := hy j
    rw [hs, map_mul, map_mul, map_inv, hc', heisenbergGroup_conj_central]
  rw [h1, map_one, ey, heisenbergGroup_surface_relation] at e
  have e2 := congrArg heisenbergGroup.c e
  simp only [k1, k2, heisenbergGroup_one, ω, A] at e2
  simp only [map_sum, map_sub, map_mul, map_natCast]
  linear_combination -e2

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType
