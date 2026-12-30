import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields

@[ext] structure etH (R : Type) where
  x : R
  x' : R
  y : R
  y' : R
  z : R

section
variable {R : Type} [CommRing R]
instance etMul : Mul (etH R) := ⟨fun u v => ⟨u.x + v.x, u.x' + v.x', u.y + v.y, u.y' + v.y', u.z + v.z + u.x * v.y + u.x' * v.y'⟩⟩
instance etOne : One (etH R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance etInv : Inv (etH R) := ⟨fun u => ⟨-u.x, -u.x', -u.y, -u.y', -u.z + u.x * u.y + u.x' * u.y'⟩⟩
theorem et_mul (u v : etH R) : u * v = ⟨u.x + v.x, u.x' + v.x', u.y + v.y, u.y' + v.y', u.z + v.z + u.x * v.y + u.x' * v.y'⟩ := rfl
theorem et_one : (1 : etH R) = ⟨0, 0, 0, 0, 0⟩ := rfl
theorem et_inv (u : etH R) : u⁻¹ = ⟨-u.x, -u.x', -u.y, -u.y', -u.z + u.x * u.y + u.x' * u.y'⟩ := rfl
instance etGroup : Group (etH R) := Group.ofLeftAxioms
  (fun u v w => by simp only [et_mul]; ext <;> simp only <;> ring)
  (fun u => by simp only [et_mul, et_one]; ext <;> simp)
  (fun u => by simp only [et_mul, et_one, et_inv]; ext <;> simp only <;> ring)

def centreInclusion : Multiplicative R →* etH R where
  toFun r := ⟨0, 0, 0, 0, r.toAdd⟩
  map_one' := rfl
  map_mul' r s := by simp [et_mul]

def etP : etH R →* Multiplicative (R × R × R × R) where
  toFun u := Multiplicative.ofAdd (u.x, u.x', u.y, u.y')
  map_one' := rfl
  map_mul' _ _ := rfl

def formOnQuadruples (u v : R × R × R × R) : R := u.1 * v.2.2.1 - v.1 * u.2.2.1 + (u.2.1 * v.2.2.2 - v.2.1 * u.2.2.2)

theorem et_comm (u v : etH R) : u * v * u⁻¹ * v⁻¹ = centreInclusion (Multiplicative.ofAdd (formOnQuadruples (etP u).toAdd (etP v).toAdd)) := by
  simp only [et_mul, et_inv, centreInclusion, etP, formOnQuadruples]
  ext <;> simp <;> ring

theorem et_rel {g : ℕ} (α β : Fin g → etH R) : rel α β = 1 ↔ ∑ i, formOnQuadruples (etP (α i)).toAdd (etP (β i)).toAdd = 0 := by
  have : rel α β = centreInclusion (Multiplicative.ofAdd (∑ i, formOnQuadruples (etP (α i)).toAdd (etP (β i)).toAdd)) := by
    rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn, rel]
    simp only [et_comm]
    rfl
  rw [this]
  constructor
  · intro h
    exact congrArg etH.z h
  · intro h
    rw [h]; rfl

def quintupleCoordinates (R : Type) : etH R ≃ (R × R × R × R × R) where
  toFun u := (u.x, u.x', u.y, u.y', u.z)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end

theorem et_rel_map {G H : Type} [Group G] [Group H] {g : ℕ} (a b : Fin g → G) (t : G →* H) : rel (t ∘ a) (t ∘ b) = t (rel a b) := by
  simp only [rel, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv]

theorem et_rel_comm {G : Type} [CommGroup G] {g : ℕ} (a b : Fin g → G) : rel a b = 1 := by
  simp [rel]

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q}

omit [Fact p.Prime] in
theorem et_uniq (H : IsProPSurfaceGroup p a b) {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t s : Q →* P) (ht : IsLocallyConstant t)
    (hs : IsLocallyConstant s) (ha : t ∘ a = s ∘ a) (hb : t ∘ b = s ∘ b) : t = s :=
  (H.2.2 P hP (s ∘ a) (s ∘ b) (by rw [et_rel_map, H.2.1, map_one])).unique ⟨ht, ha, hb⟩ ⟨hs, rfl, rfl⟩

theorem et_fin (H : IsProPSurfaceGroup p a b) (n : ℕ) (v : Q →* Multiplicative (ZMod (p ^ n) × ZMod (p ^ n) × ZMod (p ^ n) × ZMod (p ^ n)))
    (hv : IsLocallyConstant v) (h0 : ∑ i, formOnQuadruples (v (a i)).toAdd (v (b i)).toAdd = 0) (c : Q →* Q) :
    ∑ i, formOnQuadruples (v (c (a i))).toAdd (v (c (b i))).toAdd = 0 := by
  haveI : Finite (etH (ZMod (p ^ n))) := Finite.of_equiv _ (quintupleCoordinates _).symm
  have hP : IsPGroup p (etH (ZMod (p ^ n))) := IsPGroup.of_card (n := n + (n + (n + (n + n)))) (by
    rw [Nat.card_congr (quintupleCoordinates _)]; simp only [Nat.card_prod, Nat.card_zmod, pow_add])
  let σ : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n) × ZMod (p ^ n) × ZMod (p ^ n)) → etH (ZMod (p ^ n)) :=
    fun u => ⟨u.toAdd.1, u.toAdd.2.1, u.toAdd.2.2.1, u.toAdd.2.2.2, 0⟩
  have hσ : ∀ u, etP (σ u) = u := fun _ => rfl
  obtain ⟨t, ⟨ht, ha, hb⟩, -⟩ := H.2.2 _ hP (fun i => σ (v (a i))) (fun i => σ (v (b i))) ((et_rel _ _).2 h0)
  have e : etP.comp t = v := et_uniq H (hP.of_surjective etP fun u => ⟨σ u, rfl⟩) _ _ (ht.comp etP) hv
    (funext fun i => congrArg etP (congrFun ha i)) (funext fun i => congrArg etP (congrFun hb i))
  have := (et_rel ((t.comp c) ∘ a) ((t.comp c) ∘ b)).1 (by rw [et_rel_map, H.2.1, map_one])
  rw [← e]
  exact this

end FinitelyGeneratedFields
end ProPGrothendieck
