import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.ProLSurfaceGroup.Presentation

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime]

@[ext] structure ClassTwoGroupOrderPowFive where
  x1 : ZMod l
  x2 : ZMod l
  y1 : ZMod l
  y2 : ZMod l
  t : ZMod l

instance fb1_mul : Mul (ClassTwoGroupOrderPowFive l) :=
  ⟨fun a b => ⟨a.x1 + b.x1, a.x2 + b.x2, a.y1 + b.y1 + a.t * b.x1, a.y2 + b.y2 + a.t * b.x2,
    a.t + b.t⟩⟩
instance fb1_one : One (ClassTwoGroupOrderPowFive l) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance fb1_inv : Inv (ClassTwoGroupOrderPowFive l) :=
  ⟨fun a => ⟨-a.x1, -a.x2, -a.y1 + a.t * a.x1, -a.y2 + a.t * a.x2, -a.t⟩⟩

theorem classTwoGroupOrderPowFive_mul_def (a b : ClassTwoGroupOrderPowFive l) : a * b = ⟨a.x1 + b.x1, a.x2 + b.x2,
    a.y1 + b.y1 + a.t * b.x1, a.y2 + b.y2 + a.t * b.x2, a.t + b.t⟩ := rfl
theorem classTwoGroupOrderPowFive_one_def : (1 : ClassTwoGroupOrderPowFive l) = ⟨0, 0, 0, 0, 0⟩ := rfl
theorem classTwoGroupOrderPowFive_inv_def (a : ClassTwoGroupOrderPowFive l) :
    a⁻¹ = ⟨-a.x1, -a.x2, -a.y1 + a.t * a.x1, -a.y2 + a.t * a.x2, -a.t⟩ := rfl

instance fb1_group : Group (ClassTwoGroupOrderPowFive l) :=
  Group.ofLeftAxioms
    (fun a b c => by ext <;> simp only [classTwoGroupOrderPowFive_mul_def] <;> ring)
    (fun a => by ext <;> simp only [classTwoGroupOrderPowFive_mul_def, classTwoGroupOrderPowFive_one_def] <;> ring)
    (fun a => by ext <;> simp only [classTwoGroupOrderPowFive_mul_def, classTwoGroupOrderPowFive_one_def, classTwoGroupOrderPowFive_inv_def] <;> ring)

def classTwoGroupCoordinates : ClassTwoGroupOrderPowFive l ≃ ZMod l × ZMod l × ZMod l × ZMod l × ZMod l where
  toFun a := (a.x1, a.x2, a.y1, a.y2, a.t)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance fb1_finite : Finite (ClassTwoGroupOrderPowFive l) := Finite.of_equiv _ (classTwoGroupCoordinates l).symm

theorem isPGroup_classTwoGroupOrderPowFive : IsPGroup l (ClassTwoGroupOrderPowFive l) := by
  refine IsPGroup.of_card (n := 5) ?_
  rw [Nat.card_congr (classTwoGroupCoordinates l)]
  simp only [Nat.card_prod, Nat.card_zmod]
  ring

def centralPlaneInclusion : Multiplicative (ZMod l × ZMod l) →* ClassTwoGroupOrderPowFive l where
  toFun v := ⟨0, 0, v.toAdd.1, v.toAdd.2, 0⟩
  map_one' := rfl
  map_mul' v w := by ext <;> simp [classTwoGroupOrderPowFive_mul_def]

theorem commutator_eq_centralPlaneInclusion (a b : ClassTwoGroupOrderPowFive l) : a * b * a⁻¹ * b⁻¹ =
    centralPlaneInclusion l (Multiplicative.ofAdd (a.t * b.x1 - b.t * a.x1, a.t * b.x2 - b.t * a.x2)) := by
  show _ = (⟨0, 0, a.t * b.x1 - b.t * a.x1, a.t * b.x2 - b.t * a.x2, 0⟩ : ClassTwoGroupOrderPowFive l)
  ext <;> simp only [classTwoGroupOrderPowFive_mul_def, classTwoGroupOrderPowFive_inv_def] <;> ring

theorem isClosed_comap_of_isLocallyConstant {G P : Type} [Group G] [TopologicalSpace G] [Group P] (t : G →* P)
    (ht : IsLocallyConstant t) (H : Subgroup P) : IsClosed ((H.comap t : Subgroup G) : Set G) :=
  ⟨ht ((H : Set P)ᶜ)⟩

theorem existsCompleteCurveInstance_holds₇ : ExistsCompleteCurveInstance l := by
  intro G _ _ _ _ _ _ hS hc
  obtain ⟨g, a, b, hS⟩ := hS
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, g = m + 1 + 1 := ⟨g - 2, by have := hS.1; omega⟩
  obtain ⟨x, hx⟩ := hc
  obtain ⟨t, h1, h2, h3⟩ := exists_locallyConstant_hom_of_surface_system l hS (ClassTwoGroupOrderPowFive l) (isPGroup_classTwoGroupOrderPowFive l)
    (Fin.cons ⟨1, 0, 0, 0, 0⟩ fun _ => ⟨0, 0, 0, 0, 1⟩) (Fin.cons ⟨0, 1, 0, 0, 0⟩ fun _ => 1) (by
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [commutator_eq_centralPlaneInclusion]
      simp
      rfl)
  have hD : Der G ≤ (centralPlaneInclusion l).range.comap t := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_comap_of_isLocallyConstant t h1 _)
    rw [commutator_def, Subgroup.commutator_le]
    intro u _ v _
    rw [Subgroup.mem_comap, commutatorElement_def]
    simp only [map_mul, map_inv]
    exact ⟨_, (commutator_eq_centralPlaneInclusion l _ _).symm⟩
  have hZ : Der G ≤ (Subgroup.zpowers (t x)).comap t := by
    rw [hx]
    refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_comap_of_isLocallyConstant t h1 _)
    rw [Subgroup.zpowers_le]
    exact Subgroup.mem_zpowers (t x)
  have hxD : x ∈ Der G := by
    rw [hx]; exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)
  obtain ⟨w, hw⟩ := hD hxD
  have hm : ∀ u v : G, ∃ k : ℤ, (k : ZMod l) * w.toAdd.1 = (t u).t * (t v).x1 - (t v).t * (t u).x1 ∧
      (k : ZMod l) * w.toAdd.2 = (t u).t * (t v).x2 - (t v).t * (t u).x2 := by
    intro u v
    have h : u * v * u⁻¹ * v⁻¹ ∈ Der G := Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 (hZ h))
    rw [← hw, ← map_zpow] at hk
    simp only [map_mul, map_inv] at hk
    rw [commutator_eq_centralPlaneInclusion] at hk
    have e1 : (w ^ k).toAdd.1 = _ := congrArg ClassTwoGroupOrderPowFive.y1 hk
    have e2 : (w ^ k).toAdd.2 = _ := congrArg ClassTwoGroupOrderPowFive.y2 hk
    rw [toAdd_zpow] at e1 e2
    refine ⟨k, ?_, ?_⟩
    · rw [← zsmul_eq_mul]; exact e1
    · rw [← zsmul_eq_mul]; exact e2
  obtain ⟨k, k1, k2⟩ := hm (a (Fin.succ 0)) (a 0)
  obtain ⟨n, n1, n2⟩ := hm (a (Fin.succ 0)) (b 0)
  rw [h2, h2] at k1 k2
  rw [h2, h3] at n1 n2
  simp only [Fin.cons_zero, Fin.cons_succ] at k1 k2 n1 n2
  have : (1 : ZMod l) = 0 := by
    linear_combination (-(n : ZMod l) * w.toAdd.2) * k1 - n2 + ((n : ZMod l) * w.toAdd.1) * k2
  exact one_ne_zero this

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
