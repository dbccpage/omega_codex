import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_ringHom_lift_of_surjective_of_ker_le {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (hf : Function.Surjective f) (g : A →+* C)
    (hk : ∀ a, f a = 0 → g a = 0) : ∃ ψ : B →+* C, ∀ a, ψ (f a) = g a :=
  ⟨f.liftOfSurjective hf ⟨g, fun a ha => hk a ha⟩, fun a => f.liftOfRightInverse_comp_apply _ _ _ a⟩

section
variable {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E]
  {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k}
  {d : Derivation k E E} {r : F → E}

def absValueIntegerSubring (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (L : IntermediateField (Qb p) F) : Subring F where
  carrier := {a | a ∈ L ∧ v a ≤ 1}
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by rw [map_mul]; exact mul_le_one₀ ha.2 (v.nonneg _) hb.2⟩
  one_mem' := ⟨one_mem _, (map_one v).le⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, (na _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩
  neg_mem' := fun ha => ⟨neg_mem ha.1, by rw [v.map_neg]; exact ha.2⟩

theorem mem_absValueIntegerSubring_iff (na : IsNonarchimedean v) {a : F} : a ∈ absValueIntegerSubring v na L ↔ a ∈ L ∧ v a ≤ 1 := Iff.rfl

def absValueResidueHom (na : IsNonarchimedean v) (h : IsResidueFieldOf v D L ρ d r) : absValueIntegerSubring v na L →+* E where
  toFun a := r a.1
  map_one' := by
    have h1 := h.1 1 (one_mem _) 1 (one_mem _) (map_one v).le (map_one v).le
    have n1 : r 1 ≠ 0 := fun e => absurd (h1.2.2.1.1 e) (by rw [map_one]; exact lt_irrefl _)
    have e := h1.2.1
    rw [mul_one] at e
    exact mul_left_cancel₀ n1 (by rw [mul_one]; exact e.symm)
  map_mul' a b := (h.1 a.1 a.2.1 b.1 b.2.1 a.2.2 b.2.2).2.1
  map_zero' := (h.1 0 (zero_mem _) 0 (zero_mem _) (by simp) (by simp)).2.2.1.2 (by simp)
  map_add' a b := (h.1 a.1 a.2.1 b.1 b.2.1 a.2.2 b.2.2).1

theorem absValueResidueHom_apply (na : IsNonarchimedean v) (h : IsResidueFieldOf v D L ρ d r) (a : absValueIntegerSubring v na L) : absValueResidueHom na h a = r a.1 := rfl

theorem absValueResidueHom_surjective (na : IsNonarchimedean v) (h : IsResidueFieldOf v D L ρ d r) : Function.Surjective (absValueResidueHom na h) := fun z => by
  obtain ⟨a, h1, h2, h3⟩ := h.2.2 z
  exact ⟨⟨a, h1, h2⟩, h3⟩

theorem absValueResidueHom_eq_zero_iff (na : IsNonarchimedean v) (h : IsResidueFieldOf v D L ρ d r) (a : absValueIntegerSubring v na L) : absValueResidueHom na h a = 0 ↔ v a.1 < 1 :=
  (h.1 a.1 a.2.1 a.1 a.2.1 a.2.2 a.2.2).2.2.1

theorem exists_const_residue_eq_algebraMap (hρ : IsConstantResidueMap ρ) (h : IsResidueFieldOf v D L ρ d r) (c : k) : ∃ c₀ : Qb p, ‖c₀‖ ≤ 1 ∧ r (algebraMap _ F c₀) = algebraMap k E c := by
  obtain ⟨c₀, h1, rfl⟩ := hρ.2 c
  exact ⟨c₀, h1, h.2.1 c₀ h1⟩
end

section
variable {p : ℕ} [Fact p.Prime] {k F E E' : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] [Field E'] [Algebra k E']
  {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {ρ : Qb p → k}
  {d : Derivation k E E} {r : F → E} {d' : Derivation k E' E'} {r' : F → E'}

theorem exists_algHom_residueField_induced (na : IsNonarchimedean v) (hv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (hρ : IsConstantResidueMap ρ) (h : IsResidueFieldOf v D L ρ d r)
    (h' : IsResidueFieldOf v D L' ρ d' r') (σ : F →+* F) (s1 : ∀ a ∈ L, σ a ∈ L' ∧ v (σ a) = v a)
    (s2 : ∀ c : Qb p, σ (algebraMap _ F c) = algebraMap _ F c) :
    ∃ ψ : E →ₐ[k] E', ∀ a ∈ L, v a ≤ 1 → ψ (r a) = r' (σ a) := by
  let g : absValueIntegerSubring v na L →+* E' := (absValueResidueHom na h').comp ((σ.comp (absValueIntegerSubring v na L).subtype).codRestrict (absValueIntegerSubring v na L')
    fun a => ⟨(s1 a.1 a.2.1).1, (s1 a.1 a.2.1).2.le.trans a.2.2⟩)
  obtain ⟨ψ, hψ⟩ := exists_ringHom_lift_of_surjective_of_ker_le (absValueResidueHom na h) (absValueResidueHom_surjective na h) g fun a ha => by
    refine (absValueResidueHom_eq_zero_iff na h' _).2 ?_
    show v (σ a.1) < 1
    rw [(s1 a.1 a.2.1).2]
    exact (absValueResidueHom_eq_zero_iff na h a).1 ha
  have key : ∀ a ∈ L, v a ≤ 1 → ψ (r a) = r' (σ a) := fun a h1 h2 => hψ ⟨a, h1, h2⟩
  refine ⟨{ ψ with commutes' := fun c => ?_ }, key⟩
  obtain ⟨c₀, h1, rfl⟩ := hρ.2 c
  show ψ (algebraMap k E (ρ c₀)) = algebraMap k E' (ρ c₀)
  rw [← h.2.1 c₀ h1, key _ (L.algebraMap_mem c₀) (by rw [hv]; exact h1), s2, h'.2.1 c₀ h1]
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
