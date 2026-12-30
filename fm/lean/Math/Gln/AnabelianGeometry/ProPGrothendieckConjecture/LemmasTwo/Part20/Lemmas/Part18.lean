import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open ProPGrothendieck.IR
variable {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] {O : Subgroup Q} (χ : O →* R)
def defectOverFractions (w : O → R) : O × O → FractionRing R := fun q => algebraMap R (FractionRing R) (coboundaryDefect χ w q)
def defectSpace : Submodule (FractionRing R) (O × O → FractionRing R) := Submodule.span _ (defectOverFractions χ '' (ContinuousTwistedCocycles χ : Set (O → R)))
theorem defectOverFractions_smul_add_smul (a b : R) (w w' : O → R) : defectOverFractions χ (a • w + b • w') = algebraMap R (FractionRing R) a • defectOverFractions χ w + algebraMap R (FractionRing R) b • defectOverFractions χ w' :=
  funext fun q => by simp only [defectOverFractions, coboundaryDefect_smul_add_smul, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
theorem defectOverFractions_smul (a : R) (w : O → R) : defectOverFractions χ (a • w) = algebraMap R (FractionRing R) a • defectOverFractions χ w := by
  have := defectOverFractions_smul_add_smul χ a 0 w w
  rwa [zero_smul, add_zero, map_zero, zero_smul, add_zero] at this
theorem exists_smul_eq_defectOverFractions {v : O × O → FractionRing R} (h : v ∈ defectSpace χ) : ∃ w ∈ ContinuousTwistedCocycles χ, ∃ l : R, l ≠ 0 ∧ algebraMap R (FractionRing R) l • v = defectOverFractions χ w := by
  induction h using Submodule.span_induction with
  | mem v h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨w, hw, 1, one_ne_zero, by rw [map_one, one_smul]⟩
  | zero => exact ⟨0, zero_mem _, 1, one_ne_zero, by rw [smul_zero]; exact funext fun q => by simp [defectOverFractions, coboundaryDefect]⟩
  | add v v' _ _ i i' =>
    obtain ⟨w, hw, l, l0, e⟩ := i
    obtain ⟨w', hw', l', l0', e'⟩ := i'
    refine ⟨l' • w + l • w', add_mem (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ hw'), l * l', mul_ne_zero l0 l0', ?_⟩
    rw [defectOverFractions_smul_add_smul, ← e, ← e', map_mul, smul_add, smul_smul, smul_smul, mul_comm (algebraMap R _ l')]
  | smul f v _ i =>
    obtain ⟨w, hw, l, l0, e⟩ := i
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) f
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hb
    refine ⟨a • w, Submodule.smul_mem _ _ hw, b * l, mul_ne_zero (nonZeroDivisors.ne_zero hb) l0, ?_⟩
    rw [defectOverFractions_smul, ← e, smul_smul, smul_smul, map_mul]
    congr 1
    field_simp
def cocycleClass₂ (w : O → R) (h : w ∈ ContinuousTwistedCocycles χ) : defectSpace χ := ⟨defectOverFractions χ w, Submodule.subset_span ⟨w, h, rfl⟩⟩
def defectsVanishingOn (𝓐 : Set (Subgroup Q)) : Submodule (FractionRing R) (defectSpace χ) where
  carrier := {v | ∀ A ∈ 𝓐, ∀ y z : O, y.1 ∈ A → z.1 ∈ A → v.1 (y, z) = 0}
  add_mem' {a b} ha hb A m y z hy hz := by
    show a.1 (y, z) + b.1 (y, z) = 0
    rw [ha A m y z hy hz, hb A m y z hy hz, add_zero]
  zero_mem' _ _ _ _ _ _ := rfl
  smul_mem' c a ha A m y z hy hz := by
    show c * a.1 (y, z) = 0
    rw [ha A m y z hy hz, mul_zero]
variable {χ}
theorem cocycleClass_mem_defectsVanishingOn {𝓐 : Set (Subgroup Q)} {w : O → R} (h : w ∈ MemberwiseBoundingCocycles χ 𝓐) : cocycleClass₂ χ w (mem_memberwiseBoundingCocycles_iff.1 h).1 ∈ defectsVanishingOn χ 𝓐 := fun A m y z hy hz => by
  show algebraMap R (FractionRing R) (coboundaryDefect χ w (y, z)) = 0
  rw [(mem_memberwiseBoundingCocycles_iff.1 h).2 A m y z hy hz, map_zero]
theorem mem_boundingCocycles_of_mem_defectsVanishingOn {𝓐 : Set (Subgroup Q)} {w : O → R} {v : defectSpace χ} (hv : v ∈ defectsVanishingOn χ 𝓐) (hw : w ∈ ContinuousTwistedCocycles χ) {l : R} (e : algebraMap R (FractionRing R) l • v.1 = defectOverFractions χ w) : w ∈ MemberwiseBoundingCocycles χ 𝓐 :=
  mem_memberwiseBoundingCocycles_iff.2 ⟨hw, fun A m y z hy hz => by
    have := congrFun e (y, z)
    rw [Pi.smul_apply, hv A m y z hy hz, smul_zero] at this
    exact (map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))).1 this.symm⟩
theorem eq_inv_smul_cocycleClass_add (v : defectSpace χ) {w a : O → R} {l δ : R} (l0 : l ≠ 0) (δ0 : δ ≠ 0) (e : algebraMap R (FractionRing R) l • v.1 = defectOverFractions χ w) (ha : a ∈ ContinuousTwistedCocycles χ) (hb : δ • w - a ∈ ContinuousTwistedCocycles χ) :
    v = (algebraMap R (FractionRing R) (l * δ))⁻¹ • cocycleClass₂ χ a ha + (algebraMap R (FractionRing R) (l * δ))⁻¹ • cocycleClass₂ χ (δ • w - a) hb := by
  have i := IsFractionRing.injective R (FractionRing R)
  have h1 : defectOverFractions χ a + defectOverFractions χ (δ • w - a) = algebraMap R (FractionRing R) δ • defectOverFractions χ w := by
    have := defectOverFractions_smul_add_smul χ δ (-1) w a
    rw [neg_one_smul, ← sub_eq_add_neg, map_neg, map_one, neg_one_smul] at this
    rw [this]; abel
  refine Subtype.ext ?_
  show v.1 = _ • defectOverFractions χ a + _ • defectOverFractions χ (δ • w - a)
  rw [← smul_add, h1, ← e, smul_smul, smul_smul, map_mul, mul_assoc, mul_comm (algebraMap R _ δ), inv_mul_cancel₀ (mul_ne_zero ((map_ne_zero_iff _ i).2 l0) ((map_ne_zero_iff _ i).2 δ0)), one_smul]
variable (χ) in
theorem finite_range_boundingCocycles_of_compatible {I n : Type} [Fintype n] (ρ : n → O × O → R) (co : (O → R) → n → R) (fd : ∀ w ∈ ContinuousTwistedCocycles χ, ∀ q, coboundaryDefect χ w q = ∑ i, co w i * ρ i q)
    (𝓓 𝓥 : I → Set (Subgroup Q)) (hZ : ∀ i, meetInCoboundaries χ (𝓓 i) (𝓥 i)) (hD : ∀ i, splitsUpToFactor χ ∅ (𝓓 i) (𝓥 i)) (hA : ∀ i j, splitsUpToFactor χ (𝓓 i) (𝓓 j) (𝓥 j)) (hB : ∀ i j, splitsUpToFactor χ (𝓥 i) (𝓓 j) (𝓥 j)) :
    (Set.range fun i => (MemberwiseBoundingCocycles χ (𝓓 i), MemberwiseBoundingCocycles χ (𝓥 i))).Finite := by
  have : FiniteDimensional (FractionRing R) (defectSpace χ) := by
    have := FiniteDimensional.span_of_finite (FractionRing R) (Set.finite_range fun i : n => (fun q => algebraMap R (FractionRing R) (ρ i q)))
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span _ (Set.range fun i : n => (fun q => algebraMap R (FractionRing R) (ρ i q)))) (Submodule.span_le.2 ?_)
    rintro _ ⟨w, hw, rfl⟩
    rw [show defectOverFractions χ w = ∑ i, algebraMap R (FractionRing R) (co w i) • (fun q => algebraMap R (FractionRing R) (ρ i q)) from funext fun q => by
      rw [Finset.sum_apply]; simp only [defectOverFractions, fd w hw q, map_sum, map_mul, Pi.smul_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have key : ∀ 𝓧 𝓓' 𝓥' : Set (Subgroup Q), splitsUpToFactor χ 𝓧 𝓓' 𝓥' → defectsVanishingOn χ 𝓧 ≤ (defectsVanishingOn χ 𝓧 ⊓ defectsVanishingOn χ 𝓓') ⊔ (defectsVanishingOn χ 𝓧 ⊓ defectsVanishingOn χ 𝓥') := by
    rintro 𝓧 𝓓' 𝓥' ⟨δ, δ0, H⟩ v hv
    obtain ⟨w, hw, l, l0, e⟩ := exists_smul_eq_defectOverFractions χ v.2
    obtain ⟨a, ha, hb⟩ := H w (mem_boundingCocycles_of_mem_defectsVanishingOn hv hw e)
    rw [eq_inv_smul_cocycleClass_add v l0 δ0 e (mem_memberwiseBoundingCocycles_iff.1 ha.1).1 (mem_memberwiseBoundingCocycles_iff.1 hb.1).1]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨cocycleClass_mem_defectsVanishingOn ha.2, cocycleClass_mem_defectsVanishingOn ha.1⟩) (Submodule.smul_mem _ _ ⟨cocycleClass_mem_defectsVanishingOn hb.2, cocycleClass_mem_defectsVanishingOn hb.1⟩)
  have top : defectsVanishingOn χ (∅ : Set (Subgroup Q)) = ⊤ := top_le_iff.1 fun v _ A m => (Set.notMem_empty A m).elim
  have fin := finite_range_compatible_splittings (fun i => defectsVanishingOn χ (𝓓 i)) (fun i => defectsVanishingOn χ (𝓥 i)) (fun i => ⟨Submodule.disjoint_def.2 fun v h2 h1 => ?_, ?_⟩) fun i j => ⟨key _ _ _ (hA i j), key _ _ _ (hB i j)⟩
  · refine (fin.image fun X => ({w | ∃ h : w ∈ ContinuousTwistedCocycles χ, cocycleClass₂ χ w h ∈ X.1}, {w | ∃ h : w ∈ ContinuousTwistedCocycles χ, cocycleClass₂ χ w h ∈ X.2})).subset ?_
    have eq : ∀ 𝓐 : Set (Subgroup Q), {w | ∃ h : w ∈ ContinuousTwistedCocycles χ, cocycleClass₂ χ w h ∈ defectsVanishingOn χ 𝓐} = MemberwiseBoundingCocycles χ 𝓐 := fun 𝓐 => Set.ext fun w =>
      ⟨fun ⟨h, m⟩ => mem_boundingCocycles_of_mem_defectsVanishingOn (l := 1) m h (by rw [map_one, one_smul]; rfl), fun h => ⟨(mem_memberwiseBoundingCocycles_iff.1 h).1, cocycleClass_mem_defectsVanishingOn h⟩⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, Prod.ext (eq _) (eq _)⟩
  · obtain ⟨w, hw, l, l0, e⟩ := exists_smul_eq_defectOverFractions χ v.2
    have z : defectOverFractions χ w = 0 := funext fun q => by
      show algebraMap R (FractionRing R) _ = 0
      rw [hZ i w ⟨mem_boundingCocycles_of_mem_defectsVanishingOn h1 hw e, mem_boundingCocycles_of_mem_defectsVanishingOn h2 hw e⟩ q, map_zero]
    rw [z] at e
    exact Subtype.ext ((smul_eq_zero.1 e).resolve_left ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 l0))
  · have k := key _ _ _ (hD i)
    rw [top, top_inf_eq, top_inf_eq, sup_comm] at k
    exact codisjoint_iff_le_sup.2 k
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
