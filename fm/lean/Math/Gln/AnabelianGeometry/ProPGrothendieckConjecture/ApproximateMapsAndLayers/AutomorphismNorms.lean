import Mathlib
noncomputable section
namespace ProPGrothendieck.FieldOfNormsTowers
open Function Set Filter Topology Polynomial
open scoped Classical
def cc (p : ℕ) : ℝ := 1 - 1 / p
section
variable {F : Type} [NormedField F]
def IsRelativelyCloseOfOrder (π : F) (r : ℝ) (a b : F) : Prop := ‖a - b‖ ≤ ‖b‖ * ‖π‖ ^ r
def MeetsEveryResidueClass (T M : Set F) : Prop := ∀ a ∈ M, ‖a‖ ≤ 1 → ∃ c ∈ T, ‖a - c‖ < 1
structure Lc (T : Set F) (M : Subfield F) (π : F) : Prop where
  cp : IsComplete (M : Set F)
  un : π ∈ M ∧ π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ a ∈ M, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖
  rs : T ⊆ M ∧ MeetsEveryResidueClass T M
def HasDenseAlgebraicElements (M : Subfield F) : Prop := Dense {c : F | IsAlgebraic M c}
end
section
variable (k C : Type) [Field k] [NormedField C] [Algebra k C]
def Iso : Subgroup (C ≃ₐ[k] C) where
  carrier := {g | ∀ a, ‖g a‖ = ‖a‖}
  mul_mem' g h a := (g _).trans (h a)
  one_mem' _ := rfl
  inv_mem' {g} h a := by simpa using (h (g⁻¹ a)).symm
def IsometricAut : Type := Iso k C
instance : Group (IsometricAut k C) := inferInstanceAs (Group (Iso k C))
instance : MulSemiringAction (IsometricAut k C) C := inferInstanceAs (MulSemiringAction (Iso k C) C)
instance : TopologicalSpace (IsometricAut k C) := .induced (fun g a => (g • a : C)) inferInstance
variable {C}
theorem norm_Au_smul (g : IsometricAut k C) (a : C) : ‖g • a‖ = ‖a‖ := Subtype.property (p := (· ∈ Iso k C)) g a
theorem Au_smul_algebraMap (g : IsometricAut k C) (c : k) : g • algebraMap k C c = algebraMap k C c := (Subtype.val (p := (· ∈ Iso k C)) g).commutes c
def LaurentSubfield (z : C) : Subfield C := (Subfield.closure (range (algebraMap k C) ∪ {z})).topologicalClosure
def Gd (z : C) : Prop := z ≠ 0 ∧ ‖z‖ < 1 ∧ HasDenseAlgebraicElements (LaurentSubfield k z)
abbrev IsometricStabilizer (z : C) : Subgroup (IsometricAut k C) := MulAction.stabilizer (IsometricAut k C) z
def DiscStabilizer [IsUltrametricDist C] (z : C) (r : ℝ) : Subgroup (IsometricAut k C) where
  carrier := {g | IsRelativelyCloseOfOrder z r (g • z) z}
  mul_mem' {g h} a b := by
    have : (g * h) • z - z = g • (h • z - z) + (g • z - z) := by rw [smul_sub, mul_smul]; ring
    show ‖_‖ ≤ _
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_Au_smul k _ _).trans_le b) a)
  one_mem' := by
    show ‖_‖ ≤ _
    rw [one_smul, sub_self, norm_zero]; positivity
  inv_mem' {g} a := by
    have : g⁻¹ • z - z = g⁻¹ • (-(g • z - z)) := by simp [smul_sub]
    show ‖_‖ ≤ _
    rw [this]
    exact (norm_Au_smul k _ _).trans_le ((norm_neg _).trans_le a)
variable {k} [IsUltrametricDist C]
def io (z : C) (r : ℝ) (g : IsometricAut k C) : ℝ := Real.log (max ‖g • z - z‖ (‖z‖ * ‖z‖ ^ r)) / Real.log ‖z‖ - 1
def mn (W U : Subgroup (IsometricAut k C)) (f : IsometricAut k C → ℝ) : ℝ := (∑ᶠ q : U ⧸ W.subgroupOf U, f q.out) / W.relIndex U
def av (U : Subgroup (IsometricAut k C)) (z : C) (r : ℝ) : ℝ := mn (DiscStabilizer k z r) U (io z r)
def nm (W U : Subgroup (IsometricAut k C)) (a : C) : C := ∏ᶠ q : U ⧸ W.subgroupOf U, (q.out : IsometricAut k C) • a
def IsCompactIsometricSubgroup (U : Subgroup (IsometricAut k C)) : Prop := IsCompact (U : Set (IsometricAut k C))
def IsClosedFiniteIndexIn (W U : Subgroup (IsometricAut k C)) : Prop := W ≤ U ∧ IsClosed (W : Set (IsometricAut k C)) ∧ W.relIndex U ≠ 0
variable (k) in
structure IsDiscRadiusFunction (ρ : C → ℝ → ℝ) : Prop where
  mo : ∀ z, Gd k z → StrictMono (ρ z) ∧ Surjective (ρ z) ∧ ∀ x ≤ 0, ρ z x = x
  nr : ∀ z z' x, Gd k z → Gd k z' → IsRelativelyCloseOfOrder z (ρ z x) z' z → ρ z' x = ρ z x
  radiusEqAverage : ∀ z y x, Gd k z → Gd k y → y ∈ LaurentSubfield k z → ρ y x = av (IsometricStabilizer k y) z (ρ z x)
  eq : ∀ g : IsometricAut k C, ∃ σ : ℝ ≃o ℝ, ∀ z x, Gd k z → ρ (g • z) (σ x) = ρ z x
variable (V : ℝ → Subgroup (IsometricAut k C)) (φ : Subgroup (IsometricAut k C) → ℝ → ℝ)
structure IsFiltrationWithHeights : Prop where
  rh : IsDiscRadiusFunction k fun z => φ (IsometricStabilizer k z)
  vi : ∀ x g, g ∈ V x ↔ ∀ z, Gd k z → g ∈ DiscStabilizer k z (φ (IsometricStabilizer k z) x)
  st : ∀ z x, Gd k z → DiscStabilizer k z (φ (IsometricStabilizer k z) x) = IsometricStabilizer k z ⊔ V x
  iv : ∀ (U : Subgroup (IsometricAut k C)) z, IsCompactIsometricSubgroup U → Gd k z → ∀ g ∈ U, φ (IsometricStabilizer k (g • z)) = φ (IsometricStabilizer k z)
  ht : ∀ U z x, IsCompactIsometricSubgroup U → Gd k z → IsometricStabilizer k z ≤ U ⊔ V x → φ U x = av U z (φ (IsometricStabilizer k z) x)
def IsAdmissibleSubgroup₂ (U : Subgroup (IsometricAut k C)) : Prop := IsCompactIsometricSubgroup U ∧ ∀ x, ∃ z, Gd k z ∧ IsometricStabilizer k z ≤ U ⊔ V x
def ContinuousSubgroupCharacters (M : Type) [AddCommGroup M] (U : Subgroup (IsometricAut k C)) : AddSubgroup (IsometricAut k C → M) where
  carrier := {χ | (∀ g ∈ U, ∀ h ∈ U, χ (g * h) = χ g + χ h) ∧ (∀ g ∉ U, χ g = 0) ∧ ∀ᶠ g in 𝓝 1, χ g = 0}
  add_mem' a b := ⟨fun g hg h hh => by simp only [Pi.add_apply, a.1 g hg h hh, b.1 g hg h hh]; abel, fun g h => by simp [a.2.1 g h, b.2.1 g h], (a.2.2.and b.2.2).mono fun g h => by simp [h.1, h.2]⟩
  zero_mem' := by simp
  neg_mem' a := ⟨fun g hg h hh => by simp only [Pi.neg_apply, a.1 g hg h hh]; abel, fun g h => by simp [a.2.1 g h], a.2.2.mono fun g h => by simp [h]⟩
def CharacterJumpLevels (p : ℕ) (κ : Cardinal) (U : Subgroup (IsometricAut k C)) : Set ℝ :=
  {x | 0 < x ∧ κ ≤ .mk {f : V x → ZMod p | ∃ χ ∈ ContinuousSubgroupCharacters (ZMod p) U, (∀ y > x, ∀ g ∈ V y, χ g = 0) ∧ f = fun g => χ g.1}}
end
structure IsAmbientField (k C : Type) [Field k] [NormedField C] [Algebra k C] : Prop where
  tv : ∀ c : k, ‖algebraMap k C c‖ ≤ 1
  ex : ∃ z : C, Gd k z
def ForallUltrametricFields (R : ∀ (F : Type) [NormedField F] [IsUltrametricDist F], Prop) : Prop := ∀ (F : Type) [NormedField F] [IsUltrametricDist F], R F
def ForallAmbientFields (R : ∀ (p : ℕ) [Fact p.Prime] (k C : Type) [Field k] [NormedField C] [Algebra k C] [IsUltrametricDist C], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k C : Type) [Field k] [CharP k p] [IsAlgClosed k] [NormedField C] [Algebra k C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C], IsAmbientField k C → R p k C
def ForallFiltrationsWithHeights (R : ∀ (p : ℕ) [Fact p.Prime] (k C : Type) [Field k] [NormedField C] [Algebra k C] [IsUltrametricDist C], (ℝ → Subgroup (IsometricAut k C)) → (Subgroup (IsometricAut k C) → ℝ → ℝ) → Prop) : Prop :=
  ForallAmbientFields fun p _ k C _ _ _ _ => ∀ V φ, IsFiltrationWithHeights V φ → R p k C V φ
def ForallFiltrationsAndCardinals (R : ∀ (p : ℕ) [Fact p.Prime] (k C : Type) [Field k] [NormedField C] [Algebra k C] [IsUltrametricDist C], (ℝ → Subgroup (IsometricAut k C)) → (Subgroup (IsometricAut k C) → ℝ → ℝ) → Cardinal.{0} → Prop) : Prop :=
  ForallFiltrationsWithHeights fun p _ k C _ _ _ _ V φ => ∀ κ, Cardinal.aleph0 ≤ κ → κ ≤ .mk k → R p k C V φ κ
end ProPGrothendieck.FieldOfNormsTowers
