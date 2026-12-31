import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace Kal
variable (l : ℕ) [Fact l.Prime]
abbrev Kb : Type := PadicAlgCl l
abbrev Tor (T : Type) [AddCommGroup T] : Type := CommGroup.primaryComponent (AddChar T (Kb l)) l
variable {l} {T T' : Type} [AddCommGroup T] [AddCommGroup T']
def Bd (L : IntermediateField ℚ_[l] (Kb l)) (c : ℝ) (f : Tor l T → Kb l) : Prop :=
  ∀ m : ℕ, ∃ P : T →₀ Kb l, (∀ a, P a ∈ L ∧ ‖P a‖ ≤ c) ∧ ∀ t : Tor l T, t ^ l ^ m = 1 → f t = P.sum fun a x => x * t.1 a
variable (l T) in
def BoundedTorsionFunctionSet : Set (Tor l T → Kb l) := {f | ∃ (L : IntermediateField ℚ_[l] (Kb l)) (c : ℝ), FiniteDimensional ℚ_[l] L ∧ Bd L c f}
variable (l T) in
def BoundedTorsionFunctionAlgebra : Subalgebra (Kb l) (Tor l T → Kb l) := Algebra.adjoin (Kb l) (BoundedTorsionFunctionSet l T)
def pb (φ : T →+ T') (ψ : Tor l T) (t : Tor l T') : Tor l T := ψ * ⟨t.1.compAddMonoidHom φ, by
    obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.1 t.2
    exact CommGroup.mem_primaryComponent.2 ⟨k, by ext a; simpa using DFunLike.congr_fun hk (φ a)⟩⟩
def Ser (f : Tor l ℤ_[l] → Kb l) (F : PowerSeries (Kb l)) : Prop :=
  (∃ c : ℝ, ∀ n, ‖PowerSeries.coeff n F‖ ≤ c) ∧ ∀ t, HasSum (fun n => PowerSeries.coeff n F * (t.1 1 - 1) ^ n) (f t)
open Classical in
def cf (f : Tor l T → Kb l) (t : Tor l T) (e : T →+ ℤ_[l]) : PowerSeries (Kb l) :=
  if h : ∃ F, Ser (f ∘ pb e t) F then h.choose else 0
def VanishesToOrderAt (f : Tor l T → Kb l) (t : Tor l T) (k : ℕ) : Prop := ∀ e, ∀ j < k, PowerSeries.coeff j (cf f t e) = 0
def cnt (Z : Set (Tor l T)) (m : ℕ) : ℕ := {t | t ∈ Z ∧ t ^ l ^ m = 1}.ncard
def IsSparseTorsionSet (i : ℕ) (Z : Set (Tor l T)) : Prop := ∃ D : ℕ, ∀ m, cnt Z m * l ^ (i * m) ≤ D * cnt (Set.univ : Set (Tor l T)) m
def Prim {J : Type} (f : J → BoundedTorsionFunctionAlgebra l T) : Prop := ∀ a b : BoundedTorsionFunctionAlgebra l T, (∀ j, b ∣ a * f j) → b ∣ a
def Hyp (y : T) (z : Kb l) : Prop := (∃ e : T →+ ℤ_[l], e y = 1) ∧ ∃ m : ℕ, z ^ l ^ m = 1
def IsWeilNumberOfWeight (x : Kb l) (p : ℕ) (w : ℤ) : Prop := IsAlgebraic ℚ x ∧ ∀ z ∈ (minpoly ℚ x).rootSet ℂ, ‖z‖ ^ 2 = (p : ℝ) ^ w
def CharactersDeterminedByWeight (l : ℕ) [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] (Fr : G → ℕ → Prop) : Prop :=
  (∀ g p, Fr g p → p.Prime) ∧ ∀ G' : Subgroup G, IsOpen (G' : Set G) → (∃ g ∈ G', ∃ p, Fr g p) ∧ ∃ (g₀ : G') (q : ℕ), 2 ≤ q ∧
    ∀ (ψ : G' →* Kb l) (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → Continuous ψ → (∀ g, ψ g ∈ L) →
    ∀ w : ℤ, (∀ (g : G') p, Fr g p → IsWeilNumberOfWeight (ψ g) p w) → ∃ M : ℕ, 1 ≤ M ∧ ψ g₀ ^ (2 * M) = (q : Kb l) ^ (w * M)

def BoundedFunctionsClosedAddMul : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T], ∀ f ∈ BoundedTorsionFunctionAlgebra l T, f ∈ BoundedTorsionFunctionSet l T
def AdditiveGroupProposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (T T' : Type) [AddCommGroup T] [AddCommGroup T'], (∀ a : T, (fun t : Tor l T => t.1 a) ∈ BoundedTorsionFunctionAlgebra l T) ∧
  ∀ (φ : T →+ T') ψ, ∀ f ∈ BoundedTorsionFunctionAlgebra l T, f ∘ pb φ ψ ∈ BoundedTorsionFunctionAlgebra l T'
def ConditionAtPrimeL : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] (t : Tor l T) (e : T →+ ℤ_[l]),
  ∃ Φ : BoundedTorsionFunctionAlgebra l T →ₐ[Kb l] PowerSeries (Kb l), (∀ f, Φ f = cf f.1 t e ∧ Ser (f.1 ∘ pb e t) (Φ f) ∧ PowerSeries.coeff 0 (Φ f) = f.1 t) ∧
    ∀ a, PowerSeries.coeff 1 (cf (fun s => s.1 a) t e) = t.1 a * algebraMap ℤ_[l] _ (e a)
def LeadingFormsNoZeroDivisors : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T], IsDomain (BoundedTorsionFunctionAlgebra l T) ∧ (∀ m, cnt (Set.univ : Set (Tor l T)) m = l ^ (Module.finrank ℤ_[l] T * m)) ∧
  ∀ f ∈ BoundedTorsionFunctionAlgebra l T, ∀ t k, VanishesToOrderAt f t k → (fun e => PowerSeries.coeff k (cf f t e)) ∈
    Submodule.span (Kb l) {F : (T →+ ℤ_[l]) → Kb l | ∃ a : Fin k → T, F = fun e => ∏ i, algebraMap ℤ_[l] _ (e (a i))}
def Up {l : ℕ} [Fact l.Prime] {T : Type} [AddCommGroup T] (P : Polynomial (BoundedTorsionFunctionAlgebra l T)) (t : Tor l (T × ℤ_[l])) : Kb l :=
  P.sum fun n a => a.1 (pb (AddMonoidHom.inl T ℤ_[l]) 1 t) * (t.1 (0, 1) - 1) ^ n
def WeierstrassPreparationDivision : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T], ∀ f ∈ BoundedTorsionFunctionAlgebra l (T × ℤ_[l]), f ≠ 0 → ∃ (θ : (T × ℤ_[l]) ≃+ (T × ℤ_[l])) (P : Polynomial (BoundedTorsionFunctionAlgebra l T)) (u : (BoundedTorsionFunctionAlgebra l (T × ℤ_[l]))ˣ),
  P.Monic ∧ (∀ t, f (pb θ.toAddMonoidHom 1 t) = u.1.1 t * Up P t) ∧ ∀ h ∈ BoundedTorsionFunctionAlgebra l (T × ℤ_[l]),
    ∃! qr : BoundedTorsionFunctionAlgebra l (T × ℤ_[l]) × Polynomial (BoundedTorsionFunctionAlgebra l T), qr.2.degree < P.degree ∧ ∀ t, h t = qr.1.1 t * Up P t + Up qr.2 t
def LatticeBoundedFunctionFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T], ∀ f ∈ BoundedTorsionFunctionAlgebra l T, f ≠ 0 → IsSparseTorsionSet 1 {t | f t = 0} ∧ ∃ D, ∀ t, ¬ VanishesToOrderAt f t D
def LatticeBoundedFunctionSecondProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (J : Type) [Finite J] (f : J → BoundedTorsionFunctionAlgebra l T), f ≠ 0 →
  ∃ (h : BoundedTorsionFunctionAlgebra l T) (f' : J → BoundedTorsionFunctionAlgebra l T), (∀ j, f j = h * f' j) ∧ Prim f' ∧ IsSparseTorsionSet 2 {t | ∀ j, (f' j).1 t = 0}
def AuxiliaryStatementEighteen : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (y : T) (z : Kb l), Hyp y z → ∀ f ∈ BoundedTorsionFunctionAlgebra l T, (∀ t : Tor l T, t.1 y = z → f t = 0) →
  ∃ h ∈ BoundedTorsionFunctionAlgebra l T, ∀ t, f t = (t.1 y - z) * h t
def LatticeBoundedFunctionThirdProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T], ∀ f ∈ BoundedTorsionFunctionAlgebra l T, f ≠ 0 → ∃ Y : Finset (T × Kb l), (∀ p ∈ Y, Hyp p.1 p.2) ∧
  ∀ t, f t = 0 → ∃ p ∈ Y, t.1 p.1 = p.2
def SaturatedSubmoduleCoset {l : ℕ} [Fact l.Prime] {T : Type} [AddCommGroup T] [Module ℤ_[l] T] (c : Submodule ℤ_[l] T × Tor l T) : Set (Tor l T) :=
  {t | ∀ a ∈ c.1, t.1 a = c.2.1 a}
def LatticeBoundedFunctionFourthProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (Z : Set (Tor l T)), ∃ Y : Finset (Submodule ℤ_[l] T × Tor l T), (∀ t ∈ Z, ∃ c ∈ Y, t ∈ SaturatedSubmoduleCoset c) ∧
  (∀ c ∈ Y, (∀ a, (l : ℤ_[l]) • a ∈ c.1 → a ∈ c.1) ∧ ∀ f ∈ BoundedTorsionFunctionAlgebra l (T ⧸ c.1),
    (∀ s, pb c.1.mkQ.toAddMonoidHom c.2 s ∈ Z → f s = 0) → f = 0) ∧
  ∀ θ : T ≃+ T, (∀ t, t ∈ Z ↔ pb θ.toAddMonoidHom 1 t ∈ Z) → ∀ c ∈ Y, ∃ c' ∈ Y, ∀ t, t ∈ SaturatedSubmoduleCoset c' ↔ pb θ.toAddMonoidHom 1 t ∈ SaturatedSubmoduleCoset c
def BoundedUnitNorm : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (u : (BoundedTorsionFunctionAlgebra l T)ˣ), ∃ c : ℕ, ∀ m, ∀ᶠ j in Filter.atTop,
  ‖(∏ᶠ t ∈ {t : Tor l T | t ^ l ^ m = 1}, u.1.1 t / u.1.1 1) ^ l ^ j - 1‖ * (l : ℝ) ^ (Module.finrank ℤ_[l] T * m + j) ≤ (l : ℝ) ^ (m + c)
def WeilWeightProperties : Prop := ∀ (l : ℕ) [Fact l.Prime] (p : ℕ), 2 ≤ p → IsWeilNumberOfWeight (p : Kb l) p 2 ∧ ∀ (x y : Kb l) (w w' : ℤ), IsWeilNumberOfWeight x p w →
  (IsWeilNumberOfWeight x p w' → w = w') ∧ (IsWeilNumberOfWeight y p w' → IsWeilNumberOfWeight (x * y) p (w + w')) ∧ IsWeilNumberOfWeight x⁻¹ p (-w) ∧ ∀ j : ℕ, 1 ≤ j → y ^ j = x → w = j * w' → IsWeilNumberOfWeight y p w'
def WeightSumRule : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group G₀]
    [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (π : G →* G₀) (Fr : G₀ → ℕ → Prop), Continuous π →
    IsOpen (π.range : Set G₀) → CharactersDeterminedByWeight l Fr → ∀ (ρ : G →* Multiplicative (AddAut T)) (u : G → (BoundedTorsionFunctionAlgebra l T)ˣ),
    (∀ g h t, (u (g * h)).1.1 t = (u g).1.1 t * (u h).1.1 (pb (Multiplicative.toAdd (ρ g)).toAddMonoidHom 1 t)) → (∀ g, π g = 1 → u g = 1) →
    (∀ t, (Continuous fun g => (u g).1.1 t) ∧ ∃ L : IntermediateField ℚ_[l] (Kb l), FiniteDimensional ℚ_[l] L ∧ ∀ g, (u g).1.1 t ∈ L) →
  ∀ (w : ℤ) (k : Tor l T → ℕ), (∀ g p t (j : ℕ), Fr (π g) p → 1 ≤ j → pb (Multiplicative.toAdd (ρ (g ^ j))).toAddMonoidHom 1 t = t →
      IsWeilNumberOfWeight ((u (g ^ j)).1.1 t) p (j * (w + k t))) →
    ∃ c : ℕ, ∀ m, l ^ (Module.finrank ℤ_[l] T * m) ∣ l ^ (m + c) * ∑ᶠ t ∈ {t : Tor l T | t ^ l ^ m = 1}, k t
end Kal
end G
end PadicSections
