import Mathlib
noncomputable section
open Classical Pointwise ComplexOrder
namespace PadicSections.G.FunctionFieldLanglands.DoubleCosetMass
variable {G : Type} [Group G] {Om : Type} [Field Om] (Γ J : Subgroup G)
abbrev DoubleCosetQuotient₃ := Quot fun g g' : G => ∃ γ ∈ Γ, ∃ h ∈ J, g' = γ * g * h
def DoubleCosetStabilizer (g : G) : Type := {γ : Γ // g⁻¹ * γ * g ∈ J}
def ms (f : G → Om) : Om := ∑ᶠ c : DoubleCosetQuotient₃ Γ J, f (Quot.out c) / (Nat.card (DoubleCosetStabilizer Γ J (Quot.out c)) : Om)
def IsBiInvariant₂ (f : G → Om) : Prop := ∀ g, ∀ γ ∈ Γ, ∀ h ∈ J, f (γ * g * h) = f g
def HasFiniteDoubleCosetSupport (f : G → Om) : Prop := IsBiInvariant₂ Γ J f ∧ {c : DoubleCosetQuotient₃ Γ J | f (Quot.out c) ≠ 0}.Finite ∧ ∀ g, f g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g)
def po (Δ : Subgroup G) (f : G → Om) (g : G) : Om := ∑ᶠ c : Γ ⧸ Δ.subgroupOf Γ, f (((Quotient.out c)⁻¹ : Γ) * g)
def hk (Y : Set G) (f : G → Om) (g : G) : Om := ∑ᶠ (c : G ⧸ J) (_ : Quotient.out c ∈ Y), f (g * Quotient.out c)
def ForAllSubgroupPairs (Q : ∀ (G Om : Type) [Group G] [Field Om], Subgroup G → Subgroup G → Prop) : Prop := ∀ (G Om : Type) [Group G] [Field Om] [CharZero Om] (Γ J : Subgroup G), Q G Om Γ J
def M0 : Prop := ForAllSubgroupPairs fun G Om _ _ Γ J => ∀ f f' : G → Om, HasFiniteDoubleCosetSupport Γ J f → (HasFiniteDoubleCosetSupport Γ J f' → HasFiniteDoubleCosetSupport Γ J (f + f') ∧ ms Γ J (f + f') = ms Γ J f + ms Γ J f') ∧ (IsBiInvariant₂ Γ J f' → HasFiniteDoubleCosetSupport Γ J (f * f')) ∧
  (∀ c : Om, ms Γ J (c • f) = c * ms Γ J f) ∧ ∀ x y : G, HasFiniteDoubleCosetSupport (MulAut.conj x • Γ) (MulAut.conj y • J) (fun g => f (x⁻¹ * g * y)) ∧
    ms (MulAut.conj x • Γ) (MulAut.conj y • J) (fun g => f (x⁻¹ * g * y)) = ms Γ J f
def MassUnfolding : Prop := ForAllSubgroupPairs fun G Om _ _ Γ J => ∀ Δ ≤ Γ, ∀ f : G → Om, IsBiInvariant₂ Δ J f → (∀ g, f g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g)) →
  (HasFiniteDoubleCosetSupport Δ J f ↔ {c : DoubleCosetQuotient₃ Γ J | ∃ γ ∈ Γ, f (γ * Quot.out c) ≠ 0}.Finite ∧ ∀ g, {c : Γ ⧸ Δ.subgroupOf Γ | f (((Quotient.out c)⁻¹ : Γ) * g) ≠ 0}.Finite) ∧
  (HasFiniteDoubleCosetSupport Δ J f → HasFiniteDoubleCosetSupport Γ J (po Γ Δ f) ∧ ms Γ J (po Γ Δ f) = ms Δ J f) ∧ (HasFiniteDoubleCosetSupport Γ J f → ∃ f₀, HasFiniteDoubleCosetSupport Δ J f₀ ∧ po Γ Δ f₀ = f ∧ ∀ g, f₀ g ≠ 0 → f g ≠ 0)
def MassLevelChange : Prop := ForAllSubgroupPairs fun G Om _ _ Γ J => ∀ J' ≤ J, J'.relIndex J ≠ 0 → ∀ f : G → Om, (HasFiniteDoubleCosetSupport Γ J f → HasFiniteDoubleCosetSupport Γ J' f ∧ ms Γ J' f = J'.relIndex J * ms Γ J f) ∧
  (HasFiniteDoubleCosetSupport Γ J' f → HasFiniteDoubleCosetSupport Γ J (hk J' J f) ∧ ms Γ J (hk J' J f) = ms Γ J' f)
def MassHeckeAdjoint : Prop := ForAllSubgroupPairs fun G Om _ _ Γ J => ∀ (Y : Set G) (f f' : G → Om), (∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y) → {c : G ⧸ J | Quotient.out c ∈ Y ∪ Y⁻¹}.Finite →
  HasFiniteDoubleCosetSupport Γ J f → IsBiInvariant₂ Γ J f' → HasFiniteDoubleCosetSupport Γ J (hk J Y⁻¹ f) ∧ ms Γ J (f * hk J Y f') = ms Γ J (hk J Y⁻¹ f * f')
def MassOrbitDecomposition : Prop := ForAllSubgroupPairs fun G Om _ _ Γ J => ∀ H, Γ ≤ H → ∀ f : G → Om, HasFiniteDoubleCosetSupport Γ J f → ms Γ J f = ∑ᶠ c : DoubleCosetQuotient₃ H J,
  ms (Γ.subgroupOf H) ((MulAut.conj (Quot.out c) • J).subgroupOf H) fun n : H => f (n * Quot.out c)
def NontrivialCharacterMassVanishes : Prop := ForAllSubgroupPairs fun G Om _ _ Γ J => ∀ χ : G →* Om, χ ≠ 1 → HasFiniteDoubleCosetSupport Γ J χ → (∀ x : G, (MulAut.conj x • J).relIndex J ≠ 0) → ms Γ J χ = 0
def CommutingNormalRationalMatrices : Prop := ∀ (X I Om : Type) [Fintype X] [Field Om] [CharZero Om] [IsAlgClosed Om] (w : X → ℚ) (U : Submodule ℚ (X → ℚ)) (T T' : I → Matrix X X ℤ), (∀ x, 0 < w x) →
  (∀ i, ∀ u ∈ U, ((T i).map (↑)).mulVec u ∈ U ∧ ((T' i).map (↑)).mulVec u ∈ U ∧ ∀ j, ((T i * T j - T j * T i).map (↑)).mulVec u = 0 ∧ ((T i * T' j - T' j * T i).map (↑)).mulVec u = 0) →
  (∀ i x y, w x * T i x y = w y * T' i y x) → ∃ (n : ℕ) (v v' : Fin n → X → Om) (la la' : Fin n → I → Om) (E : IntermediateField ℚ Om), FiniteDimensional ℚ E ∧
    Submodule.span Om (Set.range v) = Submodule.span Om ((fun (u : X → ℚ) x => (u x : Om)) '' (U : Set (X → ℚ))) ∧ ∀ a, v' a ∈ Submodule.span Om (Set.range v) ∧
      (∀ b, ∑ x, (w x : Om) * v a x * v' b x = if a = b then 1 else 0) ∧ ∀ i, la a i ∈ E ∧ IsIntegral ℤ (la a i) ∧
        ((T i).map (↑)).mulVec (v a) = la a i • v a ∧ ((T' i).map (↑)).mulVec (v' a) = la a i • v' a ∧
        ((T' i).map (↑)).mulVec (v a) = la' a i • v a ∧ ∀ e : Om →+* ℂ, (starRingEnd ℂ) (e (la a i)) = e (la' a i)
def RationalSolutionsSpan : Prop := ∀ (X I Om : Type) [Fintype X] [Field Om] [CharZero Om] (r : I → X → ℚ) (f : X → Om), (∀ i, ∑ x, (r i x : Om) * f x = 0) →
  f ∈ Submodule.span Om ((fun (u : X → ℚ) x => (u x : Om)) '' {u : X → ℚ | ∀ i, ∑ x, r i x * u x = 0})
def ps (B : Multiset Om) (n : ℕ) : Om := (B.map (· ^ n)).sum
def RootBoundOfPowerSumBound₂ : Prop := ∀ (B : Multiset ℂ) (C θ : ℝ), 0 ≤ θ → (∀ n, 1 ≤ n → (ps B n).re ≤ C * θ ^ n) → ∀ b ∈ B, ‖b‖ ≤ θ
def PoleOrdersPositiveDefinite : Prop := ∀ (n : ℕ) (B B' : Fin n → Fin n → Multiset ℂ) (q : ℝ), 0 < q → (∀ i j, ∀ b ∈ B i j + B' i j, ‖b‖ ≤ q) →
  (∀ m, 1 ≤ m → (Matrix.of fun i j => ps (B' i j) m - ps (B i j) m).PosSemidef) → ∀ c : Fin n → Circle,
    (Matrix.of fun i j => ((B' i j).count (q * (c i / c j : Circle) : ℂ) : ℂ) - (B i j).count (q * (c i / c j : Circle) : ℂ)).PosSemidef
def EventuallyPeriodicSeriesProperty : Prop := ∀ (Om : Type) [Field Om] [CharZero Om] [IsAlgClosed Om] (L : PowerSeries Om) (p : ℕ → Om) (q : Om) (e d₀ : ℕ), q ≠ 0 → 1 ≤ e → PowerSeries.constantCoeff L = 1 → (∀ d, p (d + e) = p d) →
  (∀ d, d₀ ≤ d → PowerSeries.coeff d L = q ^ d * p d) → ∃ B B' : Multiset Om, 0 ∉ B ∧ B'.Nodup ∧ (∀ b ∈ B', b ∉ B) ∧
    (∀ c, q * c ∈ B' ↔ c ^ e = 1 ∧ ∑ d ∈ Finset.range e, p d / c ^ d ≠ 0) ∧
    PowerSeries.X * PowerSeries.derivative (R := Om) L = L * PowerSeries.mk fun m => if m = 0 then 0 else ps B' m - ps B m
end PadicSections.G.FunctionFieldLanglands.DoubleCosetMass
