import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.ReductionPart01


open Matrix

namespace PadicSections
namespace B

def L9RepO (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])) : Prop :=
  p ≠ 2 ∧ ∃ (q m : ℕ), q.Prime ∧ q ≠ 2 ∧ q ≠ p ∧ 1 ≤ m ∧ ((p : ZMod q) = -1) ∧
  ∃ (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p) (P : Subgroup Γ) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    Dt ^ (q ^ m) = 1 ∧ (∀ γ, Dt * ρ γ = ρ γ * Dt) ∧ IsPrimitiveRoot ζ (q ^ m) ∧
    (∀ (j : ZMod (q ^ m)) (i : Fin d), IsUnit j → PadicAlgClMatrix Dt *ᵥ w j i = ζ ^ j.val • w j i) ∧
    (∀ (j : ZMod (q ^ m)) (i : Fin d), IsUnit j → ∀ σ : P,
      PadicAlgClMatrix (ρ σ) *ᵥ w j i = ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • w j i) ∧
    LinearIndependent (PadicAlgCl p)
      (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2) ∧
    (∀ j : ZMod (q ^ m), IsUnit j → ∀ v, PadicAlgClMatrix Dt *ᵥ v = ζ ^ j.val • v →
      v ∈ Submodule.span (PadicAlgCl p) (Set.range (w j))) ∧
    (∀ u ∈ Wl, L9_ext u ∈ Submodule.span (PadicAlgCl p)
      (Set.range fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2)) ∧
    (∀ γ, ∀ u ∈ Wl, ρ γ *ᵥ u ∈ Wl) ∧ Wl ≠ ⊥ ∧
    (∀ j : ZMod (q ^ m), IsUnit j → ∀ i i' : Fin d, i ≠ i' → ∃ σ : P, (κ i σ) ^ j.val ≠ (κ i' σ) ^ j.val) ∧
    (∀ i σ, (κ i σ) ^ (q ^ m) = 1) ∧
    (∀ (i : Fin d) (j : ZMod (q ^ m)), IsUnit j → ∃ (σ : P) (r : ℕ),
      IsPrimitiveRoot (((κ i σ ^ j.val : (PadicAlgCl p)ˣ)) : PadicAlgCl p) (q ^ r) ∧
        3 ≤ orderOf (p : ZMod (q ^ r))) ∧
  ∃ (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : Γ →* ℤ_[p]ˣ),
    (∀ x, x ≠ 0 → ∃ y, x ⬝ᵥ (B *ᵥ y) ≠ 0) ∧
    (∀ γ x y, (PadicAlgClMatrix (ρ γ) *ᵥ x) ⬝ᵥ (B *ᵥ (PadicAlgClMatrix (ρ γ) *ᵥ y)) =
      L9_toΩ (χ γ : ℤ_[p]) * (x ⬝ᵥ (B *ᵥ y))) ∧
    (∀ x y, (PadicAlgClMatrix Dt *ᵥ x) ⬝ᵥ (B *ᵥ (PadicAlgClMatrix Dt *ᵥ y)) = x ⬝ᵥ (B *ᵥ y)) ∧
    (∀ σ : P, χ σ = 1) ∧
    (∃ h : Γ, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) ∧ (∃ l : ℕ, l.Prime ∧ (χ h : ℤ_[p]) = l) ∧
      ∃ Q : Polynomial ℤ, (ρ h).charpoly = Q.map (Int.castRingHom ℤ_[p])) ∧
    (∀ h : Γ, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) → ∃ A, IsFirstOrderLogarithm ρ h A) ∧
    ∃ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ z : PadicAlgCl p, z ^ (q ^ m) = 1 → τ z = z ^ p

def InnerRankGeThreeNonscalarOdd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])), L9RepO p g Γ ρ Wl →
    (∃ u : Fin 3 → (Fin g × Bool → ℤ_[p]), (∀ k, u k ∈ Wl) ∧ LinearIndependent ℤ_[p] u) ∧
    ∀ (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (c : ℤ_[p]), c ≠ 0 →
      (∀ u ∈ Wl, A₀ *ᵥ u = c • u) →
      ∃ (h₁ : Γ) (A₁ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₁ A₁ ∧
        ∃ u ∈ Wl, LinearIndependent ℤ_[p] ![A₀ *ᵥ u, A₁ *ᵥ u]

def InnerModuleDataOdd (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    (x : Fin g × Bool → Fg) (k : Type) [Field k] (α' : AbsGaloisGroup k →* MulAut Fg) : Prop :=
  ∃ (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
    (∀ γ f, ab (α' γ f) = ρ γ *ᵥ ab f) ∧
  ∃ Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p]), (∀ u ∈ Wl, IsInnerAtSecondStep α' ab u) ∧
    L9RepO p g (AbsGaloisGroup k) ρ Wl ∧
  ∃ (h₀ : AbsGaloisGroup k) (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₀ A₀ ∧
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u ∈ Wl, A₀ *ᵥ u = c • u

theorem limitActionModuleData_of_innerModuleDataOdd (h93 : InnerRankGeThreeNonscalarOdd) (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg]
    [TopologicalSpace Fg] (x : Fin g × Bool → Fg) (k : Type) [Field k]
    (α' : AbsGaloisGroup k →* MulAut Fg) (h : InnerModuleDataOdd p g Fg x k α') : LimitActionModuleData p g Fg x k α' := by
  obtain ⟨ab, ρ, h1, h2, h3, h4, Wl, h5, hR, h₀, A₀, hA₀, c, hc, hcs⟩ := h
  obtain ⟨hrk, hns⟩ := h93 p g (AbsGaloisGroup k) ρ Wl hR
  obtain ⟨h₁, A₁, hA₁, u, hu, hind⟩ := hns A₀ c hc hcs
  refine ⟨ab, ρ, h1, h2, h3, h4, Wl, h5, hrk, ![h₀, h₁], ![A₀, A₁], ?_, ⟨c, hc, hcs⟩, ⟨u, hu, ?_⟩⟩
  · intro i
    fin_cases i
    · exact hA₀
    · exact hA₁
  · simpa using hind

theorem arithStage_of_innerModuleDataOdd (h84 : InnerModuleRankThreePencil) (h93 : InnerRankGeThreeNonscalarOdd) (h : ArithShape InnerModuleDataOdd) :
    ArithStage :=
  arithStage_of_limitActionModuleData h84 (ArithShape.mono (fun p _ g Fg _ _ x k _ α' hK =>
    limitActionModuleData_of_innerModuleDataOdd h93 p g Fg x k α' hK) h)

def InnerThreeIndependentOdd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])), L9RepO p g Γ ρ Wl →
    ∃ u : Fin 3 → (Fin g × Bool → ℤ_[p]), (∀ k, u k ∈ Wl) ∧ LinearIndependent ℤ_[p] u

def InnerNonscalarOdd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])), L9RepO p g Γ ρ Wl →
    ∀ (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (c : ℤ_[p]), c ≠ 0 →
      (∀ u ∈ Wl, A₀ *ᵥ u = c • u) →
      ∃ (h₁ : Γ) (A₁ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₁ A₁ ∧
        ∃ u ∈ Wl, LinearIndependent ℤ_[p] ![A₀ *ᵥ u, A₁ *ᵥ u]

theorem innerRankThreeNonscalarOdd_of_parts (ha : InnerThreeIndependentOdd) (hb : InnerNonscalarOdd) : InnerRankGeThreeNonscalarOdd :=
  fun p _ g Γ _ ρ Wl h => ⟨ha p g Γ ρ Wl h, hb p g Γ ρ Wl h⟩

def L9RepNO (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])) : Prop :=
  p ≠ 2 ∧ ∃ (q m : ℕ), q.Prime ∧ q ≠ 2 ∧ q ≠ p ∧ 1 ≤ m ∧ ((p : ZMod q) = -1) ∧
  ∃ (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p) (P : Subgroup Γ) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    Dt ^ (q ^ m) = 1 ∧ (∀ γ, Dt * ρ γ = ρ γ * Dt) ∧ IsPrimitiveRoot ζ (q ^ m) ∧
    (∀ (j : ZMod (q ^ m)) (i : Fin d), IsUnit j → PadicAlgClMatrix Dt *ᵥ w j i = ζ ^ j.val • w j i) ∧
    (∀ (j : ZMod (q ^ m)) (i : Fin d), IsUnit j → ∀ σ : P,
      PadicAlgClMatrix (ρ σ) *ᵥ w j i = ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • w j i) ∧
    LinearIndependent (PadicAlgCl p)
      (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2) ∧
    (∀ j : ZMod (q ^ m), IsUnit j → ∀ v, PadicAlgClMatrix Dt *ᵥ v = ζ ^ j.val • v →
      v ∈ Submodule.span (PadicAlgCl p) (Set.range (w j))) ∧
    (∀ u ∈ Wl, L9_ext u ∈ Submodule.span (PadicAlgCl p)
      (Set.range fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2)) ∧
    (∀ γ, ∀ u ∈ Wl, ρ γ *ᵥ u ∈ Wl) ∧ Wl ≠ ⊥ ∧
    (∀ j : ZMod (q ^ m), IsUnit j → ∀ i i' : Fin d, i ≠ i' → ∃ σ : P, (κ i σ) ^ j.val ≠ (κ i' σ) ^ j.val) ∧
    (∀ i σ, (κ i σ) ^ (q ^ m) = 1) ∧
    (∀ (i : Fin d) (j : ZMod (q ^ m)), IsUnit j → ∃ (σ : P) (r : ℕ),
      IsPrimitiveRoot (((κ i σ ^ j.val : (PadicAlgCl p)ˣ)) : PadicAlgCl p) (q ^ r) ∧
        3 ≤ orderOf (p : ZMod (q ^ r))) ∧
  ∃ (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : Γ →* ℤ_[p]ˣ),
    (∀ x, x ≠ 0 → ∃ y, x ⬝ᵥ (B *ᵥ y) ≠ 0) ∧
    (∀ γ x y, (PadicAlgClMatrix (ρ γ) *ᵥ x) ⬝ᵥ (B *ᵥ (PadicAlgClMatrix (ρ γ) *ᵥ y)) =
      L9_toΩ (χ γ : ℤ_[p]) * (x ⬝ᵥ (B *ᵥ y))) ∧
    (∀ x y, (PadicAlgClMatrix Dt *ᵥ x) ⬝ᵥ (B *ᵥ (PadicAlgClMatrix Dt *ᵥ y)) = x ⬝ᵥ (B *ᵥ y)) ∧
    (∀ σ : P, χ σ = 1) ∧
    (∀ W' : Submodule ℚ_[p] (Fin g × Bool → ℚ_[p]), W' ≠ ⊥ →
      (∀ γ, ∀ v ∈ W', (ρ γ).map PadicInt.Coe.ringHom *ᵥ v ∈ W') →
      (∀ v ∈ W', Dt.map PadicInt.Coe.ringHom *ᵥ v ∈ W') →
      (∀ h : Γ, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) → ∃ al : ℤ_[p],
        (∀ v ∈ W', (ρ h).map PadicInt.Coe.ringHom *ᵥ v = (al : ℚ_[p]) • v) ∧ al ^ 2 = χ h) →
      False) ∧
    (∀ h : Γ, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) → ∃ A, IsFirstOrderLogarithm ρ h A) ∧
    ∃ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ z : PadicAlgCl p, z ^ (q ^ m) = 1 → τ z = z ^ p

def InnerThreeIndependentWeakOdd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])), L9RepNO p g Γ ρ Wl →
    ∃ u : Fin 3 → (Fin g × Bool → ℤ_[p]), (∀ k, u k ∈ Wl) ∧ LinearIndependent ℤ_[p] u

def InnerNonscalarWeakOdd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])), L9RepNO p g Γ ρ Wl →
    ∀ (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (c : ℤ_[p]), c ≠ 0 →
      (∀ u ∈ Wl, A₀ *ᵥ u = c • u) →
      ∃ (h₁ : Γ) (A₁ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₁ A₁ ∧
        ∃ u ∈ Wl, LinearIndependent ℤ_[p] ![A₀ *ᵥ u, A₁ *ᵥ u]

def InnerModuleDataWeakOdd (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    (x : Fin g × Bool → Fg) (k : Type) [Field k] (α' : AbsGaloisGroup k →* MulAut Fg) : Prop :=
  ∃ (ab : Fg → (Fin g × Bool → ℤ_[p]))
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
    (∀ γ f, ab (α' γ f) = ρ γ *ᵥ ab f) ∧
  ∃ Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p]), (∀ u ∈ Wl, IsInnerAtSecondStep α' ab u) ∧
    L9RepNO p g (AbsGaloisGroup k) ρ Wl ∧
  ∃ (h₀ : AbsGaloisGroup k) (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₀ A₀ ∧
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u ∈ Wl, A₀ *ᵥ u = c • u

theorem limitActionModuleData_of_innerModuleDataWeakOdd (ha : InnerThreeIndependentWeakOdd) (hb : InnerNonscalarWeakOdd) (p : ℕ) [Fact p.Prime] (g : ℕ)
    (Fg : Type) [Group Fg] [TopologicalSpace Fg] (x : Fin g × Bool → Fg) (k : Type) [Field k]
    (α' : AbsGaloisGroup k →* MulAut Fg) (h : InnerModuleDataWeakOdd p g Fg x k α') : LimitActionModuleData p g Fg x k α' := by
  obtain ⟨ab, ρ, h1, h2, h3, h4, Wl, h5, hR, h₀, A₀, hA₀, c, hc, hcs⟩ := h
  have hrk := ha p g (AbsGaloisGroup k) ρ Wl hR
  obtain ⟨h₁, A₁, hA₁, u, hu, hind⟩ := hb p g (AbsGaloisGroup k) ρ Wl hR A₀ c hc hcs
  refine ⟨ab, ρ, h1, h2, h3, h4, Wl, h5, hrk, ![h₀, h₁], ![A₀, A₁], ?_, ⟨c, hc, hcs⟩, ⟨u, hu, ?_⟩⟩
  · intro i
    fin_cases i
    · exact hA₀
    · exact hA₁
  · simpa using hind

theorem arithStage_of_innerModuleDataWeakOdd (h84 : InnerModuleRankThreePencil) (ha : InnerThreeIndependentWeakOdd) (hb : InnerNonscalarWeakOdd)
    (h : ArithShape InnerModuleDataWeakOdd) : ArithStage :=
  arithStage_of_limitActionModuleData h84 (ArithShape.mono (fun p _ g Fg _ _ x k _ α' hK =>
    limitActionModuleData_of_innerModuleDataWeakOdd ha hb p g Fg x k α' hK) h)

end B
end PadicSections
