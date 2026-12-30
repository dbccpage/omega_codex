import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.LegendreStatements

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG

namespace Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)
variable {p l k : ℕ} [Fact p.Prime] [Fact l.Prime] (io : ℂ →+* ℂ_[p]) (K : IntermediateField ℚ ℂ)
variable (l) in
def Class (z : Fin n → ℂ) (e : TensorCoordinates₂ g k ℤ) : Prop := z ∈ Φ.T ∧ Φ.fld z ≤ K ∧ (∀ s, Φ.deRhamFormOfTensor e s z ∈ K) ∧
  ∀ (σ : ℂ ≃ₐ[K] ℂ) (γ : Mx g ℤ_[l]) (c : ℤ_[l]), Φ.Sends (fun F => σ (F z)) (fun F => F z) γ →
    γᵀ * Φ.E.map (↑) * γ = c • Φ.E.map (↑) → act γ e = c ^ k • act 1 e
def Frob {J : Type} (z : J → Fin n → ℂ) (e : J → TensorCoordinates₂ g k ℤ) : Prop := ∃ C₀, ∀ m : ℕ, ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime]
  (j : ℂ →+* ℂ_[q]), C ≤ q → (∀ c ∈ K, j c ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) → (∀ i, Φ.Slow j C₀ (z i)) ∧
  ∃ (φ : Mx g (MvPolynomial (Option (Fin n)) ℤ)) (δ : MvPolynomial (Option (Fin n)) ℤ),
    δ.totalDegree ≤ C * q ∧ (∀ s t, (φ s t).totalDegree ≤ C * q) ∧ ∀ i x, Φ.Near j (z i) x →
      let ev := MvPolynomial.aeval (R := ℤ) fun s : Option (Fin n) => s.elim (Φ.val j (z i) x Φ.a) x
      let f := fun x s => Φ.val j (z i) x (Φ.deRhamFormOfTensor (e i) s)
      ‖ev δ‖ = 1 ∧ (∃ ψ : Mx g ℂ_[q], (∀ s t, ‖ψ s t‖ ≤ 1) ∧ ψ * φ.map ev = (q : ℂ_[q]) • 1) ∧
        ‖slotwiseTensorAction (fun _ => (ev δ)⁻¹ • φ.map ev) (f (x ^ q)) - (q : ℂ_[q]) ^ k • f x‖ ≤ ‖f (x ^ q)‖ / q ^ m
variable (l) in
def Seeded (z : Fin n → ℂ) (e : TensorCoordinates₂ g k ℤ) : Prop := Φ.Class l K z e ∧ ∃ (p' : ℕ) (_ : Fact p'.Prime) (j : ℂ →+* ℂ_[p'])
  (y₀ : Fin n → ℂ) (s : ℕ) (y : Fin s → Fin n → ℂ) (c : Fin s → TensorCoordinates₂ g k ℤ) (γ : Fin s → Mx g ℤ_[l]),
  y₀ ∈ Φ.T ∧ Φ.fld y₀ ≤ K ∧ Φ.Good j y₀ ∧
  (∀ i, Φ.Class l K (y i) (c i) ∧ Φ.Near j (y i) (j ∘ Φ.y y₀) ∧ Φ.val j (y i) (j ∘ Φ.y y₀) Φ.a = j (Φ.a y₀) ∧
    Φ.Sends (Φ.val j (y i) (j ∘ Φ.y y₀)) (fun F => j (F y₀)) (γ i)) ∧
  Submodule.span ℚ_[l] (Set.range fun i t => (act (γ i) (c i) t : ℚ_[l])) = ⊤ ∧
  Submodule.span ℂ_[p'] (Set.range fun i t => Φ.val j (y i) (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor (c i) t)) = ⊤ ∧
  Φ.Frob K (fun i : Option _ => i.elim z y) fun i => i.elim e c
variable (l) in
def PeriodBoundDef1 (z : Fin n → ℂ) (e : TensorCoordinates₂ g k ℤ) : Prop := Φ.Class l K z e ∧ ∃ (p' : ℕ) (_ : Fact p'.Prime) (j : ℂ →+* ℂ_[p'])
  (y₀ : Fin n → ℂ) (s : ℕ) (y : Fin s → Fin n → ℂ) (c : Fin s → TensorCoordinates₂ g k ℤ) (γ : Fin s → Mx g ℤ_[l]),
  p' ≠ 2 ∧ y₀ ∈ Φ.T ∧ Φ.fld y₀ ≤ K ∧ Φ.Good j y₀ ∧
  (∀ i, Φ.Class l K (y i) (c i) ∧ Φ.Near j (y i) (j ∘ Φ.y y₀) ∧ Φ.val j (y i) (j ∘ Φ.y y₀) Φ.a = j (Φ.a y₀) ∧
    Φ.Sends (Φ.val j (y i) (j ∘ Φ.y y₀)) (fun F => j (F y₀)) (γ i)) ∧
  Submodule.span ℚ_[l] (Set.range fun i t => (act (γ i) (c i) t : ℚ_[l])) = ⊤ ∧
  Submodule.span ℂ_[p'] (Set.range fun i t => Φ.val j (y i) (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor (c i) t)) = ⊤ ∧
  Φ.Frob K (fun i : Option _ => i.elim z y) fun i => i.elim e c
variable {Φ io K}
theorem Good.ne_two {z} (h : Φ.Good io z) (two : 2 ∣ Φ.b) : p ≠ 2 := fun e => h.1 (e ▸ two)
theorem Seeded.odd {z} {e : TensorCoordinates₂ g k ℤ} (h : Φ.Seeded l K z e) (two : 2 ∣ Φ.b) : Φ.PeriodBoundDef1 l K z e :=
  let ⟨a, p', i, j, y₀, s, y, c, γ, b⟩ := h
  ⟨a, p', i, j, y₀, s, y, c, γ, b.2.2.1.ne_two two, b⟩
end Raw
open Raw

def Sharp (c : ℕ) : Prop := ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l → ∃ C : ℕ,
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (p k : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g k ℤ)
    (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g k (Φ.Kx io K z x))) (ρ : ℕ) (γ : Fin ρ → Mx g ℤ_[l]),
    Φ.Seeded l K z e → Φ.PointDegOne io K z x → (∀ t, γ t ∈ Φ.Gal io K z x) → LinearIndependent ℤ_[l] (fun t => act (γ t) e) →
    (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p] ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g k (Φ.Kx io K z x)))) →
    ρ ≤ C * (k + 1) ^ c * Module.finrank (Φ.Kx io K z x) U

def pow {g : ℕ} (e : TensorCoordinates₂ g 1 ℤ) (k : ℕ) : TensorCoordinates₂ g k ℤ := fun s =>
  ∏ t : Fin k, e fun u => s ⟨2 * t + u, by have := t.2; have := u.2; omega⟩
def Degree (c : ℕ) : Prop := ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l →
  ∀ (K : IntermediateField ℚ ℂ) (p s : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g 1 ℤ) (q : Fin (s + 1) → Fin (2 * 1) → Fin (g + g)),
    Φ.PointDegOne io K z x → (∀ k, ∃ K' ≥ K, FiniteDimensional ℚ K' ∧ Φ.Seeded l K' z (pow e k)) →
    (∀ K' ≥ K, FiniteDimensional ℚ K' → ∀ (f : MvPolynomial (Fin (s + 1)) ℤ_[l]) i, f.IsHomogeneous i →
      (∀ γ ∈ Φ.Gal io K' z x, MvPolynomial.eval (fun t => act γ e (q t)) f = 0) → f = 0) →
    (s + 1 : Cardinal) ≤ c + Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range fun t => Φ.val io z x (Φ.deRhamFormOfTensor e t)))

def Pair : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ℚ) (x : ℚ_[p]) (J J' : MumfordTateTateForms.GP.M2 ℚ_[p]), p % 4 = 3 → 7 ≤ p →
  ‖(a : ℚ_[p]) + 1‖ < 1 → ‖x + 1‖ < 1 → ¬IsIntegral ℤ (256 * (a ^ 2 - a + 1) ^ 3 / (a ^ 2 * (a - 1) ^ 2)) → Transcendental ℚ x →
  MumfordTateTateForms.GP.IsTrans (a : ℚ_[p]) J → MumfordTateTateForms.GP.IsTrans x J' → 5 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert x
    (Set.range (Function.uncurry (J * !![1, 0; 0, -1] * J.adjugate)) ∪ Set.range (Function.uncurry (J' * J.adjugate)))))

def Head : Prop := Sharp 1 ∧ Degree 1 ∧ MumfordTateTateForms.GP.Head

end MumfordTateTateForms.LG
