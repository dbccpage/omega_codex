import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.PuncturedPlane.Statement

open Matrix Topology Filter Complex
open scoped Kronecker
noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)
variable {S : Finset ℂ} {x : Pl S} {K : IntermediateField ℚ ℂ} {n : ℕ}

open Classical in
def tay (F : UniversalCover₂ x → ℂ) : PowerSeries ℂ :=
  if h : Hol F then .mk fun j => iteratedDeriv j (h (o x)).choose x.1 / j.factorial else 0
def toeplitzJetMatrix {F R : Type} [CommRing R] (m : ℕ) (A : Matrix F F (PowerSeries R)) : Matrix (F × Fin m) (F × Fin m) R :=
  fun p q => if q.2 ≤ p.2 then PowerSeries.coeff (p.2 - q.2 : ℕ) (A p.1 q.1) else 0
def Cv (C : ℝ) (f : PowerSeries ℂ) : Prop := ∀ C' > C, ∃ c : ℝ, ∀ j, ‖PowerSeries.coeff j f‖ ≤ c * C' ^ j
def BdOn {G : Type} [Fintype G] (h : ℝ) (t b : Matrix G G ℂ) : Prop :=
  ∀ v, b *ᵥ v = 0 → ∑ g, ‖(t *ᵥ v) g‖ ^ 2 ≤ Real.exp (2 * h) * ∑ g, ‖v g‖ ^ 2
def cz {F : Type} (A : Matrix F F ℤ) : Matrix F F ℂ := A.map (↑)

structure TayLaws (x : Pl S) : Prop where
  const : ∀ c : ℂ, Mod (fun _ : UniversalCover₂ x => c) ∧ tay (fun _ : UniversalCover₂ x => c) = .C c
  hol : ∀ F G : UniversalCover₂ x → ℂ, Hol F → Hol G → Hol (F + G) ∧ Hol (F * G) ∧ tay (F + G) = tay F + tay G ∧
    tay (F * G) = tay F * tay G ∧ PowerSeries.constantCoeff (tay F) = F (o x)
  mod : ∀ F G : UniversalCover₂ x → ℂ, Mod F → Mod G → Mod (F + G) ∧ Mod (F * G) ∧
    ∀ g : FundamentalGroup (Pl S) x, Mod fun y => F (g • y)
  inv : ∀ F : UniversalCover₂ x → ℂ, Mod F → (∀ y, F y ≠ 0) → (∀ (g : FundamentalGroup (Pl S) x) y, F (g • y) ^ 2 = F y ^ 2) →
    Mod fun y => (F y)⁻¹
  cv : ∃ C, ∀ F : UniversalCover₂ x → ℂ, Hol F → Cv C (tay F)
def JetTaylorProperty : Prop := ∀ (S : Finset ℂ) (x : Pl S), TayLaws x

structure Frame (Δ : Cusped K n) (F : Type) [Fintype F] [DecidableEq F] where
  A : UniversalCover₂ Δ.x → Matrix F F ℂ
  A_mod : ∀ a b, Mod fun y => A y a b
  A_unit : ∀ y, IsUnit (A y)
  W : FundamentalGroup (Pl Δ.S) Δ.x →* Matrix F F ℤ
  mon : ∀ g y, A (g • y) = cz (W g) * A y
  ker : ∀ g, Δ.ρ g = 1 → W g = 1
  grow : ∃ T : ℕ, ∀ g a b, |W g a b| ≤ (2 + ∑ i, ∑ k, (|Δ.ρ g i k| + |Δ.ρ g⁻¹ i k|)) ^ T
  e : ℕ
  φ : Matrix F F (PowerSeries ℂ)
  N : Matrix F F ℤ
  φ_eq : ∀ w, 0 < w.im → ∃ v : Matrix F F ℂ, (∀ a b, At (φ a b) (Δ.κ w).1.1 (v a b)) ∧
    A (Δ.κ w) * v = (Δ.κ w).1.1 ^ e • (cz N * A (Δ.κ w))
namespace Frame
variable {Δ : Cusped K n} {F : Type} [Fintype F] [DecidableEq F] (Fr : Frame Δ F)
def Φ (m : ℕ) : Matrix (F × Fin m) (F × Fin m) ℂ := toeplitzJetMatrix m (.of fun a b => tay fun y => Fr.A y a b)
def Θ {m : ℕ} (D : ℕ) (c : ℕ → Matrix (Fin m) (Fin m) ℂ) : Matrix (F × Fin m) (F × Fin m) ℂ :=
  ∑ j ∈ Finset.range D, Fr.φ.map (PowerSeries.coeff j) ⊗ₖ c j
structure CoverJetOperator (γ : FundamentalGroup (Pl Δ.S) Δ.x) (C : ℝ) (τ m : ℕ)
    (Wd : Finset (FundamentalGroup (Pl Δ.S) Δ.x × FundamentalGroup (Pl Δ.S) Δ.x)) where
  D : ℕ
  c : ℕ → Matrix (Fin m) (Fin m) ℂ
  d : ℕ
  D_le : (D : ℝ) ≤ C * τ * m
  d_le : d ≠ 0 ∧ (d : ℝ) ≤ Real.exp (C * τ * m)
  c_mem : ∀ j < D, ∀ a b, c j a b ∈ K ∧ IsIntegral ℤ (d * c j a b) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (c j a b)‖ ≤ Real.exp (C * τ * m)
  shallow : BdOn (C * m - τ * m) (Fr.Φ m * Fr.Θ D c * (Fr.Φ m)⁻¹ - cz (Fr.W γ * Fr.N * Fr.W γ⁻¹) ⊗ₖ 1) 0
  deep : ∃ (s : _ → Matrix (Fin m) (Fin m) ℂ) (b : Matrix (F × Fin m) (F × Fin m) ℂ),
    (b.rank : ℝ) ≤ C / τ * Fintype.card (F × Fin m) ∧ BdOn (C * τ * m - τ ^ 2 * m)
      (Fr.Φ m * Fr.Θ D c * (Fr.Φ m)⁻¹ - ∑ w ∈ Wd, cz (Fr.W w.1 * Fr.N * Fr.W w.2) ⊗ₖ s w) b
end Frame
def AnalyticFramesStatement : Prop := ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n), I ∈ K → ∀ γ, ∃ C : ℝ,
  ∀ τ : ℕ, 1 ≤ τ → ∃ Wd, ∀ (F : Type) [Fintype F] [DecidableEq F] (Fr : Frame Δ F), ∃ m₀, ∀ m ≥ m₀,
    Nonempty (Fr.CoverJetOperator γ C τ m Wd)

def Elem (A : Type) [CommRing A] : Prop := ∀ (R : Type) [Fintype R] [DecidableEq R] (R₁ : Set R) (a : Matrix R R A),
  a.det = 1 → (∀ r r', r ∉ R₁ ∨ r' ∉ R₁ → a r r' = (1 : Matrix R R A) r r') → ∃ l : List (R × R × A),
    (∀ p ∈ l, p.1 ≠ p.2.1 ∧ p.1 ∈ R₁ ∧ p.2.1 ∈ R₁) ∧ a = (l.map fun p => 1 + single p.1 p.2.1 p.2.2).prod
def ElementaryJetOperatorsStatement : Prop := Elem ℤ ∧ (∀ (A : Type) [CommRing A] [IsLocalRing A], Elem A) ∧
  (∀ C, 0 ≤ C → ∃ O : Subring (PowerSeries ℂ), (∀ f, f ∈ O ↔ Cv C f) ∧ ∀ c, .C c ∈ O) ∧
  ∃ O : Subring (PowerSeries ℂ), (∀ f, f ∈ O ↔ ∃ C, Cv C f) ∧ IsLocalRing O

def OrbitProperty : Prop := ∀ (K : IntermediateField ℚ ℂ) (n : ℕ) (Δ : Cusped K n) (l : ℕ), l.Prime → ∀ (J : Type) [Fintype J]
  (j : J → ℕ) (v : Idx n j → ℤ) (ρ : ℕ) (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)), Δ.Indep j l v γ →
  ∃ (ρ' : ℕ) (γ' : Fin ρ' → (ℂ ≃ₐ[K] ℂ)) (c : ℕ), ρ ≤ ρ' ∧ ∀ a : ℕ,
    (∀ δ (y : Fin ρ' → ZMod (l ^ a)), ∃ Z : Idx n j → ZMod (l ^ a), ∀ k, ∑ x, Δ.conj j _ v (δ * γ' k) x * Z x = l ^ c * y k) ∧
    (∀ δ δ', ∃ x : Fin ρ' → ZMod (l ^ a), Δ.conj j (l ^ a) v δ' = ∑ k, x k • Δ.conj j (l ^ a) v (δ * γ' k)) ∧
    ∃ H : Subgroup (ℂ ≃ₐ[K] ℂ), H.index ≠ 0 ∧ H.index ≤ c ∧ (∀ δ, Δ.r (l ^ a) δ = 1 → δ ∈ H) ∧
      ∀ k δ, δ * γ' k ∈ H → ∃ x : Fin ρ' → ZMod (l ^ a), (fun x => (v x : ZMod (l ^ a))) =
        Δ.conj j _ v (δ * γ' k) + ∑ k', ((l : ZMod (l ^ a)) * x k') • Δ.conj j _ v (δ * γ' k')

end MumfordTateTateForms.Q
