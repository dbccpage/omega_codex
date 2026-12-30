import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.Defs
import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.RealComponent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {R : Type} [CommRing R] {i l n : ℕ}
def bm (a : Fin i → Fin i → R) (y : Fin i → Fin l → R) (d : Fin l → Fin l → R) : Matrix (Fin (i + l)) (Fin (i + l)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (of a) (of y) 0 (of d))
def bl (a : GL (Fin i) R) (d : GL (Fin l) R) : GL (Fin (i + l)) R :=
  ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 d.val), reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.inv 0 0 d.inv),
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
abbrev Tri (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}
def tri (b : Tri n → R) : Matrix (Fin n) (Fin n) R := of fun a c => if h : a ≤ c then b ⟨(a, c), h⟩ else 0
def dgT (i : Fin n) : Tri n := ⟨(i, i), le_rfl⟩
def skewDiagonalEntry (p : ℕ) (b : Matrix (Fin n) (Fin n) R) (i : Fin n) : R :=
  if i.val < p then b i i else if h : i.val + 1 < n then b i ⟨i.val + 1, h⟩ else 1
end
instance instMeasurableSpaceGeneralLinearGroupFin {K : Type} [NormedField K] {n : ℕ} : MeasurableSpace (GL (Fin n) K) := borel _
instance instBorelSpaceGeneralLinearGroupFin {K : Type} [NormedField K] {n : ℕ} : BorelSpace (GL (Fin n) K) := ⟨rfl⟩

section
variable {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K) (Kp : ∀ n, Subgroup (GL (Fin n) K))
  (Ts : ∀ n, Set (Mx n K → ℂ)) {n : ℕ} {H : Type} [Group H]
def lt (g : GL (Fin n) K) (Ψ : Mx n K → ℂ) : Mx n K → ℂ := fun x => Ψ (g.val * of x)
structure Lc : Prop where
  haar : μ.IsAddHaarMeasure
  null : μ {0} = 0
  scal : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ
  int : ∃ N : ℕ, Integrable (fun t : K => ((1 + ‖t‖) ^ N)⁻¹) μ
  cpt : ∀ n, IsCompact (Kp n : Set (GL (Fin n) K)) ∧ ∀ κ ∈ Kp n, HasEntriesBoundedBy 1 κ ∧ ‖κ.val.det‖ = 1 ∧ transposeInverse₃ κ ∈ Kp n
  iw : ∀ n (g : GL (Fin n) K) C, HasEntriesBoundedBy C g → ∃ y t κ, Uni y ∧ κ ∈ Kp n ∧ g = y * dg t * κ ∧ ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ n * C
  dec : ∀ n, ∀ Ψ ∈ Ts n, Continuous Ψ ∧ (∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) ∧ (fun x => Ψ fun a b => x b a) ∈ Ts n ∧
    (∀ κ ∈ Kp n, lt κ Ψ ∈ Ts n) ∧ FiniteDimensional ℂ (Submodule.span ℂ {Ψ' | ∃ κ ∈ Kp n, Ψ' = lt κ Ψ})
  blk : ∀ i l, ∀ Ψ ∈ Ts (i + l), ∃ (N : ℕ) (A : Fin N → Mx i K → ℂ) (D : Fin N → Mx l K → ℂ), (∀ r, A r ∈ Ts i ∧ D r ∈ Ts l) ∧
    ∀ a d, ∫ y, Ψ (bm a y d) ∂muM μ i l = ∑ r, A r a * D r d
structure IsHaarProbabilityOn (J : Subgroup (GL (Fin n) K)) (ν : Measure (GL (Fin n) K)) : Prop where
  prob : IsProbabilityMeasure ν
  ae : ∀ᵐ κ ∂ν, κ ∈ J
  inv : ∀ κ ∈ J, ν.map (κ * ·) = ν ∧ ν.map (· * κ) = ν
  pos : ∀ U, IsOpen U → (∃ κ ∈ J, κ ∈ U) → 0 < ν U
def ex0 (f : GL (Fin n) K → ℂ) (x : Mx n K) : ℂ := if h : IsUnit (of x) then f h.unit else 0
def Cpt (β : Mx n K → ℂ) : Prop := Continuous β ∧ HasCompactSupport β ∧ tsupport β ⊆ {x | IsUnit (of x)}
def Cnv (j : GL (Fin n) K →* H) (β : Mx n K → ℂ) (f f' : H → ℂ) : Prop := ∀ g, f' g = ∫ x, ex0 (fun y => f (g * j y)) x * β x ∂muM μ n n
def LG (j : GL (Fin n) K →* H) (Φ : H → ℂ) : Prop := ∃ r : ℕ, ∀ g, Continuous (fun x => Φ (g * j x)) ∧
  ∃ B, ∀ x (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C x → ‖Φ (g * j x)‖ ≤ B * C ^ r
def ZB (χ : ℕ → Kˣ → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) : ℂ := ∫ b : Tri n → K, Ψ (tri b) * ∏ i : Fin n,
  (if h : b (dgT i) = 0 then 0 else χ i (Units.mk0 _ h)) * exp ((s - 1) * Real.log ‖b (dgT i)‖) ∂Measure.pi fun _ => μ
def Rel (j : GL (Fin n) K →* H) (𝒜 : Submodule ℂ (H → ℂ)) (s₀ : ℂ) (m : ℕ) (h : ℂ → ℂ) (Φ₀ : H → ℂ) : Prop :=
  ∃ (ι ι' : Type) (_ : Fintype ι) (_ : Fintype ι') (a : ι → ℂ → ℂ) (Ψ : ι → Mx n K → ℂ) (Φ : ι → H → ℂ) (t : ι' → ℂ → ℂ) (Φ' : ι' → H → ℂ)
    (σ : ℝ), (∀ r, Differentiable ℂ (a r) ∧ Ψ r ∈ Ts n ∧ Φ r ∈ 𝒜) ∧ (∀ r, Differentiable ℂ (t r) ∧ Φ' r ∈ 𝒜) ∧
    ∑ r, t r s₀ • Φ' r = Φ₀ ∧ ∀ s : ℂ, σ < s.re → ∀ g, (s - s₀) ^ m * ∑ r, a r s * LocalGodementJacquetZeta μ j (Ψ r) (Φ r) s g = h s * ∑ r, t r s * Φ' r g
def IsModerateCharacterFamily (χ : ℕ → Kˣ → ℂ) : Prop := Mod χ ∧ ∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ t t', χ i (t * t') = χ i t * χ i t'
def IsZetaLeadingTerm (χ : ℕ → Kˣ → ℂ) (s₀ : ℂ) (m : ℕ) (p : GL (Fin n) K → ℂ) : Prop := ∃ (N : ℕ) (Ψ : Fin N → Mx n K → ℂ) (a : Fin N → ℂ → ℂ) (σ : ℝ),
  (∀ r, Ψ r ∈ Ts n ∧ Differentiable ℂ (a r)) ∧ ∀ κ ∈ Kp n, ∃ E, Differentiable ℂ E ∧ E s₀ = p κ ∧
    ∀ s : ℂ, σ < s.re → (s - s₀) ^ m * ∑ r, a r s * ZB μ χ (lt κ⁻¹ (Ψ r)) s = E s
def CompactMeanIsBorelSum (χ : ℕ → Kˣ → ℂ) (ν : Measure (GL (Fin n) K)) (Ψ : Mx n K → ℂ) (f : GL (Fin n) K → ℂ) : Prop :=
  ∃ (N : ℕ) (y : Fin N → GL (Fin n) K) (t : Fin N → Fin n → Kˣ) (c : ℂ), 0 < N ∧ c ≠ 0 ∧ (∀ r, Uni (y r) ∧ ∀ i, ‖(t r i).val‖ = 1) ∧
    ∀ x : Matrix (Fin n) (Fin n) K, ∫ κ, f κ * Ψ (x * κ.val) ∂ν = c * ∑ r, (∏ i : Fin n, χ i (t r i)) * Ψ (x * (y r * dg (t r)).val)
structure Src (χ : ℕ → Kˣ → ℂ) (𝒬 : Submodule ℂ (GL (Fin n) K → ℂ)) : Prop where
  isModerateCharacterFamily₂ : IsModerateCharacterFamily χ
  ind : ∀ f ∈ 𝒬, Ind χ f ∧ Continuous f ∧ (∀ κ ∈ Kp n, (fun g => f (g * κ)) ∈ 𝒬) ∧
    FiniteDimensional ℂ (Submodule.span ℂ {f' | ∃ κ ∈ Kp n, f' = fun g => f (g * κ)})
  mem : ∀ Ψ ∈ Ts n, ∀ F, Ind χ F → (fun κ : Kp n => F κ) ∈ Submodule.span ℂ {u | ∃ x, u = fun κ : Kp n => lt κ.1⁻¹ Ψ x} → F ∈ 𝒬
  rk : ∀ ν, IsHaarProbabilityOn (Kp n) ν → ∀ Ψ ∈ Ts n, ∃ f ∈ 𝒬, CompactMeanIsBorelSum χ ν Ψ f
end

def St_fin1 : Prop := ∀ (X Y : Type) (F : X → Y → ℂ), FiniteDimensional ℂ (Submodule.span ℂ (Set.range F)) →
  ∃ (N : ℕ) (x : Fin N → X) (c : Fin N → X → ℂ), (∀ r, c r ∈ Submodule.span ℂ (Set.range fun y x' => F x' y)) ∧
    ∀ x' y, F x' y = ∑ r, c r x' * F (x r) y
structure BlockMatrixIdentities (R : Type) [CommRing R] (i l : ℕ) : Prop where
  mul : bl (1 : GL (Fin i) R) (1 : GL (Fin l) R) = 1 ∧ ∀ (a a' : GL (Fin i) R) (d d' : GL (Fin l) R), bl (a * a') (d * d') = bl a d * bl a' d'
  det : ∀ (a : Mx i R) y (d : Mx l R), (bm a y d).det = (of a).det * (of d).det
  val : ∀ (a : GL (Fin i) R) (d : GL (Fin l) R), (bl a d).val = bm a.val 0 d.val ∧ transposeInverse₃ (bl a d) = bl (transposeInverse₃ a) (transposeInverse₃ d) ∧
    (∀ y, ∃ x : Blk (i + l) i → R, (uni x * bl a d).val = bm a.val y d.val) ∧ ∃ γ : GL (Blk (i + l) i) R, ∀ (R' : Type) [CommRing R']
      (f : R →+* R') x, GeneralLinearGroup.map f (bl a d) * uni x = uni (γ.val.map f *ᵥ x) * GeneralLinearGroup.map f (bl a d)
  map : ∀ (R' : Type) [CommRing R'] (a : GL (Fin i) R) (d : GL (Fin l) R), (∀ f : R →+* R', GeneralLinearGroup.map f (bl a d) =
    bl (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f d)) ∧ ∀ f : R →ₙ+* R', emb f (bl a d) = bl (emb f a) (emb f d) ∧
      emb f (transposeInverse₃ a) = transposeInverse₃ (emb f a) ∧ ∀ x : Blk (i + l) i → R, emb f (uni x) = uni (f ∘ x)
  dg : ∀ t : Fin (i + l) → Rˣ, dg t = bl (dg fun a => t (Fin.castAdd l a)) (dg fun a => t (Fin.natAdd i a))
  diagonalEqBlock : ∀ z : Rˣ, (blockScalarDiagonal i z : GL (Fin (i + l)) R) = bl (blockScalarDiagonal i z) 1
  uni : ∀ y : GL (Fin (i + l)) R, Uni y ↔ ∃ (x : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R), Uni a ∧ Uni d ∧ y = RamanujanSelberg.uni x * bl a d
  add : ∀ x x' : Blk (i + l) i → R, RamanujanSelberg.uni (x + x') = RamanujanSelberg.uni x * RamanujanSelberg.uni x'
def AllBlockMatrixIdentities : Prop := ∀ (R : Type) [CommRing R] (i l : ℕ), BlockMatrixIdentities R i l

end GeneralLinearForms.GodementJacquet
