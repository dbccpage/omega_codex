import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
section
open NumberField
noncomputable section
namespace UnitaryWhittaker
open AdelicSymplecticBasics (Pl Fv)
def CuspidalDensityOnTori₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
  ∀ (ψ : ∀ v : Pl K, AddChar (Fv K v) Circle), (∀ v, Continuous (ψ v) ∧ ψ v ≠ 1) →
  (∃ χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ ∧ ∀ v x, χ (0, AutomorphicRepresentationsGL.upd v 0 x) = ψ v x) →
  ∀ (S : Finset (Pl K)) (𝔤 : ∀ v : S, SymplecticTransfer.Fam n v.1), (∀ v, (𝔤 v).IsSupercuspidalFamily₂) → (∃ u, (𝔤 u).β.r = 1) →
  ∀ P : MvPolynomial (Σ v : S, Fin (𝔤 v).β.r) ℂ,
  (∀ π : AutomorphicRepresentationsGL.Cusp K (Fin n), AutomorphicRepresentationsGL.Cen π.1 0 → (∀ v ∉ S, (π.loc v).Sph) → ∀ y : ∀ v, (𝔤 v).Z,
    (∀ v : S, AutomorphicRepresentationsGL.Generic (π.loc v.1) (ψ v.1) ∧ AutomorphicRepresentationsGL.Wh (π.loc v.1) (ψ v.1) ⊆ (𝔤 v).FamilyWhittakerModel (ψ v.1) (y v)) →
    ∀ s : ℂ, MvPolynomial.eval (fun j => (SymplecticTransfer.qv j.1.1 : ℂ) ^ (y j.1 j.2 + s)) P = 0) → P = 0
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv matrixEntrySupNorm)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
structure UnitaryBorelDatum (S : Matrix ι ι (AdeleRingProduct E)) where
  n : ℕ
  τ : ι → ι
  wt : ι → ℤ
  hS : ∀ i j, S i j = if j = τ i then 1 else 0
  inj : Function.Injective wt
  neg : ∀ i, wt (τ i) = -wt i
  bd : ∀ i, |wt i| ≤ n
  rng : ∀ z : ℤ, z ≠ 0 → |z| ≤ n → ∃ i, wt i = z
variable {S : Matrix ι ι (AdeleRingProduct E)}
def ΓU (S : Matrix ι ι (AdeleRingProduct E)) : Subgroup (UG S) := (GeneralLinearGroup.map (φK E)).range.subgroupOf _
def UnitaryAdelicMaximalCompact (S : Matrix ι ι (AdeleRingProduct E)) : Subgroup (UG S) := (AdelicMaximalCompact₂ E ι).subgroupOf _
def Up (wt : ι → ℤ) (g : UG S) : Prop := ∀ a b, wt a < wt b → UnitaryLift.mat g a b = 0
def UnitaryBorelDatum.maximalParabolicCocharacter₂ (u : UnitaryBorelDatum S) (j : ℕ) (i : ι) : ℤ :=
  if (u.n : ℤ) - j < u.wt i then 1 else if u.wt i < j - (u.n : ℤ) then -1 else 0
def UnitaryBorelDatum.𝒩 (u : UnitaryBorelDatum S) : Set (Subgroup (UG S)) := {U | ∃ j, 1 ≤ j ∧ j ≤ u.n ∧ U = unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j)}
def ht (g : GL ι (AdeleRingProduct E)) : ℝ := (1 + ∑ i, ∑ j, ‖(g.val i j).1‖) *
  ∏ᶠ w : Pl E, max 1 ‖fun i j => AutomorphicRepresentationsGL.ev w (g.val i j).2‖
def UnitaryBorelDatum.Sieg (u : UnitaryBorelDatum S) (Ω : Set (UG S)) (c : ℝ) (g : UG S) (t : ι → ℝ) : Prop := ∃ ω ∈ Ω, ∃ a : UG S, ∃ k ∈ UnitaryAdelicMaximalCompact S,
  g = ω * a * k ∧ (a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) ∧ ∀ i j, u.wt j < u.wt i → t j - t i ≤ c
def UnitaryBorelDatum.IsΩ (u : UnitaryBorelDatum S) (Ω : Set (UG S)) : Prop := IsCompact Ω ∧ ∀ ω ∈ Ω, Up u.wt ω
def UnitaryTestFunctions (S : Matrix ι ι (AdeleRingProduct E)) : Submodule ℂ (UG S → ℂ) := Submodule.span ℂ {α | HasCompactSupport α ∧
  ∃ (a : (ι → ι → ArchimedeanCompletionProduct E) → ℂ) (b : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ IsLocallyConstant b ∧
    ∀ g, α g = a (matL g.1) * b (pF g.1)}
def Aut (φ : UG S → ℂ) : Prop := Continuous φ ∧ ∀ γ ∈ ΓU S, ∀ g, φ (γ * g) = φ g
def LocBd (μ : Measure (UG S)) (Ω : Set (UG S)) (B r : ℝ) (φ : UG S → ℂ) : Prop :=
  ∀ g, ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal (B * ht g.1 ^ r)
variable (u : UnitaryBorelDatum S)
def HasIwasawaDecomposition₂ : Prop := IsCompact (UnitaryAdelicMaximalCompact S : Set (UG S)) ∧ ∀ g : UG S, ∃ b, ∃ k ∈ UnitaryAdelicMaximalCompact S, Up u.wt b ∧ g = b * k
def StSieg : Prop := ∃ Ω c, u.IsΩ Ω ∧ ∀ g, ∃ γ ∈ ΓU S, ∃ t, u.Sieg Ω c (γ * g) t
def StHt (E ι : Type) [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] : Prop :=
  (∀ g : GL ι (AdeleRingProduct E), 1 ≤ ht g) ∧ (∀ g h : GL ι (AdeleRingProduct E), ht (g * h) ≤ ht g * ht h) ∧ Continuous (ht (E := E) (ι := ι)) ∧
  (∀ R, IsCompact {g : GL ι (AdeleRingProduct E) | ht g ≤ R ∧ ht g⁻¹ ≤ R}) ∧ ∃ C r : ℝ, ∀ R ≥ (1 : ℝ),
    {γ : GL ι E | ht (GeneralLinearGroup.map (φK E) γ) ≤ R}.Finite ∧
    ({γ : GL ι E | ht (GeneralLinearGroup.map (φK E) γ) ≤ R}.ncard : ℝ) ≤ C * R ^ r
def StMeas : Prop := (∀ g : UG S, ht g.1⁻¹ = ht g.1) ∧ Countable (ΓU S) ∧ (∀ K, IsCompact K → (K ∩ (ΓU S : Set (UG S))).Finite) ∧
  (∀ μ : Measure (UG S), μ.IsHaarMeasure → μ.IsMulRightInvariant ∧ (∃ D, IsSubgroupFundamentalDomain (ΓU S) D μ) ∧
    ∀ D, IsSubgroupFundamentalDomain (ΓU S) D μ → μ D < ⊤) ∧
  ∀ wt : ι → ℤ, (∀ i, wt (u.τ i) = -wt i) → (∀ i j, u.wt i ≤ u.wt j → wt i ≤ wt j) →
    (∃ ν D, IsQ (ΓU S) (unitaryUnipotentRadical S wt) ν D) ∧ ∀ ν : Measure (unitaryUnipotentRadical S wt), ν.IsHaarMeasure → ν.IsMulRightInvariant
def SiegelRootLowerBound : Prop := ∀ μ : Measure (UG S), μ.IsHaarMeasure → ∀ α ∈ UnitaryTestFunctions S, ∃ K2, IsCompact K2 ∧
  ∀ Ω c (r : ℝ), u.IsΩ Ω → ∃ r' : ℝ, ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ φ B, 0 ≤ B → Aut φ → LocBd μ K2 B r φ → ∀ j ν D, 1 ≤ j → j ≤ u.n →
    IsQ (ΓU S) (unitaryUnipotentRadical S (u.maximalParabolicCocharacter₂ j)) ν D → ∀ g t (s : ℝ), u.Sieg Ω c g t → (∀ a b, u.maximalParabolicCocharacter₂ j b < u.maximalParabolicCocharacter₂ j a → s ≤ t a - t b) →
    ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ g - ∫ x in D, LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ (x.1 * g) ∂ν‖ ≤ C * B * Real.exp (r' * ‖t‖ - M * s)
def StDec : Prop := ∀ μ : Measure (UG S), μ.IsHaarMeasure →
  (∀ α ∈ UnitaryTestFunctions S, ∃ K2, IsCompact K2 ∧ ∀ Ω c (r M : ℝ), u.IsΩ Ω → ∃ C : ℝ, ∀ φ B, 0 ≤ B → Aut φ → LocBd μ K2 B r φ →
    Cuspidal (ΓU S) u.𝒩 φ → ∀ g t, u.Sieg Ω c g t → ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ g‖ ≤ C * B * Real.exp (-M * ‖t‖)) ∧
  (∀ D, IsSubgroupFundamentalDomain (ΓU S) D μ → ∀ K2, IsCompact K2 → ∃ C r : ℝ, 0 ≤ C ∧ ∀ φ, Aut φ → MemLp φ 2 (μ.restrict D) →
    LocBd μ K2 (C * (eLpNorm φ 2 (μ.restrict D)).toReal) r φ) ∧
  (∀ U ∈ nhds (1 : UG S), ∃ α : UG S → ℝ, (fun g => (α g : ℂ)) ∈ UnitaryTestFunctions S ∧ Function.support α ⊆ U ∧
    (∀ x, 0 ≤ α x) ∧ ∫ x, α x ∂μ = 1) ∧
  ∀ D, IsSubgroupFundamentalDomain (ΓU S) D μ → LocalHarmonicAnalysis.Smoother (ΓU S) u.𝒩 μ D ∧ LocalHarmonicAnalysis.SpecAbs (ΓU S) u.𝒩 μ D
def ForallUnitaryBorelDatum (Q : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (ι : Type) [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι (AdeleRingProduct E)), UnitaryBorelDatum S → Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (ι : Type)
  [Fintype ι] [DecidableEq ι] (S : Matrix ι ι (AdeleRingProduct E)) (u : UnitaryBorelDatum S), Unr E → Q E ι S u
def IwasawaDecompositionAll : Prop := ForallUnitaryBorelDatum fun _ _ _ _ _ _ _ _ u => HasIwasawaDecomposition₂ u
def UnitarySiegelSetAll : Prop := ForallUnitaryBorelDatum fun _ _ _ _ _ _ _ _ u => StSieg u
def THt : Prop := ∀ (E ι : Type) [Field E] [NumberField E] [Fintype ι] [DecidableEq ι], StHt E ι
def UnitaryMeasureAll : Prop := ForallUnitaryBorelDatum fun _ _ _ _ _ _ _ _ u => StMeas u
def UnitaryAuxiliaryBoundAll : Prop := ForallUnitaryBorelDatum fun _ _ _ _ _ _ _ _ u => SiegelRootLowerBound u
def TDec : Prop := ForallUnitaryBorelDatum fun _ _ _ _ _ _ _ _ u => StDec u
def unitaryDatumH (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : UnitaryBorelDatum (EvenFormMatrix n (AdeleRingProduct E)) where
  n := n
  τ := Sum.swap
  wt := wtB n
  hS := by rintro (i | i) (j | j) <;> simp [EvenFormMatrix, one_apply, eq_comm]
  inj := by
    rintro (i | i) (j | j) h <;> simp only [wtB, Sum.elim_inl, Sum.elim_inr] at h <;> have := i.2 <;> have := j.2 <;>
      first | omega | (congr 1; ext; omega)
  neg := by rintro (i | i) <;> simp [wtB]
  bd := by rintro (i | i) <;> have := i.2 <;> simp only [wtB, Sum.elim_inl, Sum.elim_inr, abs_le] <;> omega
  rng z h0 h := by
    rw [abs_le] at h
    rcases lt_or_gt_of_ne h0 with h' | h'
    · exact ⟨.inr ⟨(n + z).toNat, by omega⟩, by simp only [wtB, Sum.elim_inr]; omega⟩
    · exact ⟨.inl ⟨(n - z).toNat, by omega⟩, by simp only [wtB, Sum.elim_inl]; omega⟩
def unitaryDatumG (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : UnitaryBorelDatum (OddFormMatrix n (AdeleRingProduct E)) where
  n := n
  τ := Sum.map Sum.swap id
  wt := wG (wtB n)
  hS := by rintro ((i | i) | i) ((j | j) | j) <;> simp [OddFormMatrix, EvenFormMatrix, one_apply, eq_comm]
  inj := by
    have h0 : ∀ i, wtB n i ≠ 0 := by rintro (i | i) <;> have := i.2 <;> simp only [wtB, Sum.elim_inl, Sum.elim_inr] <;> omega
    rintro (i | i) (j | j) h
    · exact congrArg _ ((unitaryDatumH E n).inj h)
    · exact absurd h (h0 i)
    · exact absurd h.symm (h0 j)
    · rfl
  neg := by rintro (i | i); exacts [(unitaryDatumH E n).neg i, rfl]
  bd := by rintro (i | i); exacts [(unitaryDatumH E n).bd i, by simp [wG]]
  rng z h0 h := let ⟨i, hi⟩ := (unitaryDatumH E n).rng z h0 h; ⟨.inl i, hi⟩
theorem unitaryDatumH_wQ (n j : ℕ) (h : j ≤ n) : (unitaryDatumH E n).maximalParabolicCocharacter₂ j = maximalParabolicWeight n j := by
  funext i; rcases i with i | i <;> have := i.2 <;> simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂, unitaryDatumH, wtB, maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> omega
theorem unitaryDatumG_wQ (n j : ℕ) (h : j ≤ n) : (unitaryDatumG E n).maximalParabolicCocharacter₂ j = wG (maximalParabolicWeight n j) := by
  funext i; rcases i with i | i
  · exact congrFun (unitaryDatumH_wQ (E := E) n j h) i
  · simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂, unitaryDatumG, wG, Sum.elim_inr, Pi.zero_apply]; split_ifs <;> omega
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
section
include u
theorem ττ (i : ι) : u.τ (u.τ i) = i := u.inj (by rw [u.neg, u.neg, neg_neg])
theorem τ_eq {i j : ι} : u.τ i = j ↔ i = u.τ j := ⟨fun h => by rw [← h, ττ], fun h => by rw [h, ττ]⟩
theorem S_mul (M : Matrix ι ι (AdeleRingProduct E)) (a c) : (S * M) a c = M (u.τ a) c := by
  simp [mul_apply, u.hS]
theorem mul_S (M : Matrix ι ι (AdeleRingProduct E)) (a c) : (M * S) a c = M a (u.τ c) := by
  simp only [mul_apply, u.hS, mul_ite, mul_one, mul_zero]
  simp_rw [show ∀ b, (c = u.τ b) = (b = u.τ c) from fun b => propext ⟨fun h => by rw [h, ττ], fun h => by rw [h, ττ]⟩]
  simp
theorem S_sq : S * S = 1 := by
  refine Matrix.ext fun a c => ?_; rw [S_mul u, u.hS, one_apply, ττ]; simp [eq_comm]
theorem S_star : Sᴴ = S := by
  refine Matrix.ext fun a c => ?_; simp only [conjTranspose_apply, u.hS]
  by_cases h : a = u.τ c
  · rw [if_pos h, if_pos (by rw [h, ττ]), star_one]
  · rw [if_neg h, if_neg (fun e => h (by rw [e, ττ])), star_zero]
theorem conj_apply (M : Matrix ι ι (AdeleRingProduct E)) (a c) : (S * M * S) a c = M (u.τ a) (u.τ c) := by
  rw [mul_S u, S_mul u]
def th (g : GL ι (AdeleRingProduct E)) : GL ι (AdeleRingProduct E) :=
  ⟨S * (g⁻¹).valᴴ * S, S * g.valᴴ * S, by
    have : (g⁻¹).valᴴ * g.valᴴ = 1 := by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
    calc _ = S * ((g⁻¹).valᴴ * (S * S) * g.valᴴ) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(S_sq u), Matrix.mul_one, this, Matrix.mul_one, (S_sq u)], by
    have : g.valᴴ * (g⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
    calc _ = S * (g.valᴴ * (S * S) * (g⁻¹).valᴴ) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(S_sq u), Matrix.mul_one, this, Matrix.mul_one, (S_sq u)]⟩
theorem th_val (g : GL ι (AdeleRingProduct E)) : (th u g).val = S * (g⁻¹).valᴴ * S := rfl
theorem th_inv_val (g : GL ι (AdeleRingProduct E)) : ((th u g)⁻¹).val = S * g.valᴴ * S := rfl
theorem th_apply (g : GL ι (AdeleRingProduct E)) (a c) : (th u g).val a c = star ((g⁻¹).val (u.τ c) (u.τ a)) := by
  rw [th_val u, conj_apply, conjTranspose_apply]
theorem form_mul_form_mul (X : Matrix ι ι (AdeleRingProduct E)) : S * (S * X) = X := by rw [← Matrix.mul_assoc, S_sq u, Matrix.one_mul]
theorem th_mul (g h : GL ι (AdeleRingProduct E)) : th u (g * h) = th u g * th u h := Units.ext (by
  show S * ((g * h)⁻¹).valᴴ * S = S * (g⁻¹).valᴴ * S * (S * (h⁻¹).valᴴ * S)
  rw [_root_.mul_inv_rev, Units.val_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc, form_mul_form_mul u])
theorem th_one : th u 1 = 1 := Units.ext (by simp [th_val u, S_sq u])
theorem th_inv (g : GL ι (AdeleRingProduct E)) : th u g⁻¹ = (th u g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← th_mul u, inv_mul_cancel, th_one u])
theorem th_th (g : GL ι (AdeleRingProduct E)) : th u (th u g) = g := Units.ext (by
  rw [th_val u, th_inv_val u, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, S_star u]
  simp only [Matrix.mul_assoc, form_mul_form_mul u, S_sq u, Matrix.mul_one])
theorem mem_UG_iff_th_eq {g : GL ι (AdeleRingProduct E)} : g ∈ UG S ↔ th u g = g := by
  have key : th u g = g ↔ S * g.valᴴ * S = (g⁻¹).val := by
    rw [← _root_.inv_inj, Units.ext_iff, th_inv_val u]
  rw [key]
  show g.val * S * g.valᴴ = S ↔ _
  constructor
  · intro h
    calc S * g.valᴴ * S = (g⁻¹).val * (g.val * S * g.valᴴ) * S := by
          simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = _ := by rw [h, Matrix.mul_assoc, S_sq u, Matrix.mul_one]
  · intro h
    calc g.val * S * g.valᴴ = g.val * (S * g.valᴴ * S) * S := by simp only [Matrix.mul_assoc, S_sq u, Matrix.mul_one]
      _ = S := by rw [h, Units.mul_inv, Matrix.one_mul]
end
def VanishesBelowDepth (wt : ι → ℤ) (d : ℤ) {A : Type} [Zero A] (M : Matrix ι ι A) : Prop := ∀ a c, wt a - wt c < d → M a c = 0
variable {wt : ι → ℤ} {A : Type} [CommRing A]
theorem VanishesBelowDepth.mul {d d' : ℤ} {M N : Matrix ι ι A} (h : VanishesBelowDepth wt d M) (h' : VanishesBelowDepth wt d' N) : VanishesBelowDepth wt (d + d') (M * N) := fun a c hac => by
  rw [mul_apply]; refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : wt a - wt b < d
  · rw [h a b hb, zero_mul]
  · rw [h' b c (by omega), mul_zero]
theorem VanishesBelowDepth.add {d : ℤ} {M N : Matrix ι ι A} (h : VanishesBelowDepth wt d M) (h' : VanishesBelowDepth wt d N) : VanishesBelowDepth wt d (M + N) := fun a c hac => by
  rw [Matrix.add_apply, h a c hac, h' a c hac, add_zero]
theorem VanishesBelowDepth.sub {d : ℤ} {M N : Matrix ι ι A} (h : VanishesBelowDepth wt d M) (h' : VanishesBelowDepth wt d N) : VanishesBelowDepth wt d (M - N) := fun a c hac => by
  rw [Matrix.sub_apply, h a c hac, h' a c hac, sub_zero]
theorem VanishesBelowDepth.neg {d : ℤ} {M : Matrix ι ι A} (h : VanishesBelowDepth wt d M) : VanishesBelowDepth wt d (-M) := fun a c hac => by
  rw [Matrix.neg_apply, h a c hac, neg_zero]
theorem VanishesBelowDepth.smul {d : ℤ} {M : Matrix ι ι A} (h : VanishesBelowDepth wt d M) (r : A) : VanishesBelowDepth wt d (r • M) := fun a c hac => by
  rw [Matrix.smul_apply, h a c hac, smul_zero]
theorem VanishesBelowDepth.mono {d d' : ℤ} {M : Matrix ι ι A} (h : VanishesBelowDepth wt d M) (hd : d' ≤ d) : VanishesBelowDepth wt d' M := fun a c hac => h a c (by omega)
theorem Dp_one : VanishesBelowDepth wt 0 (1 : Matrix ι ι A) := fun a c hac => one_apply_ne (by rintro rfl; omega)
theorem Dp_zero (d : ℤ) : VanishesBelowDepth wt d (0 : Matrix ι ι A) := fun _ _ _ => rfl
theorem VanishesBelowDepth.eq_zero {d : ℤ} {M : Matrix ι ι A} (h : VanishesBelowDepth wt d M) (hd : ∀ a c, wt a - wt c < d) : M = 0 :=
  Matrix.ext fun a c => h a c (hd a c)
theorem Dp_pow {d : ℤ} {M : Matrix ι ι A} (h : VanishesBelowDepth wt d M) (k : ℕ) : VanishesBelowDepth wt (k * d) (M ^ k) := by
  induction k with
  | zero => simpa using Dp_one
  | succ k ih => rw [pow_succ]; convert ih.mul h using 1; push_cast; ring
theorem Dp_inv {M : Matrix ι ι A} (h : VanishesBelowDepth wt 0 M) (hM : IsUnit M.det) : VanishesBelowDepth wt 0 M⁻¹ := by
  have : Invertible M := M.invertibleOfIsUnitDet hM
  have hb : M.BlockTriangular fun i => -wt i := fun i j hij => h i j (by simp only at hij; omega)
  have := blockTriangular_inv_of_blockTriangular hb
  intro a c hac
  exact this (by simp only; omega)
theorem Dp_diag {M : Matrix ι ι A} (h : VanishesBelowDepth wt 0 M) (h' : VanishesBelowDepth wt 0 Mᵀ) (a c) (hac : a ≠ c) (hw : Function.Injective wt) :
    M a c = 0 := by
  rcases lt_or_gt_of_ne (fun e => hac (hw e)) with e | e
  · exact h a c (by omega)
  · exact h' c a (by omega)
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem conj_Dp {d : ℤ} {M : Matrix ι ι (AdeleRingProduct E)} (h : VanishesBelowDepth u.wt d M) : VanishesBelowDepth u.wt d (S * Mᴴ * S) := fun a c hac => by
  rw [conj_apply u, conjTranspose_apply, h _ _ (by rw [u.neg, u.neg]; omega), star_zero]
theorem th_Dp {g : GL ι (AdeleRingProduct E)} (h : VanishesBelowDepth u.wt 0 g.val) : VanishesBelowDepth u.wt 0 (th u g).val := by
  have : VanishesBelowDepth u.wt 0 (g⁻¹).val := by
    rw [Matrix.coe_units_inv]; exact Dp_inv h ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit)
  exact conj_Dp u this
theorem eV_star (v : Pl E) (x : AdeleRingProduct E) : eV v (star x) = DefiniteUnitaryGroup.cw (cA E) (AutomorphyLiftingStatement.cPl_cPl v) (eV (cP v) x) :=
  DefiniteUnitaryGroup.c_apply (cA E) (AutomorphyLiftingStatement.cPl_cPl v) x.2
theorem norm_cw_le_one_iff {w v : Pl E} (h : AutomorphyLiftingStatement.conjPlace E w = v) (z : Fv E w) : ‖DefiniteUnitaryGroup.cw (cA E) h z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff, Valued.toNormedField.norm_le_one_iff, DefiniteUnitaryGroup.valuation_localConj]
theorem norm_eV_star_le (v : Pl E) (x : AdeleRingProduct E) : ‖eV v (star x)‖ ≤ 1 ↔ ‖eV (cP v) x‖ ≤ 1 := by
  rw [eV_star, norm_cw_le_one_iff]
theorem intM_th_of_intM_inv {v : Pl E} {g : GL ι (AdeleRingProduct E)} (h : IsIntegralMatrix₃ (cP v) ((g⁻¹).val.map (eV (cP v)))) :
    IsIntegralMatrix₃ v ((th u g).val.map (eV v)) := fun a c => by
  rw [Matrix.map_apply, th_apply u, norm_eV_star_le]; exact h _ _
theorem empty_case (w : AutomorphicRepresentationsGL.RP E) : False :=
  (InfinitePlace.not_isReal_iff_isComplex.2 (NumberField.IsTotallyComplex.isComplex w.1)) w.2
theorem th_mem_KK {k : GL ι (AdeleRingProduct E)} (hk : k ∈ AdelicMaximalCompact₂ E ι) : th u k ∈ AdelicMaximalCompact₂ E ι := by
  obtain ⟨⟨-, h2⟩, h3⟩ := LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk
  refine LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => (empty_case w).elim, fun w => ?_⟩, fun v => ?_⟩
  · have hw : (k.val.map (eC w)) * (k.val.map (eC w))ᴴ = 1 := h2 w
    have hw' : (k.val.map (eC w))ᴴ * (k.val.map (eC w)) = 1 := mul_eq_one_comm.1 hw
    have hi : (k⁻¹).val.map (eC w) = (k.val.map (eC w))ᴴ := by
      have e : (k⁻¹).val.map (eC w) * k.val.map (eC w) = 1 := by
        rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      calc _ = (k⁻¹).val.map (eC w) * (k.val.map (eC w) * (k.val.map (eC w))ᴴ) := by rw [hw, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
    set P := S.map (eC w)
    have hP : P * P = 1 := by rw [← Matrix.map_mul, S_sq u, Matrix.map_one _ (map_zero _) (map_one _)]
    have hP' : Pᴴ = P := by
      rw [← conjTranspose_map _ (fun x => (eC_map_star w x).symm), S_star u]
    have e : (th u k).val.map (eC w) = P * k.val.map (eC w) * P := by
      rw [th_val u, Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (fun x => (eC_map_star w x).symm), hi,
        conjTranspose_conjTranspose]
    show (th u k).val.map (eC w) * ((th u k).val.map (eC w))ᴴ = 1
    rw [e, conjTranspose_mul, conjTranspose_mul, hP']
    calc _ = P * (k.val.map (eC w) * (P * P) * (k.val.map (eC w))ᴴ) * P := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP, Matrix.mul_one, hw, Matrix.mul_one, hP]
  · have hv := SymplecticTransfer.mem_integralGLSubgroup.1 (h3 (cP v))
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨intM_th_of_intM_inv u hv.2, ?_⟩
    have : (GeneralLinearGroup.map (eV v) (th u k))⁻¹ = GeneralLinearGroup.map (eV v) (th u k⁻¹) := by
      rw [th_inv u, map_inv]
    rw [this]
    exact intM_th_of_intM_inv u (by simpa using hv.1)
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
def rx (e : ι ≃ κ) : GL ι (AdeleRingProduct E) ≃* GL κ (AdeleRingProduct E) := Units.mapEquiv (reindexAlgEquiv (AdeleRingProduct E) (AdeleRingProduct E) e).toMulEquiv
theorem rx_val_eq_submatrix₂ (e : ι ≃ κ) (g : GL ι (AdeleRingProduct E)) : (rx e g).val = g.val.submatrix e.symm e.symm := rfl
theorem rx_symm_rx (e : ι ≃ κ) (g : GL ι (AdeleRingProduct E)) : rx e.symm (rx e g) = g := Units.ext (by
  rw [rx_val_eq_submatrix₂, rx_val_eq_submatrix₂]; exact Matrix.ext fun a c => by simp)
theorem rx_mem_KK (e : ι ≃ κ) {k : GL ι (AdeleRingProduct E)} (hk : k ∈ AdelicMaximalCompact₂ E ι) : rx e k ∈ AdelicMaximalCompact₂ E κ := by
  obtain ⟨⟨-, h2⟩, h3⟩ := LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk
  refine LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => (empty_case w).elim, fun w => ?_⟩, fun v => ?_⟩
  · have hw : (k.val.map (eC w)) * (k.val.map (eC w))ᴴ = 1 := h2 w
    show (rx e k).val.map (eC w) * ((rx e k).val.map (eC w))ᴴ = 1
    rw [rx_val_eq_submatrix₂, ← Matrix.submatrix_map, conjTranspose_submatrix, submatrix_mul_equiv _ _ _ e.symm, hw,
      submatrix_one_equiv]
  · have hv := SymplecticTransfer.mem_integralGLSubgroup.1 (h3 v)
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a c => hv.1 _ _, fun a c => ?_⟩
    have : (GeneralLinearGroup.map (eV v) (rx e k))⁻¹ = GeneralLinearGroup.map (eV v) (rx e k⁻¹) := by
      rw [map_inv, map_inv]
    rw [this]; exact hv.2 _ _
theorem iwasawa_decomposition_weight_order {wt : ι → ℤ} (hw : Function.Injective wt) (g : GL ι (AdeleRingProduct E)) :
    ∃ b, ∃ k ∈ AdelicMaximalCompact₂ E ι, VanishesBelowDepth wt 0 b.val ∧ g = b * k := by
  letI : LinearOrder ι := LinearOrder.lift' (fun i => -wt i) (fun a b h => hw (neg_injective h))
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  obtain ⟨b, k, hk, hb, h⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL (rx e.toEquiv g)
  refine ⟨rx e.toEquiv.symm b, rx e.toEquiv.symm k, rx_mem_KK _ hk, fun a c hac => ?_, ?_⟩
  · rw [rx_val_eq_submatrix₂, submatrix_apply, Equiv.symm_symm]
    refine hb ?_
    show e c < e a
    rw [e.lt_iff_lt]
    show -wt c < -wt a
    omega
  · rw [← map_mul, ← h, rx_symm_rx]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] {wt : ι → ℤ}
  {A : Type} [CommRing A]
theorem det_Dp (hw : Function.Injective wt) {M : Matrix ι ι A} (h : VanishesBelowDepth wt 0 M) : M.det = ∏ a, M a a := by
  let _ : LinearOrder ι := LinearOrder.lift' (fun i => -wt i) (fun a b h => hw (neg_injective h))
  exact det_of_isUpperTriangular (fun i j (hij : j < i) => h i j (by change -wt j < -wt i at hij; omega))
theorem Dp_mul_diag (hw : Function.Injective wt) {M N : Matrix ι ι A} (h : VanishesBelowDepth wt 0 M) (h' : VanishesBelowDepth wt 0 N) (a : ι) :
    (M * N) a a = M a a * N a a := by
  rw [mul_apply, Finset.sum_eq_single a]
  · intro c _ hc
    rcases lt_or_gt_of_ne (fun e => hc (hw e)) with e | e
    · rw [h' c a (by omega), mul_zero]
    · rw [h a c (by omega), zero_mul]
  · simp
theorem Dp_unit_diag (hw : Function.Injective wt) {x : GL ι A} (h : VanishesBelowDepth wt 0 x.val) (a : ι) :
    (x⁻¹).val a a * x.val a a = 1 := by
  have h' : VanishesBelowDepth wt 0 (x⁻¹).val := by
    rw [Matrix.coe_units_inv]; exact Dp_inv h ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit)
  rw [← Dp_mul_diag hw h' h, Units.inv_mul, one_apply_eq]
theorem Dp_map {d : ℤ} {B : Type} [CommRing B] (f : A →+* B) {M : Matrix ι ι A} (h : VanishesBelowDepth wt d M) :
    VanishesBelowDepth wt d (M.map f) := fun a c hac => by rw [Matrix.map_apply, h a c hac, map_zero]
theorem arch_diag (hw : Function.Injective wt) {k : GL ι (AdeleRingProduct E)} (hk : k ∈ AdelicMaximalCompact₂ E ι) (h : VanishesBelowDepth wt 0 k.val) (w : AutomorphicRepresentationsGL.CP E)
    {a c : ι} (hac : a ≠ c) : eC w (k.val a c) = 0 := by
  have hu : k.val.map (eC w) * (k.val.map (eC w))ᴴ = 1 := (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk).1.2 w
  set K := k.val.map (eC w)
  have hK : VanishesBelowDepth wt 0 K := Dp_map _ h
  have hd : IsUnit K.det := by
    have := congrArg det hu
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hi : K⁻¹ = Kᴴ := Matrix.inv_eq_right_inv hu
  have h2 : VanishesBelowDepth wt 0 Kᴴ := hi ▸ Dp_inv hK hd
  refine Dp_diag hK (fun x y hxy => ?_) a c hac hw
  have := h2 x y hxy
  rw [conjTranspose_apply, star_eq_zero] at this
  rw [transpose_apply]; exact this
theorem arch_norm (hw : Function.Injective wt) {k : GL ι (AdeleRingProduct E)} (hk : k ∈ AdelicMaximalCompact₂ E ι) (h : VanishesBelowDepth wt 0 k.val) (w : AutomorphicRepresentationsGL.CP E)
    (a : ι) : ‖eC w (k.val a a)‖ = 1 := by
  have hu : k.val.map (eC w) * (k.val.map (eC w))ᴴ = 1 := (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk).1.2 w
  have := congrFun (congrFun hu a) a
  rw [mul_apply, Finset.sum_eq_single a, one_apply_eq, conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
    RCLike.mul_conj] at this
  · have h2 : ‖eC w (k.val a a)‖ = 1 ∨ ((‖eC w (k.val a a)‖ : ℝ) : ℂ) = -1 := by simpa using this
    rcases h2 with h2 | h2
    · exact h2
    · have := congrArg Complex.re h2
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at this
      linarith [norm_nonneg (eC w (k.val a a))]
  · intro c _ hc
    rw [Matrix.map_apply, arch_diag hw hk h w (Ne.symm hc), zero_mul]
  · simp
def K1 (z : AdeleRingProduct E) : Prop := (∀ w, ‖eC w z‖ = 1) ∧ ∀ v, ‖eV v z‖ = 1
theorem K1_diag (hw : Function.Injective wt) {k : GL ι (AdeleRingProduct E)} (hk : k ∈ AdelicMaximalCompact₂ E ι) (h : VanishesBelowDepth wt 0 k.val) (a : ι) :
    K1 (k.val a a) := by
  refine ⟨fun w => arch_norm hw hk h w a, fun v => ?_⟩
  have hv := SymplecticTransfer.mem_integralGLSubgroup.1 ((LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk).2 v)
  have e := congrArg (eV v) (Dp_unit_diag hw h a)
  rw [map_mul, map_one] at e
  have h1 : ‖eV v (k.val a a)‖ ≤ 1 := hv.1 a a
  have h2 : ‖eV v ((k⁻¹).val a a)‖ ≤ 1 := by have := hv.2 a a; rw [← map_inv] at this; exact this
  have h3 := congrArg norm e
  rw [norm_mul, norm_one] at h3
  by_contra hne
  have : ‖eV v (k.val a a)‖ < 1 := lt_of_le_of_ne h1 hne
  nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (eV v (k.val a a)))]
theorem K1_unit {z : AdeleRingProduct E} (h : K1 z) : IsUnit z := by
  have h0 : ∀ w, eC w z ≠ 0 := fun w e => by have := h.1 w; rw [e, norm_zero] at this; exact zero_ne_one this
  let y : AdeleRingProduct E := ((fun w => (empty_case w).elim, fun w => (eC w z)⁻¹),
    AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => (eV v z)⁻¹) (.of_forall fun v => by rw [norm_inv, h.2 v, inv_one]))
  refine IsUnit.of_mul_eq_one y (LocalHarmonicAnalysis.FlathNumberField.adele_ext_of_components (fun w => (empty_case w).elim) (fun w => ?_) fun v => ?_)
  · rw [map_mul, map_one]; exact mul_inv_cancel₀ (h0 w)
  · rw [map_mul, map_one]
    have hv : eV v z ≠ 0 := fun e => by have := h.2 v; rw [e, norm_zero] at this; exact zero_ne_one this
    exact mul_inv_cancel₀ hv
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem Dp_top {A : Type} [CommRing A] {M : Matrix ι ι A} (h : VanishesBelowDepth u.wt (2 * u.n + 1) M) : M = 0 :=
  h.eq_zero fun a c => by have := u.bd a; have := u.bd c; rw [abs_le] at *; omega
theorem Dp_nil {A : Type} [CommRing A] {X : Matrix ι ι A} (h : VanishesBelowDepth u.wt 1 X) : IsNilpotent X :=
  ⟨2 * u.n + 1, Dp_top u (by simpa using Dp_pow h (2 * u.n + 1))⟩
def U1 {X : Matrix ι ι (AdeleRingProduct E)} (h : VanishesBelowDepth u.wt 1 X) : GL ι (AdeleRingProduct E) := (IsNilpotent.isUnit_one_add (Dp_nil u h)).unit
theorem U1_val {X : Matrix ι ι (AdeleRingProduct E)} (h : VanishesBelowDepth u.wt 1 X) : (U1 u h).val = 1 + X := rfl
theorem U1_Dp {X : Matrix ι ι (AdeleRingProduct E)} (h : VanishesBelowDepth u.wt 1 X) : VanishesBelowDepth u.wt 0 (U1 u h).val := Dp_one.add (h.mono (by norm_num))
theorem U1_mem_KK {X : Matrix ι ι (AdeleRingProduct E)} (h : VanishesBelowDepth u.wt 1 X) (h1 : ∀ w a c, eC w (X a c) = 0)
    (h2 : ∀ v a c, ‖eV v (X a c)‖ ≤ 1) : U1 u h ∈ AdelicMaximalCompact₂ E ι := by
  refine LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => (empty_case w).elim, fun w => ?_⟩, fun v => ?_⟩
  · have : GeneralLinearGroup.map (eC w) (U1 u h) = 1 := Units.ext (Matrix.ext fun a c => by
      show eC w ((1 + X) a c) = (1 : Matrix ι ι ℂ) a c
      rw [Matrix.add_apply, map_add, h1, add_zero, one_apply, one_apply]; split_ifs <;> simp)
    rw [this]; exact one_mem _
  · refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a c => ?_, ?_⟩
    · show ‖eV v ((1 + X) a c)‖ ≤ 1
      rw [Matrix.add_apply, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h2 v a c))
      rw [one_apply]; split_ifs <;> simp
    · show ‖(RingHom.mapMatrix (eV v) (1 + X)).det‖ = 1
      rw [← RingHom.map_det, det_Dp (M := 1 + X) u.inj (U1_Dp u h)]
      rw [Finset.prod_eq_one fun a _ => by rw [Matrix.add_apply, h a a (by simp), add_zero, one_apply_eq],
        map_one, norm_one]
variable {e : AdeleRingProduct E} (he : e + star e = 1) (hev : ∀ v, ‖eV v e‖ ≤ 1)
include he hev
theorem uni_step {x : GL ι (AdeleRingProduct E)} (hx : x ∈ AdelicMaximalCompact₂ E ι) (hθ : th u x = x⁻¹) {d : ℤ} (hd : 1 ≤ d)
    (hX : VanishesBelowDepth u.wt d (x.val - 1)) : ∃ c ∈ AdelicMaximalCompact₂ E ι, VanishesBelowDepth u.wt 0 c.val ∧ c⁻¹ * x * th u c ∈ AdelicMaximalCompact₂ E ι ∧
      th u (c⁻¹ * x * th u c) = (c⁻¹ * x * th u c)⁻¹ ∧ VanishesBelowDepth u.wt (d + 1) ((c⁻¹ * x * th u c).val - 1) ∧
      ∀ c', c⁻¹ * x * th u c = c' * (th u c')⁻¹ → x = (c * c') * (th u (c * c'))⁻¹ := by
  set X := x.val - 1 with hXd
  have hx0 : VanishesBelowDepth u.wt 0 x.val := by
    have : x.val = 1 + X := by rw [hXd]; abel
    rw [this]; exact Dp_one.add (hX.mono (by omega))
  have h1 : VanishesBelowDepth u.wt 1 (e • X) := (hX.smul e).mono hd
  set c := U1 u h1 with hc
  have cK : c ∈ AdelicMaximalCompact₂ E ι := by
    refine U1_mem_KK u h1 (fun w a b => ?_) fun v a b => ?_
    · rw [Matrix.smul_apply, smul_eq_mul, map_mul, hXd, Matrix.sub_apply, map_sub]
      by_cases hab : a = b
      · subst hab; rw [one_apply_eq, map_one]
        have := hX a a (by omega)
        rw [hXd, Matrix.sub_apply, one_apply_eq] at this
        rw [sub_eq_zero.1 this, map_one, sub_self, mul_zero]
      · rw [arch_diag u.inj hx hx0 w hab, one_apply_ne hab, map_zero, sub_zero, mul_zero]
    · rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
      refine mul_le_one₀ (hev v) (norm_nonneg _) ?_
      rw [hXd, Matrix.sub_apply, map_sub]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((SymplecticTransfer.mem_integralGLSubgroup.1 ((LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hx).2 v)).1 a b) ?_)
      rw [norm_neg, one_apply]; split_ifs <;> simp
  have cD : VanishesBelowDepth u.wt 0 c.val := U1_Dp u h1
  refine ⟨c, cK, cD, mul_mem (mul_mem (inv_mem cK) hx) (th_mem_KK u cK), ?_, ?_, fun c' h' => ?_⟩
  · rw [th_mul, th_mul, th_th, th_inv, hθ]; group
  ·
    have hSX : S * Xᴴ * S = X := by
      have : S * x.valᴴ * S = x.val := by rw [← th_inv_val u, hθ, inv_inv]
      rw [hXd, conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, S_sq u, this]
    have hQ : ((th u c)⁻¹).val = 1 + star e • X := by
      rw [th_inv_val u, U1_val, conjTranspose_add, conjTranspose_one, conjTranspose_smul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_one, S_sq u, Matrix.mul_smul, Matrix.smul_mul, hSX]
    have hPQ : c.val * ((th u c)⁻¹).val = 1 + X + (e * star e) • (X * X) := by
      have : (1 + e • X) * (1 + star e • X) = 1 + (e • X + star e • X) + (e • X) * (star e • X) := by
        simp only [add_mul, mul_add, one_mul, mul_one]; abel
      rw [hQ, U1_val, this, ← add_smul, he, one_smul, smul_mul_smul_comm]
    have key : (c⁻¹ * x * th u c).val - 1 = (c⁻¹).val * (-(e * star e) • (X * X)) * (th u c).val := by
      have e1 : (c⁻¹ * x * th u c).val = (c⁻¹).val * x.val * (th u c).val := rfl
      have e2 : (1 : Matrix ι ι (AdeleRingProduct E)) = (c⁻¹).val * (c.val * ((th u c)⁻¹).val) * (th u c).val := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Units.inv_mul]
      rw [e1, e2, hPQ, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      rw [hXd, neg_smul]; abel
    rw [key]
    have hi : VanishesBelowDepth u.wt 0 (c⁻¹).val := by
      rw [Matrix.coe_units_inv]; exact Dp_inv cD ((Matrix.isUnit_iff_isUnit_det _).1 c.isUnit)
    have := (hi.mul (((hX.mul hX).smul (-(e * star e))))).mul (th_Dp u cD)
    exact this.mono (by omega)
  · have : x = c * (c⁻¹ * x * th u c) * (th u c)⁻¹ := by group
    rw [this, h', th_mul]; group
theorem uni_split (m : ℕ) : ∀ x : GL ι (AdeleRingProduct E), x ∈ AdelicMaximalCompact₂ E ι → th u x = x⁻¹ →
    VanishesBelowDepth u.wt ((2 * u.n + 1 : ℤ) - m) (x.val - 1) → 1 ≤ (2 * u.n + 1 : ℤ) - m →
    ∃ c ∈ AdelicMaximalCompact₂ E ι, VanishesBelowDepth u.wt 0 c.val ∧ x = c * (th u c)⁻¹ := by
  induction m with
  | zero =>
    intro x _ _ hX _
    have : x = 1 := Units.ext (sub_eq_zero.1 (Dp_top u (by simpa using hX)))
    exact ⟨1, one_mem _, by simpa using (Dp_one : VanishesBelowDepth u.wt 0 (1 : Matrix ι ι (AdeleRingProduct E))), by rw [this, th_one, inv_one, mul_one]⟩
  | succ m ih =>
    intro x hx hθ hX hd
    obtain ⟨c, cK, cD, h1, h2, h3, h4⟩ := uni_step u he hev hx hθ (d := (2 * u.n + 1 : ℤ) - (m + 1 : ℕ)) hd hX
    obtain ⟨c', c'K, c'D, e'⟩ := ih _ h1 h2 (by convert h3 using 2; push_cast; ring) (by push_cast at hd ⊢; omega)
    exact ⟨c * c', mul_mem cK c'K, by simpa using cD.mul c'D, h4 c' e'⟩
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix
noncomputable section
namespace UnitaryWhittaker
open UnitaryLift SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
def StUniRed : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (ι : Type) [Fintype ι] [DecidableEq ι]
  (S : Matrix ι ι (AdeleRingProduct E)) (u : UnitaryBorelDatum S), ∃ ω : Set (GL ι (AdeleRingProduct E)), IsCompact ω ∧ (∀ x ∈ ω, Rad u.wt x.val) ∧
    ∀ n : GL ι (AdeleRingProduct E), n ∈ UG S → Rad u.wt n.val → ∃ ν : GL ι E, GeneralLinearGroup.map (φK E) ν ∈ UG S ∧
      Rad u.wt (GeneralLinearGroup.map (φK E) ν).val ∧ GeneralLinearGroup.map (φK E) ν * n ∈ ω
end UnitaryWhittaker
end
end
