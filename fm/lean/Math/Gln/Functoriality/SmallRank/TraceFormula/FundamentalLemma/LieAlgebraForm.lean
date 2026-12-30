import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.KappaLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.Statement
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.Herbrand
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
variable {K : Type} [NormedField K] [StarRing K] {N : ℕ}
def IntegralHermitianMatrices (K : Type) [NormedField K] [StarRing K] (N : ℕ) : Set (Matrix (Fin N) (Fin N) K) := {X | Xᴴ = X ∧ ∀ i j, ‖X i j‖ ≤ 1}
def hermitianConjugacySetoid (K : Type) [NormedField K] [StarRing K] (N : ℕ) : Setoid (IntegralHermitianMatrices K N) where
  r X Y := ∃ k ∈ IntegralUnitaryGroup₂ K N, Y.1 = k.val * X.1 * (k⁻¹ : GL (Fin N) K).val
  iseqv := by
    refine ⟨fun X => ⟨1, Subgroup.one_mem _, by simp⟩, ?_, ?_⟩
    · rintro X Y ⟨k, hk, e⟩
      refine ⟨k⁻¹, Subgroup.inv_mem _ hk, ?_⟩
      rw [e]; simp [Matrix.mul_assoc]
    · rintro X Y Z ⟨k, hk, e⟩ ⟨l, hl, e'⟩
      refine ⟨l * k, Subgroup.mul_mem _ hl hk, ?_⟩
      rw [e', e]; simp [Matrix.mul_assoc]
def T0H (X : Matrix (Fin N) (Fin N) K) : Subgroup (GL (Fin N) K) :=
  Subgroup.closure {t | t.valᴴ * t.val = 1 ∧ t.val * X = X * t.val ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1}
def hermitianCentraliserIndex (X : Matrix (Fin N) (Fin N) K) : ℕ := (IntegralUnitaryGroup₂ K N).relIndex (T0H X)
def hermitianKappaSign (A : K[X]) (X : Matrix (Fin N) (Fin N) K) : ℤ :=
  if ∃ B : Matrix (Fin N) (Fin A.natDegree) K, Bᴴ * B = 1 ∧ aeval X A * B = 0 then 1 else -1
def HermitianClassesWithCharpoly (N : ℕ) (P : K[X]) : Set (Quotient (hermitianConjugacySetoid K N)) := {c | (Quotient.out c).1.charpoly = P}
def StableHermitianCount (N : ℕ) (P : K[X]) : ℤ := ∑ᶠ c ∈ HermitianClassesWithCharpoly N P, (hermitianCentraliserIndex (Quotient.out c).1 : ℤ)
def KappaHermitianCount (N : ℕ) (A B : K[X]) : ℤ := ∑ᶠ c ∈ HermitianClassesWithCharpoly N (A * B), hermitianKappaSign A (Quotient.out c).1 * (hermitianCentraliserIndex (Quotient.out c).1 : ℤ)
def IsMonicStarFixed (P : K[X]) : Prop := P.Monic ∧ ∀ n, star (P.coeff n) = P.coeff n
def HermitianUnitLemma : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∀ (a b : ℕ) (A B : K[X]) (m : ℤ), IsMonicStarFixed A → IsMonicStarFixed B → A.natDegree = a →
  B.natDegree = b → (A * B).Separable → ‖A.resultant B a b‖ = ‖ϖ‖ ^ m →
  (KappaHermitianCount (a + b) A B : ℚ) = (-(q : ℚ)) ^ m * StableHermitianCount a A * StableHermitianCount b B
def CayleyReduction : Prop := HermitianUnitLemma → UnitaryFundamentalLemma
def HermitianOfLatticeLemma : Prop := Fl.KappaLatticeIdentity₂ → HermitianUnitLemma
end UnitaryTraceFormula
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

def HasIntegralCoefficients₂ {K : Type} [NormedField K] (P : K[X]) : Prop := ∀ n, ‖P.coeff n‖ ≤ 1

def KappaLatticeSum {F : Type} [NormedField F] (q : ℕ) (a b : F) {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂]
    [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F) : ℤ :=
  ∑ᶠ h : (A₁ × A₂)ˣ ⧸ QuadraticNormSubgroup a b (A₁ × A₂),
      (eps (a := a) (b := b) q l₁ ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂).1 : ℤ) *
      (SelfDualOrbitCount (a := a) (b := b) (l₁.coprod l₂) (X₁, X₂) ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂) : ℤ)

def IsStarFixedLocalField (K : Type) [NormedField K] [StarRing K] (F : Subfield K) (q : ℕ) (ϖ : K) : Prop :=
  (∀ x : K, x ∈ F ↔ star x = x) ∧ ∃ hϖ : ϖ ∈ F, LF F q ⟨ϖ, hϖ⟩ ∧ ∃ (a b : F) (ω : K), IsUnramifiedQuadratic F a b ∧ ‖ω‖ ≤ 1 ∧
    ω ^ 2 = (a : K) + (b : K) * ω ∧ star ω = (b : K) - ω ∧ ∀ z : K, ∃ u v : F, z = (u : K) + (v : K) * ω

def ExistsStarFixedLocalField : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∃ F : Subfield K, IsStarFixedLocalField K F q ϖ

def HermitianClassLatticeCorrespondence : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∀ F : Subfield K, IsStarFixedLocalField K F q ϖ → ∀ (a b : ℕ) (A B : K[X]), IsMonicStarFixed A → IsMonicStarFixed B →
  A.natDegree = a → B.natDegree = b → (A * B).Separable → HasIntegralCoefficients₂ A → HasIntegralCoefficients₂ B →
  ∃ (hϖ : ϖ ∈ F) (a' b' : F) (Q₁ Q₂ : F[X]) (l₁ : AdjoinRoot Q₁ →ₗ[F] F) (l₂ : AdjoinRoot Q₂ →ₗ[F] F),
    Q₁.map F.subtype = A ∧ Q₂.map F.subtype = B ∧ IsReduced (AdjoinRoot Q₁) ∧ IsReduced (AdjoinRoot Q₂) ∧
    Dat F q ⟨ϖ, hϖ⟩ a' b' (AdjoinRoot Q₁ × AdjoinRoot Q₂) (AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) (l₁.coprod l₂) ∧
    KappaHermitianCount (a + b) A B = KappaLatticeSum q a' b' (AdjoinRoot.root Q₁) (AdjoinRoot.root Q₂) l₁ l₂ ∧
    StableHermitianCount a A = StableLatticeCount (a := a') (b := b') l₁ (AdjoinRoot.root Q₁) ∧ StableHermitianCount b B = StableLatticeCount (a := a') (b := b') l₂ (AdjoinRoot.root Q₂)

def OrderIndexEqResultantPower : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ : F) (Q₁ Q₂ : F[X]) (m : ℤ), LF F q ϖ → Q₁.Monic → Q₂.Monic →
  HasIntegralCoefficients₂ Q₁ → HasIntegralCoefficients₂ Q₂ → (Q₁ * Q₂).Separable → ‖Q₁.resultant Q₂ Q₁.natDegree Q₂.natDegree‖ = ‖ϖ‖ ^ m →
  chi q ((MonogenicOrder (F := F) (AdjoinRoot.root Q₁)).prod (MonogenicOrder (F := F) (AdjoinRoot.root Q₂)))
    (MonogenicOrder (F := F) ((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂)) = m

def HermitianCountsVanishOfNonintegral : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∀ (a b : ℕ) (A B : K[X]), IsMonicStarFixed A → IsMonicStarFixed B → ¬ (HasIntegralCoefficients₂ A ∧ HasIntegralCoefficients₂ B) →
  KappaHermitianCount (a + b) A B = 0 ∧ StableHermitianCount a A * StableHermitianCount b B = 0

def Gen (K : Type) [NormedField K] [StarRing K] (F : Subfield K) (a b : F) (ω : K) : Prop :=
  IsUnramifiedQuadratic F a b ∧ ‖ω‖ ≤ 1 ∧ ω ^ 2 = (a : K) + (b : K) * ω ∧ star ω = (b : K) - ω ∧ ∀ z : K, ∃ u v : F, z = (u : K) + (v : K) * ω

def DirectSumFunctionalLemma : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ : F) (Q₁ Q₂ : F[X]), LF F q ϖ → Q₁.Monic → Q₂.Monic →
  HasIntegralCoefficients₂ Q₁ → HasIntegralCoefficients₂ Q₂ → (Q₁ * Q₂).Separable → ∃ (l₁ : AdjoinRoot Q₁ →ₗ[F] F) (l₂ : AdjoinRoot Q₂ →ₗ[F] F),
    FiniteDimensional F (AdjoinRoot Q₁ × AdjoinRoot Q₂) ∧
    Algebra.adjoin F {((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂)} = ⊤ ∧
    IsIntegral (oF F) ((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂) ∧
    IsSelfDualOrder (l₁.coprod l₂) ((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂) ∧
    IsReduced (AdjoinRoot Q₁) ∧ IsReduced (AdjoinRoot Q₂) ∧
    (∀ y : AdjoinRoot Q₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0) ∧ (∀ y : AdjoinRoot Q₂, y ≠ 0 → ∃ x, l₂ (x * y) ≠ 0)

def StableClassCount : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∀ F : Subfield K, IsStarFixedLocalField K F q ϖ → ∀ (a' b' : F) (ω : K), Gen K F a' b' ω →
  ∀ (Q : F[X]) (l : AdjoinRoot Q →ₗ[F] F), Q.Monic → HasIntegralCoefficients₂ Q → Q.Separable → (∀ y : AdjoinRoot Q, y ≠ 0 → ∃ x, l (x * y) ≠ 0) →
    StableHermitianCount Q.natDegree (Q.map F.subtype) = StableLatticeCount (a := a') (b := b') l (AdjoinRoot.root Q)

def KappaCountCorrespondence : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∀ F : Subfield K, IsStarFixedLocalField K F q ϖ → ∀ (a' b' : F) (ω : K), Gen K F a' b' ω →
  ∀ (Q₁ Q₂ : F[X]) (l₁ : AdjoinRoot Q₁ →ₗ[F] F) (l₂ : AdjoinRoot Q₂ →ₗ[F] F), Q₁.Monic → Q₂.Monic → HasIntegralCoefficients₂ Q₁ → HasIntegralCoefficients₂ Q₂ →
    (Q₁ * Q₂).Separable → (∀ y : AdjoinRoot Q₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0) →
    (∀ y : AdjoinRoot Q₂, y ≠ 0 → ∃ x, l₂ (x * y) ≠ 0) →
    KappaHermitianCount (Q₁.natDegree + Q₂.natDegree) (Q₁.map F.subtype) (Q₂.map F.subtype) =
      KappaLatticeSum q a' b' (AdjoinRoot.root Q₁) (AdjoinRoot.root Q₂) l₁ l₂

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

theorem hermitianOfLatticeLemma_of_steps (hF : ExistsStarFixedLocalField) (hC : HermitianClassLatticeCorrespondence) (hR : OrderIndexEqResultantPower) (hV : HermitianCountsVanishOfNonintegral) : HermitianOfLatticeLemma := by
  intro hLK K _ _ q ϖ hK a b A B m hA hB ha hb hsep hres
  by_cases hI : HasIntegralCoefficients₂ A ∧ HasIntegralCoefficients₂ B
  swap
  · obtain ⟨h1, h2⟩ := hV K q ϖ hK a b A B hA hB hI
    have : ((StableHermitianCount a A : ℚ) * (StableHermitianCount b B : ℚ)) = 0 := by exact_mod_cast h2
    rw [h1, mul_assoc, this]; simp
  obtain ⟨F, hFD⟩ := hF K q ϖ hK
  obtain ⟨hϖ, a', b', Q₁, Q₂, l₁, l₂, e₁, e₂, hr₁, hr₂, hD, hO, hS₁, hS₂⟩ :=
    hC K q ϖ hK F hFD a b A B hA hB ha hb hsep hI.1 hI.2
  have hinj : Function.Injective F.subtype := Subtype.val_injective
  have hd₁ : Q₁.natDegree = a := by rw [← ha, ← e₁, natDegree_map_eq_of_injective hinj]
  have hd₂ : Q₂.natDegree = b := by rw [← hb, ← e₂, natDegree_map_eq_of_injective hinj]
  have hm₁ : Q₁.Monic := by rw [← monic_map_iff (f := F.subtype), e₁]; exact hA.1
  have hm₂ : Q₂.Monic := by rw [← monic_map_iff (f := F.subtype), e₂]; exact hB.1
  have hi₁ : HasIntegralCoefficients₂ Q₁ := fun n => by
    have := hI.1 n; rw [← e₁, coeff_map] at this; exact this
  have hi₂ : HasIntegralCoefficients₂ Q₂ := fun n => by
    have := hI.2 n; rw [← e₂, coeff_map] at this; exact this
  have hs : (Q₁ * Q₂).Separable := by
    rw [← separable_map F.subtype, Polynomial.map_mul, e₁, e₂]; exact hsep
  have hres' : ‖Q₁.resultant Q₂ Q₁.natDegree Q₂.natDegree‖ = ‖(⟨ϖ, hϖ⟩ : F)‖ ^ m := by
    rw [hd₁, hd₂]
    have := hres; rw [← e₁, ← e₂, resultant_map_map] at this; exact this
  have hchi := hR F q ⟨ϖ, hϖ⟩ Q₁ Q₂ m hD.1 hm₁ hm₂ hi₁ hi₂ hs hres'
  have key := hLK F q ⟨ϖ, hϖ⟩ a' b' (AdjoinRoot Q₁) (AdjoinRoot Q₂) (AdjoinRoot.root Q₁)
    (AdjoinRoot.root Q₂) l₁ l₂ hD hr₁ hr₂
  rw [hchi] at key
  rw [hO, hS₁, hS₂]
  exact key

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

variable {K : Type} [NormedField K]

def closedUnitBallSubring₈ (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx

theorem hasIntegralCoefficients_charpoly [IsUltrametricDist K] {N : ℕ} (X : Matrix (Fin N) (Fin N) K) (h : ∀ i j, ‖X i j‖ ≤ 1) :
    HasIntegralCoefficients₂ X.charpoly := by
  intro n
  let M : Matrix (Fin N) (Fin N) (closedUnitBallSubring₈ K) := fun i j => ⟨X i j, h i j⟩
  have hM : M.map (closedUnitBallSubring₈ K).subtype = X := by ext i j; rfl
  rw [← hM, Matrix.charpoly_map, coeff_map]
  exact (M.charpoly.coeff n).2

theorem hasIntegralCoefficients_of_monic_mul [IsUltrametricDist K] {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (h : HasIntegralCoefficients₂ (A * B)) : HasIntegralCoefficients₂ A := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm := gaussNorm_mul (c := 1) hna one_pos A B
  have g1 : ∀ P : K[X], P.Monic → 1 ≤ P.gaussNorm (NormedField.toAbsoluteValue K) 1 := fun P hP => by
    have := P.le_gaussNorm (NormedField.toAbsoluteValue K) zero_le_one P.natDegree
    simpa [NormedField.toAbsoluteValue, hP.coeff_natDegree] using this
  have le1 : (A * B).gaussNorm (NormedField.toAbsoluteValue K) 1 ≤ 1 := by
    obtain ⟨i, hi⟩ := (A * B).exists_eq_gaussNorm (NormedField.toAbsoluteValue K) 1
    rw [hi]; simpa [NormedField.toAbsoluteValue] using h i
  intro n
  have hc := A.le_gaussNorm (NormedField.toAbsoluteValue K) zero_le_one n
  simp only [one_pow, mul_one] at hc
  have hB1 := g1 B hB
  have hA0 := A.gaussNorm_nonneg (NormedField.toAbsoluteValue K) zero_le_one
  have : A.gaussNorm (NormedField.toAbsoluteValue K) 1 ≤ 1 := by nlinarith
  exact hc.trans this

variable [StarRing K]

theorem hermitianClassesWithCharpoly_eq_empty [IsUltrametricDist K] {N : ℕ} {P : K[X]} (h : ¬ HasIntegralCoefficients₂ P) : HermitianClassesWithCharpoly (K := K) N P = ∅ := by
  ext c
  simp only [HermitianClassesWithCharpoly, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hc
  exact h (hc ▸ hasIntegralCoefficients_charpoly _ (Quotient.out c).2.2)

theorem stableHermitianCount_eq_zero [IsUltrametricDist K] {N : ℕ} {P : K[X]} (h : ¬ HasIntegralCoefficients₂ P) : StableHermitianCount (K := K) N P = 0 := by
  unfold StableHermitianCount; rw [hermitianClassesWithCharpoly_eq_empty h]; simp

theorem kappaHermitianCount_eq_zero [IsUltrametricDist K] {N : ℕ} {A B : K[X]} (h : ¬ HasIntegralCoefficients₂ (A * B)) : KappaHermitianCount (K := K) N A B = 0 := by
  unfold KappaHermitianCount; rw [hermitianClassesWithCharpoly_eq_empty h]; simp

theorem tVan : HermitianCountsVanishOfNonintegral := by
  intro K _ _ q ϖ hK a b A B hA hB hI
  have := hK.ultra
  by_cases h1 : HasIntegralCoefficients₂ A
  · have h2 : ¬ HasIntegralCoefficients₂ B := fun h2 => hI ⟨h1, h2⟩
    have h3 : ¬ HasIntegralCoefficients₂ (A * B) := fun h3 => h2 (hasIntegralCoefficients_of_monic_mul hB.1 hA.1 (mul_comm A B ▸ h3))
    exact ⟨kappaHermitianCount_eq_zero h3, by rw [stableHermitianCount_eq_zero h2, mul_zero]⟩
  · have h3 : ¬ HasIntegralCoefficients₂ (A * B) := fun h3 => h1 (hasIntegralCoefficients_of_monic_mul hA.1 hB.1 h3)
    exact ⟨kappaHermitianCount_eq_zero h3, by rw [stableHermitianCount_eq_zero h1, zero_mul]⟩

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

variable {K : Type} [NormedField K]

section ultra
variable [IsUltrametricDist K]
theorem norm_add_le_max_norm (x y : K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y
theorem norm_sub_le_max_norm₁₀ (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by simpa [sub_eq_add_neg] using norm_add_le_max_norm x (-y)
theorem norm_add_lt_one₂ {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 := (norm_add_le_max_norm x y).trans_lt (max_lt hx hy)
theorem norm_sub_lt_one₂ {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := (norm_sub_le_max_norm₁₀ x y).trans_lt (max_lt hx hy)
theorem add_le1 {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 := (norm_add_le_max_norm x y).trans (max_le hx hy)
theorem sub_le1 {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := (norm_sub_le_max_norm₁₀ x y).trans (max_le hx hy)
omit [IsUltrametricDist K] in
theorem mul_le1 {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
omit [IsUltrametricDist K] in
theorem norm_mul_lt_one₃ {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy) hx
end ultra

variable [StarRing K]

def StarFixedField (K : Type) [NormedField K] [StarRing K] : Subfield K := (starRingEnd K).eqLocusField (RingHom.id K)

theorem mem_starFixedField {x : K} : x ∈ StarFixedField K ↔ star x = x := by
  rw [StarFixedField, RingHom.mem_eqLocusField]; rfl

variable (ω : K)
def omegaCoordinate (z : K) : K := (z - star z) / (ω - star ω)
def uco (z : K) : K := z - omegaCoordinate ω z * ω

theorem dec (z : K) : z = uco ω z + omegaCoordinate ω z * ω := by simp [uco]

variable {ω} (hne : ω - star ω ≠ 0)
include hne

omit hne in
theorem star_omegaCoordinate (z : K) : star (omegaCoordinate ω z) = omegaCoordinate ω z := by
  unfold omegaCoordinate
  rw [star_div₀, star_sub, star_sub, star_star, star_star, ← neg_sub z, ← neg_sub ω, neg_div_neg_eq]

theorem star_oneCoordinate (z : K) : star (uco ω z) = uco ω z := by
  have h1 : omegaCoordinate ω z * (ω - star ω) = z - star z := div_mul_cancel₀ _ hne
  unfold uco
  rw [star_sub, star_mul, star_omegaCoordinate]
  linear_combination h1

omit hne in
theorem coord_small [IsUltrametricDist K] (iso : ∀ x : K, ‖star x‖ = ‖x‖) (hω : ‖ω - star ω‖ = 1) (hω1 : ‖ω‖ ≤ 1)
    {u v : K} (hu : star u = u) (hv : star v = v) (h : ‖u + v * ω‖ < 1) : ‖u‖ < 1 ∧ ‖v‖ < 1 := by
  have e : u + v * ω - star (u + v * ω) = v * (ω - star ω) := by
    rw [star_add, star_mul, hu, hv]; ring
  have hv1 : ‖v‖ < 1 := by
    have := norm_sub_lt_one₂ h (show ‖star (u + v * ω)‖ < 1 by rwa [iso])
    rwa [e, norm_mul, hω, mul_one] at this
  refine ⟨?_, hv1⟩
  have : u = (u + v * ω) - v * ω := by ring
  rw [this]; exact norm_sub_lt_one₂ h (norm_mul_lt_one₃ hv1 hω1)

omit hne in
theorem norm_omegaCoordinate_le_one [IsUltrametricDist K] (iso : ∀ x : K, ‖star x‖ = ‖x‖) (hω : ‖ω - star ω‖ = 1) {z : K} (hz : ‖z‖ ≤ 1) :
    ‖omegaCoordinate ω z‖ ≤ 1 := by
  unfold omegaCoordinate; rw [norm_div, hω, div_one]; exact sub_le1 hz (by rwa [iso])

theorem norm_oneCoordinate_le_one [IsUltrametricDist K] (iso : ∀ x : K, ‖star x‖ = ‖x‖) (hω : ‖ω - star ω‖ = 1) (hω1 : ‖ω‖ ≤ 1)
    {z : K} (hz : ‖z‖ ≤ 1) : ‖uco ω z‖ ≤ 1 :=
  sub_le1 hz (mul_le1 (norm_omegaCoordinate_le_one iso hω hz) hω1)

omit hne in
theorem norm_omega_quadratic_eval_eq_one [IsUltrametricDist K] (iso : ∀ x : K, ‖star x‖ = ‖x‖) (hω : ‖ω - star ω‖ = 1) (hω1 : ‖ω‖ ≤ 1)
    {x : K} (hx : star x = x) (hx1 : ‖x‖ ≤ 1) : ‖x ^ 2 - (ω + star ω) * x - (-(ω * star ω))‖ = 1 := by
  have e : x ^ 2 - (ω + star ω) * x - (-(ω * star ω)) = (x - ω) * star (x - ω) := by
    rw [star_sub, hx]; ring
  have h1 : ‖x - ω‖ ≤ 1 := sub_le1 hx1 hω1
  have h2 : ¬ ‖x - ω‖ < 1 := fun h => by
    have := norm_sub_lt_one₂ (show ‖star (x - ω)‖ < 1 by rwa [iso]) h
    rw [star_sub, hx, show x - star ω - (x - ω) = ω - star ω by ring, hω] at this
    exact lt_irrefl _ this
  rw [e, norm_mul, iso, le_antisymm h1 (not_lt.mp h2), one_mul]

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

variable {K : Type} [NormedField K] [StarRing K] [IsUltrametricDist K] {ω : K}

theorem card_aux (iso : ∀ x : K, ‖star x‖ = ‖x‖) (hω : ‖ω - star ω‖ = 1) (hω1 : ‖ω‖ ≤ 1) (hne : ω - star ω ≠ 0)
    {q : ℕ} (s : Finset K) (hs : s.card = q ^ 2) (h1 : ∀ x ∈ s, ‖x‖ ≤ 1)
    (h2 : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ < 1 → x = y) (h3 : ∀ x : K, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ < 1) :
    ∃ T : Finset K, T.card = q ∧ (∀ x ∈ T, star x = x) ∧ (∀ x ∈ T, ‖x‖ ≤ 1) ∧
      (∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ < 1 → x = y) ∧ ∀ x : K, star x = x → ‖x‖ ≤ 1 → ∃ y ∈ T, ‖x - y‖ < 1 := by
  set T := (s.filter (fun y => ‖y - star y‖ < 1)).image (uco ω) with hT
  have near : ∀ y : K, ‖y - star y‖ < 1 → ‖y - uco ω y‖ < 1 := fun y hy => by
    have : y - uco ω y = omegaCoordinate ω y * ω := by simp [uco]
    rw [this]; refine norm_mul_lt_one₃ ?_ hω1
    unfold omegaCoordinate; rwa [norm_div, hω, div_one]
  have memT : ∀ x, x ∈ T ↔ ∃ y ∈ s, ‖y - star y‖ < 1 ∧ uco ω y = x := fun x => by
    simp [hT, Finset.mem_image, Finset.mem_filter, and_assoc]
  have tfix : ∀ x ∈ T, star x = x := fun x hx => by
    obtain ⟨y, -, -, rfl⟩ := (memT x).1 hx; exact star_oneCoordinate hne y
  have tle : ∀ x ∈ T, ‖x‖ ≤ 1 := fun x hx => by
    obtain ⟨y, hy, -, rfl⟩ := (memT x).1 hx; exact norm_oneCoordinate_le_one hne iso hω hω1 (h1 y hy)
  have tdis : ∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ < 1 → x = y := fun x hx y hy hxy => by
    obtain ⟨x', hx', hx'', rfl⟩ := (memT x).1 hx
    obtain ⟨y', hy', hy'', rfl⟩ := (memT y).1 hy
    have : x' - y' = (x' - uco ω x') + (uco ω x' - uco ω y') - (y' - uco ω y') := by ring
    have hh : ‖x' - y'‖ < 1 := by rw [this]; exact norm_sub_lt_one₂ (norm_add_lt_one₂ (near x' hx'') hxy) (near y' hy'')
    rw [h2 x' hx' y' hy' hh]
  have tcov : ∀ x : K, star x = x → ‖x‖ ≤ 1 → ∃ y ∈ T, ‖x - y‖ < 1 := fun x hx hx1 => by
    obtain ⟨y, hy, hxy⟩ := h3 x hx1
    have hyy : ‖y - star y‖ < 1 := by
      have e : y - star y = -(x - y) + star (x - y) := by rw [star_sub, hx]; ring
      rw [e]; exact norm_add_lt_one₂ (by rwa [norm_neg]) (by rwa [iso])
    refine ⟨uco ω y, (memT _).2 ⟨y, hy, hyy, rfl⟩, ?_⟩
    have : x - uco ω y = (x - y) + (y - uco ω y) := by ring
    rw [this]; exact norm_add_lt_one₂ hxy (near y hyy)
  refine ⟨T, ?_, tfix, tle, tdis, tcov⟩
  let rep : K → K := fun x => if h : ∃ t ∈ T, ‖x - t‖ < 1 then Classical.choose h else 0
  have hrep : ∀ x : K, star x = x → ‖x‖ ≤ 1 → rep x ∈ T ∧ ‖x - rep x‖ < 1 := fun x hx hx1 => by
    have h := tcov x hx hx1
    simp only [rep, dif_pos h]; exact Classical.choose_spec h
  have repeq : ∀ x : K, star x = x → ‖x‖ ≤ 1 → ∀ t ∈ T, ‖x - t‖ < 1 → rep x = t := fun x hx hx1 t ht hxt => by
    obtain ⟨m, hm⟩ := hrep x hx hx1
    refine tdis _ m t ht ?_
    have : rep x - t = (x - t) - (x - rep x) := by ring
    rw [this]; exact norm_sub_lt_one₂ hxt hm
  have cs : s.card = (T ×ˢ T).card := by
    refine Finset.card_bij (fun y _ => (rep (uco ω y), rep (omegaCoordinate ω y))) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_product.2 ⟨(hrep _ (star_oneCoordinate hne y) (norm_oneCoordinate_le_one hne iso hω hω1 (h1 y hy))).1,
        (hrep _ (star_omegaCoordinate y) (norm_omegaCoordinate_le_one iso hω (h1 y hy))).1⟩
    · intro y hy y' hy' e
      simp only [Prod.mk.injEq] at e
      have a1 := (hrep _ (star_oneCoordinate hne y) (norm_oneCoordinate_le_one hne iso hω hω1 (h1 y hy))).2
      have a2 := (hrep _ (star_oneCoordinate hne y') (norm_oneCoordinate_le_one hne iso hω hω1 (h1 y' hy'))).2
      have b1 := (hrep _ (star_omegaCoordinate y) (norm_omegaCoordinate_le_one iso hω (h1 y hy))).2
      have b2 := (hrep _ (star_omegaCoordinate y') (norm_omegaCoordinate_le_one iso hω (h1 y' hy'))).2
      rw [e.1] at a1; rw [e.2] at b1
      have hu : ‖uco ω y - uco ω y'‖ < 1 := by
        have : uco ω y - uco ω y' = (uco ω y - rep (uco ω y')) - (uco ω y' - rep (uco ω y')) := by ring
        rw [this]; exact norm_sub_lt_one₂ a1 a2
      have hv : ‖omegaCoordinate ω y - omegaCoordinate ω y'‖ < 1 := by
        have : omegaCoordinate ω y - omegaCoordinate ω y' = (omegaCoordinate ω y - rep (omegaCoordinate ω y')) - (omegaCoordinate ω y' - rep (omegaCoordinate ω y')) := by ring
        rw [this]; exact norm_sub_lt_one₂ b1 b2
      refine h2 y hy y' hy' ?_
      have : y - y' = (uco ω y - uco ω y') + (omegaCoordinate ω y - omegaCoordinate ω y') * ω := by
        rw [dec ω y, dec ω y']; simp only [uco]; ring
      rw [this]; exact norm_add_lt_one₂ hu (norm_mul_lt_one₃ hv hω1)
    · intro p hp
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.1 hp
      have hz : ‖p.1 + p.2 * ω‖ ≤ 1 := add_le1 (tle _ ht1) (mul_le1 (tle _ ht2) hω1)
      obtain ⟨y, hy, hyz⟩ := h3 _ hz
      have e : p.1 + p.2 * ω - y = (p.1 - uco ω y) + (p.2 - omegaCoordinate ω y) * ω := by
        rw [dec ω y]; simp only [uco]; ring
      rw [e] at hyz
      have c := coord_small iso hω hω1 (by rw [star_sub, tfix _ ht1, star_oneCoordinate hne])
        (by rw [star_sub, tfix _ ht2, star_omegaCoordinate]) hyz
      refine ⟨y, hy, ?_⟩
      ext
      · exact repeq _ (star_oneCoordinate hne y) (norm_oneCoordinate_le_one hne iso hω hω1 (h1 y hy)) _ ht1 (by rw [← norm_neg, neg_sub]; exact c.1)
      · exact repeq _ (star_omegaCoordinate y) (norm_omegaCoordinate_le_one iso hω (h1 y hy)) _ ht2 (by rw [← norm_neg, neg_sub]; exact c.2)
  rw [Finset.card_product, hs, ← sq] at cs
  exact (Nat.pow_left_injective two_ne_zero cs).symm

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

theorem tFix : ExistsStarFixedLocalField := by
  intro K _ _ q ϖ hK
  have := hK.ultra
  obtain ⟨ω, hω1, hω⟩ := hK.unr
  have hne : ω - star ω ≠ 0 := fun h => by rw [h, norm_zero] at hω; exact zero_ne_one hω
  have iso := hK.iso
  have hϖ : ϖ ∈ StarFixedField K := mem_starFixedField.2 hK.fix
  have hcl : IsClosed (StarFixedField K : Set K) := by
    have hc : Continuous (star : K → K) := (Isometry.of_dist_eq fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← star_sub, iso]).continuous
    have : (StarFixedField K : Set K) = {x | star x = x} := by ext x; exact mem_starFixedField
    rw [this]; exact isClosed_eq hc continuous_id
  obtain ⟨s, hs, h1, h2, h3⟩ := hK.card
  obtain ⟨T, hTc, tfix, tle, tdis, tcov⟩ := card_aux iso hω hω1 hne s hs h1 h2 h3
  have ha : star (-(ω * star ω)) = -(ω * star ω) := by rw [star_neg, star_mul, star_star, mul_comm]
  have hb : star (ω + star ω) = ω + star ω := by rw [star_add, star_star, add_comm]
  refine ⟨StarFixedField K, fun x => mem_starFixedField, hϖ, ?_, ⟨_, mem_starFixedField.2 ha⟩, ⟨_, mem_starFixedField.2 hb⟩, ω, ?_, hω1, ?_, ?_, ?_⟩
  · have := hK.ch
    have := hK.proper
    refine ⟨inferInstance, IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (fun x y => norm_add_le_max_norm (x : K) (y : K)), ProperSpace.of_isClosed hcl,
      fun h => hK.ne (congrArg Subtype.val h), hK.lt, fun x hx => hK.disc x hx, ?_⟩
    refine ⟨T.subtype (· ∈ StarFixedField K), ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => mem_starFixedField.2 (tfix x hx)), hTc]
    · intro x hx; exact tle _ (Finset.mem_subtype.1 hx)
    · intro x hx y hy hxy; exact Subtype.ext (tdis _ (Finset.mem_subtype.1 hx) _ (Finset.mem_subtype.1 hy) hxy)
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := tcov x (mem_starFixedField.1 x.2) hx
      exact ⟨⟨y, mem_starFixedField.2 (tfix y hy)⟩, Finset.mem_subtype.2 hy, hxy⟩
  · refine ⟨?_, ?_, ?_⟩
    · show ‖-(ω * star ω)‖ ≤ 1
      rw [norm_neg]; exact mul_le1 hω1 (by rwa [iso])
    · show ‖ω + star ω‖ ≤ 1
      exact add_le1 hω1 (by rwa [iso])
    · intro x hx
      exact norm_omega_quadratic_eval_eq_one iso hω hω1 (mem_starFixedField.1 x.2) hx
  · show ω ^ 2 = -(ω * star ω) + (ω + star ω) * ω
    ring
  · show star ω = (ω + star ω) - ω
    ring
  · intro z
    exact ⟨⟨_, mem_starFixedField.2 (star_oneCoordinate hne z)⟩, ⟨_, mem_starFixedField.2 (star_omegaCoordinate z)⟩, dec ω z⟩

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

theorem lift_aux {K : Type} [NormedField K] [StarRing K] (F : Subfield K) (hmem : ∀ x : K, x ∈ F ↔ star x = x)
    {A : K[X]} (hA : IsMonicStarFixed A) (hI : HasIntegralCoefficients₂ A) :
    ∃ Q : F[X], Q.map F.subtype = A ∧ Q.natDegree = A.natDegree ∧ Q.Monic ∧ HasIntegralCoefficients₂ Q := by
  have hl : A ∈ lifts F.subtype := (lifts_iff_coeff_lifts A).2 fun n => ⟨⟨_, (hmem _).2 (hA.2 n)⟩, rfl⟩
  obtain ⟨Q, e, hd, hm⟩ := lifts_and_natDegree_eq_and_monic hl hA.1
  refine ⟨Q, e, hd, hm, fun n => ?_⟩
  have := hI n; rw [← e, coeff_map] at this; exact this

theorem tCor_of (hL : DirectSumFunctionalLemma) (hS : StableClassCount) (hO : KappaCountCorrespondence) : HermitianClassLatticeCorrespondence := by
  intro K _ _ q ϖ hK F hFD a b A B hA hB ha hb hsep hIA hIB
  have hFD' := hFD
  obtain ⟨hmem, hϖ, hLF, a', b', ω, hQE, hω1, hω2, hωs, hdec⟩ := hFD'
  have hG : Gen K F a' b' ω := ⟨hQE, hω1, hω2, hωs, hdec⟩
  obtain ⟨Q₁, e₁, d₁, m₁, i₁⟩ := lift_aux F hmem hA hIA
  obtain ⟨Q₂, e₂, d₂, m₂, i₂⟩ := lift_aux F hmem hB hIB
  have hs : (Q₁ * Q₂).Separable := by
    rw [← separable_map F.subtype, Polynomial.map_mul, e₁, e₂]; exact hsep
  obtain ⟨l₁, l₂, fd, adj, int, sdr, r₁, r₂, n₁, n₂⟩ := hL F q ⟨ϖ, hϖ⟩ Q₁ Q₂ hLF m₁ m₂ i₁ i₂ hs
  refine ⟨hϖ, a', b', Q₁, Q₂, l₁, l₂, e₁, e₂, r₁, r₂, ⟨hLF, hQE, fd, adj, int, sdr⟩, ?_, ?_, ?_⟩
  · have := hO K q ϖ hK F hFD a' b' ω hG Q₁ Q₂ l₁ l₂ m₁ m₂ i₁ i₂ hs n₁ n₂
    rw [e₁, e₂, d₁, d₂, ha, hb] at this; exact this
  · have := hS K q ϖ hK F hFD a' b' ω hG Q₁ l₁ m₁ i₁ hs.of_mul_left n₁
    rw [e₁, d₁, ha] at this; exact this
  · have := hS K q ϖ hK F hFD a' b' ω hG Q₂ l₂ m₂ i₂ hs.of_mul_right n₂
    rw [e₂, d₂, hb] at this; exact this

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem lift_int {P : F[X]} (h : HasIntegralCoefficients₂ P) : ∃ P' : (oF F)[X], P'.map (oF F).subtype = P :=
  (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := (oF F).subtype) P).2 fun n => ⟨⟨P.coeff n, LatticeVolumeRatio.mem_integerRing_iff_norm_le_one₂.2 (h n)⟩, rfl⟩)

theorem lift_monic {Q : F[X]} (hQ : Q.Monic) (h : HasIntegralCoefficients₂ Q) : ∃ Q' : (oF F)[X], Q'.map (oF F).subtype = Q ∧ Q'.Monic := by
  obtain ⟨Q', e, -, hm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := (oF F).subtype) Q).2 fun n => ⟨⟨Q.coeff n, LatticeVolumeRatio.mem_integerRing_iff_norm_le_one₂.2 (h n)⟩, rfl⟩) hQ
  exact ⟨Q', e, hm⟩

theorem hasIntegralCoefficients_map_subtype (P : (oF F)[X]) : HasIntegralCoefficients₂ (P.map (oF F).subtype) := fun n => by
  rw [coeff_map]; exact LatticeVolumeRatio.mem_integerRing_iff_norm_le_one₂.1 (P.coeff n).2

theorem hasIntegralCoefficients_modByMonic {Q : F[X]} (hQ : Q.Monic) (hI : HasIntegralCoefficients₂ Q) {P : F[X]} (h : HasIntegralCoefficients₂ P) : HasIntegralCoefficients₂ (P %ₘ Q) := by
  obtain ⟨P', eP⟩ := lift_int h
  obtain ⟨Q', eQ, hm⟩ := lift_monic hQ hI
  rw [← eP, ← eQ, ← map_modByMonic _ hm]
  exact hasIntegralCoefficients_map_subtype _

theorem hasIntegralCoefficients_mul₂ {P P' : F[X]} (h : HasIntegralCoefficients₂ P) (h' : HasIntegralCoefficients₂ P') : HasIntegralCoefficients₂ (P * P') := by
  obtain ⟨A, rfl⟩ := lift_int h
  obtain ⟨B, rfl⟩ := lift_int h'
  rw [← Polynomial.map_mul]; exact hasIntegralCoefficients_map_subtype _

variable {Q : F[X]} (hQ : Q.Monic)
include hQ

def cf (y : AdjoinRoot Q) (i : ℕ) : F := (AdjoinRoot.modByMonicHom hQ y).coeff i

theorem powerCoordinate_mk (P : F[X]) (i : ℕ) : cf hQ (AdjoinRoot.mk Q P) i = (P %ₘ Q).coeff i := by
  simp [cf, AdjoinRoot.modByMonicHom_mk]

theorem powerCoordinate_add (x y : AdjoinRoot Q) (i : ℕ) : cf hQ (x + y) i = cf hQ x i + cf hQ y i := by
  simp [cf, map_add]

theorem powerCoordinate_smul (c : F) (y : AdjoinRoot Q) (i : ℕ) : cf hQ (c • y) i = c * cf hQ y i := by
  simp [cf, map_smul]

theorem mk_modByMonicHom (y : AdjoinRoot Q) : AdjoinRoot.mk Q (AdjoinRoot.modByMonicHom hQ y) = y :=
  AdjoinRoot.mk_leftInverse hQ y

theorem cf_eq_zero_of_natDegree_le (y : AdjoinRoot Q) {i : ℕ} (hi : Q.natDegree ≤ i) : cf hQ y i = 0 := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [powerCoordinate_mk]
  refine coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_modByMonic_lt _ hQ) ?_)
  rw [degree_eq_natDegree hQ.ne_zero]; exact_mod_cast hi

theorem repr_eq (y : AdjoinRoot Q) (i : Fin Q.natDegree) : (AdjoinRoot.powerBasis' hQ).basis.repr y i = cf hQ y i :=
  AdjoinRoot.powerBasisAux'_repr_apply_to_fun hQ y i

theorem sum_powerCoordinate_smul_root_pow (y : AdjoinRoot Q) :
    ∑ i : Fin Q.natDegree, cf hQ y i • (AdjoinRoot.root Q) ^ (i : ℕ) = y := by
  have := (AdjoinRoot.powerBasis' hQ).basis.sum_repr y
  conv_rhs => rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_eq, PowerBasis.coe_basis]
  rfl

theorem norm_cf_root_pow_le_one (hI : HasIntegralCoefficients₂ Q) (k i : ℕ) : ‖cf hQ ((AdjoinRoot.root Q) ^ k) i‖ ≤ 1 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, powerCoordinate_mk]
  exact hasIntegralCoefficients_modByMonic hQ hI (hasIntegralCoefficients_map_subtype (X ^ k) |> fun h => by simpa using h) i

theorem mem_monogenicOrder_adjoinRoot_iff (hI : HasIntegralCoefficients₂ Q) (y : AdjoinRoot Q) : y ∈ MonogenicOrder (F := F) (AdjoinRoot.root Q) ↔ ∀ i, ‖cf hQ y i‖ ≤ 1 := by
  constructor
  · intro hy
    let S : Submodule (oF F) (AdjoinRoot Q) :=
      { carrier := {y | ∀ i, ‖cf hQ y i‖ ≤ 1}
        add_mem' := fun {a b} ha hb i => by rw [powerCoordinate_add]; exact add_le1 (ha i) (hb i)
        zero_mem' := fun i => by simp [cf]
        smul_mem' := fun c {a} ha i => by
          change ‖cf hQ ((c : F) • a) i‖ ≤ 1
          rw [powerCoordinate_smul, norm_mul]; exact mul_le_one₀ (LatticeVolumeRatio.mem_integerRing_iff_norm_le_one₂.1 c.2) (norm_nonneg _) (ha i) }
    have : MonogenicOrder (F := F) (AdjoinRoot.root Q) ≤ S := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩ i
      exact norm_cf_root_pow_le_one hQ hI k i
    exact this hy
  · intro h
    rw [← sum_powerCoordinate_smul_root_pow hQ y]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : cf hQ y i • (AdjoinRoot.root Q) ^ (i : ℕ) =
        (⟨cf hQ y i, LatticeVolumeRatio.mem_integerRing_iff_norm_le_one₂.2 (h i)⟩ : oF F) • (AdjoinRoot.root Q) ^ (i : ℕ) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem mk_mem_monogenicOrder (hI : HasIntegralCoefficients₂ Q) {P : F[X]} (h : HasIntegralCoefficients₂ P) : AdjoinRoot.mk Q P ∈ MonogenicOrder (F := F) (AdjoinRoot.root Q) := by
  rw [mem_monogenicOrder_adjoinRoot_iff hQ hI]; intro i; rw [powerCoordinate_mk]; exact hasIntegralCoefficients_modByMonic hQ hI h i

theorem mul_mem_monogenicOrder_adjoinRoot (hI : HasIntegralCoefficients₂ Q) {x y : AdjoinRoot Q} (hx : x ∈ MonogenicOrder (F := F) (AdjoinRoot.root Q))
    (hy : y ∈ MonogenicOrder (F := F) (AdjoinRoot.root Q)) : x * y ∈ MonogenicOrder (F := F) (AdjoinRoot.root Q) := by
  have ix : HasIntegralCoefficients₂ (AdjoinRoot.modByMonicHom hQ x) := (mem_monogenicOrder_adjoinRoot_iff hQ hI x).1 hx
  have iy : HasIntegralCoefficients₂ (AdjoinRoot.modByMonicHom hQ y) := (mem_monogenicOrder_adjoinRoot_iff hQ hI y).1 hy
  rw [← mk_modByMonicHom hQ x, ← mk_modByMonicHom hQ y, ← map_mul]
  exact mk_mem_monogenicOrder hQ hI (hasIntegralCoefficients_mul₂ ix iy)

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianClassLattices
open UnitaryTraceFormula.Fl

variable {F : Type} [NormedField F]

theorem reduced_of_sep {Q : F[X]} (hs : Q.Separable) : IsReduced (AdjoinRoot Q) := by
  refine ⟨fun y ⟨k, hk⟩ => ?_⟩
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero] at hk
    have : Subsingleton (AdjoinRoot Q) := subsingleton_of_zero_eq_one hk.symm
    exact Subsingleton.elim _ _
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hk
  rw [AdjoinRoot.mk_eq_zero]
  exact (hs.squarefree.dvd_pow_iff_dvd hk0.ne').1 hk

variable [IsUltrametricDist F] {q : ℕ} {ϖ : F}

theorem nondegenerate_of_isSelfDualOrder (hF : LF F q ϖ) {P : F[X]} (hP : P.Monic) (hI : HasIntegralCoefficients₂ P) (lam : AdjoinRoot P →ₗ[F] F)
    (hs : IsSelfDualOrder lam (AdjoinRoot.root P)) (z : AdjoinRoot P) (hz : ∀ y, lam (y * z) = 0) : z = 0 := by
  have key : ∀ c : F, ∀ i, ‖c * cf hP z i‖ ≤ 1 := fun c i => by
    have hm : c • z ∈ MonogenicOrder (F := F) (AdjoinRoot.root P) := (hs (c • z)).1 fun x _ => by
      rw [mul_smul_comm, map_smul, hz, smul_zero, norm_zero]; exact zero_le_one
    rw [← powerCoordinate_smul]; exact (mem_monogenicOrder_adjoinRoot_iff hP hI _).1 hm i
  have h0 : ∀ i, cf hP z i = 0 := fun i => by
    by_contra hne
    have := key ((cf hP z i)⁻¹ * ϖ⁻¹) i
    rw [mul_assoc, mul_comm ϖ⁻¹, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, norm_inv] at this
    have hlt := hF.lt
    have hpos : 0 < ‖ϖ‖ := norm_pos_iff.2 hF.ne
    have := (inv_le_one₀ hpos).1 this
    linarith
  rw [← sum_powerCoordinate_smul_root_pow hP z]; simp [h0]

theorem int_root {P : F[X]} (hP : P.Monic) (hI : HasIntegralCoefficients₂ P) {B : Type} [CommRing B] [Algebra F B] (x : B)
    (hx : aeval x P = 0) : IsIntegral (oF F) x := by
  obtain ⟨P', e, hm⟩ := lift_monic hP hI
  refine ⟨P', hm, ?_⟩
  have : aeval x (P'.map (algebraMap (oF F) F)) = 0 := by
    have e' : P'.map (algebraMap (oF F) F) = P := e
    rw [e']; exact hx
  rw [aeval_map_algebraMap] at this
  rwa [aeval_def] at this

end UnitaryTraceFormula.HermitianClassLattices
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [StarRing K] [IsUltrametricDist K] {N : ℕ}
lemma IsIntegralMatrix₁₁.ct (iso : ∀ x : K, ‖star x‖ = ‖x‖) {m n : Type} {A : Matrix m n K} (ha : IsIntegralMatrix₁₁ A) : IsIntegralMatrix₁₁ Aᴴ := fun i j => by
  rw [Matrix.conjTranspose_apply, iso]; exact ha j i
lemma inv_val {g : GL (Fin N) K} (h : g.valᴴ * g.val = 1) : (g⁻¹ : GL (Fin N) K).val = g.valᴴ := by
  calc (g⁻¹ : GL (Fin N) K).val = (g.valᴴ * g.val) * (g⁻¹ : GL (Fin N) K).val := by rw [h, one_mul]
    _ = g.valᴴ := by rw [mul_assoc, Units.mul_inv, mul_one]
lemma right_unit {g : Matrix (Fin N) (Fin N) K} (h : gᴴ * g = 1) : g * gᴴ = 1 := mul_eq_one_comm.1 h
def IntegralUnitaryGroup (iso : ∀ x : K, ‖star x‖ = ‖x‖) (N : ℕ) : Subgroup (GL (Fin N) K) where
  carrier := {g | g.valᴴ * g.val = 1 ∧ ∀ i j, ‖g.val i j‖ ≤ 1}
  mul_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    refine ⟨?_, IsIntegralMatrix₁₁.mul a2 b2⟩
    rw [Units.val_mul, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc a.valᴴ, a1, one_mul, b1]
  one_mem' := ⟨by simp, by rw [Units.val_one]; exact IsIntegralMatrix₁₁.one⟩
  inv_mem' := by
    rintro a ⟨a1, a2⟩
    have := inv_val a1
    refine ⟨?_, ?_⟩
    · rw [this, Matrix.conjTranspose_conjTranspose]; exact right_unit a1
    · rw [this]; exact IsIntegralMatrix₁₁.ct iso a2
lemma mem_integralUnitaryGroup_iff (iso : ∀ x : K, ‖star x‖ = ‖x‖) {g : GL (Fin N) K} :
    g ∈ IntegralUnitaryGroup₂ K N ↔ g.valᴴ * g.val = 1 ∧ ∀ i j, ‖g.val i j‖ ≤ 1 := by
  have : IntegralUnitaryGroup₂ K N = IntegralUnitaryGroup iso N := Subgroup.closure_eq (IntegralUnitaryGroup iso N)
  rw [this]; rfl
lemma T0_eq (γ : GL (Fin N) K) : T0 γ = T0H γ.val := by
  rw [T0, T0H]; congr 1
  ext t
  simp only [Set.mem_setOf_eq]
  have : Commute t γ ↔ t.val * γ.val = γ.val * t.val := by
    rw [Commute, SemiconjBy, Units.ext_iff]; rfl
  rw [this]
lemma idx_eq (γ : GL (Fin N) K) : idx γ = hermitianCentraliserIndex γ.val := by rw [idx, hermitianCentraliserIndex, T0_eq]
lemma gen_conj (iso : ∀ x : K, ‖star x‖ = ‖x‖) {k : GL (Fin N) K} (hk : k ∈ IntegralUnitaryGroup₂ K N) (X : Matrix (Fin N) (Fin N) K) {t : GL (Fin N) K}
    (ht : t.valᴴ * t.val = 1 ∧ t.val * X = X * t.val ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1) :
    (k * t * k⁻¹).valᴴ * (k * t * k⁻¹).val = 1 ∧ (k * t * k⁻¹).val * (k.val * X * (k⁻¹ : GL (Fin N) K).val) =
      (k.val * X * (k⁻¹ : GL (Fin N) K).val) * (k * t * k⁻¹).val ∧ ∀ n, ‖(k * t * k⁻¹).val.charpoly.coeff n‖ ≤ 1 := by
  have k1 := ((mem_integralUnitaryGroup_iff iso).1 hk).1
  have hi : (k⁻¹ : GL (Fin N) K).val = k.valᴴ := inv_val k1
  have k2 : k.val * k.valᴴ = 1 := right_unit k1
  obtain ⟨t1, t2, t3⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · simp only [Units.val_mul, hi, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = k.val * (t.valᴴ * (k.valᴴ * k.val) * t.val) * k.valᴴ := by simp only [mul_assoc]
      _ = k.val * (t.valᴴ * t.val) * k.valᴴ := by rw [k1, mul_one]
      _ = 1 := by rw [t1, mul_one, k2]
  · simp only [Units.val_mul, hi]
    calc _ = k.val * t.val * (k.valᴴ * k.val) * X * k.valᴴ := by simp only [mul_assoc]
      _ = k.val * (t.val * X) * k.valᴴ := by rw [k1]; simp only [mul_assoc, mul_one]
      _ = k.val * (X * t.val) * k.valᴴ := by rw [t2]
      _ = k.val * X * (k.valᴴ * k.val) * t.val * k.valᴴ := by rw [k1]; simp only [mul_assoc, mul_one]
      _ = _ := by simp only [mul_assoc]
  · have : (k * t * k⁻¹).val.charpoly = t.val.charpoly := by
      have := Matrix.charpoly_units_conj (k : (Matrix (Fin N) (Fin N) K)ˣ) t.val
      rw [← this, Units.val_mul, Units.val_mul]
      congr 2
      rw [Matrix.coe_units_inv]
    rw [this]; exact t3
lemma hermitianCompactCentraliser_conj (iso : ∀ x : K, ‖star x‖ = ‖x‖) {k : GL (Fin N) K} (hk : k ∈ IntegralUnitaryGroup₂ K N) (X : Matrix (Fin N) (Fin N) K) :
    T0H (k.val * X * (k⁻¹ : GL (Fin N) K).val) = (T0H X).map (MulAut.conj k).toMonoidHom := by
  rw [T0H, T0H, MonoidHom.map_closure]
  congr 1
  ext t
  constructor
  · intro ht
    refine ⟨k⁻¹ * t * k, ?_, by simp [mul_assoc]⟩
    have := gen_conj iso (Subgroup.inv_mem _ hk) _ ht
    simpa [mul_assoc] using this
  · rintro ⟨s, hs, rfl⟩
    exact gen_conj iso hk X hs
lemma map_conj_KU_eq_of_mem (iso : ∀ x : K, ‖star x‖ = ‖x‖) {k : GL (Fin N) K} (hk : k ∈ IntegralUnitaryGroup₂ K N) :
    (IntegralUnitaryGroup₂ K N).map (MulAut.conj k).toMonoidHom = IntegralUnitaryGroup₂ K N := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hk hs) (Subgroup.inv_mem _ hk)
  · intro ht
    refine ⟨k⁻¹ * t * k, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hk) ht) hk, by simp [mul_assoc]⟩
lemma hermitianCentraliserIndex_conj (iso : ∀ x : K, ‖star x‖ = ‖x‖) {k : GL (Fin N) K} (hk : k ∈ IntegralUnitaryGroup₂ K N) (X : Matrix (Fin N) (Fin N) K) :
    hermitianCentraliserIndex (k.val * X * (k⁻¹ : GL (Fin N) K).val) = hermitianCentraliserIndex X := by
  rw [hermitianCentraliserIndex, hermitianCentraliserIndex, hermitianCompactCentraliser_conj iso hk]
  have := Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj k).toMonoidHom) (IntegralUnitaryGroup₂ K N) (T0H X) (MulAut.conj k).injective
  rw [map_conj_KU_eq_of_mem iso hk] at this
  exact this
def HasOrthonormalKernelFrame (d : ℕ) (M : Matrix (Fin N) (Fin N) K) : Prop := ∃ B : Matrix (Fin N) (Fin d) K, Bᴴ * B = 1 ∧ M * B = 0
lemma hermitianKappaSign_eq_ite (A : K[X]) (X : Matrix (Fin N) (Fin N) K) :
    hermitianKappaSign A X = if HasOrthonormalKernelFrame A.natDegree (aeval X A) then 1 else -1 := rfl
lemma aeval_conj (A : K[X]) (k : GL (Fin N) K) (X : Matrix (Fin N) (Fin N) K) :
    aeval (k.val * X * (k⁻¹ : GL (Fin N) K).val) A = k.val * aeval X A * (k⁻¹ : GL (Fin N) K).val := by
  have hp : ∀ i : ℕ, (k.val * X * (k⁻¹ : GL (Fin N) K).val) ^ i = k.val * X ^ i * (k⁻¹ : GL (Fin N) K).val := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = k.val * X ^ i * ((k⁻¹ : GL (Fin N) K).val * k.val) * X * (k⁻¹ : GL (Fin N) K).val := by simp only [mul_assoc]
        _ = _ := by rw [Units.inv_mul]; simp only [mul_assoc, mul_one]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp, Matrix.mul_smul, Matrix.smul_mul]
lemma EK_conj_of_mem_KU (iso : ∀ x : K, ‖star x‖ = ‖x‖) {k : GL (Fin N) K} (hk : k ∈ IntegralUnitaryGroup₂ K N) {d : ℕ} {M : Matrix (Fin N) (Fin N) K}
    (h : HasOrthonormalKernelFrame d M) : HasOrthonormalKernelFrame d (k.val * M * (k⁻¹ : GL (Fin N) K).val) := by
  have k1 := ((mem_integralUnitaryGroup_iff iso).1 hk).1
  obtain ⟨B, b1, b2⟩ := h
  refine ⟨k.val * B, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc _ = Bᴴ * (k.valᴴ * k.val) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [k1, Matrix.mul_one, b1]
  · calc _ = k.val * M * ((k⁻¹ : GL (Fin N) K).val * k.val) * B := by simp only [Matrix.mul_assoc]
      _ = k.val * (M * B) := by rw [Units.inv_mul]; simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
      _ = 0 := by rw [b2, Matrix.mul_zero]
lemma hermitianKappaSign_conj (iso : ∀ x : K, ‖star x‖ = ‖x‖) {k : GL (Fin N) K} (hk : k ∈ IntegralUnitaryGroup₂ K N) (A : K[X]) (X : Matrix (Fin N) (Fin N) K) :
    hermitianKappaSign A (k.val * X * (k⁻¹ : GL (Fin N) K).val) = hermitianKappaSign A X := by
  rw [hermitianKappaSign_eq_ite, hermitianKappaSign_eq_ite, aeval_conj]
  have : HasOrthonormalKernelFrame A.natDegree (k.val * aeval X A * (k⁻¹ : GL (Fin N) K).val) ↔ HasOrthonormalKernelFrame A.natDegree (aeval X A) := by
    refine ⟨fun h => ?_, EK_conj_of_mem_KU iso hk⟩
    have := EK_conj_of_mem_KU iso (Subgroup.inv_mem _ hk) h
    simpa [mul_assoc] using this
  simp only [this]
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [StarRing K] [IsUltrametricDist K] {N : ℕ}
structure TransformConstants (ξ ω : K) : Prop where
  iso : ∀ x : K, ‖star x‖ = ‖x‖
  nx : star ξ * ξ = 1
  nw : ‖ω‖ ≤ 1
  d : ‖ω - star ω‖ = 1
variable {ξ ω : K}
lemma TransformConstants.xi (h : TransformConstants ξ ω) : ‖ξ‖ = 1 := by
  have := congrArg norm h.nx
  rw [norm_mul, h.iso, norm_one] at this
  nlinarith [norm_nonneg ξ]
lemma TransformConstants.ne (h : TransformConstants ξ ω) : ξ ≠ 0 := by
  intro e; have := h.xi; simp [e] at this
lemma TransformConstants.c (h : TransformConstants ξ ω) : ‖ξ * (star ω - ω)‖ = 1 := by
  rw [norm_mul, h.xi, one_mul, norm_sub_rev, h.d]
lemma TransformConstants.c0 (h : TransformConstants ξ ω) : ξ * (star ω - ω) ≠ 0 := by
  intro e; have := h.c; simp [e] at this
lemma TransformConstants.w' (h : TransformConstants ξ ω) : ‖star ω‖ ≤ 1 := by rw [h.iso]; exact h.nw
lemma conjTranspose_smul_eq_star_smul (c : K) (M : Matrix (Fin N) (Fin N) K) : (c • M)ᴴ = star c • Mᴴ := Matrix.conjTranspose_smul c M
variable {g Y : Matrix (Fin N) (Fin N) K}
lemma cancelL {D A B : Matrix (Fin N) (Fin N) K} (hD : D.det ≠ 0) (h : D * A = D * B) : A = B := by
  calc A = (D⁻¹ * D) * A := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hD), Matrix.one_mul]
    _ = (D⁻¹ * D) * B := by rw [Matrix.mul_assoc, h, Matrix.mul_assoc]
    _ = B := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hD), Matrix.one_mul]
lemma cancelR {D A B : Matrix (Fin N) (Fin N) K} (hD : D.det ≠ 0) (h : A * D = B * D) : A = B := by
  calc A = A * (D * D⁻¹) := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD), Matrix.mul_one]
    _ = B * (D * D⁻¹) := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
    _ = B := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD), Matrix.mul_one]
lemma Rel.herm (hd : TransformConstants ξ ω) (h : Rel ξ ω (star ω) g Y) (hg : gᴴ * g = 1) : Yᴴ = Y := by
  have hc := hd.c0
  have hg' : g * gᴴ = 1 := right_unit hg
  have hs := h.symm' hc
  have hdet := (h.units hc).2
  have e := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, conjTranspose_smul_eq_star_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, conjTranspose_smul_eq_star_smul, conjTranspose_smul_eq_star_smul,
    Matrix.conjTranspose_one, star_star, star_mul', star_sub, star_star] at e
  have e3 : (ξ • g) * (gᴴ - star ξ • (1 : Matrix (Fin N) (Fin N) K)) = -(g - ξ • (1 : Matrix (Fin N) (Fin N) K)) := by
    rw [Matrix.mul_sub, Matrix.smul_mul, hg', Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm ξ,
      hd.nx, one_smul]; abel
  have e4 : (g - ξ • (1 : Matrix (Fin N) (Fin N) K)) * (Yᴴ - ω • (1 : Matrix (Fin N) (Fin N) K)) = (star ω - ω) • g := by
    calc (g - ξ • (1 : Matrix (Fin N) (Fin N) K)) * (Yᴴ - ω • (1 : Matrix (Fin N) (Fin N) K)) = -(((ξ • g) * (gᴴ - star ξ • (1 : Matrix (Fin N) (Fin N) K))) * (Yᴴ - ω • (1 : Matrix (Fin N) (Fin N) K))) := by
          rw [e3, Matrix.neg_mul, neg_neg]
      _ = -((ξ • g) * ((gᴴ - star ξ • (1 : Matrix (Fin N) (Fin N) K)) * (Yᴴ - ω • (1 : Matrix (Fin N) (Fin N) K)))) := by rw [Matrix.mul_assoc]
      _ = -((ξ • g) * ((star ξ * (ω - star ω)) • (1 : Matrix (Fin N) (Fin N) K))) := by rw [e]
      _ = (star ω - ω) • g := by
          have : star ξ * (ω - star ω) * ξ = ω - star ω := by linear_combination (ω - star ω) * hd.nx
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, this, ← neg_smul, neg_sub]
  have e5 : (g - ξ • (1 : Matrix (Fin N) (Fin N) K)) * (Y - ω • (1 : Matrix (Fin N) (Fin N) K)) = (star ω - ω) • g := by
    have : Y - ω • (1 : Matrix (Fin N) (Fin N) K) = (Y - star ω • (1 : Matrix (Fin N) (Fin N) K)) + (star ω - ω) • (1 : Matrix (Fin N) (Fin N) K) := by rw [sub_smul]; abel
    rw [this, Matrix.mul_add, hs, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, mul_comm ξ]
    abel
  have e7 := cancelL hdet (e4.trans e5.symm)
  exact sub_left_injective e7
lemma Rel.unit (hd : TransformConstants ξ ω) (h : Rel ξ ω (star ω) g Y) (hY : Yᴴ = Y) : gᴴ * g = 1 := by
  have hc := hd.c0
  have hE := (h.units hc).1
  have hm := h.sub_smul_one_mul_eq
  have hcm := h.comm hc
  set E := Y - star ω • (1 : Matrix (Fin N) (Fin N) K) with hEd
  set F := Y - ω • (1 : Matrix (Fin N) (Fin N) K) with hFd
  have hFE : F = E + (star ω - ω) • (1 : Matrix (Fin N) (Fin N) K) := by rw [hEd, hFd, sub_smul]; abel
  have hEh : Eᴴ = F := by
    rw [hEd, hFd, Matrix.conjTranspose_sub, hY, conjTranspose_smul_eq_star_smul, star_star, Matrix.conjTranspose_one]
  have hFh : Fᴴ = E := by rw [← hEh, Matrix.conjTranspose_conjTranspose]
  have hdF : F.det ≠ 0 := by
    rw [← hEh, Matrix.det_conjTranspose]; simpa using hE
  have hgF : Commute F g := by
    rw [hFE]
    exact hcm.add_left ((Commute.one_left g).smul_left _)
  have hEF : Commute F E := by
    rw [hFE]
    exact (Commute.refl E).add_left ((Commute.one_left E).smul_left _)
  have e1 : gᴴ * F = star ξ • E := by
    have := congrArg Matrix.conjTranspose hm
    rwa [Matrix.conjTranspose_mul, hEh, conjTranspose_smul_eq_star_smul, hFh] at this
  have e2 : (gᴴ * g) * (F * E) = 1 * (F * E) := by
    calc (gᴴ * g) * (F * E) = gᴴ * (g * F) * E := by simp only [Matrix.mul_assoc]
      _ = (gᴴ * F) * (g * E) := by rw [← hgF.eq]; simp only [Matrix.mul_assoc, hcm.eq]
      _ = (gᴴ * F) * (E * g) := by rw [hcm.eq]
      _ = (star ξ • E) * (ξ • F) := by rw [e1, hm]
      _ = 1 * (F * E) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd.nx, one_smul, hEF.eq, Matrix.one_mul]
  exact cancelR (by rw [Matrix.det_mul]; exact mul_ne_zero hdF hE) e2
lemma Rel.isIntegralMatrix_of_rel_of_norm_det_eq_one (hd : TransformConstants ξ ω) (h : Rel ξ ω (star ω) g Y) (hg : IsIntegralMatrix₁₁ g) (hdet : ‖(g - ξ • (1 : Matrix (Fin N) (Fin N) K)).det‖ = 1) : IsIntegralMatrix₁₁ Y := by
  rw [h.X_eq hd.c0]
  have i1 : IsIntegralMatrix₁₁ (g - ξ • (1 : Matrix (Fin N) (Fin N) K)) := hg.sub (IsIntegralMatrix₁₁.one.smul hd.xi.le)
  exact (IsIntegralMatrix₁₁.one.smul hd.w').add ((i1.inv hdet).smul hd.c.le)
lemma Rel.intg (hd : TransformConstants ξ ω) (h : Rel ξ ω (star ω) g Y) (hY : IsIntegralMatrix₁₁ Y) (hdet : ‖(Y - star ω • (1 : Matrix (Fin N) (Fin N) K)).det‖ = 1) : IsIntegralMatrix₁₁ g := by
  rw [h.g_eq hd.c0]
  have i1 : IsIntegralMatrix₁₁ (Y - star ω • (1 : Matrix (Fin N) (Fin N) K)) := hY.sub (IsIntegralMatrix₁₁.one.smul hd.w')
  exact (IsIntegralMatrix₁₁.one.smul hd.xi.le).add ((i1.inv hdet).smul hd.c.le)
lemma conj_sub (k : GL (Fin N) K) (M : Matrix (Fin N) (Fin N) K) (a : K) :
    k.val * M * (k⁻¹ : GL (Fin N) K).val - a • (1 : Matrix (Fin N) (Fin N) K) = k.val * (M - a • (1 : Matrix (Fin N) (Fin N) K)) * (k⁻¹ : GL (Fin N) K).val := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]
lemma Rel.conj {ω' : K} (k : GL (Fin N) K) (h : Rel ξ ω ω' g Y) :
    Rel ξ ω ω' (k.val * g * (k⁻¹ : GL (Fin N) K).val) (k.val * Y * (k⁻¹ : GL (Fin N) K).val) := by
  rw [Rel, conj_sub, conj_sub]
  calc _ = k.val * (Y - ω' • (1 : Matrix (Fin N) (Fin N) K)) * ((k⁻¹ : GL (Fin N) K).val * k.val) * (g - ξ • (1 : Matrix (Fin N) (Fin N) K)) * (k⁻¹ : GL (Fin N) K).val := by
        simp only [Matrix.mul_assoc]
    _ = k.val * ((Y - ω' • (1 : Matrix (Fin N) (Fin N) K)) * (g - ξ • (1 : Matrix (Fin N) (Fin N) K))) * (k⁻¹ : GL (Fin N) K).val := by
        rw [Units.inv_mul]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = _ := by rw [h]; simp
lemma fs {α β : Type} (S : Set α) (T : Set β) (R : α → β → Prop) (f : α → ℤ) (g : β → ℤ)
    (h1 : ∀ a ∈ S, ∃ b ∈ T, R a b) (h2 : ∀ b ∈ T, ∃ a ∈ S, R a b)
    (i1 : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ T, R a b → R a' b → a = a')
    (i2 : ∀ a ∈ S, ∀ b ∈ T, ∀ b' ∈ T, R a b → R a b' → b = b')
    (w : ∀ a ∈ S, ∀ b ∈ T, R a b → f a = g b) : ∑ᶠ a ∈ S, f a = ∑ᶠ b ∈ T, g b := by
  by_cases hS : S.Nonempty
  · obtain ⟨a0, ha0⟩ := hS
    obtain ⟨b0, -, -⟩ := h1 a0 ha0
    haveI : Nonempty β := ⟨b0⟩
    let e : α → β := fun a => Classical.epsilon fun b => b ∈ T ∧ R a b
    have he : ∀ a ∈ S, e a ∈ T ∧ R a (e a) := fun a ha =>
      Classical.epsilon_spec (p := fun b => b ∈ T ∧ R a b) (by obtain ⟨b, hb, r⟩ := h1 a ha; exact ⟨b, hb, r⟩)
    refine finsum_mem_eq_of_bijOn e ⟨fun a ha => (he a ha).1, ?_, ?_⟩ fun a ha => w a ha _ (he a ha).1 (he a ha).2
    · intro a ha a' ha' e'
      refine i1 a ha a' ha' _ (he a ha).1 (he a ha).2 ?_
      rw [e']; exact (he a' ha').2
    · intro b hb
      obtain ⟨a, ha, r⟩ := h2 b hb
      exact ⟨a, ha, i2 a ha _ (he a ha).1 b hb (he a ha).2 r⟩
  · have e1 : S = ∅ := Set.not_nonempty_iff_eq_empty.1 hS
    have e2 : T = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun b hb => ?_
      obtain ⟨a, ha, -⟩ := h2 b hb
      exact hS ⟨a, ha⟩
    simp [e1, e2]
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [StarRing K] [IsUltrametricDist K] {N : ℕ} {ξ ω : K}
lemma exists_out_hermitianConjugacy_eq_conj (Y : IntegralHermitianMatrices K N) : ∃ k ∈ IntegralUnitaryGroup₂ K N, (Quotient.out (Quotient.mk (hermitianConjugacySetoid K N) Y)).1 = k.val * Y.1 * (k⁻¹ : GL (Fin N) K).val := by
  have := Quotient.exact (Quotient.out_eq (Quotient.mk (hermitianConjugacySetoid K N) Y))
  obtain ⟨k, hk, e⟩ := this
  refine ⟨k⁻¹, Subgroup.inv_mem _ hk, ?_⟩
  rw [e]; simp [Matrix.mul_assoc]
lemma exists_conjClasses_out_eq_conj (g : IntegralUnitaryGroup₂ K N) : ∃ k : IntegralUnitaryGroup₂ K N, (ConjClasses.mk g).out = k * g * k⁻¹ := by
  have : IsConj g (ConjClasses.mk g).out := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj]
    exact (Quotient.out_eq (ConjClasses.mk g)).symm
  obtain ⟨k, hk⟩ := isConj_iff.1 this
  exact ⟨k, hk.symm⟩
lemma charpoly_units_conj₄ (k : GL (Fin N) K) (M : Matrix (Fin N) (Fin N) K) :
    (k.val * M * (k⁻¹ : GL (Fin N) K).val).charpoly = M.charpoly := by
  have := Matrix.charpoly_units_conj (k : (Matrix (Fin N) (Fin N) K)ˣ) M
  rw [← this]; congr 2
  rw [Matrix.coe_units_inv]
def glOf {g : Matrix (Fin N) (Fin N) K} (h : gᴴ * g = 1) : GL (Fin N) K := ⟨g, gᴴ, right_unit h, h⟩
theorem cls_sum (hd : TransformConstants ξ ω) [Infinite K] {P : K[X]} (hP : P.Monic) (hn : P.natDegree = N) (hξ : ‖P.eval ξ‖ = 1)
    (W W' : Matrix (Fin N) (Fin N) K → ℤ)
    (hW : ∀ k ∈ IntegralUnitaryGroup₂ K N, ∀ M, W (k.val * M * (k⁻¹ : GL (Fin N) K).val) = W M)
    (hW' : ∀ k ∈ IntegralUnitaryGroup₂ K N, ∀ M, W' (k.val * M * (k⁻¹ : GL (Fin N) K).val) = W' M)
    (hR : ∀ g Y : Matrix (Fin N) (Fin N) K, Rel ξ ω (star ω) g Y → W g = W' Y) :
    ∑ᶠ c ∈ Cls N P, W c.out.1.val = ∑ᶠ d ∈ HermitianClassesWithCharpoly N (monicMoebiusTransform ξ ω (star ω) P), W' (Quotient.out d).1 := by
  have hc := hd.c0
  have iso := hd.iso
  have hP0 : P.eval ξ ≠ 0 := by intro e; simp [e] at hξ
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  have hn' : P.natDegree = Fintype.card (Fin N) := by rw [hn, hcard]
  have nD : ∀ g : Matrix (Fin N) (Fin N) K, g.charpoly = P → ‖(g - ξ • (1 : Matrix (Fin N) (Fin N) K)).det‖ = 1 := by
    intro g hg
    have := eval_cp' g ξ
    rw [hg] at this
    have e2 : ‖((-1 : K)) ^ Fintype.card (Fin N)‖ = 1 := by simp
    rw [this, norm_mul, e2, one_mul] at hξ
    exact hξ
  have nE : ∀ Y : Matrix (Fin N) (Fin N) K, Y.charpoly = monicMoebiusTransform ξ ω (star ω) P → ‖(Y - star ω • (1 : Matrix (Fin N) (Fin N) K)).det‖ = 1 := by
    intro Y hY
    have := eval_cp' Y (star ω)
    have hat : (monicMoebiusTransform ξ ω (star ω) P).eval (star ω) = (P.eval ξ)⁻¹ * (ξ * (star ω - ω)) ^ Fintype.card (Fin N) := by
      rw [monicMoebiusTransform, eval_mul, eval_C, eval_Hd_at_pole, ← hn', hP.coeff_natDegree, one_mul, mul_pow]
    rw [hY, hat] at this
    have e2 : ‖((-1 : K)) ^ Fintype.card (Fin N)‖ = 1 := by simp
    have := congrArg norm this
    rw [norm_mul, norm_mul, norm_inv, hξ, norm_pow, hd.c, e2] at this
    simpa using this.symm
  let R : ConjClasses (IntegralUnitaryGroup₂ K N) → Quotient (hermitianConjugacySetoid K N) → Prop := fun c d =>
    ∃ (g : IntegralUnitaryGroup₂ K N) (Y : IntegralHermitianMatrices K N), ConjClasses.mk g = c ∧ Quotient.mk (hermitianConjugacySetoid K N) Y = d ∧ Rel ξ ω (star ω) g.1.val Y.1
  refine fs _ _ R _ _ ?_ ?_ ?_ ?_ ?_
  · intro c hc'
    have hcp : c.out.1.val.charpoly = P := hc'
    set g := c.out with hgd
    have g1 := (mem_integralUnitaryGroup_iff iso).1 g.2
    have hdet := nD _ hcp
    have hdet0 : (g.1.val - ξ • (1 : Matrix (Fin N) (Fin N) K)).det ≠ 0 := by intro e; simp [e] at hdet
    have r := rel_of_g hc hdet0
    set Y := star ω • (1 : Matrix (Fin N) (Fin N) K) + (ξ * (star ω - ω)) • (g.1.val - ξ • (1 : Matrix (Fin N) (Fin N) K))⁻¹ with hY
    have hYh := r.herm hd g1.1
    have hYi := r.isIntegralMatrix_of_rel_of_norm_det_eq_one hd g1.2 hdet
    have hYc := r.cp hc (by rw [hn', ]) hcp
    refine ⟨Quotient.mk (hermitianConjugacySetoid K N) ⟨Y, hYh, hYi⟩, ?_, g, ⟨Y, hYh, hYi⟩, Quotient.out_eq c, rfl, r⟩
    obtain ⟨k, hk, e⟩ := exists_out_hermitianConjugacy_eq_conj ⟨Y, hYh, hYi⟩
    show (Quotient.out (Quotient.mk (hermitianConjugacySetoid K N) (⟨Y, hYh, hYi⟩ : IntegralHermitianMatrices K N))).1.charpoly = _
    rw [e, charpoly_units_conj₄]; exact hYc
  · intro d hd'
    have hcp : (Quotient.out d).1.charpoly = monicMoebiusTransform ξ ω (star ω) P := hd'
    set Y := Quotient.out d with hYd
    have hdet := nE _ hcp
    have hdet0 : (Y.1 - star ω • (1 : Matrix (Fin N) (Fin N) K)).det ≠ 0 := by intro e; simp [e] at hdet
    have r := rel_of_X hc hdet0
    set g := ξ • (1 : Matrix (Fin N) (Fin N) K) + (ξ * (star ω - ω)) • (Y.1 - star ω • (1 : Matrix (Fin N) (Fin N) K))⁻¹ with hg
    have hgu := r.unit hd Y.2.1
    have hgi := r.intg hd Y.2.2 hdet
    have hgc := r.cp' hc hP hn' hP0 hcp
    have hmem : glOf hgu ∈ IntegralUnitaryGroup₂ K N := (mem_integralUnitaryGroup_iff iso).2 ⟨hgu, hgi⟩
    refine ⟨ConjClasses.mk ⟨glOf hgu, hmem⟩, ?_, ⟨glOf hgu, hmem⟩, Y, rfl, Quotient.out_eq d, r⟩
    obtain ⟨k, e⟩ := exists_conjClasses_out_eq_conj ⟨glOf hgu, hmem⟩
    show ((ConjClasses.mk (⟨glOf hgu, hmem⟩ : IntegralUnitaryGroup₂ K N)).out).1.val.charpoly = _
    rw [e]
    have e5 : (k * (⟨glOf hgu, hmem⟩ : IntegralUnitaryGroup₂ K N) * k⁻¹).1.val = k.1.val * g * (k.1⁻¹ : GL (Fin N) K).val := rfl
    rw [e5, charpoly_units_conj₄]; exact hgc
  · rintro a ha a' ha' b hb ⟨g, Y, rfl, rfl, r⟩ ⟨g', Y', e1, e2, r'⟩
    have : hermitianConjugacySetoid K N |>.r Y' Y := Quotient.exact e2
    obtain ⟨k, hk, e⟩ := this
    have r2 := r'.conj k
    rw [← e] at r2
    have e3 : g.1.val = k.val * g'.1.val * (k⁻¹ : GL (Fin N) K).val := by
      rw [r.g_eq hc, r2.g_eq hc]
    rw [← e1]
    symm
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨⟨k, hk⟩, ?_⟩
    apply Subtype.ext; apply Units.ext
    simpa using e3.symm
  · rintro a ha b hb b' hb' ⟨g, Y, e1, rfl, r⟩ ⟨g', Y', e2, rfl, r'⟩
    have : IsConj g' g := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj, e1, e2]
    obtain ⟨k, hk⟩ := isConj_iff.1 this
    have hk' : g.1.val = k.1.val * g'.1.val * (k.1⁻¹ : GL (Fin N) K).val := by
      rw [← hk]; simp
    have r2 := r'.conj k.1
    rw [← hk'] at r2
    have e3 : Y.1 = k.1.val * Y'.1 * (k.1⁻¹ : GL (Fin N) K).val := by
      rw [r.X_eq hc, r2.X_eq hc]
    refine (Quotient.sound ?_).symm
    exact ⟨k.1, k.2, e3⟩
  · rintro a ha b hb ⟨g, Y, rfl, rfl, r⟩
    obtain ⟨k, e⟩ := exists_conjClasses_out_eq_conj g
    obtain ⟨l, hl, e'⟩ := exists_out_hermitianConjugacy_eq_conj Y
    have hv : (ConjClasses.mk g).out.1.val = k.1.val * g.1.val * (k.1⁻¹ : GL (Fin N) K).val := by
      rw [e]; simp
    show W (ConjClasses.mk g).out.1.val = W' (Quotient.out (Quotient.mk (hermitianConjugacySetoid K N) Y)).1
    rw [hv, e', hW _ k.2, hW' _ hl]
    exact hR _ _ r
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K]
lemma lt_add {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
lemma lt_sub {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]; exact lt_add ha (by simpa using hb)
lemma lt_mul {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha hb
lemma norm_one_of {a b : K} (ha : ‖a‖ = 1) (h : ‖a - b‖ < 1) : ‖b‖ = 1 := by
  have e : ‖b‖ ≤ 1 := by
    have : b = a - (a - b) := by ring
    rw [this]
    exact (oK K).sub_mem (mem_integerRing_iff_norm_le_one₃.2 ha.le) (mem_integerRing_iff_norm_le_one₃.2 h.le)
  refine le_antisymm e ?_
  by_contra hlt
  have hlt' : ‖b‖ < 1 := not_le.1 hlt
  have := lt_add h hlt'
  simp [ha] at this
lemma dec {P : K[X]} (hm : P.Monic) (hd : 0 < P.natDegree) (hi : IsIntegralPolynomial P) {y : K} (hy : ‖y‖ ≤ 1) :
    ∃ Q : K[X], Q.Monic ∧ IsIntegralPolynomial Q ∧ Q.natDegree = P.natDegree - 1 ∧ ∀ x, P.eval x = (x - y) * Q.eval x + P.eval y := by
  set Q := P /ₘ (X - C y) with hQ
  have hdec : (X - C y) * Q + C (P.eval y) = P := by
    have := modByMonic_add_div P (X - C y)
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    rw [add_comm]; exact this
  have hpq : (X - C y) * Q = P - C (P.eval y) := by rw [← hdec]; ring_nf; simp [hQ]
  have hsm : (P - C (P.eval y)).Monic := hm.sub_of_left (by
    refine degree_C_le.trans_lt ?_
    rwa [← natDegree_pos_iff_degree_pos])
  have hQm : Q.Monic := by
    refine (monic_X_sub_C y).of_mul_monic_left ?_
    rw [hpq]; exact hsm
  have hIs : IsIntegralPolynomial ((X - C y) * Q) := by
    rw [hpq]; intro n
    rw [coeff_sub]
    refine (oK K).sub_mem (hi n) ?_
    rw [coeff_C]; split_ifs
    · exact hi.eval hy
    · simp [oK]
  refine ⟨Q, hQm, (IsIntegralPolynomial.of_mul (monic_X_sub_C y) hQm hIs).2, ?_, fun x => ?_⟩
  · rw [hQ, natDegree_divByMonic _ (monic_X_sub_C y), natDegree_X_sub_C]
  · conv_lhs => rw [← hdec]
    simp
lemma IsIntegralPolynomial.eval_sub {P : K[X]} (hm : P.Monic) (hP : IsIntegralPolynomial P) {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) :
    ‖P.eval x - P.eval y‖ < 1 := by
  by_cases hd : 0 < P.natDegree
  · obtain ⟨Q, q1, q2, q3, q4⟩ := dec hm hd hP hy
    rw [q4 x, add_sub_cancel_right]
    exact lt_mul h (q2.eval hx)
  · have : P = 1 := hm.natDegree_eq_zero.1 (by omega)
    simp [this]
lemma roots_le : ∀ (d : ℕ) (P : K[X]) (T : Finset K), P.Monic → P.natDegree = d → IsIntegralPolynomial P → (∀ x ∈ T, ‖x‖ ≤ 1) →
    (∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ < 1 → x = y) → (∀ x ∈ T, ‖P.eval x‖ < 1) → T.card ≤ d := by
  intro d
  induction d with
  | zero =>
    intro P T hm hn _ _ _ hT
    have : P = 1 := hm.natDegree_eq_zero.1 hn
    subst this
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have := hT x hx
    simp at this
  | succ d ih =>
    intro P T hm hn hi h1 h2 hT
    by_cases hne : T.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨Q, q1, q2, q3, q4⟩ := dec hm (by omega) hi (h1 x₀ hx₀)
    have := ih Q (T.erase x₀) q1 (by omega) q2 (fun x hx => h1 x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy => h2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) ?_
    · rw [Finset.card_erase_of_mem hx₀] at this; omega
    · intro x hx
      have hxT := Finset.mem_of_mem_erase hx
      have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
      have hn1 : ‖x - x₀‖ = 1 := by
        refine le_antisymm ((oK K).sub_mem (h1 x hxT) (h1 x₀ hx₀)) ?_
        by_contra hlt
        exact hne (h2 x hxT x₀ hx₀ (not_le.1 hlt))
      have e := q4 x
      have : (x - x₀) * Q.eval x = P.eval x - P.eval x₀ := by rw [e]; ring
      have h3 := lt_sub (hT x hxT) (hT x₀ hx₀)
      rw [← this, norm_mul, hn1, one_mul] at h3
      exact h3
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable [StarRing K]
lemma star_lt (iso : ∀ x : K, ‖star x‖ = ‖x‖) {a : K} (h : ‖a‖ < 1) : ‖star a‖ < 1 := by rwa [iso]
theorem exists_xi {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {P : K[X]} (hm : P.Monic) (hi : IsIntegralPolynomial P) (hd : P.natDegree ≤ q) :
    ∃ ξ : K, star ξ * ξ = 1 ∧ ‖P.eval ξ‖ = 1 := by
  obtain ⟨s, hc, h1, h2, h3⟩ := h.card
  obtain ⟨ω, hw, hdw⟩ := h.unr
  have iso := h.iso
  have hw' : ‖star ω‖ ≤ 1 := by rwa [iso]
  choose! rep r1 r2 using h3
  have add1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx hy => (oK K).add_mem hx hy
  have mul1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy => (oK K).mul_mem hx hy
  have same : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → rep x = rep y → ‖x - y‖ < 1 := by
    intro x y hx hy e
    have := lt_sub (r2 x hx) (r2 y hy)
    rwa [e, sub_sub_sub_cancel_right] at this
  set s0 := s.filter (fun y => ‖y - star y‖ < 1) with hs0
  have c0 : s0.card ≤ q := by
    have hle : (s0 ×ˢ s0).card ≤ s.card := by
      refine Finset.card_le_card_of_injOn (fun p => rep (p.1 + ω * p.2)) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_product.1 hp
        exact r1 _ (add1 (h1 _ (Finset.mem_filter.1 hp'.1).1) (mul1 hw (h1 _ (Finset.mem_filter.1 hp'.2).1)))
      · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' e
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hp'
        have fx := Finset.mem_filter.1 hp.1
        have fy := Finset.mem_filter.1 hp.2
        have fx' := Finset.mem_filter.1 hp'.1
        have fy' := Finset.mem_filter.1 hp'.2
        have e1 := same (add1 (h1 _ fx.1) (mul1 hw (h1 _ fy.1))) (add1 (h1 _ fx'.1) (mul1 hw (h1 _ fy'.1))) e
        have e2 := star_lt iso e1
        have hb : ‖y - y'‖ < 1 := by
          set a := x - x' with ha
          set b := y - y' with hb
          have ea : ‖a - star a‖ < 1 := by
            have := lt_sub fx.2 fx'.2
            have e3 : a - star a = x - star x - (x' - star x') := by rw [ha, star_sub]; ring
            rwa [e3]
          have eb : ‖b - star b‖ < 1 := by
            have := lt_sub fy.2 fy'.2
            have e3 : b - star b = y - star y - (y' - star y') := by rw [hb, star_sub]; ring
            rwa [e3]
          have e3 : (ω - star ω) * b = (x + ω * y - (x' + ω * y')) - star (x + ω * y - (x' + ω * y')) - (a - star a)
              - (b - star b) * star ω := by
            simp only [star_sub, star_add, star_mul', ha, hb]; ring
          have : ‖(ω - star ω) * b‖ < 1 := by
            rw [e3]
            exact lt_sub (lt_sub (lt_sub e1 e2) ea) (lt_mul eb hw')
          rwa [norm_mul, hdw, one_mul] at this
        have ey : y = y' := h2 y fy.1 y' fy'.1 hb
        subst ey
        have ex : x = x' := h2 x fx.1 x' fx'.1 (by
          have e3 : x + ω * y - (x' + ω * y) = x - x' := by ring
          rwa [e3] at e1)
        rw [ex]
    rw [Finset.card_product, hc] at hle
    by_contra hh
    have : q + 1 ≤ s0.card := not_le.1 hh
    nlinarith
  have n0 : ‖(0 : K)‖ ≤ 1 := by simp
  set z := rep 0 with hz
  have zs : z ∈ s := r1 0 n0
  have zl : ‖z‖ < 1 := by simpa using r2 0 n0
  have zs0 : z ∈ s0 := Finset.mem_filter.2 ⟨zs, lt_sub zl (star_lt iso zl)⟩
  set s0u := s0.filter (fun y => ‖y‖ = 1) with hs0u
  have c0u : s0u.card ≤ q - 1 := by
    have hsub : s0u ⊆ s0.erase z := by
      intro y hy
      have := Finset.mem_filter.1 hy
      refine Finset.mem_erase.2 ⟨?_, this.1⟩
      rintro rfl
      have := this.2; linarith
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem zs0] at this
    omega
  set s1 := s.filter (fun y => ‖y‖ = 1) with hs1
  have c1 : s.card ≤ s1.card + 1 := by
    have hsub : s ⊆ insert z s1 := by
      intro y hy
      by_cases e : ‖y‖ = 1
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hy, e⟩)
      · have : ‖y‖ < 1 := lt_of_le_of_ne (h1 y hy) e
        exact Finset.mem_insert.2 (Or.inl (h2 y hy z zs (lt_sub this zl)))
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have q2 : 2 ≤ q := by
    have hone : 1 < s.card := by
      refine Finset.one_lt_card.2 ⟨z, zs, rep 1, r1 1 (by simp), ?_⟩
      intro e
      have := same (x := 0) (y := 1) n0 (by simp) e
      simp at this
    rw [hc] at hone
    by_contra hh
    have : q ≤ 1 := by omega
    have : q ^ 2 ≤ 1 := by nlinarith
    omega
  let ν : K → K := fun u => u / star u
  have nst : ∀ u : K, ‖u‖ = 1 → star (ν u) * ν u = 1 ∧ ‖ν u‖ = 1 := by
    intro u hu
    have u0 : u ≠ 0 := by intro e; simp [e] at hu
    have u1 : star u ≠ 0 := by intro e; rw [star_eq_zero] at e; exact u0 e
    constructor
    · simp only [ν, star_div₀, star_star]
      field_simp
    · simp only [ν, norm_div, iso, hu]; simp
  let f : K → K := fun u => rep (ν u)
  have fib : ∀ a ∈ s1.image f, (s1.filter (fun x => f x = a)).card ≤ q - 1 := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
    have t1 := (Finset.mem_filter.1 ht).2
    have t0 : t ≠ 0 := by intro e; simp [e] at t1
    have ts0 : star t ≠ 0 := by intro e; rw [star_eq_zero] at e; exact t0 e
    have ts1 : ‖star t‖ = 1 := by rw [iso, t1]
    have key : ∀ u ∈ s1.filter (fun x => f x = f t), ‖u / t‖ = 1 ∧ ‖u / t - star (u / t)‖ < 1 := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      have u1 := (Finset.mem_filter.1 hu1).2
      have u0 : u ≠ 0 := by intro e; simp [e] at u1
      have us0 : star u ≠ 0 := by intro e; rw [star_eq_zero] at e; exact u0 e
      have us1 : ‖star u‖ = 1 := by rw [iso, u1]
      have e1 := same (nst u u1).2.le (nst t t1).2.le hu2
      refine ⟨by rw [norm_div, u1, t1]; simp, ?_⟩
      have e2 : u / t - star (u / t) = (ν u - ν t) * (star u / t) := by
        simp only [ν, star_div₀]; field_simp
      rw [e2, norm_mul, norm_div, us1, t1]; simpa using e1
    have hle : (s1.filter (fun x => f x = f t)).card ≤ s0u.card := by
      refine Finset.card_le_card_of_injOn (fun u => rep (u / t)) ?_ ?_
      · intro u hu
        obtain ⟨k1, k2⟩ := key u hu
        have h0 := r2 (u / t) k1.le
        have hy := r1 (u / t) k1.le
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hy, ?_⟩, norm_one_of k1 h0⟩
        have h3 := star_lt iso h0
        rw [star_sub] at h3
        have e3 : rep (u / t) - star (rep (u / t)) = (u / t - star (u / t)) - (u / t - rep (u / t)) + (star (u / t) - star (rep (u / t))) := by ring
        rw [e3]; exact lt_add (lt_sub k2 h0) h3
      · intro u hu u' hu' e
        obtain ⟨k1, k2⟩ := key u hu
        obtain ⟨k1', k2'⟩ := key u' hu'
        have e1 := same k1.le k1'.le e
        have e2 : u - u' = (u / t - u' / t) * t := by field_simp
        have hu1 := (Finset.mem_filter.1 hu).1
        have hu1' := (Finset.mem_filter.1 hu').1
        refine h2 u (Finset.mem_filter.1 hu1).1 u' (Finset.mem_filter.1 hu1').1 ?_
        rw [e2, norm_mul, t1]; simpa using e1
    exact hle.trans c0u
  have cardle := Finset.card_le_mul_card_image (s := s1) (n := q - 1) (f := f) fib
  by_contra hno
  have hlt : ∀ u ∈ s1, ‖P.eval (ν u)‖ < 1 := by
    intro u hu
    have u1 := (Finset.mem_filter.1 hu).2
    obtain ⟨n1, n2⟩ := nst u u1
    exact lt_of_le_of_ne (hi.eval n2.le) fun e => hno ⟨ν u, n1, e⟩
  have hT : (s1.image f).card ≤ P.natDegree := by
    refine roots_le _ P _ hm rfl hi ?_ ?_ ?_
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact h1 _ (r1 _ (nst u (Finset.mem_filter.1 hu).2).2.le)
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      exact h2 _ (r1 _ (nst u (Finset.mem_filter.1 hu).2).2.le) _ (r1 _ (nst v (Finset.mem_filter.1 hv).2).2.le)
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      have n2 := (nst u (Finset.mem_filter.1 hu).2).2
      have hx1 := r2 _ n2.le
      have hx2 := h1 _ (r1 _ n2.le)
      have := hi.eval_sub hm n2.le hx2 hx1
      have e3 : P.eval (f u) = P.eval (ν u) - (P.eval (ν u) - P.eval (rep (ν u))) := by simp [f]
      rw [e3]; exact lt_sub (hlt u hu) this
  have h5 : (s1.image f).card ≤ q := hT.trans hd
  rw [hc] at c1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le q2
  have e6 : 2 + m - 1 = m + 1 := by omega
  rw [e6] at cardle
  nlinarith
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [StarRing K] [IsUltrametricDist K] {N : ℕ} {ξ ω : K}
lemma commute_mobius_matrix {t M : Matrix (Fin N) (Fin N) K} {α β c : K} (hD : (M - α • (1 : Matrix (Fin N) (Fin N) K)).det ≠ 0) (h : t * M = M * t) :
    t * (β • (1 : Matrix (Fin N) (Fin N) K) + c • (M - α • (1 : Matrix (Fin N) (Fin N) K))⁻¹) = (β • (1 : Matrix (Fin N) (Fin N) K) + c • (M - α • (1 : Matrix (Fin N) (Fin N) K))⁻¹) * t := by
  set D := M - α • (1 : Matrix (Fin N) (Fin N) K) with hDd
  have h1 : t * D = D * t := by
    rw [hDd, Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : t * D⁻¹ = D⁻¹ * t := by
    refine cancelL hD ?_
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD), Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD), Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, h2,
    Matrix.mul_one, Matrix.one_mul]
lemma Rel.idx {g Y : Matrix (Fin N) (Fin N) K} {ω' : K} (r : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) : hermitianCentraliserIndex g = hermitianCentraliserIndex Y := by
  have : T0H g = T0H Y := by
    rw [T0H, T0H]; congr 1
    ext t
    simp only [Set.mem_setOf_eq]
    have : t.val * g = g * t.val ↔ t.val * Y = Y * t.val := by
      constructor
      · intro h
        rw [r.X_eq hc]; exact commute_mobius_matrix (r.units hc).2 h
      · intro h
        rw [r.g_eq hc]; exact commute_mobius_matrix (r.units hc).1 h
    rw [this]
  rw [hermitianCentraliserIndex, hermitianCentraliserIndex, this]
lemma EK_mul_iff_of_det_ne_zero {d : ℕ} {U M : Matrix (Fin N) (Fin N) K} (hU : U.det ≠ 0) : HasOrthonormalKernelFrame d (U * M) ↔ HasOrthonormalKernelFrame d M := by
  constructor
  · rintro ⟨B, b1, b2⟩
    refine ⟨B, b1, ?_⟩
    calc M * B = (U⁻¹ * U) * M * B := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hU), Matrix.one_mul]
      _ = U⁻¹ * ((U * M) * B) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [b2, Matrix.mul_zero]
  · rintro ⟨B, b1, b2⟩
    exact ⟨B, b1, by rw [Matrix.mul_assoc, b2, Matrix.mul_zero]⟩
lemma Rel.kap {g Y : Matrix (Fin N) (Fin N) K} {ω' : K} (r : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) {A : K[X]}
    (hA : A.eval ξ ≠ 0) : hermitianKappaSign A g = hermitianKappaSign (monicMoebiusTransform ξ ω ω' A) Y := by
  rw [hermitianKappaSign_eq_ite, hermitianKappaSign_eq_ite, natDegree_mobius _ _ _ hA]
  have e : aeval Y (monicMoebiusTransform ξ ω ω' A) = ((A.eval ξ)⁻¹ • (Y - ω' • (1 : Matrix (Fin N) (Fin N) K)) ^ A.natDegree) * aeval g A := by
    rw [monicMoebiusTransform, map_mul, aeval_C, r.aeval_moebiusHomogenisation hc le_rfl, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul]
  have hU : ((A.eval ξ)⁻¹ • (Y - ω' • (1 : Matrix (Fin N) (Fin N) K)) ^ A.natDegree).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_pow]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hA)) (pow_ne_zero _ (r.units hc).1)
  rw [e]
  simp only [EK_mul_iff_of_det_ne_zero hU]
lemma map_star_Hd_eq_C_mul (hd : TransformConstants ξ ω) {A : K[X]} (hA : SR A) :
    (MoebiusHomogenisation ξ ω (star ω) A.natDegree A).map (starRingEnd K) =
      C (star (A.coeff 0) * star ξ ^ A.natDegree) * MoebiusHomogenisation ξ ω (star ω) A.natDegree A := by
  set d := A.natDegree with hdd
  have hrel : ∀ j, j ≤ d → star (A.coeff (d - j)) = star (A.coeff 0) * A.coeff j := by
    intro j hj
    have := congrArg (fun P => P.coeff j) hA.2.2
    simp only [coeff_map, coeff_C_mul, coeff_reverse] at this
    rw [revAt_le hj] at this
    exact this
  have hxi : star ξ * ξ = 1 := hd.nx
  rw [MoebiusHomogenisation, Polynomial.map_sum, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e1 : d + 1 - 1 - i = d - i := by omega
  rw [e1]
  have e2 : d - (d - i) = i := by omega
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, e2,
    starRingEnd_apply, star_star, star_mul', star_pow]
  have e3 := hrel (d - i) (by omega)
  rw [e2] at e3
  rw [e3]
  have e4 : star ξ ^ d * ξ ^ (d - i) = star ξ ^ i := by
    calc star ξ ^ d * ξ ^ (d - i) = star ξ ^ i * (star ξ ^ (d - i) * ξ ^ (d - i)) := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
      _ = star ξ ^ i := by rw [← mul_pow, hxi, one_pow, mul_one]
  have e5 : star (A.coeff 0) * A.coeff (d - i) * star ξ ^ i = star (A.coeff 0) * star ξ ^ d * (A.coeff (d - i) * ξ ^ (d - i)) := by
    rw [← e4]; ring
  rw [e5, C_mul, C_mul]
  ring
lemma isMonicStarFixed_mobius (hd : TransformConstants ξ ω) {A : K[X]} (hA : SR A) (h0 : A.eval ξ ≠ 0) : IsMonicStarFixed (monicMoebiusTransform ξ ω (star ω) A) := by
  have hm := monic_mobius ξ ω (star ω) h0
  refine ⟨hm, ?_⟩
  set M := monicMoebiusTransform ξ ω (star ω) A with hM
  have hH : MoebiusHomogenisation ξ ω (star ω) A.natDegree A = C (A.eval ξ) * M := by
    rw [hM, monicMoebiusTransform, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h0]; simp
  have e1 : M.map (starRingEnd K) = C (star (A.eval ξ)⁻¹ * (star (A.coeff 0) * star ξ ^ A.natDegree) * A.eval ξ) * M := by
    calc M.map (starRingEnd K) = (C (A.eval ξ)⁻¹ * MoebiusHomogenisation ξ ω (star ω) A.natDegree A).map (starRingEnd K) := by rw [hM, monicMoebiusTransform]
      _ = C (star (A.eval ξ)⁻¹) * (C (star (A.coeff 0) * star ξ ^ A.natDegree) * MoebiusHomogenisation ξ ω (star ω) A.natDegree A) := by
          rw [Polynomial.map_mul, map_star_Hd_eq_C_mul hd hA, Polynomial.map_C, starRingEnd_apply]
      _ = C (star (A.eval ξ)⁻¹) * (C (star (A.coeff 0) * star ξ ^ A.natDegree) * (C (A.eval ξ) * M)) := by rw [hH]
      _ = _ := by rw [C_mul (a := star (A.eval ξ)⁻¹ * _), C_mul (a := star (A.eval ξ)⁻¹)]; ring
  have e2 : star (A.eval ξ)⁻¹ * (star (A.coeff 0) * star ξ ^ A.natDegree) * A.eval ξ = 1 := by
    have := congrArg (fun P => P.coeff M.natDegree) e1
    simp only [coeff_map, coeff_C_mul, hm.coeff_natDegree, map_one, mul_one] at this
    exact this.symm
  rw [e2, C_1, one_mul] at e1
  intro n
  have := congrArg (fun P => P.coeff n) e1
  simpa [coeff_map, starRingEnd_apply] using this
lemma Cls_empty (iso : ∀ x : K, ‖star x‖ = ‖x‖) {P : K[X]} (h : ¬ IsIntegralPolynomial P) : Cls N P = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun c hc => h ?_
  have e : c.out.1.val.charpoly = P := hc
  rw [← e]
  exact IsIntegralMatrix₁₁.charpoly ((mem_integralUnitaryGroup_iff iso).1 c.out.2).2
end UnitaryTraceFormula.CayleyTransform
end
end
