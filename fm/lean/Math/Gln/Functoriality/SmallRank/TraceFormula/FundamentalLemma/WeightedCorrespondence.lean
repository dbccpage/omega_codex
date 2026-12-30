import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.LieAlgebraForm
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.CyclicVectors
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.StableLatticesIdeals
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.SelfDualLatticeClasses
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices

def AdjoinRootCorrespondence : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∀ F : Subfield K, IsStarFixedLocalField K F q ϖ → ∀ (a' b' : F) (ω : K), Gen K F a' b' ω →
  ∀ (Q : F[X]) (l : AdjoinRoot Q →ₗ[F] F), Q.Monic → HasIntegralCoefficients₂ Q → Q.Separable → (∀ y : AdjoinRoot Q, y ≠ 0 → ∃ x, l (x * y) ≠ 0) →
    (HermitianClassesWithCharpoly Q.natDegree (Q.map F.subtype)).Finite ∧
    ∃ e : HermitianClassesWithCharpoly Q.natDegree (Q.map F.subtype) ≃ Σ h : (AdjoinRoot Q)ˣ ⧸ QuadraticNormSubgroup a' b' (AdjoinRoot Q),
        {o : Quotient (torusOrbitSetoid a' b' (AdjoinRoot Q)) // Quotient.out o ∈ SelfDualStableLattices (a := a') (b := b') l (AdjoinRoot.root Q)
          ((Quotient.out (s := QuotientGroup.leftRel _) h : (AdjoinRoot Q)ˣ) : AdjoinRoot Q)},
      ∀ c, hermitianCentraliserIndex (Quotient.out c.1).1 = (latticeStabiliser₂ (Quotient.out (e c).2.1)).relIndex (UnitaryTraceFormula.Fl.T0 a' b' (AdjoinRoot Q))

def KappaSignCorrespondence : Prop := ForallUnramifiedQuadratic fun K _ _ q ϖ => ∀ F : Subfield K, IsStarFixedLocalField K F q ϖ → ∀ (a' b' : F) (ω : K), Gen K F a' b' ω →
  ∀ (Q₁ Q₂ : F[X]) (l₁ : AdjoinRoot Q₁ →ₗ[F] F) (l₂ : AdjoinRoot Q₂ →ₗ[F] F), Q₁.Monic → Q₂.Monic → HasIntegralCoefficients₂ Q₁ → HasIntegralCoefficients₂ Q₂ →
    (Q₁ * Q₂).Separable → (∀ y : AdjoinRoot Q₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0) →
    (∀ y : AdjoinRoot Q₂, y ≠ 0 → ∃ x, l₂ (x * y) ≠ 0) →
    (HermitianClassesWithCharpoly (Q₁.natDegree + Q₂.natDegree) (Q₁.map F.subtype * Q₂.map F.subtype)).Finite ∧
    ∃ e : HermitianClassesWithCharpoly (Q₁.natDegree + Q₂.natDegree) (Q₁.map F.subtype * Q₂.map F.subtype) ≃
        Σ h : (AdjoinRoot Q₁ × AdjoinRoot Q₂)ˣ ⧸ QuadraticNormSubgroup a' b' (AdjoinRoot Q₁ × AdjoinRoot Q₂),
        {o : Quotient (torusOrbitSetoid a' b' (AdjoinRoot Q₁ × AdjoinRoot Q₂)) // Quotient.out o ∈
          SelfDualStableLattices (a := a') (b := b') (l₁.coprod l₂) (AdjoinRoot.root Q₁, AdjoinRoot.root Q₂)
          ((Quotient.out (s := QuotientGroup.leftRel _) h : (AdjoinRoot Q₁ × AdjoinRoot Q₂)ˣ) : AdjoinRoot Q₁ × AdjoinRoot Q₂)},
      ∀ c, hermitianCentraliserIndex (Quotient.out c.1).1 = (latticeStabiliser₂ (Quotient.out (e c).2.1)).relIndex (UnitaryTraceFormula.Fl.T0 a' b' (AdjoinRoot Q₁ × AdjoinRoot Q₂)) ∧
        hermitianKappaSign (Q₁.map F.subtype) (Quotient.out c.1).1 = eps (a := a') (b := b') q l₁
          ((Quotient.out (s := QuotientGroup.leftRel _) (e c).1 : (AdjoinRoot Q₁ × AdjoinRoot Q₂)ˣ) : AdjoinRoot Q₁ × AdjoinRoot Q₂).1

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices

namespace SigmaSumCast

theorem sumSig {M : Type*} [AddCommMonoid M] {α β γ : Type*} (S : Set α) (P : β → γ → Prop) (u : β → γ → M)
    (w : α → M) (hS : S.Finite) (e : S ≃ Σ b, {g // P b g}) (hw : ∀ c : S, w c = u (e c).1 (e c).2.1) :
    ∑ᶠ c ∈ S, w c = ∑ᶠ b, ∑ᶠ g, if P b g then u b g else 0 := by
  have h1 : ∑ᶠ c ∈ S, w c = ∑ᶠ x : (Σ b, {g // P b g}), u x.1 x.2.1 := by
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv e.symm]
    exact finsum_congr fun x => by rw [hw, Equiv.apply_symm_apply]
  let ι : (Σ b, {g // P b g}) → β × γ := fun x => (x.1, x.2.1)
  have hι : Function.Injective ι := by
    rintro ⟨b, g, hg⟩ ⟨b', g', hg'⟩ h
    simp only [ι, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  let f : β × γ → M := fun p => if P p.1 p.2 then u p.1 p.2 else 0
  have hsupp : Function.support f ⊆ Set.range ι := by
    intro p hp
    by_cases h : P p.1 p.2
    · exact ⟨⟨p.1, p.2, h⟩, rfl⟩
    · exact absurd (by simp [f, h]) hp
  have : Finite S := hS.to_subtype
  have : Finite (Σ b, {g // P b g}) := Finite.of_equiv _ e
  have hfin : (Function.support f).Finite := (Set.finite_range ι).subset hsupp
  have h2 : ∑ᶠ p, f p = ∑ᶠ p ∈ Set.range ι, f p := by
    rw [finsum_mem_def]
    refine finsum_congr fun p => ?_
    by_cases hp : p ∈ Set.range ι
    · simp [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      by_contra hne; exact hp (hsupp hne)
  have h3 := finsum_curry f hfin
  rw [h2, finsum_mem_range hι] at h3
  rw [h1, ← h3]
  refine finsum_congr fun x => ?_
  simp [f, ι, x.2.2]

theorem natCast_finsum_int {γ : Type*} (f : γ → ℕ) : ((∑ᶠ g, f g : ℕ) : ℤ) = ∑ᶠ g, (f g : ℤ) := by
  by_cases h : (Function.support f).Finite
  · exact (Nat.castAddMonoidHom ℤ).map_finsum h
  · rw [finsum_of_infinite_support h, finsum_of_infinite_support]
    · simp
    · simpa [Function.support] using h

end SigmaSumCast

open SigmaSumCast in
theorem stableClassCount_of_adjoinRootCorrespondence (hC : AdjoinRootCorrespondence) : StableClassCount := by
  intro K _ _ q ϖ hK F hF a' b' ω hG Q l hm hi hs hl
  obtain ⟨hfin, e, he⟩ := hC K q ϖ hK F hF a' b' ω hG Q l hm hi hs hl
  unfold StableHermitianCount StableLatticeCount SelfDualOrbitCount
  rw [← Nat.cast_finsum_mem hfin]
  congr 1
  exact sumSig _ _ (fun _ o => (latticeStabiliser₂ (Quotient.out o)).relIndex (UnitaryTraceFormula.Fl.T0 a' b' (AdjoinRoot Q))) _ hfin e he

open SigmaSumCast in
theorem tOK_of (hC : KappaSignCorrespondence) : KappaCountCorrespondence := by
  intro K _ _ q ϖ hK F hF a' b' ω hG Q₁ Q₂ l₁ l₂ hm₁ hm₂ hi₁ hi₂ hs hl₁ hl₂
  obtain ⟨hfin, e, he⟩ := hC K q ϖ hK F hF a' b' ω hG Q₁ Q₂ l₁ l₂ hm₁ hm₂ hi₁ hi₂ hs hl₁ hl₂
  unfold KappaHermitianCount KappaLatticeSum SelfDualOrbitCount
  rw [sumSig _ _ (fun h o => eps (a := a') (b := b') q l₁
      ((Quotient.out (s := QuotientGroup.leftRel _) h : (AdjoinRoot Q₁ × AdjoinRoot Q₂)ˣ) : AdjoinRoot Q₁ × AdjoinRoot Q₂).1 *
      ((latticeStabiliser₂ (Quotient.out o)).relIndex (UnitaryTraceFormula.Fl.T0 a' b' (AdjoinRoot Q₁ × AdjoinRoot Q₂)) : ℤ)) _ hfin e
      (fun c => by rw [(he c).1, (he c).2])]
  refine finsum_congr fun h => ?_
  rw [natCast_finsum_int, mul_finsum]
  refine finsum_congr fun o => ?_
  split_ifs <;> simp

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices

section
variable {K : Type} [NormedField K] [StarRing K] {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]

def lamK (ω : K) (l : A →ₗ[F] F) (z : QuadraticBaseChange₂ a b A) : K := (l z.re : K) + (l z.im : K) * ω

structure Frm (ω : K) (X : A) (l : A →ₗ[F] F) {N : ℕ} (X' : Matrix (Fin N) (Fin N) K) (h : A)
    (φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)) : Prop where
  mulX : ∀ u, φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = X' *ᵥ φ u
  mulW : ∀ u, φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ u
  form : ∀ u v, star (φ u) ⬝ᵥ φ v = lamK ω l ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star u * v)

def IsLat {N : ℕ} (φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : Prop :=
  ∀ u, u ∈ L ↔ ∀ i, ‖φ u i‖ ≤ 1
end

structure Ctx {K : Type} [NormedField K] [StarRing K] (q : ℕ) (ϖ : K) (F : Subfield K) (a b : F) (ω : K)
    {A : Type} [CommRing A] [Algebra F A] (X : A) (l : A →ₗ[F] F) (N : ℕ) (P : F[X]) : Prop where
  uq : IsUnramifiedQuadratic₂ K q ϖ
  fix : IsStarFixedLocalField K F q ϖ
  gen : Gen K F a b ω
  mon : P.Monic
  int : HasIntegralCoefficients₂ P
  sep : P.Separable
  deg : P.natDegree = N
  root : aeval X P = 0
  fin : FiniteDimensional F A
  rank : Module.finrank F A = N
  adj : Algebra.adjoin F {X} = ⊤
  nd : ∀ y : A, y ≠ 0 → ∃ x, l (x * y) ≠ 0

def CEx : Prop := ∀ (K : Type) [NormedField K] [StarRing K] (q : ℕ) (ϖ : K) (F : Subfield K) (a b : F) (ω : K)
  (A : Type) [CommRing A] [Algebra F A] (X : A) (l : A →ₗ[F] F) (N : ℕ) (P : F[X]), Ctx q ϖ F a b ω X l N P →
  ∀ X' ∈ IntegralHermitianMatrices K N, X'.charpoly = P.map F.subtype → ∃ (h : Aˣ) (φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K))
    (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)), Frm ω X l X' (h : A) φ ∧ IsLat φ L

def FrameLatticeSelfDual : Prop := ∀ (K : Type) [NormedField K] [StarRing K] (q : ℕ) (ϖ : K) (F : Subfield K) (a b : F) (ω : K)
  (A : Type) [CommRing A] [Algebra F A] (X : A) (l : A →ₗ[F] F) (N : ℕ) (P : F[X]), Ctx q ϖ F a b ω X l N P →
  ∀ X' ∈ IntegralHermitianMatrices K N, ∀ (h : Aˣ) (φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)),
    Frm ω X l X' (h : A) φ → IsLat φ L → L ∈ SelfDualStableLattices (a := a) (b := b) l X (h : A)

def SelfDualLatticeHasFrame : Prop := ∀ (K : Type) [NormedField K] [StarRing K] (q : ℕ) (ϖ : K) (F : Subfield K) (a b : F) (ω : K)
  (A : Type) [CommRing A] [Algebra F A] (X : A) (l : A →ₗ[F] F) (N : ℕ) (P : F[X]), Ctx q ϖ F a b ω X l N P →
  ∀ (h : Aˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)), L ∈ SelfDualStableLattices (a := a) (b := b) l X (h : A) →
    ∃ X' ∈ IntegralHermitianMatrices K N, X'.charpoly = P.map F.subtype ∧ ∃ φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K), Frm ω X l X' (h : A) φ ∧ IsLat φ L

def CWt : Prop := ∀ (K : Type) [NormedField K] [StarRing K] (q : ℕ) (ϖ : K) (F : Subfield K) (a b : F) (ω : K)
  (A : Type) [CommRing A] [Algebra F A] (X : A) (l : A →ₗ[F] F) (N : ℕ) (P : F[X]), Ctx q ϖ F a b ω X l N P →
  ∀ X' ∈ IntegralHermitianMatrices K N, ∀ (h : Aˣ) (φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)),
    Frm ω X l X' (h : A) φ → IsLat φ L → hermitianCentraliserIndex X' = (latticeStabiliser₂ L).relIndex (UnitaryTraceFormula.Fl.T0 a b A)

def FiniteFrameClasses : Prop := ∀ (K : Type) [NormedField K] [StarRing K] (q : ℕ) (ϖ : K) (F : Subfield K) (a b : F) (ω : K)
  (A : Type) [CommRing A] [Algebra F A] (X : A) (l : A →ₗ[F] F) (N : ℕ) (P : F[X]), Ctx q ϖ F a b ω X l N P →
  (HermitianClassesWithCharpoly N (P.map F.subtype)).Finite

def OrthonormalBasisSignCriterion : Prop := ∀ (K : Type) [NormedField K] [StarRing K] (q : ℕ) (ϖ : K) (F : Subfield K) (a b : F) (ω : K)
  (Q₁ Q₂ : F[X]) (l₁ : AdjoinRoot Q₁ →ₗ[F] F) (l₂ : AdjoinRoot Q₂ →ₗ[F] F) (N : ℕ),
  Ctx q ϖ F a b ω ((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂) (l₁.coprod l₂) N (Q₁ * Q₂) →
  ∀ X' ∈ IntegralHermitianMatrices K N, ∀ (h : (AdjoinRoot Q₁ × AdjoinRoot Q₂)ˣ) (φ : QuadraticBaseChange₂ a b (AdjoinRoot Q₁ × AdjoinRoot Q₂) ≃ₗ[F] (Fin N → K)),
    Frm ω ((AdjoinRoot.root Q₁, AdjoinRoot.root Q₂) : AdjoinRoot Q₁ × AdjoinRoot Q₂) (l₁.coprod l₂) X' (h : AdjoinRoot Q₁ × AdjoinRoot Q₂) φ →
    (∃ L, IsLat φ L) → hermitianKappaSign (Q₁.map F.subtype) X' = eps (a := a) (b := b) q l₁ (h : AdjoinRoot Q₁ × AdjoinRoot Q₂).1

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices
namespace IntegralMatrixLattice

section ku
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {N : ℕ}

theorem int_mulVec (hU : IsUnramifiedQuadratic₂ K q ϖ) {n m : Type} [Fintype n] [Fintype m] (M : Matrix n m K) (x : m → K)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1) (i : n) : ‖(M *ᵥ x) i‖ ≤ 1 := by
  have := hU.ultra
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hM i j) (norm_nonneg _) (hx j)

theorem int_mul (hU : IsUnramifiedQuadratic₂ K q ϖ) (M M' : Matrix (Fin N) (Fin N) K)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (hM' : ∀ i j, ‖M' i j‖ ≤ 1) (i j : Fin N) : ‖(M * M') i j‖ ≤ 1 := by
  have := hU.ultra
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun r _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hM i r) (norm_nonneg _) (hM' r j)

theorem unitary_and_integral_of_mem_integralUnitaryGroup (hU : IsUnramifiedQuadratic₂ K q ϖ) {g : GL (Fin N) K} (hg : g ∈ IntegralUnitaryGroup₂ K N) :
    g.valᴴ * g.val = 1 ∧ ∀ i j, ‖g.val i j‖ ≤ 1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => simp [Matrix.one_apply]; intro i j; split_ifs <;> simp
  | mul x y _ _ hx hy =>
    refine ⟨?_, int_mul hU _ _ hx.2 hy.2⟩
    have : (x * y).val = x.val * y.val := rfl
    rw [this, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc x.valᴴ, hx.1, Matrix.one_mul, hy.1]
  | inv x _ hx =>
    have hinv : (x⁻¹).val = x.valᴴ := by
      have h1 : x.valᴴ * x.val = 1 := hx.1
      have h2 : (x⁻¹).val * x.val = 1 := by simp
      have h3 : x.val * (x⁻¹).val = 1 := by simp
      calc (x⁻¹).val = (x.valᴴ * x.val) * (x⁻¹).val := by rw [h1, Matrix.one_mul]
        _ = x.valᴴ := by rw [Matrix.mul_assoc, h3, Matrix.mul_one]
    refine ⟨?_, fun i j => ?_⟩
    · rw [hinv, Matrix.conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp hx.1
    · rw [hinv, Matrix.conjTranspose_apply, hU.iso]; exact hx.2 j i
end ku

section fr
variable {K : Type} [NormedField K] [StarRing K] {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]
  {N : ℕ} {ω : K} {X : A} {l : A →ₗ[F] F} {X' : Matrix (Fin N) (Fin N) K} {h : A}
  {φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)}

def quadraticUnitMulEquiv (t : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A ≃ₗ[F] QuadraticBaseChange₂ a b A where
  toFun u := (t : QuadraticBaseChange₂ a b A) * u
  invFun u := ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * u
  map_add' := mul_add _
  map_smul' c u := mul_smul_comm c _ u
  left_inv u := by simp
  right_inv u := by simp

@[simp] theorem quadraticUnitMulEquiv_apply (t : (QuadraticBaseChange₂ a b A)ˣ) (u : QuadraticBaseChange₂ a b A) : quadraticUnitMulEquiv (F := F) t u = (t : QuadraticBaseChange₂ a b A) * u := rfl

theorem mk_norm (t : QuadraticBaseChange₂ a b A) : (⟨QuadraticAlgebra.norm t, 0⟩ : QuadraticBaseChange₂ a b A) = t * star t :=
  QuadraticAlgebra.algebraMap_norm_eq_mul_star t

theorem mk_mul (x y : A) : (⟨x * y, 0⟩ : QuadraticBaseChange₂ a b A) = ⟨x, 0⟩ * ⟨y, 0⟩ := by
  ext <;> simp

theorem LatticeFrame.unit (hF : Frm ω X l X' h φ) (t : (QuadraticBaseChange₂ a b A)ˣ) :
    Frm ω X l X' (h * QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A)) ((quadraticUnitMulEquiv t).trans φ) where
  mulX u := by
    simp only [LinearEquiv.trans_apply, quadraticUnitMulEquiv_apply]
    rw [mul_left_comm, hF.mulX]
  mulW u := by
    simp only [LinearEquiv.trans_apply, quadraticUnitMulEquiv_apply]
    rw [mul_left_comm, hF.mulW]
  form u v := by
    simp only [LinearEquiv.trans_apply, quadraticUnitMulEquiv_apply]
    rw [hF.form, mk_mul, mk_norm, star_mul']
    congr 1
    ring

theorem isLat_unit {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : IsLat φ L) (t : (QuadraticBaseChange₂ a b A)ˣ) :
    IsLat ((quadraticUnitMulEquiv t).trans φ) (smL t⁻¹ L) := by
  intro u
  simp only [LinearEquiv.trans_apply, quadraticUnitMulEquiv_apply, ← hL _, smL, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hu; exact ⟨_, hu, by simp⟩

def kE (k : GL (Fin N) K) : (Fin N → K) ≃ₗ[F] (Fin N → K) where
  toFun x := k.val *ᵥ x
  invFun x := (k⁻¹).val *ᵥ x
  map_add' := Matrix.mulVec_add _
  map_smul' c x := Matrix.mulVec_smul _ c x
  left_inv x := by
    show (k⁻¹).val *ᵥ (k.val *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp
  right_inv x := by
    show k.val *ᵥ ((k⁻¹).val *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp

@[simp] theorem generalLinearEquiv_apply₂ (k : GL (Fin N) K) (x : Fin N → K) : kE (F := F) k x = k.val *ᵥ x := rfl

theorem unit_form (k : GL (Fin N) K) (hk : k.valᴴ * k.val = 1) (x y : Fin N → K) :
    star (k.val *ᵥ x) ⬝ᵥ (k.val *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hk, Matrix.one_mulVec]

theorem LatticeFrame.conj (hF : Frm ω X l X' h φ) (k : GL (Fin N) K) (hk : k.valᴴ * k.val = 1) :
    Frm ω X l (k.val * X' * (k⁻¹ : GL (Fin N) K).val) h (φ.trans (kE k)) where
  mulX u := by
    simp only [LinearEquiv.trans_apply, generalLinearEquiv_apply₂]
    rw [hF.mulX, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul]
    simp
  mulW u := by
    simp only [LinearEquiv.trans_apply, generalLinearEquiv_apply₂]
    rw [hF.mulW, Matrix.mulVec_smul]
  form u v := by
    simp only [LinearEquiv.trans_apply, generalLinearEquiv_apply₂]
    rw [unit_form k hk, hF.form]

theorem isLat_conj {q : ℕ} {ϖ : K} (hU : IsUnramifiedQuadratic₂ K q ϖ) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : IsLat φ L)
    {k : GL (Fin N) K} (hk : k ∈ IntegralUnitaryGroup₂ K N) : IsLat (φ.trans (kE k)) L := by
  intro u
  simp only [LinearEquiv.trans_apply, generalLinearEquiv_apply₂]
  rw [hL u]
  have h1 := unitary_and_integral_of_mem_integralUnitaryGroup hU hk
  have h2 := unitary_and_integral_of_mem_integralUnitaryGroup hU (Subgroup.inv_mem _ hk)
  refine ⟨fun hx i => int_mulVec hU _ _ h1.2 hx i, fun hx i => ?_⟩
  have : φ u = (k⁻¹).val *ᵥ (k.val *ᵥ φ u) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp
  rw [this]
  exact int_mulVec hU _ _ h2.2 hx i
end fr
end IntegralMatrixLattice
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice
namespace HermitianFormUniqueness
variable {K : Type} [NormedField K] [StarRing K] {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]
  {N : ℕ} {ω : K} {X : A} {l : A →ₗ[F] F} {X' X'' : Matrix (Fin N) (Fin N) K} {h h₁ h₂ : A}
  {φ φ₁ φ₂ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)}

theorem mk_smul (c : F) (u : QuadraticBaseChange₂ a b A) : (⟨algebraMap F A c, 0⟩ : QuadraticBaseChange₂ a b A) * u = c • u := by
  ext <;> simp <;> rw [Algebra.smul_def]

theorem lin_mul (hadj : Algebra.adjoin F {X} = ⊤) (ψ : QuadraticBaseChange₂ a b A →ₗ[F] QuadraticBaseChange₂ a b A)
    (hX : ∀ u, ψ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = ⟨X, 0⟩ * ψ u)
    (hW : ∀ u, ψ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ⟨0, 1⟩ * ψ u) (u : QuadraticBaseChange₂ a b A) : ψ u = u * ψ 1 := by
  have hA : ∀ x : A, ∀ u, ψ ((⟨x, 0⟩ : QuadraticBaseChange₂ a b A) * u) = ⟨x, 0⟩ * ψ u := by
    intro x
    have hx : x ∈ Algebra.adjoin F {X} := by rw [hadj]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hX
    | algebraMap c => intro u; rw [mk_smul, mk_smul, map_smul]
    | add x y _ _ hx hy =>
      intro u
      have : (⟨x + y, 0⟩ : QuadraticBaseChange₂ a b A) = ⟨x, 0⟩ + ⟨y, 0⟩ := by ext <;> simp
      rw [this, add_mul, add_mul, map_add, hx, hy]
    | mul x y _ _ hx hy =>
      intro u
      rw [mk_mul, mul_assoc, hx, hy, mul_assoc]
  have hu : u = (⟨u.re, 0⟩ : QuadraticBaseChange₂ a b A) * 1 + (⟨u.im, 0⟩ : QuadraticBaseChange₂ a b A) * ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * 1) := by
    ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, hA, hA, hW]
  conv_rhs => rw [hu]
  ring

theorem frm_unit (hadj : Algebra.adjoin F {X} = ⊤) (hF₁ : Frm ω X l X' h₁ φ₁) (hF₂ : Frm ω X l X' h₂ φ₂) :
    ∃ t : (QuadraticBaseChange₂ a b A)ˣ, ∀ u, φ₂ u = φ₁ ((t : QuadraticBaseChange₂ a b A) * u) := by
  let ψ : QuadraticBaseChange₂ a b A ≃ₗ[F] QuadraticBaseChange₂ a b A := φ₂.trans φ₁.symm
  have hX : ∀ u, ψ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = ⟨X, 0⟩ * ψ u := by
    intro u
    apply φ₁.injective
    simp only [ψ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [hF₂.mulX, hF₁.mulX, LinearEquiv.apply_symm_apply]
  have hW : ∀ u, ψ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ⟨0, 1⟩ * ψ u := by
    intro u
    apply φ₁.injective
    simp only [ψ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [hF₂.mulW, hF₁.mulW, LinearEquiv.apply_symm_apply]
  have hm := lin_mul hadj ψ.toLinearMap hX hW
  obtain ⟨s, hs⟩ := ψ.surjective 1
  have h1 : ψ 1 * s = 1 := by
    have := hm s
    simp only [LinearEquiv.coe_coe] at this
    rw [mul_comm, ← this, hs]
  refine ⟨Units.mkOfMulEqOne _ _ h1, fun u => ?_⟩
  have := hm u
  simp only [LinearEquiv.coe_coe] at this
  simp only [Units.val_mkOfMulEqOne]
  rw [mul_comm, ← this]
  simp [ψ]

theorem h_unique (nd : ∀ y : A, y ≠ 0 → ∃ x, l (x * y) ≠ 0)
    (hc : ∀ v, lamK ω l ((⟨h₁, 0⟩ : QuadraticBaseChange₂ a b A) * v) = lamK ω l ((⟨h₂, 0⟩ : QuadraticBaseChange₂ a b A) * v)) : h₁ = h₂ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nd (h₁ - h₂) (sub_ne_zero.mpr hne)
  apply hx
  have := hc ⟨x, 0⟩
  simp only [lamK] at this
  have e : ∀ c : A, ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * ⟨x, 0⟩).re = c * x ∧ ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * ⟨x, 0⟩).im = 0 := by
    intro c; simp
  rw [(e h₁).1, (e h₁).2, (e h₂).1, (e h₂).2] at this
  simp only [map_zero, ZeroMemClass.coe_zero, zero_mul, add_zero] at this
  have h3 := Subtype.coe_injective this
  rw [mul_comm, sub_mul, map_sub, h3, sub_self]

end HermitianFormUniqueness
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice HermitianFormUniqueness
namespace NormOneScaling
variable {K : Type} [NormedField K] [StarRing K] {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]
  {N : ℕ} {ω : K} {X : A} {l : A →ₗ[F] F} {X' X'' : Matrix (Fin N) (Fin N) K} {h : A}
  {φ₁ φ₂ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}

def kK (hG : Gen K F a b ω) (w₁ : ∀ u, φ₁ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ₁ u)
    (w₂ : ∀ u, φ₂ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ₂ u) : (Fin N → K) →ₗ[K] (Fin N → K) where
  toFun x := φ₂ (φ₁.symm x)
  map_add' x y := by simp
  map_smul' z x := by
    obtain ⟨u, v, rfl⟩ := hG.2.2.2.2 z
    have hw : φ₁.symm (ω • x) = (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * φ₁.symm x := by
      rw [LinearEquiv.symm_apply_eq, w₁, LinearEquiv.apply_symm_apply]
    have hs : ∀ (c : F) (y : Fin N → K), (c : K) • y = c • y := fun c y => rfl
    simp only [RingHom.id_apply, add_smul, mul_smul, hs, map_add, map_smul, hw, w₂]

theorem kK_apply_eq_comp_symm (hG : Gen K F a b ω) (w₁ : ∀ u, φ₁ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ₁ u)
    (w₂ : ∀ u, φ₂ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ₂ u) (x : Fin N → K) : kK hG w₁ w₂ x = φ₂ (φ₁.symm x) := rfl

theorem mat_ext {M M' : Matrix (Fin N) (Fin N) K} (hM : ∀ y, M *ᵥ y = M' *ᵥ y) : M = M' := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun y => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact hM y

theorem exists_integralUnitaryGroup_conj_of_frames {q : ℕ} {ϖ : K} (hU : IsUnramifiedQuadratic₂ K q ϖ) (hG : Gen K F a b ω) (hF₁ : Frm ω X l X' h φ₁) (hF₂ : Frm ω X l X'' h φ₂)
    (hL₁ : IsLat φ₁ L) (hL₂ : IsLat φ₂ L) : ∃ k ∈ IntegralUnitaryGroup₂ K N, X'' = k.val * X' * (k⁻¹ : GL (Fin N) K).val := by
  let kl := kK hG hF₁.mulW hF₂.mulW
  let kl' := kK hG hF₂.mulW hF₁.mulW
  let M := LinearMap.toMatrix' kl
  let M' := LinearMap.toMatrix' kl'
  have hMv : ∀ x, M *ᵥ x = φ₂ (φ₁.symm x) := fun x => LinearMap.toMatrix'_mulVec kl x
  have hMv' : ∀ x, M' *ᵥ x = φ₁ (φ₂.symm x) := fun x => LinearMap.toMatrix'_mulVec kl' x
  have h1 : M * M' = 1 := mat_ext fun y => by
    rw [← Matrix.mulVec_mulVec, hMv', hMv]; simp
  have h2 : M' * M = 1 := mat_ext fun y => by
    rw [← Matrix.mulVec_mulVec, hMv, hMv']; simp
  let k : GL (Fin N) K := ⟨M, M', h1, h2⟩
  have hform : ∀ x y, star (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ y := by
    intro x y
    rw [hMv, hMv, hF₂.form, ← hF₁.form]; simp
  have hun : Mᴴ * M = 1 := mat_ext fun y => by
    ext i
    have := hform (Pi.single i 1) y
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at this
    simpa using this
  have hint : ∀ i j, ‖M i j‖ ≤ 1 := by
    intro i j
    have e : M i j = φ₂ (φ₁.symm (Pi.single j 1)) i := by
      rw [← hMv]; simp
    rw [e]
    refine (hL₂ _).mp ((hL₁ _).mpr fun r => ?_) i
    rw [LinearEquiv.apply_symm_apply]
    by_cases hr : r = j
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  refine ⟨k, Subgroup.subset_closure ⟨hun, hint⟩, mat_ext fun y => ?_⟩
  show X'' *ᵥ y = (M * X' * M') *ᵥ y
  obtain ⟨u, rfl⟩ := φ₂.surjective y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMv', LinearEquiv.symm_apply_apply, ← hF₁.mulX, hMv, ← hF₂.mulX]
  simp

theorem tt_char {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) : star (t : QuadraticBaseChange₂ a b A) * t = 1 := by
  induction ht using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => simp
  | mul x y _ _ hx hy =>
    rw [Units.val_mul, star_mul']
    calc _ = (star (x : QuadraticBaseChange₂ a b A) * x) * (star (y : QuadraticBaseChange₂ a b A) * y) := by ring
      _ = 1 := by rw [hx, hy, one_mul]
  | inv x _ hx =>
    have e : ((x⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = star (x : QuadraticBaseChange₂ a b A) := by
      calc ((x⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = (star (x : QuadraticBaseChange₂ a b A) * x) * ((x⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
            rw [hx, one_mul]
        _ = _ := by rw [mul_assoc]; simp
    rw [e, star_star, mul_comm, hx]

theorem norm_eq_one {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : star (t : QuadraticBaseChange₂ a b A) * t = 1) : QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A) = 1 := by
  have := mk_norm (t : QuadraticBaseChange₂ a b A)
  rw [mul_comm, ht] at this
  exact congrArg QuadraticAlgebra.re this

theorem tt_of_norm {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A) = 1) : t ∈ TT a b A := by
  refine Subgroup.subset_closure ?_
  have := mk_norm (t : QuadraticBaseChange₂ a b A)
  rw [ht, mul_comm] at this
  exact this.symm

theorem smulLattice_inv_smulLattice (t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL t⁻¹ (smL t L) = L := by
  ext y
  simp only [smL, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨z, ⟨y', hy', rfl⟩, rfl⟩; simpa using hy'
  · intro hy; exact ⟨(t : QuadraticBaseChange₂ a b A) * y, ⟨y, hy, rfl⟩, by simp⟩

end NormOneScaling
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice HermitianFormUniqueness NormOneScaling
namespace ClassLatticeCorrespondence
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A : Type} [CommRing A] [Algebra F A] {X : A} {l : A →ₗ[F] F} {N : ℕ} {P : F[X]}

abbrev oH (c : Aˣ ⧸ QuadraticNormSubgroup a b A) : Aˣ := Quotient.out (s := QuotientGroup.leftRel _) c

theorem mem_cls {Pm : K[X]} (Y : IntegralHermitianMatrices K N) (hY : Y.1.charpoly = Pm) : Quotient.mk (hermitianConjugacySetoid K N) Y ∈ HermitianClassesWithCharpoly N Pm := by
  obtain ⟨k, hk, e⟩ : (hermitianConjugacySetoid K N).r (Quotient.out (Quotient.mk (hermitianConjugacySetoid K N) Y)) Y := Quotient.mk_out Y
  show (Quotient.out (Quotient.mk (hermitianConjugacySetoid K N) Y)).1.charpoly = Pm
  rw [← hY, e]
  rw [Matrix.coe_units_inv]
  exact (Matrix.charpoly_units_conj k _).symm

theorem cmp (hc : Ctx q ϖ F a b ω X l N P) {Y₁ Y₂ : Matrix (Fin N) (Fin N) K} {h₁ h₂ : Aˣ}
    {φ₁ φ₂ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)} {L₁ L₂ : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hF₁ : Frm ω X l Y₁ (h₁ : A) φ₁) (hF₂ : Frm ω X l Y₂ (h₂ : A) φ₂) (hL₁ : IsLat φ₁ L₁) (hL₂ : IsLat φ₂ L₂)
    {k : GL (Fin N) K} (hk : k ∈ IntegralUnitaryGroup₂ K N) (e : Y₂ = k.val * Y₁ * (k⁻¹ : GL (Fin N) K).val) :
    ∃ t : (QuadraticBaseChange₂ a b A)ˣ, (h₂ : A) = h₁ * QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A) ∧ L₂ = smL t⁻¹ L₁ := by
  have hF₁' : Frm ω X l Y₂ (h₁ : A) (φ₁.trans (kE k)) := e ▸ IntegralMatrixLattice.LatticeFrame.conj hF₁ k (unitary_and_integral_of_mem_integralUnitaryGroup hc.uq hk).1
  have hL₁' := isLat_conj hc.uq hL₁ hk
  obtain ⟨t, ht⟩ := frm_unit hc.adj hF₁' hF₂
  have hu := IntegralMatrixLattice.LatticeFrame.unit hF₁' t
  refine ⟨t, h_unique (a := a) (b := b) (ω := ω) hc.nd fun (v : QuadraticBaseChange₂ a b A) => ?_, ?_⟩
  · have e1 := hF₂.form 1 v
    have e2 := hu.form 1 v
    simp only [LinearEquiv.trans_apply, quadraticUnitMulEquiv_apply, star_one, mul_one] at e1 e2
    rw [← e1, ← e2, ht, ht]
    simp
  · have hl := isLat_unit hL₁' t
    ext u
    rw [hL₂ u, hl u]
    simp only [LinearEquiv.trans_apply, quadraticUnitMulEquiv_apply, ht]

theorem corr (hEx : CEx) (hD : FrameLatticeSelfDual) (hB : SelfDualLatticeHasFrame) (hc : Ctx q ϖ F a b ω X l N P) :
    ∃ e : HermitianClassesWithCharpoly N (P.map F.subtype) ≃ Σ c : Aˣ ⧸ QuadraticNormSubgroup a b A,
        {o : Quotient (torusOrbitSetoid a b A) // Quotient.out o ∈ SelfDualStableLattices (a := a) (b := b) l X (oH c : A)},
      ∀ c, ∃ φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K), Frm ω X l (Quotient.out c.1).1 (oH (e c).1 : A) φ ∧
        IsLat φ (Quotient.out (e c).2.1) := by
  have hb : ∀ x : (Σ c : Aˣ ⧸ QuadraticNormSubgroup a b A,
      {o : Quotient (torusOrbitSetoid a b A) // Quotient.out o ∈ SelfDualStableLattices (a := a) (b := b) l X (oH c : A)}),
      ∃ Y : IntegralHermitianMatrices K N, Y.1.charpoly = P.map F.subtype ∧ ∃ φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K),
        Frm ω X l Y.1 (oH x.1 : A) φ ∧ IsLat φ (Quotient.out x.2.1) := fun x => by
    obtain ⟨Y, hY, hch, φ, hF, hL⟩ := hB K q ϖ F a b ω A X l N P hc (oH x.1) _ x.2.2
    exact ⟨⟨Y, hY⟩, hch, φ, hF, hL⟩
  choose Y hch φ0 hF0 hL0 using hb
  let f : (Σ c : Aˣ ⧸ QuadraticNormSubgroup a b A,
      {o : Quotient (torusOrbitSetoid a b A) // Quotient.out o ∈ SelfDualStableLattices (a := a) (b := b) l X (oH c : A)}) →
      HermitianClassesWithCharpoly N (P.map F.subtype) := fun x => ⟨Quotient.mk (hermitianConjugacySetoid K N) (Y x), mem_cls _ (hch x)⟩
  have hinj : Function.Injective f := by
    intro x₁ x₂ hf
    obtain ⟨k, hk, e⟩ : (hermitianConjugacySetoid K N).r (Y x₁) (Y x₂) := Quotient.exact (congrArg Subtype.val hf)
    obtain ⟨t, ht, hLt⟩ := cmp hc (hF0 x₁) (hF0 x₂) (hL0 x₁) (hL0 x₂) hk e
    have hcl : x₁.1 = x₂.1 := by
      rw [← QuotientGroup.out_eq' x₁.1, ← QuotientGroup.out_eq' x₂.1, QuotientGroup.eq]
      have hu : IsUnit (QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A)) := (t.isUnit.map QuadraticAlgebra.norm)
      refine ⟨t, Units.ext ?_⟩
      simp only [Units.coe_map, Units.val_mul]
      rw [ht, ← mul_assoc, Units.inv_mul, one_mul]
    have hnorm : QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A) = 1 := by
      have : ((oH x₁.1 : Aˣ) : A) * QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A) = (oH x₁.1 : Aˣ) := by
        rw [← ht, hcl]
      exact (Units.mul_right_inj _).mp (this.trans (mul_one _).symm)
    have ho : x₁.2.1 = x₂.2.1 := by
      apply Quotient.out_equiv_out.mp
      exact ⟨t⁻¹, Subgroup.inv_mem _ (tt_of_norm hnorm), hLt⟩
    obtain ⟨c₁, o₁, p₁⟩ := x₁
    obtain ⟨c₂, o₂, p₂⟩ := x₂
    simp only at hcl ho
    subst hcl; subst ho; rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨c, hcm⟩
    obtain ⟨h₀, φ₀, L₀, hF₀, hL₀⟩ := hEx K q ϖ F a b ω A X l N P hc _ (Quotient.out c).2 hcm
    let cl : Aˣ ⧸ QuadraticNormSubgroup a b A := QuotientGroup.mk h₀
    obtain ⟨s, hs⟩ : (oH cl)⁻¹ * h₀ ∈ QuadraticNormSubgroup a b A :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' cl)
    have hs' : ((oH cl : Aˣ) : A) * QuadraticAlgebra.norm (s : QuadraticBaseChange₂ a b A) = h₀ := by
      have := congrArg (fun u : Aˣ => ((oH cl : Aˣ) : A) * (u : A)) hs
      simpa [mul_assoc] using this
    have hinvn : QuadraticAlgebra.norm (s : QuadraticBaseChange₂ a b A) * QuadraticAlgebra.norm ((s⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = 1 := by
      rw [← map_mul]; simp
    have hF₁ : Frm ω X l (Quotient.out c).1 (oH cl : A) ((quadraticUnitMulEquiv s⁻¹).trans φ₀) := by
      have := IntegralMatrixLattice.LatticeFrame.unit hF₀ s⁻¹
      rwa [← hs', mul_assoc, hinvn, mul_one] at this
    have hL₁ := isLat_unit hL₀ s⁻¹
    let o : Quotient (torusOrbitSetoid a b A) := Quotient.mk (torusOrbitSetoid a b A) (smL s⁻¹⁻¹ L₀)
    obtain ⟨t, ht, htL⟩ : (torusOrbitSetoid a b A).r (Quotient.out o) (smL s⁻¹⁻¹ L₀) := Quotient.mk_out _
    have hF₂ : Frm ω X l (Quotient.out c).1 (oH cl : A) ((quadraticUnitMulEquiv t).trans ((quadraticUnitMulEquiv s⁻¹).trans φ₀)) := by
      have := IntegralMatrixLattice.LatticeFrame.unit hF₁ t
      rwa [norm_eq_one (tt_char ht), mul_one] at this
    have hL₂ : IsLat ((quadraticUnitMulEquiv t).trans ((quadraticUnitMulEquiv s⁻¹).trans φ₀)) (Quotient.out o) := by
      have := isLat_unit hL₁ t
      rwa [htL, smulLattice_inv_smulLattice] at this
    have hSD : Quotient.out o ∈ SelfDualStableLattices (a := a) (b := b) l X (oH cl : A) :=
      hD K q ϖ F a b ω A X l N P hc _ (Quotient.out c).2 _ _ _ hF₂ hL₂
    refine ⟨⟨cl, o, hSD⟩, Subtype.ext ?_⟩
    obtain ⟨k, hk, e⟩ := exists_integralUnitaryGroup_conj_of_frames hc.uq hc.gen hF₂ (hF0 ⟨cl, o, hSD⟩) hL₂ (hL0 ⟨cl, o, hSD⟩)
    show Quotient.mk (hermitianConjugacySetoid K N) (Y ⟨cl, o, hSD⟩) = c
    rw [← Quotient.out_eq c]
    exact Quotient.sound (s := hermitianConjugacySetoid K N) ((hermitianConjugacySetoid K N).iseqv.symm (show (hermitianConjugacySetoid K N).r (Quotient.out c) (Y ⟨cl, o, hSD⟩) from ⟨k, hk, e⟩))
  refine ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).symm, fun c => ?_⟩
  set x := (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm c with hx
  have hfx : f x = c := (Equiv.ofBijective f ⟨hinj, hsurj⟩).apply_symm_apply c
  have hr : (hermitianConjugacySetoid K N).r (Y x) (Quotient.out c.1) := by
    rw [← hfx]
    exact (hermitianConjugacySetoid K N).iseqv.symm (Quotient.mk_out (s := hermitianConjugacySetoid K N) (Y x))
  obtain ⟨k, hk, e⟩ := hr
  refine ⟨(φ0 x).trans (kE k), ?_, isLat_conj hc.uq (hL0 x) hk⟩
  rw [e]
  exact IntegralMatrixLattice.LatticeFrame.conj (hF0 x) k (unitary_and_integral_of_mem_integralUnitaryGroup hc.uq hk).1

end ClassLatticeCorrespondence
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices
namespace BinaryHermitianForms
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] {l₁ : A₁ →ₗ[F] F} {l₂ : A₂ →ₗ[F] F} {N : ℕ}

section gen
variable {A : Type} [CommRing A] [Algebra F A]

theorem omF (w : QuadraticBaseChange₂ a b A) : (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * w = ⟨algebraMap F A a * w.im, w.re + algebraMap F A b * w.im⟩ := by
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Prod.algebraMap_apply]

theorem scalar_mul_star_mul_eq (h : A) (u v : QuadraticBaseChange₂ a b A) : (⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star u * v =
    ⟨h * (u.re + algebraMap F A b * u.im) * v.re - algebraMap F A a * h * u.im * v.im,
      h * (u.re + algebraMap F A b * u.im) * v.im - h * u.im * v.re - algebraMap F A b * h * u.im * v.im⟩ := by
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Prod.algebraMap_apply] <;> ring
end gen

def jj (a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] : QuadraticBaseChange₂ a b A₁ →ₗ[F] QuadraticBaseChange₂ a b (A₁ × A₂) where
  toFun u := ⟨(u.re, 0), (u.im, 0)⟩
  map_add' x y := by
    refine QuadraticAlgebra.ext ?_ ?_
    · show ((x + y).re, (0 : A₂)) = (x.re, 0) + (y.re, 0)
      simp [QuadraticAlgebra.re_add]
    · show ((x + y).im, (0 : A₂)) = (x.im, 0) + (y.im, 0)
      simp [QuadraticAlgebra.im_add]
  map_smul' c x := by
    refine QuadraticAlgebra.ext ?_ ?_
    · show ((c • x).re, (0 : A₂)) = c • (x.re, (0 : A₂))
      simp [QuadraticAlgebra.re_smul]
    · show ((c • x).im, (0 : A₂)) = c • (x.im, (0 : A₂))
      simp [QuadraticAlgebra.im_smul]

theorem re_jj (u : QuadraticBaseChange₂ a b A₁) : (jj a b A₁ A₂ u).re = (u.re, 0) := rfl
theorem im_jj (u : QuadraticBaseChange₂ a b A₁) : (jj a b A₁ A₂ u).im = (u.im, 0) := rfl

theorem firstFactorInclusion_injective : Function.Injective (jj a b A₁ A₂) := by
  intro x y h
  have h1 := congrArg (fun z => z.re.1) h
  have h2 := congrArg (fun z => z.im.1) h
  exact QuadraticAlgebra.ext h1 h2

theorem omega_mul_jj (u : QuadraticBaseChange₂ a b A₁) : (⟨0, 1⟩ : QuadraticBaseChange₂ a b (A₁ × A₂)) * jj a b A₁ A₂ u = jj a b A₁ A₂ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A₁) * u) := by
  refine (omF _).trans ?_
  rw [omF]
  refine QuadraticAlgebra.ext ?_ ?_
  · exact Prod.ext (by simp [im_jj, re_jj, Prod.algebraMap_apply]) (by simp [im_jj, re_jj, Prod.algebraMap_apply])
  · exact Prod.ext (by simp [im_jj, re_jj, Prod.algebraMap_apply]) (by simp [im_jj, re_jj, Prod.algebraMap_apply])

theorem mk_mul_star_jj_mul_jj (h : A₁ × A₂) (u v : QuadraticBaseChange₂ a b A₁) : (⟨h, 0⟩ : QuadraticBaseChange₂ a b (A₁ × A₂)) * star (jj a b A₁ A₂ u) * jj a b A₁ A₂ v =
    jj a b A₁ A₂ ((⟨h.1, 0⟩ : QuadraticBaseChange₂ a b A₁) * star u * v) := by
  refine (scalar_mul_star_mul_eq _ _ _).trans ?_
  rw [scalar_mul_star_mul_eq]
  refine QuadraticAlgebra.ext ?_ ?_
  · exact Prod.ext (by simp [im_jj, re_jj, Prod.algebraMap_apply]) (by simp [im_jj, re_jj, Prod.algebraMap_apply])
  · exact Prod.ext (by simp [im_jj, re_jj, Prod.algebraMap_apply]) (by simp [im_jj, re_jj, Prod.algebraMap_apply])

theorem functional_firstFactorInclusion (z : QuadraticBaseChange₂ a b A₁) : lamK ω (l₁.coprod l₂) (jj a b A₁ A₂ z) = lamK ω l₁ z := by
  simp [lamK, re_jj, im_jj]

theorem aeval_pair (X₁ : A₁) (X₂ : A₂) (f : F[X]) : aeval ((X₁, X₂) : A₁ × A₂) f = (aeval X₁ f, aeval X₂ f) := by
  ext
  · exact (Polynomial.aeval_algHom_apply (AlgHom.fst F A₁ A₂) ((X₁, X₂) : A₁ × A₂) f).symm
  · exact (Polynomial.aeval_algHom_apply (AlgHom.snd F A₁ A₂) ((X₁, X₂) : A₁ × A₂) f).symm

section frm
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {l : A →ₗ[F] F} {X' : Matrix (Fin N) (Fin N) K} {h : A}
  {φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)}

theorem frm_pow (mulX : ∀ u, φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = X' *ᵥ φ u) (n : ℕ) (u : QuadraticBaseChange₂ a b A) :
    φ ((⟨X ^ n, 0⟩ : QuadraticBaseChange₂ a b A) * u) = (X' ^ n) *ᵥ φ u := by
  induction n generalizing u with
  | zero =>
    have : (⟨X ^ 0, 0⟩ : QuadraticBaseChange₂ a b A) = 1 := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Prod.algebraMap_apply]
    rw [this, one_mul]; simp
  | succ n ih =>
    have : (⟨X ^ (n + 1), 0⟩ : QuadraticBaseChange₂ a b A) = ⟨X ^ n, 0⟩ * ⟨X, 0⟩ := by ext <;> simp [pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Prod.algebraMap_apply]
    rw [this, mul_assoc, ih, mulX, Matrix.mulVec_mulVec, pow_succ]

theorem frm_poly (mulX : ∀ u, φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = X' *ᵥ φ u) (f : F[X]) (u : QuadraticBaseChange₂ a b A) :
    φ ((⟨aeval X f, 0⟩ : QuadraticBaseChange₂ a b A) * u) = (aeval X' (f.map F.subtype)) *ᵥ φ u := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    have : (⟨aeval X (f + g), 0⟩ : QuadraticBaseChange₂ a b A) = ⟨aeval X f, 0⟩ + ⟨aeval X g, 0⟩ := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Prod.algebraMap_apply]
    rw [this, add_mul, map_add, hf, hg, Polynomial.map_add, map_add, Matrix.add_mulVec]
  | monomial n c =>
    have e1 : (⟨aeval X (monomial n c), 0⟩ : QuadraticBaseChange₂ a b A) * u = c • ((⟨X ^ n, 0⟩ : QuadraticBaseChange₂ a b A) * u) := by
      rw [aeval_monomial, ← Algebra.smul_def, ← smul_mul_assoc]
      congr 1
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Prod.algebraMap_apply]
    rw [e1, map_smul, frm_pow mulX, Polynomial.map_monomial, aeval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec]
    rfl
end frm

end BinaryHermitianForms
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice HermitianFormUniqueness NormOneScaling
namespace TorusStabiliserMap
variable {K : Type} [NormedField K] [StarRing K] {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]
  {N : ℕ} {ω : K} {φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)}

def kl (hG : Gen K F a b ω) (hW : ∀ u, φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ u) (u : QuadraticBaseChange₂ a b A) :
    (Fin N → K) →ₗ[K] (Fin N → K) where
  toFun x := φ (u * φ.symm x)
  map_add' x y := by simp [mul_add]
  map_smul' z x := by
    obtain ⟨r, s, rfl⟩ := hG.2.2.2.2 z
    have hw : φ.symm (ω • x) = (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * φ.symm x := by
      rw [LinearEquiv.symm_apply_eq, hW, LinearEquiv.apply_symm_apply]
    have hs : ∀ (c : F) (y : Fin N → K), (c : K) • y = c • y := fun c y => rfl
    have key : φ (u * ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * φ.symm x)) = ω • φ (u * φ.symm x) := by rw [mul_left_comm, hW]
    simp only [RingHom.id_apply, add_smul, mul_smul, hs, map_add, map_smul, hw]
    rw [mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul, key]

def rB (hG : Gen K F a b ω) (hW : ∀ u, φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ u) (u : QuadraticBaseChange₂ a b A) : Matrix (Fin N) (Fin N) K :=
  LinearMap.toMatrix' (kl hG hW u)

variable (hG : Gen K F a b ω) (hW : ∀ u, φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ u)

theorem rB_mulVec (u : QuadraticBaseChange₂ a b A) (x : Fin N → K) : rB hG hW u *ᵥ x = φ (u * φ.symm x) :=
  LinearMap.toMatrix'_mulVec (kl hG hW u) x

theorem rB_mulVec_apply (u v : QuadraticBaseChange₂ a b A) : rB hG hW u *ᵥ φ v = φ (u * v) := by
  rw [rB_mulVec, LinearEquiv.symm_apply_apply]

def rA : QuadraticBaseChange₂ a b A →ₐ[F] Matrix (Fin N) (Fin N) K where
  toFun := rB hG hW
  map_one' := mat_ext fun y => by rw [rB_mulVec]; simp
  map_mul' u v := mat_ext fun y => by
    rw [← Matrix.mulVec_mulVec, rB_mulVec, rB_mulVec, rB_mulVec]; simp [mul_assoc]
  map_zero' := mat_ext fun y => by rw [rB_mulVec]; simp
  map_add' u v := mat_ext fun y => by
    rw [Matrix.add_mulVec, rB_mulVec, rB_mulVec, rB_mulVec]; simp [add_mul]
  commutes' c := mat_ext fun y => by
    rw [rB_mulVec, Algebra.algebraMap_eq_smul_one c, smul_mul_assoc, one_mul, map_smul,
      LinearEquiv.apply_symm_apply, Algebra.algebraMap_eq_smul_one c, Matrix.smul_mulVec, Matrix.one_mulVec]

@[simp] theorem rA_apply_eq_rB (u : QuadraticBaseChange₂ a b A) : rA hG hW u = rB hG hW u := rfl

theorem matrixRep_injective {u v : QuadraticBaseChange₂ a b A} (h : rB hG hW u = rB hG hW v) : u = v := by
  have := rB_mulVec_apply hG hW u 1
  rw [h, rB_mulVec_apply hG hW v 1] at this
  simpa using (φ.injective this).symm

def rho : (QuadraticBaseChange₂ a b A)ˣ →* GL (Fin N) K :=
  MonoidHom.toHomUnits ((rA hG hW).toMonoidHom.comp (Units.coeHom (QuadraticBaseChange₂ a b A)))

@[simp] theorem rho_val (t : (QuadraticBaseChange₂ a b A)ˣ) : (rho hG hW t).val = rB hG hW t := rfl

theorem rho_inj : Function.Injective (rho hG hW) := fun s t h =>
  Units.ext (matrixRep_injective hG hW (congrArg Units.val h))

theorem aeval_matrixRep (t : QuadraticBaseChange₂ a b A) (f : F[X]) :
    aeval (rB hG hW t) (f.map F.subtype) = rB hG hW (aeval t f) := by
  have h1 : aeval (rB hG hW t) (f.map (algebraMap F K)) = aeval (rB hG hW t) f := Polynomial.aeval_map_algebraMap K _ f
  have h2 := Polynomial.aeval_algHom_apply (rA hG hW) t f
  simp only [rA_apply_eq_rB] at h2
  exact h1.trans h2

theorem unit_of_form {M : Matrix (Fin N) (Fin N) K} (hform : ∀ x y, star (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ y) : Mᴴ * M = 1 :=
  mat_ext fun y => by
    ext i
    have := hform (Pi.single i 1) y
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at this
    simpa using this

end TorusStabiliserMap
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices
namespace FormRepresentativeLattice

section
variable {F : Type} [Field F] {A : Type} [CommRing A] [Algebra F A]

theorem minpoly_eq {X : A} {P : F[X]} (hm : P.Monic) (hfin : FiniteDimensional F A)
    (hrank : Module.finrank F A = P.natDegree) (hroot : aeval X P = 0) (hadj : Algebra.adjoin F {X} = ⊤) :
    minpoly F X = P := by
  have hint : IsIntegral F X := ⟨P, hm, by rwa [← aeval_def]⟩
  have h1 : Module.finrank F A = (minpoly F X).natDegree := (PowerBasis.ofAdjoinEqTop hint hadj).finrank
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd F X hroot) ?_).symm
  omega

theorem ex_rep {X : A} {P : F[X]} (hm : P.Monic) (hroot : aeval X P = 0) (hadj : Algebra.adjoin F {X} = ⊤) (x : A) :
    ∃ r : F[X], r.degree < P.natDegree ∧ x = aeval X r := by
  have hx : x ∈ Algebra.adjoin F {X} := by rw [hadj]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  refine ⟨p %ₘ P, ?_, ?_⟩
  · have := degree_modByMonic_lt p hm
    rwa [degree_eq_natDegree hm.ne_zero] at this
  · conv_lhs => rw [← modByMonic_add_div p P]
    simp [hroot]

theorem aeval_sum {R : Type} [Semiring R] [Algebra F R] {N : ℕ} (r : F[X]) (hr : r.degree < N) (x : R) :
    aeval x r = ∑ j : Fin N, r.coeff j • x ^ (j : ℕ) := by
  by_cases h : r = 0
  · simp [h]
  · rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).2 hr), Finset.sum_range]

theorem ex_rho {R : Type} [Ring R] [Algebra F R] {X : A} {P : F[X]} (hm : P.Monic) (hfin : FiniteDimensional F A)
    (hrank : Module.finrank F A = P.natDegree) (hroot : aeval X P = 0) (hadj : Algebra.adjoin F {X} = ⊤)
    (Y : R) (hY : aeval Y P = 0) : ∃ ρ : A →ₐ[F] R, ∀ p : F[X], ρ (aeval X p) = aeval Y p := by
  have hs : Function.Surjective (aeval X : F[X] →ₐ[F] A) := by
    intro x
    obtain ⟨r, -, h⟩ := ex_rep hm hroot hadj x
    exact ⟨r, h.symm⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  have hk : ∀ p ∈ RingHom.ker (aeval X : F[X] →ₐ[F] A), (aeval Y : F[X] →ₐ[F] R) p = 0 := by
    intro p hp
    have : minpoly F X ∣ p := minpoly.dvd F X hp
    rw [minpoly_eq hm hfin hrank hroot hadj] at this
    obtain ⟨c, rfl⟩ := this
    simp [hY]
  refine ⟨(Ideal.Quotient.liftₐ _ (aeval Y) hk).comp e.symm.toAlgHom, fun p => ?_⟩
  have : e.symm (aeval X p) = Ideal.Quotient.mk _ p := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  show Ideal.Quotient.liftₐ _ (aeval Y) hk (e.symm (aeval X p)) = _
  rw [this]; rfl

theorem ex_dual (hfin : FiniteDimensional F A) {l : A →ₗ[F] F} (nd : ∀ y : A, y ≠ 0 → ∃ x, l (x * y) ≠ 0)
    (f : A →ₗ[F] F) : ∃ h : A, ∀ x, f x = l (h * x) := by
  let T : A →ₗ[F] Module.Dual F A := (LinearMap.mul F A).compr₂ l
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    by_contra h0
    obtain ⟨x, hx⟩ := nd y h0
    apply hx
    have := LinearMap.congr_fun hy x
    simpa [T, mul_comm] using this
  obtain ⟨h, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hT f
  exact ⟨h, fun x => rfl⟩

theorem isUnit_of_inj (hfin : FiniteDimensional F A) {h : A} (hi : ∀ y, h * y = 0 → y = 0) : IsUnit h := by
  have hT : Function.Injective (LinearMap.mulLeft F h) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun y hy => hi y hy
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.1 hT) 1
  exact IsUnit.of_mul_eq_one y hy
end

section
variable {K : Type} [NormedField K] [StarRing K] {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]
  {N : ℕ}

def cyclicVectorMap (a b : F) (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (e : Fin N → K) (ω : K) : QuadraticBaseChange₂ a b A →ₗ[F] (Fin N → K) where
  toFun u := ρ u.re *ᵥ e + ω • (ρ u.im *ᵥ e)
  map_add' u v := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, Matrix.add_mulVec, smul_add]
    abel
  map_smul' r u := by
    simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, map_smul, RingHom.id_apply, smul_add]
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, smul_comm ω r]

theorem cyclicVectorMap_apply (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (e : Fin N → K) (ω : K) (u : QuadraticBaseChange₂ a b A) :
    cyclicVectorMap a b ρ e ω u = ρ u.re *ᵥ e + ω • (ρ u.im *ᵥ e) := rfl

theorem W_sum (M : Matrix (Fin N) (Fin N) K) (e : Fin N → K) (ω : K) (cu cv : Fin N → F) (Mx My : Matrix (Fin N) (Fin N) K)
    (hx : Mx = ∑ j : Fin N, cu j • M ^ (j : ℕ)) (hy : My = ∑ j : Fin N, cv j • M ^ (j : ℕ)) :
    Mx *ᵥ e + ω • (My *ᵥ e) = CayleyTransform.KrylovMatrix₃ M e *ᵥ (fun j => (cu j : K) + ω * (cv j : K)) := by
  rw [CayleyTransform.Wm_mulVec_eq_sum_smul_pow_mulVec, hx, hy, Matrix.sum_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∀ c : F, c • M ^ (j : ℕ) = (c : K) • M ^ (j : ℕ) := fun c => rfl
  rw [e1, e1, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, add_smul, mul_smul]

theorem phi_inj {X : A} {P : F[X]} {X' : Matrix (Fin N) (Fin N) K} {e : Fin N → K} {ω : K}
    (hm : P.Monic) (hN : P.natDegree = N) (hroot : aeval X P = 0) (hadj : Algebra.adjoin F {X} = ⊤)
    (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (hρ : ∀ p : F[X], ρ (aeval X p) = aeval X' p)
    (hdet : (CayleyTransform.KrylovMatrix₃ X' e).det ≠ 0) (hind : ∀ u v : F, (u : K) + ω * (v : K) = 0 → u = 0 ∧ v = 0) :
    Function.Injective (cyclicVectorMap a b ρ e ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  obtain ⟨r, hr, h1⟩ := ex_rep hm hroot hadj u.re
  obtain ⟨s, hs, h2⟩ := ex_rep hm hroot hadj u.im
  rw [hN] at hr hs
  rw [cyclicVectorMap_apply, W_sum X' e ω (fun j => r.coeff j) (fun j => s.coeff j) _ _ (by rw [h1, hρ]; exact aeval_sum r hr X')
    (by rw [h2, hρ]; exact aeval_sum s hs X')] at hu
  have hc := Matrix.eq_zero_of_mulVec_eq_zero hdet hu
  have hc' : ∀ j : Fin N, r.coeff j = 0 ∧ s.coeff j = 0 := fun j => hind _ _ (congr_fun hc j)
  have hz : ∀ t : F[X], t.degree < N → (∀ j : Fin N, t.coeff j = 0) → t = 0 := by
    intro t ht hj
    refine Polynomial.ext fun n => ?_
    by_cases hn : n < N
    · simpa using hj ⟨n, hn⟩
    · rw [coeff_zero]
      exact coeff_eq_zero_of_degree_lt (ht.trans_le (by exact_mod_cast not_lt.1 hn))
  have hr0 := hz r hr fun j => (hc' j).1
  have hs0 := hz s hs fun j => (hc' j).2
  ext
  · rw [h1, hr0]; simp
  · rw [h2, hs0]; simp

theorem phi_surj {X : A} {X' : Matrix (Fin N) (Fin N) K} {e : Fin N → K} {ω : K}
    (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (hρ : ρ X = X')
    (hdet : (CayleyTransform.KrylovMatrix₃ X' e).det ≠ 0) (hgen : ∀ z : K, ∃ u v : F, z = (u : K) + (v : K) * ω) :
    Function.Surjective (cyclicVectorMap a b ρ e ω) := by
  intro w
  set W := CayleyTransform.KrylovMatrix₃ X' e with hW
  have hu : IsUnit W.det := isUnit_iff_ne_zero.2 hdet
  set c := W⁻¹ *ᵥ w with hc
  have hwc : W *ᵥ c = w := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  choose cu cv hcuv using hgen
  have hs : ∀ d : Fin N → F, ρ (∑ j : Fin N, d j • X ^ (j : ℕ)) = ∑ j : Fin N, d j • X' ^ (j : ℕ) := by
    intro d; simp [map_sum, map_smul, map_pow, hρ]
  refine ⟨⟨∑ j : Fin N, cu (c j) • X ^ (j : ℕ), ∑ j : Fin N, cv (c j) • X ^ (j : ℕ)⟩, ?_⟩
  rw [cyclicVectorMap_apply, W_sum X' e ω (fun j => cu (c j)) (fun j => cv (c j)) _ _ (hs _) (hs _), ← hwc]
  congr 1
  funext j
  rw [mul_comm ω]
  exact (hcuv (c j)).symm
end
end FormRepresentativeLattice
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices
namespace FormRepresentativeLattice

variable {K : Type} [NormedField K] [StarRing K] {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]
  {N : ℕ}

theorem aeval_herm {X' : Matrix (Fin N) (Fin N) K} (hh : X'ᴴ = X') (hF : ∀ x : K, x ∈ F ↔ star x = x) (p : F[X]) :
    (aeval X' p)ᴴ = aeval X' p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, conjTranspose_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial]
    have e1 : algebraMap F (Matrix (Fin N) (Fin N) K) c = (c : K) • (1 : Matrix (Fin N) (Fin N) K) := by
      rw [Algebra.algebraMap_eq_smul_one]; rfl
    rw [e1, Matrix.smul_mul, one_mul, conjTranspose_smul, conjTranspose_pow, hh, (hF c).1 c.2]

theorem rho_herm {X : A} {P : F[X]} {X' : Matrix (Fin N) (Fin N) K} (hm : P.Monic) (hroot : aeval X P = 0)
    (hadj : Algebra.adjoin F {X} = ⊤) (hh : X'ᴴ = X') (hF : ∀ x : K, x ∈ F ↔ star x = x)
    (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (hρ : ∀ p : F[X], ρ (aeval X p) = aeval X' p) (x : A) : (ρ x)ᴴ = ρ x := by
  obtain ⟨r, -, rfl⟩ := ex_rep hm hroot hadj x
  rw [hρ]; exact aeval_herm hh hF r

theorem dot_rho (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (hH : ∀ x, (ρ x)ᴴ = ρ x) (e : Fin N → K) (x y : A) :
    star (ρ x *ᵥ e) ⬝ᵥ (ρ y *ᵥ e) = star e ⬝ᵥ (ρ (x * y) *ᵥ e) := by
  rw [Matrix.star_mulVec, hH, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, map_mul]

theorem f_self {M : Matrix (Fin N) (Fin N) K} (hM : Mᴴ = M) (e : Fin N → K) :
    star (star e ⬝ᵥ (M *ᵥ e)) = star e ⬝ᵥ (M *ᵥ e) := by
  rw [← Matrix.star_dotProduct_star, star_star, Matrix.star_mulVec, hM, ← Matrix.dotProduct_mulVec]

def fL (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (hH : ∀ x, (ρ x)ᴴ = ρ x) (hF : ∀ x : K, x ∈ F ↔ star x = x)
    (e : Fin N → K) : A →ₗ[F] F where
  toFun x := ⟨star e ⬝ᵥ (ρ x *ᵥ e), (hF _).2 (f_self (hH x) e)⟩
  map_add' x y := by
    apply Subtype.ext
    simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' r x := by
    apply Subtype.ext
    have e1 : r • ρ x = (r : K) • ρ x := rfl
    simp only [map_smul, e1, Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]
    rfl

theorem coe_matrixCoeffFunctional_apply (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (hH : ∀ x, (ρ x)ᴴ = ρ x) (hF : ∀ x : K, x ∈ F ↔ star x = x)
    (e : Fin N → K) (x : A) : ((fL ρ hH hF e x : F) : K) = star e ⬝ᵥ (ρ x *ᵥ e) := rfl

theorem ind_of_gen {ω : K} (hq : IsUnramifiedQuadratic F a b) (hn : ‖ω‖ ≤ 1) (h2 : ω ^ 2 = (a : K) + (b : K) * ω) (u v : F)
    (h : (u : K) + ω * (v : K) = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨Subtype.ext ?_, rfl⟩
    simpa using h
  · exfalso
    have hvK : (v : K) ≠ 0 := by simpa using hv
    set t : F := -u / v with ht
    have htK : (t : K) = ω := by
      rw [ht]; push_cast
      field_simp
      linear_combination -h
    have hnt : ‖t‖ ≤ 1 := by
      have : ‖t‖ = ‖(t : K)‖ := rfl
      rw [this, htK]; exact hn
    have h0 := hq.2.2 t hnt
    have hz : t ^ 2 - b * t - a = 0 := by
      apply Subtype.ext
      push_cast
      rw [htK, h2]; simp
    rw [hz, norm_zero] at h0
    exact zero_ne_one h0

theorem form_eq {ω : K} (hs : star ω = (b : K) - ω) (h2 : ω ^ 2 = (a : K) + (b : K) * ω)
    (ρ : A →ₐ[F] Matrix (Fin N) (Fin N) K) (hH : ∀ x, (ρ x)ᴴ = ρ x) (e : Fin N → K) (l : A →ₗ[F] F) (h : A)
    (hf : ∀ x, star e ⬝ᵥ (ρ x *ᵥ e) = (l (h * x) : K)) (u v : QuadraticBaseChange₂ a b A) :
    star (cyclicVectorMap a b ρ e ω u) ⬝ᵥ cyclicVectorMap a b ρ e ω v = lamK ω l ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star u * v) := by
  have hre : ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star u * v).re = h * (u.re * v.re) + algebraMap F A b * (h * (u.im * v.re)) -
      algebraMap F A a * (h * (u.im * v.im)) := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    ring
  have him : ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star u * v).im = h * (u.re * v.im) - h * (u.im * v.re) := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    ring
  have hsm : ∀ (c : F) (z : A), l (algebraMap F A c * z) = c * l z := by
    intro c z; rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  simp only [lamK, hre, him, map_add, map_sub, hsm]
  simp only [cyclicVectorMap_apply, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dot_rho ρ hH, hf, smul_eq_mul, hs]
  push_cast
  linear_combination (-(l (h * (u.im * v.im)) : K)) * h2

end FormRepresentativeLattice
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices
namespace FormRepresentativeLattice

def latOf {K : Type} [NormedField K] {F : Subfield K} [IsUltrametricDist K] [IsUltrametricDist F] {V : Type}
    [AddCommGroup V] [Module F V] {N : ℕ} (φ : V →ₗ[F] (Fin N → K)) : Submodule (oF F) V where
  carrier := {u | ∀ i, ‖φ u i‖ ≤ 1}
  add_mem' {u v} hu hv i := by
    rw [map_add, Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu i) (hv i))
  zero_mem' i := by simp
  smul_mem' r u hu i := by
    have hr : ‖(r : F)‖ ≤ 1 := (UnitaryTraceFormula.StableLatticeUnit.mem_integerRing_iff_of_ultrametric _).1 r.2
    have e1 : r • u = (r : F) • u := rfl
    have e2 : ((r : F) • φ u) i = ((r : F) : K) * φ u i := rfl
    rw [e1, map_smul, e2, norm_mul]
    exact mul_le_one₀ hr (norm_nonneg _) (hu i)

end FormRepresentativeLattice

open FormRepresentativeLattice in
theorem cEx : CEx := by
  intro K _ _ q ϖ F a b ω A _ _ X l N P c X' hX' hcp
  obtain ⟨hgq, hgn, hg2, hgs, hgz⟩ := c.gen
  have hF := c.fix.1
  obtain ⟨hϖ, hLF, -⟩ := c.fix.2
  have : IsUltrametricDist K := c.uq.ultra
  have : IsUltrametricDist F := hLF.ultra
  have hfin := c.fin
  have hrank : Module.finrank F A = P.natDegree := by rw [c.rank, c.deg]
  have hsep : X'.charpoly.Separable := by rw [hcp]; exact c.sep.map
  obtain ⟨e, he⟩ := CayleyTransform.exists_cyclic hsep
  have hY : aeval X' P = 0 := by
    have h1 := Matrix.aeval_self_charpoly X'
    rw [hcp] at h1
    have h2 : aeval X' (P.map (algebraMap F K)) = aeval X' P := aeval_map_algebraMap K X' P
    rw [← h2]; exact h1
  obtain ⟨ρ, hρ⟩ := ex_rho c.mon hfin hrank c.root c.adj X' hY
  have hρX : ρ X = X' := by simpa using hρ Polynomial.X
  have hH := rho_herm c.mon c.root c.adj hX'.1 hF ρ hρ
  have hinj : Function.Injective (cyclicVectorMap a b ρ e ω) :=
    phi_inj c.mon c.deg c.root c.adj ρ hρ he (ind_of_gen hgq hgn hg2)
  have hsur : Function.Surjective (cyclicVectorMap a b ρ e ω) := phi_surj ρ hρX he hgz
  obtain ⟨h, hh⟩ := ex_dual hfin c.nd (fL ρ hH hF e)
  have hf : ∀ x, star e ⬝ᵥ (ρ x *ᵥ e) = (l (h * x) : K) := fun x => by rw [← hh, coe_matrixCoeffFunctional_apply]
  have hform := form_eq hgs hg2 ρ hH e l h hf
  have hi : ∀ y, h * y = 0 → y = 0 := by
    intro y hy
    have hv : ∀ x, star (ρ x *ᵥ e) ⬝ᵥ (ρ y *ᵥ e) = 0 := by
      intro x
      rw [dot_rho ρ hH, hf, show h * (x * y) = x * (h * y) by ring, hy]
      simp
    have hw : ∀ w, star w ⬝ᵥ (ρ y *ᵥ e) = 0 := by
      intro w
      obtain ⟨u, rfl⟩ := hsur w
      simp only [cyclicVectorMap_apply, star_add, star_smul, add_dotProduct, smul_dotProduct, hv]
      simp
    have h0 : ρ y *ᵥ e = 0 := by
      funext i
      simpa using hw (Pi.single i 1)
    have h1 : cyclicVectorMap a b ρ e ω (⟨y, 0⟩ : QuadraticBaseChange₂ a b A) = 0 := by
      simp [cyclicVectorMap_apply, h0]
    have h2 := (map_eq_zero_iff _ hinj).1 h1
    exact congrArg QuadraticAlgebra.re h2
  obtain ⟨hu, rfl⟩ := isUnit_of_inj hfin hi
  refine ⟨hu, LinearEquiv.ofBijective (cyclicVectorMap a b ρ e ω) ⟨hinj, hsur⟩, latOf (cyclicVectorMap a b ρ e ω), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u
    show cyclicVectorMap a b ρ e ω _ = X' *ᵥ cyclicVectorMap a b ρ e ω u
    simp only [cyclicVectorMap_apply, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
      zero_mul, mul_zero, add_zero, map_mul, hρX, Matrix.mulVec_mulVec]
  · intro u
    show cyclicVectorMap a b ρ e ω _ = ω • cyclicVectorMap a b ρ e ω u
    have hA : ∀ (c : F) (z : A), ρ (algebraMap F A c * z) *ᵥ e = (c : K) • (ρ z *ᵥ e) := by
      intro c z
      rw [← Algebra.smul_def, map_smul]
      exact Matrix.smul_mulVec _ _ _
    have hre : ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u).re = algebraMap F A a * u.im := by simp
    have him : ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u).im = u.re + algebraMap F A b * u.im := by simp
    rw [cyclicVectorMap_apply, cyclicVectorMap_apply, hre, him, map_add, Matrix.add_mulVec, hA, hA, smul_add, smul_add, smul_smul, smul_smul,
      ← sq, hg2, add_smul, mul_comm ω, mul_smul]
    abel
  · exact hform
  · intro u
    rfl

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices UnitaryTraceFormula.IntegralClosureIndex
namespace ScaledLatticeFiniteness
section gen
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}

theorem unitSmulLattice_eq_scale (t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL t L = sc t L := by
  ext y
  rw [mem_sc]
  simp only [smL, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩; simpa using hz
  · intro hy; exact ⟨_, hy, by simp⟩

theorem sc_mono (t : (QuadraticBaseChange₂ a b A)ˣ) {L M : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (h : L ≤ M) : sc t L ≤ sc t M :=
  fun y hy => h hy

theorem selfDual_selfDualHermitian (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (c : Aˣ)
    {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hL : L ∈ SelfDualStableLattices (a := a) (b := b) lam X (c : A)) : L ∈ SDh a b lam X (c : A) := by
  haveI := hF.ultra
  obtain ⟨h1, h2, h3⟩ := hL
  refine ⟨h1, h2, fun y => ?_⟩
  rw [forall_integral_form_iff_norm_le_one hF hq (fun y hy => (h2 y hy).2), ← LatticeVolumeRatio.mem_perp (LatticeVolumeRatio.good_unitaryPairing hF hq hnd c), h3]

variable [FiniteDimensional F A] [IsReduced A]

theorem fin_orb (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0)
    (hR : Lat (F := F) (MonogenicOrder (F := F) X)) (c : Aˣ) :
    {o : Quotient (torusOrbitSetoid a b A) | Quotient.out o ∈ SelfDualStableLattices (a := a) (b := b) lam X (c : A)}.Finite := by
  haveI := hF.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hF hq
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF
  have hD := lat_dbl (a := a) (b := b) hF hR
  obtain ⟨k, hk⟩ := bdd hF hD hO.1
  have hI := fin_cl (X := X) (lam := lam) hF hq hnd hR c
  set I := ((fun u : (QuadraticBaseChange₂ a b A)ˣ => (u : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A)) ''
      {u | ∃ L ∈ SDh a b lam X (c : A), IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * L = sc u (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))}) with hIdef
  let W : Set (Submodule (oF F) (QuadraticBaseChange₂ a b A)) := ⋃ κ ∈ I,
    {L | sc (pu hF (QuadraticBaseChange₂ a b A) k * unitClassRepresentative κ) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) ≤ L ∧ L ≤ sc (unitClassRepresentative κ) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))}
  have hW : W.Finite := hI.biUnion fun κ _ => fin_between hF (lat_sc hF _ hO) (lat_sc hF _ hO)
  refine (hW.image (Quotient.mk (torusOrbitSetoid a b A))).subset ?_
  intro o ho
  have hL := selfDual_selfDualHermitian hF hq hnd c ho
  set L := Quotient.out o with hLd
  obtain ⟨u, hu⟩ := fractionalIdeal_principal₂ hF hL.1
  let κ : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A := (u : (QuadraticBaseChange₂ a b A)ˣ ⧸ TorusTimesIntegralUnits F a b A)
  have hκ : κ ∈ I := ⟨u, ⟨L, hL, hu⟩, rfl⟩
  have hm : (unitClassRepresentative κ)⁻¹ * u ∈ TorusTimesIntegralUnits F a b A := QuotientGroup.eq.1 (mk_unitClassRepresentative κ)
  obtain ⟨t, ht, ε, hε, ex⟩ := Subgroup.mem_sup.1 hm
  have hLI : L ≤ sc u (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
    rw [← hu]; exact sat_le L
  have hkey : ∀ w ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) * L, ϖ ^ k • w ∈ L := by
    intro w hw
    refine Submodule.mul_induction_on hw (fun s hs m hm => ?_) (fun x y hx hy => ?_)
    · rw [← smul_mul_assoc]; exact mul_dbl hL.2.1 (hk s hs) hm
    · rw [smul_add]; exact L.add_mem hx hy
  have hIL : sc (pu hF (QuadraticBaseChange₂ a b A) k * u) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) ≤ L := by
    intro y hy
    rw [sc_mul] at hy
    rw [mem_sc, inv_pu_mul_eq_inv_pow_smul, ← hu] at hy
    have := hkey _ hy
    rwa [smul_inv_smul₀ (pow_ne_zero _ hF.ne)] at this
  have eu : t⁻¹ * u = unitClassRepresentative κ * ε := by
    rw [inv_mul_eq_iff_eq_mul, mul_left_comm, ex, mul_inv_cancel_left]
  have hOε : sc ε (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) = IntegralClosureLattice F (QuadraticBaseChange₂ a b A) := sc_OS_eq_iff_mem_OAu.2 hε
  have e1 : sc t⁻¹ (sc u (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) = sc (unitClassRepresentative κ) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
    rw [← sc_mul, eu, sc_mul, hOε]
  have e2 : sc t⁻¹ (sc (pu hF (QuadraticBaseChange₂ a b A) k * u) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) =
      sc (pu hF (QuadraticBaseChange₂ a b A) k * unitClassRepresentative κ) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
    rw [← sc_mul, mul_left_comm, eu, ← mul_assoc, sc_mul _ ε, hOε]
  refine ⟨sc t⁻¹ L, Set.mem_biUnion hκ ⟨?_, ?_⟩, ?_⟩
  · rw [← e2]; exact sc_mono _ hIL
  · rw [← e1]; exact sc_mono _ hLI
  · rw [← Quotient.out_eq o]
    refine Quotient.sound (s := torusOrbitSetoid a b A) ?_
    refine (torusOrbitSetoid a b A).iseqv.symm ?_
    exact ⟨t⁻¹, Subgroup.inv_mem _ ht, (unitSmulLattice_eq_scale t⁻¹ L).symm⟩

theorem fin_H (hF : LF F q ϖ) : Finite (Aˣ ⧸ QuadraticNormSubgroup a b A) := by
  obtain ⟨H, hH⟩ := H_part (a := a) (b := b) (A := A) hF
  refine Finite.of_surjective (fun u : H => ((u : Aˣ) : Aˣ ⧸ QuadraticNormSubgroup a b A)) fun x => ?_
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u, ⟨hu, w, hw⟩, -⟩ := hH c
  refine ⟨⟨u, hu⟩, QuotientGroup.eq.2 ?_⟩
  refine ⟨w, Units.ext ?_⟩
  simp [hw]
end gen

theorem red_of {F : Type} [Field F] {A : Type} [CommRing A] [Algebra F A] {X : A} {P : F[X]} (hs : P.Separable)
    (hr : aeval X P = 0) (hadj : Algebra.adjoin F {X} = ⊤) : IsReduced A := by
  refine ⟨fun y ⟨k, hk⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero] at hk
    have : Subsingleton A := subsingleton_of_zero_eq_one hk.symm
    exact Subsingleton.elim _ _
  have hy : y ∈ Algebra.adjoin F {X} := by rw [hadj]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨f, rfl⟩ := hy
  have hsq : Squarefree (minpoly F X) := (hs.of_dvd (minpoly.dvd F X hr)).squarefree
  have h1 : minpoly F X ∣ f ^ k := minpoly.dvd F X (by simpa using hk)
  have h2 := (hsq.dvd_pow_iff_dvd hk0.ne').1 h1
  obtain ⟨g, rfl⟩ := h2
  simp

end ScaledLatticeFiniteness
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices UnitaryTraceFormula.IntegralClosureIndex
open ScaledLatticeFiniteness ClassLatticeCorrespondence

theorem cFin_of (hEx : CEx) (hD : FrameLatticeSelfDual) (hB : SelfDualLatticeHasFrame) : FiniteFrameClasses := by
  intro K _ _ q ϖ F a b ω A _ _ X l N P hc
  obtain ⟨hϖ, hL, -⟩ := hc.fix.2
  have := hL.ultra
  have hq : IsUnramifiedQuadratic F a b := hc.gen.1
  haveI : FiniteDimensional F A := hc.fin
  haveI : IsReduced A := red_of hc.sep hc.root hc.adj
  have hint : IsIntegral (oF F) X := int_root hc.mon hc.int X hc.root
  have hR : Lat (F := F) (MonogenicOrder (F := F) X) := isLattice_monogenicOrder hL hc.adj hint
  obtain ⟨e, -⟩ := corr hEx hD hB hc
  haveI := fin_H (a := a) (b := b) (A := A) hL
  haveI : ∀ c : Aˣ ⧸ QuadraticNormSubgroup a b A, Finite {o : Quotient (torusOrbitSetoid a b A) // Quotient.out o ∈ SelfDualStableLattices (a := a) (b := b) l X (oH c : A)} :=
    fun c => (fin_orb hL hq hc.nd hR (oH c)).to_subtype
  haveI : Finite (HermitianClassesWithCharpoly N (P.map F.subtype)) := Finite.of_equiv _ e.symm
  exact Set.toFinite _

end UnitaryTraceFormula.HermitianWeightedCorrespondence

end
end
