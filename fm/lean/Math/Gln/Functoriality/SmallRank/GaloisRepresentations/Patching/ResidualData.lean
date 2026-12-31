import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PatchingTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.SmallExtensions
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
section

open scoped Matrix
open Module

namespace RankTwoModularityLifting
variable {k : Type} [Field k] {a : ℕ}

def matrixSymmetrization (k : Type) [Field k] (a : ℕ) : Matrix (Fin a) (Fin a) k →ₗ[k] Matrix (Fin a) (Fin a) k where
  toFun Y := Y + Yᵀ
  map_add' X Y := by rw [Matrix.transpose_add]; abel
  map_smul' c X := by rw [Matrix.transpose_smul, smul_add]; rfl

lemma le_finrank_range_matrixSymmetrization : a * (a - 1) / 2 ≤ finrank k (LinearMap.range (matrixSymmetrization k a)) := by
  let φ := (PolarisedDeformation.df3.strictUpperEntries k a).domRestrict (LinearMap.range (matrixSymmetrization k a))
  have surj : Function.Surjective φ := by
    intro v
    let Y : Matrix (Fin a) (Fin a) k :=
      Matrix.of fun i j => if h : i.val < j.val then v ⟨j, ⟨i.val, h⟩⟩ else 0
    refine ⟨⟨matrixSymmetrization k a Y, Y, rfl⟩, funext fun p => ?_⟩
    obtain ⟨j, i⟩ := p
    have h0 := i.isLt
    have h1 : ¬ (j.val < i.val) := by omega
    show Y _ j + Y j _ = v ⟨j, i⟩
    simp only [Y, Matrix.of_apply]
    rw [dif_pos h0, dif_neg h1, add_zero]
  have e := LinearMap.finrank_le_finrank_of_surjective surj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at e
  simp only [Fintype.card_fin] at e
  rwa [Fin.sum_univ_eq_sum_range (fun i => i) a, Finset.sum_range_id] at e

lemma symm_or (ha : 0 < a) (A : GL (Fin a) k)
    (h : ∀ X, A.val * (A.val * Xᵀ * A⁻¹.val)ᵀ * A⁻¹.val = X) :
    A.valᵀ = A.val ∨ A.valᵀ = -A.val := by
  have h1 : A.val * A⁻¹.val = 1 := A.mul_inv
  have h2 : A⁻¹.val * A.val = 1 := A.inv_mul
  set M := A.val * (A⁻¹.val)ᵀ with hM
  have hNM : (A.valᵀ * A⁻¹.val) * M = 1 := by
    rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹.val, h2, Matrix.one_mul,
      ← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have hc : ∀ X, M * X = X * M := fun X => by
    have e := h X
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at e
    calc M * X = M * X * ((A.valᵀ * A⁻¹.val) * M) := by rw [hNM, Matrix.mul_one]
      _ = (A.val * ((A⁻¹.val)ᵀ * (X * A.valᵀ)) * A⁻¹.val) * M := by
          simp only [hM, Matrix.mul_assoc]
      _ = X * M := by rw [e]
  obtain ⟨c, hcM⟩ := Matrix.mem_range_scalar_of_commute_single (M := M) fun i j _ => (hc _).symm
  have hA : A.val = c • A.valᵀ := by
    calc A.val = M * A.valᵀ := by
          rw [hM, Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one]
      _ = c • A.valᵀ := by rw [← hcM, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have hAt : A.valᵀ = c • A.val := by
    conv_lhs => rw [hA]
    rw [Matrix.transpose_smul, Matrix.transpose_transpose]
  have hd : A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  have hne : A.val ≠ 0 := fun h0 => by
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    exact hd (by rw [h0, Matrix.det_zero])
  have hc2 : c * c = 1 := by
    have : (c * c - 1) • A.val = 0 := by
      rw [sub_smul, one_smul, mul_smul, ← hAt, ← hA, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hne
  rcases mul_self_eq_one_iff.1 hc2 with rfl | rfl
  · left; rw [hAt, one_smul]
  · right; rw [hAt, neg_one_smul]

lemma le_finrank_range_id_add_neg_transpose_conj (A : GL (Fin a) k) (hA : A.valᵀ = -A.val)
    (f : Matrix (Fin a) (Fin a) k →ₗ[k] Matrix (Fin a) (Fin a) k)
    (hf : ∀ X, f X = -(A.val * Xᵀ * A⁻¹.val)) :
    a * (a - 1) / 2 ≤ finrank k (LinearMap.range (LinearMap.id + f)) := by
  have e : LinearMap.id + f =
      ((PolarisedDeformation.df3.rmul A).symm : _ →ₗ[k] _) ∘ₗ matrixSymmetrization k a ∘ₗ (PolarisedDeformation.df3.rmul A : _ →ₗ[k] _) := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.add_apply, LinearMap.id_apply, hf, LinearMap.comp_apply]
    show X + -(A.val * Xᵀ * A⁻¹.val) = (X * A.val + (X * A.val)ᵀ) * A⁻¹.val
    rw [Matrix.transpose_mul, hA, Matrix.add_mul, Matrix.mul_assoc X, A.mul_inv, Matrix.mul_one,
      Matrix.neg_mul, Matrix.neg_mul]
  rw [e, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearEquiv.finrank_map_eq]
  exact le_finrank_range_matrixSymmetrization

lemma rk_ge {k : Type} [Field k] {a : ℕ} (h2 : (2 : k) ≠ 0) (A : GL (Fin a) k)
    (h : ∀ X, A.val * (A.val * Xᵀ * A⁻¹.val)ᵀ * A⁻¹.val = X)
    (f : Matrix (Fin a) (Fin a) k →ₗ[k] Matrix (Fin a) (Fin a) k)
    (hf : ∀ X, f X = -(A.val * Xᵀ * A⁻¹.val)) :
    a * (a - 1) / 2 ≤ Module.finrank k (LinearMap.range (LinearMap.id + f)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases symm_or ha A h with hA | hA
  · exact (PolarisedDeformation.df3.rk_out A hA f hf).ge
  · exact le_finrank_range_id_add_neg_transpose_conj A hA f hf

end RankTwoModularityLifting
end
section

namespace RankTwoModularityLifting
section
open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Module
namespace LI
open _root_.PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {a : ℕ}
structure Res (F L : Fld) (T : Finset (Ideal Zb)) (E : Cf l) (ρb : Rep a (kl l)) : Prop where
  cm : CM F L
  pos : 0 < a
  two : l ≠ 2
  fd : FiniteDimensional ℚ_[l] E
  reps : GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P
  split : ∀ P ∈ T, loc F P ≤ Gal L
  ovr : Over E (Gal L) ρb
  pol : Pol F L (fun g => rs E (integralCyclotomicChar E g)) ρb
  unr : UnrOut F L T (Fin.elim0 : Fin 0 → Ideal Zb) ρb
  irr : Irr (Gal L ⊓ Gal (cyc l)) ρb
namespace D
def Univ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (q N : ℕ) (Q : TaylorWilesData₂ E q), Res F L T E ρb → Q.Ok F L T ρb N →
  (∃ R r, IsUnivG F L T ρb Q R r) ∧ ∀ R r, IsUnivG F L T ρb Q R r → ∀ (x : R.R) (n : ℕ),
    ∃ b ∈ Algebra.adjoin (OE E) {t : R.R | ∃ g ∈ Gal L, t = (r g).val.trace},
      x - b ∈ maximalIdeal R.R ^ n
def Pts : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (q N : ℕ) (Q : TaylorWilesData₂ E q) (σ : Rep a (Ol l)) (τ : Fin q → G) (c : Fin q → Ql l),
  Res F L T E ρb → Q.Ok F L T ρb N → GPt F L T ρb Q.P σ → (∀ i, τ i ∈ Ine (Q.P i) ⊓ Gal L) →
  (∀ i, IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) σ (τ i) (c i)) →
  ∃ (A : CompleteNoetherianLocalAlgebra E) (y : Pt A) (r : Rep a A.R), Function.Injective y ∧ PolarisedTaylorWilesLift F L T ρb Q A r ∧
    IsPt (Gal L) r (y : A.R →+* Ql l) σ ∧
    ∀ i e ψ, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ → y (ψ (τ i)) = c i
def TWb : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (q N : ℕ) (Q : TaylorWilesData₂ E q) (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R),
  Res F L T E ρb → Q.Ok F L T ρb N →
  (PolarisedTaylorWilesLift F L T ρb Q A r → (∀ i e ψ, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ →
    ∀ τ ∈ Ine (Q.P i) ⊓ Gal L, ψ τ - 1 ∈ maximalIdeal A.R ∧
      ∀ (B : CompleteNoetherianLocalAlgebra E) (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) B.R) (r' : Rep a B.R) e' ψ', One B β →
        (∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) →
        IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) B r' e' ψ' → f (ψ τ) = ψ' τ) ∧
    (∀ (B : CompleteNoetherianLocalAlgebra E) (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) B.R) (r' : Rep a B.R), One B β →
      (∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) → PolarisedTaylorWilesLift F L T ρb Q B r') ∧
    ∀ y : Pt A, ∃ σ, IsPt (Gal L) r (y : A.R →+* Ql l) σ ∧ GPt F L T ρb Q.P σ) ∧
  (PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r → PolarisedTaylorWilesLift F L T ρb Q A r ∧
    ∀ i, ∃ e, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e 1)
def Frm : Prop := ∀ (a : ℕ) (T : Finset (Ideal Zb)) (h₀ : ℕ), 0 < a → h₀ + 1 = a ^ 2 * T.card →
  ∃ Γ : T → Fin a → Fin a → Option (Fin h₀),
  ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (ρb : Rep a (kl l)) (q N : ℕ) (Q : TaylorWilesData₂ E q) R r
    (C : CompleteNoetherianLocalAlgebra E) (j : R.R →ₐ[OE E] C.R) (X : Fin h₀ → C.R), Res F L T E ρb → Q.Ok F L T ρb N →
    IsUnivG F L T ρb Q R r → IsCop (fun _ : Unit => R) h₀ C (fun _ => j) X →
    ∃ γ : T → GL (Fin a) C.R, (∀ P i i', ((γ P).val - 1) i i' = ((Γ P i i').map X).getD 0) ∧
      IsFrm F L T ρb Q C (push (j : R.R →+* C.R) r) γ
def AdEx : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)), Res F L T E ρb → Nonempty (Ad E F L ρb) ∧ ∀ D : Ad E F L ρb,
    GreenbergWilesCohomology.Setup l F D.k _ _ D.ad D.ad' D.B T ∧
    (∀ c ∈ Gal F, GreenbergWilesCohomology.Conj c → a * (a - 1) / 2 ≤ GreenbergWilesCohomology.rk D.ad c) ∧
    (l = 2 → ∃ τ : Matrix (Fin a) (Fin a) D.k →ₗ[D.k] D.k, (∀ g ∈ Gal F, ∀ m, τ (D.ad g m) = τ m) ∧
      ∃ c ∈ Gal F, GreenbergWilesCohomology.Conj c ∧ ∃ m, m + D.ad c m = 0 ∧ τ m ≠ 0) ∧
    ∀ (q N : ℕ) (Q : TaylorWilesData₂ E q) e, Q.Ok F L T ρb N → D.Prj Q e →
      GreenbergWilesCohomology.Reps F Q.set ∧ Q.set.card = q ∧ (∀ P ∈ Q.set, GreenbergWilesCohomology.Out F T P ∧ loc F P ≤ Gal (cyc (l ^ 2)) ∧
        ∀ g ∈ loc F P, D.ad g (e P) = e P ∧ ∃ n : ℕ, ¬ l ∣ n ∧ D.ad g ^ n = 1)
def TaylorWilesDataExist₃ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (D : Ad E F L ρb) (q N : ℕ), Res F L T E ρb → IsAdequateWithEigenvalues L E ρb →
  Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0)) →
  finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0)) ≤ q →
  ∃ (Q : TaylorWilesData₂ E q) (e : Ideal Zb → Matrix (Fin a) (Fin a) D.k), Q.Ok F L T ρb N ∧ D.Prj Q e ∧
    finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T Q.set fun P => D.B (e P))) ≤
      a ^ 2 + if l = 2 then 1 else 0
def Gen : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (D : Ad E F L ρb) (q N g : ℕ) (Q : TaylorWilesData₂ E q) e (Rv : T → CompleteNoetherianLocalAlgebra E) ρv C r γ f,
  Res F L T E ρb → Q.Ok F L T ρb N → D.Prj Q e → AreUniversalLocalLifts L ρb Rv ρv → IsFrm F L T ρb Q C r γ →
  Cls L ρv r γ f → Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) →
  finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) ≤ g + a ^ 2 + 1 →
  ∃ x : Fin g → C.R, (∀ i, x i ∈ maximalIdeal C.R) ∧
    maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C
end D
def GaloisPatchingTheorem₂ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (κ : Type) [Finite κ] (S : κ → Ideal Zb → Rep a (Ol l) → Prop) (d : ℕ)
  (M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)) (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep a (Rv P).R)
  (J : κ → ∀ P, Ideal (Rv P).R), Res F L T E ρb → IsAdequateWithEigenvalues L E ρb → Sys F L T ρb S M₀ →
  AreUniversalLocalLifts L ρb Rv ρv → (∀ k (P : T), Cuts (loc L P.1) ρb (Rv P) (ρv P) (S k P.1) (J k P)) →
  ∃ (g h : ℕ) (R : CompleteNoetherianLocalAlgebra E) (f : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R)
    (φ : PS E h →ₐ[OE E] R.R) (ψ : κ → R.R →+* Matrix (Fin d) (Fin d) (PS E h)),
    IsCop Rv g R f x ∧ g + (a ^ 2 * T.card + finrank ℚ F * (a * (a - 1) / 2)) ≤ h ∧
    (∀ k, Mod R h d φ (ψ k) ∧ loI f (J k) ≤ RingHom.ker (ψ k)) ∧
    (∀ k k' r i j, ψ k r i j - ψ k' r i j ∈ maximalIdealExtension E (PS E h)) ∧
    (∀ σ, GPt F L T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → ∃ y : Pt R,
      (∀ P : T, IsPt (loc L P.1) (ρv P) (y.comp (f P) : (Rv P).R →+* Ql l) σ) ∧
      ∀ k, y ∈ V R (RingHom.ker (ψ k)) ↔ ∃ z, Iso (Gal L) (gen σ) (gen ((M₀ k).r z))) ∧
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r →
      ∃ (z : R.R →ₐ[OE E] A.R) (γ : T → GL (Fin a) A.R), (∀ P, One A (γ P)) ∧
        Cls L ρv r γ (fun P => z.comp (f P)) ∧ (∀ i, z (φ (MvPowerSeries.X i)) = 0) ∧
        ∀ g ∈ Gal L, ∀ i, (r g).val.charpoly.coeff i ∈ z.range
end LI
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
namespace T
def TaylorWilesSystemsExist₃ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type) [Finite κ]
  (τ : κ → Γ → Matrix ι ι (OE E)) (𝒜 : ∀ k, Aut D Δ E (τ k)) (S : κ → Ideal Zb → Rep a (Ol l) → Prop),
  LI.Res F L T E ρb → (∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range) →
  2 ^ a < Nat.card (rs E).range →
  (∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)) →
  (∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel₂ Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ) →
  (∃ k x, (𝒜 k).OccursAtLevel₂ ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)) →
  ∃ (d : ℕ) (M₀ : κ → PolarisedDeformation.HeckeModule E (Gal L) a (Fin d → OE E)), PolarisedDeformation.Sys F L T ρb S M₀ ∧
    ∀ k, (∀ z, ∃ x, (𝒜 k).OccursAtLevel₂ ∅ 0 1 x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))) ∧
      ∀ x, (𝒜 k).OccursAtLevel₂ ∅ 0 1 x → HasSameResidualTraces L ρb ((𝒜 k).r x) →
        ∃ z, AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))
end T
end LR
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.PolarisedDeformation.ca1 _root_.PolarisedDeformation.ca2 Matrix.GeneralLinearGroup
namespace LI.th1
open _root_.PolarisedDeformation _root_.PolarisedDeformation.th1
export _root_.PolarisedDeformation.th1 (IsTopologicallyGeneratedBy conjRep_conjRep₃ conjRep_one₃)
export _root_.PolarisedDeformation (One Pt TaylorWilesData₂)
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {A B : CompleteNoetherianLocalAlgebra E}
variable {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ} {Q : TaylorWilesData₂ E q}
theorem globalLift_cj (hW : D.TWb) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {r γ}
    (hr : PolarisedTaylorWilesLift F L T ρb Q A r) (hγ : One A γ) : PolarisedTaylorWilesLift F L T ρb Q A (cj γ r) :=
  ((hW l a E F L T ρb q N Q A r h hQ).1 hr).2.1 A (AlgHom.id _ _) γ⁻¹ _ (CongruentToOne.inv hγ) fun g _ => by
    rw [conjRep_conjRep₃, inv_mul_cancel, conjRep_one₃]; rfl
theorem isUniversal_conj (hW : D.TWb) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {r γ}
    (hr : IsUnivG F L T ρb Q A r) (hγ : One A γ) : IsUnivG F L T ρb Q A (cj γ r) := by
  refine ⟨globalLift_cj hW h hQ hr.1 hγ, fun B σ hσ => (existsUnique_congr fun f => ?_).1 (hr.2 B σ hσ)⟩
  refine ⟨fun ⟨β, h1, h2⟩ => ⟨_, CongruentToOne.mul (CongruentToOne.map hγ f) h1, fun g hg => ?_⟩,
    fun ⟨β, h1, h2⟩ => ⟨_, CongruentToOne.mul (CongruentToOne.inv (CongruentToOne.map hγ f)) h1, fun g hg => ?_⟩⟩
  · rw [push_conjRep, conjRep_congr _ (h2 g hg), conjRep_conjRep₃]
  · rw [← conjRep_conjRep₃, ← conjRep_congr _ ((push_conjRep _ _ _ _).symm.trans (h2 g hg)), conjRep_conjRep₃, inv_mul_cancel, conjRep_one₃]
theorem pts_ex (hW : D.TWb) (hP : D.Pts) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {r}
    (hr : IsUnivG F L T ρb Q A r) {σ} {τ : Fin q → G} {c : Fin q → Ql l} (hσ : GPt F L T ρb Q.P σ)
    (hτ : ∀ i, τ i ∈ Ine (Q.P i) ⊓ Gal L)
    (hc : ∀ i, IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) σ (τ i) (c i)) :
    ∃ y : Pt A, (∃ β, IsPt (Gal L) r (y : A.R →+* Ql l) (cj β σ)) ∧
      ∀ i e ψ, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ → y (ψ (τ i)) = c i := by
  obtain ⟨B, y, s, -, h1, h2, h3⟩ := hP l a E F L T ρb q N Q σ τ c h hQ hσ hτ hc
  obtain ⟨f, ⟨β, h4, h5⟩, -⟩ := hr.2 B s h1
  refine ⟨y.comp f, ⟨_, isPt_comp_conj (f : A.R →+* B.R) y h5 h2⟩, fun i e ψ hψ => ?_⟩
  obtain ⟨e', ψ', h6⟩ := h1.tw i
  exact (congrArg y ((((hW l a E F L T ρb q N Q A r h hQ).1 hr.1).1 i e ψ hψ _ (hτ i)).2
    B f β s e' ψ' h4 h5 h6)).trans (h3 i e' ψ' h6)
theorem cls_ex (hW : D.TWb) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv}
    (hv : AreUniversalLocalLifts L ρb Rv ρv) {r γ} (hr : IsFrm F L T ρb Q A r γ) : ∃ f, Cls L ρv r γ f := by
  choose f hf using fun P : T => ((hv P).2 A (cj (γ P) r) (by
    have := (globalLift_cj hW h hQ hr.1 (hr.2.1 P)).lift
    exact ⟨fun x hx y hy => this.hom x hx.2 y hy.2, fun n => (this.cont n).imp fun U hU =>
      ⟨hU.1, fun g hg hg' => hU.2 g hg hg'.2⟩, fun g hg => this.red g hg.2⟩)).exists
  exact ⟨f, hf⟩
theorem univ_pair (hW : D.TWb) (hU : D.Univ) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {r₀}
    (hr : IsUnivG F L T ρb (TaylorWilesData₂.nil E) B r₀) : ∃ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R) (p : A.R →ₐ[OE E] B.R),
      IsUnivG F L T ρb Q A r ∧ Function.Surjective p ∧
      (∀ g ∈ Gal L, push (p : A.R →+* B.R) r g = r₀ g) ∧ ∀ i e ψ,
        IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ → ∀ τ ∈ Ine (Q.P i) ⊓ Gal L,
          ψ τ - 1 ∈ maximalIdeal A.R ∧ p (ψ τ) = 1 := by
  obtain ⟨A, r, h1⟩ := (hU l a E F L T ρb q N Q h hQ).1
  obtain ⟨h0, h0'⟩ := (hW l a E F L T ρb q N Q B r₀ h hQ).2 hr.1
  obtain ⟨p, ⟨β, h2, h3⟩, -⟩ := h1.2 B r₀ h0
  have hp : Function.Surjective p :=
    IsTopologicallyGeneratedBy.surj ((hU l a E F L T ρb 0 0 _ h taylorWiles_nil_ok).2 B r₀ hr) p (by
      rintro _ ⟨g, hg, rfl⟩
      have h1 := congrArg (fun u => u.val.trace) (h3 g hg)
      simp only [cj, Units.val_mul, Matrix.trace_units_conj] at h1
      exact ⟨_, (AddMonoidHom.map_trace p _).trans h1⟩)
  obtain ⟨γ, h4, h5⟩ := one_lift p hp (CongruentToOne.inv h2)
  have h6 := isUniversal_conj hW h hQ h1 h4
  have h7 : ∀ g ∈ Gal L, push (p : A.R →+* B.R) (cj γ r) g = r₀ g := fun g hg => by
    rw [push_conjRep, conjRep_congr _ (h3 g hg), conjRep_conjRep₃, h5, inv_mul_cancel, conjRep_one₃]
  refine ⟨A, _, p, h6, hp, h7, fun i e ψ hψ τ hτ => ?_⟩
  obtain ⟨e', he⟩ := h0' i
  have := ((hW l a E F L T ρb q N Q A _ h hQ).1 h6.1).1 i e ψ hψ τ hτ
  exact ⟨this.1, this.2 B p 1 r₀ e' 1 one_one (by rwa [conjRep_one₃]) he⟩
end LI.th1
end
section
open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.PolarisedDeformation.ca1 _root_.PolarisedDeformation.ca2 MvPowerSeries Module
namespace LI.th1
open _root_.PolarisedDeformation _root_.PolarisedDeformation.th1
export _root_.PolarisedDeformation (Ad Pt TaylorWilesData₂ aug diamondGenerator)
export _root_.PolarisedDeformation.th1 (IsTopologicallyGeneratedBy Lev constPowerSeriesAlgHom)
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {T : Finset (Ideal Zb)} {κ : Type} {d h₀ q g N : ℕ}
theorem lev_ex (hW : D.TWb) (hU : D.Univ) (hP : D.Pts) (hG : D.Gen) {F L : Fld} {ρb : Rep a (kl l)}
    {S : κ → Ideal Zb → Rep a (Ol l) → Prop} {M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)}
    {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep a (Rv P).R} {J : κ → ∀ P, Ideal (Rv P).R}
    (h : Res F L T E ρb) (hv : AreUniversalLocalLifts L ρb Rv ρv)
    (hJ : ∀ k (P : T), Cuts (loc L P.1) ρb (Rv P) (ρv P) (S k P.1) (J k P))
    {Q : TaylorWilesData₂ E q} (hQ : Q.Ok F L T ρb N) (D : Ad E F L ρb) {e} (he : D.Prj Q e)
    (z1 : Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)))
    (z2 : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) ≤ g + a ^ 2 + 1)
    {Γ : T → Fin a → Fin a → Option (Fin h₀)}
    (hΓ : ∀ A r, IsUnivG F L T ρb Q A r → ∃ γ, Pat Γ A γ ∧
      IsFrm F L T ρb Q (psC A h₀) (push (constPowerSeriesAlgHom A h₀ : A.R →+* (psC A h₀).R) r) γ)
    {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ γ₀ f₀} {y₀ : ∀ k, (M₀ k).X → Pt R₀}
    {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)} (h0 : IsUnivG F L T ρb (TaylorWilesData₂.nil E) R₀ r₀) (h1 : Pat Γ R₀ γ₀)
    (h2 : Cls L ρv (push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀) γ₀ f₀)
    (h3 : ∀ k, MatrixHeckeAction (M₀ k) R₀ r₀ (y₀ k) (Ψ₀ k))
    (M : κ → HeckeModule E (Gal L) a (Fin d → DiamondGroupRing E q N)) (τ : Fin q → G)
    (m1 : ∀ i, τ i ∈ Ine (Q.P i) ⊓ Gal L)
    (m2 : ∀ k x, GPt F L T ρb Q.P ((M k).r x) ∧ (∀ P ∈ T, S k P ((M k).r x)) ∧ ∀ i, ∃ c,
        IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) ((M k).r x) (τ i) c ∧
        ∀ w ∈ (M k).W x, (diamondGenerator E q N d i).baseChange (Ql l) w = c • w)
    (m3 : ∀ k, ∀ g ∈ Gal L, ∀ m, (fun j => aug E q N ((M k).t g m j)) =
        (M₀ k).t g fun j => aug E q N (m j))
    (m4 : ∀ k k', ∀ g ∈ Gal L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ maximalIdealExtension E (DiamondGroupRing E q N)) :
    ∃ A p Ψ δ f x, Lev (N := N) (q := q) (g := g) J R₀ f₀ Ψ₀ A p Ψ δ f x := by
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨A, r, p, a1, a2, a3, a4⟩ := univ_pair hW hU h hQ h0
  have dn : IsTopologicallyGeneratedBy A _ := (hU l a E F L T ρb q N Q h hQ).2 A r a1
  choose ε ψ hψ using a1.1.tw
  choose c c1 c2 using fun k x => (m2 k x).2.2
  choose y y1 y2 using fun k x => pts_ex hW hP h hQ a1 (m2 k x).1 m1 (c1 k x)
  choose Ψ b1 b2 using fun k => heckeM h.fd (M k) A r (y k) dn (y1 k) (gn E q N) (fun i => ψ i (τ i))
    gr_top fun i x w hw => (c2 k x i w hw).trans (by rw [y2 k x i _ _ (hψ i)])
  obtain ⟨γ, g1, g2⟩ := hΓ A r a1
  obtain ⟨f, hf⟩ := cls_ex hW h hQ hv g2
  obtain ⟨x, x1, x2⟩ := hG l a E F L T ρb D q N g Q e Rv ρv _ _ γ f h hQ he hv g2 hf z1 z2
  refine ⟨A, p, Ψ, _, f, x, a2, b2, fun i => (a4 i _ _ (hψ i) _ (m1 i)).1,
    fun i => (a4 i _ _ (hψ i) _ (m1 i)).2, fun D _ _ μ k b => ?_, fun D _ _ ν hν k k' b => ?_,
    fun P => ?_, x1, x2, fun k P b hb => kill_J h.fd (b1 k) (hJ k P)
      (fun x => ⟨(m2 k x).2.1 P P.2, (m2 k x).1.lift⟩) (f P) (hf P) hb⟩
  · refine dn.ext (D := Matrix (Fin d) (Fin d) D)
      (α := (μ.comp (aug E q N : DiamondGroupRing E q N →+* OE E)).mapMatrix.comp (Ψ k).toRingHom)
      (β := (μ.mapMatrix.comp (Ψ₀ k).toRingHom).comp p.toRingHom) (fun o => ?_) ?_ b
    · ext i j
      by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e, aug]
    · rintro _ ⟨s, hs, rfl⟩
      ext i j
      have e : p (r s).val.trace = (r₀ s).val.trace := by
        rw [← a3 s hs]; exact AddMonoidHom.map_trace p _
      change μ (aug E q N (Ψ k _ i j)) = μ (Ψ₀ k (p _) i j)
      rw [e, (b1 k).ent hs, (h3 k).ent hs, congrFun (m3 k s hs _) i]
      refine congrArg (fun v => μ ((M₀ k).t s v i)) (funext fun j' => ?_)
      by_cases e : j' = j <;> simp [e]
  · refine dn.ext (D := Matrix (Fin d) (Fin d) D) (α := ν.mapMatrix.comp (Ψ k).toRingHom)
      (β := ν.mapMatrix.comp (Ψ k').toRingHom) (fun o => by simp) ?_ b
    rintro _ ⟨s, hs, rfl⟩
    ext i j
    change ν (Ψ k _ i j) = ν (Ψ k' _ i j)
    rw [(b1 k).ent hs, (b1 k').ent hs, ← sub_eq_zero, ← map_sub]
    exact hν (m4 k k' s hs _ i)
  · have hl : IsLift E (AutomorphyLiftingStatement.loc L P.1) ρb (maximalIdeal (psC R₀ h₀).R)
        (push (f₀ P : (Rv P).R →+* (psC R₀ h₀).R) (ρv P)) :=
      lift_push (hv P).1 (f₀ P) fun _ => map_max _
    refine ((hv P).2 _ _ hl).unique (fun s hs => ?_) fun _ _ => rfl
    have e1 : Matrix.GeneralLinearGroup.map (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R) (γ P) = γ₀ P := by
      refine Units.ext (sub_left_injective (b := 1) ?_)
      ext i j : 1
      have := congrArg (mp h₀ p) (g1 P i j)
      rw [Matrix.sub_apply, map_sub] at this
      refine .trans ?_ (this.trans (.trans ?_ (h1 P i j).symm))
      · by_cases e : i = j <;> simp [e, Matrix.one_apply]
      · rcases Γ P i j with _ | k
        · exact map_zero _
        · exact mp_X _ _ _
    have e2 : push (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R) (push (constPowerSeriesAlgHom A h₀ : A.R →+* (psC A h₀).R) r) s =
        push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀ s := by
      ext i j : 2
      exact (mp_C _ _ _).trans (congrArg (fun u => constPowerSeriesAlgHom R₀ h₀ (u.val i j)) (a3 s hs.2))
    rw [h2 P s hs, ← e1, ← conjRep_congr _ e2, ← push_conjRep]
    exact congrArg (Matrix.GeneralLinearGroup.map (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R)) (hf P s hs)
end LI.th1
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.PolarisedDeformation.ca1 _root_.PolarisedDeformation.ca2 MvPowerSeries Module
namespace LI.th1
open _root_.PolarisedDeformation _root_.PolarisedDeformation.th1
export _root_.PolarisedDeformation.th1 (IsTopologicallyGeneratedBy conjRep_conjRep₃ conjRep_one₃ charpoly_conj_generalLinear₂ constPowerSeriesAlgHom toO)
export _root_.PolarisedDeformation (One Pt TaylorWilesData₂ V)
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {T : Finset (Ideal Zb)} {κ : Type} {d h₀ q : ℕ}
section
variable {ρS : PS E (q + h₀) →ₐ[OE E] PS E h₀} {ιS : PS E h₀ →ₐ[OE E] PS E (q + h₀)} {R₀ : CompleteNoetherianLocalAlgebra E}
  (Ψ₀ : R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E))
end
theorem out (fd : FiniteDimensional ℚ_[l] E) (hP : D.Pts) {F L : Fld} {ρb : Rep a (kl l)}
    {M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep a (Rv P).R}
    (h : Res F L T E ρb) {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ γ₀ f₀} (h0 : IsUnivG F L T ρb (TaylorWilesData₂.nil E) R₀ r₀)
    (dn0 : IsTopologicallyGeneratedBy R₀ {t | ∃ g ∈ Gal L, t = (r₀ g).val.trace})
    (h2 : Cls L ρv (push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀) γ₀ f₀)
    (h2' : IsFrm F L T ρb (TaylorWilesData₂.nil E) (psC R₀ h₀) (push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀) γ₀)
    {y₀ : ∀ k, (M₀ k).X → Pt R₀} {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)}
    (h3 : ∀ k, MatrixHeckeAction (M₀ k) R₀ r₀ (y₀ k) (Ψ₀ k)) {ρS : PS E (q + h₀) →ₐ[OE E] PS E h₀}
    {ιS : PS E h₀ →ₐ[OE E] PS E (q + h₀)} {θ₀ : PS E h₀ →ₐ[OE E] (psC R₀ h₀).R}
    (hρι : ∀ s, ρS (ιS s) = s) (hθ : ∀ j, θ₀ (X j) = X j) (hρ : ∀ i, ρS (X (Fin.castAdd h₀ i)) = 0)
    (hρ' : ∀ j, ρS (X (Fin.natAdd q j)) = X j) {R : CompleteNoetherianLocalAlgebra E} (fR : ∀ P, (Rv P).R →ₐ[OE E] R.R)
    (π' : R.R →ₐ[OE E] (psC R₀ h₀).R) (φ' : PS E (q + h₀) →ₐ[OE E] R.R)
    (ψ' : κ → R.R →+* Matrix (Fin d) (Fin d) (PS E (q + h₀))) (hπ : Function.Surjective π')
    (hsc : ∀ k s, ψ' k (φ' s) = Matrix.scalar (Fin d) s)
    (hcomp : ∀ k, ∃ u : GL (Fin d) (PS E (q + h₀) ⧸ RingHom.ker ρS), ∀ r,
      (ψ' k r).map (Ideal.Quotient.mk _) * u.val = u.val * quotientMatrixRingHom ρS ιS (Ψ₀ k) (π' r))
    (hloc : ∀ P, π'.comp (fR P) = f₀ P) (hπφ : ∀ s, π' (φ' s) = θ₀ (ρS s)) (hd : 0 < d) :
    (∀ σ, GPt F L T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → ∃ y : Pt R,
      (∀ P : T, IsPt (loc L P.1) (ρv P) (y.comp (fR P) : (Rv P).R →+* Ql l) σ) ∧
      ∀ k, y ∈ V R (RingHom.ker (ψ' k)) ↔ ∃ z, Iso (Gal L) (gen σ) (gen ((M₀ k).r z))) ∧
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r →
      ∃ (z : R.R →ₐ[OE E] A.R) (γ : T → GL (Fin a) A.R), (∀ P, One A (γ P)) ∧
        Cls L ρv r γ (fun P => z.comp (fR P)) ∧ (∀ i, z (φ' (X i)) = 0) ∧
        ∀ g ∈ Gal L, ∀ i, (r g).val.charpoly.coeff i ∈ z.range := by
  have hu0 : ∀ k r, ψ' k r = 0 → quotientMatrixRingHom ρS ιS (Ψ₀ k) (π' r) = 0 := fun k r hr => by
    obtain ⟨u, hu⟩ := hcomp k
    have := hu r
    rw [hr, Matrix.map_zero _ (map_zero _), zero_mul] at this
    simpa using congrArg (fun m => (u⁻¹).val * m) this.symm
  refine ⟨fun σ hσ => ?_, fun A r hr => ?_⟩
  · obtain ⟨B, yB, rB, y_injective, hB, hyB, -⟩ := hP l a E F L T ρb 0 0 (TaylorWilesData₂.nil E) σ Fin.elim0 Fin.elim0 h
      taylorWiles_nil_ok hσ (·.elim0) (·.elim0)
    obtain ⟨f, ⟨β, -, hβ2, hβ3⟩, -⟩ := h2'.2.2 B rB (fun _ => 1) hB (fun _ => one_one)
    let y := (yB.comp f).comp π'
    let χ := yB.comp (f.comp (constPowerSeriesAlgHom R₀ h₀))
    have hχ : IsPt (Gal L) r₀ (χ : R₀.R →+* Ql l) (cj (Matrix.GeneralLinearGroup.map (toO yB) β) σ) :=
      isPt_comp_conj ((f.comp (constPowerSeriesAlgHom R₀ h₀) : R₀.R →+* B.R)) yB (fun g hg => hβ2 g hg) hyB
    refine ⟨y, fun P => ?_, fun k => ⟨fun hy => ?_, fun ⟨z, X, hX⟩ => ?_⟩⟩
    · have e : y.comp (fR P) = yB.comp (f.comp (f₀ P)) := by
        rw [← hloc P]; rfl
      have := isPt_comp_conj (K := loc L P.1) ((f.comp (f₀ P) : (Rv P).R →+* B.R)) yB (β := 1) (r := ρv P)
        (fun g hg => ?_) (fun g hg => hyB g hg.2)
      · rw [map_one, conjRep_one₃] at this
        rw [e]; exact this
      have e1 := h2 P g hg
      change Matrix.GeneralLinearGroup.map (f : (psC R₀ h₀).R →+* B.R) (push (f₀ P : (Rv P).R →+* _) (ρv P) g) = _
      rw [e1, show ∀ γ s, Matrix.GeneralLinearGroup.map (f : (psC R₀ h₀).R →+* B.R) (cj γ s g) =
        push (f : (psC R₀ h₀).R →+* B.R) (cj γ s) g from fun _ _ => rfl, push_conjRep, hβ3 P, one_mul]
      refine (conjRep_congr _ (hβ2 g hg.2)).trans ?_
      rw [conjRep_conjRep₃, inv_mul_cancel, conjRep_one₃]
    · have hker : ∀ b, Ψ₀ k b = 0 → χ b = 0 := fun b hb => by
        obtain ⟨r, hr⟩ := hπ (constPowerSeriesAlgHom R₀ h₀ b)
        have S := C.supp l E R (q + h₀) d φ' (ψ' k) fd ⟨hd, hsc k⟩
        have h1 : (RingHom.ker ρS).map φ' ≤ RingHom.ker y := Ideal.map_le_iff_le_comap.2 fun s hs => by
          change yB (f (π' (φ' s))) = 0
          rw [hπφ, RingHom.mem_ker.1 hs, map_zero, map_zero, map_zero]
        have h4 : (ψ' k r).map (Ideal.Quotient.mk (RingHom.ker ρS)) = 0 := by
          obtain ⟨u, hu⟩ := hcomp k
          have := hu r
          rw [hr, quotientMatrixRingHom_C, hb, Matrix.map_zero _ (map_zero _), mul_zero] at this
          simpa using congrArg (fun m => m * (u⁻¹).val) this
        have h5 := S.2.2.1 (RingHom.ker ρS) (RingHom.ker y) (RingHom.ker_isPrime _) hy h1 r fun i j =>
          Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun h4 i) j)
        change yB (f (constPowerSeriesAlgHom R₀ h₀ b)) = 0
        rw [← hr]; exact h5
      obtain ⟨z, hz⟩ := (h3 k).chr χ hker
      obtain ⟨βz, hβz⟩ := (h3 k).pt z
      rw [← hz] at hβz
      refine ⟨z, (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) βz)⁻¹ *
        Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (Matrix.GeneralLinearGroup.map (toO yB) β),
        fun g hg => ?_⟩
      have e := (hχ g hg).symm.trans (hβz g hg)
      rw [gen_conjRep₂, gen_conjRep₂] at e
      set Y2 := Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) βz
      have e2 : gen ((M₀ k).r z) g = Y2⁻¹ * (Y2 * gen ((M₀ k).r z) g * Y2⁻¹) * Y2 := by group
      rw [e2, ← e]
      group
    · have hz : χ = y₀ k z := dn0.pt_ext (by
        rintro _ ⟨g, hg, rfl⟩
        obtain ⟨βz, hβz⟩ := (h3 k).pt z
        refine (tr_pt hχ hg).trans (Eq.trans ?_ (tr_pt hβz hg).symm)
        rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mul])
      intro r hr
      have c0 := coeff_eq_zero_of_quotientMatrixRingHom_eq_zero _ hρι (hu0 k r hr)
      change yB (f (π' r)) = 0
      suffices f (π' r) = 0 by rw [this, map_zero]
      refine ps_kill f _ fun n => y_injective ?_
      rw [map_zero]
      exact (congrArg (fun χ : Pt R₀ => χ _) hz).trans (((h3 k).ker _).1 (c0 n) z)
  · obtain ⟨g₀, ⟨β, hβ1, hβ2⟩, -⟩ := h0.2 A r hr
    obtain ⟨z₀, hz1, hz2⟩ := ((cop_ps R₀ h₀).up A (fun _ => g₀) 0 fun _ => zero_mem _).exists
    have hz1' : ∀ b, z₀ (constPowerSeriesAlgHom R₀ h₀ b) = g₀ b := fun b => AlgHom.congr_fun (hz1 ()) b
    refine ⟨z₀.comp π', fun P => Matrix.GeneralLinearGroup.map (z₀ : (psC R₀ h₀).R →+* A.R) (γ₀ P) * β,
      fun P => CongruentToOne.mul (CongruentToOne.map (h2'.2.1 P) z₀) hβ1, fun P g hg => ?_, fun i => ?_, fun g hg i => ?_⟩
    · have e : (z₀.comp π').comp (fR P) = z₀.comp (f₀ P) := by rw [AlgHom.comp_assoc, hloc]
      beta_reduce
      rw [e]
      change Matrix.GeneralLinearGroup.map (z₀ : (psC R₀ h₀).R →+* A.R) (push (f₀ P : (Rv P).R →+* _) (ρv P) g) = _
      rw [h2 P g hg, show ∀ γ s, Matrix.GeneralLinearGroup.map (z₀ : (psC R₀ h₀).R →+* A.R) (cj γ s g) =
        push (z₀ : (psC R₀ h₀).R →+* A.R) (cj γ s) g from fun _ _ => rfl, push_conjRep, ← conjRep_conjRep₃]
      refine conjRep_congr _ ((congrArg (fun u => Units.map _ u) rfl).trans ?_)
      have := hβ2 g hg.2
      refine Eq.trans ?_ this
      ext i j
      exact hz1' _
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [AlgHom.comp_apply, hπφ, hρ, map_zero, map_zero]
      · rw [AlgHom.comp_apply, hπφ, hρ', hθ, hz2]; rfl
    · have e1 : r g = β⁻¹ * push (g₀ : R₀.R →+* A.R) r₀ g * β⁻¹⁻¹ := by rw [hβ2 g hg, cj]; group
      have e : (r g).val.charpoly = (r₀ g).val.charpoly.map (g₀ : R₀.R →+* A.R) := by
        rw [e1, charpoly_conj_generalLinear₂]; exact Matrix.charpoly_map _ _
      rw [e, Polynomial.coeff_map]
      obtain ⟨c, hc⟩ := hπ (constPowerSeriesAlgHom R₀ h₀ ((r₀ g).val.charpoly.coeff i))
      exact ⟨c, (congrArg z₀ hc).trans (hz1' _)⟩
end LI.th1
end
section
open scoped TensorProduct Matrix
open _root_.PolarisedDeformation.th1 hiding cls_ex globalLift_cj lev_ex out pts_ex isUnivG_conjRep univ_pair
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.PolarisedDeformation.ca1 _root_.PolarisedDeformation.ca2 _root_.RankTwoModularityLifting.LI.th1 MvPowerSeries Module
namespace LI
open _root_.PolarisedDeformation
export _root_.PolarisedDeformation (TaylorWilesData₂)
namespace th1
open _root_.PolarisedDeformation.th1
export _root_.PolarisedDeformation.th1 (constPowerSeriesAlgHom)
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
end th1
theorem patch (hGW : GreenbergWilesCohomology.GreenbergWilesInequality) (hU : D.Univ) (hP : D.Pts) (hW : D.TWb) (hF : D.Frm) (hA : D.AdEx)
    (hT : D.TaylorWilesDataExist₃) (hG : D.Gen) : GaloisPatchingTheorem₂ := by
  intro l a _ E F L T ρb κ _ S d M₀ Rv ρv J h hAd hSys hv hJ
  have fd := h.fd
  have apos : 0 < a := h.pos
  obtain ⟨D⟩ := (hA l a E F L T ρb h).1
  obtain ⟨hset, hrk, h2l, hprj⟩ := (hA l a E F L T ρb h).2 D
  have ht : (if l = 2 then 1 else 0) = 0 ∨ (if l = 2 then 1 else 0) = 1 ∧
      ∃ τ : Matrix (Fin a) (Fin a) D.k →ₗ[D.k] D.k, (∀ g ∈ Gal F, ∀ m, τ (D.ad g m) = τ m) ∧
        ∃ c ∈ Gal F, GreenbergWilesCohomology.Conj c ∧ ∃ m, m + D.ad c m = 0 ∧ τ m ≠ 0 := by
    by_cases hl : l = 2
    · exact .inr ⟨by simp [hl], h2l hl⟩
    · exact .inl (by simp [hl])
  have hρ : ∀ c ∈ Gal F, GreenbergWilesCohomology.Conj c → a * (a - 1) / 2 ≤ GreenbergWilesCohomology.rk D.ad c := fun c hc hc' => hrk c hc hc'
  have g0 := hGW l F D.k _ _ D.ad D.ad' D.B T ∅ (fun _ => 0) _ _ hset ⟨by simp, by simp⟩ (by simp)
    (by simp) (by simp) (by simp) hρ ht
  have e0 : (fun P : Ideal Zb => D.B ((fun _ => (0 : Matrix (Fin a) (Fin a) D.k)) P)) = fun _ => 0 :=
    funext fun _ => map_zero D.B
  rw [e0] at g0
  set z := finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.ad' T ∅ fun _ => 0))
  set q := z + finrank ℚ F * (a * (a - 1) / 2) + 1
  set h₀ := a ^ 2 * T.card - 1
  have hT1 : 1 ≤ a ^ 2 * T.card := Nat.mul_pos (pow_pos apos 2) h.ne.card_pos
  have hh₀ : h₀ + 1 = a ^ 2 * T.card := Nat.sub_add_cancel hT1
  obtain ⟨Γ, hΓ⟩ := hF a T h₀ apos hh₀
  obtain ⟨R₀, r₀, h0⟩ := (hU l a E F L T ρb 0 0 (TaylorWilesData₂.nil E) h taylorWiles_nil_ok).1
  have dn0 := (hU l a E F L T ρb 0 0 (TaylorWilesData₂.nil E) h taylorWiles_nil_ok).2 R₀ r₀ h0
  obtain ⟨γ₀, h1, h2'⟩ := hΓ l E F L ρb 0 0 (TaylorWilesData₂.nil E) R₀ r₀ (psC R₀ h₀) (constPowerSeriesAlgHom R₀ h₀) X h taylorWiles_nil_ok h0
    (cop_ps R₀ h₀)
  obtain ⟨f₀, hf₀⟩ := cls_ex hW h (taylorWiles_nil_ok (N := 0)) hv h2'
  choose y₀ hy₀ using fun k x => (pts_ex hW hP h (taylorWiles_nil_ok (N := 0)) h0 (hSys.base k x) (τ := Fin.elim0)
    (c := Fin.elim0) (·.elim0) (·.elim0)).imp fun _ h => h.1
  choose Ψ₀ h3 using fun k => (heckeM (ι := Empty) fd (M₀ k) R₀ r₀ (y₀ k) dn0 (hy₀ k) Empty.elim Empty.elim
    (fun W _ s => by simpa using W.algebraMap_mem s) (·.elim)).imp fun _ h => h.1
  obtain ⟨R, fR, xR, hR⟩ := (C.cop l E T Rv z fd).1
  obtain ⟨ρS, hρS⟩ := ps_map fd (Fin.append (0 : Fin q → PS E h₀) X)
    (Fin.addCases (fun i => by rw [Fin.append_left]; exact zero_mem _)
      (fun j => by rw [Fin.append_right]; exact X_max j))
  have hρ0 : ∀ i, ρS (X (Fin.castAdd h₀ i)) = 0 := fun i => (hρS _).trans (Fin.append_left _ _ _)
  have hρ1 : ∀ j, ρS (X (Fin.natAdd q j)) = X j := fun j => (hρS _).trans (Fin.append_right _ _ _)
  obtain ⟨ιS, hι⟩ := ps_map fd (fun j => (X (Fin.natAdd q j) : PS E (q + h₀))) fun _ => X_max _
  have hρι : ∀ s, ρS (ιS s) = s := by
    have := ps_compl fd (Fin h₀)
    have e := Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (PS E h₀)) (f := (ρS.comp ιS : PS E h₀ →+* PS E h₀))
      (g := RingHom.id _) (fun o => by
        simp only [RingHom.coe_coe, RingHom.id_apply, RingHom.congr_fun c_eq_algebraMap,
          AlgHom.commutes]) (fun j => by simp [hι, hρ1]) (fun j => by simp [hι, hρ1]; exact X_max j)
    exact fun s => RingHom.congr_fun e s
  obtain ⟨θ₀, hθ⟩ := ps_ex (psC R₀ h₀) X X_max
  obtain ⟨N₀, hN₀⟩ := hSys.tw
  have lev : ∀ N, ∃ (π : R.R →ₐ[OE E] (psC R₀ h₀).R) (φ : PS E (q + h₀) →ₐ[OE E] R.R)
      (ψ : κ → R.R →+* Matrix (Fin d) (Fin d) (PowerSeriesTruncation E (q + h₀) N)),
      Function.Surjective π ∧
      (∀ k s, ψ k (φ s) = Matrix.scalar (Fin d) (Ideal.Quotient.mk _ s)) ∧
      (∀ k r, (ψ k r).map (Ideal.Quotient.factor le_sup_right) =
        (quotientMatrixRingHom ρS ιS (Ψ₀ k) (π r)).map
          (Ideal.Quotient.factor (le_sup_left (b := maximalIdeal (PS E (q + h₀)) ^ N)))) ∧
      (∀ P, π.comp (fR P) = f₀ P) ∧ (∀ i, π (φ (X i)) = θ₀ (ρS (X i))) ∧
      (∀ k P, ∀ b ∈ J k P, ψ k (fR P b) = 0) ∧
      ∀ k k' r i j, Ideal.Quotient.factor (le_sup_right (a := maximalIdealExtension E (PS E (q + h₀)))) (ψ k r i j) =
        Ideal.Quotient.factor le_sup_right (ψ k' r i j) := fun N => by
    have hN : N₀ ≤ max N N₀ := le_max_right _ _
    obtain ⟨Q, e, hQ, hpQ, hdim⟩ := hT l a E F L T ρb D q (max N N₀) h hAd g0.2.1 (by omega)
    obtain ⟨M, τ, m1, m2, m3, m4⟩ := hN₀ (max N N₀) hN q Q hQ
    obtain ⟨hr1, hr2, hr3⟩ := hprj q (max N N₀) Q e hQ hpQ
    obtain ⟨fin1, -, ineq⟩ := hGW l F D.k _ _ D.ad D.ad' D.B T Q.set e _ _ hset hr1
      (fun P hP => (hr3 P hP).1) (fun P hP => (hr3 P hP).2.1) (fun P hP g hg => ((hr3 P hP).2.2 g hg).1)
      (fun P hP g hg => ((hr3 P hP).2.2 g hg).2) hρ ht
    have hle : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) ≤ z + a ^ 2 + 1 := by
      rw [hr2] at ineq
      have : (if l = 2 then 1 else 0) ≤ 1 := by split_ifs <;> simp
      omega
    obtain ⟨A, p, Ψ, δ, f, x, hL⟩ := lev_ex hW hU hP hG h hv hJ hQ D hpQ fin1 hle (Γ := Γ)
      (fun A r hr => hΓ l E F L ρb q (max N N₀) Q A r (psC A h₀) (constPowerSeriesAlgHom A h₀) X h hQ hr (cop_ps A h₀))
      h0 h1 hf₀ h3 M τ m1 m2 m3 m4
    exact lev_patch fd hR ρS θ₀ hρ0 hρ1 hθ (fun k => quotientMatrixRingHom ρS ιS (Ψ₀ k)) (fun k => quotientMatrixRingHom_C (Ψ₀ k))
      (fun k => quotientMatrixRingHom_X (Ψ₀ k) hι) (le_max_left N N₀) hL
  choose π φ ψ hπ hsc hcomp hloc hπφ hkill hcong using lev
  obtain ⟨π', φ', ψ', hπ', hsc', hcomp', hlim⟩ := C.patch l E R (psC R₀ h₀) (q + h₀) d κ (RingHom.ker ρS)
    (fun k => quotientMatrixRingHom ρS ιS (Ψ₀ k)) π φ ψ fd hπ hsc (fun N k => ⟨1, fun r => by simpa using hcomp N k r⟩)
  have := (psC R₀ h₀).complete
  have := ps_compl fd (Fin (q + h₀))
  have := noethO fd
  have hloc' : ∀ P, π'.comp (fR P) = f₀ P := fun P => AlgHom.ext fun b =>
    haus_eq (I := maximalIdeal (psC R₀ h₀).R) fun n => by
      obtain ⟨N, hN, l1, -⟩ := hlim n {fR P b} ∅
      have := (l1 _ (Finset.mem_singleton_self _)).1
      rwa [← AlgHom.comp_apply (π N), hloc N P] at this
  have hX : ∀ i, π' (φ' (X i)) = θ₀ (ρS (X i)) := fun i =>
    haus_eq (I := maximalIdeal (psC R₀ h₀).R) fun n => by
      obtain ⟨N, hN, l1, l2⟩ := hlim n {φ' (X i)} {X i}
      have a1 := (l1 _ (Finset.mem_singleton_self _)).1
      have a2 := map_pow_max (π N) (l2 _ (Finset.mem_singleton_self _))
      rw [map_sub, hπφ] at a2
      simpa using add_mem a1 a2
  have hπφ' : ∀ s, π' (φ' s) = θ₀ (ρS s) := fun s => RingHom.congr_fun
    (Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (psC R₀ h₀).R)
      (f := ((π'.comp φ' : PS E (q + h₀) →ₐ[OE E] (psC R₀ h₀).R) : PS E (q + h₀) →+* (psC R₀ h₀).R))
      (g := ((θ₀.comp ρS : PS E (q + h₀) →ₐ[OE E] (psC R₀ h₀).R) : PS E (q + h₀) →+* (psC R₀ h₀).R))
      (fun o => by simp only [RingHom.coe_coe, RingHom.congr_fun c_eq_algebraMap, AlgHom.commutes])
      (fun i => hX i) fun i => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp [hX, hρ0]
        · simp only [RingHom.coe_coe, AlgHom.comp_apply, hX, hρ1, hθ]; exact X_max j) s
  have O := out fd hP h h0 dn0 hf₀ h2' h3 hρι hθ hρ0 hρ1 fR π' φ' ψ' hπ' hsc' hcomp' hloc' hπφ' hSys.pos
  refine ⟨z, q + h₀, R, fR, xR, φ', ψ', hR, by omega, fun k => ⟨⟨hSys.pos, hsc' k⟩, ?_⟩,
    fun k k' r i j => ?_, O.1, O.2⟩
  · refine iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun b hb => ?_
    refine Matrix.ext fun i j => ?_
    refine haus_eq (I := maximalIdeal (PS E (q + h₀))) fun n => ?_
    obtain ⟨N, hN, l1, -⟩ := hlim n {fR P b} ∅
    have := congrFun (congrFun ((l1 _ (Finset.mem_singleton_self _)).2 k) i) j
    simp only [Matrix.map_apply, hkill N k P b hb, Matrix.zero_apply, map_zero] at this
    simpa using Ideal.Quotient.eq_zero_iff_mem.1 this
  · refine mem_of_sup fun n => ?_
    obtain ⟨N, hN, l1, -⟩ := hlim n {r} ∅
    have e1 := congrFun (congrFun ((l1 _ (Finset.mem_singleton_self _)).2 k) i) j
    have e2 := congrFun (congrFun ((l1 _ (Finset.mem_singleton_self _)).2 k') i) j
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ψ N k r i j)
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (ψ N k' r i j)
    have e3 := hcong N k k' r i j
    rw [← hs, ← hs', Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at e3
    simp only [Matrix.map_apply, ← hs, ← hs', Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at e1 e2
    have e4 : ψ' k r i j - ψ' k' r i j =
        ((ψ' k r i j - s) - (ψ' k' r i j - s')) + (s - s') := by ring
    rw [e4]
    exact add_mem (Ideal.mem_sup_right (sub_mem e1 e2))
      ((show maximalIdealExtension E (PS E (q + h₀)) ⊔ maximalIdeal (PS E (q + h₀)) ^ N ≤
        maximalIdealExtension E (PS E (q + h₀)) ⊔ maximalIdeal (PS E (q + h₀)) ^ n from
        sup_le_sup_left (Ideal.pow_le_pow_right hN) _) e3)
end LI
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad)
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb)
include hR
lemma rho_mul {g h : G} (hg : g ∈ Gal L) (hh : h ∈ Gal L) : D.ρ (g * h) = D.ρ g * D.ρ h := by
  apply generalLinearGroup_map_injective₂ D.ι
  have e1 := D.ρ_eq _ ((Gal L).mul_mem hg hh)
  simp only [push] at e1
  rw [e1, hR.ovr.1 g hg h hh, map_mul, ← D.ρ_eq g hg, ← D.ρ_eq h hh]; rfl
lemma rho_one : D.ρ 1 = 1 := by
  have := rho_mul D hR (Gal L).one_mem (Gal L).one_mem
  rw [one_mul] at this
  simpa using this
lemma rho_inv {g : G} (hg : g ∈ Gal L) : (D.ρ g⁻¹).val * (D.ρ g).val = 1 := by
  rw [← Units.val_mul, ← rho_mul D hR ((Gal L).inv_mem hg) hg, inv_mul_cancel, rho_one D hR]; rfl
lemma rho_inv' {g : G} (hg : g ∈ Gal L) : (D.ρ g).val * (D.ρ g⁻¹).val = 1 := by
  simpa using rho_inv D hR ((Gal L).inv_mem hg)
lemma span_rho (ha : 0 < a) : Submodule.span D.k ((fun g => (D.ρ g).val) '' Gal L) = ⊤ :=
  span_desc ha D.ι _ hR.ovr.1 (hR.irr.mono inf_le_left) fun g hg => by
    have := D.ρ_eq g hg; rw [← this]; rfl
lemma rho_inv_eq {g : G} (hg : g ∈ Gal L) : (D.ρ g)⁻¹ = D.ρ g⁻¹ :=
  (eq_inv_of_mul_eq_one_left (Units.ext (rho_inv D hR hg))).symm
lemma ad_rho_in {s h : G} (hs : s ∈ Gal L) (hh : h ∈ Gal L) :
    D.ad s (D.ρ h).val = (D.ρ (s * h * s⁻¹)).val := by
  rw [D.inn s hs, rho_inv_eq D hR hs, ← Units.val_mul, ← Units.val_mul, ← rho_mul D hR hs hh,
    ← rho_mul D hR ((Gal L).mul_mem hs hh) ((Gal L).inv_mem hs)]
lemma ad_rho_out {s h : G} (hs : s ∈ Gal F) (hsL : s ∉ Gal L) (hh : h ∈ Gal L) :
    D.ad s (D.ρ h).val = -(D.e h⁻¹ ^ (a - 1) • (D.ρ (s * h⁻¹ * s⁻¹)).val) := by
  obtain ⟨A, hA, hX⟩ := D.out s hs hsL
  rw [hX]
  congr 1
  have hr := hA _ ((Gal L).inv_mem hh)
  set c := D.e h⁻¹ ^ (a - 1)
  set R := (D.ρ (s * h⁻¹ * s⁻¹)).val
  have hQP : (D.ρ h⁻¹).valᵀ * (D.ρ h).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, rho_inv' D hR hh, Matrix.transpose_one]
  calc A.val * (D.ρ h).valᵀ * A⁻¹.val = c • (R * A.val * (D.ρ h⁻¹).valᵀ) * (D.ρ h).valᵀ * A⁻¹.val := by
        rw [hr]
    _ = c • (R * (A.val * A⁻¹.val)) := by
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (R * A.val), hQP, Matrix.mul_one,
          Matrix.mul_assoc]
    _ = c • R := by rw [A.mul_inv, Matrix.mul_one]
end LI.df3
end
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad)
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb)
include hR
lemma ad_hom (ha : 0 < a) : IsHom (Gal F) D.ad := by
  intro g hg h hh
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on (span_rho D hR ha) ?_
  rintro _ ⟨t, ht, rfl⟩
  show D.ad (g * h) (D.ρ t).val = D.ad g (D.ad h (D.ρ t).val)
  have hgh := (Gal F).mul_mem hg hh
  have hti := (Gal L).inv_mem ht
  by_cases hgL : g ∈ Gal L <;> by_cases hhL : h ∈ Gal L
  · rw [ad_rho_in D hR ((Gal L).mul_mem hgL hhL) ht, ad_rho_in D hR hhL ht,
      ad_rho_in D hR hgL (cm_conj hR.cm hh ht)]
    rw [show g * (h * t * h⁻¹) * g⁻¹ = g * h * t * (g * h)⁻¹ by group]
  · have hghL : g * h ∉ Gal L := fun h1 => hhL (by simpa using (Gal L).mul_mem ((Gal L).inv_mem hgL) h1)
    rw [ad_rho_out D hR hgh hghL ht, ad_rho_out D hR hh hhL ht, map_neg, LinearEquiv.map_smul,
      ad_rho_in D hR hgL (cm_conj hR.cm hh hti)]
    rw [show g * (h * t⁻¹ * h⁻¹) * g⁻¹ = g * h * t⁻¹ * (g * h)⁻¹ by group]
  · have hghL : g * h ∉ Gal L := fun h1 => hgL (by simpa using (Gal L).mul_mem h1 ((Gal L).inv_mem hhL))
    rw [ad_rho_out D hR hgh hghL ht, ad_rho_in D hR hhL ht,
      ad_rho_out D hR hg hgL (cm_conj hR.cm (cm_sub hR.cm hhL) ht)]
    rw [show (h * t * h⁻¹)⁻¹ = h * t⁻¹ * h⁻¹ by group, e_conj,
      show g * (h * t⁻¹ * h⁻¹) * g⁻¹ = g * h * t⁻¹ * (g * h)⁻¹ by group]
  · have hghL : g * h ∈ Gal L := hR.cm.two g hg h hh hgL hhL
    rw [ad_rho_in D hR hghL ht, ad_rho_out D hR hh hhL ht, map_neg, LinearEquiv.map_smul,
      ad_rho_out D hR hg hgL (cm_conj hR.cm hh hti)]
    rw [show (h * t⁻¹ * h⁻¹)⁻¹ = h * t * h⁻¹ by group, e_conj,
      show g * (h * t * h⁻¹) * g⁻¹ = g * h * t * (g * h)⁻¹ by group, smul_neg, neg_neg, smul_smul,
      ← mul_pow, mul_comm, e_inv, one_pow, one_smul]
lemma ad_one : D.ad 1 = 1 := by
  ext X : 1
  rw [D.inn 1 (Gal L).one_mem, rho_one D hR]
  simp
end LI.df3
end
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad)
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb)
include hR
lemma ad_triv {g : G} (hgL : g ∈ Gal L) (h : ρb g = 1) : D.ad g = 1 := by
  have h1 : D.ρ g = 1 := generalLinearGroup_map_injective₂ D.ι (by rw [map_one]; exact (D.ρ_eq g hgL).trans h)
  ext X : 1
  rw [D.inn g hgL, h1]; simp
lemma adjoint_smooth₂ : LocalLiftingRing.Sm (Gal F) D.ad := by
  obtain ⟨N, hN, hN1⟩ := hR.ovr.2.1
  haveI := hR.cm.fd; haveI := hN
  refine ⟨L ⊔ N, inferInstance, fun g hg hgN => ?_⟩
  have hgL : g ∈ Gal L := Gal_anti le_sup_left hgN
  exact ad_triv D hR hgL (hN1 g hgL (Gal_anti le_sup_right hgN))
lemma fin_k : Finite D.k := by
  haveI := (oEx l E hR.fd).1
  have hm : ∀ x, D.ι x ∈ (rs E).range := fun x => by rw [← D.rng]; exact ⟨x, rfl⟩
  exact Finite.of_injective (fun x => (⟨D.ι x, hm x⟩ : (rs E).range))
    fun x y h => D.ι.injective (congrArg Subtype.val h)
theorem setup (ha : 0 < a) : GreenbergWilesCohomology.Setup l F D.k _ _ D.ad D.ad' D.B T where
  prime := Fact.out
  tr := hR.cm.tr
  fin := fin_k D hR
  char := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  fd := inferInstance
  fd' := inferInstance
  hom := ad_hom D hR ha
  hom' := fun g hg h hh => by
    ext X : 1
    rw [D.tw _ ((Gal F).mul_mem hg hh), ad_hom D hR ha g hg h hh, e_mul]
    show _ = D.ad' g (D.ad' h X)
    rw [D.tw h hh, D.tw g hg, LinearEquiv.map_smul, smul_smul]; rfl
  sm := adjoint_smooth₂ D hR
  left m h := eq_zero_of_forall_trace_mul_eq_zero fun Y => by rw [← D.B_eq]; exact h Y
  right m' h := tr_nd' fun Y => by rw [← D.B_eq]; exact h Y
  tw g hg n hn m m' := by
    rw [D.B_eq, D.B_eq, D.tw g hg, Matrix.mul_smul, Matrix.trace_smul, tr_ad D hg, e_cyc D hn,
      smul_eq_mul]
  reps := hR.reps
  ne := hR.ne
  ell := hR.ell
  unr P hP hO g hg := by
    have hgL := hR.cm.unr P hP hg
    exact ad_triv D hR hgL (hR.unr P hP hO (fun i => i.elim0) g ⟨hg.1, hgL⟩)
end LI.df3
end
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad)
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb)
include hR
lemma rk_conj {c : G} (hc : c ∈ Gal F) (hcc : GreenbergWilesCohomology.Conj c) : a * (a - 1) / 2 ≤ GreenbergWilesCohomology.rk D.ad c := by
  obtain ⟨A, -, hX⟩ := D.out c hc (hR.cm.cx c hcc)
  have hl : (l : D.k) = 0 := (setup D hR hR.pos).char
  refine rk_ge (fun h2 => hR.two ?_) A (fun X => ?_) _ hX
  · haveI := ringChar.charP D.k
    have e1 := CharP.ringChar_of_prime_eq_zero (Fact.out : l.Prime) hl
    have e2 := CharP.ringChar_of_prime_eq_zero Nat.prime_two (R := D.k) (by exact_mod_cast h2)
    exact e1.symm.trans e2
  have h1 := ad_hom D hR hR.pos c hc c hc
  rw [conj_sq hcc, ad_one D hR] at h1
  have h2 : D.ad c (D.ad c X) = X := (LinearEquiv.congr_fun h1 X).symm
  have h3 : -(A.val * (-(A.val * Xᵀ * A⁻¹.val))ᵀ * A⁻¹.val) = X := by rw [← hX, ← hX]; exact h2
  simpa [Matrix.transpose_neg] using h3
lemma exists_conj_F : ∃ c ∈ Gal F, GreenbergWilesCohomology.Conj c := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  refine ⟨c, mem_Gal.2 fun x hx => φ.injective ?_, φ, hc⟩
  have := hR.cm.tr.2
  haveI := hR.cm.tr.1
  rw [hc]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal
    (φ.comp F.val.toRingHom)) ⟨x, hx⟩
end LI.df3
end
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad TaylorWilesData₂)
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb)
variable (hR : Res F L T E ρb)
include hR
theorem tw_clause : ∀ (q N : ℕ) (Q : TaylorWilesData₂ E q) e, Q.Ok F L T ρb N → D.Prj Q e →
    GreenbergWilesCohomology.Reps F Q.set ∧ Q.set.card = q ∧ (∀ P ∈ Q.set, GreenbergWilesCohomology.Out F T P ∧ loc F P ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ 2)) ∧
      ∀ g ∈ loc F P, D.ad g (e P) = e P ∧ ∃ n : ℕ, ¬ l ∣ n ∧ D.ad g ^ n = 1) := by
  intro q N Q e hQ hP
  have hinj : Function.Injective Q.P := fun i j h =>
    hQ.inj i j ⟨1, (Gal F).one_mem, by rw [one_smul, h]⟩
  have mem : ∀ {P}, P ∈ Q.set ↔ ∃ i, Q.P i = P := by simp [TaylorWilesData₂.set]
  refine ⟨⟨fun P hP' => ?_, fun P hP' P' hP'' hS => ?_⟩, ?_, fun P hP' => ?_⟩
  · obtain ⟨i, rfl⟩ := mem.1 hP'; exact hQ.max i
  · obtain ⟨i, rfl⟩ := mem.1 hP'; obtain ⟨j, rfl⟩ := mem.1 hP''; rw [hQ.inj i j hS]
  · rw [TaylorWilesData₂.set, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨i, rfl⟩ := mem.1 hP'
  refine ⟨hQ.out i, fun g hg => Gal_anti (cyc_le N) (hQ.split i hg).2, fun g hg => ?_⟩
  have hF := hR.cm.tr.1
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF }
  haveI := hQ.max i
  have hφD : Q.φ i ∈ loc F (Q.P i) := ⟨frob_Dec (hQ.frob i), (hQ.frob i).1⟩
  have hφL : Q.φ i ∈ Gal L := (hQ.split i hφD).1
  obtain ⟨N₀, hN₀, hN₁⟩ := hR.ovr.2.1
  haveI := hR.cm.fd; haveI := hN₀
  obtain ⟨b, σ, u, hσ, hu, huN, rfl⟩ :=
    (LocalLiftingRing.unr F (Q.P i) (Q.φ i) hF (hQ.max i) (hQ.frob i)).1 (L ⊔ N₀) inferInstance g hg
  have hρ : IsHom (Gal L) D.ρ := fun x hx y hy => rho_mul D hR hx hy
  have hσL : σ ∈ Gal L := hR.cm.unr _ (hQ.max i) hσ
  have hσ1 : D.ρ σ = 1 := generalLinearGroup_map_injective₂ D.ι (by
    rw [map_one]
    exact (D.ρ_eq σ hσL).trans (hR.unr _ (hQ.max i) (hQ.out i) (fun j => j.elim0) σ ⟨hσ.1, hσL⟩))
  have huL : u ∈ Gal L := Gal_anti le_sup_left huN
  have hu1 : D.ρ u = 1 := generalLinearGroup_map_injective₂ D.ι (by
    rw [map_one]; exact (D.ρ_eq u huL).trans (hN₁ u huL (Gal_anti le_sup_right huN)))
  have hφb := (Gal L).pow_mem hφL b
  have hgL : σ * Q.φ i ^ b * u ∈ Gal L := (Gal L).mul_mem ((Gal L).mul_mem hσL hφb) huL
  have hg' : D.ρ (σ * Q.φ i ^ b * u) = D.ρ (Q.φ i) ^ b := by
    rw [hρ _ ((Gal L).mul_mem hσL hφb) _ huL, hρ _ hσL _ hφb, hσ1, hu1, hρ.pow hφL, one_mul, mul_one]
  obtain ⟨α, -, -, he2, he3, -⟩ := hP i
  have hcomm : Commute (D.ρ (Q.φ i)).val (e (Q.P i)) := he2.trans he3.symm
  refine ⟨?_, orderOf (D.ρ (Q.φ i)), ?_, ?_⟩
  · rw [D.inn _ hgL, hg']
    have := (hcomm.pow_left b).eq
    rw [← Units.val_pow_eq_pow_val] at this
    rw [this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · have := hQ.ss i
    rw [← D.ρ_eq _ hφL] at this
    simp only [push] at this
    rwa [orderOf_injective (Matrix.GeneralLinearGroup.map D.ι) (fun x y h => generalLinearGroup_map_injective₂ D.ι h)] at this
  · ext X : 1
    rw [ad_pow D hgL, hg', ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    simp
end LI.df3
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
variable {k : Type} [Field k] {ι : k →+* kl l} {ρ : Rep a k} {e : G → k}
  (hρ : ∀ g ∈ Gal L, push ι ρ g = ρb g) (he : ∀ g, ι (e g) = rs E (integralCyclotomicChar E g))
include hρ he
lemma exA (hR : Res F L T E ρb) {s : G} (hs : s ∈ Gal F) (hsL : s ∉ Gal L) :
    ∃ A : GL (Fin a) k, ∀ g ∈ Gal L, e g ^ (a - 1) • ((ρ (s * g * s⁻¹)).val * A.val * (ρ g).valᵀ) = A.val := by
  have em : ∀ g h, e (g * h) = e g * e h := fun g h =>
    ι.injective (by rw [map_mul, he, he, he, integralCyclotomicChar_mul, map_mul])
  have e1 : e 1 = 1 := ι.injective (by rw [map_one, he, integralCyclotomicChar_one, map_one])
  have ei : ∀ g, e g * e g⁻¹ = 1 := fun g => by rw [← em, mul_inv_cancel, e1]
  have rm : ∀ g ∈ Gal L, ∀ h ∈ Gal L, ρ (g * h) = ρ g * ρ h := fun g hg h hh => by
    apply generalLinearGroup_map_injective₂ ι
    have e1 := hρ _ ((Gal L).mul_mem hg hh)
    simp only [push] at e1
    rw [e1, hR.ovr.1 g hg h hh, map_mul, ← hρ g hg, ← hρ h hh]; rfl
  have r1 : ρ 1 = 1 := by
    have := rm 1 (Gal L).one_mem 1 (Gal L).one_mem
    rw [one_mul] at this; simpa using this
  have ri : ∀ g ∈ Gal L, (ρ g).val * (ρ g⁻¹).val = 1 := fun g hg => by
    rw [← Units.val_mul, ← rm _ hg _ ((Gal L).inv_mem hg), mul_inv_cancel, r1]; rfl
  have sp : Submodule.span k ((fun g => (ρ g).val) '' Gal L) = ⊤ :=
    span_desc hR.pos ι _ hR.ovr.1 (hR.irr.mono inf_le_left) fun g hg => by
      have := hρ g hg; rw [← this]; rfl
  let r₂ : G → Matrix (Fin a) (Fin a) k := fun h => e h⁻¹ ^ (a - 1) • (ρ h⁻¹).valᵀ
  let r₁ : G → Matrix (Fin a) (Fin a) k := fun h => (ρ (s * h * s⁻¹)).val
  obtain ⟨X, hX⟩ := brauer_nesbitt_carayol_of_span (H := Gal L) r₂ r₁ (by simp [r₂, e1, r1]) (by simp [r₁, r1])
    (fun g hg h hh => by
      simp only [r₂]
      rw [mul_inv_rev, em, rm _ ((Gal L).inv_mem hh) _ ((Gal L).inv_mem hg), Units.val_mul,
        Matrix.transpose_mul, smul_mul_smul, mul_pow, mul_comm (e h⁻¹ ^ (a - 1))])
    (fun g hg h hh => by
      simp only [r₁]
      rw [← Units.val_mul, ← rm _ (cm_conj hR.cm hs hg) _ (cm_conj hR.cm hs hh)]
      congr 2; group)
    (by
      refine eq_top_iff.2 ?_
      have h1 : (⊤ : Submodule k (Matrix (Fin a) (Fin a) k)) =
          Submodule.map (Matrix.transposeLinearEquiv (Fin a) (Fin a) k k : _ →ₗ[k] _)
            (Submodule.span k ((fun g => (ρ g).val) '' Gal L)) := by
        rw [sp, Submodule.map_top, LinearEquiv.range]
      rw [h1, ← Submodule.span_image, Submodule.span_le]
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have : (ρ t).valᵀ = (e t ^ (a - 1))⁻¹ • r₂ t⁻¹ := by
        simp only [r₂, inv_inv]
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ fun h0 => by simpa [h0] using ei t), one_smul]
      show (ρ t).valᵀ ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t⁻¹, (Gal L).inv_mem ht, rfl⟩))
    (by
      refine eq_top_iff.2 ?_
      rw [← sp]
      refine Submodule.span_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨s⁻¹ * t * s, cm_conj' hR.cm hs ht, by simp only [r₁]; congr 2; group⟩)
    (fun h hh => by
      simp only [r₁, r₂]
      have hp := hR.pol s hs hsL h hh
      rw [← hρ _ (cm_conj hR.cm hs hh), ← hρ _ ((Gal L).inv_mem hh)] at hp
      have hp' : e h ^ (a - 1) * (ρ (s * h * s⁻¹)).val.trace = (ρ h⁻¹).val.trace := by
        apply ι.injective
        rw [map_mul, map_pow, he]
        convert hp using 2 <;> simp [push, Matrix.trace, map_sum]
      rw [Matrix.trace_smul, Matrix.trace_transpose, ← hp', smul_eq_mul, ← mul_assoc, ← mul_pow,
        mul_comm (e h⁻¹), ei, one_pow, one_mul])
  refine ⟨X, fun g hg => ?_⟩
  have := hX g hg
  simp only [r₁, r₂] at this
  rw [this]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  rw [← Matrix.mul_assoc X⁻¹.val, Units.inv_mul, Matrix.one_mul, ← Matrix.transpose_mul, ri g hg,
    Matrix.transpose_one, Matrix.mul_one, smul_smul, ← mul_pow, ei, one_pow, one_smul]
end LI.df3
end
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad)
export _root_.PolarisedDeformation.df3 (conjugation₂)
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
open Classical in
noncomputable def residualRepOverResidueField₂ (hR : Res F L T E ρb) : Rep a (kF E hR.fd) := fun g =>
  if hg : g ∈ Gal L then
    ⟨Matrix.of fun i j => ⟨(ρb g).val i j, hR.ovr.2.2 g hg i j⟩,
     Matrix.of fun i j => ⟨(ρb g⁻¹).val i j, hR.ovr.2.2 _ ((Gal L).inv_mem hg) i j⟩,
     sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g).val * (ρb g⁻¹).val = 1
       rw [← Units.val_mul, ← hR.ovr.1 _ hg _ ((Gal L).inv_mem hg), mul_inv_cancel, hR.ovr.1.one]; rfl),
     sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g⁻¹).val * (ρb g).val = 1
       rw [← Units.val_mul, ← hR.ovr.1 _ ((Gal L).inv_mem hg) _ hg, inv_mul_cancel, hR.ovr.1.one]; rfl)⟩
  else 1
theorem nonempty (hR : Res F L T E ρb) : Nonempty (Ad E F L ρb) := by
  classical
  let K := kF E hR.fd
  let ρ : Rep a K := residualRepOverResidueField₂ hR
  have hρ : ∀ g ∈ Gal L, push K.subtype ρ g = ρb g := fun g hg => by
    apply Units.ext
    simp only [push, ρ, residualRepOverResidueField₂, dif_pos hg]
    rfl
  let e : G → K := fun g => ⟨rs E (integralCyclotomicChar E g), RingHom.mem_range.2 ⟨_, rfl⟩⟩
  have he : ∀ g, K.subtype (e g) = rs E (integralCyclotomicChar E g) := fun g => rfl
  have hne : ∀ g, e g ≠ 0 := fun g h => by
    have h0 : rs E (integralCyclotomicChar E g) = 0 := congrArg Subtype.val h
    have h1 : rs E (integralCyclotomicChar E g) * rs E (integralCyclotomicChar E g⁻¹) = 1 := by
      rw [← map_mul, ← integralCyclotomicChar_mul, mul_inv_cancel, integralCyclotomicChar_one, map_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  let A : G → GL (Fin a) K := fun s =>
    if h : s ∈ Gal F ∧ s ∉ Gal L then Classical.choose (exA hρ he hR h.1 h.2) else 1
  let ad : G → Matrix (Fin a) (Fin a) K ≃ₗ[K] Matrix (Fin a) (Fin a) K :=
    fun g => if g ∈ Gal L then conjugation₂ (ρ g) else negConjTranspose (A g)
  exact ⟨{
    k := K
    ι := K.subtype
    rng := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    ρ := ρ
    ρ_eq := hρ
    e := e
    e_eq := he
    ad := ad
    ad' := fun g => (ad g).trans (LinearEquiv.smulOfNeZero K _ (e g) (hne g))
    B := LinearMap.mk₂ K (fun X Y => (X * Y).trace)
      (fun X X' Y => by rw [Matrix.add_mul, Matrix.trace_add])
      (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
      (fun X Y Y' => by rw [Matrix.mul_add, Matrix.trace_add])
      (fun c X Y => by rw [Matrix.mul_smul, Matrix.trace_smul])
    B_eq := fun _ _ => rfl
    inn := fun g hg X => by simp only [ad, if_pos hg]; rfl
    out := fun s hs hsL => by
      have hA : A s = Classical.choose (exA hρ he hR hs hsL) := dif_pos ⟨hs, hsL⟩
      refine ⟨A s, hA ▸ Classical.choose_spec (exA hρ he hR hs hsL), fun X => ?_⟩
      simp only [ad, if_neg hsL]; rfl
    tw := fun g _ X => rfl }⟩
end LI.df3
namespace LI.D
open _root_.PolarisedDeformation _root_.PolarisedDeformation.D
export _root_.PolarisedDeformation (Ad)
open _root_.PolarisedDeformation.df3 hiding ad_hom ad_one ad_rho_in ad_rho_out adjoint_smooth ad_triv conj_A exA exists_conj_F fin_k nonempty residualRepOverResidueField rho_inv rho_inv' rho_inv_eq rho_mul rho_one rk_conj setup span_rho tw_clause two_clause in
open _root_.RankTwoModularityLifting.LI.df3 in
theorem adEx : AdEx := fun _ _ _ _ _ _ _ _ hR =>
  ⟨nonempty hR, fun D => ⟨setup D hR hR.pos, fun _ hc hcc => rk_conj D hR hc hcc,
    fun hl => absurd hl hR.two, tw_clause D hR⟩⟩
end LI.D
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (IsAdequateWithEigenvalues)
export _root_.PolarisedDeformation.df3 (mem_Gal_cyc)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
lemma conj_mem_cyclotomicSubgroup (hR : Res F L T E ρb) {N : ℕ} {g h : G} (hg : g ∈ Gal F) (hh : h ∈ CyclotomicLayerGaloisGroup L l N) :
    g * h * g⁻¹ ∈ CyclotomicLayerGaloisGroup L l N := ⟨cm_conj hR.cm hg hh.1, cyc_normal hh.2⟩
lemma gal_inf_cyclotomic_le_cyclotomic_pow (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb) :
    Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l) ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ ee l)) := fun g hg => by
  unfold ee; split_ifs with h
  · subst h
    rw [mem_Gal_cyc]
    intro z hz
    have h4 : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by
      have : z ^ 4 = 1 := by simpa using hz
      linear_combination this
    rcases mul_eq_zero.1 h4 with h1 | h1
    · have h2 : (z - 1) * (z + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [sub_eq_zero.1 h3, map_one]
      · rw [eq_neg_of_add_eq_zero_left h3, map_neg, map_one]
    · exact mem_Gal.1 hg.1 z (hA.two rfl z (eq_neg_of_add_eq_zero_left h1))
  · simpa using hg.2
end LI.df3
end
section
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (IsAdequateWithEigenvalues)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
variable (hR : Res F L T E ρb) (hA : IsAdequateWithEigenvalues L E ρb)
include hR hA
theorem im_eq (N : ℕ) : ∀ g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l), ∃ g' ∈ CyclotomicLayerGaloisGroup L l N, ρb g' = ρb g := by
  classical
  set m := N + 2 - ee l
  have hΓ := gal_inf_cyclotomic_le_cyclotomic_pow hR hA
  obtain ⟨g₀, hg₀, hgen⟩ := exists_gen (m := m) ee_ne_zero₄ ee_add_two_le_mul _ hΓ
  rw [exp_eq N] at hgen
  have hρ := hR.ovr.1
  let R : Gal L →* GL (Fin a) (kl l) :=
    { toFun := fun g => ρb g, map_one' := hρ.one, map_mul' := fun g h => hρ g g.2 h h.2 }
  let Un := ((CyclotomicLayerGaloisGroup L l N).subgroupOf (Gal L)).map R
  have mUn : ∀ {x}, x ∈ Un ↔ ∃ g ∈ CyclotomicLayerGaloisGroup L l N, ρb g = x := fun {x} => by
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg.1⟩, hg, rfl⟩
  let g₀' : Gal L := ⟨g₀, hg₀.1⟩
  set x₀ := R g₀'
  have hconj : ∀ (j : ℤ) {u}, u ∈ Un → x₀ ^ j * u * (x₀ ^ j)⁻¹ ∈ Un := fun j u hu => by
    obtain ⟨h, hh, rfl⟩ := hu
    refine ⟨g₀' ^ j * h * (g₀' ^ j)⁻¹, ?_, by simp [x₀]⟩
    show ((g₀' ^ j * h * (g₀' ^ j)⁻¹ : Gal L) : G) ∈ CyclotomicLayerGaloisGroup L l N
    simpa using conj_mem_cyclotomicSubgroup hR (cm_sub hR.cm (g₀' ^ j).2) (h := (h : G)) hh
  have hrep : ∀ g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l), ∃ k : ℤ, (x₀ ^ k)⁻¹ * ρb g ∈ Un := fun g hg => by
    obtain ⟨k, hk⟩ := hgen g hg
    have hmem : (g₀ ^ k)⁻¹ * g ∈ Gal L := (Gal L).mul_mem ((Gal L).inv_mem ((Gal L).zpow_mem hg₀.1 k)) hg.1
    refine ⟨k, mUn.2 ⟨_, ⟨hmem, hk⟩, ?_⟩⟩
    have := map_mul R (g₀' ^ k)⁻¹ ⟨g, hg.1⟩
    rw [map_inv, map_zpow] at this
    exact this
  have hx₀ : x₀ ∈ Un := by
    by_contra hx
    have hpow : x₀ ^ ((l : ℤ) ^ m) ∈ Un := by
      rw [show x₀ ^ ((l : ℤ) ^ m) = R (g₀' ^ l ^ m) by rw [map_pow]; norm_cast]
      refine ⟨g₀' ^ l ^ m, ?_, rfl⟩
      show ((g₀' ^ l ^ m : Gal L) : G) ∈ CyclotomicLayerGaloisGroup L l N
      refine ⟨(g₀' ^ l ^ m).2, ?_⟩
      have := pow_mem_cyc (m := m) ee_ne_zero₄ ee_add_two_le_mul (hΓ hg₀)
      rw [exp_eq N] at this
      simpa [g₀'] using this
    have key : ∀ k : ℤ, x₀ ^ k ∈ Un → (l : ℤ) ∣ k := fun k hk => by
      by_contra hlk
      have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl.out
      obtain ⟨u, v, huv⟩ := IsCoprime.pow_left (m := m) ((Prime.coprime_iff_not_dvd hp).2 hlk)
      apply hx
      have : x₀ = (x₀ ^ ((l : ℤ) ^ m)) ^ u * (x₀ ^ k) ^ v := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ u, mul_comm _ v, huv, zpow_one]
      rw [this]; exact Un.mul_mem (Un.zpow_mem hpow u) (Un.zpow_mem hk v)
    let c : GL (Fin a) (kl l) → kl l := fun x =>
      if h : ∃ k : ℤ, (x₀ ^ k)⁻¹ * x ∈ Un then ((Classical.choose h : ℤ) : kl l) else 0
    have hc : ∀ x (k : ℤ), (x₀ ^ k)⁻¹ * x ∈ Un → c x = k := fun x k hk => by
      have h : ∃ k : ℤ, (x₀ ^ k)⁻¹ * x ∈ Un := ⟨k, hk⟩
      simp only [c, dif_pos h]
      have hk' := Classical.choose_spec h
      have : x₀ ^ (Classical.choose h - k) ∈ Un := by
        have := Un.mul_mem hk (Un.inv_mem hk')
        rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← zpow_neg, ← zpow_add,
          neg_add_eq_sub] at this
      rw [← sub_eq_zero, ← Int.cast_sub, (CharP.intCast_eq_zero_iff (kl l) l _).2 (key _ this)]
    have h1 := hA.adequate₂.1 c (by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
      obtain ⟨k, hk⟩ := hrep g hg
      obtain ⟨k', hk'⟩ := hrep h hh
      rw [hc _ k hk, hc _ k' hk', ← hρ g hg.1 h hh.1, hc _ (k + k')]
      · push_cast; ring
      have := Un.mul_mem (hconj (-k') hk) hk'
      convert this using 1
      rw [hρ g hg.1 h hh.1]
      simp only [zpow_neg, zpow_add, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]) (ρb g₀) ⟨g₀, hg₀, rfl⟩
    rw [hc _ 1 (by show (x₀ ^ (1:ℤ))⁻¹ * x₀ ∈ Un; rw [zpow_one, inv_mul_cancel]; exact Un.one_mem)] at h1
    simp at h1
  intro g hg
  obtain ⟨k, hk⟩ := hrep g hg
  have : ρb g ∈ Un := by
    have := Un.mul_mem (Un.zpow_mem hx₀ k) hk
    rwa [mul_inv_cancel_left] at this
  exact mUn.1 this
end LI.df3
end
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad)
export _root_.PolarisedDeformation.df3 (mem_Gal_cyc)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb) (hR : Res F L T E ρb)
include hR
lemma residualCyclotomic_eq_one_of_mem {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc l)) : D.e g = 1 := by
  have := e_cyc D (n := 1) (g := g) fun z hz => by rw [pow_one]; exact mem_Gal_cyc.1 hg z hz
  simpa using this
lemma ad'_in {g : G} (hg : g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l)) (X : Matrix (Fin a) (Fin a) D.k) :
    D.ad' g X = (D.ρ g).val * X * (D.ρ g)⁻¹.val := by
  rw [D.tw g (cm_sub hR.cm hg.1), residualCyclotomic_eq_one_of_mem D hR hg.2, one_smul, D.inn g hg.1]
lemma rho_one_of {g : G} (hg : g ∈ Gal L) (h1 : ρb g = 1) : D.ρ g = 1 :=
  generalLinearGroup_map_injective₂ D.ι (by rw [map_one]; exact (D.ρ_eq g hg).trans h1)
lemma ad'_triv {g : G} (hg : g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : ρb g = 1)
    (X : Matrix (Fin a) (Fin a) D.k) : D.ad' g X = X := by
  rw [ad'_in D hR hg, rho_one_of D hR hg.1 h1]; simp
lemma ad'_hom {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal F) (X : Matrix (Fin a) (Fin a) D.k) :
    D.ad' (g * h) X = D.ad' g (D.ad' h X) := by
  rw [(setup D hR hR.pos).hom' g hg h hh]; rfl
variable {c : Gal F → Matrix (Fin a) (Fin a) D.k}
  (hc : ∀ g h : Gal F, c (g * h) = c g + D.ad' g (c h))
include hc
lemma cocycle_one_eq_zero₂ : c 1 = 0 := by
  have := hc 1 1
  rw [mul_one] at this
  have h1 : D.ad' ((1 : Gal F) : G) (c 1) = c 1 := by
    rw [show ((1 : Gal F) : G) = 1 from rfl, ad'_triv D hR ⟨(Gal L).one_mem, (Gal _).one_mem⟩
      (hR.ovr.1.one)]
  rw [h1] at this
  simpa using this
lemma adjoint_cocycle_inv (g : Gal F) : D.ad' g (c g⁻¹) = -c g := by
  have := hc g g⁻¹
  rw [mul_inv_cancel, cocycle_one_eq_zero₂ D hR hc] at this
  rw [eq_neg_iff_add_eq_zero, add_comm, ← this]
lemma cocycle_conj_of_residual_eq_one (g h : Gal F) (hh : (h : G) ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : ρb h = 1) :
    c (g * h * g⁻¹) = D.ad' g (c h) := by
  rw [hc, hc, show ((g * h : Gal F) : G) = g * h from rfl, ad'_hom D hR g.2 h.2,
    ad'_triv D hR hh h1, adjoint_cocycle_inv D hR hc]
  abel
lemma cocycle_mul_of_residual_eq_one (g h : Gal F) (hh : (h : G) ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l)) (h1 : ρb h = 1) :
    c (h * g) = c h + c g := by
  rw [hc, ad'_triv D hR hh h1]
end LI.df3
end
section
open scoped Matrix
open Module CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LI.df3
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df3
export _root_.PolarisedDeformation (Ad IsAdequateWithEigenvalues V)
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld}
variable {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} (D : Ad E F L ρb) (hR : Res F L T E ρb)
variable (hA : IsAdequateWithEigenvalues L E ρb) (N : ℕ)
variable {c : Gal F → Matrix (Fin a) (Fin a) D.k}
  (hc : ∀ g h : Gal F, c (g * h) = c g + D.ad' g (c h))
include hR hA hc
theorem exists_trace_projector_cocycle_ne_zero_of_adequate {h₀ : Gal F} (hh₀ : (h₀ : G) ∈ CyclotomicLayerGaloisGroup L l N) (h₀1 : ρb h₀ = 1) (hch : c h₀ ≠ 0) :
    ∃ τ : Gal F, (τ : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ¬ l ∣ orderOf (ρb τ) ∧ ∃ (α : kl l) (e : Matrix (Fin a) (Fin a) (kl l)),
      (ρb τ).val * e = α • e ∧ e * (ρb τ).val = α • e ∧
      (∀ v, (ρb τ).val *ᵥ v = α • v → e *ᵥ v = v) ∧ (e * (c τ).map D.ι).trace ≠ 0 := by
  classical
  let S : Set (GL (Fin a) (kl l)) := ρb '' (Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc l) : Subgroup G)
  let Stab : Submodule (kl l) (Matrix (Fin a) (Fin a) (kl l)) → Prop :=
    fun V => ∀ g ∈ S, ∀ x ∈ V, g.val * x * g⁻¹.val ∈ V
  let V₀ := Submodule.span (kl l) {Z | ∃ h : Gal F, ((h : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ρb h = 1) ∧ Z = (c h).map D.ι}
  have hGL : ∀ {g : G}, g ∈ CyclotomicLayerGaloisGroup L l N → g ∈ Gal L := fun hg => hg.1
  have hst : Stab V₀ := by
    rintro _ ⟨g₁, hg₁, rfl⟩ x hx
    obtain ⟨g, hg, hgx⟩ := im_eq hR hA N g₁ hg₁
    rw [← hgx]
    let g' : Gal F := ⟨g, cm_sub hR.cm (hGL hg)⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, ⟨hh, hh1⟩, rfl⟩ := hx
      refine Submodule.subset_span ⟨g' * h * g'⁻¹, ⟨conj_mem_cyclotomicSubgroup hR g'.2 hh, ?_⟩, ?_⟩
      · show ρb (g * h * g⁻¹) = 1
        rw [hR.ovr.1 _ ((Gal L).mul_mem (hGL hg) hh.1) _ ((Gal L).inv_mem (hGL hg)),
          hR.ovr.1 _ (hGL hg) _ hh.1, hh1, mul_one, hR.ovr.1.inv (hGL hg), mul_inv_cancel]
      · rw [cocycle_conj_of_residual_eq_one D hR hc g' h ⟨hh.1, (cyclotomicLayerGaloisGroup_le N hh).2⟩ hh1, ad'_in D hR (cyclotomicLayerGaloisGroup_le N hg), conj_map D (hGL hg)]
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  have hne : V₀ ≠ ⊥ := by
    intro h0
    have : (c h₀).map D.ι ∈ V₀ := Submodule.subset_span ⟨h₀, ⟨hh₀, h₀1⟩, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    apply hch; ext i j
    have := congrFun (congrFun this i) j
    simpa using this
  have hex : ∃ n, ∃ V : Submodule (kl l) (Matrix (Fin a) (Fin a) (kl l)), V ≤ V₀ ∧ V ≠ ⊥ ∧ Stab V ∧
      finrank (kl l) V = n := ⟨_, V₀, le_rfl, hne, hst, rfl⟩
  obtain ⟨V, hV, hVne, hVst, hVn⟩ := Nat.find_spec hex
  have hmin : ∀ V' ≤ V, Stab V' → V' = ⊥ ∨ V' = V := by
    intro V' hV' hst'
    by_cases h : V' = ⊥
    · left; exact h
    right; apply Submodule.eq_of_le_of_finrank_le hV'
    rw [hVn]; exact Nat.find_min' hex ⟨V', hV'.trans hV, h, hst', rfl⟩
  obtain ⟨σ, ⟨g₁, hg₁, rfl⟩, hord, α, e, -, he1, he2, he3, x, hxV, hx⟩ := hA.adequate₂.2.2 V hVne hVst hmin
  obtain ⟨h, ⟨hh, hh1⟩, hth⟩ : ∃ h : Gal F, ((h : G) ∈ CyclotomicLayerGaloisGroup L l N ∧ ρb h = 1) ∧
      (e * (c h).map D.ι).trace ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let Φ : Matrix (Fin a) (Fin a) (kl l) →ₗ[kl l] kl l :=
      Matrix.traceLinearMap (Fin a) (kl l) (kl l) ∘ₗ LinearMap.mulLeft (kl l) e
    have : V₀ ≤ LinearMap.ker Φ := Submodule.span_le.2 (by
      rintro _ ⟨h, hh, rfl⟩; exact hcon h hh)
    exact hx (this (hV hxV))
  obtain ⟨g₂, hg₂, hg₂e⟩ := im_eq hR hA N g₁ hg₁
  let t₂ : Gal F := ⟨g₂, cm_sub hR.cm (hGL hg₂)⟩
  by_cases h2 : (e * (c t₂).map D.ι).trace ≠ 0
  · exact ⟨t₂, hg₂, by rw [show ((t₂ : Gal F) : G) = g₂ from rfl, hg₂e]; exact hord, α, e,
      by rw [show ((t₂ : Gal F) : G) = g₂ from rfl, hg₂e]; exact he1,
      by rw [show ((t₂ : Gal F) : G) = g₂ from rfl, hg₂e]; exact he2,
      by rw [show ((t₂ : Gal F) : G) = g₂ from rfl, hg₂e]; exact he3, h2⟩
  push Not at h2
  have hρτ : ρb ((h * t₂ : Gal F) : G) = ρb g₁ := by
    show ρb (h * g₂) = _
    rw [hR.ovr.1 _ hh.1 _ (hGL hg₂), hh1, one_mul, hg₂e]
  refine ⟨h * t₂, (CyclotomicLayerGaloisGroup L l N).mul_mem hh hg₂, by rw [hρτ]; exact hord, α, e, by rw [hρτ]; exact he1,
    by rw [hρτ]; exact he2, by rw [hρτ]; exact he3, ?_⟩
  rw [cocycle_mul_of_residual_eq_one D hR hc t₂ h ⟨hh.1, (cyclotomicLayerGaloisGroup_le N hh).2⟩ hh1, Matrix.map_add D.ι (map_add D.ι), Matrix.mul_add,
    Matrix.trace_add, h2, add_zero]
  exact hth
end LI.df3
end
end RankTwoModularityLifting
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace RankTwoModularityLifting.LI.df4
open _root_.PolarisedDeformation _root_.PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l} {F L : Fld} {ρb : Rep a (kl l)}
  {T : Finset (Ideal Zb)} (D : Ad E F L ρb)

theorem ρ_hom (hR : Res F L T E ρb) : IsHom (Gal L) D.ρ := IsHom.of_push D.ι.injective hR.ovr.1 D.ρ_eq
theorem residualRep_smooth (hR : Res F L T E ρb) : Sm (Gal L) D.ρ :=
  smooth_of_smooth_pair hR.ovr.2.1 hR.ovr.2.1 fun _ hg h _ => ρ_one D hg (h hg)
theorem K_lift (hR : Res F L T E ρb) {H} (hH : H ≤ Gal L) :
    IsLift E H ρb (maximalIdeal (ResidueFieldObject D).R) (A := (ResidueFieldObject D).R) D.ρ :=
  lift_of D hH (fun x hx y hy => ρ_hom D hR x (hH hx) y (hH hy))
    (smooth_of_smooth_pair (residualRep_smooth D hR) (residualRep_smooth D hR) fun _ hg h _ => h (hH hg)) fun _ _ => rg_residueFieldObject D _
theorem residualRep_irreducible (hR : Res F L T E ρb) : Irr (Gal L) ρb := fun V h => hR.irr V fun g hg => h g hg.1
theorem schur_k (hS : _root_.PolarisedDeformation.D.Schur) (hR : Res F L T E ρb) (X : Matrix (Fin a) (Fin a) D.k)
    (h : ∀ g ∈ Gal L ⊓ Gal (cyc l), D.ad g X = X) : ∃ c : D.k, X = c • 1 := by
  obtain ⟨c, hc⟩ := (hS l a E _ ρb (ResidueFieldObject D) D.ρ hR.fd hR.pos hR.irr (K_lift D hR inf_le_left)).1 X
    fun g hg => by
      have := h g hg
      rw [D.inn g hg.1, Units.mul_inv_eq_iff_eq_mul] at this
      exact this.symm
  exact ⟨c, hc.trans (Matrix.smul_one_eq_diagonal c).symm⟩
theorem ρ_unr {D : Ad E F L ρb} (hR : Res F L T E ρb) {P : Ideal Zb} (hP : P.IsMaximal) (ho : GreenbergWilesCohomology.Out F T P) {g}
    (hg : g ∈ Ine P ⊓ Gal L) : D.ρ g = 1 := ρ_one D hg.2 (hR.unr P hP ho (fun i => i.elim0) g hg)

section
variable {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B]
noncomputable abbrev ps (E : Cf l) (a : ℕ) (A : Type) [CommRing A] [Algebra (OE E) A] : G →* Aˣ :=
  chi E (2 * (a - 1)) A
theorem ps_val (g : G) : (ps E a A g).val = algebraMap _ _ (integralCyclotomicChar E g) ^ (a - 1) := by
  rw [chi_val]; congr 1; omega
theorem gm_ps (f : A →ₐ[OE E] B) (r : Rep a A) (g) :
    gm (f : A →+* B) (tw (ps E a A) r g) = tw (ps E a B) (push (f : A →+* B) r) g := by
  ext i j
  change f ((tw (ps E a A) r g).val i j) = _
  simp [tw_val, ps_val, push_val]
end

theorem base_rel {s : G} (X : GL (Fin a) D.k) {g h : G} (e : s * h * s⁻¹ = g)
    (eh : h = s * g * s⁻¹)
    (h1 : D.e h ^ (a - 1) • ((D.ρ (s * h * s⁻¹)).val * X.val * (D.ρ h).valᵀ) = X.val) :
    X * θ (D.ρ h) * X⁻¹ = tw (ps E a _) D.ρ g := by
  rw [mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  have : ps E a D.k h = ps E a D.k g := by rw [eh]; simp
  rw [Units.val_mul, Units.val_mul, θ_inv, tw_val, ← this, ps_val, ← e_eq, Matrix.smul_mul,
    Matrix.smul_mul]
  rw [e] at h1
  exact h1.symm

variable {D} [Finite D.k]
theorem Y_I {s : G} (X : GL (Fin a) D.k) (h2 : ∀ W, D.ad s W = -(X.val * Wᵀ * X⁻¹.val)) (W) :
    gm (il D : D.k →+* (DualNumberObject D).R) X * θ (I0 D W) * (gm (il D : D.k →+* (DualNumberObject D).R) X)⁻¹ =
      I0 D (D.ad s W) := by
  have e : θ (I0 D W) = (S0 D).I (fun _ => -Wᵀ) := (S0 D).th_I true fun _ => W
  rw [e, (S0 D).conj_I, gm_rho_gm_il, h2, I0]
  congr 1; funext _
  simp

theorem conj_dualNumber_deformation {g} (hg : g ∈ Gal L) {r : Rep a (DualNumberObject D).R} {X} (h : r g = I0 D X * ρ0 D g) (z) :
    cj (I0 D z) r g = I0 D (z + X - D.ad g z) * ρ0 D g := by
  rw [cj, h, sub_eq_add_neg, I0_add, I0_add, ← map_neg, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    ← ρ0_conj D hg, I0_neg]

theorem exists_adjoint_cocycle_conj_eq_add_coboundary (hS : _root_.PolarisedDeformation.D.Schur) (hR : Res F L T E ρb) {s : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal L)
    (ss : s * s = 1) (X : GL (Fin a) D.k)
    (h1 : ∀ g ∈ Gal L, D.e g ^ (a - 1) • ((D.ρ (s * g * s⁻¹)).val * X.val * (D.ρ g).valᵀ) = X.val)
    (h2 : ∀ W, D.ad s W = -(X.val * Wᵀ * X⁻¹.val)) {r : Rep a (DualNumberObject D).R}
    (hl : IsLift E (Gal L) ρb (maximalIdeal _) r)
    (hp : Pol F L (fun g => algebraMap _ (DualNumberObject D).R (integralCyclotomicChar E g)) r)
    {c : G → Matrix (Fin a) (Fin a) D.k} (hc : ∀ g ∈ Gal L, r g = I0 D (c g) * ρ0 D g) :
    ∃ z, ∀ g ∈ Gal L, D.ad s (c (s * g * s⁻¹)) = z + c g - D.ad g z := by
  have n := fun g => nml hR.cm (g := g) hs
  have c2 : ∀ g, s * (s * g * s⁻¹) * s⁻¹ = g := fun g => by
    rw [inv_eq_of_mul_eq_one_left ss, ← mul_assoc, ← mul_assoc, ss, one_mul, mul_assoc, ss, mul_one]
  let Y := gm (il D : D.k →+* (DualNumberObject D).R) X
  let t' : Rep a (DualNumberObject D).R := fun g => Y * θ (r (s * g * s⁻¹)) * Y⁻¹
  have ht : ∀ g ∈ Gal L, t' g = I0 D (D.ad s (c (s * g * s⁻¹))) * tw (ps E a _) (ρ0 D) g := fun g hg => by
    have b := congrArg (gm (il D : D.k →+* (DualNumberObject D).R)) (base_rel D X (c2 g) rfl (h1 _ (n g hg)))
    rw [map_mul, map_mul, map_inv] at b
    have b2 := gm_ps (il D) D.ρ g
    rw [← Y_I X h2]
    simp only [t']
    rw [hc _ (n g hg), map_mul]
    change _ = _ * tw (ps E a _) (push (il D : D.k →+* (DualNumberObject D).R) D.ρ) g
    rw [← b2, ← b]
    change _ = _ * (Y * θ (ρ0 D (s * g * s⁻¹)) * Y⁻¹)
    simp only [Y]
    group
  have cs := smooth_chi (E := E) (a := 2 * (a - 1)) (l_pow (maximalIdeal_DE_sq_eq_bot D))
  have th : IsHom (Gal L) r := hl.hom
  have hl' : IsLift E (Gal L) ρb (maximalIdeal (DualNumberObject D).R) (tw (ps E a _)⁻¹ t') := by
    refine lift_of D le_rfl (tw_hom _ fun x hx y hy => ?_) (smooth_twist (smooth_inv_character cs) ?_) fun g hg => ?_
    · simp only [t']
      rw [show s * (x * y) * s⁻¹ = s * x * s⁻¹ * (s * y * s⁻¹) by group, th _ (n x hx) _ (n y hy),
        map_mul]; group
    · have := smooth_conj₂ (sm_of_cont_of_pow_eq_bot (maximalIdeal_DE_sq_eq_bot D) hl.cont) s n
      exact smooth_of_smooth_pair this this fun g hg h _ => by simp [t', h hg]
    · have e1 : rg D (DualNumberObject D) (t' g) = tw (ps E a _) D.ρ g := by
        rw [ht g hg, map_mul, (one_iff D).1 (I0_one D _), one_mul, gm_ps, tw, tw]
        exact congrArg _ (gm_rho_gm_il D _)
      have e2 := gm_ps (res D (DualNumberObject D)) (tw (ps E a _)⁻¹ t') g
      rw [tw_tw] at e2
      exact mul_left_cancel (e2.symm.trans e1)
  have htr : ∀ g ∈ Gal L, (tw (ps E a _)⁻¹ t' g).val.trace = (r g).val.trace := fun g hg => by
    have := hp s hs hs' _ (inv_mem hg)
    beta_reduce at this
    rw [inv_inv, show s * g⁻¹ * s⁻¹ = (s * g * s⁻¹)⁻¹ by group, LocalLiftingRing.IsHom.inv th (n g hg), ← ps_val] at this
    rw [tw_val, Matrix.trace_smul, ← this, MonoidHom.inv_apply, ← map_inv]
    simp only [t', Units.val_mul]
    rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul, θ_val, Matrix.trace_transpose]
    rfl
  obtain ⟨β, hβ, h3⟩ := (hS l a E _ ρb (DualNumberObject D) r hR.fd hR.pos (residualRep_irreducible hR) hl).2.2 _ hl' htr
  obtain ⟨z, rfl⟩ := I0_ex D hβ
  refine ⟨z, fun g hg => I0_inj D (mul_right_cancel (b := ρ0 D g) ?_)⟩
  have e : t' g = sc (ps E a _ g) * cj (I0 D z) r g := by
    rw [← h3 g hg]
    exact congrFun (tw_tw (ps E a _) t').symm g
  rw [ht g hg, tw, ← mul_assoc, sc_comm, mul_assoc, mul_right_inj, conj_dualNumber_deformation hg (hc g hg)] at e
  exact e

omit [Finite D.k] in
theorem anti (hS : _root_.PolarisedDeformation.D.Schur) (hR : Res F L T E ρb) {s : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal L)
    (ad2 : ∀ m, D.ad s (D.ad s m) = m) {z : Matrix (Fin a) (Fin a) D.k}
    (hw : ∀ g ∈ Gal L, D.ad g (z + D.ad s z) = z + D.ad s z) : D.ad s z = -z := by
  obtain ⟨μ, hμ⟩ := schur_k D hS hR _ fun g hg => hw g hg.1
  have e1 : D.ad s (z + D.ad s z) = z + D.ad s z := by rw [map_add, ad2, add_comm]
  rw [hμ, map_smul, ad_one' hs hs', smul_neg] at e1
  have ha := hR.pos
  have e2 : -μ = μ := by simpa using congrFun (congrFun e1 ⟨0, ha⟩) ⟨0, ha⟩
  have hl0 : (l : D.k) = 0 := by
    have h : (l : (ResidueFieldObject D).R) = 0 := by simpa using l_pow (A := ResidueFieldObject D) (maximalIdeal_Kc_pow_one_eq_bot D)
    rw [← map_natCast (res D (ResidueFieldObject D)) l, h, map_zero]
  obtain ⟨m, hm⟩ := (Fact.out : l.Prime).odd_of_ne_two hR.two
  have e3 : (2 : D.k) * μ = 0 := by linear_combination -e2
  have e4 : μ = 0 := by
    have h3 : (l : D.k) = ((2 * m + 1 : ℕ) : D.k) := congrArg Nat.cast hm
    push_cast at h3
    rw [hl0] at h3
    linear_combination (-(m : D.k)) * e3 - μ * h3
  rw [e4, zero_smul] at hμ
  exact eq_neg_of_add_eq_zero_right hμ

def aff {k M : Type} [Field k] [AddCommGroup M] [Module k M] (u : M) (A : M ≃ₗ[k] M) : Equiv.Perm M :=
  A.toEquiv.trans (Equiv.addLeft u)
section
variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]
theorem aff_apply (u : M) (A : M ≃ₗ[k] M) (x) : aff u A x = u + A x := rfl
theorem aff_mul (u v : M) (A B : M ≃ₗ[k] M) : aff u A * aff v B = aff (u + A v) (A * B) :=
  Equiv.ext fun x => by
    rw [Equiv.Perm.mul_apply, aff_apply, aff_apply, aff_apply, map_add, add_assoc]; rfl
end

theorem exists_cocycle_extending_deformation (hS : _root_.PolarisedDeformation.D.Schur) (hR : Res F L T E ρb) (hA : IsHom (Gal F) D.ad)
    {r : Rep a (DualNumberObject D).R} (hl : IsLift E (Gal L) ρb (maximalIdeal _) r)
    (hp : Pol F L (fun g => algebraMap _ (DualNumberObject D).R (integralCyclotomicChar E g)) r) :
    ∃ c : Gal F → Matrix (Fin a) (Fin a) D.k, c ∈ GreenbergWilesCohomology.Z1 F D.ad ∧
      ∀ g : Gal F, g.1 ∈ Gal L → r g = I0 D (c g) * ρ0 D g := by
  classical
  obtain ⟨s, hs, hs', ss⟩ := conj_ex hR.cm
  obtain ⟨X, h1, h2⟩ := D.out s hs hs'
  have le := Gal_anti hR.cm.le
  have n := fun g => nml hR.cm (g := g) hs
  have c2 : ∀ g, s * (s * g * s⁻¹) * s⁻¹ = g := fun g => by
    rw [inv_eq_of_mul_eq_one_left ss, ← mul_assoc, ← mul_assoc, ss, one_mul, mul_assoc, ss, mul_one]
  have ex : ∀ g : G, ∃ X, g ∈ Gal L → r g = I0 D X * ρ0 D g := fun g => by
    by_cases hg : g ∈ Gal L
    · obtain ⟨Y, hY⟩ := I0_ex D (u := r g * (ρ0 D g)⁻¹) ((one_iff D).2 (by
        rw [map_mul, map_inv, lift_red D le_rfl hl hg, show rg D (DualNumberObject D) (ρ0 D g) = D.ρ g from gm_rho_gm_il D _,
          mul_inv_cancel]))
      exact ⟨Y, fun _ => mul_inv_eq_iff_eq_mul.1 hY⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose c hc using ex
  obtain ⟨z, hz⟩ := exists_adjoint_cocycle_conj_eq_add_coboundary hS hR hs hs' ss X h1 h2 hl hp hc
  have ad1 : D.ad 1 = 1 := by
    have := hA 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_left_cancel (a := D.ad 1) (by rw [mul_one]; exact this.symm)
  have ad2 : D.ad s * D.ad s = 1 := by rw [← hA s hs s hs, ss, ad1]
  have ad2' : ∀ m, D.ad s (D.ad s m) = m := fun m => LinearEquiv.congr_fun ad2 m
  have ac : ∀ g ∈ Gal L, D.ad (s * g * s⁻¹) * D.ad s = D.ad s * D.ad g := fun g hg => by
    rw [← hA _ (le (n g hg)) _ hs, ← hA s hs _ (le hg), inv_mul_cancel_right]
  have hρ := ρ_hom D hR
  have cg : ∀ x ∈ Gal L, ∀ y ∈ Gal L, c (x * y) = c x + D.ad x (c y) := fun x hx y hy => by
    have e := hl.hom x hx y hy
    rw [hc _ (mul_mem hx hy), hc x hx, hc y hy, ρ0, push, hρ x hx y hy, map_mul, mul_assoc (I0 D _),
      ← mul_assoc _ (I0 D (c y)), ← push, ← push, ← ρ0, ρ0_conj D hx, ← mul_assoc (I0 D (c x)),
      ← mul_assoc (I0 D (c x)), ← I0_add, mul_assoc (I0 D (_ + _))] at e
    exact I0_inj D (mul_right_cancel e)
  have hs1 : ∀ g ∈ Gal L, D.ad s (c g) = z + c (s * g * s⁻¹) - D.ad (s * g * s⁻¹) z := fun g hg => by
    have := hz _ (n g hg); rwa [c2] at this
  have hz2 : D.ad s z = -z := anti hS hR hs hs' ad2' fun g hg => by
    have A := hz g hg
    have B := congrArg (D.ad s) (hs1 g hg)
    have C : D.ad s (D.ad (s * g * s⁻¹) z) = D.ad g (D.ad s z) := by
      have := ac _ (n g hg); rw [c2] at this
      exact (LinearEquiv.congr_fun this z).symm
    rw [ad2', map_sub, map_add, A, C] at B
    rw [map_add]
    linear_combination (norm := abel_nf) B
  let t : G → Equiv.Perm (Matrix (Fin a) (Fin a) D.k) := fun g => aff (c g) (D.ad g)
  let j : Equiv.Perm (Matrix (Fin a) (Fin a) D.k) := aff (-z) (D.ad s)
  have ht : IsHom (Gal L) t := fun x hx y hy => by
    simp only [t]; rw [aff_mul, cg x hx y hy, hA x (le hx) y (le hy)]
  have jj : j * j = 1 := by
    simp only [j]; rw [aff_mul, ad2, map_neg, hz2, neg_neg, neg_add_cancel]
    exact Equiv.ext fun x => by simp [aff_apply]
  have hj : ∀ g ∈ Gal L, j * t g * j⁻¹ = t (s * g * s⁻¹) := fun g hg => by
    rw [mul_inv_eq_iff_eq_mul]; simp only [j, t]
    rw [aff_mul, aff_mul, ac g hg, hs1 g hg, map_neg]; congr 1; abel
  have H := ext_hom hR.cm hs hs' ss jj ht hj
  let e := ext L s j t
  have form : ∀ g ∈ Gal F, e g = aff (e g 0) (D.ad g) := fun g hg => by
    by_cases hg' : g ∈ Gal L
    · simp only [e, ext, hg', if_true, t]
      exact Equiv.ext fun x => by simp [aff_apply]
    · have h3 : D.ad (g * s) * D.ad s = D.ad g := by
        rw [← hA _ (mul_mem hg hs) _ hs, mul_assoc, ss, mul_one]
      simp only [e, ext, hg', if_false, t, j]
      rw [aff_mul, h3]
      exact Equiv.ext fun x => by simp [aff_apply]
  have ee : ∀ g ∈ Gal L, e g 0 = c g := fun g hg => by simp [e, ext, hg, t, aff_apply]
  refine ⟨fun g => e g 0, ⟨fun g h => ?_, ?_⟩, fun g hg => by
    beta_reduce; rw [ee g hg]; exact hc g hg⟩
  · have h4 : e (g.1 * h.1) = e g.1 * e h.1 := H g g.2 h h.2
    change e (g.1 * h.1) 0 = _
    rw [h4, Equiv.Perm.mul_apply]
    exact Equiv.congr_fun (form _ g.2) _
  · have h0 : Sm (Gal L) fun g => (r g, D.ρ g) := smooth_of_smooth_pair (sm_of_cont_of_pow_eq_bot (maximalIdeal_DE_sq_eq_bot D) hl.cont) (residualRep_smooth D hR)
      fun g hg h h' => Prod.ext (h hg) (h' hg)
    obtain ⟨N, fN, hN⟩ : Sm (Gal F) fun g => I0 D (e g 0) := smooth_gal_of_smooth_gal_cm hR.cm h0 fun g hg h => by
      have h1 := Prod.ext_iff.1 h
      have e1 := hc g hg
      rw [show r g = 1 from h1.1, ρ0, push, show D.ρ g = 1 from h1.2, map_one, mul_one] at e1
      rw [ee g hg]; exact e1.symm
    exact ⟨N, fN, fun g hg => I0_inj D ((hN g g.2 hg).trans (I0_zero D).symm)⟩
end RankTwoModularityLifting.LI.df4
end
