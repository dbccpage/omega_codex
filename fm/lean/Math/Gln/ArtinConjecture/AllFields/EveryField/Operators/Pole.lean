import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.ThetaCoefficient
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.Main
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op
open CategoryTheory MonoidalCategory
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A : Type} [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A]

set_option maxHeartbeats 800000 in
theorem Stage.Twist.exists_pole (τ : 𝔰.Twist Λ A) (int : ∀ x, (τ.ψ x).val ∈ Set.range (algebraMap Λ A)) (X : Side p K) (N : ℕ) [NeZero N] (n : ℕ) :
    ∃ B : Submodule Λ A, B.FG ∧
    ∀ T, τ.IsGlobal T → ∀ la : (Af K)ˣ → Λ, IsClassFn T la → (∀ x, ∀ g ∈ cong (p ^ n) K 1, la (x * part (wild p K) g.det) = la x) →
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], (p : R) ^ n = 0 → ∀ δ : Fin N → (Af K)ˣ →* Rˣ, (∀ i, ∀ g ∈ cong (p ^ n) K 1, δ i (part (wild p K) g.det) = 1) →
    ∀ ℓ : A →+ R, (∀ b ∈ B, ℓ b = 0) → ∀ S, IsLev p S → S ⊆ T → ∀ 𝒜 : Set (Pos K), 𝒜 = ∅ ∨ 𝒜 = .univ →
    (∀ (W : Type) [AddCommGroup W] [Module R W],
      Ch.Htpy R 0 (coeff X T (τ.ker X N) (algebraMap Λ A ∘ la * τ.tame) ℓ (X.sys (coef S (cong p K N) (X.principalSeriesAt W S δ)) 𝒜)) 0) ∧
    ∃ H : ∀ V : Rep.{0} R (GA K N), Module.End R (Sh.sysOf X S (Sh.idRel N R S) (Sh.ps X (wild p K) δ ⊗ V) 𝒜).Ch, ∀ V, Sh.IsMod (wild p K)ᶜ V → Deg 1 (H V) ∧
      (∀ x, coeff X T (τ.ker X N) (algebraMap Λ A ∘ la * τ.tame) ℓ _ x = d (H V x) + H V (d x)) ∧ ∀ V', Sh.IsMod (wild p K)ᶜ V' → ∀ (φ : V ⟶ V') x,
        H V' (Sys.map _ _ id ((Sh.ps X (wild p K) δ ◁ φ).hom ∘ ·) x) = Sys.map _ _ id ((Sh.ps X (wild p K) δ ◁ φ).hom ∘ ·) (H V x) := by
  obtain ⟨n', ne, cond⟩ := BoundedChains.exists_cond N n X
  obtain ⟨M, ne, ret⟩ := BoundedChains.exists_ret X (B := Sh.Par.noBlk N K) (Set.empty_subset _) ne
  obtain ⟨B, fg, far⟩ := τ.exists_kill int X N n ne
  refine ⟨B, fg, fun T gl la cl inv R _ _ nil δ hδ ℓ z S lev le 𝒜 hA => ?_⟩
  obtain ⟨T', H, nT, nH, h⟩ := far T gl la cl inv R ℓ z S le 𝒜 hA
  replace cond := cond R nil δ hδ
  have key {W W₀ : Type} [AddCommGroup W] [Module R W] [AddCommGroup W₀] [Module R W₀] {π} {e : W →ₗ[R] W₀}
      (c : BoundedChains.IsCut p (BoundedChains.stab p (Sh.Par.noBlk N K)) n' (coef S (cong p K N) π) e) : ∃ G : Module.End R (X.sys (coef S (cong p K N) π) 𝒜).Ch, Deg 1 G ∧
      (∀ x, coeff X T (τ.ker X N) (algebraMap Λ A ∘ la * τ.tame) ℓ _ x = d (G x) + G (d x)) ∧
      ∀ x, ∀ᶠ m in .atTop, G x = H W π x + T' W π (BoundedChains.ret X (BoundedChains.stab p (Sh.Par.noBlk N K)) _ e 𝒜 m x) := by
    obtain ⟨hom, kill, deg, eq⟩ := h W π
    obtain ⟨G, dG, eG, lim⟩ := (ret c hA).null hom kill
    refine ⟨H W π + G, fun _ _ m => add_mem (deg m) (dG m), fun x => ?_, fun x => (lim x).mono fun _ => congrArg (H W π x + ·)⟩
    rw [sub_eq_iff_eq_add.1 (eq x), eG, LinearMap.add_apply, LinearMap.add_apply, _root_.map_add, add_add_add_comm]
  refine ⟨fun W _ _ => (key (BoundedChains.isCut_coef_flagged lev cond)).imp fun _ k => ⟨k.1, fun x => (sub_zero _).trans (k.2.1 x)⟩, ?_⟩
  choose! G deg eq lim using fun V hV => key (BoundedChains.isCut_ps V lev cond hV)
  refine ⟨G, fun V hV => ⟨deg V hV, eq V hV, fun V' hV' φ x => ?_⟩⟩
  have mp := Sh.isMap_sysOf X S (Sh.idRel N R S) (Sh.ps X (wild p K) δ ◁ φ) (subset_refl 𝒜)
  obtain ⟨m, a, b⟩ := ((lim V hV x).and (lim V' hV' (Sys.map _ _ id ((Sh.ps X (wild p K) δ ◁ φ).hom ∘ ·) x))).exists
  have ov : BoundedChains.valAt X δ V' 1 ∘ₗ (Sh.ps X (wild p K) δ ◁ φ).hom.toLinearMap = φ.hom.toLinearMap ∘ₗ BoundedChains.valAt X δ V 1 :=
    TensorProduct.ext' fun f v => (φ.hom.toLinearMap.map_smul (f.1 1) v).symm
  rw [a, b, _root_.map_add]
  refine congrArg₂ (· + ·) (nH _ _ _ _ (Sh.ps X (wild p K) δ ◁ φ).hom.toLinearMap (fun _ => TestVectors₂.map_mem mp) x)
    (.trans (congrArg _ ?_) (nT _ _ _ _ (Sh.ps X (wild p K) δ ◁ φ).hom.toLinearMap (fun _ => TestVectors₂.map_mem mp) _))
  exact BoundedChains.ret_nat X (Set.empty_subset _) (BoundedChains.isCut_ps V lev cond hV) (BoundedChains.isCut_ps V' lev cond hV') hA hA _ φ.hom.toLinearMap.toAddMonoidHom (fun _ => TestVectors₂.map_mem mp)
    (fun f _ a => LinearMap.congr_fun ov (f a)) (Sys.map _ _ id _).toAddMonoidHom (fun _ _ => TestVectors₂.map_of mp) m x

end ArtinAllFields.EF.Op
