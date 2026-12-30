import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.FiniteValues
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.PrincipalSeries
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.ThetaOperator
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Theta
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op
open Ch _root_.ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {𝔰 : Stage Q K F}
  [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ]
  [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A]

namespace BoundedChains
variable {K : Type} [Field K] [NumberField K] (X : Side p K) (N : ℕ) (R : Type) [CommRing R] (S : Set (Pl K)) (𝒜 : Set (Pos K))

abbrev Ops := ∀ (W : Type) [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)), Module.End R (X.sys (coef S (cong p K N) π) 𝒜).Ch

variable {X N R S 𝒜} (T : Ops X N R S 𝒜)

def Ops.Natural : Prop := ∀ (W W' : Type) [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] (π π') (w : W →ₗ[R] W'),
  (∀ f ∈ coef S (cong p K N) π, w ∘ f ∈ coef S (cong p K N) π') → ∀ x, T W' π' (Sys.map _ _ id (w ∘ ·) x) = Sys.map _ _ id (w ∘ ·) (T W π x)

def Ops.Far (M : ℕ) : Prop := ∃ T' H : Ops X N R S 𝒜, T'.Natural ∧ H.Natural ∧ ∀ (W : Type) [AddCommGroup W] [Module R W] (π),
  IsHom 0 (T' W π) ∧ Bdd X M _ ≤ (T' W π).ker ∧ Deg 1 (H W π) ∧ ∀ x, T W π x - T' W π x = d (H W π x) + H W π (d x)

theorem cls_comp {Y Z : Type} {la : (Af K)ˣ → Y} (h : IsClassFn S la) (f : Y → Z) : IsClassFn S (f ∘ la) :=
  ⟨h.1.comp f, fun x u => congrArg f (h.2 x u), fun x u m => congrArg f (h.3 x u m)⟩
end BoundedChains

open TestVectors₂ in
theorem Stage.Twist.exists_kill (τ : 𝔰.Twist Λ A) (int : ∀ x, (τ.ψ x).val ∈ Set.range (algebraMap Λ A)) (X : Side p K) (N : ℕ) [NeZero N] (n : ℕ) {M : ℕ} (ne : M ≠ 0) :
    ∃ B : Submodule Λ A, B.FG ∧
    ∀ T, τ.IsGlobal T → ∀ la : (Af K)ˣ → Λ, IsClassFn T la → (∀ x, ∀ g ∈ cong (p ^ n) K 1, la (x * part (wild p K) g.det) = la x) →
    ∀ (R : Type) [CommRing R] (ℓ : A →+ R), (∀ b ∈ B, ℓ b = 0) → ∀ S ⊆ T, ∀ 𝒜, 𝒜 = ∅ ∨ 𝒜 = .univ →
      BoundedChains.Ops.Far (X := X) (S := S) (𝒜 := 𝒜) (fun _ _ _ _ => coeff X T (τ.ker X N) (algebraMap Λ A ∘ la * τ.tame) ℓ _) M := by
  have ct : Continuous (Matrix.GeneralLinearGroup.det : GA K N →* _) := continuous_of_val Units.continuous_val.matrix_det
  obtain ⟨M', ne', sm⟩ := hasBasis_cong.eventually_iff.1 (((ct.tendsto' 1 1 (map_one _)).eventually (BoundedChains.ev_det (NeZero.ne (p ^ n)))).and (BoundedChains.cong_nhds ne))
  have : NeZero M' := ⟨ne'⟩
  obtain ⟨c, pre, plain⟩ := exists_plain_le N τ X
  obtain ⟨B, fg, mem⟩ := BoundedChains.exists_bound M' pre fun x => by have := int (part (wild p K) (princ x))⁻¹; rwa [map_inv] at this
  refine ⟨B, fg, fun T gl la cl inv R _ ℓ z S le 𝒜 hA => ?_⟩
  have ze : IsZeta X T _ (τ.ker X N) _ := τ.isZeta N X gl (BoundedChains.cls_comp cl (algebraMap Λ A))
  obtain ⟨H, hH⟩ := plain S T le gl.1 _ ze.cls R ℓ 𝒜 hA
  have hc := isCoc_plain gl.1 pre.1
  have ts {W : Type} [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) :
      IsTest X T ∅ (cong p K N) (coeffTest (algebraMap Λ A ∘ la * τ.tame) ℓ .id) (chi τ.χ) (coef S (cong p K N) π) (coef S (cong p K N) π) := by
    rw [BorelIwasawa.coef_enlarge le isLv_congruence_group]; exact isTest_coeff X ze.lev ze.cls ℓ _
  refine ⟨fun _ _ _ _ => TestVectors₂.op X T ∅ (cong p K N) (fun s => c (s.map (filteredMapsVertex k))) (coeffTest (algebraMap Λ A ∘ la * τ.tame) ℓ .id) _ _, H,
    fun W W' _ _ _ _ π π' w m x => ?_, fun W W' _ _ _ _ π => (hH W π).2.2 W', fun W _ _ π =>
    ⟨(ts π).isHom hA hc, BoundedChains.bdd_mono (fun _ m => (sm m).2) _ |>.trans (BoundedChains.bdd_le_ker ze.lev (ts π) hA hc.1 (fun u mu wu x => ?_) fun r Y t i x => z _ ?_), (hH W π).1, (hH W π).2.1⟩⟩
  · beta_reduce
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s f mf =>
    rw [TestVectors₂.map_of (isMap_pt w m) mf, (ts π).op_of hA hc.1 mf, (ts π').op_of hA hc.1 (m f mf), funext (coeffTest_map _ ℓ .id .id w f (w ∘ f) fun _ => rfl)]
    exact ((ts π).natural hc.1 mf w.toAddMonoidHom (Sys.map _ _ id (w ∘ ·)).toAddMonoidHom (fun _ => Sys.of_zero) fun _ _ => TestVectors₂.map_of (isMap_pt w m)).symm
  · obtain ⟨g, mg, e⟩ := (sm mu).1
    rw [← wu, det_part, ← e]
    simp [inv x g mg, tame, part_part]
  · obtain ⟨y, e⟩ := int (part (wild p K)ᶜ x)
    have := B.smul_mem (la x * y) (mem T ze.lev.wild (KernelFaces.invOn_le gl.lt) (r.map (filteredMapsVertex k)) Y t i)
    rwa [Algebra.smul_def, map_mul, e] at this

end ArtinAllFields.EF.Op
