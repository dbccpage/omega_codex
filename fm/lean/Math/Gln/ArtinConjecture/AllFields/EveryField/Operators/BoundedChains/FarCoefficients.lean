import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.ThetaCoefficient
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Zeta
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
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

open CategoryTheory Sh

set_option maxHeartbeats 600000 in
omit [Fact (7 ≤ p)] in
theorem BoundedChains.isFar_of {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S} {N n : ℕ} (Z : Oper N R X S) (T : ∀ 𝒜, BoundedChains.Ops X N R S 𝒜)
    (e : ∀ C, Z.ch C = T C.A C.W C.π) (h : ∀ 𝒜, 𝒜 = ∅ ∨ 𝒜 = .univ → (T 𝒜).Far (p ^ n)) : BlockPoles.IsFar n Z := fun 𝒜 hA => by
  obtain ⟨T', H, nT, nH, h⟩ := h 𝒜 hA
  choose hom kill deg eq using fun V : Rep.{0} R (GA K N) => h V (indSub (idRel N R S) V)
  have su : X.IsSupp S 𝒜 := by obtain rfl | rfl := hA <;> exact fun _ h _ _ => h
  have dg (V) : IsDifferentialGraded R (sysOf X S (idRel N R S) V 𝒜).Ch := X.valid_sys.isDifferentialGraded₂
  have mp {V V'} (φ : V ⟶ V') := isMap_sysOf X S (idRel N R S) φ (subset_refl 𝒜)
  have vm {V V'} (φ : V ⟶ V') {i} := (dg V).val_toHom (i := i) (dg V') ((mp φ).isHom X.valid_sys X.valid_sys)
  have vt (V) {i} := (dg V).val_toHom (i := i) (dg V) (hom V)
  choose t ht using fun V => ExactFreeChains.exists_homotopy (dg V) (a := Z.on _ 𝒜 - (dg V).toHom (dg V) (T' _ _)) (deg V) fun i x => by
    rw [← eq, ← vt, Oper.on, dif_pos su]
    exact congrArg (· - _) ((Z.chainMap_val ⟨V, _, 𝒜, su⟩ i x).symm.trans (LinearMap.congr_fun (e _) _))
  refine ⟨⟨fun V => (dg V).toHom (dg V) (T' _ _), fun V V' φ => ?_⟩, ⟨fun V => Homotopy.equivSubZero.symm (t V), fun V V' φ i j => ?_⟩,
    fun V i x s f m sm ex => (dg V).val_injective ((vt V x).trans (kill V ?_))⟩
  · ext i x
    exact (dg V').val_injective ((vt V' _).trans ((congrArg _ (vm φ x)).trans ((nT _ _ _ _ φ.hom.toLinearMap (fun _ => TestVectors₂.map_mem (mp φ)) _).trans
      ((vm φ _).trans (congrArg _ (vt V x))).symm)))
  · by_cases r : j + 1 = i
    · ext x
      exact (dg V').val_injective ((ht V' i j r _).trans ((congrArg _ (vm φ x)).trans ((nH _ _ _ _ φ.hom.toLinearMap (fun _ => TestVectors₂.map_mem (mp φ)) _).trans
        ((vm φ _).trans (congrArg _ (ht V i j r x))).symm)))
    · rw [Homotopy.zero _ i j r, Homotopy.zero _ i j r, Limits.comp_zero, Limits.zero_comp]
  rw [ex]
  obtain _ | ⟨j, s⟩ := s; · simp
  refine Submodule.subset_span ⟨_, _, BorelIwasawa.coef_left m _, (sysOf X S _ V 𝒜).isCo_of.inv j.g⁻¹ _ f m (BorelIwasawa.coef_left m _), fun u mu wu => ?_⟩
  obtain ⟨fr, fix⟩ := sm j (.head _) _ (BoundedChains.conj_wild wu (X.emb j.g⁻¹)) (by simpa [mul_assoc] using mu)
  refine ⟨fun a => by simpa [mul_assoc] using fix (X.emb j.g * a), List.forall_mem_map.2 fun i mi => ?_⟩
  change (X.emb (j.g⁻¹ * i.g))⁻¹ * u * X.emb (j.g⁻¹ * i.g) ∈ _
  simpa only [map_mul, mul_inv_rev, mul_assoc] using fr i mi

theorem Stage.Twist.exists_far (τ : 𝔰.Twist Λ A) (int : ∀ x, (τ.ψ x).val ∈ Set.range (algebraMap Λ A)) (X : Side p K) (N : ℕ) [NeZero N] (n : ℕ) :
    ∃ B : Submodule Λ A, B.FG ∧
    ∀ T, τ.IsGlobal T → ∀ la : (Af K)ˣ → Λ, IsClassFn T la → (∀ x, ∀ g ∈ cong (p ^ n) K 1, la (x * part (wild p K) g.det) = la x) →
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (ℓ : A →+ R), (∀ b ∈ B, ℓ b = 0) → ∀ S ⊆ T,
      BlockPoles.IsFar n (Oper.of X S fun _ => coeff X T (τ.ker X N) (algebraMap Λ A ∘ la * τ.tame) ℓ _) := by
  obtain ⟨B, fg, h⟩ := τ.exists_kill int X N n (NeZero.ne (p ^ n))
  refine ⟨B, fg, fun T gl la cl inv R _ _ ℓ z S le => BoundedChains.isFar_of _ (fun _ _ _ _ _ => coeff X T (τ.ker X N) (algebraMap Λ A ∘ la * τ.tame) ℓ _) ?_ (h T gl la cl inv R ℓ z S le)⟩
  have ze : IsZeta X T _ (τ.ker X N) _ := τ.isZeta N X gl (BoundedChains.cls_comp cl (algebraMap Λ A))
  exact congrFun (Oper.chainMap_of (fun C => ze.isHom ℓ (ExactFreeChains.isOrd le ze.lev C)) fun C C' _ m _ => ze.natural ℓ (ExactFreeChains.isOrd le ze.lev C) (ExactFreeChains.isOrd le ze.lev C') le m)

end ArtinAllFields.EF.Op
