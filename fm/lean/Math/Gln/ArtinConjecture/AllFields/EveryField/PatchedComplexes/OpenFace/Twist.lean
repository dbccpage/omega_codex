import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.TwistedFunctionSpaces
import Gln.ArtinConjecture.AllFields.Chains.CrossProduct
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
variable {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {μ : W₁ →ₗ[R] W₂ →ₗ[R] W}
  {π₁ : Submodule R (GA K n → W₁)} {π₂ : Submodule R (GA K n' → W₂)} {π₀ : Submodule R (GA K n → W₁)}

variable (n' R X) in
abbrev tw : (GA K n → W₁) → GA K n → W₁ := X.twist fun z => (eps p .univ R z : R) ^ n'

variable (X S b π σ μ π₁ π₂ π₀) in
abbrev faceMap (E : Set Bool) := ((low X S π₁).map (low X S π₀) id (tw n' R X)).rTensor (low X S π₂).Ch ∘ₗ endMap X S b π σ μ π₁ π₂ E

theorem twist_inv (χ : (Af K)ˣ →* Rˣ) : LeftInverse (X.twist (N := n) (W := W₁) fun z => (χ⁻¹ z : R)) (X.twist fun z => (χ z : R)) :=
  fun _ => funext fun _ => inv_smul_smul (χ _) _

theorem twist_inv' (χ : (Af K)ˣ →* Rˣ) : LeftInverse (X.twist (N := n) (W := W₁) fun z => (χ z : R)) (X.twist fun z => (χ⁻¹ z : R)) :=
  fun _ => funext fun _ => smul_inv_smul (χ _) _

theorem bijOn_twSub (lev : IsLev p S) (nil : IsNilpotent (p : R)) : Set.BijOn (tw n' R X) (coef S (cong p K n) (twSub X S n' π₀)) (coef S (cong p K n) π₀ : Set (GA K n → W₁)) :=
  Equiv.bijOn ⟨_, _, twist_inv (X := X) (eps p .univ R ^ n'), twist_inv' _⟩ fun _ => (mem_coef_twSub lev nil).symm

theorem isMap_tw {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn S χ) (m : ∀ f ∈ coef S (cong p K n) π₁, X.twist (fun z => (χ z : R)) f ∈ coef S (cong p K n) π₀) :
    (low X S π₁).IsMap (low X S π₀) id id (X.twist fun z => (χ z : R)) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => smul_add .., fun _ _ _ => funext fun _ => smul_comm ..⟩,
    fun γ _ _ f _ => funext fun a => ?_, fun _ _ => m, fun _ _ _ _ z => ?_⟩
  · change (χ _ : R) • f _ = (χ _ : R) • f _
    rw [id, X.cls.map_mul, ← map_inv, X.cls_emb, mul_comm (princ _), c.princ]
  · rw [List.map_id]; exact mem_vanish.2 fun a k => smul_eq_zero_of_right _ (mem_vanish.1 z a k)

theorem isEquiv_tw {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn S χ)
    (t : Set.BijOn (X.twist fun z => (χ z : R)) (coef S (cong p K n) π₁) (coef S (cong p K n) π₀ : Set (GA K n → W₁))) :
    Ch.IsEquiv R 0 (((low X S π₁).map (low X S π₀) id (X.twist fun z => (χ z : R))).rTensor (low X S π₂).Ch) := by
  have a := isMap_tw (X := X) c fun _ m => t.1 m
  have a' := isMap_tw (X := X) (π₁ := π₀) (π₀ := π₁) (S := S) (χ := χ⁻¹)
    ⟨c.smooth.inv, fun x u => congrArg Inv.inv (c.princ x u), fun x u k => congrArg Inv.inv (c.unram x u k)⟩ fun f m => by
      obtain ⟨g, k, rfl⟩ := t.surjOn m
      rwa [twist_inv χ g]
  have key {π₁ π₀ : Submodule R (GA K n → W₁)} {u v} (a : (low X S π₁).IsMap (low X S π₀) id id u) (a' : (low X S π₀).IsMap (low X S π₁) id id v)
      (e : LeftInverse v u) : IsHom 0 (((low X S π₁).map (low X S π₀) id u).rTensor (low X S π₂).Ch) ∧
      Htpy R 0 (((low X S π₀).map (low X S π₁) id v).rTensor _ ∘ₗ ((low X S π₁).map (low X S π₀) id u).rTensor (low X S π₂).Ch) id := by
    refine ⟨Cross.isHom_map (e' := 0) X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (a.isHom X.valid_sys X.valid_sys)
      ⟨fun _ _ h => by rwa [add_zero], fun _ => rfl⟩ .zero, ?_⟩
    rw [← LinearMap.rTensor_comp, show _ ∘ₗ (low X S π₁).map (low X S π₀) id u = LinearMap.id from Sys.hom_ext fun s ne f m => ?_, LinearMap.rTensor_id]
    · exact .refl _
    · rw [LinearMap.comp_apply, a.map_of m, a'.map_of (a.sub s ne f m), e f, List.map_id, List.map_id]; rfl
  have k := key a a' (twist_inv χ)
  have k' := key a' a (twist_inv' χ)
  exact ⟨k.1, _, k'.1, k.2, k'.2⟩

namespace IsStep
variable (h : IsStep X S π σ)
include h

theorem isClassFn_tw : IsClassFn S (eps p .univ R ^ n' : (Af K)ˣ →* Rˣ) := by
  refine ⟨(eps_smooth _ h.nil).comp (· ^ n'), fun x u => congrArg (· ^ n') (?_ : eps p .univ R _ = eps p .univ R x), fun x u k => ?_⟩
  · simpa [eps, Lc.part_empty] using eps_princ (p := p) (R := R) .univ u
  · simp [eps_unit (R := R) _ _ h.lev.wild k]

variable (k : IsProd p S σ μ π₁ π₂) (t : Set.BijOn (tw n' R X) (coef S (cong p K n) π₁) (coef S (cong p K n) π₀ : Set (GA K n → W₁)))
include k t

theorem isEquiv_faceMap (b) : Ch.IsEquiv R (-(deg K * (n * n') : ℕ)) (faceMap X S b π σ μ π₁ π₂ π₀ {b}) :=
  ((isEquiv_tw (X := X) h.isClassFn_tw t).comp (h.isEquiv k b)).cast (add_zero _)

theorem faceMap_hecke (hb : b ∈ E) {v} (hv : v ∉ S) (i : ℕ) : faceMap X S b π σ μ π₁ π₂ π₀ E ∘ₗ hecke v i _ =
    (∑ j ∈ Finset.range (i + 1), TensorProduct.map (hecke v j _) (hecke v (i - j) _)) ∘ₗ faceMap X S b π σ μ π₁ π₂ π₀ E := by
  have a : (low X S π₁).IsMap (low X S π₀) id id (tw n' R X) := isMap_tw h.isClassFn_tw fun _ m => t.1 m
  have H (π : Submodule R (GA K n → W₁)) := HeckeOperators.isMap_sys (π := π) (A := ∅) X h.lev hv fun _ h => h.elim
  have e (j) : (Ideal.absNorm v.asIdeal : R) ^ (n' * j) • ((low X S π₁).map (low X S π₀) id (tw n' R X) ∘ₗ hecke v j _) =
      hecke v j _ ∘ₗ (low X S π₁).map (low X S π₀) id (tw n' R X) := Sys.hom_ext fun s ne f m => by
    have : tw n' R X (heckeP v j f) = ((eps p .univ R (unif v) : R) ^ n') ^ j • heckeP v j (tw n' R X f) := HeckeOperators.twist X h.lev hv h.isClassFn_tw j f
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hecke]
    rw [a.map_of m, (H π₁ j).map_of m, a.map_of ((H π₁ j).sub s ne f m), (H π₀ j).map_of (a.sub s ne f m), this,
      ((low X S π₀).isCo_of.lin _).smul _ _ (HeckeOperators.heckeP_mem h.lev hv (t.1 m)), smul_smul, ← pow_mul, ← mul_pow, mul_comm (Ideal.absNorm _ : R),
      eps_unif .univ (fun m => hv (h.lev.wild m)) trivial, one_pow, one_smul]
  rw [faceMap, LinearMap.comp_assoc, h.endMap_hecke k hb hv, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  refine congrArg (· ∘ₗ endMap X S b π σ μ π₁ π₂ E) (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.ext_iff, LinearMap.smul_apply, LinearMap.comp_apply] at e
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← e,
    TensorProduct.smul_tmul']

theorem faceMap_change {R' W' W₁' W₂' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] [AddCommGroup W₁'] [Module R' W₁']
    [AddCommGroup W₂'] [Module R' W₂'] {σ' : Submodule R' (LeviGroup n n' (Af K) → W')} {μ' : W₁' →ₗ[R'] W₂' →ₗ[R'] W'} {π' π₁' π₂'} {π₀' : Submodule R' (GA K n → W₁')} (h' : IsStep X S π' σ')
    (k' : IsProd p S σ' μ' π₁' π₂') (t' : Set.BijOn (tw n' R' X) (coef S (cong p K n) π₁') (coef S (cong p K n) π₀' : Set (GA K n → W₁')))
    (hb : b ∈ E) {φ : R →+* R'} (w : W →ₛₗ[φ] W') (w₁ : W₁ →ₛₗ[φ] W₁') (w₂ : W₂ →ₛₗ[φ] W₂')
    (hμ : ∀ x y, w (μ x y) = μ' (w₁ x) (w₂ y)) (hπ : ∀ f ∈ π, w ∘ f ∈ π') (h₁ : ∀ f ∈ π₁, w₁ ∘ f ∈ π₁') (h₂ : ∀ f ∈ π₂, w₂ ∘ f ∈ π₂') (x) :
    faceMap X S b π' σ' μ' π₁' π₂' π₀' E (change w _ _ x) = TensorProduct.map (change w₁ _ _) (change w₂ _ _) (faceMap X S b π σ μ π₁ π₂ π₀ E x) := by
  have a : (low X S π₁).IsMap (low X S π₀) id id (tw n' R X) := isMap_tw h.isClassFn_tw fun _ m => t.1 m
  have a' : (low X S π₁').IsMap (low X S π₀') id id (tw n' R' X) := isMap_tw h'.isClassFn_tw fun _ m => t'.1 m
  have he (z : (Af K)ˣ) : φ (eps p .univ R z) = eps p .univ R' z := EndMap.map_padic h'.nil φ _
  have e (f : GA K n → W₁) : w₁ ∘ tw n' R X f = tw n' R' X (w₁ ∘ f) := by ext; simp [Side.twist, he]
  have c₁ := isChange_sys (X := X) (S := S) w₁ h₁ ∅
  have c₀ : IsChange w₁ (low X S π₀) (low X S π₀') := ⟨rfl, c₁.eqv, fun s f m => by
    obtain ⟨g, hg, rfl⟩ := t.surjOn m
    rw [e]; exact t'.1 (c₁.sub s g hg), c₁.null⟩
  simp only [faceMap, LinearMap.comp_apply, h.endMap_change k h' k' hb w w₁ w₂ hμ hπ h₁ h₂]
  induction endMap X S b π σ μ π₁ π₂ E x with
  | zero => simp only [map_zero]
  | add x y a b => simp only [map_add, a, b]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
    refine congrArg (· ⊗ₜ[R'] _) ?_
    induction x using Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add x y a b => simp only [map_add, a, b]
    | of s ne f m => rw [c₁.of m, a.map_of m, a'.map_of (c₁.sub s f m), c₀.of (a.sub s ne f m), e]

end ArtinAllFields.EF.Sh.Face.IsStep
