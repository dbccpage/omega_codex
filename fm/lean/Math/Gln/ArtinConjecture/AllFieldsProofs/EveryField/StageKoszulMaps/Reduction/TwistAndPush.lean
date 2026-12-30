import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Reduction.ClassCharacterTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory ArtinAllFields ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Op.DualOperator

theorem exists_self' {A U : Type} [CommRing A] [AddCommGroup U] [Module A U] [DifferentialGrading U] (h : IsDifferentialGraded A U) [Module.Projective A U] :
    ∃ a : FrameConstruction.Red U ⊥ (.id A) h.cx, (∀ i x, a.ρ i x = ((i / 2).negOnePow : ℤ) • h.val i x) ∧
      ∀ f : Module.End A U, IsHom 0 f → FrameConstruction.Rep a a 0 (CyclicPatchedModules.mat (h.toHom h f)) f := by
  have sq (i : ℤ) (x : U) : (i.negOnePow : ℤ) • (i.negOnePow : ℤ) • x = x := by rw [smul_smul, Int.units_coe_mul_self, one_smul]
  refine ⟨⟨fun i => ((i / 2).negOnePow : ℤ) • h.val i, h, Submodule.fg_bot, fun i => ?_, fun i x => zsmul_mem (h.val_mem x) _,
    fun i y m => ⟨⟨_, (DifferentialGrading.X (-i)).zsmul_mem m _⟩, sq _ y⟩, fun i x e => ?_, fun i j e x => ?_⟩, fun _ _ => rfl,
    fun f hf => FrameConstruction.Rep.mat_iff.2 fun i x => ?_⟩
  · exact .of_split (h.val i) ((h.part (-i)).codRestrict (h.term i) (h.part_mem _)) (LinearMap.ext fun x => Subtype.ext (h.part_self x.2))
  · rw [show x = 0 from h.val_injective (by rw [← sq (i / 2) (h.val i x), ← LinearMap.smul_apply, e]; simp)]
    exact zero_mem _
  · simp only [LinearMap.smul_apply, CyclicPatchedModules.dif, h.val_d e, map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [(Int.negOnePow_eq_iff (j / 2) (i + i / 2)).2 (Int.even_iff.2 (by omega))]
  · simp only [LinearMap.smul_apply, h.val_toHom h hf, map_zsmul]

variable {p : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)}

theorem red_of [IsSt p R] {N : ℕ} [NeZero N] {G : Type} [Group G] {𝔅 : Set (GA K N × G × R)} {V : _root_.Rep.{0} R G}
    {A A' : Set (Pos K)} (lev : IsLev p S) (sA : X.IsSupp S A) (sA' : X.IsSupp S A') (al : ∀ s : List (SubspaceFlagVertex K N), X.alive A s = X.alive A' s)
    {F : Type} [AddCommGroup F] [Module R F] (w : V →ₗ[R] F) {π₁ π : Submodule R (GA K N → F)} (same : ExactFreeChains.Same X S S A (indSub 𝔅 V) π₁ w)
    {χ : (Af K)ˣ →* Rˣ} (t : IsCoeffTwist X S χ π₁ π) {R' F' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup F'] [Module R' F']
    {φ : R →+* R'} {m : F →ₛₗ[φ] F'} {Ψ' : OrdinaryCoefficientSystem N K R' F'} (g : FrameConstruction.Good X S m (X.sys (coef S (cong p K N) π) A') Ψ')
    {κ : X.KroneckerData R} {κ' : X.KroneckerData R'} (km : IsKroneckerKernelImage φ κ κ') {𝔟 : Ideal R} (ke : RingHom.ker φ = 𝔟) (fg : 𝔟.FG) :
    ∃ (T : (X.sys (coef S (cong p K N) (indSub 𝔅 V)) A).Ch →ₛₗ[φ] Ψ'.Ch) (a : FrameConstruction.Red Ψ'.Ch 𝔟 φ ((chains X S 𝔅 A).obj V)),
      (∀ s, ∀ f ∈ coef S (cong p K N) (indSub 𝔅 V), T (Sys.of _ s f) = Ψ'.of s (m ∘ tf X χ (w ∘ f))) ∧
      (∀ i x, a.ρ i x = ((i / 2).negOnePow : ℤ) • T (IsDifferentialGraded.val X.valid_sys.isDifferentialGraded₂ i x)) ∧
      ∀ T' la, IsLev p T' → S ⊆ T' → IsClassFn T' la →
        FrameConstruction.Rep a a 0 (CyclicPatchedModules.mat (((Oper.zeta X S T' (kernel κ N N) la).nat _ _).app V)) (X.zeta T' (kernel κ' N N) (fun x => φ (la x * χ x)) Ψ') := by
  have nil : IsNilpotent (p : R) := IsSt.nil
  have m₁ := same.isMap
  have cl' : IsClassFn S ⇑χ⁻¹ := cls_map t.cls (·⁻¹)
  have m₂ : (X.sys (coef S (cong p K N) π₁) A).IsMap (X.sys (coef S (cong p K N) π) A') id id (X.twist fun x => (χ x : R)) :=
    RedX.isMap_twist_sys X t.cls (fun f m => (t.mem f).2 m) fun s => (al s).symm.subset
  have m₂' : (X.sys (coef S (cong p K N) π) A').IsMap (X.sys (coef S (cong p K N) π₁) A) id id (X.twist fun x => ((χ⁻¹) x : R)) :=
    RedX.isMap_twist_sys X cl' (fun g m => (t.mem _).1 (by
      show X.twist (fun x => (χ x : R)) (X.twist (fun x => ((χ⁻¹) x : R)) g) ∈ _
      rw [RedX.twist_inv']; exact m)) fun s => (al s).subset
  have inv {Ψ₁ Ψ₂ : OrdinaryCoefficientSystem N K R F} {f g} (m : Ψ₁.IsMap Ψ₂ id id f) (m' : Ψ₂.IsMap Ψ₁ id id g) (e : ∀ x a, g (f x) a = x a) (x) :
      Ψ₂.map Ψ₁ id g (Ψ₁.map Ψ₂ id f x) = x := by
    induction x using Ch.Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | of s ne x a => rw [m.map_of a, m'.map_of (m.sub s ne x a), funext (e x), List.map_id, List.map_id]
  have l := inv m₂ m₂' fun x a => congrFun (RedX.twist_inv X χ x) a
  have r := inv m₂' m₂ fun x a => congrFun (RedX.twist_inv' X χ x) a
  have bij₁ := ExactFreeChains.bijective_map m₁ X.valid_sys X.valid_sys same.inj fun _ => same.surj
  have bij₂ : Function.Bijective ((X.sys (coef S (cong p K N) π₁) A).map (X.sys (coef S (cong p K N) π) A') id
      (X.twist fun x => (χ x : R))) :=
    ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩
  let f := (X.sys (coef S (cong p K N) π₁) A).map (X.sys (coef S (cong p K N) π) A') id (X.twist fun x => (χ x : R)) ∘ₗ
    (X.sys (coef S (cong p K N) (indSub 𝔅 V)) A).map (X.sys (coef S (cong p K N) π₁) A) id (w ∘ ·)
  have bij : Function.Bijective f := bij₂.comp bij₁
  have hf : Ch.IsHom 0 f := ((m₂.isHom X.valid_sys X.valid_sys).comp (m₁.isHom X.valid_sys X.valid_sys)).cast (add_zero _)
  let E := LinearEquiv.ofBijective f bij
  have := g.good.1
  have : Module.Projective R (X.sys (coef S (cong p K N) (indSub 𝔅 V)) A).Ch := .of_equiv E.symm
  have dg₀ : Ch.IsDifferentialGraded R (X.sys (coef S (cong p K N) (indSub 𝔅 V)) A).Ch := X.valid_sys.isDifferentialGraded₂
  have dgH : Ch.IsDifferentialGraded R (X.sys (coef S (cong p K N) π) A').Ch := X.valid_sys.isDifferentialGraded₂
  obtain ⟨a, fa, k⟩ := exists_self' dg₀
  have quo : IsQuo (⊥ : Ideal R) f := ⟨bij.2, fun x hx => by rw [bij.1 (hx.trans (map_zero f).symm)]; exact zero_mem _⟩
  obtain ⟨a', ov⟩ := a.exists_over (𝔟 := ⊥) hf quo dgH Submodule.fg_bot
  obtain ⟨a'', ov'⟩ := a'.exists_over g.hom (ke ▸ g.good.2) g.tgt.dg fg
  let T := (change m (X.sys (coef S (cong p K N) π) A') Ψ').comp f
  have ovT : Over a a'' T := fun i x => by rw [ov' i x, ov i x]; rfl
  have o₀ : FrameConstruction.Ord X S (X.sys (coef S (cong p K N) (indSub 𝔅 V)) A) := ⟨inferInstance, lev, nil, .sys _ _ sA⟩
  refine ⟨T, a'', fun s f₀ hf₀ => ?_, fun i x => ?_, fun T'' la lev'' le'' cl'' => ?_⟩
  · simp only [T, f, LinearMap.comp_apply]
    rw [m₁.map_of hf₀, m₂.map_of (same.sub f₀ hf₀), List.map_id, List.map_id]
    exact g.toIsChange.of ((t.mem _).2 (same.sub f₀ hf₀))
  · exact (ovT i x).trans ((congrArg T (fa i x)).trans (map_zsmul T _ _))
  · have hz : X.IsStdZ T'' (kernel κ N N) la := Side.isStdZ lev'' nil (isKernel κ N N) cl''
    have ez : ((Oper.zeta X S T'' (kernel κ N N) la).nat 𝔅 A).app V =
        dg₀.toHom dg₀ (X.zeta T'' (kernel κ N N) la (X.sys (coef S (cong p K N) (indSub 𝔅 V)) A)) := by
      show Oper.on _ _ _ = _
      rw [Oper.on, dif_pos sA, Oper.zeta_apply hz le'']
    have p₀ : X.IsOrd T'' (X.sys (coef S (cong p K N) (indSub 𝔅 V)) A) :=
      (Side.IsPair.sys _ _ sA).mono le'' lev''.finite isLv_congruence_group
    have p₁ : X.IsOrd T'' (X.sys (coef S (cong p K N) π₁) A) := (Side.IsPair.sys _ _ sA).mono le'' lev''.finite isLv_congruence_group
    have pH : X.IsOrd T'' (X.sys (coef S (cong p K N) π) A') := (Side.IsPair.sys _ _ sA').mono le'' lev''.finite isLv_congruence_group
    have e : locOp S (fun g : GA K N → V => w (g 1)) = (w ∘ ·) := by ext; simp [locOp]
    have n₁ := hz.natural p₀ p₁ le'' (φ := fun g : GA K N → V => w (g 1)) (e ▸ m₁) (e ▸ m₁)
    rw [e] at n₁
    have n₂ := Side.zeta_twist hz pH p₁ (χ := (Units.coeHom R).comp χ) (cls_map (cls_mono t.cls le'') Units.val) m₂
    have h₀ := (o₀.mono lev'' le'').hom κ cl''
    have gz := g.zeta km lev'' le'' (cls_mul t.cls le'' cl'')
    show FrameConstruction.Rep a'' a'' 0 (CyclicPatchedModules.mat (((Oper.zeta X S T'' (kernel κ N N) la).nat 𝔅 A).app V)) _
    rw [ez]
    refine (k _ h₀).push ovT ovT fun z => ?_
    have c₁ := LinearMap.congr_fun n₁ z
    have c₂ := LinearMap.congr_fun n₂ (((X.sys (coef S (cong p K N) (indSub 𝔅 V)) A).map
      (X.sys (coef S (cong p K N) π₁) A) id (w ∘ ·)) z)
    simp only [LinearMap.comp_apply] at c₁ c₂
    simp only [T, f, LinearMap.comp_apply]
    rw [gz]
    exact congrArg _ (c₂.trans (congrArg _ c₁))

end ArtinAllFieldsProofs.StageKoszulMapReduction
