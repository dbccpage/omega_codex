import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocity
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedCoefficientModule
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields ArtinAllFields.Cx ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]

variable (n R) in
abbrev hypT (X : Side p K) (T : Set (Pl K)) (F : Type) [AddCommGroup F] [Module R F] (π : Submodule R (GA K n → F)) :
    Hyp n R X T := ⟨F, π, ⟨∅, ∅⟩⟩

theorem isMap_twist_sys (X : Side p K) {T : Set (Pl K)} {W : Type} [AddCommGroup W] [Module R W]
    {𝒮 𝒮' : Submodule R (GA K n → W)} {A A' : Set (Pos K)} {χ : (Af K)ˣ →* Rˣ} (h : IsClassFn T χ)
    (sub : ∀ f ∈ 𝒮, X.twist (fun x => (χ x : R)) f ∈ 𝒮') (al : ∀ s : List (Ch.SubspaceFlagVertex K n), X.alive (N := n) A' s ⊆ X.alive A s) :
    (X.sys 𝒮 A).IsMap (X.sys 𝒮' A') id id (X.twist (fun x => (χ x : R))) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => smul_add .., fun _ _ _ => funext fun _ => smul_comm ..⟩,
    fun γ _ _ f _ => funext fun a => ?_, fun _ _ f m => sub f m, fun _ _ _ _ z => ?_⟩
  · change (χ _ : R) • f _ = (χ _ : R) • f _
    rw [id_eq, map_mul X.cls, ← map_inv, Side.cls_emb, mul_comm (princ _), h.princ]
  · rw [List.map_id]
    exact fun a m => smul_eq_zero_of_right _ (z a (al _ m))

theorem twist_inv (X : Side p K) {W : Type} [AddCommGroup W] [Module R W] (χ : (Af K)ˣ →* Rˣ) (f : GA K n → W) :
    X.twist (fun x => ((χ⁻¹) x : R)) (X.twist (fun x => (χ x : R)) f) = f := by
  funext a
  simp only [Side.twist, smul_smul, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem twist_inv' (X : Side p K) {W : Type} [AddCommGroup W] [Module R W] (χ : (Af K)ˣ →* Rˣ) (f : GA K n → W) :
    X.twist (fun x => (χ x : R)) (X.twist (fun x => ((χ⁻¹) x : R)) f) = f := by
  funext a
  simp only [Side.twist, smul_smul, MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

theorem isHom_symm {M N : Type} [AddCommGroup M] [Module R M] [Ch.DifferentialGrading M] [AddCommGroup N] [Module R N] [Ch.DifferentialGrading N]
    (hM : Ch.IsDifferentialGraded R M) (hN : Ch.IsDifferentialGraded R N) (E : M ≃ₗ[R] N) (k : Ch.IsHom 0 E) : Ch.IsHom 0 E.symm := by
  refine ⟨fun n x m => ?_, fun x => E.injective ?_⟩
  · have : hM.part n (E.symm x) = E.symm x :=
      E.injective (by rw [k.deg.map_part hM hN, E.apply_symm_apply, add_zero, hN.part_self m])
    rw [add_zero, ← this]
    exact hM.part_mem _ _
  · rw [← k.comm]; simp

theorem twist_core [IsSt p R] (X : Side p K) {B : Blk n M K} (κ : X.KroneckerData R) (pos : n ≠ 0) {S T : Set (Pl K)} (lev : IsLev p T)
    (le : S ⊆ T) {δ : Fin n → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} {F : Type} [AddCommGroup F]
    [Module R F] (w : V →ₗ[R] F) {π₁ π : Submodule R (GA K n → F)}
    (same : ExactFreeChains.Same X S T ∅ (indSub (torRel X S δ B id) V) π₁ w) {θ : (Af K)ˣ →* Rˣ} (cl : IsClassFn T θ)
    (tw : Set.BijOn (X.twist fun z => (θ z : R)) (coef T (cong p K n) π₁ : Set (GA K n → F)) (coef T (cong p K n) π))
    (pr : Module.Projective R (hypT n R X T F π).low.Ch) :
    ∃ (oE : Ops K ((lowChainFunctor X S B δ).obj V)) (a : Red (hypT n R X T F π).low.Ch ⊥ (.id R) ((lowChainFunctor X S B δ).obj V)),
      Twisted T κ θ oE a ∧ ∀ T' la, oE.Z T' la = ((Oper.zeta X S T' (kernel κ n n) la).nat _ _).app V := by
  have nil : IsNilpotent (p : R) := IsSt.nil
  haveI : NeZero n := ⟨pos⟩
  have hA : X.allow T (⟨∅, ∅⟩ : Types) = ∅ := by ext I; simp [Side.allow]
  have cl' : IsClassFn T ⇑θ⁻¹ := cls_map cl (·⁻¹)
  have s₀ : X.IsSupp S (∅ : Set (Pos K)) := ExactFreeChains.isSupp_of X (.inl rfl)
  have s₁ : X.IsSupp T (∅ : Set (Pos K)) := ExactFreeChains.isSupp_of X (.inl rfl)
  have m₁ := same.isMap
  have m₂ : (X.sys (coef T (cong p K n) π₁) ∅).IsMap (hypT n R X T F π).low id id (X.twist fun x => (θ x : R)) :=
    isMap_twist_sys X cl (fun f m => tw.mapsTo m) fun s => by rw [hA]
  have m₂' : (hypT n R X T F π).low.IsMap (X.sys (coef T (cong p K n) π₁) ∅) id id (X.twist fun x => ((θ⁻¹) x : R)) :=
    isMap_twist_sys X cl' (fun g m => by obtain ⟨f, hf, rfl⟩ := tw.surjOn m; rwa [twist_inv]) fun s => by rw [hA]
  have inv {Ψ Ψ' : OrdinaryCoefficientSystem n K R F} {f g} (m : Ψ.IsMap Ψ' id id f) (m' : Ψ'.IsMap Ψ id id g) (e : ∀ x a, g (f x) a = x a) (x) :
      Ψ'.map Ψ id g (Ψ.map Ψ' id f x) = x := by
    induction x using Ch.Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | of s ne x a => rw [m.map_of a, m'.map_of (m.sub s ne x a), funext (e x), List.map_id, List.map_id]
  have l := inv m₂ m₂' fun x a => congrFun (twist_inv X θ x) a
  have r := inv m₂' m₂ fun x a => congrFun (twist_inv' X θ x) a
  have bij₁ := ExactFreeChains.bijective_map m₁ X.valid_sys X.valid_sys same.inj fun _ => same.surj
  have bij₂ : Function.Bijective ((X.sys (coef T (cong p K n) π₁) ∅).map (hypT n R X T F π).low id (X.twist fun x => (θ x : R))) :=
    ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩
  let f := (X.sys (coef T (cong p K n) π₁) ∅).map (hypT n R X T F π).low id (X.twist fun x => (θ x : R)) ∘ₗ
    (X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅).map (X.sys (coef T (cong p K n) π₁) ∅) id (w ∘ ·)
  have bij : Function.Bijective f := bij₂.comp bij₁
  have hf : Ch.IsHom 0 f := ((m₂.isHom X.valid_sys X.valid_sys).comp (m₁.isHom X.valid_sys X.valid_sys)).cast (add_zero _)
  let E := LinearEquiv.ofBijective f bij
  have := pr
  have : Module.Projective R (X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅).Ch := .of_equiv E.symm
  have dg₀ : Ch.IsDifferentialGraded R (X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅).Ch := X.valid_sys.isDifferentialGraded₂
  have dgH : Ch.IsDifferentialGraded R (hypT n R X T F π).low.Ch := X.valid_sys.isDifferentialGraded₂
  obtain ⟨a, k⟩ := exists_self dg₀
  have quo : IsQuo (⊥ : Ideal R) f := ⟨bij.2, fun x hx => by rw [bij.1 (hx.trans (map_zero f).symm)]; exact zero_mem _⟩
  obtain ⟨a', ov⟩ := a.exists_over (𝔟 := ⊥) hf quo dgH Submodule.fg_bot
  have o₀ : Ord X S (X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅) := ⟨⟨pos⟩, hδ.lev, nil, .sys _ _ s₀⟩
  have oH : Ord X T (hypT n R X T F π).low := ⟨⟨pos⟩, lev, nil, .sys _ _ (X.isSupp_allow lev)⟩
  let G (v : Pl K) (i : ℕ) : Module.End R (X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅).Ch :=
    E.symm.toLinearMap ∘ₗ (((θ (unif v) : R) ^ i) • hecke v i (hypT n R X T F π).low) ∘ₗ E.toLinearMap
  have hE : Ch.IsHom 0 E := hf
  have hE' := isHom_symm dg₀ dgH E hE
  refine ⟨⟨fun T' la => ((Oper.zeta X S T' (kernel κ n n) la).nat _ _).app V, fun v i => dg₀.toHom dg₀ (G v i)⟩, a', ⟨cl, ?_, ?_⟩,
    fun _ _ => rfl⟩
  · intro T'' la lev'' le'' cl''
    have hz : X.IsStdZ T'' (kernel κ n n) la := Side.isStdZ lev'' nil (isKernel κ n n) cl''
    have ez : ((Oper.zeta X S T'' (kernel κ n n) la).nat (torRel X S δ B id) ∅).app V =
        dg₀.toHom dg₀ (X.zeta T'' (kernel κ n n) la (X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅)) := by
      show Oper.on _ _ _ = _
      rw [Oper.on, dif_pos s₀, Oper.zeta_apply hz (le.trans le'')]
    have p₀ : X.IsOrd T'' (X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅) :=
      (Side.IsPair.sys _ _ s₀).mono (le.trans le'') lev''.finite isLv_congruence_group
    have p₁ : X.IsOrd T'' (X.sys (coef T (cong p K n) π₁) ∅) := (Side.IsPair.sys _ _ s₁).mono le'' lev''.finite isLv_congruence_group
    have pH : X.IsOrd T'' (hypT n R X T F π).low := (Side.IsPair.sys _ _ (X.isSupp_allow lev)).mono le'' lev''.finite isLv_congruence_group
    have e : locOp T (fun g : GA K n → V => w (g 1)) = (w ∘ ·) := by ext; simp [locOp]
    have n₁ := hz.natural p₀ p₁ le'' (φ := fun g : GA K n → V => w (g 1)) (e ▸ m₁) (e ▸ m₁)
    rw [e] at n₁
    have n₂ := Side.zeta_twist hz pH p₁ (χ := (Units.coeHom R).comp θ) (cls_map (cls_mono cl le'') Units.val) m₂
    have h₀ := (o₀.mono lev'' (le.trans le'')).hom κ cl''
    show FrameConstruction.Rep a' a' 0 (CyclicPatchedModules.mat (((Oper.zeta X S T'' (kernel κ n n) la).nat (torRel X S δ B id) ∅).app V)) _
    rw [ez]
    refine (k _ h₀).push ov ov fun z => ?_
    have c₁ := LinearMap.congr_fun n₁ z
    have c₂ := LinearMap.congr_fun n₂ ((X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅).map
      (X.sys (coef T (cong p K n) π₁) ∅) id (w ∘ ·) z)
    simp only [LinearMap.comp_apply] at c₁ c₂
    simp only [f, LinearMap.comp_apply, RingHom.id_apply]
    exact c₂.trans (congrArg _ c₁)
  · intro v hv i
    have hG : Ch.IsHom 0 (G v i) :=
      (hE'.comp (((oH.hom_hecke hv i).smul dgH _).comp hE)).cast (by simp)
    refine (k _ hG).push ov ov fun z => ?_
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, RingHom.id_apply]
    exact (E.apply_symm_apply _).symm

theorem twist_core_piTw [IsSt p R] (X : Side p K) {B : Blk n M K} (κ : X.KroneckerData R) (pos : n ≠ 0) {S T : Set (Pl K)}
    (lev : IsLev p T) (le : S ⊆ T) {δ : Fin n → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {V : _root_.Rep.{0} R (GroupTimesTorus n M K)} {F : Type}
    [AddCommGroup F] [Module R F] (w : V →ₗ[R] F) {π₀ : Submodule R (GA K n → F)}
    (same : ExactFreeChains.Same X S T ∅ (indSub (torRel X S δ B id) V) (ArtinAllFieldsProofs.FineGroupModule.pi p S T π₀) w) {θ : (Af K)ˣ →* Rˣ} (cl : IsClassFn T θ)
    (pr : Module.Projective R (hypT n R X T F (ArtinAllFieldsProofs.FineGroupModule.piTw X S T θ π₀)).low.Ch) :
    ∃ (oE : Ops K ((lowChainFunctor X S B δ).obj V))
      (a : Red (hypT n R X T F (ArtinAllFieldsProofs.FineGroupModule.piTw X S T θ π₀)).low.Ch ⊥ (.id R) ((lowChainFunctor X S B δ).obj V)),
      Twisted T κ θ oE a ∧ ∀ T' la, oE.Z T' la = ((Oper.zeta X S T' (kernel κ n n) la).nat _ _).app V := by
  refine twist_core X κ pos lev le hδ w same cl ⟨fun f m => ?_, fun f _ g _ e => ?_, fun g m => ?_⟩ pr
  · have m' : f ∈ coef S (cong p K n) π₀ := by rw [← ArtinAllFieldsProofs.FineGroupModule.coef_pi le π₀]; exact m
    exact (ArtinAllFieldsProofs.FineGroupModule.twist_mem_piTw X le cl π₀ f).2 m'
  · rw [← twist_inv X θ f, ← twist_inv X θ g]
    exact congrArg _ e
  · refine ⟨X.twist (fun x => ((θ⁻¹) x : R)) g, ?_, twist_inv' X θ g⟩
    have m' : X.twist (fun x => ((θ⁻¹) x : R)) g ∈ coef S (cong p K n) π₀ :=
      (ArtinAllFieldsProofs.FineGroupModule.twist_mem_piTw X le cl π₀ _).1 (by rw [twist_inv' X θ g]; exact m)
    show _ ∈ coef T (cong p K n) (ArtinAllFieldsProofs.FineGroupModule.pi p S T π₀)
    rw [ArtinAllFieldsProofs.FineGroupModule.coef_pi le π₀]
    exact m'

end ArtinAllFieldsProofs.StepFrameModP
