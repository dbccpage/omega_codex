import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.HomDifferentials
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Lie
section
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}
def dif (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) : d.V →ₗ[R] d'.V := (lieD_holds R g g' X Y d d' φ).choose
theorem dif_spec (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) : AbS.Lie.IsDifferentialOf d d' φ (dif d d' φ) :=
  (lieD_holds R g g' X Y d d' φ).choose_spec.1
theorem dif_eq {d : X.Lie} {d' : Y.Lie} {φ : Hom X Y} {D : d.V →ₗ[R] d'.V} (h : AbS.Lie.IsDifferentialOf d d' φ D) :
    D = dif d d' φ := (lieD_holds R g g' X Y d d' φ).choose_spec.2 D h
theorem differential_comp₃ {d : X.Lie} {d' : Y.Lie} {d'' : Z.Lie} {φ : Hom X Y} {ψ : Hom Y Z} {D : d.V →ₗ[R] d'.V}
    {E : d'.V →ₗ[R] d''.V} (hD : AbS.Lie.IsDifferentialOf d d' φ D) (hE : AbS.Lie.IsDifferentialOf d' d'' ψ E) :
    AbS.Lie.IsDifferentialOf d d'' (Hom.comp ψ φ) (E ∘ₗ D) := fun T _ _ I h a v => by
  rw [Hom.comp_app, hD, hE]; rfl
theorem dif_comp (d : X.Lie) (d' : Y.Lie) (d'' : Z.Lie) (φ : Hom X Y) (ψ : Hom Y Z) :
    dif d d'' (Hom.comp ψ φ) = dif d' d'' ψ ∘ₗ dif d d' φ :=
  (dif_eq (differential_comp₃ (dif_spec d d' φ) (dif_spec d' d'' ψ))).symm
theorem dif_id (d : X.Lie) : dif d d (Hom.id X) = LinearMap.id :=
  (dif_eq (D := LinearMap.id) fun T _ _ I h a v => Subtype.ext (Category.comp_id _)).symm
end
section
variable {T κ : Type} [CommRing T] [Field κ] {g g' : ℕ} {X : AbS T g} {Y : AbS T g'}
  {X' : AbS κ g} {Y' : AbS κ g'} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}
def Cmp (σ : T →+* κ) (gX : X'.A ⟶ X.A) (d : X.Lie) (d' : X'.Lie) (ev : d.V →+ d'.V) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra T A] [Algebra κ A], (algebraMap κ A).comp σ = algebraMap T A →
    ∀ (I : Ideal A) (h : I * I = ⊥) (a : I) (v : d.V), (d'.τ A I h (a ⊗ₜ ev v)).1 ≫ gX = (d.τ A I h (a ⊗ₜ v)).1
structure IsBaseChangeEvaluation₂ {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module κ N] (σ : T →+* κ)
    (ev : M →+ N) : Prop where
  smul : ∀ t m, ev (t • m) = σ t • ev m
  surj : Function.Surjective ev
  fn : ∀ ξ : M →ₗ[T] T, ∃ ξ' : N →ₗ[κ] κ, ∀ m, ξ' (ev m) = σ (ξ m)
theorem IsBaseChangeEvaluation₂.lift {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module κ N] {σ : T →+* κ}
    {ev : M →+ N} (H : IsBaseChangeEvaluation₂ σ ev) (hs : Function.Surjective σ) [Module.Finite T M] [Module.Projective T M]
    (η : N →ₗ[κ] κ) : ∃ ξ : M →ₗ[T] T, ∀ m, σ (ξ m) = η (ev m) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' T M
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property π LinearMap.id hπ
  choose t ht using fun i : Fin n => hs (η (ev (π (Pi.single i 1))))
  refine ⟨∑ i, t i • (LinearMap.proj i ∘ₗ s), fun m => ?_⟩
  have hm : m = ∑ i, s m i • π (Pi.single i 1) := by
    conv_lhs => rw [show m = π (s m) from (LinearMap.congr_fun hs' m).symm]
    rw [LinearMap.pi_apply_eq_sum_univ π (s m)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; ext j; simp [Pi.single_apply, eq_comm]
  conv_rhs => rw [hm]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
    map_mul, smul_eq_mul, H.smul, map_smul, ht]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem ex_ev (σ : T →+* κ) (hs : Function.Surjective σ) (hb : IsBC σ X X' gX) (d : X.Lie) (d' : X'.Lie) :
    ∃ ev : d.V →+ d'.V, IsBaseChangeEvaluation₂ σ ev ∧ Cmp σ gX d d' ev := by
  let _ : Algebra T κ := σ.toAlgebra
  obtain ⟨e, he⟩ := lieBC_holds T κ g X X' gX hb d d'
  let ev : d.V →+ d'.V := AddMonoidHom.mk' (fun v => e (1 ⊗ₜ v)) fun a b => by rw [TensorProduct.tmul_add, map_add]
  have hev : ∀ v, ev v = e (1 ⊗ₜ v) := fun _ => rfl
  refine ⟨ev, ⟨fun t m => ?_, fun n => ?_, fun ξ => ?_⟩, ?_⟩
  · rw [hev, hev, ← TensorProduct.smul_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.smul_def, mul_one]
    rfl
  · have h1 : ∀ z : κ ⊗[T] d.V, ∃ m : d.V, z = 1 ⊗ₜ m := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, by rw [TensorProduct.tmul_add]⟩
      | tmul c m =>
        obtain ⟨t, rfl⟩ := hs c
        refine ⟨t • m, ?_⟩
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
    obtain ⟨m, hm⟩ := h1 (e.symm n)
    exact ⟨m, by rw [hev, ← hm, LinearEquiv.apply_symm_apply]⟩
  · refine ⟨(TensorProduct.AlgebraTensorModule.rid T κ κ).toLinearMap ∘ₗ ξ.baseChange κ ∘ₗ e.symm.toLinearMap,
      fun m => ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hev, LinearEquiv.symm_apply_apply,
      LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
    rfl
  · intro A _ _ _ hA I h a v
    have : IsScalarTower T κ A := IsScalarTower.of_algebraMap_eq' hA.symm
    exact he A I h a v
theorem dif_cmp (σ : T →+* κ) (hY : IsBC σ Y Y' gY) (φ : Hom X Y) (φ' : Hom X' Y')
    (hφ : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) {d : X.Lie} {d₂ : Y.Lie} {d' : X'.Lie} {d₂' : Y'.Lie}
    {e₁ : d.V →+ d'.V} {e₂ : d₂.V →+ d₂'.V} (h₁ : Cmp σ gX d d' e₁) (h₂ : Cmp σ gY d₂ d₂' e₂)
    (v : d.V) : dif d' d₂' φ' (e₁ v) = e₂ (dif d d₂ φ v) := by
  let _ : Algebra T κ := σ.toAlgebra
  apply (TensorProduct.lid κ _).symm.injective
  apply tangentPoint_injective d₂' κ
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, tS_tmul_eq_tau_tmul, tS_tmul_eq_tau_tmul]
  apply UnitaryAlgebraSetting.pt_ext hY
  have hA : (algebraMap κ (Ex κ κ)).comp σ = algebraMap T (Ex κ κ) := (IsScalarTower.algebraMap_eq T κ (Ex κ κ)).symm
  have h1 := dif_spec d' d₂' φ' (Ex κ κ) (Ex.J κ κ) Ex.J_sq (Ex.jE κ κ 1) (e₁ v)
  rw [← h1, Hom.app_val, Category.assoc, hφ, ← Category.assoc, h₁ _ hA, h₂ _ hA]
  exact congrArg Subtype.val (dif_spec d d₂ φ _ _ Ex.J_sq _ v)
end
variable {O W : Type} [CommRing O] [StarRing O] [Fintype W] (L : SplitPlaceIdempotents₂ O W)
def dE (w : W) {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction₂ O R g) (d : X.X.Lie) : d.V →ₗ[R] d.V :=
  dif d d (End.h (X.i (L.e w)))
section
variable {κ : Type} [Field κ] {g : ℕ}
theorem lieAtPlace_eq_range (w : W) (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) : L.LieAtPlace w X d = LinearMap.range (dE L w X d) := by
  apply le_antisymm
  · exact iSup₂_le fun D hD => by rw [dif_eq hD]; exact le_rfl
  · exact le_iSup₂_of_le (dE L w X d) (dif_spec _ _ _) le_rfl
theorem tangentKernelAtPlace_eq_inf_ker (w : W) (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) {Y : AbS κ g} (d' : Y.Lie) (h : Hom X.X Y) :
    L.TangentKernelAtPlace₂ w X d h = L.LieAtPlace w X d ⊓ LinearMap.ker (dif d d' h) := by
  unfold SplitPlaceIdempotents₂.TangentKernelAtPlace₂
  congr 1
  apply le_antisymm
  · exact iInf_le_of_le d' (iInf_le_of_le _ (iInf_le_of_le (dif_spec d d' h) le_rfl))
  · refine le_iInf fun d'' => le_iInf fun D => le_iInf fun hD => ?_
    rw [dif_eq hD]
    intro v hv
    have h1 : dif d d'' h = dif d' d'' (Hom.id Y) ∘ₗ dif d d' h := by
      rw [← dif_comp]; congr 1
    rw [LinearMap.mem_ker, h1, LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero]
theorem tangentKernelAtPlace_eq_lieAtPlace_iff (w : W) (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) {Y : AbS κ g} (d' : Y.Lie) (h : Hom X.X Y) :
    L.TangentKernelAtPlace₂ w X d h = L.LieAtPlace w X d ↔ ∀ v, dif d d' h (dE L w X d v) = 0 := by
  rw [tangentKernelAtPlace_eq_inf_ker L w X d d' h, inf_eq_left, lieAtPlace_eq_range]
  exact ⟨fun H v => H ⟨v, rfl⟩, fun H _ ⟨v, e⟩ => e ▸ H v⟩
theorem tangentKernelAtPlace_eq_bot_iff (w : W) (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) {Y : AbS κ g} (d' : Y.Lie) (h : Hom X.X Y) :
    L.TangentKernelAtPlace₂ w X d h = ⊥ ↔ ∀ v, dif d d' h (dE L w X d v) = 0 → dE L w X d v = 0 := by
  rw [tangentKernelAtPlace_eq_inf_ker L w X d d' h, lieAtPlace_eq_range, Submodule.eq_bot_iff]
  refine ⟨fun H v hv => H _ ⟨⟨v, rfl⟩, hv⟩, fun H x ⟨⟨v, e⟩, hx⟩ => ?_⟩
  subst e
  exact H v hx
end
structure ClosedPointLieData₂ {T κ : Type} [CommRing T] [Field κ] {g : ℕ} (σ : T →+* κ) {M M' M'' : Type} [AddCommGroup M] [Module T M]
    [AddCommGroup M'] [Module T M'] [AddCommGroup M''] [Module T M''] (D₁ : M' →ₗ[T] M) (D₂ : M'' →ₗ[T] M')
    (E : W → M →ₗ[T] M) (E' : W → M' →ₗ[T] M') (E'' : W → M'' →ₗ[T] M'') (Y : AbelianSchemeWithAction₂ O κ g) : Type 1 where
  N : Type
  N' : Type
  N'' : Type
  [g₀ : AddCommGroup N]
  [g₁ : AddCommGroup N']
  [g₂ : AddCommGroup N'']
  [m₀ : Module κ N]
  [m₁ : Module κ N']
  [m₂ : Module κ N'']
  ev : M →+ N
  ev' : M' →+ N'
  ev'' : M'' →+ N''
  h₀ : IsBaseChangeEvaluation₂ σ ev
  h₁ : IsBaseChangeEvaluation₂ σ ev'
  h₂ : IsBaseChangeEvaluation₂ σ ev''
  B₁ : N' →ₗ[κ] N
  B₂ : N'' →ₗ[κ] N'
  F : W → N →ₗ[κ] N
  F' : W → N' →ₗ[κ] N'
  F'' : W → N'' →ₗ[κ] N''
  c₁ : ∀ v, B₁ (ev' v) = ev (D₁ v)
  c₂ : ∀ v, B₂ (ev'' v) = ev' (D₂ v)
  cF : ∀ w v, F w (ev v) = ev (E w v)
  cF' : ∀ w v, F' w (ev' v) = ev' (E' w v)
  cF'' : ∀ w v, F'' w (ev'' v) = ev'' (E'' w v)
  rk : ∀ w, Module.finrank κ (LinearMap.range (F w)) = 2
  rk' : ∀ w, Module.finrank κ (LinearMap.range (F' w)) = 2
  rk'' : ∀ w, Module.finrank κ (LinearMap.range (F'' w)) = 2
  cm₁ : ∀ w v, B₁ (F' w v) = F w (B₁ v)
  cm₂ : ∀ w v, B₂ (F'' w v) = F' w (B₂ v)
  ssp : ∀ w, L.SSp w Y ↔ ∀ v, B₁ (F' w v) = 0
  superspecial_iff' : ∀ w, L.SSp w Y ↔ ∀ v, B₂ (F'' w v) = 0
  ord : ∀ w, L.IsOrdinaryAt₂ w Y ↔ ∀ v, B₁ (F' w v) = 0 → F' w v = 0
  ord' : ∀ w, L.IsOrdinaryAt₂ w Y ↔ ∀ v, B₂ (F'' w v) = 0 → F'' w v = 0
  nil : ∀ w, L.Nil w Y ↔ ∀ v, B₁ (B₂ (F'' w v)) = 0
attribute [instance] ClosedPointLieData₂.g₀ ClosedPointLieData₂.g₁ ClosedPointLieData₂.g₂ ClosedPointLieData₂.m₀ ClosedPointLieData₂.m₁ ClosedPointLieData₂.m₂
variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
theorem differential_idempotent_comm {R : Type} [CommRing R] {g : ℕ} {X Y : AbelianSchemeWithAction₂ O R g} (d : X.X.Lie) (d' : Y.X.Lie) (f : Hom X.X Y.X)
    (hf : IsOrderLinearHom X.i Y.i f) (w : W) (v : d.V) : dif d d' f (dE L w X d v) = dE L w Y d' (dif d d' f v) := by
  have h := congrArg (dif d d') (hf (L.e w))
  rw [dif_comp d d d', dif_comp d d' d'] at h
  exact LinearMap.congr_fun h v
theorem nonempty_fibreDatum (hK : LocalIsogenyCalculus₂) (hR : RkCalc) (hN : NilCalc) {T κ : Type} [CommRing T] [IsNoetherianRing T] [Field κ] [IsAlgClosed κ]
    {g : ℕ} (hT : (L.l : T) = 0) (σ : T →+* κ) (hs : Function.Surjective σ) {X X' X'' : AbelianSchemeWithAction₂ O T g} (τ₁ : L.FrobeniusTwist₂ 1 X X')
    (τ₂ : L.FrobeniusTwist₂ 1 X' X'') (d : X.X.Lie) (d' : X'.X.Lie) (d'' : X''.X.Lie) (Y : AbelianSchemeWithAction₂ O κ g) (a : Y.X.A ⟶ X.X.A)
    (hY : IsActionBaseChange₂ σ X Y a) (hRk : L.HasHeightFourDimensionTwo Y) :
    Nonempty (ClosedPointLieData₂ L σ (dif d' d τ₁.V) (dif d'' d' τ₂.V) (fun w => dE L w X d) (fun w => dE L w X' d')
      (fun w => dE L w X'' d'') Y) := by
  have hl : (L.l : κ) = 0 := by rw [← map_natCast σ, hT, map_zero]
  obtain ⟨X₁, ⟨t₁⟩⟩ := (hK.tw O W L g κ hl).1 1 Y
  obtain ⟨X₂, ⟨t₂⟩⟩ := (hK.tw O W L g κ hl).1 1 X₁
  have hb := hK.bc O W L g T κ σ
  obtain ⟨Y₁, b₁, hb₁⟩ := hb.1 X'
  obtain ⟨e₁, he₁, -, -, hV₁⟩ := (hb.2 X X' X Y Y₁ Y a b₁ a hY hb₁ hY).2.1 hT 1 τ₁ X₁ t₁
  obtain ⟨Y₂, b₂, hb₂⟩ := hb.1 X''
  obtain ⟨e₂, he₂, -, -, hV₂⟩ := (hb.2 X' X'' X' X₁ Y₂ X₁ e₁ b₂ e₁ he₁ hb₂ he₁).2.1 hT 1 τ₂ X₂ t₂
  have q₁ := (hK.tw O W L g κ hl).2.2 1 Y X₁ t₁
  have q₂ := (hK.tw O W L g κ hl).2.2 1 X₁ X₂ t₂
  have hRk₁ : L.HasHeightFourDimensionTwo X₁ := ((hR O W L g κ hl Y).2 hRk).1 X₁ t₁.F q₁.1
  have hRk₂ : L.HasHeightFourDimensionTwo X₂ := ((hR O W L g κ hl X₁).2 hRk₁).1 X₂ t₂.F q₂.1
  obtain ⟨f₀⟩ := (lieEx_holds κ g Y.X).1
  obtain ⟨f₁⟩ := (lieEx_holds κ g X₁.X).1
  obtain ⟨f₂⟩ := (lieEx_holds κ g X₂.X).1
  obtain ⟨v₀, i₀, j₀⟩ := ex_ev σ hs hY.bc d f₀
  obtain ⟨v₁, i₁, j₁⟩ := ex_ev σ hs he₁.bc d' f₁
  obtain ⟨v₂, i₂, j₂⟩ := ex_ev σ hs he₂.bc d'' f₂
  have rkk : ∀ (Z : AbelianSchemeWithAction₂ O κ g) (f : Z.X.Lie), L.HasHeightFourDimensionTwo Z → ∀ w, Module.finrank κ (LinearMap.range (dE L w Z f)) = 2 := by
    intro Z f h w
    rw [← lieAtPlace_eq_range]
    exact ((hR O W L g κ hl Z).1 f fun w => (h w).1).2 h w
  obtain ⟨τ₃, -, -, hV₃⟩ := q₁.2.2.2.2.2.1 1 X₂ t₂
  have n₀ := fun w => hN O W L g κ hl w Y hRk
  have n₁ := fun w => hN O W L g κ hl w X₁ hRk₁
  refine ⟨{ N := f₀.V, N' := f₁.V, N'' := f₂.V, ev := v₀, ev' := v₁, ev'' := v₂, h₀ := i₀, h₁ := i₁, h₂ := i₂,
            B₁ := dif f₁ f₀ t₁.V, B₂ := dif f₂ f₁ t₂.V, F := fun w => dE L w Y f₀, F' := fun w => dE L w X₁ f₁,
            F'' := fun w => dE L w X₂ f₂,
            c₁ := dif_cmp σ hY.bc _ _ hV₁ j₁ j₀, c₂ := dif_cmp σ he₁.bc _ _ hV₂ j₂ j₁,
            cF := fun w => dif_cmp σ hY.bc _ _ (hY.lin _) j₀ j₀, cF' := fun w => dif_cmp σ he₁.bc _ _ (he₁.lin _) j₁ j₁,
            cF'' := fun w => dif_cmp σ he₂.bc _ _ (he₂.lin _) j₂ j₂,
            rk := rkk Y f₀ hRk, rk' := rkk X₁ f₁ hRk₁, rk'' := rkk X₂ f₂ hRk₂,
            cm₁ := fun w v => differential_idempotent_comm L f₁ f₀ t₁.V q₁.2.1.1 w v, cm₂ := fun w v => differential_idempotent_comm L f₂ f₁ t₂.V q₂.2.1.1 w v,
            ssp := fun w => ?_, superspecial_iff' := fun w => ?_, ord := fun w => ?_, ord' := fun w => ?_, nil := fun w => ?_ }⟩
  · rw [((n₀ w).2.1 X₁ t₁ f₁).1, tangentKernelAtPlace_eq_lieAtPlace_iff L w X₁ f₁ f₀]
  · rw [((n₀ w).2.1 X₁ t₁ f₁).2.2.1, ((n₁ w).2.1 X₂ t₂ f₂).1, tangentKernelAtPlace_eq_lieAtPlace_iff L w X₂ f₂ f₁]
  · rw [((n₀ w).2.1 X₁ t₁ f₁).2.1, tangentKernelAtPlace_eq_bot_iff L w X₁ f₁ f₀]
  · rw [((n₀ w).2.2.2.2.2.1 X₁ t₁.F q₁.1).2.1, ((n₁ w).2.1 X₂ t₂ f₂).2.1, tangentKernelAtPlace_eq_bot_iff L w X₂ f₂ f₁]
  · rw [((n₀ w).1 X₂ τ₃ f₂), tangentKernelAtPlace_eq_lieAtPlace_iff L w X₂ f₂ f₀, hV₃, dif_comp f₂ f₁ f₀]
    rfl
end MiddleDegreeVanishing.HeckeCorrespondence.HomDifferentials
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.StrataDeterminantEquations
open MiddleDegreeVanishing.HeckeCorrespondence.HomDifferentials
section
variable {κ N N' N'' : Type} [Field κ] [AddCommGroup N] [Module κ N] [AddCommGroup N'] [Module κ N']
  [AddCommGroup N''] [Module κ N'']
def Ind (a b : N) : Prop := ∀ α β : κ, α • a + β • b = 0 → α = 0 ∧ β = 0
def dt {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ξ₁ ξ₂ : M →ₗ[A] A) (a b : M) : A :=
  ξ₁ a * ξ₂ b - ξ₁ b * ξ₂ a
theorem ex_fn {v : N} (hv : v ≠ 0) : ∃ η : N →ₗ[κ] κ, η v ≠ 0 := by
  by_contra h
  exact hv ((Module.forall_dual_apply_eq_zero_iff κ v).1 fun f => by_contra fun e => h ⟨f, e⟩)
theorem two_span {W : Submodule κ N} (hW : Module.finrank κ W = 2) {a b : N} (ha : a ∈ W) (hb : b ∈ W)
    (hi : Ind (κ := κ) a b) {z : N} (hz : z ∈ W) : ∃ α β : κ, z = α • a + β • b := by
  have := Module.finite_of_finrank_pos (R := κ) (M := W) (by omega)
  have LI : LinearIndependent κ ![(⟨a, ha⟩ : W), ⟨b, hb⟩] :=
    LinearIndependent.pair_iff.2 fun s t h => hi s t (by simpa using congrArg Subtype.val h)
  have h2 := LI.span_eq_top_of_card_eq_finrank' (by simp [hW])
  have h3 : (⟨z, hz⟩ : W) ∈ Submodule.span κ (Set.range ![(⟨a, ha⟩ : W), ⟨b, hb⟩]) := by rw [h2]; trivial
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at h3
  obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.1 h3
  exact ⟨α, β, by simpa using (congrArg Subtype.val h).symm⟩
theorem Ind.independent_of_det_ne_zero {ξ₁ ξ₂ : N →ₗ[κ] κ} {a b : N} (h : dt ξ₁ ξ₂ a b ≠ 0) : Ind (κ := κ) a b := by
  intro α β e
  have e₁ : α * ξ₁ a + β * ξ₁ b = 0 := by simpa using congrArg ξ₁ e
  have e₂ : α * ξ₂ a + β * ξ₂ b = 0 := by simpa using congrArg ξ₂ e
  unfold dt at h
  constructor
  · have : α * (ξ₁ a * ξ₂ b - ξ₁ b * ξ₂ a) = 0 := by linear_combination ξ₂ b * e₁ - ξ₁ b * e₂
    exact (mul_eq_zero.1 this).resolve_right h
  · have : β * (ξ₁ a * ξ₂ b - ξ₁ b * ξ₂ a) = 0 := by linear_combination ξ₁ a * e₂ - ξ₂ a * e₁
    exact (mul_eq_zero.1 this).resolve_right h
theorem Ind.ne {a b : N} (h : Ind (κ := κ) a b) : a ≠ 0 := fun e =>
  one_ne_zero (h 1 0 (by simp [e])).1
theorem Ind.exists_det_ne_zero_of_independent {a b : N} (h : Ind (κ := κ) a b) : ∃ ξ₁ ξ₂ : N →ₗ[κ] κ, dt ξ₁ ξ₂ a b ≠ 0 := by
  obtain ⟨ξ₁, h₁⟩ := ex_fn (κ := κ) h.ne
  have hb : b - (ξ₁ b / ξ₁ a) • a ≠ 0 := fun e => by
    have := (h (-(ξ₁ b / ξ₁ a)) 1 (by rw [← e]; simp [sub_eq_add_neg, add_comm])).2
    exact one_ne_zero this
  obtain ⟨ξ₂, h₂⟩ := ex_fn (κ := κ) hb
  refine ⟨ξ₁, ξ₂, fun e => h₂ ?_⟩
  unfold dt at e
  simp only [map_sub, map_smul, smul_eq_mul]
  field_simp
  linear_combination e
theorem det_ne_zero_of_independent {W : Submodule κ N} (hW : Module.finrank κ W = 2) {ξ₁ ξ₂ : N →ₗ[κ] κ} {p q a b : N} (hp : p ∈ W) (hq : q ∈ W)
    (ha : a ∈ W) (hb : b ∈ W) (h : dt ξ₁ ξ₂ p q ≠ 0) (hi : Ind (κ := κ) a b) : dt ξ₁ ξ₂ a b ≠ 0 := by
  obtain ⟨α₁, β₁, rfl⟩ := two_span hW hp hq (Ind.independent_of_det_ne_zero h) ha
  obtain ⟨α₂, β₂, rfl⟩ := two_span hW hp hq (Ind.independent_of_det_ne_zero h) hb
  have e : dt ξ₁ ξ₂ (α₁ • p + β₁ • q) (α₂ • p + β₂ • q) = (α₁ * β₂ - α₂ * β₁) * dt ξ₁ ξ₂ p q := by
    simp only [dt, map_add, map_smul, smul_eq_mul]; ring
  rw [e]
  refine mul_ne_zero (fun z => ?_) h
  have z' : α₁ * β₂ = α₂ * β₁ := sub_eq_zero.1 z
  have h1 := hi β₂ (-β₁) (by
    have : β₂ • (α₁ • p + β₁ • q) + (-β₁) • (α₂ • p + β₂ • q) = (α₁ * β₂ - α₂ * β₁) • p := by module
    rw [this, z, zero_smul])
  have h2 := hi α₂ (-α₁) (by
    have : α₂ • (α₁ • p + β₁ • q) + (-α₁) • (α₂ • p + β₂ • q) = -(α₁ * β₂ - α₂ * β₁) • q := by module
    rw [this, z, neg_zero, zero_smul])
  have b0 : β₁ = 0 := neg_eq_zero.1 h1.2
  have a0 : α₁ = 0 := neg_eq_zero.1 h2.2
  exact hi.ne (by simp [a0, b0])
theorem core {W' : Submodule κ N'} {W'' : Submodule κ N''} (h' : Module.finrank κ W' = 2) (h'' : Module.finrank κ W'' = 2)
    (B₁ : N' →ₗ[κ] N) (B₂ : N'' →ₗ[κ] N') (hB : ∀ z ∈ W'', B₂ z ∈ W') (η : N →ₗ[κ] κ) {v' : N'} (m' : v' ∈ W') (n' : v' ≠ 0)
    (k' : B₁ v' = 0) {v'' : N''} (m'' : v'' ∈ W'') (n'' : v'' ≠ 0) (k'' : B₂ v'' = 0) {p : N''} (hp : p ∈ W'')
    (np : B₂ p ≠ 0) {q : N'} (hq : q ∈ W') (nq : η (B₁ q) ≠ 0) :
    (∀ z ∈ W'', B₁ (B₂ z) = 0) ↔ η (B₁ (B₂ p)) = 0 := by
  refine ⟨fun h => by rw [h p hp, map_zero], fun h z hz => ?_⟩
  have i₁ : Ind (κ := κ) p v'' := fun α β e => by
    have e₁ : α • B₂ p = 0 := by simpa [k''] using congrArg B₂ e
    have a0 := (smul_eq_zero.1 e₁).resolve_right np
    subst a0
    exact ⟨rfl, (smul_eq_zero.1 (by simpa using e)).resolve_right n''⟩
  have i₂ : Ind (κ := κ) q v' := fun α β e => by
    have e₁ : α * η (B₁ q) = 0 := by simpa [k'] using congrArg (η ∘ₗ B₁) e
    have a0 := (mul_eq_zero.1 e₁).resolve_right nq
    subst a0
    exact ⟨rfl, (smul_eq_zero.1 (by simpa using e)).resolve_right n'⟩
  obtain ⟨α, β, rfl⟩ := two_span h'' hp m'' i₁ hz
  obtain ⟨γ, δ, e⟩ := two_span h' hq m' i₂ (hB p hp)
  have c0 : γ = 0 := by
    rw [e] at h
    have : γ * η (B₁ q) = 0 := by simpa [k'] using h
    exact (mul_eq_zero.1 this).resolve_right nq
  simp [e, c0, k', k'']
end
section
variable {κ N N' : Type} [Field κ] [AddCommGroup N] [Module κ N] [AddCommGroup N'] [Module κ N']
theorem ex_pair (F : N →ₗ[κ] N) (hr : Module.finrank κ (LinearMap.range F) = 2) :
    ∃ a b, Ind (κ := κ) (F a) (F b) := by
  have := Module.finite_of_finrank_pos (R := κ) (M := LinearMap.range F) (by omega)
  let bs := Module.finBasisOfFinrankEq κ (LinearMap.range F) hr
  obtain ⟨a, ha⟩ := (bs 0).2
  obtain ⟨b, hb⟩ := (bs 1).2
  refine ⟨a, b, fun α β e => ?_⟩
  have h := Fintype.linearIndependent_iff.1 bs.linearIndependent ![α, β] (by
    rw [Fin.sum_univ_two]; apply Subtype.ext; simpa [ha, hb] using e)
  exact ⟨h 0, h 1⟩
theorem ind_map (B : N' →ₗ[κ] N) {a b : N'} (h : Ind (κ := κ) (B a) (B b)) : Ind (κ := κ) a b := fun α β e =>
  h α β (by simpa using congrArg B e)
theorem ord_of_ind {B : N' →ₗ[κ] N} {F : N' →ₗ[κ] N'} (hr : Module.finrank κ (LinearMap.range F) = 2) {a b : N'}
    (h : Ind (κ := κ) (B (F a)) (B (F b))) (v : N') (hv : B (F v) = 0) : F v = 0 := by
  obtain ⟨α, β, e⟩ := two_span hr ⟨a, rfl⟩ ⟨b, rfl⟩ (ind_map B h) (z := F v) ⟨v, rfl⟩
  have := h α β (by simpa [e] using hv)
  rw [e, this.1, this.2]; simp
theorem ind_of_ord {B : N' →ₗ[κ] N} {F : N' →ₗ[κ] N'} {a b : N'} (H : ∀ v, B (F v) = 0 → F v = 0)
    (h : Ind (κ := κ) (F a) (F b)) : Ind (κ := κ) (B (F a)) (B (F b)) := fun α β e =>
  h α β (by simpa using H (α • a + β • b) (by simpa using e))
end
variable {O W : Type} [CommRing O] [StarRing O] [Fintype W] (L : SplitPlaceIdempotents₂ O W)
  {T κ : Type} [CommRing T] [Field κ] {g : ℕ} {M M' M'' : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
  [Module.Projective T M] [AddCommGroup M'] [Module T M'] [Module.Finite T M'] [Module.Projective T M']
  [AddCommGroup M''] [Module T M''] {D₁ : M' →ₗ[T] M} {D₂ : M'' →ₗ[T] M'} {E : W → M →ₗ[T] M} {E' : W → M' →ₗ[T] M'}
  {E'' : W → M'' →ₗ[T] M''}
theorem ev_sep {N : Type} [AddCommGroup N] [Module κ N] {σ : T →+* κ} {ev : M →+ N} (H : IsBaseChangeEvaluation₂ σ ev)
    (hs : Function.Surjective σ) {m : M} (hm : ev m ≠ 0) : ∃ ξ : M →ₗ[T] T, σ (ξ m) ≠ 0 := by
  obtain ⟨η, h⟩ := ex_fn (κ := κ) hm
  obtain ⟨ξ, hξ⟩ := H.lift hs η
  exact ⟨ξ, by rw [hξ]; exact h⟩
theorem ev_zero {N : Type} [AddCommGroup N] [Module κ N] {σ : T →+* κ} {ev : M →+ N} (H : IsBaseChangeEvaluation₂ σ ev) (ξ : M →ₗ[T] T)
    {m : M} (hm : ev m = 0) : σ (ξ m) = 0 := by
  obtain ⟨ξ', h⟩ := H.fn ξ
  rw [← h, hm, map_zero]
theorem det_apply_baseChange {N : Type} [AddCommGroup N] [Module κ N] {σ : T →+* κ} {ev : M →+ N} {ξ₁ ξ₂ : M →ₗ[T] T} {η₁ η₂ : N →ₗ[κ] κ}
    (h₁ : ∀ m, η₁ (ev m) = σ (ξ₁ m)) (h₂ : ∀ m, η₂ (ev m) = σ (ξ₂ m)) (a b : M) :
    dt η₁ η₂ (ev a) (ev b) = σ (dt ξ₁ ξ₂ a b) := by
  simp only [dt, map_sub, map_mul, h₁, h₂]
theorem fb₁ {σ : T →+* κ} {Y : AbelianSchemeWithAction₂ O κ g} (f : ClosedPointLieData₂ L σ D₁ D₂ E E' E'' Y) (w : W) (m : M') :
    f.B₁ (f.F' w (f.ev' m)) = f.ev (D₁ (E' w m)) := by rw [f.cF', f.c₁]
theorem fb₂ {σ : T →+* κ} {Y : AbelianSchemeWithAction₂ O κ g} (f : ClosedPointLieData₂ L σ D₁ D₂ E E' E'' Y) (w : W) (m : M'') :
    f.B₂ (f.F'' w (f.ev'' m)) = f.ev' (D₂ (E'' w m)) := by rw [f.cF'', f.c₂]
theorem fb₃ {σ : T →+* κ} {Y : AbelianSchemeWithAction₂ O κ g} (f : ClosedPointLieData₂ L σ D₁ D₂ E E' E'' Y) (w : W) (m : M'') :
    f.B₁ (f.B₂ (f.F'' w (f.ev'' m))) = f.ev (D₁ (D₂ (E'' w m))) := by rw [fb₂, f.c₁]
theorem not_superspecial_open {σ₀ : T →+* κ} (hs : Function.Surjective σ₀) {Y₀ : AbelianSchemeWithAction₂ O κ g} (f₀ : ClosedPointLieData₂ L σ₀ D₁ D₂ E E' E'' Y₀) (w : W)
    (h : ¬ L.SSp w Y₀) : ∃ t : T, σ₀ t ≠ 0 ∧ ∀ (σ : T →+* κ) (Y : AbelianSchemeWithAction₂ O κ g) (f : ClosedPointLieData₂ L σ D₁ D₂ E E' E'' Y), σ t ≠ 0 → ¬ L.SSp w Y := by
  rw [f₀.ssp] at h
  obtain ⟨v, hv⟩ := not_forall.1 h
  obtain ⟨m, rfl⟩ := f₀.h₁.surj v
  rw [fb₁] at hv
  obtain ⟨ξ, hξ⟩ := ev_sep f₀.h₀ hs hv
  refine ⟨ξ (D₁ (E' w m)), hξ, fun σ Y f ht hS => ht ?_⟩
  have := (f.ssp w).1 hS (f.ev' m)
  rw [fb₁] at this
  exact ev_zero f.h₀ ξ this
theorem open_nil {σ₀ : T →+* κ} (hs : Function.Surjective σ₀) {Y₀ : AbelianSchemeWithAction₂ O κ g} (f₀ : ClosedPointLieData₂ L σ₀ D₁ D₂ E E' E'' Y₀) (w : W)
    (h : ¬ L.Nil w Y₀) : ∃ t : T, σ₀ t ≠ 0 ∧ ∀ (σ : T →+* κ) (Y : AbelianSchemeWithAction₂ O κ g) (f : ClosedPointLieData₂ L σ D₁ D₂ E E' E'' Y), σ t ≠ 0 → ¬ L.Nil w Y := by
  rw [f₀.nil] at h
  obtain ⟨v, hv⟩ := not_forall.1 h
  obtain ⟨m, rfl⟩ := f₀.h₂.surj v
  rw [fb₃] at hv
  obtain ⟨ξ, hξ⟩ := ev_sep f₀.h₀ hs hv
  refine ⟨ξ (D₁ (D₂ (E'' w m))), hξ, fun σ Y f ht hS => ht ?_⟩
  have := (f.nil w).1 hS (f.ev'' m)
  rw [fb₃] at this
  exact ev_zero f.h₀ ξ this
theorem open_ord {σ₀ : T →+* κ} (hs : Function.Surjective σ₀) {Y₀ : AbelianSchemeWithAction₂ O κ g} (f₀ : ClosedPointLieData₂ L σ₀ D₁ D₂ E E' E'' Y₀) (w : W)
    (h : L.IsOrdinaryAt₂ w Y₀) : ∃ t : T, σ₀ t ≠ 0 ∧ ∀ (σ : T →+* κ) (Y : AbelianSchemeWithAction₂ O κ g) (f : ClosedPointLieData₂ L σ D₁ D₂ E E' E'' Y), σ t ≠ 0 → L.IsOrdinaryAt₂ w Y := by
  rw [f₀.ord] at h
  obtain ⟨a, b, hi⟩ := ex_pair (f₀.F' w) (f₀.rk' w)
  obtain ⟨m₁, rfl⟩ := f₀.h₁.surj a
  obtain ⟨m₂, rfl⟩ := f₀.h₁.surj b
  obtain ⟨η₁, η₂, hη⟩ := (ind_of_ord h hi).exists_det_ne_zero_of_independent
  obtain ⟨ξ₁, h₁⟩ := f₀.h₀.lift hs η₁
  obtain ⟨ξ₂, h₂⟩ := f₀.h₀.lift hs η₂
  rw [fb₁, fb₁, det_apply_baseChange (fun m => (h₁ m).symm) (fun m => (h₂ m).symm)] at hη
  refine ⟨_, hη, fun σ Y f ht => ?_⟩
  obtain ⟨ζ₁, k₁⟩ := f.h₀.fn ξ₁
  obtain ⟨ζ₂, k₂⟩ := f.h₀.fn ξ₂
  rw [← det_apply_baseChange k₁ k₂, ← fb₁, ← fb₁] at ht
  exact (f.ord w).2 (ord_of_ind (f.rk' w) (Ind.independent_of_det_ne_zero ht))
theorem eq_det {σ₀ : T →+* κ} (hs : Function.Surjective σ₀) {Y₀ : AbelianSchemeWithAction₂ O κ g} (f₀ : ClosedPointLieData₂ L σ₀ D₁ D₂ E E' E'' Y₀) (w : W) :
    ∃ s e : T, σ₀ s ≠ 0 ∧ ∀ (σ : T →+* κ) (Y : AbelianSchemeWithAction₂ O κ g) (f : ClosedPointLieData₂ L σ D₁ D₂ E E' E'' Y), σ s ≠ 0 →
      (L.IsOrdinaryAt₂ w Y ↔ σ e ≠ 0) := by
  obtain ⟨a, b, hi⟩ := ex_pair (f₀.F' w) (f₀.rk' w)
  obtain ⟨c, d, hj⟩ := ex_pair (f₀.F w) (f₀.rk w)
  obtain ⟨m₁, rfl⟩ := f₀.h₁.surj a
  obtain ⟨m₂, rfl⟩ := f₀.h₁.surj b
  obtain ⟨u₁, rfl⟩ := f₀.h₀.surj c
  obtain ⟨u₂, rfl⟩ := f₀.h₀.surj d
  obtain ⟨η₁, η₂, hη⟩ := hi.exists_det_ne_zero_of_independent
  obtain ⟨ζ₁, ζ₂, hζ⟩ := hj.exists_det_ne_zero_of_independent
  obtain ⟨ξ₁, h₁⟩ := f₀.h₁.lift hs η₁
  obtain ⟨ξ₂, h₂⟩ := f₀.h₁.lift hs η₂
  obtain ⟨ν₁, k₁⟩ := f₀.h₀.lift hs ζ₁
  obtain ⟨ν₂, k₂⟩ := f₀.h₀.lift hs ζ₂
  rw [f₀.cF', f₀.cF', det_apply_baseChange (fun m => (h₁ m).symm) (fun m => (h₂ m).symm)] at hη
  rw [f₀.cF, f₀.cF, det_apply_baseChange (fun m => (k₁ m).symm) (fun m => (k₂ m).symm)] at hζ
  refine ⟨_, dt ν₁ ν₂ (D₁ (E' w m₁)) (D₁ (E' w m₂)), by rw [map_mul]; exact mul_ne_zero hη hζ, fun σ Y f hσ => ?_⟩
  rw [map_mul] at hσ
  obtain ⟨p₁, l₁⟩ := f.h₁.fn ξ₁
  obtain ⟨p₂, l₂⟩ := f.h₁.fn ξ₂
  obtain ⟨q₁, r₁⟩ := f.h₀.fn ν₁
  obtain ⟨q₂, r₂⟩ := f.h₀.fn ν₂
  have P1 : dt p₁ p₂ (f.F' w (f.ev' m₁)) (f.F' w (f.ev' m₂)) ≠ 0 := by
    rw [f.cF', f.cF', det_apply_baseChange l₁ l₂]; exact left_ne_zero_of_mul hσ
  have P2 : dt q₁ q₂ (f.F w (f.ev u₁)) (f.F w (f.ev u₂)) ≠ 0 := by
    rw [f.cF, f.cF, det_apply_baseChange r₁ r₂]; exact right_ne_zero_of_mul hσ
  rw [← det_apply_baseChange r₁ r₂, ← fb₁, ← fb₁]
  refine ⟨fun hO => ?_, fun hd => (f.ord w).2 (ord_of_ind (f.rk' w) (Ind.independent_of_det_ne_zero hd))⟩
  refine det_ne_zero_of_independent (f.rk w) ⟨_, rfl⟩ ⟨_, rfl⟩ ?_ ?_ P2 (ind_of_ord ((f.ord w).1 hO) (Ind.independent_of_det_ne_zero P1))
  · exact ⟨_, (f.cm₁ w _).symm⟩
  · exact ⟨_, (f.cm₁ w _).symm⟩
theorem eq_nil {σ₀ : T →+* κ} (hs : Function.Surjective σ₀) {Y₀ : AbelianSchemeWithAction₂ O κ g} (f₀ : ClosedPointLieData₂ L σ₀ D₁ D₂ E E' E'' Y₀) (w : W)
    (h : ¬ L.SSp w Y₀) : ∃ s e : T, σ₀ s ≠ 0 ∧ ∀ (σ : T →+* κ) (Y : AbelianSchemeWithAction₂ O κ g) (f : ClosedPointLieData₂ L σ D₁ D₂ E E' E'' Y), σ s ≠ 0 →
      ¬ L.IsOrdinaryAt₂ w Y → (L.Nil w Y ↔ σ e = 0) := by
  obtain ⟨v₁, hv₁⟩ := not_forall.1 (fun H => h ((f₀.ssp w).2 H))
  obtain ⟨v₂, hv₂⟩ := not_forall.1 (fun H => h ((f₀.superspecial_iff' w).2 H))
  obtain ⟨m₁, rfl⟩ := f₀.h₁.surj v₁
  obtain ⟨m₂, rfl⟩ := f₀.h₂.surj v₂
  rw [fb₁] at hv₁
  rw [fb₂] at hv₂
  obtain ⟨ξ₁, h₁⟩ := ev_sep f₀.h₀ hs hv₁
  obtain ⟨ξ₂, h₂⟩ := ev_sep f₀.h₁ hs hv₂
  refine ⟨ξ₁ (D₁ (E' w m₁)) * ξ₂ (D₂ (E'' w m₂)), ξ₁ (D₁ (D₂ (E'' w m₂))), by rw [map_mul]; exact mul_ne_zero h₁ h₂,
    fun σ Y f hσ hO => ?_⟩
  rw [map_mul] at hσ
  obtain ⟨η₁, k₁⟩ := f.h₀.fn ξ₁
  obtain ⟨η₂, k₂⟩ := f.h₁.fn ξ₂
  have e₁ : f.B₂ (f.F'' w (f.ev'' m₂)) ≠ 0 := fun e => right_ne_zero_of_mul hσ (by
    rw [← k₂, ← f.c₂ , ← f.cF'', e, map_zero])
  have e₂ : η₁ (f.B₁ (f.F' w (f.ev' m₁))) ≠ 0 := by
    rw [fb₁, k₁]; exact left_ne_zero_of_mul hσ
  obtain ⟨x₁, hx₁⟩ := not_forall.1 ((f.ord w).not.1 hO)
  obtain ⟨x₂, hx₂⟩ := not_forall.1 ((f.ord' w).not.1 hO)
  obtain ⟨a₁, b₁⟩ := Classical.not_imp.1 hx₁
  obtain ⟨a₂, b₂⟩ := Classical.not_imp.1 hx₂
  have C := core (f.rk' w) (f.rk'' w) f.B₁ f.B₂ (fun z ⟨v, e⟩ => ⟨f.B₂ v, by rw [← e, f.cm₂]⟩) η₁ ⟨x₁, rfl⟩ b₁ a₁
    ⟨x₂, rfl⟩ b₂ a₂ ⟨_, rfl⟩ e₁ ⟨_, rfl⟩ e₂
  rw [f.nil, ← k₁, ← fb₃, ← C]
  exact ⟨fun H z ⟨v, e⟩ => e ▸ H v, fun H v => H _ ⟨v, rfl⟩⟩
end MiddleDegreeVanishing.HeckeCorrespondence.StrataDeterminantEquations
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace StrataLocallyClosedEquations
section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
variable {κ : Type} [Field κ] {X : SmallScheme₄}
theorem pt_of_mem {T : Type} [CommRing T] (f : X ⟶ Sp κ) (u : Sp T ⟶ X) [IsOpenImmersion u] (α : κ →+* T)
    (hu : u ≫ f = spm α) (x : RationalPointOver f) (hx : x.pt ∈ Set.range u) :
    ∃ σ : T →+* κ, σ.comp α = RingHom.id κ ∧ x.1 = spm σ ≫ u := by
  have hr : Set.range x.1 ⊆ Set.range u := by
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (closedPoint κ)]
  let l := IsOpenImmersion.lift u x.1 hr
  have hl : l ≫ u = x.1 := IsOpenImmersion.lift_fac u x.1 hr
  let s : CommRingCat.of T ⟶ CommRingCat.of κ := Spec.preimage l
  have hs : Spec.map s = l := Spec.map_preimage _
  refine ⟨s.hom, ?_, ?_⟩
  · have h1 : spm (s.hom.comp α) = 𝟙 _ := by
      have : spm (s.hom.comp α) = l ≫ spm α := by
        rw [← hs]; exact Spec.map_comp _ _
      rw [this, ← hu, ← Category.assoc, hl]; exact x.2
    have := Spec.map_injective (h1.trans (Spec.map_id (CommRingCat.of κ)).symm)
    exact congrArg CommRingCat.Hom.hom this
  · rw [← hl, ← hs]; rfl
theorem mem_basic {T : Type} [CommRing T] (σ : T →+* κ) (t : T) :
    (spm σ) (closedPoint κ) ∈ PrimeSpectrum.basicOpen t ↔ σ t ≠ 0 := by
  show t ∉ (Ideal.comap σ (closedPoint κ).asIdeal) ↔ _
  rw [Ideal.mem_comap]
  show σ t ∉ maximalIdeal κ ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
variable {U : X.Opens} (hU : IsAffineOpen U)
theorem chart (f : X ⟶ Sp κ) : ∃ α : κ →+* Γ(X, U), (hU.fromSpec : Sp Γ(X, U) ⟶ X) ≫ f = spm α ∧
    ∀ x : RationalPointOver f, x.pt ∈ U → ∃ σ : Γ(X, U) →+* κ, σ.comp α = RingHom.id κ ∧ x.1 = spm σ ≫ (hU.fromSpec : Sp Γ(X, U) ⟶ X) ∧
      ∀ t : Γ(X, U), x.pt ∈ X.basicOpen t ↔ σ t ≠ 0 := by
  let φ : CommRingCat.of κ ⟶ Γ(X, U) := Spec.preimage (hU.fromSpec ≫ f)
  have hφ : spm φ.hom = (hU.fromSpec : Sp Γ(X, U) ⟶ X) ≫ f := Spec.map_preimage _
  refine ⟨φ.hom, hφ.symm, fun x hx => ?_⟩
  obtain ⟨σ, h1, h2⟩ := pt_of_mem (T := Γ(X, U)) f hU.fromSpec φ.hom hφ.symm x (by rw [hU.range_fromSpec]; exact hx)
  refine ⟨σ, h1, h2, fun t => ?_⟩
  rw [← mem_basic σ t]
  have hp : x.pt = hU.fromSpec ((spm σ) (closedPoint κ)) := by
    show x.1 _ = _
    rw [h2]; rfl
  rw [hp, ← hU.fromSpec_preimage_basicOpen]
  rfl
theorem noeth (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (α : κ →+* Γ(X, U))
    (h : (hU.fromSpec : Sp Γ(X, U) ⟶ X) ≫ f = spm α) : IsNoetherianRing Γ(X, U) := by
  have : LocallyOfFiniteType (spm α) := by rw [← h]; infer_instance
  have h2 : RingHom.FiniteType α := HasRingHomProperty.Spec_iff.mp ‹_›
  let _ := α.toAlgebra
  have : Algebra.FiniteType κ Γ(X, U) := (RingHom.finiteType_algebraMap).1 h2
  exact Algebra.FiniteType.isNoetherianRing κ _
end
section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS lieEx_holds)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence.HomDifferentials MiddleDegreeVanishing.HeckeCorrespondence.HomDifferentials MiddleDegreeVanishing.HeckeCorrespondence.StrataLocallyClosedEquations
structure Fam {O W : Type} [CommRing O] [StarRing O] [Fintype W] (T : Type) [CommRing T] where
  M : Type
  M' : Type
  M'' : Type
  [a₀ : AddCommGroup M]
  [a₁ : AddCommGroup M']
  [a₂ : AddCommGroup M'']
  [b₀ : Module T M]
  [b₁ : Module T M']
  [b₂ : Module T M'']
  [c₀ : Module.Finite T M]
  [c₁ : Module.Finite T M']
  [d₀ : Module.Projective T M]
  [d₁ : Module.Projective T M']
  D₁ : M' →ₗ[T] M
  D₂ : M'' →ₗ[T] M'
  E : W → M →ₗ[T] M
  E' : W → M' →ₗ[T] M'
  E'' : W → M'' →ₗ[T] M''
attribute [instance] Fam.a₀ Fam.a₁ Fam.a₂ Fam.b₀ Fam.b₁ Fam.b₂ Fam.c₀ Fam.c₁ Fam.d₀ Fam.d₁
variable (c : Cy)
instance : IsAlgClosed c.κ := c.tr.cl'
theorem l_zero : (c.L.l : c.κ) = 0 := by
  have h1 : (c.L.l : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  rwa [map_natCast, map_natCast] at h3
theorem specialFibre_inclusion_comp : c.ia ≫ c.S.f = c.A.fs ≫ spm c.sκ := by
  show (c.A.i ≫ c.a) ≫ c.S.f = _
  rw [Category.assoc, c.sq.w, ← Category.assoc, c.A.sqs.w, Category.assoc]
  show c.A.fs ≫ spm (residue c.𝒪) ≫ spm c.r = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem rk_at (hA : ObjAt) {x : c.A.Pts} {u : NaiveModuliObject₃ c.i c.κ} (h : c.AtK x u) : c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u) :=
  have : IsLocalHom c.sκ := inferInstanceAs (IsLocalHom ((residue c.𝒪).comp c.r))
  (hA c.toCx).2.2.2.2.2.2 c.κ c.sκ _ u h
theorem obj_at (hA : ObjAt) (x : RationalPointOver c.A.fs) : ∃ u, c.AtK ⟨x.1, x.2⟩ u :=
  (hA c.toCx).1 c.κ c.sκ _ (by
    rw [Category.assoc, specialFibre_inclusion_comp, ← Category.assoc, x.2, Category.id_comp])
theorem fam (hA : ObjAt) (hK : LocalIsogenyCalculus₂) (hR : RkCalc) (hN : NilCalc) [LocallyOfFiniteType c.A.fs] {U : c.A.Xs.Opens} (hU : IsAffineOpen U) :
    ∃ F : Fam (O := c.D.O) (W := c.D.I) Γ(c.A.Xs, U), ∀ x : RationalPointOver c.A.fs, x.pt ∈ U → ∃ σ : Γ(c.A.Xs, U) →+* c.κ,
      Function.Surjective σ ∧ (∀ t : Γ(c.A.Xs, U), x.pt ∈ c.A.Xs.basicOpen t ↔ σ t ≠ 0) ∧
      ∀ u, c.AtK ⟨x.1, x.2⟩ u → Nonempty (ClosedPointLieData₂ c.L σ F.D₁ F.D₂ F.E F.E' F.E'' (underlyingSchemeWithAction u)) := by
  obtain ⟨α, hα, hx⟩ := chart hU c.A.fs
  have := noeth hU c.A.fs α hα
  have hl : (c.L.l : Γ(c.A.Xs, U)) = 0 := by rw [← map_natCast α, l_zero, map_zero]
  let s : c.O₀ →+* Γ(c.A.Xs, U) := α.comp c.sκ
  let xT : Sp Γ(c.A.Xs, U) ⟶ c.S.X := hU.fromSpec ≫ c.ia
  have hxT : xT ≫ c.S.f = spm s := by
    show (hU.fromSpec ≫ c.ia) ≫ _ = _
    rw [Category.assoc, specialFibre_inclusion_comp, ← Category.assoc, hα]
    exact (Spec.map_comp _ _).symm
  obtain ⟨u, hu⟩ := (hA c.toCx).1 _ s xT hxT
  obtain ⟨X', ⟨τ₁⟩⟩ := (hK.tw _ _ c.L _ _ hl).1 1 (underlyingSchemeWithAction u)
  obtain ⟨X'', ⟨τ₂⟩⟩ := (hK.tw _ _ c.L _ _ hl).1 1 X'
  obtain ⟨d⟩ := (lieEx_holds _ _ (underlyingSchemeWithAction u).X).1
  obtain ⟨d'⟩ := (lieEx_holds _ _ X'.X).1
  obtain ⟨d''⟩ := (lieEx_holds _ _ X''.X).1
  refine ⟨{ M := d.V, M' := d'.V, M'' := d''.V, D₁ := dif d' d τ₁.V, D₂ := dif d'' d' τ₂.V,
            E := fun w => dE c.L w _ d, E' := fun w => dE c.L w _ d', E'' := fun w => dE c.L w _ d'' }, fun x hxU => ?_⟩
  obtain ⟨σ, h1, h2, h3⟩ := hx x hxU
  have hs : Function.Surjective σ := fun a => ⟨α a, by simpa using congrArg (· a) (congrArg DFunLike.coe h1)⟩
  refine ⟨σ, hs, h3, fun v hv => ?_⟩
  have e1 : σ.comp s = c.sκ := by
    show σ.comp (α.comp c.sκ) = _
    rw [← RingHom.comp_assoc, h1, RingHom.id_comp]
  have hv' : c.toCx.At (σ.comp s) (spm σ ≫ xT) v := by
    rw [e1]
    show c.toCx.At c.sκ (spm σ ≫ hU.fromSpec ≫ c.ia) v
    rw [← Category.assoc, ← h2]
    exact hv
  obtain ⟨gv, hg⟩ := ((hA c.toCx).2.2.1 _ _ s σ xT u v hu).1 hv'
  exact nonempty_fibreDatum c.L hK hR hN hl σ hs τ₁ τ₂ d d' d'' (underlyingSchemeWithAction v) gv ⟨hg.1, hg.2.1⟩ (rk_at c hA hv)
end
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence.HomDifferentials MiddleDegreeVanishing.HeckeCorrespondence.HomDifferentials MiddleDegreeVanishing.HeckeCorrespondence.StrataDeterminantEquations MiddleDegreeVanishing.HeckeCorrespondence.StrataLocallyClosedEquations
variable (c : Cy)
theorem locallyOfFiniteType_specialFibre₃ : LocallyOfFiniteType c.A.fs := by
  have := SmoothOfRelativeDimension.smooth c.D.g c.A.f
  exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) c.A.sqs inferInstance
theorem closed_of (hA : ObjAt) (hK : LocalIsogenyCalculus₂) (hR : RkCalc) (hN : NilCalc) (Q : AbelianSchemeWithAction₂ c.D.O c.κ c.D.g → Prop)
    (h : ∀ (T : Type) [CommRing T] (F : Fam (O := c.D.O) (W := c.D.I) T) (σ₀ : T →+* c.κ) (Y₀ : AbelianSchemeWithAction₂ c.D.O c.κ c.D.g),
      Function.Surjective σ₀ → ClosedPointLieData₂ c.L σ₀ F.D₁ F.D₂ F.E F.E' F.E'' Y₀ → ¬ Q Y₀ → ∃ t : T, σ₀ t ≠ 0 ∧
        ∀ (σ : T →+* c.κ) (Y : AbelianSchemeWithAction₂ c.D.O c.κ c.D.g), ClosedPointLieData₂ c.L σ F.D₁ F.D₂ F.E F.E' F.E'' Y → σ t ≠ 0 → ¬ Q Y) :
    PtClosed (c.Has Q) := by
  intro y hy
  have := locallyOfFiniteType_specialFibre₃ c
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y.pt) trivial
  obtain ⟨F, hF⟩ := fam c hA hK hR hN hU
  obtain ⟨σ₀, hs, hb, hf⟩ := hF y hyU
  obtain ⟨u₀, hu₀⟩ := obj_at c hA y
  obtain ⟨f₀⟩ := hf u₀ hu₀
  obtain ⟨t, ht, H⟩ := h _ F σ₀ _ hs f₀ fun q => hy ⟨u₀, hu₀, q⟩
  refine ⟨c.A.Xs.basicOpen t, (hb t).2 ht, fun x hx ⟨u, hu, q⟩ => ?_⟩
  obtain ⟨σ, -, hb', hf'⟩ := hF x (c.A.Xs.basicOpen_le t hx)
  obtain ⟨f⟩ := hf' u hu
  exact H σ _ f ((hb' t).1 hx) q
theorem locEq (hA : ObjAt) (hK : LocalIsogenyCalculus₂) (hR : RkCalc) (hN : NilCalc) (hC : ClosedPointsClosure) (hO : OrdSymC) (w : c.D.I)
    (pB : PtClosed (c.BasicStratum₂ w)) (y : RationalPointOver c.A.fs) (hyS : y ∉ c.PS w) : LocEq c.A.fs (c.clo (c.BasicStratum₂ w)) y 3 := by
  have := locallyOfFiniteType_specialFibre₃ c
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y.pt) trivial
  obtain ⟨F, hF⟩ := fam c hA hK hR hN hU
  obtain ⟨σ₀, hs, hb, hf⟩ := hF y hyU
  obtain ⟨u₀, hu₀⟩ := obj_at c hA y
  obtain ⟨f₀⟩ := hf u₀ hu₀
  have nS : ¬ c.L.SSp w (underlyingSchemeWithAction u₀) := fun q => hyS ⟨u₀, hu₀, q⟩
  have nS' : ¬ c.L.SSp (c.L.c w) (underlyingSchemeWithAction u₀) := fun q => nS
    ((((hN _ _ c.L _ _ (l_zero c) w _ (rk_at c hA hu₀)).2.2.2.2.2.2.2 _ _ c.ht
      ((hA c.toCx).2.2.2.1 c.κ c.sκ _ u₀ hu₀).2.2).1).2 q)
  obtain ⟨s₁, e₁, h₁, H₁⟩ := eq_det c.L hs f₀ w
  obtain ⟨s₂, e₂, h₂, H₂⟩ := eq_nil c.L hs f₀ w nS
  obtain ⟨s₃, e₃, h₃, H₃⟩ := eq_nil c.L hs f₀ (c.L.c w) nS'
  let s := s₁ * s₂ * s₃
  let V := c.A.Xs.basicOpen s
  let res : Γ(c.A.Xs, U) → Γ(c.A.Xs, V) := fun e => c.A.Xs.presheaf.map (homOfLE (c.A.Xs.basicOpen_le s)).op e
  refine ⟨V, ![res e₁, res e₂, res e₃], (hb s).2 (by simp only [s, map_mul]; exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃),
    fun x hx => ?_⟩
  obtain ⟨σ, -, hb', hf'⟩ := hF x (c.A.Xs.basicOpen_le s hx)
  have hσ : σ s ≠ 0 := (hb' s).1 hx
  simp only [s, map_mul] at hσ
  have hz : ∀ e, x.pt ∉ c.A.Xs.basicOpen (res e) ↔ σ e = 0 := fun e => by
    show x.pt ∉ c.A.Xs.basicOpen (c.A.Xs.presheaf.map (homOfLE (c.A.Xs.basicOpen_le s)).op e) ↔ _
    rw [Scheme.basicOpen_res]
    exact ⟨fun h => by_contra fun h' => h ⟨hx, (hb' e).2 h'⟩, fun h h' => (hb' e).1 h'.2 h⟩
  have hE : (∀ i, x.pt ∉ c.A.Xs.basicOpen ((![res e₁, res e₂, res e₃] : Fin 3 → Γ(c.A.Xs, V)) i)) ↔
      σ e₁ = 0 ∧ σ e₂ = 0 ∧ σ e₃ = 0 := by
    refine ⟨fun h => ⟨(hz e₁).1 (h 0), (hz e₂).1 (h 1), (hz e₃).1 (h 2)⟩, fun ⟨a, b, d⟩ i => ?_⟩
    fin_cases i
    · exact (hz _).2 a
    · exact (hz _).2 b
    · exact (hz _).2 d
  have crit : ∀ u, c.AtK ⟨x.1, x.2⟩ u → (c.L.Bas w (underlyingSchemeWithAction u) ↔ σ e₁ = 0 ∧ σ e₂ = 0 ∧ σ e₃ = 0) := fun u hu => by
    obtain ⟨f⟩ := hf' u hu
    have n₁ := (hN _ _ c.L _ _ (l_zero c) w _ (rk_at c hA hu)).2.2.2.2.1
    have ho := hO c w ⟨x.1, x.2⟩ u hu
    have i₁ := H₁ σ _ f (left_ne_zero_of_mul (left_ne_zero_of_mul hσ))
    have i₂ := H₂ σ _ f (right_ne_zero_of_mul (left_ne_zero_of_mul hσ))
    have i₃ := H₃ σ _ f (right_ne_zero_of_mul hσ)
    constructor
    · rintro ⟨a, b⟩
      have nO := n₁ a
      exact ⟨not_not.1 fun e => nO (i₁.2 e), (i₂ nO).1 a, (i₃ (ho.not.1 nO)).1 b⟩
    · rintro ⟨a, b, d⟩
      have nO : ¬ c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u) := fun e => i₁.1 e a
      exact ⟨(i₂ nO).2 b, (i₃ (ho.not.1 nO)).2 d⟩
  rw [hE]
  show x.pt ∈ closure (RationalPointOver.pt '' c.BasicStratum₂ w) ↔ _
  rw [(hC c.κ c.A.Xs c.A.fs).1 _ pB x]
  constructor
  · rintro ⟨u, hu, q⟩
    exact (crit u hu).1 q
  · intro h
    obtain ⟨u, hu⟩ := obj_at c hA x
    exact ⟨u, hu, (crit u hu).2 h⟩
end StrataLocallyClosedEquations
open StrataLocallyClosedEquations StrataDeterminantEquations in
theorem strEq (hA : ObjAt) (hK : LocalIsogenyCalculus₂) (hR : RkCalc) (hN : NilCalc) (hC : ClosedPointsClosure) (hO : OrdSymC) : StrEq := by
  intro c w
  have pB : PtClosed (c.BasicStratum₂ w) := closed_of c hA hK hR hN _ fun T _ F σ₀ Y₀ hs f₀ hq => by
    by_cases h : c.L.Nil w Y₀
    · have h' : ¬ c.L.Nil (c.L.c w) Y₀ := fun e => hq ⟨h, e⟩
      obtain ⟨t, ht, H⟩ := open_nil c.L hs f₀ _ h'
      exact ⟨t, ht, fun σ Y f e q => H σ Y f e q.2⟩
    · obtain ⟨t, ht, H⟩ := open_nil c.L hs f₀ _ h
      exact ⟨t, ht, fun σ Y f e q => H σ Y f e q.1⟩
  refine ⟨closed_of c hA hK hR hN _ fun T _ F σ₀ Y₀ hs f₀ hq => ?_, pB,
    closed_of c hA hK hR hN _ fun T _ F σ₀ Y₀ hs f₀ hq => not_superspecial_open c.L hs f₀ w hq |>.imp fun t h =>
      ⟨h.1, fun σ Y f e => h.2 σ Y f e⟩, fun y _ hyS => locEq c hA hK hR hN hC hO w pB y hyS⟩
  obtain ⟨t, ht, H⟩ := open_ord c.L hs f₀ w (not_not.1 hq)
  exact ⟨t, ht, fun σ Y f e q => q (H σ Y f e)⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
