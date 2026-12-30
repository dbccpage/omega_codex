import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Curvature
import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Field

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter MeasureTheory Module Nil MomentField Theta.Cube
open IntermediateField (adjoin_le_iff fg_iSup)

variable {p : ℕ} [Fact p.Prime] {U V : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] U] [FiniteDimensional ℚ_[p] V]
  {Λ : Embedding → Submodule ℚ (Dual ℚ_[p] U)} {ω : Embedding → Curvature p U} {F G : MomentField p U}
  {L : IntermediateField Qbar (MomentField p U)}

namespace Cube

theorem IsGerm.hasCurvature {f : U → Qbar} (h : IsGerm F f) (hf : HasCurvature Λ ω f) : HasCurvature Λ ω F :=
  hf.congr F.isFraction (h.eq.mono fun _ => Eq.symm)

variable (Λ) in
def flatField : IntermediateField Qbar (MomentField p U) :=
  Subalgebra.toIntermediateField
    { carrier := {F | HasCurvature Λ 0 F}
      add_mem' h h' := ((IsGerm.self _).add (.self _)).hasCurvature ((flat Λ).add_mem h h')
      mul_mem' h h' := ((IsGerm.self _).mul (.self _)).hasCurvature ((flat Λ).mul_mem h h')
      algebraMap_mem' c := (IsGerm.const c).hasCurvature (.const c) }
    fun F h => IsGerm.hasCurvature ⟨F.coe_inv⟩ ((HasCurvature.inv h).of_eq (by simp))

theorem HasCurvature.cocycleField_le (hF : HasCurvature Λ ω F) : F.cocycleField ≤ flatField Λ :=
  adjoin_le_iff.2 <| Set.range_subset_iff.2 fun a =>
    ((IsGerm.self F).cocycle a).hasCurvature (sub_self ω ▸ (hF.translate a).div hF)

variable (L) in
def IsLinearFamily (B : Subalgebra Qbar (V → Qbar)) (N : V → MomentField p U) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (α : ι → MomentField p U) (β : ι → V → Qbar), (∀ i, α i ∈ L) ∧ (∀ i, β i ∈ B) ∧
    (∀ q : ι → Qbar, (∀ᶠ y in conull V, ∑ i, q i * β i y = 0) → q = 0) ∧ N = fun y => ∑ i, β i y • α i

theorem HasCurvature.exists_linearFamily {Λ} {f : U × V → Qbar} (hf : HasCurvature (p := p) Λ 0 f)
    {B : Subalgebra Qbar (V → Qbar)} (hB : ∀ β ∈ B, IsFraction p β) (h₁ : ∀ a b, (fun x => f (x + a, b)) ∈ functions L)
    (h₂ : ∀ a b, (fun y => f (a, y + b)) ∈ B) :
    ∃ N D, IsLinearFamily L B N ∧ IsLinearFamily L B D ∧ ∀ᶠ y in conull V, IsGerm (N y / D y) fun x => f (x, y) := by
  have key {n} (hn : n ∈ tensor (functions L) B) :
      ∃ N, IsLinearFamily L B N ∧ ∀ᶠ y in conull V, IsGerm (N y) fun x => n (x, y) := by
    obtain ⟨ι, _, α, β, hα, hβ, hi, h⟩ := exists_independent hn (conull V)
    choose A hA hα using fun i => (hα i).2
    exact ⟨_, ⟨ι, _, A, β, hA, hβ, hi, rfl⟩,
      h.mono fun y h => (IsGerm.sum fun i => (hα i).smul (β i y)).congr (.of_forall h)⟩
  obtain ⟨n, hn, d, hd, h⟩ := hf.mem_ratios h₁ h₂
  obtain ⟨N, hN, k₁⟩ := key hn
  obtain ⟨D, hD, k₂⟩ := key hd
  have := isFraction_of_mem_tensor (A := functions L) (fun _ h => h.1) hB
  refine ⟨N, D, hN, hD, ?_⟩
  filter_upwards [k₁, k₂, slices_div hf.1 (this n hn) (this d hd) h] with y k₁ k₂ h
  exact (k₁.div k₂).congr (h.mono fun _ h => h.2)

theorem isGerm_cube (F : MomentField p U) (a b : U) :
    IsGerm ((F a * F b / F (a + b)) • (F.cocycle a).cocycle b) fun x => cube F x a b :=
  ((((IsGerm.self F).cocycle a).cocycle b).smul _).congr <| .of_forall fun x => by
    simp only [cube, add_right_comm x b, div_eq_mul_inv, mul_inv, inv_inv]
    ring

theorem translateField_le_cubeField (h : G ∈ F.cubeField) : G.translateField ≤ F.cubeField :=
  adjoin_le_iff.2 (Set.range_subset_iff.2 (translate_mem_cubeField h))

theorem cubeField_le_of_eventually (h0 : F ≠ 0) (hL : ∀ a, L ≤ L.comap (MomentField.translate a))
    (h : ∀ᶠ z in conull (U × U), (F.cocycle z.1).cocycle z.2 ∈ L) : F.cubeField ≤ L := by
  refine adjoin_le_iff.2 (Set.range_subset_iff.2 fun (a, b) => ?_)
  have k (c) := (tendsto_add_conull c).eventually h
  obtain ⟨⟨x, y⟩, h₁, h₂, h₃, h₄⟩ := ((k (a, b)).and ((k (b, 0)).and ((k (a + b, 0)).and (k (0, b))))).exists
  suffices MomentField.translate x ((F.cocycle a).cocycle b) ∈ L by
    simpa using show MomentField.translate (-x) _ ∈ L from hL (-x) this
  convert div_mem (mul_mem h₁ h₂) (mul_mem h₃ h₄) using 1
  simp only [cocycle_cocycle, map_div₀, map_mul, translate_cocycle, Prod.mk_add_mk, add_zero, add_comm y b,
    add_assoc]
  field_simp [cocycle_ne_zero h0]

theorem HasCurvature.cubeField_fg (hF : HasCurvature Λ ω F) (h0 : F ≠ 0) : F.cubeField.FG := by
  have hf : HasCurvature (p := p) ⊤ 0 fun z : U × U × U => cube F z.1 z.2.1 z.2.2 :=
    (hF.cube₃.comp_top (LinearEquiv.prodAssoc ℚ_[p] U U U).symm.toLinearMap (fun z => (z.1.1, z.1.2, z.2))
      fun _ => rfl).of_eq (by simp)
  obtain ⟨_, _, ⟨ι, _, α, β, hα, -, -, rfl⟩, ⟨κ, _, α', β', hα', -, -, rfl⟩, h⟩ :=
    hf.exists_linearFamily (L := F.cubeField) (B := fractions p _) (fun _ h => h)
      (fun a b => ⟨(hF.cube₁ b.1 b.2).1.translate a, _, translate_mem_cubeField
        (F.cubeField.smul_mem (F.cocycle_cocycle_mem _ _)) a, (isGerm_cube F b.1 b.2).translate a⟩)
      fun a b => mem_of_eq (A := fractions p _) ((hF.cube₂ a).1.translate b) fun _ => (cube_rotate ..).symm
  have hs : ∀ i, Sum.elim α α' i ∈ F.cubeField := Sum.rec hα hα'
  let L := ⨆ i, (Sum.elim α α' i).translateField
  have hL (i a) : MomentField.translate a (Sum.elim α α' i) ∈ L :=
    le_iSup (fun i => (Sum.elim α α' i).translateField) i (translate_mem _ a)
  suffices F.cubeField = L from this ▸ fg_iSup fun i =>
    translateField_fg (hasAdditionTheorem (hF.cocycleField_le (F.cubeField_le (hs i))))
  refine le_antisymm (cubeField_le_of_eventually h0 (fun a => iSup_le fun i G hG =>
    translate_mem_of_adjoin (L := L) hG fun b => by simpa using hL i _) ?_)
    (iSup_le fun i => translateField_le_cubeField (hs i))
  have h0 := MomentField.ne_zero_iff.1 h0
  filter_upwards [h, tendsto_fst_conull.eventually h0, tendsto_snd_conull.eventually h0,
    tendsto_sum_conull.eventually h0] with z h h₁ h₂ h₃
  rw [(eq_inv_smul_iff₀ (by simp [h₁, h₂, h₃])).2 ((isGerm_cube F z.1 z.2).unique h)]
  exact L.smul_mem (div_mem (sum_mem fun i _ => L.smul_mem (by simpa using hL (.inl i) 0))
    (sum_mem fun i _ => L.smul_mem (by simpa using hL (.inr i) 0)))

end Cube

namespace IsPureComponent
variable {δ : ℚ_[p]} {f : U → Qbar}

theorem of_germ (hf : IsPureComponent δ f) (h : ∀ᶠ y in conull U, F y = f y) : IsPureComponent δ F :=
  ⟨F.isFraction, (h.and hf.ne_zero).mono fun _ h => h.1 ▸ h.2, hf.limit.mono fun _ ⟨n, _, ι, G, h₁, h₂, h₃, h₄⟩ =>
    ⟨n, _, ι, G, h₁, h₂, h₃, Tendsto.congr' (h.mono fun _ h => by simp [h]) h₄⟩⟩

omit [FiniteDimensional ℚ_[p] U] in
theorem exists_isSection (hf : IsPureComponent δ f) : ∃ Λ ω, IsSection Λ ω f ∧ ∀ᵐ σ, ∃ (n : Type) (_ : Fintype n)
    (ι : U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]), IsLagrangian δ ι ∧ Λ σ = coordSpan ι ∧ ω σ = thetaCurvature ι := by
  classical
  obtain ⟨ω, h⟩ := Eventually.choice (l := ae volume) (r := fun σ ω => (∃ G, IsNilsequence ω G ∧
      (∀ a, HasBase (support ω) ω fun y => G (y + a)) ∧ HasLimit σ f G) ∧ ∃ (n : Type) (_ : Fintype n)
      (ι : U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]), IsLagrangian δ ι ∧ support ω = coordSpan ι ∧ ω = thetaCurvature ι) <|
    hf.limit.mono fun σ ⟨n, _, ι, G, h₁, h₂, h₃, h₄⟩ =>
      have h := support_thetaCurvature h₁.independent
      ⟨_, ⟨G, h₂, (h₃.mono h.ge).translate h₂ le_rfl, h₄⟩, n, _, ι, h₁, h, rfl⟩
  exact ⟨fun σ => support (ω σ), ω, ⟨hf.1, h.mono fun _ h => h.1⟩, h.mono fun _ h => h.2⟩

variable (hF : IsPureComponent δ F)
include hF

theorem germ_ne_zero : F ≠ 0 := MomentField.ne_zero_iff.2 hF.ne_zero

theorem cubeField_fg : F.cubeField.FG :=
  let ⟨_, _, h, _⟩ := hF.exists_isSection; h.hasCurvature.cubeField_fg hF.germ_ne_zero

theorem hasAdditionTheorem (hG : G ∈ F.cocycleField) : HasAdditionTheorem G :=
  let ⟨_, _, h, _⟩ := hF.exists_isSection; HasCurvature.hasAdditionTheorem (h.hasCurvature.cocycleField_le hG)

theorem comul_mem (hG : G ∈ F.cubeField) : comul G ∈ F.cubeField.map (inl U) ⊔ F.cubeField.map (inr U) :=
  have h := translateField_le_cubeField hG
  sup_le_sup (IntermediateField.map_mono _ h) (IntermediateField.map_mono _ h)
    (MomentField.comul_mem (hF.hasAdditionTheorem (F.cubeField_le hG)))

end IsPureComponent
end MainClauses.AnabelianReciprocity.Forms.Theta
