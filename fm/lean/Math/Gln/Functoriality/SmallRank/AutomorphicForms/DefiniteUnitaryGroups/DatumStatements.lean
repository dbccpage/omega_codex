import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.TwistedTensorAction
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
def UnitaryDatumHypotheses {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
    {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} (cx : Cx l a K ι T π') : Prop :=
  Odd a ∧ 1 < a ∧ PolarisedDeformation.Fd K ∧ PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T ∧ T.Nonempty ∧ PolarisedDeformation.IsUnitaryConjSelfDual π' ∧
  (∀ P ∈ T, PolarisedDeformation.Spl K P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π' P) ∧ ∀ t : T, ∃ hP, cx.w t = (PolarisedDeformation.pt K t.1 hP).v

def UnitaryDatumSpanning : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (π' : Cusp K (Fin a)) (cx : Cx l a K ι T π') (ha : 0 < a) (htors : Tors)
  (wx : WeightComparisonData cx), UnitaryDatumHypotheses cx → ∀ Q J η, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η →
    (cx.G ha htors).D.CharacterIsotypicForms (cx.G ha htors).Δ ((cx.G ha htors).τ wx.ξ) Q J η ≤
      ⨆ x : GoodConstituents wx, ConstituentSubmodule wx x ⊓ (cx.G ha htors).D.CharacterIsotypicForms (cx.G ha htors).Δ ((cx.G ha htors).τ wx.ξ) Q J η

def UnitaryDatumLocal : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (π' : Cusp K (Fin a)) (cx : Cx l a K ι T π') (ha : 0 < a) (htors : Tors)
  (wx : WeightComparisonData cx), UnitaryDatumHypotheses cx → ∀ (x : GoodConstituents wx) w, Gd (PolarisedDeformation.kp K) T w → ConstituentSubmodule wx x ≤ Submodule.span (Ql l)
    {f | ∃ φ : ((x.1.2).loc w).Y →ₛₗ[ι.symm.toRingHom]
        (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → Fin (Fintype.card (TensorMultiIndex cx.dd)) × Fin wx.d → Ql l), (∀ y, φ y ∈ ConstituentSubmodule wx x) ∧
      (∀ h y, φ (((x.1.2).loc w).π h y) = (cx.G ha htors).D.act wx.ξ w h (φ y)) ∧ ∃ y, f = φ y}

def UnitaryDatumGlobal : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (π' : Cusp K (Fin a)) (cx : Cx l a K ι T π') (ha : 0 < a) (htors : Tors)
  (wx : WeightComparisonData cx), UnitaryDatumHypotheses cx → ∀ (x : GoodConstituents wx) Q J η, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η →
    (∀ w ∈ Q, Iso ((x.1.2).loc w).π (J w) (fun g => ι (η w g)) ≠ ⊥) →
    (∀ w, Gd (PolarisedDeformation.kp K) T w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') → ((x.1.2).loc w).Sph) →
    ConstituentSubmodule wx x ⊓ (cx.G ha htors).D.CharacterIsotypicForms (cx.G ha htors).Δ ((cx.G ha htors).τ wx.ξ) Q J η ≠ ⊥

def MemP : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (π' : Cusp K (Fin a)) (cx : Cx l a K ι T π') (wx : WeightComparisonData cx), UnitaryDatumHypotheses cx →
  ∀ x : GoodConstituents wx, HasPrescribedLocalTypes T wx.lw.a π' x.1.2

def UnitaryDatumDescent₂ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (π' : Cusp K (Fin a)) (cx : Cx l a K ι T π') (wx : WeightComparisonData cx), UnitaryDatumHypotheses cx →
  ∀ σ, HasPrescribedLocalTypes T wx.lw.a π' σ → ∃ x : GoodConstituents wx, x.1.2 = σ
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
section
variable {K : Fld} [NumberField K] [IsCMField K] {a : ℕ} {l : ℕ} [Fact l.Prime]
  (ι : Ql l ≃+* ℂ)
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {A : UnitaryTraceComparison.Arch a (E := K) B} (lw : UnitaryBaseChange.HighestWeightDatum A)
  {d : ℕ} (ξ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix (Fin d) (Fin d) (Ql l)) (e' : Fin d ≃ lw.κ) (Y : GL lw.κ ℂ)
  {τT : Type} [Fintype τT] [DecidableEq τT] (dd : τT → ℕ) (X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l))

def ins (i : TensorMultiIndex dd) (G : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → TensorMultiIndex dd × lw.κ → ℂ :=
  fun g p => if p.1 = i then G g p.2 else 0

theorem insertComponent_add (i : TensorMultiIndex dd) (G G' : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) :
    ins lw dd i (G + G') = ins lw dd i G + ins lw dd i G' := by
  ext g p; by_cases h : p.1 = i <;> simp [ins, h]

theorem ins_map_smul (i : TensorMultiIndex dd) (c : ℂ) (G : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) :
    ins lw dd i (c • G) = c • ins lw dd i G := by
  ext g p; by_cases h : p.1 = i <;> simp [ins, h]

theorem eq_sum_insertComponent (F : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → TensorMultiIndex dd × lw.κ → ℂ) : F = ∑ i, ins lw dd i (cmp lw dd F i) := by
  ext g ⟨i, k⟩
  simp [ins, cmp, Finset.sum_apply]

theorem cmp_ins_eq_ite (i i' : TensorMultiIndex dd) (G : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) :
    cmp lw dd (ins lw dd i G) i' = if i' = i then G else 0 := by
  ext g k; by_cases h : i' = i <;> simp [ins, cmp, h]

abbrev Ψd (F : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → TensorMultiIndex dd × lw.κ → ℂ) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l :=
  Ψ ι (Am' ι dd X) (Mm' lw e' Y) ξ F

theorem Φd_Ψd (F : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → TensorMultiIndex dd × lw.κ → ℂ) : Φd ι lw ξ e' Y dd X (Ψd ι lw ξ e' Y dd X F) = F :=
  Φ_Ψ ι _ _ _ _ ξ (Am_Am' ι dd X) (Mm_mul_right_inverse lw e' Y) F

theorem Ψd_Φd (f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) :
    Ψd ι lw ξ e' Y dd X (Φd ι lw ξ e' Y dd X f) = f :=
  Ψ_Φ ι _ _ _ _ ξ (Am'_Am ι dd X) (inv_mul_weightComparisonMatrix lw e' Y) f

theorem Φd_sh (u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) (f) (g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) :
    Φd ι lw ξ e' Y dd X (sh (fun g => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (Fintype.card (TensorMultiIndex dd)))
      (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) (ξ g)) u 1 f) g = Φd ι lw ξ e' Y dd X f (g * u) := by
  have e : sh (fun g => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (Fintype.card (TensorMultiIndex dd)))
      (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) (ξ g)) u 1 f = fun x => ((1 : Matrix (Fin (Fintype.card (TensorMultiIndex dd)))
      (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) ⊗ₖ ξ u) *ᵥ f (x * u) := by
    ext x p; simp [sh]
  rw [e]; exact Φ_act ι (InverseComparisonMatrix ι dd X) (WeightComparisonMatrix lw e' Y) ξ f u g

theorem ins_act_eq_ins_mul (i : TensorMultiIndex dd) (G : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) (u g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) :
    ins lw dd i (DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u G) g = ins lw dd i G (g * u) := by
  ext p; by_cases h : p.1 = i <;> simp [ins, h, DefiniteUnitaryGroup.act]

def Tc (i : TensorMultiIndex dd) (G : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) :
    DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l := Ψd ι lw ξ e' Y dd X (ins lw dd i G)

theorem coordinateTransport_add (i : TensorMultiIndex dd) (G G' : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) :
    Tc ι lw ξ e' Y dd X i (G + G') = Tc ι lw ξ e' Y dd X i G + Tc ι lw ξ e' Y dd X i G' := by
  simp only [Tc, insertComponent_add]; exact Ψ_add ι _ _ ξ _ _

theorem coordinateTransport_smul (i : TensorMultiIndex dd) (c : ℂ) (G : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) :
    Tc ι lw ξ e' Y dd X i (c • G) = ι.symm c • Tc ι lw ξ e' Y dd X i G := by
  simp only [Tc, ins_map_smul]; exact Ψ_smul ι _ _ ξ _ _

theorem eq_sum_Tc_cmp (f) : f = ∑ i, Tc ι lw ξ e' Y dd X i (cmp lw dd (Φd ι lw ξ e' Y dd X f) i) := by
  have h := eq_sum_insertComponent lw dd (Φd ι lw ξ e' Y dd X f)
  let P : (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → TensorMultiIndex dd × lw.κ → ℂ) →+ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) :=
    AddMonoidHom.mk' (Ψd ι lw ξ e' Y dd X) (Ψ_add ι _ _ ξ)
  have h2 := congrArg P h
  rw [map_sum] at h2
  exact (Ψd_Φd ι lw ξ e' Y dd X f).symm.trans h2

def Tφ {W : Type} [AddCommGroup W] [Module ℂ W] (ϕ : W →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ)) (i : TensorMultiIndex dd) :
    W →ₛₗ[ι.symm.toRingHom] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) where
  toFun y := Tc ι lw ξ e' Y dd X i (ϕ y)
  map_add' y y' := by rw [map_add, coordinateTransport_add]
  map_smul' c y := by rw [map_smul, coordinateTransport_smul]; rfl

theorem Tφ_mem (π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ)) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ϕ : W →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ)) (i : TensorMultiIndex dd) (y : W) (h : ϕ y ∈ π) :
    Tφ ι lw ξ e' Y dd X ϕ i y ∈ TransportedConstituent ι lw ξ e' Y dd X π := by
  intro i'
  change cmp lw dd (Φd ι lw ξ e' Y dd X (Ψd ι lw ξ e' Y dd X (ins lw dd i (ϕ y)))) i' ∈ π
  rw [Φd_Ψd, cmp_ins_eq_ite]
  split_ifs
  · exact h
  · exact π.zero_mem

theorem Vs_spanned_by_equivariant_images (π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ)) {W : Type} [AddCommGroup W] [Module ℂ W]
    {G : Type} [Group G] (ρ : Representation ℂ G W) (t : G → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)
    (𝒜 : Set (W →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ))) (h1 : ∀ ϕ ∈ 𝒜, ∀ y, ϕ y ∈ π)
    (h2 : ∀ ϕ ∈ 𝒜, ∀ h y, ϕ (ρ h y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 (t h) (ϕ y))
    (h3 : ∀ v ∈ π, v ∈ Submodule.span ℂ {u | ∃ ϕ ∈ 𝒜, ∃ y, u = ϕ y}) :
    TransportedConstituent ι lw ξ e' Y dd X π ≤ Submodule.span (Ql l)
      {f | ∃ φ : W →ₛₗ[ι.symm.toRingHom] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l),
        (∀ y, φ y ∈ TransportedConstituent ι lw ξ e' Y dd X π) ∧
        (∀ h y, φ (ρ h y) = sh (fun g => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (Fintype.card (TensorMultiIndex dd)))
          (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) (ξ g)) (t h) 1 (φ y)) ∧ ∃ y, f = φ y} := by
  intro f hf
  rw [eq_sum_Tc_cmp ι lw ξ e' Y dd X f]
  refine Submodule.sum_mem _ fun i _ => ?_
  have key : ∀ v ∈ Submodule.span ℂ {u | ∃ ϕ ∈ 𝒜, ∃ y, u = ϕ y},
      Tc ι lw ξ e' Y dd X i v ∈ Submodule.span (Ql l) {f | ∃ φ : W →ₛₗ[ι.symm.toRingHom]
        (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l),
        (∀ y, φ y ∈ TransportedConstituent ι lw ξ e' Y dd X π) ∧
        (∀ h y, φ (ρ h y) = sh (fun g => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (Fintype.card (TensorMultiIndex dd)))
          (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l)) (ξ g)) (t h) 1 (φ y)) ∧ ∃ y, f = φ y} := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨ϕ, hϕ, y, rfl⟩ := h
      refine Submodule.subset_span ⟨Tφ ι lw ξ e' Y dd X ϕ i, fun y => Tφ_mem ι lw ξ e' Y dd X π ϕ i y (h1 ϕ hϕ y),
        fun h y => ?_, y, rfl⟩
      rw [← Ψd_Φd ι lw ξ e' Y dd X (sh _ _ _ _)]
      change Ψd ι lw ξ e' Y dd X (ins lw dd i (ϕ (ρ h y))) = _
      congr 1
      ext1 g
      rw [Φd_sh, h2 ϕ hϕ, ins_act_eq_ins_mul]
      change _ = Φd ι lw ξ e' Y dd X (Ψd ι lw ξ e' Y dd X (ins lw dd i (ϕ y))) (g * t h)
      rw [Φd_Ψd]
    | zero =>
      have := coordinateTransport_smul ι lw ξ e' Y dd X i 0 0
      simp only [smul_zero, map_zero, zero_smul] at this
      rw [this]; exact zero_mem _
    | add x y _ _ hx hy => rw [coordinateTransport_add]; exact add_mem hx hy
    | smul c x _ hx => rw [coordinateTransport_smul]; exact Submodule.smul_mem _ _ hx
  exact key _ (h3 _ (hf i))
end
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
section
variable {K : Fld} [NumberField K] [IsCMField K] {a : ℕ}
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {S : Finset (AutomorphyLiftingStatement.Pl K)} {F : DefiniteUnitaryGroup.Frame a B C S} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem comp_iso {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)} {w : Pl K} {ψ : DefiniteUnitaryGroup.Spl B a w}
    {σ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) w)} (h : DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π ψ σ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') (g : σ'.Good) :
    DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π ψ σ' := by
  obtain ⟨-, φ, φ0, h1, h2⟩ := h
  obtain ⟨e, he⟩ := e
  refine ⟨g, φ ∘ₗ e.symm.toLinearMap, ?_, fun y => h1 _, fun x hx y => ?_⟩
  · intro h0
    apply φ0
    refine LinearMap.ext fun y => ?_
    simpa using LinearMap.congr_fun h0 (e y)
  · have : e.symm (σ'.π (DefiniteUnitaryGroup.splitPlaceProjection C ψ x) y) = σ.π (DefiniteUnitaryGroup.splitPlaceProjection C ψ x) (e.symm y) := by
      apply e.injective; simp [he]
    simp [this, h2 x hx]

theorem span_loc (H : DefiniteUnitaryGroup.FrameFacts F) {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
    (hi : DefiniteUnitaryGroup.Irr (DefiniteUnitaryGroup.act UnitaryBaseChange.t1) π) {w : Pl K} {ψ : DefiniteUnitaryGroup.Spl B a w} {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) w)}
    (φ : σ.Y →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)) (hg : σ.Good) (φ0 : φ ≠ 0) (h1 : ∀ y, φ y ∈ π)
    (h2 : ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, ∀ y, φ (σ.π (DefiniteUnitaryGroup.splitPlaceProjection C ψ g) y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (φ y)) {v} (hv : v ∈ π) :
    v ∈ Submodule.span ℂ {u | ∃ ϕ ∈ {ϕ : σ.Y →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) |
      ∃ a' ∈ DefiniteUnitaryGroup.TrivialComponentsSubgroup B C {w, conjPlace K w}, ϕ = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 a' ∘ₗ φ}, ∃ y, u = ϕ y} := by
  have := H.top
  refine Submodule.span_mono ?_ (DefiniteUnitaryGroup.transfer hi _ _ (H.exists_trivialComponents_mul_localUnitary w) (H.cm w) σ hg.1 _ (H.continuous_splitMatrixComponent ψ) φ φ0 h1 h2 ⊥
    bot_le (by simp) 1 DefiniteUnitaryGroup.isOpen_setOf_one_hom_eq_one hv (DefiniteUnitaryGroup.mem_iso1.2 fun k hk => by
      rw [Subgroup.mem_bot.1 hk]; simp))
  rintro _ ⟨a', ha', y, -, rfl⟩
  exact ⟨_, ⟨a', ha', rfl⟩, y, rfl⟩
end

theorem locP : UnitaryDatumLocal := by
  intro l a _ K _ _ ι T π' cx ha htors wx hok x w hw
  obtain ⟨hπ, hbc, -, -⟩ := x.2
  have hS := cx.hG w hw
  obtain ⟨σ, hσ, hl⟩ := hbc.split w hS.1 hS.2 (cx.F.ψ w hS.1)
  have hL := locU K a x.1.2 w
  obtain ⟨g, φ, φ0, h1, h2⟩ := comp_iso hσ (hL.2 σ hl) hL.1.1
  refine Vs_spanned_by_equivariant_images ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X x.1.1 ((x.1.2).loc w).π (fi cx.H cx.hG w)
    {ϕ | ∃ a' ∈ DefiniteUnitaryGroup.TrivialComponentsSubgroup cx.B cx.C {w, conjPlace K w}, ϕ = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 a' ∘ₗ φ} ?_ ?_
    fun v hv => span_loc cx.H hπ.2 φ g φ0 h1 h2 hv
  · rintro _ ⟨a', -, rfl⟩ y
    exact hπ.2.2.1 _ _ (h1 y)
  · rintro _ ⟨a', ha', rfl⟩ h y
    have e : DefiniteUnitaryGroup.splitPlaceProjection cx.C (cx.F.ψ w hS.1) (fi cx.H cx.hG w h) = h := by
      have := localProjection_localInclusion₂ cx.H cx.hG w hw h
      unfold fp at this; rwa [dif_pos hw] at this
    have m := localInclusion_mem_localGL cx.H cx.hG w hw h
    have := h2 _ m y
    rw [e] at this
    simp only [LinearMap.comp_apply]
    rw [this, ← Module.End.mul_apply, ← map_mul, ← cx.H.cm w _ m a' ha', map_mul, Module.End.mul_apply]
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {K : Fld} [NumberField K] [IsCMField K] {a : ℕ}
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {S : Finset (AutomorphyLiftingStatement.Pl K)} {F : DefiniteUnitaryGroup.Frame a B C S}

theorem exists_val (w : Pl K) (m : ℕ) :
    ∃ b : K, Valued.v (algebraMap K (DefiniteUnitaryGroup.Ew K w) b) = WithZero.exp (-(m : ℤ)) := by
  obtain ⟨p, hp⟩ := w.valuation_exists_uniformizer K
  refine ⟨p ^ m, ?_⟩
  have e : Valued.v (algebraMap K (DefiniteUnitaryGroup.Ew K w) p) = w.valuation K p :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w p
  rw [map_pow, map_pow, e, hp, ← WithZero.exp_nsmul]
  simp

theorem psi_smul {w : Pl K} (ψ : DefiniteUnitaryGroup.Spl B a w) (b : K) (y : DefiniteUnitaryGroup.LocalAlgebraAt B w) :
    ψ (b • y) = algebraMap K (DefiniteUnitaryGroup.Ew K w) b • ψ y := by
  rw [← map_smul, algebraMap_smul]

theorem principalCongruence_conjugate_place (H : DefiniteUnitaryGroup.FrameFacts F) {w : Pl K} (hw : w ∉ S) (hw' : conjPlace K w ∉ S) {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C}
    (hu : u ∈ F.K) {m : ℕ} (h : DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) u ∈ PrincipalCongruenceSubgroup₅ w a m) :
    DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ (conjPlace K w) hw') u ∈ PrincipalCongruenceSubgroup₅ (conjPlace K w) a m := by
  obtain ⟨b, hb⟩ := exists_val w m
  have b0 : algebraMap K (DefiniteUnitaryGroup.Ew K w) b ≠ 0 := by
    intro e; rw [e, map_zero] at hb; exact absurd hb.symm (by simp)
  have hbd := (SphericalHeckeEigenvalues₂.bounded_of_mem_principalCongruence h).2.2
  let y0 : DefiniteUnitaryGroup.LocalAlgebraAt B w := (F.ψ w hw).symm
    ((algebraMap K (DefiniteUnitaryGroup.Ew K w) b)⁻¹ • ((DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) u).val - 1))
  have hy0 : y0 ∈ F.O w := by
    rw [← SetLike.mem_coe, F.O_spl w hw]
    intro i j
    simp only [y0, AlgEquiv.apply_symm_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [inv_mul_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 b0)), hb]
    exact hbd i j
  obtain ⟨x, hx⟩ := H.glue (Function.update (0 : ∀ v, DefiniteUnitaryGroup.LocalAlgebraAt B v) w y0) <| by
    refine Set.finite_empty.subset fun v hv => hv ?_
    by_cases e : v = w
    · subst e; simpa using hy0
    · simp [e, zero_mem]
  have hxw : DefiniteUnitaryGroup.pr B w x = y0 := by rw [hx]; simp
  have hz : DefiniteUnitaryGroup.pr B w ((u.1.1 - 1) - b • x) = 0 := by
    rw [map_sub, map_sub, map_one, map_smul, hxw]
    apply (F.ψ w hw).injective
    rw [map_sub, map_sub, map_one, psi_smul, map_zero]
    have e1 : F.ψ w hw (DefiniteUnitaryGroup.pr B w u.1.1) = (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) u).val := rfl
    simp only [y0, AlgEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ b0, one_smul, e1]
    simp
  have hdag : DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc C) u.1.1 = (u⁻¹).1.1 :=
    (Units.inv_eq_of_mul_eq_one_left u.2).symm
  have h2 := H.dagger_local w _ hz
  have e0 : DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc C) (u.1.1 - 1 - b • x) =
      (u⁻¹).1.1 - 1 - star b • DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc C) x := by
    rw [map_sub, map_sub, DefiniteUnitaryGroup.dagger_one, map_smulₛₗ, hdag]; rfl
  rw [e0, map_sub, map_sub, map_one, map_smul] at h2
  have hY := F.stab w x (hxw ▸ hy0)
  rw [← SetLike.mem_coe, F.O_spl (conjPlace K w) hw'] at hY
  have hv : Valued.v (algebraMap K (DefiniteUnitaryGroup.Ew K (conjPlace K w)) (star b)) = WithZero.exp (-(m : ℤ)) := by
    have := C.val (algebraMap K (Ad K) b) w
    rw [C.ext] at this
    exact this.trans hb
  have e2 : (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ (conjPlace K w) hw') u⁻¹).val - 1 = algebraMap K (DefiniteUnitaryGroup.Ew K (conjPlace K w)) (star b) •
      F.ψ (conjPlace K w) hw' (DefiniteUnitaryGroup.pr B (conjPlace K w) (DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc C) x)) := by
    have h3 := congrArg (F.ψ (conjPlace K w) hw') (sub_eq_zero.1 h2)
    rw [map_sub, map_one, psi_smul] at h3
    exact h3
  have key : ∀ g ∈ F.K, ∀ i j, Valued.v ((DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ (conjPlace K w) hw') g).val i j) ≤ 1 := fun g hg i j => by
    have := (H.mem_K g).1 hg (conjPlace K w)
    rw [← SetLike.mem_coe, F.O_spl (conjPlace K w) hw'] at this
    exact this i j
  have hm : (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ (conjPlace K w) hw') u)⁻¹ ∈ PrincipalCongruenceSubgroup₅ (conjPlace K w) a m := by
    refine Subgroup.subset_closure ⟨mem_maximalCompact₂.2 ⟨fun i j => ?_, fun i j => ?_⟩, fun i j => ?_⟩
    · rw [← map_inv]; exact key _ (F.K.inv_mem hu) i j
    · rw [inv_inv]; exact key _ hu i j
    · rw [← map_inv, e2, Matrix.smul_apply, smul_eq_mul, map_mul, hv]
      exact mul_le_of_le_one_right' (hY i j)
  simpa using inv_mem hm
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
section mat
variable {K : Fld} [NumberField K] [IsCMField K] {a : ℕ} {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {S : Finset (AutomorphyLiftingStatement.Pl K)} {F : DefiniteUnitaryGroup.Frame a B C S}
  {τT : Type} [Fintype τT] [DecidableEq τT] (w : τT → Pl K) (dd : τT → ℕ)
  (r : ∀ t, (DefiniteUnitaryGroup.LocalAlgebraAt B (w t))ˣ →* WeilDeligneTheory.Mat (dd t) ℂ) (X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l))

def IndexPermutationMatrix : Matrix (TensorMultiIndex dd) (Fin (Fintype.card (TensorMultiIndex dd))) ℂ := fun i b => if eI dd i = b then 1 else 0

theorem Am_X : InverseComparisonMatrix ι dd X * X.val.map ι = IndexPermutationMatrix dd := by
  ext i b
  have := congrArg (fun m : Matrix _ _ (Ql l) => ι (m (eI dd i) b)) X.inv_mul
  simp only [Matrix.mul_apply, map_sum, map_mul, Units.val_one] at this
  simp only [InverseComparisonMatrix, IndexPermutationMatrix, Matrix.mul_apply, Matrix.map_apply, this, Matrix.one_apply, apply_ite ι, map_one,
    map_zero]

theorem Pm_mul_inv_map_eq_Am : IndexPermutationMatrix dd * X⁻¹.val.map ι = InverseComparisonMatrix ι dd X := by
  ext i b; simp [IndexPermutationMatrix, InverseComparisonMatrix, Matrix.mul_apply]

theorem Pm_mul_rho1_eq_transpose_mul_Pm (u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) : IndexPermutationMatrix dd * (ρ1 C w dd r ι u).map ι = (ρ0 C w dd r u⁻¹)ᵀ * IndexPermutationMatrix dd := by
  ext i b
  simp only [IndexPermutationMatrix, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    mul_ite, mul_one, mul_zero, ρ1, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single ((eI dd).symm b) (fun c _ hc => by rw [if_neg]; intro e; exact hc (by simp [← e]))
    (by simp)]
  simp

theorem Am_ρℓ (u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) (hu : good C F w u) (s : Ql l) :
    InverseComparisonMatrix ι dd X * (s • ρℓ F w dd r ι X u).map ι = (ι s • (ρ0 C w dd r u⁻¹)ᵀ) * InverseComparisonMatrix ι dd X := by
  rw [ρℓ, if_pos hu]
  have e : (s • (X.val * ρ1 C w dd r ι u * X⁻¹.val)).map ι =
      ι s • (X.val.map ι * (ρ1 C w dd r ι u).map ι * X⁻¹.val.map ι) := by
    ext i j; simp [Matrix.mul_apply, map_sum, Finset.mul_sum]
  rw [e, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Am_X, Pm_mul_rho1_eq_transpose_mul_Pm,
    Matrix.mul_assoc, Pm_mul_inv_map_eq_Am]
end mat
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} (cx : Cx l a K ι T π')
  {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

abbrev Cx.D0 : Fac (PolarisedDeformation.kp K) K T a (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) cx.F.K := fac T cx.H cx.hG cx.hA

def cc (η : ∀ w : Pl K, Gv w a → Ql l) (u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) : Ql l :=
  ∏ w ∈ Q, η w (cx.D0.p w u⁻¹)

theorem p_mem {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hu : u ∈ cx.D0.levelAtPlaces Q J) {w : Pl K} (hw : w ∈ Q) :
    cx.D0.p w u ∈ J w := by
  have h := Subgroup.mem_iInf.1 hu.2 w
  exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h hw)

theorem mem_frameLevel_of_mem_levelAtPlaces {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hu : u ∈ cx.D0.levelAtPlaces Q J) : u ∈ cx.F.K := hu.1

variable (hadm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η)
include hadm

theorem cc_mul {u v : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hu : u ∈ cx.D0.levelAtPlaces Q J)
    (hv : v ∈ cx.D0.levelAtPlaces Q J) :
    cc (Q := Q) cx η (u * v) = cc (Q := Q) cx η u * cc (Q := Q) cx η v := by
  unfold cc
  rw [mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [mul_inv_rev, map_mul]
  exact (hadm.1 w hw).2.2.2.1 _ (by rw [map_inv]; exact (J w).inv_mem (p_mem cx hv hw)) _
    (by rw [map_inv]; exact (J w).inv_mem (p_mem cx hu hw))

theorem cc_one1 : cc (Q := Q) cx η 1 = 1 := by
  unfold cc; exact Finset.prod_eq_one fun w hw => by rw [inv_one, map_one]; exact (hadm.1 w hw).2.2.1

theorem cc_inv {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hu : u ∈ cx.D0.levelAtPlaces Q J) :
    cc (Q := Q) cx η u⁻¹ * cc (Q := Q) cx η u = 1 := by
  rw [← cc_mul cx hadm (inv_mem hu) hu, inv_mul_cancel, cc_one1 cx hadm]

def η' : cx.D0.levelAtPlaces Q J →* ℂˣ where
  toFun u := ⟨ι (cc (Q := Q) cx η (u.1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)⁻¹), ι (cc (Q := Q) cx η u.1),
    by rw [← map_mul, cc_inv cx hadm u.2, map_one],
    by rw [← map_mul, mul_comm, cc_inv cx hadm u.2, map_one]⟩
  map_one' := by
    ext; show ι (cc (Q := Q) cx η ((1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)⁻¹)) = 1
    rw [inv_one, cc_one1 cx hadm, map_one]
  map_mul' u v := by
    ext
    show ι (cc (Q := Q) cx η (((u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) * (v : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C))⁻¹)) =
      ι (cc (Q := Q) cx η ((u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)⁻¹)) * ι (cc (Q := Q) cx η ((v : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)⁻¹))
    rw [mul_inv_rev, cc_mul cx hadm (inv_mem v.2) (inv_mem u.2), map_mul, mul_comm]
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
section kron
variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]

theorem one_kron_apply (R : Matrix κ κ ℂ) (v : I × κ → ℂ) (i : I) (k : κ) :
    (((1 : Matrix I I ℂ) ⊗ₖ R) *ᵥ v) (i, k) = (R *ᵥ fun k' => v (i, k')) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem kron_one_apply (P : Matrix I I ℂ) (v : I × κ → ℂ) (i : I) (k : κ) :
    ((P ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v) (i, k) = ∑ i', P i i' * v (i', k) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
end kron

variable {K : Fld} [NumberField K] [IsCMField K] {a : ℕ} {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {S : Finset (AutomorphyLiftingStatement.Pl K)} {F : DefiniteUnitaryGroup.Frame a B C S} {A : UnitaryTraceComparison.Arch a (E := K) B} (lw : UnitaryBaseChange.HighestWeightDatum A)
  {d : ℕ} (ξ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix (Fin d) (Fin d) (Ql l)) (e' : Fin d ≃ lw.κ) (Y : GL lw.κ ℂ)
  {τT : Type} [Fintype τT] [DecidableEq τT] (dd : τT → ℕ) (X : GL (Fin (Fintype.card (TensorMultiIndex dd))) (Ql l))

def Tr (f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) : TensorMultiIndex dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ :=
  cmp lw dd (Φd ι lw ξ e' Y dd X f)

def FormOfTuple (G : TensorMultiIndex dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l :=
  Ψ ι (Am' ι dd X) (Mm' lw e' Y) ξ fun g p => G p.1 g p.2

theorem transport_inverseTransport (G : TensorMultiIndex dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) : Tr ι lw ξ e' Y dd X (FormOfTuple ι lw ξ e' Y dd X G) = G := by
  have := Φ_Ψ ι (InverseComparisonMatrix ι dd X) (Am' ι dd X) (WeightComparisonMatrix lw e' Y) (Mm' lw e' Y) ξ (Am_Am' ι dd X) (Mm_mul_right_inverse lw e' Y)
    (fun g p => G p.1 g p.2)
  funext i g k
  exact congrFun (congrFun this g) (i, k)

theorem Un_Tr_cancel (f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) :
    FormOfTuple ι lw ξ e' Y dd X (Tr ι lw ξ e' Y dd X f) = f :=
  Ψ_Φ ι (InverseComparisonMatrix ι dd X) (Am' ι dd X) (WeightComparisonMatrix lw e' Y) (Mm' lw e' Y) ξ (Am'_Am ι dd X) (inv_mul_weightComparisonMatrix lw e' Y) f

theorem Un_map_add (G G' : TensorMultiIndex dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) :
    FormOfTuple ι lw ξ e' Y dd X (G + G') = FormOfTuple ι lw ξ e' Y dd X G + FormOfTuple ι lw ξ e' Y dd X G' :=
  Ψ_add ι (Am' ι dd X) (Mm' lw e' Y) ξ _ _

theorem Un_map_smul (c : ℂ) (G : TensorMultiIndex dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → lw.κ → ℂ) :
    FormOfTuple ι lw ξ e' Y dd X (c • G) = ι.symm c • FormOfTuple ι lw ξ e' Y dd X G :=
  Ψ_smul ι (Am' ι dd X) (Mm' lw e' Y) ξ c _

theorem inverseTransport_zero : FormOfTuple ι lw ξ e' Y dd X 0 = 0 := by
  simpa using Un_map_smul ι lw ξ e' Y dd X 0 0

theorem Mm_intertwines (γ : unitary B) (h : Y.val * Matrix.reindex e' e' ((ξ (DefiniteUnitaryGroup.jG B C γ)).map ι) = lw.ρ γ * Y.val) :
    WeightComparisonMatrix lw e' Y * (ξ (DefiniteUnitaryGroup.jG B C γ)).map ι = lw.ρ γ * WeightComparisonMatrix lw e' Y := by
  ext k b
  have := congrFun (congrFun h k) (e' b)
  rw [Matrix.mul_apply, ← e'.sum_comp] at this
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at this
  simpa only [Matrix.mul_apply, WeightComparisonMatrix] using this

theorem left_iff (γ : unitary B)
    (h : Y.val * Matrix.reindex e' e' ((ξ (DefiniteUnitaryGroup.jG B C γ)).map ι) = lw.ρ γ * Y.val)
    (f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) (x : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) :
    f (DefiniteUnitaryGroup.jG B C γ * x) = f x ↔ ∀ i, Tr ι lw ξ e' Y dd X f i (DefiniteUnitaryGroup.jG B C γ * x) =
      lw.ρ γ *ᵥ Tr ι lw ξ e' Y dd X f i x := by
  have hR := Mm_intertwines ι lw ξ e' Y γ h
  constructor
  · intro hf i
    have := Φ_left ι (InverseComparisonMatrix ι dd X) (WeightComparisonMatrix lw e' Y) ξ (DefiniteUnitaryGroup.jG B C γ) (lw.ρ γ) hR f x hf
    funext k
    have e := congrFun this (i, k)
    rw [one_kron_apply] at e
    exact e
  · intro hf
    refine Φ_left' ι (InverseComparisonMatrix ι dd X) (Am' ι dd X) (WeightComparisonMatrix lw e' Y) (Mm' lw e' Y) ξ (Am'_Am ι dd X) (inv_mul_weightComparisonMatrix lw e' Y)
      (DefiniteUnitaryGroup.jG B C γ) (lw.ρ γ) hR f x (funext fun p => ?_)
    obtain ⟨i, k⟩ := p
    rw [one_kron_apply]
    exact congrFun (hf i) k

theorem level_iff {w : τT → AutomorphyLiftingStatement.Pl K} {r : ∀ t, (DefiniteUnitaryGroup.LocalAlgebraAt B (w t))ˣ →* WeilDeligneTheory.Mat (dd t) ℂ} (u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)
    (hu : good C F w u) (s : Ql l) (z : ℂ) (hs : ι s * z = 1)
    (f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin (Fintype.card (TensorMultiIndex dd)) × Fin d → Ql l) :
    (∀ x, (s • Matrix.kroneckerMap (· * ·) (ρℓ F w dd r ι X u) (ξ u)) *ᵥ f (x * u) = f x) ↔
      TwistedTupleRepresentation (ρ0 C w dd r) (DefiniteUnitaryGroup.act (UnitaryBaseChange.t1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix lw.κ lw.κ ℂ)) u (Tr ι lw ξ e' Y dd X f) =
        z • Tr ι lw ξ e' Y dd X f := by
  have hP := Am_ρℓ (F := F) ι w dd r X u hu s
  have e := fun x => Φ_level ι (InverseComparisonMatrix ι dd X) (Am' ι dd X) (WeightComparisonMatrix lw e' Y) (Mm' lw e' Y) ξ (Am'_Am ι dd X)
    (inv_mul_weightComparisonMatrix lw e' Y) u _ _ hP f x
  have e2 : ∀ x i k, (((ι s • (ρ0 C w dd r u⁻¹)ᵀ) ⊗ₖ (1 : Matrix lw.κ lw.κ ℂ)) *ᵥ
      Φ ι (InverseComparisonMatrix ι dd X) (WeightComparisonMatrix lw e' Y) ξ f (x * u)) (i, k) = ι s *
      TwistedTupleRepresentation (ρ0 C w dd r) (DefiniteUnitaryGroup.act (UnitaryBaseChange.t1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix lw.κ lw.κ ℂ)) u (Tr ι lw ξ e' Y dd X f) i x k := by
    intro x i k
    rw [kron_one_apply, twistedTupleRepresentation_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, UnitaryFormsExistence.act_trivial_apply, Finset.mul_sum, Matrix.smul_apply,
      Matrix.transpose_apply, mul_assoc]
    rfl
  constructor
  · intro h
    funext i x k
    have h1 := congrFun ((e x).1 (by rw [Matrix.smul_kronecker]; exact h x)) (i, k)
    rw [e2] at h1
    have h2 : Tr ι lw ξ e' Y dd X f i x k = ι s * _ := h1
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, ← mul_assoc, mul_comm z, hs, one_mul]
  · intro h x
    rw [← Matrix.smul_kronecker]
    refine (e x).2 (funext fun p => ?_)
    obtain ⟨i, k⟩ := p
    rw [e2, h]
    show _ = ι s * (z * Tr ι lw ξ e' Y dd X f i x k)
    rw [← mul_assoc, hs, one_mul]; rfl
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
