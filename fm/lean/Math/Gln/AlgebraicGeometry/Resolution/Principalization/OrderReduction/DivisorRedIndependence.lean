import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimFinite
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace DivisorRedIndep

private theorem toBlowupSeq_eq_of_heq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E₁ E₂ : List X.IdealSheafData} (s₁ : MarkedBlowupSeq p I₁ m₁ E₁)
    (s₂ : MarkedBlowupSeq p I₂ m₂ E₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : HEq s₁ s₂) : s₁.toBlowupSeq = s₂.toBlowupSeq := by
  subst hI
  subst hm
  subst hE
  rw [eq_of_heq h]

theorem comp_subschemeι_comap_congr {A B C : Scheme.{u}} (e : A ⟶ B) (J : B.IdealSheafData)
    (f g : B ⟶ C) (h : J.subschemeι ≫ f = J.subschemeι ≫ g) :
    (J.comap e).subschemeι ≫ (e ≫ f) = (J.comap e).subschemeι ≫ (e ≫ g) := by
  have : IsClosedImmersion (Limits.pullback.fst e J.subschemeι) := inferInstance
  have hker : J.comap e = Scheme.Hom.ker (Limits.pullback.fst e J.subschemeι) := rfl
  have hc := Limits.pullback.condition (f := e) (g := J.subschemeι)
  have key : Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
      = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by
    calc Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
        = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ f := by rw [Category.assoc]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ f := by rw [hc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ f) := by rw [Category.assoc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ g) := by rw [h]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ g := by rw [Category.assoc]
      _ = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ g := by rw [hc]
      _ = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by rw [Category.assoc]
  rw [hker, ← kerSubschemeIso_hom_comp (Limits.pullback.fst e J.subschemeι), Category.assoc,
    Category.assoc, key]

theorem center_radical (hin : OrderRed.CorrectnessInputs.{u}) (T : MarkedTriple.{u}) (s : T.Seq)
    (i : ℕ) (hi : i < s.length) (J : (s.obj i).IdealSheafData)
    (hJ : (((s.center i).support : Set ↥(s.obj i))) ⊆ ((J.support : Set ↥(s.obj i)))) :
    J ≤ s.center i :=
  hin.smooth_center_radical T.base (s.obj i) (s.structMap i ≫ T.structMap) (s.center i)
    (s.center_smooth i hi) J hJ

theorem valid_and_strictPullback_of_etale
    (hin : OrderRed.CorrectnessInputs.{u})
    (P : ℕ → Prop) (hPdown : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : Principalization.{u}) (hspec : IsDivisorRedSpec P 0 A B)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap, T.DBalanced hft)
    (hlen : 0 < T.boundary.length)
    (V : Scheme.{u}) (q : V ⟶ Spec (CommRingCat.of T.base)) (ψ : V ⟶ T.scheme)
    (hψ : AlgebraicGeometry.Etale ψ) (hq : AlgebraicGeometry.QuasiCompact q)
    (hcomp : ψ ≫ T.structMap = q)
    (hcov : coSupport T.ideal T.mult ⊆ Set.range ψ.base) :
    (T.pullbackAlong V q ψ).Valid ∧
      IsStrictPullbackSeq ψ (A (T.pullbackAlong V q ψ)).toBlowupSeq (A T).toBlowupSeq := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.structMap := hV.quasiCompact
  have : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  have : AlgebraicGeometry.Etale ψ := hψ
  have : AlgebraicGeometry.QuasiCompact q := hq
  have : AlgebraicGeometry.Smooth ψ := inferInstance
  have := hV.isNoetherian
  have : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have hVal : (T.pullbackAlong V q ψ).Valid := hin.valid_pullbackAlong T hV V q ψ hcomp
  have hftq : AlgebraicGeometry.LocallyOfFiniteType q := hVal.locallyOfFiniteType
  have hOT : T.OrderBounded := (T.orderBounded_iff).2 hO
  have hP' : P (T.pullbackAlong V q ψ).dim := by
    refine hPdown _ _ ?_ hP
    exact hin.schemeDim_le_of_etale V T.scheme ψ hV.topologicalKrullDim_lt_top
  have hO' : (T.pullbackAlong V q ψ).OrderBounded := by
    rw [MarkedTriple.orderBounded_iff]
    intro x
    exact le_of_eq_of_le (orderAt_comap T.base T.structMap ψ T.ideal x) (hO _)
  have hDB : IsDBalanced T.base T.structMap T.ideal T.mult := hD hft
  have hDB' : IsDBalanced T.base q (T.ideal.comap ψ) T.mult :=
    hin.dBalanced_comap T hV V q ψ hcomp hDB
  have hD' : ∀ hft2 : AlgebraicGeometry.LocallyOfFiniteType (T.pullbackAlong V q ψ).structMap,
      (T.pullbackAlong V q ψ).DBalanced hft2 := fun _ => hDB'
  have hj' : 0 < (T.pullbackAlong V q ψ).boundary.length := by
    simpa [MarkedTriple.pullbackAlong_boundary] using hlen
  have hpull : IsPullbackSeq ψ (A (T.pullbackAlong V q ψ)).toBlowupSeq (A T).toBlowupSeq :=
    hspec.pullback_of_smooth T hV hP hOT (hD _) hlen V q ψ hcomp hVal hP' hO' (hD' _) hj'
  refine ⟨hVal, hin.isStrictPullbackSeq V T.scheme ψ _ _ hpull ?_ ?_⟩
  · intro i hi
    exact hspec.center_nonempty T hV hP hOT (hD _) hlen i hi
  · intro i hi x hx
    exact hcov (hin.center_mem_coSupport T hV (A T) i hi x hx)

theorem equiv_of_admissible_head
    (hin : OrderRed.CorrectnessInputs.{u})
    (P : ℕ → Prop) (hPdown : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : Principalization.{u}) (hspec : IsDivisorRedSpec P 0 A B)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap, T.DBalanced hft)
    (hMC : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsMaxContactInvariant T.base T.structMap T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (hbd : T.boundary = H₁ :: N)
    (hV₂ : (T.withBoundary (H₂ :: N)).Valid)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsAdmissibleHypersurface T.base T.structMap T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsAdmissibleHypersurface T.base T.structMap T.ideal T.mult H₂) :
    (A T).toBlowupSeq.Equiv (A (T.withBoundary (H₂ :: N))).toBlowupSeq := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.structMap := hV.quasiCompact
  have : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  have hsnc₁ : CoordinatesDef2 T.structMap (H₁ :: N) := by
    rw [← hbd]; exact hV.snc
  have hsnc₂ : CoordinatesDef2 T.structMap (H₂ :: N) := hV₂.snc
  obtain ⟨V, ψ₁, ψ₂, hψ₁, hψ₂, hqc, hftq, hcompeq, hcov₁, hcov₂, hidl, hHH, hNN, hmax⟩ :=
    hin.etaleEqualization T.base T.scheme T.structMap T.ideal T.mult hV.one_le_mult hMC hO
      N H₁ H₂ hsnc₁ hsnc₂ hH₁ hH₂
  have : AlgebraicGeometry.Etale ψ₁ := hψ₁
  have : AlgebraicGeometry.Etale ψ₂ := hψ₂
  have : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ T.structMap) := hqc
  have hcomp₂ : ψ₂ ≫ (T.withBoundary (H₂ :: N)).structMap = ψ₁ ≫ T.structMap := hcompeq.symm
  obtain ⟨hVal₁, hstr₁⟩ :=
    valid_and_strictPullback_of_etale hin P hPdown A B hspec T hV hP hO hD
      (by simp [hbd]) V (ψ₁ ≫ T.structMap) ψ₁ hψ₁ hqc rfl hcov₁
  obtain ⟨hVal₂, hstr₂⟩ :=
    valid_and_strictPullback_of_etale hin P hPdown A B hspec (T.withBoundary (H₂ :: N)) hV₂
      (by rw [MarkedTriple.withBoundary_dim]; exact hP) (fun x => hO x) (fun h2 => hD h2)
      (by simp [MarkedTriple.withBoundary_boundary])
      V (ψ₁ ≫ T.structMap) ψ₂ hψ₂ hqc hcomp₂ hcov₂
  have : AlgebraicGeometry.Smooth (ψ₁ ≫ T.structMap) := hVal₁.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ T.structMap) := hftq
  have hbdy : List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N) := by
    rw [hbd]
    simp only [List.map_cons]
    rw [hHH, hNN]
  have hTT : T.pullbackAlong V (ψ₁ ≫ T.structMap) ψ₁
      = (T.withBoundary (H₂ :: N)).pullbackAlong V (ψ₁ ≫ T.structMap) ψ₂ := by
    show MarkedTriple.mk T.base V (ψ₁ ≫ T.structMap) (T.ideal.comap ψ₁) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      = MarkedTriple.mk T.base V (ψ₁ ≫ T.structMap) (T.ideal.comap ψ₂) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N))
    rw [hidl, hbdy]
  have hDeq : (A (T.pullbackAlong V (ψ₁ ≫ T.structMap) ψ₁)).toBlowupSeq
      = (A ((T.withBoundary (H₂ :: N)).pullbackAlong V (ψ₁ ≫ T.structMap) ψ₂)).toBlowupSeq :=
    toBlowupSeq_eq_of_heq _ _ hidl rfl hbdy (congr_arg_heq A hTT)
  rw [← hDeq] at hstr₂
  obtain ⟨c, hc0, hcsucc, hcle⟩ :=
    hin.maxContactChain T.base V (ψ₁ ≫ T.structMap) (T.ideal.comap ψ₁) T.mult hV.one_le_mult
      (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      (A (T.pullbackAlong V (ψ₁ ≫ T.structMap) ψ₁))
      (fun i hi => hin.isLocallyNoetherian_obj (T.pullbackAlong V (ψ₁ ≫ T.structMap) ψ₁) hVal₁
        (A (T.pullbackAlong V (ψ₁ ≫ T.structMap) ψ₁)) i hi)
      (fun i hi J hJ => center_radical hin (T.pullbackAlong V (ψ₁ ≫ T.structMap) ψ₁)
        (A (T.pullbackAlong V (ψ₁ ≫ T.structMap) ψ₁)) i hi J hJ)
  refine BlowupSeq.equiv_of_isStrictPullbackSeq_common (A T).toBlowupSeq
    (A (T.withBoundary (H₂ :: N))).toBlowupSeq hin.lifting hstr₁ hstr₂ ?_ ?_ ?_ ?_ c ?_ hcsucc hcle
  · intro i hi x hx
    exact hcov₁ (hin.center_mem_coSupport T hV (A T) i hi x hx)
  · intro i hi x hx
    exact hcov₂ (hin.center_mem_coSupport (T.withBoundary (H₂ :: N)) hV₂
      (A (T.withBoundary (H₂ :: N))) i hi x hx)
  · intro i hi J hJ
    exact center_radical hin T (A T) i hi J (SetLike.coe_subset_coe.mpr hJ)
  · intro i hi J hJ
    exact center_radical hin (T.withBoundary (H₂ :: N)) (A (T.withBoundary (H₂ :: N))) i hi J
      (SetLike.coe_subset_coe.mpr hJ)
  · rw [hc0]
    exact comp_subschemeι_comap_congr _ _ ψ₁ ψ₂ hmax

end DivisorRedIndep

end Hironaka
