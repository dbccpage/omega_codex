import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.DatumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.ExistenceClauses
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂

theorem isCentral_localAlgebra {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B] (w : AutomorphyLiftingStatement.Pl E) : Algebra.IsCentral (AdelicSymplecticBasics.Fv E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) :=
  ⟨fun x hx => by
    obtain ⟨l, hl⟩ := DefiniteUnitaryGroup.exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
    exact Algebra.mem_bot.2 ⟨l, hl.symm⟩⟩

theorem finrank_localAlgebra {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
    [FiniteDimensional E B] (w : AutomorphyLiftingStatement.Pl E) {n : ℕ} (hd : Module.finrank E B = n ^ 2) :
    Module.finrank (AdelicSymplecticBasics.Fv E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) = n ^ 2 := by
  rw [Module.finrank_baseChange, hd]

theorem exists_isUnitaryContext (hD : PlacePrimeDictionary) (hex : UnitaryBaseChange.ExB) (h2 : HyperspecialFrameExists) (hJ : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (hL : Lat)
    (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
    (T : Finset (Ideal Zb)) (π' : Cusp K (Fin a)) (ho : Odd a) (h1 : 1 < a) (hFd : PolarisedDeformation.Fd K)
    (hR : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T) (hTn : T.Nonempty) (hc : PolarisedDeformation.IsUnitaryConjSelfDual π')
    (hT : ∀ P ∈ T, PolarisedDeformation.Spl K P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π' P) : ∃ cx : Cx l a K ι T π', UnitaryDatumHypotheses cx := by
  obtain ⟨hU, hOv, hOvE, hSame, hSpl, -, -, hSc⟩ := hD K hFd
  have hmax : ∀ t : T, t.1.IsMaximal := fun t => hR.1 t.1 t.2
  let w : T → Pl K := fun t => (PolarisedDeformation.pt K t.1 (hmax t)).v
  have hOv' : ∀ t : T, Ov (w t) t.1 := fun t => (hOv _ _).2 ⟨hmax t, rfl⟩
  let S : Finset (AutomorphyLiftingStatement.Pl K) := Finset.univ.image w ∪ Finset.univ.image fun t => conjPlace K (w t)
  have wS : ∀ v, v ∈ S ↔ ∃ t, v = w t ∨ v = conjPlace K (w t) := fun v => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨t, .inl rfl⟩
      · exact ⟨t, .inr rfl⟩
    · rintro ⟨t, rfl | rfl⟩
      · exact .inl ⟨t, rfl⟩
      · exact .inr ⟨t, rfl⟩
  have hcw : ∀ t, conjPlace K (w t) ≠ w t := fun t => (hSpl _ _ (hOv' t)).1 (hT t.1 t.2).1
  have hspl : ∀ v ∈ S, conjPlace K v ≠ v ∧ conjPlace K v ∈ S := fun v hv => by
    obtain ⟨t, rfl | rfl⟩ := (wS v).1 hv
    · exact ⟨hcw t, (wS _).2 ⟨t, .inr rfl⟩⟩
    · rw [cPl_cPl]; exact ⟨fun e => hcw t e.symm, (wS _).2 ⟨t, .inl rfl⟩⟩
  have hSne : S.Nonempty := by
    obtain ⟨P, hP⟩ := hTn
    exact ⟨w ⟨P, hP⟩, (wS _).2 ⟨⟨P, hP⟩, .inl rfl⟩⟩
  obtain ⟨B, _, _, _, _, _, dat, ⟨A⟩⟩ := hex K a (AutomorphyLiftingStatement.adConjExists K).some S hU ho h1 hSne hspl
  obtain ⟨F, hyp⟩ := h2 K B a _ S A hU ho h1 dat
  have H := DefiniteUnitaryGroup.tFacts a K B _ S F
  have hG : ∀ v : Pl K, Gd (PolarisedDeformation.kp K) T v → v ∉ S ∧ conjPlace K v ≠ v := by
    intro v hv
    obtain ⟨P, hP⟩ := hOvE v
    obtain ⟨hout, hloc⟩ := hv P hP
    refine ⟨fun hvS => ?_, (hSpl v P hP).1 hloc⟩
    obtain ⟨t, e⟩ := (wS v).1 hvS
    exact hout t.1 t.2 ((hSame (w t) v t.1 P (hOv' t) hP).2 e)
  have hA : ∀ v v' : Pl K, Gd (PolarisedDeformation.kp K) T v → Gd (PolarisedDeformation.kp K) T v' → Apart (PolarisedDeformation.kp K) v v' →
      v' ≠ v ∧ v' ≠ conjPlace K v := by
    intro v v' _ _ hap
    obtain ⟨P, hP⟩ := hOvE v
    obtain ⟨P', hP'⟩ := hOvE v'
    exact ⟨fun e => hap P P' hP hP' ((hSame v v' P P' hP hP').2 (.inl e)),
      fun e => hap P P' hP hP' ((hSame v v' P P' hP hP').2 (.inr e))⟩
  have wD : ∀ t t', w t' = w t ∨ w t' = conjPlace K (w t) → t = t' := fun t t' e =>
    Subtype.ext (hR.2 t.1 t.2 t'.1 t'.2 ((hSame _ _ _ _ (hOv' t) (hOv' t')).2 e))
  have hsc : ∀ t, AutomorphicRepresentationsGL.SC (π'.loc (w t)) := fun t => (hSc a π' t.1 (hmax t)).1 (hT t.1 t.2).2.2
  have key : ∀ t, ∃ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B (w t))ˣ →* WeilDeligneTheory.Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧
      SimpleTraceFormula.JLs (v := w t) (fun g => (r g).trace) (π'.loc (w t)) := by
    intro t
    have : IsModuleTopology (AdelicSymplecticBasics.Fv K (w t)) (DefiniteUnitaryGroup.LocalAlgebraAt B (w t)) := ⟨rfl⟩
    have := dat.central
    obtain ⟨d, r, hr1, hr2, -⟩ := hJ K (w t) a (DefiniteUnitaryGroup.LocalAlgebraAt B (w t)) (by omega)
      (dat.div (w t) ((wS _).2 ⟨t, .inl rfl⟩)) (isCentral_localAlgebra (w t)) (finrank_localAlgebra (w t) dat.dim) _ (hsc t)
    exact ⟨d, r, hr1, hr2⟩
  choose dd r hirr hjl using key
  obtain ⟨X, hX⟩ := ρℓ_int H w dd r ι hL (fun t => (hirr t).1)
  exact ⟨⟨B, _, S, A, dat, F, H, hyp, hG, hA, w, wS, wD, dd, r, hirr, hsc, hjl, X, hX⟩,
    ho, h1, hFd, hR, hTn, hc, hT, fun t => ⟨hmax t, rfl⟩⟩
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
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)}

theorem l_places (hD : PlacePrimeDictionary) (cx : Cx l a K ι T π') (hok : UnitaryDatumHypotheses cx) {wt : (K →+* ℂ) → Fin a → ℤ}
    (h : wt = 0 ∨ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P) :
    wt = 0 ∨ ∀ v : Pl K, (l : 𝓞 K) ∈ v.asIdeal → conjPlace K v ≠ v ∧ v ∉ cx.S := by
  obtain ⟨-, hOv, hOvE, -, hSpl, hp, -, -⟩ := hD K hok.2.2.1
  refine h.imp id fun h v hv => ?_
  obtain ⟨P, hP⟩ := hOvE v
  refine ⟨(hSpl v P hP).1 (h P hP.1 ((hp l v P hP).2 hv)), fun hvS => ?_⟩
  obtain ⟨t, e⟩ := (cx.wS v).1 hvS
  obtain ⟨hPt, et⟩ := hok.2.2.2.2.2.2.2 t
  have hOt : Ov (cx.w t) t.1 := (hOv _ _).2 ⟨hPt, et.symm⟩
  have : (l : 𝓞 K) ∈ (cx.w t).asIdeal := by
    rcases e with rfl | rfl
    · exact hv
    · exact (DefiniteUnitaryGroup.nat_c (cx.w t) l).1 hv
  exact (hok.2.2.2.2.2.2.1 t.1 t.2).2.1 ((hp l _ _ hOt).2 this)
theorem mem_principalCongruence_of_place_eq {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
    {C : AdConj K} {S : Finset (AutomorphyLiftingStatement.Pl K)} {F : DefiniteUnitaryGroup.Frame a B C S} {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C} {m : ℕ}
    {x y : Pl K} (hx : x ∉ S) (hy : y ∉ S) (e : x = y) (h : DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ x hx) u ∈ PrincipalCongruenceSubgroup₅ x a m) :
    DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ y hy) u ∈ PrincipalCongruenceSubgroup₅ y a m := by subst e; exact h

theorem nonempty_UD_of_wtOk (hD : PlacePrimeDictionary) (h1 : HighestWeightDatumExists) (hcoef : Coef) (hspan : UnitaryDatumSpanning) (hloc : UnitaryDatumLocal) (hglob : UnitaryDatumGlobal)
    (hmem : MemP) (hdesc : UnitaryDatumDescent₂) (cx : Cx l a K ι T π') (hok : UnitaryDatumHypotheses cx) (ha : 0 < a) (htors : Tors)
    (wt : (K →+* ℂ) → Fin a → ℤ) (hwt : IsDominantConjSelfDualWeight wt)
    (hc : wt = 0 ∨ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P) :
    Nonempty (UnitaryFormsDatum (cx.G ha htors) ι wt π') := by
  obtain ⟨hU, hOv, hOvE, hSame, hSpl, hp, -, -⟩ := hD K hok.2.2.1
  have ho := hok.1
  have h1' := hok.2.1
  obtain ⟨lw, hlw⟩ := h1 K cx.B a cx.C cx.S cx.A hU ho h1' cx.dat wt (fun τ => (hwt τ).1)
    (fun τ i => (hwt τ).2 i)
  have hl := l_places hD cx hok hc
  obtain ⟨d, ξ, e', Y, hd, hzero, hξl, hint, ⟨m, hdeep⟩, hpass⟩ := hcoef l K cx.B a cx.C cx.S cx.A hU ho h1'
    cx.dat cx.F cx.H ι lw (hl.imp (fun h => hlw.trans h) id)
  let wx : WeightComparisonData cx := ⟨lw, d, ξ, e', Y, hpass⟩
  refine ⟨⟨d, hd, ξ, fun h => hzero (hlw.trans h), ?_, hint, ?_, GoodConstituents wx, ConstituentSubmodule wx, fun x => x.1.2,
    fun x => hlw ▸ hmem l a K ι T π' cx wx hok x, fun σ hσ => hdesc l a K ι T π' cx wx hok σ (hlw ▸ hσ), ?_,
    hspan l a K ι T π' cx ha htors wx hok, hloc l a K ι T π' cx ha htors wx hok,
    hglob l a K ι T π' cx ha htors wx hok⟩⟩
  · intro v hv hlv h
    apply hξl
    intro v' hv'
    exact DefiniteUnitaryGroup.mem_Gv'.1 (localInclusion_mem_localGL cx.H cx.hG v hv h) v' (fun e => hlv (e ▸ hv'))
      (fun e => hlv ((DefiniteUnitaryGroup.nat_c v l).1 (e ▸ hv')))
  · refine ⟨m, fun u hu hprem => ?_⟩
    rcases hl with h0 | hsp
    · obtain ⟨-, hξ1⟩ := hzero (hlw.trans h0)
      intro i j
      show ‖(ξ u - 1) i j‖ < 1
      subst hξ1
      change ‖((1 : Matrix (Fin d) (Fin d) (Ql l)) - 1) i j‖ < 1
      simp
    · refine hdeep u hu fun v hv hlv => ?_
      obtain ⟨v', hna, hpv'⟩ := hprem v hlv
      have hvv : v' = v ∨ v' = conjPlace K v := by
        by_contra hne
        refine hna fun P P' hP hP' hs => hne ((hSame v v' P P' hP hP').1 hs)
      have hlv' : (l : 𝓞 K) ∈ v'.asIdeal := by
        rcases hvv with rfl | rfl
        · exact hlv
        · exact (DefiniteUnitaryGroup.nat_c v l).2 hlv
      have hGd : Gd (PolarisedDeformation.kp K) T v' := fun P hP => by
        refine ⟨fun t ht hs => (hsp v' hlv').2 ((cx.wS v').2 ?_), (hSpl v' P hP).2 (hsp v' hlv').1⟩
        obtain ⟨hPt, et⟩ := hok.2.2.2.2.2.2.2 ⟨t, ht⟩
        have hOt : Ov (cx.w ⟨t, ht⟩) t := (hOv _ _).2 ⟨hPt, et.symm⟩
        exact ⟨⟨t, ht⟩, (hSame _ _ _ _ hOt hP).1 hs⟩
      have hk : DefiniteUnitaryGroup.splitPlaceProjection cx.C (cx.F.ψ v' (hsp v' hlv').2) u ∈ PrincipalCongruenceSubgroup₅ v' a m := by
        have := hpv'
        change fp cx.F cx.hG v' u ∈ PrincipalCongruenceSubgroup₅ v' a m at this
        unfold fp at this; rw [dif_pos hGd] at this; exact this
      rcases hvv with e | e
      · exact mem_principalCongruence_of_place_eq _ _ e hk
      · have h2 := principalCongruence_conjugate_place cx.H (hsp v' hlv').2 (cx.cS (hsp v' hlv').2) hu hk
        exact mem_principalCongruence_of_place_eq _ _ (by rw [e, cPl_cPl]) h2
  · intro x v hv h f hf
    exact Vs_stable_right_translation ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X x.1.1 x.2.1.2.2.1 _ f hf

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂

theorem unitaryDatumExists_of_components (hCM : FieldConditionImpliesCM) (hD : PlacePrimeDictionary) (hex : UnitaryBaseChange.ExB) (h1 : HighestWeightDatumExists) (h2 : HyperspecialFrameExists) (hJ : SimpleTraceFormula.LocalJacquetLanglandsTransfer)
    (hL : Lat) (htors : Tors) (hcoef : Coef) (hspan : UnitaryDatumSpanning) (hloc : UnitaryDatumLocal) (hglob : UnitaryDatumGlobal)
    (hmem : MemP) (hdesc : UnitaryDatumDescent₂) : T.DefiniteUnitaryDatumExists := by
  intro l a _ K _ ι T π' ho h1' hFd hR hTn hc hT
  haveI : IsCMField K := (hCM K hFd).some
  obtain ⟨cx, hok⟩ := exists_isUnitaryContext hD hex h2 hJ hL l a K ι T π' ho h1' hFd hR hTn hc hT
  exact ⟨cx.G (by omega) htors, fun wt hwt hcnd =>
    nonempty_UD_of_wtOk hD h1 hcoef hspan hloc hglob hmem hdesc cx hok (by omega) htors wt hwt hcnd⟩
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
