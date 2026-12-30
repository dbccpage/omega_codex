import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.DatumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} (cx : Cx l a K ι T π')
  {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem mem_lev {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} :
    u ∈ cx.D0.levelAtPlaces Q J ↔ u ∈ cx.F.K ∧ ∀ w ∈ Q, cx.D0.p w u ∈ J w := by
  simp [Fac.levelAtPlaces, Subgroup.mem_inf, Subgroup.mem_iInf]

theorem p_cont {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) : Continuous (cx.D0.p w) := by
  have e : cx.D0.p w = DefiniteUnitaryGroup.splitPlaceProjection cx.C (cx.F.ψ w (cx.hG w h).1) := dif_pos h
  rw [e]; exact cx.H.continuous_splitMatrixComponent _

variable (hadm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η)
include hadm

theorem exU : ∃ U : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C), IsOpen (U : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) ∧
    U ≤ cx.D0.levelAtPlaces Q J ∧ ∀ u ∈ U, cc (Q := Q) cx η u = 1 := by
  choose! m hm using fun w (hw : w ∈ Q) => (hadm.1 w hw).2.2.2.2
  have mU : ∀ u, u ∈ (cx.F.K ⊓ ⨅ w ∈ Q, (PrincipalCongruenceSubgroup₅ w a (m w)).comap (cx.D0.p w)) ↔
      u ∈ cx.F.K ∧ ∀ w ∈ Q, cx.D0.p w u ∈ PrincipalCongruenceSubgroup₅ w a (m w) := fun u => by
    simp [Subgroup.mem_inf, Subgroup.mem_iInf]
  refine ⟨cx.F.K ⊓ ⨅ w ∈ Q, (PrincipalCongruenceSubgroup₅ w a (m w)).comap (cx.D0.p w), ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have e : ((cx.F.K ⊓ ⨅ w ∈ Q, (PrincipalCongruenceSubgroup₅ w a (m w)).comap (cx.D0.p w) : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) :
        Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) = (cx.F.K : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) ∩
          ⋂ w ∈ Q, (cx.D0.p w) ⁻¹' (PrincipalCongruenceSubgroup₅ w a (m w) : Set (Gv w a)) := by
      ext u; simp only [SetLike.mem_coe, mU, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rw [e]
    exact cx.H.K_open.inter (isOpen_biInter_finset fun w hw =>
      (isOpen_principalCongruenceSubgroup₂ w a (m w)).preimage (p_cont cx (hadm.1 w hw).1))
  · obtain ⟨h1, h2⟩ := (mU u).1 hu
    exact (mem_lev cx).2 ⟨h1, fun w hw => (hm w hw).1 (h2 w hw)⟩
  · have h2 := ((mU _).1 (inv_mem hu)).2
    exact Finset.prod_eq_one fun w hw => (hm w hw).2 _ (h2 w hw)

theorem lev_open : IsOpen (cx.D0.levelAtPlaces Q J : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) := by
  have := cx.H.top
  obtain ⟨U, h1, h2, -⟩ := exU cx hadm
  exact Subgroup.isOpen_mono h2 h1

theorem lev_cpt : IsCompact (cx.D0.levelAtPlaces Q J : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) := by
  have := cx.H.top
  exact cx.H.K_cpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (lev_open cx hadm)) fun u hu => hu.1

theorem η'_open : IsOpen {k : cx.D0.levelAtPlaces Q J | η' cx hadm k = 1} := by
  have := cx.H.top
  obtain ⟨U, h1, h2, h3⟩ := exU cx hadm
  refine Subgroup.isOpen_mono (H₁ := U.subgroupOf (cx.D0.levelAtPlaces Q J)) (H₂ := (η' cx hadm).ker) (fun k hk => ?_)
    (h1.preimage continuous_subtype_val)
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  show ι (cc (Q := Q) cx η (k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)⁻¹) = 1
  rw [h3 _ (inv_mem (Subgroup.mem_subgroupOf.1 hk)), map_one]
omit hadm

theorem mem_and_mem_of_mem_localLevel (ha : 0 < a) {w : Pl K} (hw : w ∈ cx.S) {g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C}
    (hg : g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet cx.B a cx.C w) : g ∈ cx.F.K ∧ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C w := by
  have nf := DefiniteUnitaryGroup.reducedNormStatement_holds a K cx.B ha cx.dat.central cx.dat.dim
  obtain ⟨h1, h2⟩ := hg
  refine ⟨(cx.H.mem_K _).2 fun w' => ?_, h1⟩
  by_cases e1 : w' = w
  · subst e1; exact (cx.F.O_div _ hw _).2 h2.le
  by_cases e2 : w' = conjPlace K w
  · subst e2
    have c : Valued.v (DefiniteUnitaryGroup.reducedNorm₂ a (DefiniteUnitaryGroup.Ew K w) (DefiniteUnitaryGroup.prG cx.C w g : DefiniteUnitaryGroup.LocalAlgebraAt cx.B w)) *
        Valued.v (DefiniteUnitaryGroup.reducedNorm₂ a (DefiniteUnitaryGroup.Ew K w) (DefiniteUnitaryGroup.prG cx.C w g⁻¹ : DefiniteUnitaryGroup.LocalAlgebraAt cx.B w)) = 1 := by
      rw [← map_mul, ← nf.mul, ← Units.val_mul, ← map_mul]; simp [nf.one]
    rw [h2, one_mul] at c
    have := cx.F.stab w _ ((cx.F.O_div _ hw (DefiniteUnitaryGroup.prG cx.C w g⁻¹ : DefiniteUnitaryGroup.LocalAlgebraAt cx.B w)).2 c.le)
    have e : DefiniteUnitaryGroup.dag cx.B (DefiniteUnitaryGroup.adc cx.C) ((g⁻¹ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C).1 : _) = g.1 := by
      have := (g⁻¹).2
      exact Units.mul_inv_eq_one.1 this
    exact (congrArg (fun z => DefiniteUnitaryGroup.pr cx.B (conjPlace K w) z ∈ cx.F.O _) e).mp this
  · rw [DefiniteUnitaryGroup.mem_Gv'.1 h1 w' e1 e2]; exact one_mem _

variable {cx} (wx : WeightComparisonData cx)

abbrev Rc : Representation ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) (TensorMultiIndex cx.dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ) :=
  TwistedTupleRepresentation (ρ0 cx.C cx.w cx.dd cx.r) (DefiniteUnitaryGroup.act (UnitaryBaseChange.t1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C →* Matrix wx.lw.κ wx.lw.κ ℂ))

include hadm in
theorem fix_of {u : TensorMultiIndex cx.dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ}
    (hu : u ∈ DefiniteUnitaryGroup.Iso' (Rc wx) (cx.D0.levelAtPlaces Q J) (η' cx hadm)) {g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hg : g ∈ cx.F.K)
    (h1 : ∀ w ∈ Q, cx.D0.p w g = 1) : Rc wx g u = u := by
  have hL : g ∈ cx.D0.levelAtPlaces Q J := (mem_lev cx).2 ⟨hg, fun w hw => by rw [h1 w hw]; exact one_mem _⟩
  have := hu ⟨g, hL⟩
  have e : ((η' cx hadm ⟨g, hL⟩ : ℂˣ) : ℂ) = 1 := by
    show ι (cc (Q := Q) cx η g⁻¹) = 1
    have : cc (Q := Q) cx η g⁻¹ = 1 := Finset.prod_eq_one fun w hw => by
      rw [inv_inv, h1 w hw]; exact (hadm.1 w hw).2.2.1
    rw [this, map_one]
  rw [e, one_smul] at this
  exact this

theorem p_one (hadm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {v : Pl K} (h : ∀ w ∈ Q, w ≠ v ∧ w ≠ conjPlace K v) {g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C}
    (hg : g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C v) : ∀ w ∈ Q, cx.D0.p w g = 1 := fun w hw =>
  (fp_eq_one cx.hG (hadm.1 w hw).1).2 (DefiniteUnitaryGroup.mem_Gv'.1 hg w (h w hw).1 (h w hw).2)

theorem good_of (hU : UnitaryBaseChange.UnitaryBaseChangeAscent) (h4 : ConstituentContainingType) (ok : UnitaryDatumHypotheses cx) (hadm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η)
    {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ)} (hπ : UnitaryBaseChange.ConstA (C := cx.C) wx.lw π)
    {u : TensorMultiIndex cx.dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ}
    (hu : u ∈ DefiniteUnitaryGroup.Iso' (Rc wx) (cx.D0.levelAtPlaces Q J) (η' cx hadm)) (hm : ∀ i, u i ∈ π) (h0 : u ≠ 0) :
    ∃ Pi, Good wx (π, Pi) := by
  obtain ⟨oa, a1, fd, -, ⟨t0, ht0⟩, -⟩ := ok
  have D := dict K fd
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 h0
  have wS : ∀ t, cx.w t ∈ cx.S := fun t => (cx.wS _).2 ⟨t, .inl rfl⟩
  have hQ : ∀ t, ∀ w ∈ Q, w ≠ cx.w t ∧ w ≠ conjPlace K (cx.w t) := fun t w hw => by
    obtain ⟨e1, e2⟩ := cx.place_ne_of_good t (hadm.1 w hw).1
    refine ⟨e1.symm, fun e => e2 ?_⟩
    rw [e, cPl_cPl]
  have hloc : ∀ t, ∃ σ', UnitaryBaseChange.LocalJacquetLanglandsComponent π (cx.w t) σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' (π'.loc (cx.w t)) := fun t =>
    h4 K cx.B a cx.C cx.S cx.A D.1 oa a1 cx.dat wx.lw π hπ (cx.w t) (wS t) _ (cx.sc t) _ (cx.r t) (cx.irr t)
      (cx.jl t) (tupleSlice u i0 t) (tupleSlice_ne_zero hi0 t) (tupleSlice_mem hm i0 t) fun g hg y => by
    obtain ⟨g1, g2⟩ := mem_and_mem_of_mem_localLevel cx (by omega) (wS t) hg
    have hfix := fix_of hadm wx hu g1 (p_one hadm (hQ t) g2)
    refine tupleSlice_mulVec (fun g => DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g) g t (fun s => cx.r s (DefiniteUnitaryGroup.prG cx.C (cx.w s) g)) (fun s hs => ?_) u i0
      (fun i => apply_eq_sum_of_Rt_fixed hfix i) y
    have e : DefiniteUnitaryGroup.prG cx.C (cx.w s) g = 1 := DefiniteUnitaryGroup.mem_Gv'.1 g2 _ (fun e => hs (cx.wD t s (.inl e)).symm)
      (fun e => hs (cx.wD t s (.inr e)).symm)
    show cx.r s (DefiniteUnitaryGroup.prG cx.C (cx.w s) g) = 1
    rw [e, map_one]
  obtain ⟨Pi, hPi⟩ := hU K cx.B a cx.C cx.S cx.A D.1 oa a1 cx.dat wx.lw π hπ
    ⟨cx.w ⟨t0, ht0⟩, wS _, _, (hloc _).choose_spec.1⟩
  refine ⟨Pi, hπ, hPi, fun v hv => ⟨u i0, hm i0, hi0, fun g hg => ?_⟩, hloc⟩
  obtain ⟨g1, g2⟩ := hg
  have hvS : v ∉ cx.S := fun h => (cx.dat.spl v h).1 hv
  have hQv : ∀ w ∈ Q, w ≠ v ∧ w ≠ conjPlace K v := fun w hw => by
    rw [hv]
    have : w ≠ v := fun e => (cx.hG w (hadm.1 w hw).1).2 (by rw [e, hv])
    exact ⟨this, this⟩
  have hfix := fix_of hadm wx hu g1 (p_one hadm hQv g2)
  have e1 : ρ0 cx.C cx.w cx.dd cx.r g = 1 := DefiniteUnitaryGroup.piHom_one _ fun t => by
    have ne : cx.w t ≠ v := fun e => hvS (e ▸ wS t)
    have e : DefiniteUnitaryGroup.prG cx.C (cx.w t) g = 1 := DefiniteUnitaryGroup.mem_Gv'.1 g2 _ ne (by rwa [hv])
    show cx.r t (DefiniteUnitaryGroup.prG cx.C (cx.w t) g) = 1
    rw [e, map_one]
  have := apply_eq_sum_of_Rt_fixed hfix i0
  rw [e1] at this
  simpa [Matrix.one_apply] using this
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
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} {cx : Cx l a K ι T π'}
  {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}
  (wx : WeightComparisonData cx)

abbrev Trx (f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → Fin (Fintype.card (TensorMultiIndex cx.dd)) × Fin wx.d → Ql l) :
    TensorMultiIndex cx.dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ := Tr ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X f
abbrev Unx (G : TensorMultiIndex cx.dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ) :
    DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → Fin (Fintype.card (TensorMultiIndex cx.dd)) × Fin wx.d → Ql l :=
  FormOfTuple ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X G

theorem mem_levelForms_iff₂ (ha : 0 < a) (htors : Tors) (hadm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η)
    (f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → Fin (Fintype.card (TensorMultiIndex cx.dd)) × Fin wx.d → Ql l) :
    f ∈ (cx.G ha htors).D.CharacterIsotypicForms (cx.G ha htors).Δ ((cx.G ha htors).τ wx.ξ) Q J η ↔
      (∀ γ i x, Trx wx f i (DefiniteUnitaryGroup.jG cx.B cx.C γ * x) = wx.lw.ρ γ *ᵥ Trx wx f i x) ∧
        Trx wx f ∈ DefiniteUnitaryGroup.Iso' (Rc wx) (cx.D0.levelAtPlaces Q J) (η' cx hadm) := by
  have hlev : ∀ u ∈ cx.D0.levelAtPlaces Q J, (∀ x, (cc (Q := Q) cx η u • Matrix.kroneckerMap (· * ·)
      (ρℓ cx.F cx.w cx.dd cx.r ι cx.X u) (wx.ξ u)) *ᵥ f (x * u) = f x) ↔
      Rc wx u (Trx wx f) = ι (cc (Q := Q) cx η u⁻¹) • Trx wx f := fun u hu =>
    level_iff ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X (F := cx.F) u (good_of_mem cx.w hu.1) _ _
      (by rw [← map_mul, mul_comm, cc_inv cx hadm hu, map_one]) f
  change ((∀ δ ∈ DefiniteUnitaryGroup.RationalPoints cx.B cx.C, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ cx.D0.levelAtPlaces Q J, ∀ x,
    (cc (Q := Q) cx η u • Matrix.kroneckerMap (· * ·) (ρℓ cx.F cx.w cx.dd cx.r ι cx.X u) (wx.ξ u)) *ᵥ
      f (x * u) = f x) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun γ i x => (left_iff ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X γ (wx.pass γ) f x).1
      (h1 _ ((DefiniteUnitaryGroup.range_jG_eq_rationalPoints (B := cx.B) (C := cx.C)).le ⟨γ, rfl⟩) x) i,
      fun k => (hlev k.1 k.2).1 (h2 k.1 k.2)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun δ hδ x => ?_, fun u hu x => (hlev u hu).2 (h2 ⟨u, hu⟩) x⟩
    obtain ⟨γ, rfl⟩ := (DefiniteUnitaryGroup.range_jG_eq_rationalPoints (B := cx.B) (C := cx.C)).ge hδ
    exact (left_iff ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X γ (wx.pass γ) f x).2 fun i => h1 γ i x

theorem mem_SFa_of_equivariant_of_isotypic (hadm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {G : TensorMultiIndex cx.dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ}
    (h1 : ∀ γ i x, G i (DefiniteUnitaryGroup.jG cx.B cx.C γ * x) = wx.lw.ρ γ *ᵥ G i x)
    (h2 : G ∈ DefiniteUnitaryGroup.Iso' (Rc wx) (cx.D0.levelAtPlaces Q J) (η' cx hadm)) (i : TensorMultiIndex cx.dd) :
    G i ∈ UnitaryBaseChange.AlgebraicAutomorphicForms cx.C wx.lw := by
  have := cx.H.top
  obtain ⟨U, hU, hUL, hU1⟩ := exU cx hadm
  refine Submodule.subset_span ⟨fun γ x => h1 γ i x, U ⊓ (ρ0 cx.C cx.w cx.dd cx.r).ker, ?_, fun u hu => ?_⟩
  · rw [Subgroup.coe_inf]
    exact hU.inter (ρ0_open cx.H cx.w cx.dd cx.r fun t => (cx.irr t).1)
  · have e := h2 ⟨u, hUL hu.1⟩
    have e1 : ((η' cx hadm ⟨u, hUL hu.1⟩ : ℂˣ) : ℂ) = 1 := by
      show ι (cc (Q := Q) cx η u⁻¹) = 1
      rw [hU1 _ (inv_mem hu.1), map_one]
    rw [e1, one_smul] at e
    have e2 : ρ0 cx.C cx.w cx.dd cx.r u⁻¹ = 1 := MonoidHom.mem_ker.1 (inv_mem hu.2)
    have e3 := congrFun e i
    change TwistedTupleRepresentation _ _ u G i = G i at e3
    rw [twistedTupleRepresentation_apply, e2] at e3
    simpa [Matrix.one_apply] using e3

theorem smooth_of_constituent {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ)} (hπ : UnitaryBaseChange.ConstA (C := cx.C) wx.lw π)
    {f : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ} (hf : f ∈ π) :
    IsOpen {g | DefiniteUnitaryGroup.act (UnitaryBaseChange.t1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C →* Matrix wx.lw.κ wx.lw.κ ℂ) g f = f} := by
  have := cx.H.top
  obtain ⟨U, hU, h⟩ := (UnitaryFormsExistence.equivariant_and_smooth_of_mem_SFa wx.lw (hπ.1 hf)).2
  exact stab_open _ _ (Filter.mem_of_superset (hU.mem_nhds (one_mem U)) h)

theorem unitaryDatumSpanning₂ (hU : UnitaryBaseChange.UnitaryBaseChangeAscent) (h3 : FormsLeSupConstituents) (h4 : ConstituentContainingType) : UnitaryDatumSpanning := by
  intro l a _ K _ _ ι T π' cx ha htors wx ok Q J η hadm f hf
  have := cx.H.top
  obtain ⟨h1, h2⟩ := (mem_levelForms_iff₂ wx ha htors hadm f).1 hf
  have D := dict K ok.2.2.1
  have hsup := h3 K cx.B a cx.C cx.S cx.A D.1 ok.1 ok.2.1 cx.dat wx.lw
  have hF : Trx wx f ∈ sSup (tup (TensorMultiIndex cx.dd) '' {π | UnitaryBaseChange.ConstA (C := cx.C) wx.lw π}) :=
    mem_sSup_tup_image fun i => hsup (mem_SFa_of_equivariant_of_isotypic wx hadm h1 h2 i)
  have hsp := DefiniteUnitaryGroup.split_sup (ρ := Rc wx) _
    (by
      rintro _ ⟨π, hπ, rfl⟩ g F hF
      exact Rt_mem_tup_of_invariant _ _ hπ.2.2.1 g hF)
    (by
      rintro _ ⟨π, hπ, rfl⟩ F hF
      exact isOpen_stabilizer_Rt (ρ0_open cx.H cx.w cx.dd cx.r fun t => (cx.irr t).1) _ F
        fun i => smooth_of_constituent wx hπ (mem_tupleSubmodule_iff.1 hF i))
    (cx.D0.levelAtPlaces Q J) (lev_cpt cx hadm) (η' cx hadm) (η'_open cx hadm) hF h2
  rw [← Un_Tr_cancel ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X f]
  refine Submodule.span_induction (p := fun G _ => Unx wx G ∈ ⨆ x : GoodConstituents wx, ConstituentSubmodule wx x ⊓
    (cx.G ha htors).D.CharacterIsotypicForms (cx.G ha htors).Δ ((cx.G ha htors).τ wx.ξ) Q J η) ?_ ?_ ?_ ?_ hsp
  · rintro u ⟨hu, _, ⟨π, hπ, rfl⟩, hm⟩
    by_cases h0 : u = 0
    · subst h0; rw [show Unx wx 0 = 0 from inverseTransport_zero ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X]; exact zero_mem _
    obtain ⟨Pi, hg⟩ := good_of wx hU h4 ok hadm hπ hu (mem_tupleSubmodule_iff.1 hm) h0
    have eT : Trx wx (Unx wx u) = u := transport_inverseTransport ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X u
    refine Submodule.mem_iSup_of_mem ⟨(π, Pi), hg⟩ ⟨fun i => ?_, (mem_levelForms_iff₂ wx ha htors hadm _).2 ?_⟩
    · have : cmp wx.lw cx.dd (Φd ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X (Unx wx u)) i = u i := congrFun eT i
      rw [this]; exact mem_tupleSubmodule_iff.1 hm i
    · rw [eT]
      exact ⟨fun γ i x => (UnitaryFormsExistence.equivariant_and_smooth_of_mem_SFa wx.lw (hπ.1 (mem_tupleSubmodule_iff.1 hm i))).1 γ x, hu⟩
  · rw [show Unx wx 0 = 0 from inverseTransport_zero ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X]; exact zero_mem _
  · intro G G' _ _ h h'
    rw [show Unx wx (G + G') = Unx wx G + Unx wx G' from Un_map_add ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X G G']
    exact add_mem h h'
  · intro c G _ h
    rw [show Unx wx (c • G) = ι.symm c • Unx wx G from Un_map_smul ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X c G]
    exact Submodule.smul_mem _ _ h
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
