import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.AffineWeylProduct
import Gln.ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.SymmetricOperators
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ConvolutionOperators.OperatorExistence
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.HeckeMonomialRestriction
open scoped WithZeroTopology
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem under_eq_of_under_eq_of_liesOver {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {w : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (h2 : PlaceLiesAbove w v) : ∀ P : Ideal Zb, P.IsMaximal →
      P.under (𝓞 A') = w.asIdeal → P.under (𝓞 A) = v.asIdeal := by
  intro P _ hP
  obtain ⟨Q, _, hQ, hQ'⟩ := h2
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← Ideal.under_under (B := 𝓞 A') P, hP, ← hQ, Ideal.under_under]
  exact hQ'

theorem lies_ex {A : Fld} [NumberField A] (w : RamanujanSelberg.Pl A) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 A) = w.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨P, hP, hP'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
  exact ⟨P, hP, hP'.over.symm⟩

theorem exists_place_under_eq {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') (v : RamanujanSelberg.Pl A) (P : Ideal Zb) (hP : P.IsMaximal)
    (hv : P.under (𝓞 A) = v.asIdeal) : ∃ w : RamanujanSelberg.Pl A', P.under (𝓞 A') = w.asIdeal := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨⟨P.under (𝓞 A'), inferInstance, fun hb => v.ne_bot ?_⟩, rfl⟩
  rw [← hv, ← Ideal.under_under (B := 𝓞 A') P, hb, Ideal.under_bot]

theorem deg_one {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {w : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (P : Ideal Zb) [P.IsMaximal] (hw : P.under (𝓞 A') = w.asIdeal) (hv : P.under (𝓞 A) = v.asIdeal)
    (hD : DecompositionGroupAt P ⊓ Gal A ≤ Gal A') :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ∧ (∃ e : LocalCorrespondence.Ext (lf v) (lf w), EOv h e) ∧
      ∀ e : LocalCorrespondence.Ext (lf v) (lf w), EOv h e → ∀ y, Valued.v (e.f y) = Valued.v y := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu : w.under (𝓞 A) = v := HeightOneSpectrum.ext (by
    show w.asIdeal.under (𝓞 A) = v.asIdeal
    rw [← hw, Ideal.under_under, hv])
  subst hu
  have hd := (CharactersWithLocalConditions.dict A A' P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD)
  rw [hw] at hd
  haveI : w.asIdeal.LiesOver (w.under (𝓞 A)).asIdeal := ⟨rfl⟩
  refine ⟨?_, WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext w, fun e he y => ?_⟩
  · have hn := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 A) (w.under (𝓞 A)).asIdeal w.asIdeal
    rw [hd.2, pow_one] at hn
    exact hn.symm
  · refine congrFun (ArtinGaloisProofs.e_deg.eq_on (f := fun y => Valued.v (e.f y)) (g := fun y => Valued.v y)
      ((WeilDeligneTheory.F.cont_val w).comp e.cont) (WeilDeligneTheory.F.cont_val _) fun a => ?_) y
    show Valued.v (e.f (algebraMap A _ a)) = _
    rw [he a]
    have hva := HeightOneSpectrum.valuation_liesOver A' (w.under (𝓞 A)) w a
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 A)).ne_bot, hd.1, pow_one] at hva
    show Valued.v (algebraMap A' (w.adicCompletion A') (algebraMap A A' a)) = _
    exact (WeilDeligneTheory.F.val_alg w _).trans (hva.symm.trans (WeilDeligneTheory.F.val_alg _ a).symm)

end ArtinGaloisProofs.HeckeMonomialRestriction

namespace ArtinGaloisProofs.HeckeMonomialRestriction
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.TraceMapHeckeCommute
open DworkFamily.St (Fld Qb Zb)

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B}

abbrev LocalGroupAtPlace (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) : Type := GL (Fin D.N) (w.adicCompletion D.K)

theorem th_th {w : RamanujanSelberg.Pl D.K} (g : LocalGroupAtPlace D w) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g := by
  apply Units.ext
  rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, ← map_inv, ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, inv_inv, Matrix.transpose_transpose]

def tau (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) : LocalGroupAtPlace D w →* LocalGroupAtPlace D w :=
  if Str D w then MonoidHom.id _ else inverseTransposeHom₄

theorem tau_tau {w : RamanujanSelberg.Pl D.K} (g : LocalGroupAtPlace D w) : tau D w (tau D w g) = g := by
  unfold tau; split_ifs
  · rfl
  · exact th_th g

def localGroupEmbedding₂ (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) : LocalGroupAtPlace D w →* FiniteAdelicGL₁₁ D :=
  MonoidHom.mk' (fun a => (ArtinGalois.Fam.locEx_holds B D w a).choose) fun a b => by
    have ha := (ArtinGalois.Fam.locEx_holds B D w a).choose_spec
    have hb := (ArtinGalois.Fam.locEx_holds B D w b).choose_spec
    have hab := (ArtinGalois.Fam.locEx_holds B D w (a * b)).choose_spec
    refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w' => ?_
    rw [map_mul]
    by_cases h : w' = w
    · subst h
      exact Units.ext (by rw [hab.1, Units.val_mul, Units.val_mul, ha.1, hb.1])
    · rw [hab.2 w' h, ha.2 w' h, hb.2 w' h, one_mul]

theorem componentAt_localGroupEmbedding {w : RamanujanSelberg.Pl D.K} (a : LocalGroupAtPlace D w) : atW D w (localGroupEmbedding₂ D w a) = a :=
  Units.ext (ArtinGalois.Fam.locEx_holds B D w a).choose_spec.1

theorem atW_iw_of_ne {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (a : LocalGroupAtPlace D w) : atW D w' (localGroupEmbedding₂ D w a) = 1 :=
  (ArtinGalois.Fam.locEx_holds B D w a).choose_spec.2 w' h

def transportedLocalEmbedding (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) : G (LocalCorrespondence.lf w) D.N →* FiniteAdelicGL₁₁ D := (localGroupEmbedding₂ D w).comp (tau D w)

theorem componentAt_transportedLocalEmbedding {w : RamanujanSelberg.Pl D.K} (a : G (LocalCorrespondence.lf w) D.N) : atW D w (transportedLocalEmbedding D w a) = tau D w a := componentAt_localGroupEmbedding _

theorem atW_jwm_of_ne {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (a : G (LocalCorrespondence.lf w) D.N) : atW D w' (transportedLocalEmbedding D w a) = 1 :=
  atW_iw_of_ne h _

theorem commute_jwm_of_atW_eq_one {w : RamanujanSelberg.Pl D.K} (a : G (LocalCorrespondence.lf w) D.N) {v : FiniteAdelicGL₁₁ D} (hv : atW D w v = 1) : Commute (transportedLocalEmbedding D w a) v := by
  refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w' => ?_
  rw [map_mul, map_mul]
  by_cases h : w' = w
  · subst h; rw [hv, mul_one, one_mul]
  · rw [atW_jwm_of_ne h, mul_one, one_mul]

theorem le_exp_iff (a : WithZero (Multiplicative ℤ)) : a ≤ WithZero.exp (-((1 : ℕ) : ℤ)) ↔ a < 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, a = WithZero.exp k := ⟨WithZero.log a, (WithZero.exp_log h).symm⟩
    rw [← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]
    omega

theorem tau_mem {w : RamanujanSelberg.Pl D.K} (g : G (LocalCorrespondence.lf w) D.N) :
    tau D w g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 ↔ g ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) := by
  have hj : g ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) ↔
      ((∀ p q, Valued.v (g.val p q) ≤ 1) ∧ ∀ p q, Valued.v ((g⁻¹).val p q) ≤ 1) ∧
        ∀ p q : Fin D.N, B.b + 1 ≤ p.val → q.val < B.b + 1 → Valued.v (g.val p q) < 1 := by
    rw [mem_parahoricSubgroup, mem_integralGL_iff_entries]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  by_cases hs : Str D w
  · have e : tau D w g = g := by unfold tau; rw [if_pos hs]; rfl
    rw [e, hj]
    exact ⟨fun h => ⟨h.1, fun p q hp hq => (le_exp_iff _).1 (h.2 p q (by rw [if_pos hs]; exact ⟨hp, hq⟩))⟩,
      fun h => ⟨h.1, fun p q hpq => by
        rw [if_pos hs] at hpq; exact (le_exp_iff _).2 (h.2 p q hpq.1 hpq.2)⟩⟩
  · have e : tau D w g = inverseTransposeHom₄ g := by unfold tau; rw [if_neg hs]
    have v1 : ∀ p q, (inverseTransposeHom₄ g : LocalGroupAtPlace D w).val p q = (g⁻¹).val q p := fun p q => by
      rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val]; rfl
    have v2 : ∀ p q, ((inverseTransposeHom₄ g : LocalGroupAtPlace D w)⁻¹).val p q = g.val q p := fun p q => by
      rw [← map_inv, ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, inv_inv]; rfl
    rw [e]
    have hlow : g ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) →
        ∀ p q : Fin D.N, B.b + 1 ≤ p.val → q.val < B.b + 1 → Valued.v ((g⁻¹).val p q) < 1 := fun h =>
      (mem_parahoricSubgroup.1 ((J1g _).inv_mem h)).2.2
    constructor
    · intro h
      have hi : g⁻¹ ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) := by
        refine mem_parahoricSubgroup.2 ⟨mem_integralGL_iff_entries.2 ⟨fun p q => ?_, fun p q => ?_⟩, fun p q => ?_, fun p q hp hq => ?_⟩
        · rw [← v1]; exact h.1.1 q p
        · rw [inv_inv, ← v2]; exact h.1.2 q p
        · rw [← v1]; exact h.1.1 q p
        · rw [← v1]; exact (le_exp_iff _).1 (h.2 q p (by rw [if_neg hs]; exact ⟨hq, hp⟩))
      simpa using (J1g _).inv_mem hi
    · intro h
      obtain ⟨⟨a, b⟩, -⟩ := hj.1 h
      refine ⟨⟨fun p q => by rw [v1]; exact b q p, fun p q => by rw [v2]; exact a q p⟩, fun p q hpq => ?_⟩
      rw [if_neg hs] at hpq
      rw [v1]
      exact (le_exp_iff _).2 (hlow h q p hpq.2 hpq.1)

theorem ex_unif {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    ∃ (j : Fin D.r) (_ : PlaceLiesAbove w (D.q j n)) (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K),
      (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) ∧
      ∃ ϖ : (LocalCorrespondence.lf w).Kˣ, RamanujanSelberg.Unif (LocalCorrespondence.lf w).v ϖ ∧ (ϖ : (LocalCorrespondence.lf w).K) = e (D.unif j n) := by
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hw
  have hov := hj
  obtain ⟨P, hP, hPK, hPF⟩ := hj
  haveI := hP
  obtain ⟨-, ⟨e, he⟩, hval⟩ := deg_one D.hFK P hPK hPF (D.q_splitsCompletely j n P hP hPF)
  have hv : Valued.v (e.f (D.unif j n)) = WithZero.exp (-1 : ℤ) := (hval e he _).trans (D.hunif j n)
  have hne : e.f (D.unif j n) ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  exact ⟨j, hov, e.f, fun x => he x, Units.mk0 _ hne, hv, rfl⟩

theorem isLoc_lp {w : RamanujanSelberg.Pl D.K} (k : ℕ) (ϖ : (LocalCorrespondence.lf w).Kˣ) :
    IsLocAt D w (Matrix.diagonal fun j' : Fin D.N => if j'.val < k then
      (if Str D w then (ϖ : (LocalCorrespondence.lf w).K) else (ϖ : (LocalCorrespondence.lf w).K)⁻¹) else 1)
      (transportedLocalEmbedding D w (ArtinGalois.CyclicBaseChangeInputs.lp k ϖ : G (LocalCorrespondence.lf w) D.N)) := by
  refine ⟨?_, fun w' h => atW_jwm_of_ne h _⟩
  rw [componentAt_transportedLocalEmbedding]
  have hv : ((ArtinGalois.CyclicBaseChangeInputs.lp k ϖ : G (LocalCorrespondence.lf w) D.N) : LocalGroupAtPlace D w).val =
      Matrix.diagonal fun j' : Fin D.N => if j'.val < k then (ϖ : (LocalCorrespondence.lf w).K) else 1 := by
    rw [lp_eq]
    unfold te vec
    show Matrix.diagonal _ = _
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    by_cases h : a.val < k <;> simp [mem_low, h]
  by_cases hs : Str D w
  · unfold tau
    simp only [if_pos hs]
    exact hv
  · unfold tau
    simp only [if_neg hs]
    rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_diag _ _ (fun a => by split_ifs <;> simp) hv]
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    split_ifs <;> simp

variable {n cc : ℕ}

theorem rn0 : D.AuxiliaryPlaceSet₂ 0 = ∅ := by simp [Datum.AuxiliaryPlaceSet₂]

theorem jwm_mem_levelSubgroup_iff (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) (a : G (LocalCorrespondence.lf w.1) D.N) :
    transportedLocalEmbedding D w.1 a ∈ LevelSubgroup D n cc ↔ a ∈ J1g (x := LocalCorrespondence.lf w.1) (n := D.N) (B.b + 1) := by
  have hs : ((LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D n cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc).1
  constructor
  · intro h
    have := ArtinGaloisProofs.AuxiliaryPlaceOperator.localComponent_mem_parahoric_at_auxiliary_place hcc ⟨_, h⟩ w.2
    rw [componentAt_transportedLocalEmbedding] at this
    exact (tau_mem a).1 this
  · intro h
    show _ ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))
    rw [hs]
    intro w'
    by_cases e : w' = w.1
    · subst e
      rw [componentAt_transportedLocalEmbedding]
      obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
      refine ⟨fun hi => ?_, fun hi => (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hj hi).elim, fun _ => (tau_mem a).2 h, fun hi => ?_⟩
      · exfalso
        obtain ⟨v, hv, hov⟩ := hi
        rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hj] at hv
        exact D.qS j n hv.1
      · exact ((tau_mem a).2 h).1
    · rw [atW_jwm_of_ne e]
      exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
        fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩

theorem tau_atW_mem_KO_of_mem_levelSubgroup (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) :
    tau D w.1 (atW D w.1 u) ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N := by
  have hs : ((LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D 0 cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D 0 cc hcc).1
  have hu' : u ∈ LevelSubgroupConditions D 0 cc := by rw [← hs]; exact hu
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
  obtain ⟨-, -, -, d⟩ := hu' w.1
  have h : atW D w.1 u ∈ IntegralGeneralLinear₃ D w.1 := d fun ⟨v, hv, hov⟩ => by
    rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hj] at hv
    rcases hv with (hv | hv) | hv
    all_goals first
      | exact D.qS j n hv
      | exact D.qS j n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)
      | (rw [rn0] at hv; exact Set.notMem_empty _ hv)
  refine mem_integralGL_iff_entries.2 ?_
  unfold tau
  split_ifs
  · exact h
  · refine ⟨fun p q => ?_, fun p q => ?_⟩
    · rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val]; exact h.2 q p
    · rw [← map_inv, ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, inv_inv]; exact h.1 q p

theorem jwm_mem_levelSubgroup_zero (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) {a : G (LocalCorrespondence.lf w.1) D.N} (ha : a ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N) :
    transportedLocalEmbedding D w.1 a ∈ LevelSubgroup D 0 cc := by
  have hs : ((LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D 0 cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D 0 cc hcc).1
  show _ ∈ (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))
  rw [hs]
  intro w'
  by_cases e : w' = w.1
  · subst e
    rw [componentAt_transportedLocalEmbedding]
    obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
    refine ⟨fun hi => ?_, fun hi => (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hj hi).elim, fun hi => ?_, fun _ => ?_⟩
    · exfalso
      obtain ⟨v, hv, hov⟩ := hi
      rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hj] at hv
      exact D.qS j n hv.1
    · rw [rn0] at hi; obtain ⟨_, h, _⟩ := hi; exact h.elim
    · have h := mem_integralGL_iff_entries.1 ha
      unfold tau
      split_ifs
      · exact h
      · refine ⟨fun p q => ?_, fun p q => ?_⟩
        · rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val]; exact h.2 q p
        · rw [← map_inv, ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, inv_inv]; exact h.1 q p
  · rw [atW_jwm_of_ne e]
    exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
      fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩

end ArtinGaloisProofs.HeckeMonomialRestriction
