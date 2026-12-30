import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
open scoped NumberField Classical Pointwise ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A Filter WithZero
open ClassFieldsTheory hiding Pl
open UnitaryTraceComparison.CMClassFieldTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnramifiedReciprocity
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
section om
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℤˣ} (h : IsOpenKernelHeckeCharacter₃ ω)
  (hu : ∀ v, ∀ u ∈ CompletionUnits v, ω (atI v u) = 1)
include h hu
lemma character_finite_eq_prod (a : IdeleGroup₄ k) (S : Finset (ClassFieldsTheory.Pl k)) (hS : ∀ v ∉ S, evI v a ∈ CompletionUnits v) :
    ω (1, a.2) = ∏ v ∈ S, ω (atI v (evI v a)) := by
  set P := ∏ v ∈ S, atI v (evI v a) with hP
  have h1 : P.1 = 1 := by
    rw [hP, Prod.fst_prod]; exact Finset.prod_eq_one fun v _ => (isLocalIdeleAtFinitePlace_localIdele v _).1
  have e := finite_part_eq_one_of_infinite_eq_one h (a := a * P⁻¹) fun v => by
    rw [map_mul, map_inv, hP, ideleComponent_prod_localIdele₂]
    split_ifs with c
    · simp
    · simpa using hu v _ (hS v c)
  have : ((1, a.2) : IdeleGroup₄ k) = (1, (a * P⁻¹).2) * P := by
    refine Prod.ext ?_ ?_
    · simp [h1]
    · simp
  rw [this, map_mul, e, one_mul, hP, map_prod]
end om
def sg (t : K) (u : ClassFieldsTheory.Pl K) : ℤˣ := (-1) ^ log (u.valuation K t)
lemma recip (hU : Unr K) (t : K) (h0 : t ≠ 0) (ht : star t = t) (T : Finset (InfinitePlace K))
    (hs : ∀ φ : K →+* ℂ, 0 < (φ t).re * if InfinitePlace.mk φ ∈ T then -1 else 1) :
    (-1) ^ T.card * ∏ᶠ u ∈ {u : ClassFieldsTheory.Pl K | conjPlace K u = u}, sg t u = 1 := by
  obtain ⟨k, L, _, _, i, j, H⟩ := ex_St (K := K)
  obtain ⟨ω, h1, h2, h3, -⟩ := H.art hU
  obtain ⟨ρ, hρ⟩ := H.rho
  obtain ⟨a, rfl⟩ := (H.hi t).1 ht
  let a' := Units.mk0 a fun e => h0 (by rw [e, map_zero])
  have := omega_eq_neg_one_pow_card_mul_finite_part h1 h3 (principalIdele₄ k a') (T.map ρ.toEmbedding) fun v => by
    obtain ⟨φ, rfl⟩ : ∃ φ, ρ (.mk φ) = v := ⟨(ρ.symm v).embedding, by simp⟩
    have := hs φ
    rw [hρ] at this
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    convert this using 2
    rfl
  rw [h1.2, Finset.card_map] at this
  have hu : ∀ v, ∀ u ∈ CompletionUnits v, ω (atI v u) = 1 := fun v u hu => by
    obtain ⟨d, e, -⟩ := h2 v
    rw [e, show od u = 0 from hu, zpow_zero]
  set b := principalIdele₄ k a' with hb
  let S := (eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 b.2.isUnit).2).toFinset
  have hS : ∀ v ∉ S, evI v b ∈ CompletionUnits v := fun v hv => by
    have : Valued.v (b.2.val v) = 1 := by_contra fun e => hv ((Set.Finite.mem_toFinset _).2 e)
    show -log (Valued.v (evI v b).val) = 0
    rw [show (evI v b).val = b.2.val v from rfl, this, log_one, neg_zero]
  rw [character_finite_eq_prod h1 hu b S hS] at this
  let g := fun v => ω (atI v (evI v b))
  have e1 : ∏ v ∈ S, g v = ∏ᶠ v, g v := (finprod_eq_prod_of_mulSupport_subset g fun v hv => by
    by_contra c
    exact hv (hu v _ (hS v c))).symm
  let t : Set (ClassFieldsTheory.Pl k) := {v | ∃ u, PlaceLiesOverAlong₂ i v u ∧ conjPlace K u = u}
  have e2 : ∏ᶠ v, g v = ∏ᶠ v ∈ t, g v := by
    rw [← finprod_mem_univ]
    refine finprod_mem_inter_mulSupport_eq' g _ _ fun v hv => ?_
    refine iff_of_true trivial ?_
    by_contra c
    obtain ⟨d, e, hd⟩ := h2 v
    have : d = 1 := by_contra fun n => c (hd.1 n)
    exact hv (by show ω _ = 1; rw [e, this, one_zpow])
  have e3 : ∏ᶠ u ∈ {u : ClassFieldsTheory.Pl K | conjPlace K u = u}, sg (i a) u = ∏ᶠ v ∈ t, g v := by
    refine finprod_mem_eq_of_bijOn (und i) ⟨fun u hu => ⟨u, liesOver_placeBelow₂ i u, hu⟩, fun u hu u' hu' e => ?_,
      fun v ⟨u, o, f⟩ => ⟨u, f, placeUnder_eq_of_liesOver₂ o⟩⟩ fun u f => ?_
    · have o := liesOver_placeBelow₂ i u
      have o' := liesOver_placeBelow₂ i u'
      rw [← e] at o'
      exact (H.uniq o o' hu).symm
    · have o := liesOver_placeBelow₂ i u
      set v := und i u
      obtain ⟨d, e', hd⟩ := h2 v
      have ex : ∃ u, PlaceLiesOverAlong₂ i v u ∧ conjPlace K u = u := ⟨u, o, f⟩
      obtain rfl := (Int.units_eq_one_or d).resolve_left (hd.2 ex)
      have e4 : od (evI v b) = -log (u.valuation K (i a)) := by rw [H.val hU o f, ← val_alg]; rfl
      show _ = ω _
      rw [e', e4, sg, zpow_neg]
      simp
  rw [e3, ← e2, ← e1]
  have := this.symm
  simpa using this
end UnitaryTraceFormula.UnramifiedReciprocity
