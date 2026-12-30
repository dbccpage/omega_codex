import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.IdeleCharacter
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP ev principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnramifiedReciprocity
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (E) in
def cM : FiniteAdeles₄ E →* FiniteAdeles₄ E := (UnitaryLift.cA E).c.toRingHom.toMonoidHom
theorem cM_apply (y : FiniteAdeles₄ E) : cM E y = (UnitaryLift.cA E).c y := rfl
variable (E) in
def cI : IdeleGroup₃ E →* IdeleGroup₃ E := MonoidHom.mk' (fun x => ((x.1.1, fun i => uC (x.1.2 i)), Units.map (cM E) x.2)) fun a b =>
  Prod.ext (Prod.ext rfl (funext fun i => map_mul _ _ _)) (map_mul _ _ _)
theorem ideleConj_ideleConj (x : IdeleGroup₃ E) : cI E (cI E x) = x :=
  Prod.ext (Prod.ext rfl (funext fun i => Units.ext (Complex.conj_conj _))) (Units.ext ((UnitaryLift.cA E).invol _))
def st (q : Eˣ) : Eˣ := Units.map (AutomorphicRepresentationsGL.cc0 E).toMonoidHom q
theorem ideleConj_principal₂ (q : Eˣ) : cI E (principalIdele₂ E q) = principalIdele₂ E (st q) := by
  refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun i => Units.ext ?_)) (Units.ext ?_)
  · exact (IsCMField.complexEmbedding_complexConj E (coE i) q).symm
  · exact (UnitaryLift.cA E).ext q
theorem continuous_ideleConj₃ : Continuous (cI E) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_) ?_
  · refine continuous_pi fun i => ?_
    exact (Continuous.units_map _ Complex.continuous_conj).comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  · exact (Continuous.units_map _ (DefiniteUnitaryGroup.cont_c (UnitaryLift.cA E))).comp continuous_snd
variable (E) in
def fI : IdeleGroup₃ E →* IdeleGroup₃ E := MonoidHom.id _ / cI E
theorem divIdeleConj_apply (x : IdeleGroup₃ E) : fI E x = x / cI E x := rfl
theorem fI_cI_eq_inv (x : IdeleGroup₃ E) : fI E (cI E x) = (fI E x)⁻¹ := by
  rw [divIdeleConj_apply, divIdeleConj_apply, ideleConj_ideleConj, inv_div]
theorem continuous_divIdeleConj : Continuous (fI E) := continuous_id.div' continuous_ideleConj₃
variable (E) in
def NormOneIntegralIdeles : Set (IdeleGroup₃ E) := (Set.univ ×ˢ Set.pi Set.univ fun _ => {u : ℂˣ | |Real.log ‖u.val‖| ≤ 0}) ×ˢ (IntegralFiniteAdeleUnits E : Set (FiniteAdeles₄ E)ˣ)
theorem CC_fin : {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E}.Finite :=
  AutomorphicRepresentationsGL.finite_principalIdele_mem_compact (((Set.toFinite Set.univ).isCompact.prod (isCompact_univ_pi fun _ => AutomorphicRepresentationsGL.log_cpt 0)).prod AutomorphicRepresentationsGL.isCompact_UO)
theorem mem_CC (q : Eˣ) (h : (principalIdele₂ E (q / st q)).2 ∈ IntegralFiniteAdeleUnits E) : principalIdele₂ E (q / st q) ∈ NormOneIntegralIdeles E := by
  refine ⟨⟨trivial, fun w _ => ?_⟩, h⟩
  have : ‖((principalIdele₂ E (q / st q)).1.2 w : ℂ)‖ = 1 := by
    show ‖coE w ((q / st q : Eˣ) : E)‖ = 1
    rw [Units.val_div_eq_div_val, map_div₀, norm_div]
    show ‖coE w q‖ / ‖coE w (IsCMField.complexConj E q)‖ = 1
    rw [IsCMField.complexEmbedding_complexConj, Complex.norm_conj, div_self]
    simp
  show |Real.log ‖((principalIdele₂ E (q / st q)).1.2 w : ℂ)‖| ≤ 0
  rw [this, Real.log_one, abs_zero]
theorem ex_split : ∃ v : Pl E, AutomorphyLiftingStatement.conjPlace E v ≠ v := by
  by_contra! all
  obtain ⟨δ, d0, d⟩ := UnitaryTraceComparison.CMClassFieldTheory.ex_delta (K := E)
  have ne : ∀ n : ℕ, (n : E) + δ ≠ 0 := fun n c => by
    have c' : star ((n : E) + δ) = 0 := by rw [c, star_zero]
    rw [star_add, d, star_natCast] at c'
    exact d0 (by linear_combination (1 / 2 : E) * c - (1 / 2 : E) * c')
  let q : ℕ → Eˣ := fun n => Units.mk0 _ (ne n)
  have stq : ∀ n, ((st (q n) : Eˣ) : E) = n - δ := fun n => by
    show star ((n : E) + δ) = _
    rw [star_add, d, star_natCast]; ring
  refine (Set.infinite_of_injective_forall_mem (f := fun n => q n / st (q n)) (fun a b e => ?_) fun n => mem_CC (q n) ?_) CC_fin
  · have e' := congrArg (Units.val) e
    simp only [Units.val_div_eq_div_val, stq] at e'
    have na : (a : E) - δ ≠ 0 := fun c => (st (q a)).ne_zero (by rw [stq, c])
    have nb : (b : E) - δ ≠ 0 := fun c => (st (q b)).ne_zero (by rw [stq, c])
    have e2 : ((a : E) + δ) * (b - δ) = ((b : E) + δ) * (a - δ) := by
      show ((q a : Eˣ) : E) * _ = ((q b : Eˣ) : E) * _
      rw [div_eq_div_iff na nb] at e'
      exact e'
    have e3 : ((a : E) - b) * δ = 0 := by linear_combination (-1 / 2 : E) * e2
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right d0)
  · refine AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun u => ?_
    have nz := ne0 (principalIdele₂ E (q n / st (q n))).2 u
    refine (norm_one_iff nz).2 ?_
    show Valued.v (algebraMap E (Fv E u) ((q n / st (q n) : Eˣ) : E)) = 1
    rw [WeilDeligneTheory.F.val_alg, Units.val_div_eq_div_val, map_div₀]
    show u.valuation E _ / u.valuation E (IsCMField.complexConj E (q n)) = 1
    rw [AutomorphyLiftingStatement.val_cPl, all u, div_self]
    simp
theorem norm_cL {w : Pl E} (h : AutomorphyLiftingStatement.conjPlace E w = w) (x : Fv E w) : ‖UnitaryLift.cL h x‖ = ‖x‖ := by
  by_cases x0 : x = 0
  · rw [x0, map_zero]
  have x1 : UnitaryLift.cL h x ≠ 0 := fun c => x0 ((map_eq_zero _).1 c)
  rw [nv x0, nv x1]
  congr 2
  exact DefiniteUnitaryGroup.valuation_localConj _ h x
theorem ev_cM {w u : Pl E} (h : AutomorphyLiftingStatement.conjPlace E w = u) (y : FiniteAdeles₄ E) : AutomorphicRepresentationsGL.ev u (cM E y) = UnitaryLift.cL h (AutomorphicRepresentationsGL.ev w y) :=
  DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h y
theorem eval_conj_localIdele_of_ne {w u : Pl E} (h : u ≠ AutomorphyLiftingStatement.conjPlace E w) (x : (Fv E w)ˣ) : AutomorphicRepresentationsGL.ev u (cM E (localIdeleEmbedding₂ w x).2.val) = 1 := by
  rw [ev_cM (AutomorphyLiftingStatement.cPl_cPl u), eval_localIdele_of_ne₅ (fun e => h (by rw [← e, AutomorphyLiftingStatement.cPl_cPl])), map_one]
def eU (u : Pl E) : (FiniteAdeles₄ E)ˣ →* (Fv E u)ˣ := Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom
theorem val_localUnitComponent (u : Pl E) (y : (FiniteAdeles₄ E)ˣ) : (eU u y : Fv E u) = AutomorphicRepresentationsGL.ev u y.val := rfl
theorem eval_divIdeleConj (u : Pl E) (x : IdeleGroup₃ E) : AutomorphicRepresentationsGL.ev u (fI E x).2.val = AutomorphicRepresentationsGL.ev u x.2.val / AutomorphicRepresentationsGL.ev u (cM E x.2.val) := by
  rw [← val_localUnitComponent, divIdeleConj_apply, Prod.snd_div, map_div, Units.val_div_eq_div_val, val_localUnitComponent, val_localUnitComponent]
  rfl
theorem ideleConj_localIdele (w : Pl E) (x : (Fv E w)ˣ) :
    cI E (localIdeleEmbedding₂ w x) = localIdeleEmbedding₂ (AutomorphyLiftingStatement.conjPlace E w) (Units.map (UnitaryLift.cL (rfl : AutomorphyLiftingStatement.conjPlace E w = AutomorphyLiftingStatement.conjPlace E w)).toMonoidHom x) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Units.ext (AutomorphicRepresentationsGL.ext_ev fun u => ?_))
  · exact map_one uC
  · show AutomorphicRepresentationsGL.ev u (cM E (localIdeleEmbedding₂ w x).2.val) = _
    by_cases e : u = AutomorphyLiftingStatement.conjPlace E w
    · subst e
      rw [ev_cM rfl, eval_localIdele_self₄, eval_localIdele_self₄]; rfl
    · rw [eval_conj_localIdele_of_ne e, eval_localIdele_of_ne₅ e]
theorem thetaCharacter_localIdele (w : Pl E) (x : (Fv E w)ˣ) :
    thH E (localIdeleEmbedding₂ w x) = Units.map (Int.castRingHom ℂ).toMonoidHom (prZ (localIdeleEmbedding₂ w x).2) := by
  rw [thetaCharacter_apply]
  have : ∏ i, sI ((localIdeleEmbedding₂ w x).1.2 i) = 1 := Finset.prod_eq_one fun i _ => map_one sI
  rw [this, one_mul]
theorem exists_mu (hU : UnitaryLift.Unr E) : ∃ μ : AutomorphicRepresentationsGL.Hecke E, IsSplittingCharacter μ := by
  obtain ⟨v₀, hv⟩ := ex_split (E := E)
  obtain ⟨ε, h1, h0⟩ := (((eventually_all_finite CC_fin (l := 𝓝[>] (0 : ℝ))
      (p := fun b ε => b ≠ 1 → ε < ‖toV v₀ b.val - 1‖)).2 fun b _ => by
    by_cases e : b = 1
    · simp [e]
    · refine ((gt_mem_nhds (norm_pos_iff.2 fun h => e (Units.ext ?_))).filter_mono nhdsWithin_le_nhds).mono
        fun _ h _ => h
      exact (toV v₀).injective ((sub_eq_zero.1 h).trans (map_one _).symm)).and self_mem_nhdsWithin).exists
  let U : Subgroup (IdeleGroup₃ E) := (Uf v₀ h0).comap (MonoidHom.snd ((RP E → ℝˣ) × (CP E → ℂˣ)) _)
  have Uo : IsOpen (U : Set (IdeleGroup₃ E)) := (AutomorphicRepresentationsGL.isOpen_Uf v₀ h0).preimage continuous_snd
  have key : ∀ q : Eˣ, fI E (principalIdele₂ E q) ∈ U → thH E (principalIdele₂ E q) = 1 := fun q hq => by
    have e : fI E (principalIdele₂ E q) = principalIdele₂ E (q / st q) := by rw [divIdeleConj_apply, ideleConj_principal₂, map_div]
    rw [e] at hq
    by_cases e1 : q / st q = 1
    · refine th_rat hU q ?_
      exact (congrArg Units.val (div_eq_one.1 e1)).symm
    · exact absurd (h1 _ (mem_CC q hq.1) e1) (not_lt.2 hq.2.le)
  obtain ⟨χ, hχ⟩ := AutomorphicRepresentationsGL.ext_hom (((fI E).comp (principalIdele₂ E)).coprod U.subtype)
    (((thH E).comp (principalIdele₂ E)).comp (MonoidHom.fst _ _)) (by
      rintro ⟨q, u⟩ hu
      have hu' : fI E (principalIdele₂ E q) * u.1 = 1 := hu
      have : fI E (principalIdele₂ E q) ∈ U := by rw [eq_inv_of_mul_eq_one_left hu']; exact inv_mem u.2
      exact key q this)
  let κ : IdeleGroup₃ E →* ℂˣ := sI.comp χ
  have κU : ∀ u ∈ U, κ u = 1 := fun u hu => by
    have := hχ (1, ⟨u, hu⟩)
    have e : χ u = 1 := by simpa using this
    show sI (χ u) = 1
    rw [e, map_one]
  have κr : ∀ q, κ (fI E (principalIdele₂ E q)) = (thH E (principalIdele₂ E q))⁻¹ := fun q => by
    have := hχ (q, 1)
    have e : χ (fI E (principalIdele₂ E q)) = thH E (principalIdele₂ E q) := by simpa using this
    show sI (χ _) = _
    rw [e]
    refine Units.ext ?_
    rw [val_normDivSelf, norm_thetaCharacter]
    simp
  have κc := cont_of_open κ U Uo κU
  let μ : AutomorphicRepresentationsGL.Hecke E := ⟨thH E * κ.comp (fI E), continuous_thetaCharacter.mul (κc.comp continuous_divIdeleConj), fun q => by
    show thH E _ * κ (fI E _) = 1
    rw [κr, mul_inv_cancel]⟩
  have μa : ∀ x, μ.χ x = thH E x * κ (fI E x) := fun _ => rfl
  have inU : ∀ (w : Pl E) (h : AutomorphyLiftingStatement.conjPlace E w = w) (x : (Fv E w)ˣ), fI E (localIdeleEmbedding₂ w x) ∈ U := fun w h x => by
    have vw : v₀ ≠ w := fun e => hv (by rw [e, h])
    have en : ∀ u, u ≠ w → AutomorphicRepresentationsGL.ev u (fI E (localIdeleEmbedding₂ w x)).2.val = 1 := fun u e => by
      rw [eval_divIdeleConj, eval_localIdele_of_ne₅ e, eval_conj_localIdele_of_ne (by rwa [h]), div_one]
    refine ⟨AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun u => ?_, ?_⟩
    · show ‖AutomorphicRepresentationsGL.ev u (fI E (localIdeleEmbedding₂ w x)).2.val‖ = 1
      by_cases e : u = w
      · subst e
        rw [eval_divIdeleConj, eval_localIdele_self₄, ev_cM h, eval_localIdele_self₄, norm_div, norm_cL, div_self (norm_ne_zero_iff.2 x.ne_zero)]
      · rw [en u e, norm_one]
    · show ‖AutomorphicRepresentationsGL.ev v₀ (fI E (localIdeleEmbedding₂ w x)).2.val - 1‖ < ε
      rw [en v₀ vw, sub_self, norm_zero]; exact h0
  refine ⟨μ, ⟨fun x => ?_, fun w h x => ?_, fun w h x m hx => ?_, fun i z => ?_⟩⟩
  · rw [μa, Units.val_mul, norm_mul, norm_thetaCharacter, one_mul]
    exact norm_normDivSelf _
  · have t1 : thH E (cI E (localIdeleEmbedding₂ w x)) = 1 := by
      rw [ideleConj_localIdele, thetaCharacter_localIdele, inertSign_localIdele_of_conj_ne (fun e => h (DefiniteUnitaryGroup.cPl_inj e)), map_one]
    have t2 : thH E (localIdeleEmbedding₂ w x) = 1 := by rw [thetaCharacter_localIdele, inertSign_localIdele_of_conj_ne h, map_one]
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply, μa, μa, ← ideleConj_localIdele, fI_cI_eq_inv, t1, t2, map_inv, one_mul, one_mul]
  · rw [AutomorphicRepresentationsGL.Hecke.loc_apply, μa, κU _ (inU w h x), mul_one, thetaCharacter_localIdele, inertSign_localIdele_of_conj_eq h, log_of_norm x.ne_zero hx]
    simp
  · have e1 : κ (fI E ((1, Pi.mulSingle i z), 1)) = 1 := κU _ (by
      show (fI E ((1, Pi.mulSingle i z), 1)).2 ∈ Uf v₀ h0
      rw [show (fI E ((1, Pi.mulSingle i z), 1)).2 = 1 by simp [divIdeleConj_apply, cI]]
      exact one_mem _)
    rw [μa, e1, mul_one, thetaCharacter_apply, show prZ (1 : (FiniteAdeles₄ E)ˣ) = 1 from map_one (prH E), map_one, mul_one,
      Finset.prod_eq_single i (fun j _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
    simp [val_normDivSelf]
end UnitaryTraceFormula.UnramifiedReciprocity
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero Polynomial
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnramifiedReciprocity
theorem card_sq {F : Type} [Field F] [Finite F] (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x) {a : F} (ha : σ a ≠ a) :
    ∃ q : ℕ, Nat.card F = q ^ 2 := by
  let F₀ := {x : F // σ x = x}
  have d0 : σ a - a ≠ 0 := sub_ne_zero.2 ha
  have d1 : a - σ a ≠ 0 := sub_ne_zero.2 ha.symm
  let f : F₀ × F₀ → F := fun p => p.1.1 + p.2.1 * a
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ e
      have e : u + v * a = u' + v' * a := e
      have e' := congrArg σ e
      simp only [map_add, map_mul, hu, hv, hu', hv'] at e'
      have : (v - v') * (σ a - a) = 0 := by linear_combination e' - e
      have vv : v = v' := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right d0)
      subst vv
      have uu : u = u' := by linear_combination e
      subst uu
      rfl
    · intro x
      have hv : σ ((σ x - x) / (σ a - a)) = (σ x - x) / (σ a - a) := by
        rw [map_div₀, map_sub, map_sub, hσ, hσ, ← neg_sub (σ x), ← neg_sub (σ a), neg_div_neg_eq]
      refine ⟨⟨⟨x - (σ x - x) / (σ a - a) * a, ?_⟩, ⟨_, hv⟩⟩, by simp [f]⟩
      rw [map_sub, map_mul, hv]
      field_simp
      ring
  refine ⟨Nat.card F₀, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, sq]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem localConj_localConj {w : Pl E} (h : AutomorphyLiftingStatement.conjPlace E w = w) (x : Fv E w) : UnitaryLift.cL h (UnitaryLift.cL h x) = x := DefiniteUnitaryGroup.localConj_localConj₂ _ h h x
theorem ex_q (hU : UnitaryLift.Unr E) (w : Pl E) (h : AutomorphyLiftingStatement.conjPlace E w = w) : ∃ q : ℕ, (q : ℝ) ^ 2 = SymplecticTransfer.qv w := by
  let _ := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) h
  have hv : ∀ x : Fv E w, Valued.v (star x) = Valued.v x := DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA E) h
  let _ := DefiniteUnitaryGroup.valuationSubringStarRing hv
  let O := (Valued.v : Valuation (Fv E w) ℤᵐ⁰).valuationSubring
  have : IsLocalHom (starRingEnd O) := ⟨fun x hx => star_star x ▸ hx.star⟩
  have hc : Nat.card (IsLocalRing.ResidueField O) = Ideal.absNorm w.asIdeal := AutomorphyLiftingStatement.card_res w
  have : Finite (IsLocalRing.ResidueField O) :=
    Nat.finite_of_card_ne_zero (hc.trans_ne (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))
  obtain ⟨b, hb⟩ := hU w h
  have b1 : Valued.v (algebraMap E (Fv E w) (b : E)) ≤ 1 := by
    rw [WeilDeligneTheory.F.val_alg]; exact w.valuation_le_one b
  have b2 : Valued.v (star (algebraMap E (Fv E w) (b : E)) - algebraMap E (Fv E w) (b : E)) = 1 := by
    rw [show star (algebraMap E (Fv E w) (b : E)) = algebraMap E (Fv E w) (star (b : E)) from DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h _,
      ← map_sub, WeilDeligneTheory.F.val_alg]
    exact hb
  obtain ⟨q, hq⟩ := card_sq (IsLocalRing.ResidueField.map (starRingEnd O))
    (fun x => by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      simp [IsLocalRing.ResidueField.map_residue])
    (a := IsLocalRing.residue O ⟨_, b1⟩) (by
      rw [IsLocalRing.ResidueField.map_residue, Ne, ← sub_eq_zero, ← map_sub, DefiniteUnitaryGroup.res_zero]
      exact b2.not_lt)
  refine ⟨q, ?_⟩
  have : SymplecticTransfer.qv w = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := rfl
  rw [this, ← hc, hq]; push_cast; rfl
theorem exists_norm_localConj_sub_eq_one (hU : UnitaryLift.Unr E) (w : Pl E) (h : AutomorphyLiftingStatement.conjPlace E w = w) : ∃ ω : Fv E w, ‖ω‖ ≤ 1 ∧ ‖UnitaryLift.cL h ω - ω‖ = 1 := by
  obtain ⟨b, hb⟩ := hU w h
  have e : UnitaryLift.cL h (algebraMap E (Fv E w) (b : E)) - algebraMap E (Fv E w) (b : E) = algebraMap E (Fv E w) (star (b : E) - b) := by
    rw [map_sub]; congr 1; exact DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h _
  refine ⟨algebraMap E (Fv E w) (b : E), WeilDeligneTheory.F.nle.2 (by rw [WeilDeligneTheory.F.val_alg]; exact w.valuation_le_one b), ?_⟩
  have nz : algebraMap E (Fv E w) (star (b : E) - b) ≠ 0 := fun c => by
    have := congrArg Valued.v c
    rw [WeilDeligneTheory.F.val_alg, hb, map_zero] at this
    exact one_ne_zero this
  rw [e]
  refine (norm_one_iff nz).2 ?_
  rw [WeilDeligneTheory.F.val_alg]
  exact hb
theorem ex_unif (hU : UnitaryLift.Unr E) (w : Pl E) (h : AutomorphyLiftingStatement.conjPlace E w = w) :
    ∃ ϖ : Fv E w, UnitaryLift.cL h ϖ = ϖ ∧ ‖ϖ‖ = (SymplecticTransfer.qv w)⁻¹ := by
  obtain ⟨b, hb⟩ := hU w h
  set σ := UnitaryLift.cL h with hσ
  let π := (SymplecticTransfer.unif w).val
  let ω := algebraMap E (Fv E w) (b : E)
  have p1 : ‖π‖ = (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.norm_unif w
  have p2 : ‖σ π‖ = (SymplecticTransfer.qv w)⁻¹ := (norm_cL h _).trans p1
  have o1 : ‖ω‖ ≤ 1 := by
    have : Valued.v ω ≤ 1 := by rw [WeilDeligneTheory.F.val_alg]; exact w.valuation_le_one b
    exact WeilDeligneTheory.F.nle.2 this
  have o2 : ‖σ ω‖ ≤ 1 := (norm_cL h _).trans_le o1
  have o3 : ‖σ ω - ω‖ = 1 := by
    have nz : σ ω - ω ≠ 0 := fun c => by
      have e : σ ω - ω = algebraMap E (Fv E w) (star (b : E) - b) := by
        rw [map_sub]; congr 1; exact DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h _
      rw [e] at c
      have := congrArg Valued.v c
      rw [WeilDeligneTheory.F.val_alg, hb, map_zero] at this
      exact one_ne_zero this
    refine (norm_one_iff nz).2 ?_
    rw [show σ ω - ω = algebraMap E (Fv E w) (star (b : E) - b) by
      rw [map_sub]; congr 1; exact DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h _, WeilDeligneTheory.F.val_alg]
    exact hb
  have q0 : 0 < (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.inv_residueCard_pos₂ w
  by_cases c1 : ‖π + σ π‖ = (SymplecticTransfer.qv w)⁻¹
  · exact ⟨_, by rw [map_add, localConj_localConj, add_comm], c1⟩
  by_cases c2 : ‖ω * π + σ ω * σ π‖ = (SymplecticTransfer.qv w)⁻¹
  · refine ⟨_, ?_, c2⟩
    rw [map_add, map_mul, map_mul, localConj_localConj, localConj_localConj, add_comm]
  exfalso
  have l1 : ‖π + σ π‖ < (SymplecticTransfer.qv w)⁻¹ := lt_of_le_of_ne
    ((IsUltrametricDist.norm_add_le_max _ _).trans (by rw [p1, p2, max_self])) c1
  have l2 : ‖ω * π + σ ω * σ π‖ < (SymplecticTransfer.qv w)⁻¹ := lt_of_le_of_ne
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by
      rw [norm_mul, p1]; exact mul_le_of_le_one_left q0.le o1) (by
      rw [norm_mul, p2]; exact mul_le_of_le_one_left q0.le o2))) c2
  have e : (σ ω - ω) * σ π = (ω * π + σ ω * σ π) - ω * (π + σ π) := by ring
  have : ‖(σ ω - ω) * σ π‖ < (SymplecticTransfer.qv w)⁻¹ := by
    rw [e]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt l2 ?_)
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) o1).trans_lt l1
  rw [norm_mul, o3, one_mul, p2] at this
  exact lt_irrefl _ this
theorem ms (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) :
    ((s.map fun a => X - C a).prod).reverse.map (starRingEnd ℂ) =
      C (conj ((s.map fun a => X - C a).prod.coeff 0)) * (s.map fun a => X - C a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [show reverse (1 : ℂ[X]) = 1 by rw [← C_1, reverse_C]]
  | cons a s ih =>
    have ha : ‖a‖ = 1 := h a (Multiset.mem_cons_self a s)
    have hs := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have e : (X - C a : ℂ[X]).reverse.map (starRingEnd ℂ) = C (conj ((X - C a : ℂ[X]).coeff 0)) * (X - C a) := by
      have r : (X - C a : ℂ[X]).reverse = 1 - C a * X := by
        rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
      have n : conj a * a = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
      have c0 : (X - C a : ℂ[X]).coeff 0 = -a := by simp
      rw [r, c0]
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X, map_neg]
      have n' : (C (conj a) * C a : ℂ[X]) = 1 := by rw [← C_mul, n, C_1]
      linear_combination -n'
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, Polynomial.map_mul, hs, e, mul_coeff_zero, map_mul, C_mul]
    ring
theorem cplx {R : ℂ[X]} (hm : R.Monic) (h : ∀ z, R.IsRoot z → ‖z‖ = 1) :
    R.reverse.map (starRingEnd ℂ) = C (conj (R.coeff 0)) * R := by
  have e := (IsAlgClosed.splits R).eq_prod_roots_of_monic hm
  rw [e]
  exact ms _ fun z hz => h z (isRoot_of_mem_roots hz)
theorem glob {N : ℕ} {P : E[X]} (hP : IsUnitCircleSeparable N P) :
    P.reverse.map (starRingEnd E) = C (star (P.coeff 0)) * P ∧ P.coeff 0 ≠ 0 := by
  obtain ⟨hm, -, -, hr⟩ := hP
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have c := cplx (hm.map φ) (hr φ)
  constructor
  · refine Polynomial.map_injective φ φ.injective ?_
    have ed : (P.map φ).natDegree = P.natDegree := natDegree_map φ
    have er : (P.map φ).reverse = P.reverse.map φ := by
      rw [reverse, reverse, ed, reflect_map]
    rw [er] at c
    have ee : φ.comp (starRingEnd E) = (starRingEnd ℂ).comp φ := RingHom.ext fun x => IsCMField.complexEmbedding_complexConj E φ x
    rw [Polynomial.map_map, ee, ← Polynomial.map_map, c, Polynomial.map_mul, map_C, coeff_map]
    congr 2
    exact (IsCMField.complexEmbedding_complexConj E φ _).symm
  · intro c0
    have z := hr φ 0 (by rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map, c0, map_zero])
    simp at z
end UnitaryTraceFormula.UnramifiedReciprocity
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Polynomial
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open UnramifiedReciprocity
theorem mu : SplittingCharacterExists₂ := fun E _ _ _ hU => UnramifiedReciprocity.exists_mu hU
theorem loci : InertPlaceStructure := by
  intro E _ _ _ hU w h
  obtain ⟨q, hq⟩ := ex_q hU w h
  obtain ⟨ϖ, hf, hn⟩ := ex_unif hU w h
  obtain ⟨ω, o1, o2⟩ := exists_norm_localConj_sub_eq_one hU w h
  obtain ⟨R, c, r1, r2, r3⟩ := SymplecticTransfer.exists_reps w
  have n0 : ϖ ≠ 0 := fun c => (SymplecticTransfer.inv_residueCard_pos₂ w).ne' (by rw [← hn, c, norm_zero])
  refine ⟨q, ϖ, ?_, hq, hn, fun N P hP => ?_, fun N g => ?_⟩
  · exact
      { ch := inferInstanceAs (CharZero (Fv E w))
        ultra := inferInstanceAs (IsUltrametricDist (Fv E w))
        proper := inferInstanceAs (ProperSpace (Fv E w))
        iso := fun x => norm_cL h x
        fix := hf
        ne := n0
        lt := hn.trans_lt (SymplecticTransfer.inv_residueCard_lt_one₂ w)
        disc := fun x hx => ((SymplecticTransfer.norm_lt_one_iff (show Fv E w from x)).1 hx).trans_eq hn.symm
        unr := ⟨ω, o1, (norm_sub_rev _ _).trans o2⟩
        card := ⟨R, by exact_mod_cast c.trans hq.symm, r1, r2, r3⟩ }
  · obtain ⟨g1, g2⟩ := glob hP
    refine ⟨hP.1.map _, by rw [coeff_map]; exact (_root_.map_ne_zero _).2 g2, ?_⟩
    have ed : (P.map (toInertCompletion w h)).natDegree = P.natDegree := natDegree_map _
    have er : (P.map (toInertCompletion w h)).reverse = P.reverse.map (toInertCompletion w h) := by
      rw [reverse, reverse, ed, reflect_map]
    have ee : (starRingEnd (InertCompletion w h)).comp (toInertCompletion w h) = (toInertCompletion w h).comp (starRingEnd E) :=
      RingHom.ext fun x => DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h x
    rw [er, Polynomial.map_map, ee, ← Polynomial.map_map, g1, Polynomial.map_mul, map_C, coeff_map]
    congr 2
    exact (DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h _).symm
  · refine Matrix.ext fun i j => ?_
    exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h (g.val j i)
end UnitaryTraceFormula
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP ev principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CMHeckeCharacter
open UnitaryTraceFormula.UnramifiedReciprocity
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem ex_c (S : Finset (Pl E)) : ∃ c : 𝓞 E, (c : E) ≠ 0 ∧ star (c : E) = -(c : E) ∧ ∀ w ∈ S, c ∈ w.asIdeal := by
  obtain ⟨δ, d0, d⟩ := UnitaryTraceComparison.CMClassFieldTheory.ex_delta (K := E)
  obtain ⟨y, y0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic δ)).exists_integral_multiple
  let A : ℕ := ∏ w ∈ S, Ideal.absNorm w.asIdeal
  have A0 : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot
  let b : 𝓞 E := ⟨y • δ, hy⟩
  have bv : ((b : 𝓞 E) : E) = (y : E) * δ := by
    show y • δ = _
    rw [zsmul_eq_mul]
  have y1 : (y : E) ≠ 0 := by exact_mod_cast y0
  have A1 : (A : E) ≠ 0 := by exact_mod_cast A0
  have cv : (((A : 𝓞 E) * b : 𝓞 E) : E) = (A : E) * ((y : E) * δ) := by
    rw [← bv]
    exact (map_mul (algebraMap (𝓞 E) E) _ _).trans (by rw [map_natCast])
  refine ⟨(A : 𝓞 E) * b, ?_, ?_, fun w hw => ?_⟩
  · rw [cv]
    exact mul_ne_zero A1 (mul_ne_zero y1 d0)
  · rw [cv, star_mul', star_mul', d, star_natCast, star_intCast]
    ring
  · refine w.asIdeal.mul_mem_right _ ?_
    have : (Ideal.absNorm w.asIdeal : ℕ) ∣ A := Finset.dvd_prod_of_mem _ hw
    obtain ⟨e, he⟩ := this
    rw [he, Nat.cast_mul]
    exact w.asIdeal.mul_mem_right _ (by exact_mod_cast Ideal.absNorm_mem w.asIdeal)
theorem val_q {w : Pl E} {c : 𝓞 E} (h : c ∈ w.asIdeal) (n : ℕ) : w.valuation E (1 + (n : E) * (c : E)) = 1 := by
  have : w.valuation E ((n : E) * (c : E)) < 1 := by
    have e : (n : E) * (c : E) = algebraMap (𝓞 E) E ((n : 𝓞 E) * c) := by simp
    rw [e]
    exact (w.valuation_lt_one_iff_mem _).2 (w.asIdeal.mul_mem_left _ h)
  exact Valuation.map_one_add_of_lt _ this
theorem q_ne {c : E} (c0 : star c = -c) (n : ℕ) : 1 + (n : E) * c ≠ 0 := fun e => by
  have e' : star (1 + (n : E) * c) = 0 := by rw [e, star_zero]
  rw [star_add, star_one, star_mul, star_natCast, c0] at e'
  have : (2 : E) = 0 := by linear_combination e + e'
  exact two_ne_zero this
theorem ex_split' (T : Finset (Pl E)) : ∃ v : Pl E, AutomorphyLiftingStatement.conjPlace E v ≠ v ∧ v ∉ T := by
  by_contra! all
  obtain ⟨c, c0, d, hc⟩ := ex_c (E := E) (T ∪ T.image (AutomorphyLiftingStatement.conjPlace E))
  let q : ℕ → Eˣ := fun n => Units.mk0 _ (q_ne d n)
  have stq : ∀ n, ((st (q n) : Eˣ) : E) = 1 - n * (c : E) := fun n => by
    show star (1 + (n : E) * (c : E)) = _
    rw [star_add, star_one, star_mul, star_natCast, d]; ring
  refine (Set.infinite_of_injective_forall_mem (f := fun n => q n / st (q n)) (fun a b e => ?_) fun n => mem_CC (q n) ?_) CC_fin
  · have e' := congrArg (Units.val) e
    simp only [Units.val_div_eq_div_val, stq] at e'
    have na : (1 : E) - a * (c : E) ≠ 0 := fun z => (st (q a)).ne_zero (by rw [stq, z])
    have nb : (1 : E) - b * (c : E) ≠ 0 := fun z => (st (q b)).ne_zero (by rw [stq, z])
    have e2 : (1 + (a : E) * (c : E)) * (1 - b * c) = (1 + (b : E) * c) * (1 - a * c) := by
      show ((q a : Eˣ) : E) * _ = ((q b : Eˣ) : E) * _
      rw [div_eq_div_iff na nb] at e'
      exact e'
    have e3 : ((a : E) - b) * (c : E) = 0 := by linear_combination (1 / 2 : E) * e2
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right c0)
  · refine AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun u => ?_
    have nz := ne0 (principalIdele₂ E (q n / st (q n))).2 u
    refine (norm_one_iff nz).2 ?_
    show Valued.v (algebraMap E (Fv E u) ((q n / st (q n) : Eˣ) : E)) = 1
    rw [WeilDeligneTheory.F.val_alg, Units.val_div_eq_div_val, map_div₀]
    show u.valuation E _ / u.valuation E (IsCMField.complexConj E (q n)) = 1
    rw [AutomorphyLiftingStatement.val_cPl]
    by_cases h : AutomorphyLiftingStatement.conjPlace E u = u
    · rw [h, div_self]
      simp
    · have m : u ∈ T := all u h
      have m1 : u ∈ T ∪ T.image (AutomorphyLiftingStatement.conjPlace E) := Finset.mem_union_left _ m
      have m2 : AutomorphyLiftingStatement.conjPlace E u ∈ T ∪ T.image (AutomorphyLiftingStatement.conjPlace E) := Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)
      show u.valuation E (1 + (n : E) * (c : E)) / (AutomorphyLiftingStatement.conjPlace E u).valuation E (1 + (n : E) * (c : E)) = 1
      rw [val_q (hc _ m1), val_q (hc _ m2), div_one]
end UnitaryTraceFormula.CMHeckeCharacter
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP ev principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CMHeckeCharacter
open UnitaryTraceFormula.UnramifiedReciprocity
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def DeepLevelSubgroup (v₀ : Pl E) {ε : ℝ} (h0 : 0 < ε) : Subgroup (IdeleGroup₃ E) := (Uf v₀ h0).comap (MonoidHom.snd ((RP E → ℝˣ) × (CP E → ℂˣ)) _)
theorem isOpen_deepLevelSubgroup (v₀ : Pl E) {ε : ℝ} (h0 : 0 < ε) : IsOpen (DeepLevelSubgroup v₀ h0 : Set (IdeleGroup₃ E)) := (AutomorphicRepresentationsGL.isOpen_Uf v₀ h0).preimage continuous_snd
theorem fI_jI_snd_mem_UO {w : Pl E} (x : (Fv E w)ˣ) (hx : ‖x.val‖ = 1) : (fI E (localIdeleEmbedding₂ w x)).2 ∈ IntegralFiniteAdeleUnits E := by
  refine AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun u => ?_
  rw [eval_divIdeleConj, norm_div]
  have n1 : ‖AutomorphicRepresentationsGL.ev u (localIdeleEmbedding₂ w x).2.val‖ = 1 := by
    by_cases e : u = w
    · subst e; rw [eval_localIdele_self₄, hx]
    · rw [eval_localIdele_of_ne₅ e, norm_one]
  have n2 : ‖AutomorphicRepresentationsGL.ev u (cM E (localIdeleEmbedding₂ w x).2.val)‖ = 1 := by
    by_cases e : u = AutomorphyLiftingStatement.conjPlace E w
    · subst e
      rw [ev_cM rfl, eval_localIdele_self₄]
      refine (norm_one_iff ((map_ne_zero _).2 x.ne_zero)).2 ?_
      rw [show Valued.v (UnitaryLift.cL (rfl : AutomorphyLiftingStatement.conjPlace E w = AutomorphyLiftingStatement.conjPlace E w) x.val) = Valued.v x.val from DefiniteUnitaryGroup.valuation_localConj _ rfl _]
      exact (norm_one_iff x.ne_zero).1 hx
    · rw [eval_conj_localIdele_of_ne e, norm_one]
  rw [n1, n2, div_one]
theorem fI_jI_mem_UU_of_norm_eq_one {v₀ w : Pl E} {ε : ℝ} (h0 : 0 < ε) (a : v₀ ≠ w) (b : v₀ ≠ AutomorphyLiftingStatement.conjPlace E w) (x : (Fv E w)ˣ) (hx : ‖x.val‖ = 1) :
    fI E (localIdeleEmbedding₂ w x) ∈ DeepLevelSubgroup v₀ h0 := by
  refine ⟨fI_jI_snd_mem_UO x hx, ?_⟩
  show ‖AutomorphicRepresentationsGL.ev v₀ (fI E (localIdeleEmbedding₂ w x)).2.val - 1‖ < ε
  rw [eval_divIdeleConj, eval_localIdele_of_ne₅ a, eval_conj_localIdele_of_ne b, div_one, sub_self, norm_zero]; exact h0
theorem fI_jI_mem_UU_of_cPl_eq_self {v₀ w : Pl E} {ε : ℝ} (h0 : 0 < ε) (hv : AutomorphyLiftingStatement.conjPlace E v₀ ≠ v₀) (h : AutomorphyLiftingStatement.conjPlace E w = w) (x : (Fv E w)ˣ) :
    fI E (localIdeleEmbedding₂ w x) ∈ DeepLevelSubgroup v₀ h0 := by
  have vw : v₀ ≠ w := fun e => hv (by rw [e, h])
  have en : ∀ u, u ≠ w → AutomorphicRepresentationsGL.ev u (fI E (localIdeleEmbedding₂ w x)).2.val = 1 := fun u e => by
    rw [eval_divIdeleConj, eval_localIdele_of_ne₅ e, eval_conj_localIdele_of_ne (by rwa [h]), div_one]
  refine ⟨AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun u => ?_, ?_⟩
  · show ‖AutomorphicRepresentationsGL.ev u (fI E (localIdeleEmbedding₂ w x)).2.val‖ = 1
    by_cases e : u = w
    · subst e
      rw [eval_divIdeleConj, eval_localIdele_self₄, ev_cM h, eval_localIdele_self₄, norm_div, norm_cL, div_self (norm_ne_zero_iff.2 x.ne_zero)]
    · rw [en u e, norm_one]
  · show ‖AutomorphicRepresentationsGL.ev v₀ (fI E (localIdeleEmbedding₂ w x)).2.val - 1‖ < ε
    rw [en v₀ vw, sub_self, norm_zero]; exact h0
theorem fI_mem_UU_of_snd_eq_one {x : IdeleGroup₃ E} (h : x.2 = 1) {v₀ : Pl E} {ε : ℝ} (h0 : 0 < ε) : fI E x ∈ DeepLevelSubgroup v₀ h0 := by
  show (fI E x).2 ∈ Uf v₀ h0
  rw [show (fI E x).2 = 1 by simp [divIdeleConj_apply, cI, h]]
  exact one_mem _
theorem sep {v₀ : Pl E} (hv : AutomorphyLiftingStatement.conjPlace E v₀ ≠ v₀) : ∃ (ε : ℝ) (h0 : 0 < ε) (x : (Fv E v₀)ˣ),
    (∀ q : Eˣ, fI E (principalIdele₂ E q) ∈ DeepLevelSubgroup v₀ h0 → st q = q) ∧
      fI E (localIdeleEmbedding₂ v₀ x) ∉ ((fI E).comp (principalIdele₂ E)).range ⊔ DeepLevelSubgroup v₀ h0 := by
  obtain ⟨c, c0, d, hc⟩ := ex_c (E := E) {v₀}
  let q : ℕ → Eˣ := fun n => Units.mk0 _ (q_ne d n)
  have qi : Function.Injective q := fun a b e => by
    have e' : (1 : E) + a * (c : E) = 1 + b * (c : E) := congrArg Units.val e
    have : ((a : E) - b) * (c : E) = 0 := by linear_combination e'
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right c0)
  obtain ⟨n, hn⟩ : ∃ n, q n ∉ {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E} := by
    by_contra! h
    exact Set.infinite_of_injective_forall_mem qi h CC_fin
  have b1 : ‖toV v₀ (q n).val‖ = 1 := (norm_one_iff ((map_ne_zero _).2 (q n).ne_zero)).2 (by
    show Valued.v (algebraMap E (Fv E v₀) (q n).val) = 1
    rw [WeilDeligneTheory.F.val_alg]; exact val_q (hc _ (Finset.mem_singleton_self _)) n)
  obtain ⟨ε, h1, h0⟩ := (((eventually_all_finite CC_fin (l := 𝓝[>] (0 : ℝ))
      (p := fun b ε => (b ≠ 1 → ε < ‖toV v₀ b.val - 1‖) ∧ ε < ‖toV v₀ (q n).val - toV v₀ b.val‖)).2 fun b hb => by
    refine Eventually.and ?_ ?_
    · by_cases e : b = 1
      · simp [e]
      · refine ((gt_mem_nhds (norm_pos_iff.2 fun h => e (Units.ext ?_))).filter_mono nhdsWithin_le_nhds).mono
          fun _ h _ => h
        exact (toV v₀).injective ((sub_eq_zero.1 h).trans (map_one _).symm)
    · have ne : q n ≠ b := fun e => hn (e ▸ hb)
      exact (gt_mem_nhds (norm_pos_iff.2 fun h => ne (Units.ext ((toV v₀).injective (sub_eq_zero.1 h))))).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
  refine ⟨ε, h0, Units.map (toV v₀).toMonoidHom (q n), fun p hp => ?_, fun hm => ?_⟩
  · have e : fI E (principalIdele₂ E p) = principalIdele₂ E (p / st p) := by rw [divIdeleConj_apply, ideleConj_principal₂, map_div]
    rw [e] at hp
    by_cases e1 : p / st p = 1
    · exact (div_eq_one.1 e1).symm
    · exact absurd ((h1 _ (mem_CC p hp.1)).1 e1) (not_lt.2 hp.2.le)
  · obtain ⟨a, ⟨p, rfl⟩, u, hu, e⟩ := Subgroup.mem_sup.1 hm
    have ea : (fI E).comp (principalIdele₂ E) p = principalIdele₂ E (p / st p) := by
      show fI E (principalIdele₂ E p) = _
      rw [divIdeleConj_apply, ideleConj_principal₂, map_div]
    rw [ea] at e
    have x1 := fI_jI_snd_mem_UO (Units.map (toV v₀).toMonoidHom (q n)) b1
    have r1 : (principalIdele₂ E (p / st p)).2 ∈ IntegralFiniteAdeleUnits E := by
      have : (principalIdele₂ E (p / st p)).2 = (fI E (localIdeleEmbedding₂ v₀ (Units.map (toV v₀).toMonoidHom (q n)))).2 * u.2⁻¹ := by rw [← e]; simp
      rw [this]
      exact mul_mem x1 (inv_mem hu.1)
    have e2 : toV v₀ (p / st p : Eˣ).val * AutomorphicRepresentationsGL.ev v₀ u.2.val = toV v₀ (q n).val := by
      have := congrArg (fun z : IdeleGroup₃ E => AutomorphicRepresentationsGL.ev v₀ z.2.val) e
      simp only [Prod.snd_mul, Units.val_mul, map_mul] at this
      rw [eval_divIdeleConj, eval_localIdele_self₄, eval_conj_localIdele_of_ne hv.symm, div_one] at this
      exact this
    have n1 : ‖toV v₀ (p / st p : Eˣ).val‖ = 1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.1 r1 v₀
    have : ‖toV v₀ (q n).val - toV v₀ (p / st p : Eˣ).val‖ < ε := by
      rw [← e2, show toV v₀ (p / st p : Eˣ).val * AutomorphicRepresentationsGL.ev v₀ u.2.val - toV v₀ (p / st p : Eˣ).val =
        toV v₀ (p / st p : Eˣ).val * (AutomorphicRepresentationsGL.ev v₀ u.2.val - 1) by ring, norm_mul, n1, one_mul]
      exact hu.2
    exact absurd (h1 _ (mem_CC p r1)).2 (not_lt.2 this.le)
theorem ex_kap {v₀ : Pl E} {ε : ℝ} {h0 : 0 < ε} (key : ∀ q : Eˣ, fI E (principalIdele₂ E q) ∈ DeepLevelSubgroup v₀ h0 → st q = q) (g : Eˣ →* ℂˣ)
    (hn : ∀ q, ‖(g q : ℂ)‖ = 1) (hg : ∀ q, st q = q → g q = 1) :
    ∃ κ : IdeleGroup₃ E →* ℂˣ, (∀ u ∈ DeepLevelSubgroup v₀ h0, κ u = 1) ∧ (∀ x, ‖(κ x : ℂ)‖ = 1) ∧ ∀ q, κ (fI E (principalIdele₂ E q)) = (g q)⁻¹ := by
  obtain ⟨χ, hχ⟩ := AutomorphicRepresentationsGL.ext_hom (((fI E).comp (principalIdele₂ E)).coprod (DeepLevelSubgroup v₀ h0).subtype) (g.comp (MonoidHom.fst _ _)) (by
      rintro ⟨q, u⟩ hu
      have hu' : fI E (principalIdele₂ E q) * u.1 = 1 := hu
      have : fI E (principalIdele₂ E q) ∈ DeepLevelSubgroup v₀ h0 := by rw [eq_inv_of_mul_eq_one_left hu']; exact inv_mem u.2
      exact hg q (key q this))
  refine ⟨sI.comp χ, fun u hu => ?_, fun x => norm_normDivSelf _, fun q => ?_⟩
  · have := hχ (1, ⟨u, hu⟩)
    have e : χ u = 1 := by simpa using this
    show sI (χ u) = 1
    rw [e, map_one]
  · have := hχ (q, 1)
    have e : χ (fI E (principalIdele₂ E q)) = g q := by simpa using this
    show sI (χ _) = _
    rw [e]
    refine Units.ext ?_
    rw [val_normDivSelf, hn]
    simp
theorem ex_ne {A : Type} [CommGroup A] (H : Subgroup A) {y : A} (hy : y ∉ H) :
    ∃ κ : A →* ℂˣ, (∀ u ∈ H, κ u = 1) ∧ (∀ x, ‖(κ x : ℂ)‖ = 1) ∧ κ y ≠ 1 := by
  set m := orderOf (QuotientGroup.mk y : A ⧸ H) with hm
  have m1 : m ≠ 1 := fun e => hy ((QuotientGroup.eq_one_iff y).1 (orderOf_eq_one_iff.1 e))
  obtain ⟨ζ, z1, z2, z3⟩ : ∃ ζ : ℂˣ, ζ ^ m = 1 ∧ ζ ≠ 1 ∧ ‖(ζ : ℂ)‖ = 1 := by
    by_cases m0 : m = 0
    · refine ⟨-1, by simp [m0], fun e => ?_, by simp⟩
      have := congrArg Units.val e
      norm_num at this
    · have p := Complex.isPrimitiveRoot_exp m m0
      refine ⟨Units.mk0 _ (Complex.exp_ne_zero _), Units.ext (by simpa using p.pow_eq_one), fun e => ?_,
        Complex.norm_eq_one_of_pow_eq_one p.pow_eq_one m0⟩
      exact p.ne_one (by omega) (congrArg Units.val e)
  obtain ⟨χ, hχ⟩ := AutomorphicRepresentationsGL.ext_hom ((zpowersHom A y).coprod H.subtype)
    ((zpowersHom ℂˣ ζ).comp (MonoidHom.fst (Multiplicative ℤ) H)) (by
      rintro ⟨n, u⟩ hu
      have hu' : y ^ (Multiplicative.toAdd n) * u.1 = 1 := by simpa [zpowersHom_apply] using hu
      have e : (QuotientGroup.mk y : A ⧸ H) ^ (Multiplicative.toAdd n) = 1 := by
        have := congrArg (QuotientGroup.mk : A → A ⧸ H) hu'
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u.1).2 u.2, mul_one] at this
        exact this
      obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.2 e
      show zpowersHom ℂˣ ζ n = 1
      rw [zpowersHom_apply, hk, zpow_mul, ← hm, zpow_natCast, z1, one_zpow])
  refine ⟨sI.comp χ, fun u hu => ?_, fun x => norm_normDivSelf _, fun e => ?_⟩
  · have := hχ (1, ⟨u, hu⟩)
    have e : χ u = 1 := by simpa using this
    show sI (χ u) = 1
    rw [e, map_one]
  · have := hχ (Multiplicative.ofAdd 1, 1)
    have e' : χ y = ζ := by simpa [zpowersHom_apply] using this
    have e2 : sI ζ = 1 := by rw [← e', ← MonoidHom.comp_apply]; exact e
    have e3 := congrArg Units.val e2
    rw [val_normDivSelf, z3] at e3
    exact z2 (Units.ext (by simpa using e3))
end UnitaryTraceFormula.CMHeckeCharacter
end
end
