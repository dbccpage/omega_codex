import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.AdelicUnitNorms
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryTorusNorm UnitaryBaseChange.Ct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedConjugacyHermitianForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {γ : (StandardMatrixAlgebra E (n + 1))ˣ} (T : CMFieldProductDecomposition (E := E) (N := n + 1) γ)
def Ok (d : SimpleTraceFormula.GF E (n + 1)) : Prop := ∀ w, cP w = w → cp w d ∈ Kw w (n + 1)
theorem e0_symm_star (x : SimpleTraceFormula.GF E (n + 1)) : (e0 E _).symm (star x) = star ((e0 E _).symm x) :=
  (e0 E _).injective (by rw [e0_star]; simp)
theorem e0_symm_gA (b : (StandardMatrixAlgebra E (n + 1))ˣ) : (e0 E _).symm (gA b) = rat b := (e0 E _).injective (by rw [e0_rat]; simp)
include T in
theorem ab (hr : IsRegularSemisimpleUnit (E := E) (n + 1) γ) {a b : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))} (ha : Commute a (rat γ)) (hb : Commute b (rat γ)) : Commute a b := by
  obtain ⟨s, rfl⟩ := T.Ju_surjective_of_regular (A0 E n) n.succ_pos hr ha
  obtain ⟨t, rfl⟩ := T.Ju_surjective_of_regular (A0 E n) n.succ_pos hr hb
  exact (Commute.all s t).map T.AdelicTorusUnitsHom
include T in
theorem uniq (hO : LocalOrbitalIntegralBasics) (hU : UnitaryLift.Unr E) (hr : IsRegularSemisimpleUnit (E := E) (n + 1) γ) (Y : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) {d d' : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))}
    (h : star d * (Y * rat γ * Y⁻¹) = d) (h' : star d' * (Y * rat γ * Y⁻¹) = d')
    (o : Ok (e0 E _ d)) (o' : Ok (e0 E _ d')) : ∃ k, d' = star k * d * k := by
  set D := star Y * d * Y
  set D' := star Y * d' * Y
  have g : Y⁻¹ * (Y * rat γ * Y⁻¹) * Y = rat γ := by group
  have f : star D * rat γ = D := g ▸ nrm_tw h
  have f' : star D' * rat γ = D' := g ▸ nrm_tw h'
  obtain ⟨t, ht⟩ := T.Ju_surjective_of_regular (A0 E n) n.succ_pos hr ((fx_of_star_mul_eq f).quo (fx_of_star_mul_eq f'))
  have c : UnitaryTorusNorm.componentwiseAdelicConjugation T.K t.val = t.val := by
    have e := T.j_star (congrArg Units.val (fx_of_star_mul_eq f)) t.val
    have e2 : D' = D * T.AdelicTorusUnitsHom t := by rw [ht]; group
    have e3 := f'
    rw [e2, star_mul, mul_assoc, f] at e3
    have e4 : star (T.AdelicTorusUnitsHom t) * D = D * T.AdelicTorusUnitsHom t := e3
    have : star (T.j t.val) * D.val = D.val * T.j t.val := by
      have := congrArg Units.val e4
      simpa only [Units.val_mul, Units.coe_star, T.val_Ju_eq_j] using this
    rw [e] at this
    exact T.j_inj (IsUnit.mul_left_cancel D.isUnit this)
  obtain ⟨k, rfl⟩ := tor_nrm T hO hU t c (e0 E _ Y)⁻¹ fun w hw => by
    have : (e0 E _ Y)⁻¹⁻¹ * e0 E _ (T.AdelicTorusUnitsHom t) * (e0 E _ Y)⁻¹ = (e0 E _ d)⁻¹ * e0 E _ d' := by
      rw [ht]; apply (e0 E _).symm.injective; simp [D, D']; group
    rw [this, map_mul, map_inv]
    exact mul_mem (inv_mem (o w hw)) (o' w hw)
  have e5 := T.Ju_star_of_torF (fx_of_star_mul_eq f) k
  rw [ht] at e5
  refine ⟨Y * T.AdelicTorusUnitsHom k * Y⁻¹, ?_⟩
  have : D' = star (T.AdelicTorusUnitsHom k) * D * T.AdelicTorusUnitsHom k := by rw [e5]; group
  calc d' = star Y⁻¹ * D' * Y⁻¹ := by simp only [D', star_inv]; group
    _ = _ := by rw [this]; simp only [D, star_mul, star_inv]; group
theorem norm_aeval_entry_le_one (w : Pl E) (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) (Fv E w))
    (h : ∀ i j, ‖γ i j‖ ≤ 1) (p : (Fv E w)[X]) (hp : ∀ n, ‖p.coeff n‖ ≤ 1) (i j) : ‖aeval γ p i j‖ ≤ 1 :=
  UnitaryTraceFormula.TwistedConjugacyHermitianForms.ent γ (fun x y => IsUltrametricDist.norm_add_le_max x y) h p hp i j
theorem admissible_of_integral_polynomial (hO : LocalOrbitalIntegralBasics) (γ' : FiniteAdelicUnitaryGroup₂ E (n + 1)) (hK : ∀ w, cP w = w → cp w γ'.1 ∈ Kw w (n + 1)) {d : SimpleTraceFormula.GF E (n + 1)}
    (h : ∀ w, cP w = w → ‖(cp w d).val.det‖ = 1 ∧ ∃ p : (Fv E w)[X], (∀ n, ‖p.coeff n‖ ≤ 1) ∧
      (cp w d).val = aeval (cp w γ'.1).val p) : Ok d := fun w hw => by
  obtain ⟨h1, p, hp, e⟩ := h w hw
  refine ((hO E w _).1 _).2 ⟨fun i j => ?_, h1⟩
  rw [e]; exact norm_aeval_entry_le_one w _ (((hO E w _).1 _).1 (hK w hw)).1 p hp i j
include T in
theorem rh_iff (hO : LocalOrbitalIntegralBasics) (hU : UnitaryLift.Unr E) (hr : IsRegularSemisimpleUnit (E := E) (n + 1) γ) (γ' : FiniteAdelicUnitaryGroup₂ E (n + 1))
    (hK : ∀ w, cP w = w → cp w γ'.1 ∈ Kw w (n + 1)) (y : SimpleTraceFormula.GF E (n + 1)) (hy : γ'.1 = y * gA γ * y⁻¹)
    (d : SimpleTraceFormula.GF E (n + 1)) (hd : twistedNorm₂ d = γ'.1 ∧ Commute d γ'.1 ∧ ∀ w, cP w = w → ‖(cp w d).val.det‖ = 1 ∧
      ∃ p : (Fv E w)[X], (∀ n, ‖p.coeff n‖ ≤ 1) ∧ (cp w d).val = aeval (cp w γ'.1).val p) (δ : (StandardMatrixAlgebra E (n + 1))ˣ) :
    RH (gA δ) γ' ↔ ∃ x : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)), star x * rat δ * x = (e0 E _).symm d := by
  have Yg : (e0 E _).symm γ'.1 = (e0 E _).symm y * rat γ * ((e0 E _).symm y)⁻¹ := by
    rw [hy, map_mul, map_mul, map_inv, e0_symm_gA]
  have tr : ∀ d', twistedNorm₂ d' = γ'.1 → star ((e0 E _).symm d') * ((e0 E _).symm y * rat γ * ((e0 E _).symm y)⁻¹) =
      (e0 E _).symm d' := fun d' e => by
    rw [← Yg, ← e0_symm_star, ← map_mul, (twistedNorm_eq_iff.1 e)]
  constructor
  · rintro ⟨x, d', e, h1, -, h3⟩
    obtain ⟨k, hk⟩ := uniq T hO hU hr _ (tr d' h1) (tr d hd.1) (by simpa using admissible_of_integral_polynomial hO γ' hK h3)
      (by simpa using admissible_of_integral_polynomial hO γ' hK hd.2.2)
    refine ⟨(e0 E _).symm x * k, ?_⟩
    rw [hk, ← e, map_mul, map_mul, e0_symm_star, e0_symm_gA, star_mul]; group
  · rintro ⟨x, hx⟩
    refine ⟨e0 E _ x, d, ?_, hd⟩
    apply (e0 E _).symm.injective
    rw [map_mul, map_mul, e0_symm_star, e0_symm_gA]; simpa using hx
end UnitaryTraceFormula.TwistedConjugacyHermitianForms
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryTorusNorm UnitaryBaseChange.Ct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedConjugacyHermitianForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem nrmT_twisted_conj₂ {R : Type} [Ring R] [StarRing R] (x δ : Rˣ) : twistedNorm₂ (star x * δ * x) = x⁻¹ * twistedNorm₂ δ * x := by
  simp only [twistedNorm₂, star_mul, star_star]; group
theorem re0 {γ : (StandardMatrixAlgebra E (n + 1))ˣ} {P : E[X]} (hP : γ.val.charpoly = P) (h : IsUnitCircleSeparable (n + 1) P) : RE (A0 E n) γ := by
  refine ⟨⟨by rw [mp_eq _ (hP ▸ h.2.2.1), hP]; exact h.2.2.1, by rw [mp_eq _ (hP ▸ h.2.2.1), hP]; exact h.2.1⟩, fun i z hz => ?_⟩
  refine h.2.2.2 (AutomorphicRepresentationsGL.coE i) z ?_
  have : (A0 E n).ψ i γ.val = γ.val.map (AutomorphicRepresentationsGL.coE i) := rfl
  rwa [this, Matrix.charpoly_map, hP] at hz
theorem re_conj {γ : (StandardMatrixAlgebra E (n + 1))ˣ} (h : RE (A0 E n) γ) (b : (StandardMatrixAlgebra E (n + 1))ˣ) : RE (A0 E n) (b⁻¹ * γ * b) := by
  refine ⟨by rw [UnitaryBaseChange.IsRegularSemisimpleUnit, mp_conj]; exact h.1, fun i z hz => h.2 i z ?_⟩
  rw [Units.val_mul, map_mul, charpoly_mul_comm, ← map_mul, Units.val_mul, Units.mul_inv_cancel_left] at hz
  exact hz
theorem charpoly_gA_unit (g : (StandardMatrixAlgebra E (n + 1))ˣ) : (gA g).val.charpoly = g.val.charpoly.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  rw [← Matrix.charpoly_map]; rfl
theorem rat_conj {γ δ : (StandardMatrixAlgebra E (n + 1))ˣ} (s : γ.val.charpoly.Separable) (x : UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))
    (h : rat δ = x * rat γ * x⁻¹) : ∃ b : (StandardMatrixAlgebra E (n + 1))ˣ, δ = b * γ * b⁻¹ := by
  have e : (gA δ).val.charpoly = (gA γ).val.charpoly := by
    rw [← e0_rat, ← e0_rat, h, map_mul, map_mul, map_inv]
    have := SimpleTraceFormula.AdelicGroupAwayFromS.charpoly_conj_gl_commRing (e0 E _ x)⁻¹ (e0 E _ (rat γ))
    simp only [inv_inv] at this
    exact this
  rw [charpoly_gA_unit, charpoly_gA_unit] at e
  exact exists_conj_of_charpoly_eq₂ n.succ_pos γ δ (Polynomial.map_injective _ (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective e).symm s
variable {γ : (StandardMatrixAlgebra E (n + 1))ˣ} (T : CMFieldProductDecomposition (E := E) (N := n + 1) γ)
include T in
theorem ab0 (hr : IsRegularSemisimpleUnit (E := E) (n + 1) γ) {a b : (StandardMatrixAlgebra E (n + 1))ˣ} (ha : Commute a γ) (hb : Commute b γ) : Commute a b := by
  obtain ⟨s, hs⟩ := centralizer_of_regular (A0 E n) T.ι T.inj T.hg n.succ_pos hr T.dim (b := a.val) ha.units_val
  obtain ⟨t, ht⟩ := centralizer_of_regular (A0 E n) T.ι T.inj T.hg n.succ_pos hr T.dim (b := b.val) hb.units_val
  exact Commute.units_of_val (by rw [← hs, ← ht]; exact (Commute.all s t).map T.ι)
include T in
theorem ex_e (hr : IsRegularSemisimpleUnit (E := E) (n + 1) γ) {h₀ : (StandardMatrixAlgebra E (n + 1))ˣ} (f0 : IsStarConjFixed γ h₀) :
    ∃ e : (StandardMatrixAlgebra E (n + 1))ˣ, Dm γ e ∧ Dm (rat (E := E) γ) (rat e) := by
  obtain ⟨t, ht⟩ := h90 γ.val
  let e := ht.unit
  have ev : e.val = t • 1 + star t • γ.val := ht.unit_spec
  have c : Commute e γ := Commute.units_of_val (by
    rw [ev]; exact ((Commute.one_left _).smul_left _).add_left ((Commute.refl _).smul_left _))
  have k : star e * h₀ * γ = h₀ * e := Units.ext (by
    have a : star γ.val * h₀.val * γ.val = h₀.val := congrArg Units.val f0
    simp only [Units.val_mul, Units.coe_star, ev, star_add, star_smul, star_one, star_star, add_mul, smul_mul_assoc,
      one_mul, mul_add, mul_smul_comm, mul_one, a]
    exact add_comm _ _)
  refine ⟨e, dm_of_hasAbelianCentralizer (fun a b => ab0 T hr) c f0 k, dm_of_hasAbelianCentralizer (fun _ _ => ab T hr) (c.map rat) f0.rat ?_⟩
  rw [← rat_star, ← map_mul, ← map_mul, k, map_mul]
end UnitaryTraceFormula.TwistedConjugacyHermitianForms
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField Polynomial Matrix UniqueFactorizationMonoid
open UnitaryBaseChange UnitaryBaseChange.UnitaryTorusNorm UnitaryBaseChange.Ct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedConjugacyHermitianForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem exTorC (hN : 0 < N) {γ : 𝔅ˣ} (hr : IsRegularSemisimpleUnit (E := E) N γ) (he : A.EllI γ) :
    ∃ T : CMFieldProductDecomposition (E := E) (N := N) γ, Fintype.card T.J = (normalizedFactors (minpoly E γ.val)).card := by
  obtain ⟨p, hp⟩ : ∃ p, p = minpoly E γ.val := ⟨_, rfl⟩
  have h0 : p ≠ 0 := hp ▸ mp_ne _
  have hs : p.Separable := hp ▸ hr.1
  have hroot : ∀ q : IrreducibleFactor p, aeval (AdjoinRoot.root q.1) (minpoly E γ.val) = 0 := fun q => by
    obtain ⟨c, hc⟩ := dvd_of_mem_normalizedFactors (Jp_mem_normalizedFactors p q)
    rw [← hp]
    refine (congrArg (aeval (AdjoinRoot.root q.1)) hc).trans ?_
    rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  choose c1 c2 c3 using fun q : IrreducibleFactor p => cm_adj q.1 fun φ => norm_root A hN he (hroot q) φ
  have : ∀ q, IsCMField (IrreducibleFactorField p q) := c1
  have : ∀ q, StarModule E (IrreducibleFactorField p q) := c2
  let ε := AlgEquiv.ofBijective (AdjoinRootToFactorFields p) (bijective_Gp_of_separable p h0 hs)
  have nd : (normalizedFactors p).Nodup := (squarefree_iff_nodup_normalizedFactors h0).1 hs.squarefree
  subst hp
  refine ⟨{ J := IrreducibleFactor _, K := IrreducibleFactorField _, ι := (i0 γ.val).comp ε.symm.toAlgHom, inj := (i0_inj _).comp ε.symm.injective
            g := ε (AdjoinRoot.root _), hg := ?_, gen := ?_, dim := ?_, sg := ?_ }, ?_⟩
  · change i0 γ.val (ε.symm (ε _)) = _
    rw [AlgEquiv.symm_apply_apply, i0_root]
  · have := AlgHom.map_adjoin ε.toAlgHom {AdjoinRoot.root (minpoly E γ.val)}
    rw [AdjoinRoot.adjoinRoot_eq_top, Algebra.map_top, (AlgHom.range_eq_top ε.toAlgHom).2 ε.surjective, Set.image_singleton] at this
    exact this.symm
  · exact ε.toLinearEquiv.finrank_eq.symm.trans ((AdjoinRoot.powerBasis h0).finrank.trans hr.2)
  · refine funext fun q => ?_
    have e : ε (AdjoinRoot.root (minpoly E γ.val)) q = AdjoinRoot.root q.1 := Gp_root_eq_root _ q
    rw [Pi.mul_apply, Pi.star_apply, e, Pi.one_apply]; exact c3 q
  · change Fintype.card (IrreducibleFactor _) = _
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup nd]
theorem two_card (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    2 * Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  have h2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  have h3 : InfinitePlace.nrRealPlaces K = 0 := nrRealPlaces_eq_zero_iff.2 inferInstance
  omega
theorem card_ext (K : Type) [Field K] [NumberField K] [IsCMField K] [Algebra E K] [FiniteDimensional E K] :
    Fintype.card (InfinitePlace K) = Module.finrank E K * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  have h1 := two_card K
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank E
  have h3 : InfinitePlace.nrRealPlaces E = 0 := nrRealPlaces_eq_zero_iff.2 inferInstance
  have h4 : InfinitePlace.nrComplexPlaces E = Fintype.card (AutomorphicRepresentationsGL.CP E) := by convert rfl
  have h5 := Module.finrank_mul_finrank ℚ E K
  have : 2 * Fintype.card (InfinitePlace K) = 2 * (Module.finrank E K * Fintype.card (AutomorphicRepresentationsGL.CP E)) := by
    rw [h1, ← h5]; rw [h3] at h2; rw [← h2, h4]; ring
  omega
theorem count {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ) : (∏ j, (2 : ℂ) ^ (Fintype.card (InfinitePlace (T.K j)) - 1)) =
    (2 : ℂ)⁻¹ ^ Fintype.card T.J * 2 ^ (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) := by
  have p : ∀ j, (2 : ℂ) ^ (Fintype.card (InfinitePlace (T.K j)) - 1) =
      2⁻¹ * 2 ^ (Module.finrank E (T.K j) * Fintype.card (AutomorphicRepresentationsGL.CP E)) := fun j => by
    rw [← card_ext]
    have : 0 < Fintype.card (InfinitePlace (T.K j)) := Fintype.card_pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt this
    rw [hk]; simp only [zero_add, Nat.add_sub_cancel, pow_succ]; field_simp
  rw [Finset.prod_congr rfl fun j _ => p j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, ← Module.finrank_pi_fintype, T.dim]
theorem ncard_sign_patterns {J : Type} [Fintype J] (X : J → Type) [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)] (m : J → ℕ) :
    {Q : ∀ j, Finset (X j) | ∀ j, Even ((Q j).card + m j)}.ncard = ∏ j, 2 ^ (Fintype.card (X j) - 1) := by
  have : {Q : ∀ j, Finset (X j) | ∀ j, Even ((Q j).card + m j)} =
      ↑(Fintype.piFinset fun j => Finset.univ.filter fun P : Finset (X j) => Even (P.card + m j)) := by
    ext Q; simp
  rw [this, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← ncard_finsets_even_card_add (X := X j) (m j), ← Set.ncard_coe_finset]
  congr 1; ext; simp
end UnitaryTraceFormula.TwistedConjugacyHermitianForms
end
end
