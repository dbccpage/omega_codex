import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UnramifiedQuadraticCharacters.CyclotomicField
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.Existence
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain PowerSeries WithZero ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA Filter Topology LocalCoefficients.Gal
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.LubinTateCrystallineCharacter
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}

theorem lt_char_at {p : O x} (h : T.Emb x j e) (hp : x.Unif (inO x p)) :
    ∃ (ψ : PadicHodge.Γ l → x.K) (f : ℕ) (w : (TT l)ˣ),
    (Ch (PadicHodge.localGaloisComap j x.k x.P) fun γ => e (ψ γ)) ∧
    (∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) ∧ x.q = l ^ f ∧
    fr f w.val = e (inO x p) • w.val ∧ ∀ g ∈ PadicHodge.localGaloisComap j x.k x.P, sg g w.val = e (ψ g) • w.val := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  obtain ⟨t, ht⟩ := ex_tow (e := e) hp
  have L := lr hp
  have T := tow ht
  have hz := T.lt (norm_io_lt_one_of_unif h.2.1 hp) (two_le x)
  obtain ⟨f, W, w1, w2, w3⟩ := per_O h hp T hz
  set H := PadicHodge.localGaloisComap j x.k x.P
  have fx : ∀ γ ∈ H, ∀ r, PadicHodge.σC γ (io e r) = io e r := fun γ => galois_fixes_integerEmbedding h
  have : ∀ γ, ∃ a c, Br p x.q a c ∧ (γ ∈ H → ∀ n, PadicHodge.σC γ (cC l (t n)) = E (norm_integerEmbedding_le_one h.2.1) (hz n) c) := fun γ => by
    by_cases m : γ ∈ H
    · obtain ⟨a, c, h1, h2⟩ := exists_lubinTateEndomorphism_tower_eq h.2.1 hp T hz (s := fun n => PadicHodge.σC γ (cC l (t n)))
        ⟨by simp [ht.1], by simpa using T.2.1, fun n => by
          have := congrArg (PadicHodge.σC γ) (T.2.2 n)
          rwa [map_add, map_mul, map_pow, fx γ m] at this⟩
      exact ⟨a, c, h1, fun _ => h2⟩
    · exact ⟨_, _, isLubinTateEndomorphism_one_X L.two, fun a => (m a).elim⟩
  choose a c hb act using this
  have one' : ∀ γ ∈ H, (∀ n, γ (t n) = t n) → a γ = 1 := fun γ m k => eq_of_dvd h.2.1 hp fun n =>
    (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb γ) (isLubinTateEndomorphism_one_X L.two)).1 (by
      rw [← act γ m, E_X]; exact (PadicHodge.σC_coe _ _).trans (congrArg (cC l) (k n)))
  have one : a 1 = 1 := one' 1 H.one_mem fun _ => rfl
  have mul : ∀ γ ∈ H, ∀ δ ∈ H, a (γ * δ) = a γ * a δ := fun γ h1 δ h2 => by
    obtain ⟨d, hd⟩ := L.ex (a δ * a γ)
    rw [mul_comm (a γ)]
    refine eq_of_dvd h.2.1 hp fun n => (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb _) hd).1 ?_
    rw [← act _ (mul_mem h1 h2), PadicHodge.σC_mul, act δ h2, E_map _ _ _ (PadicHodge.norm_σC γ) (fx γ h1),
      (hb δ).ev_mul (norm_integerEmbedding_le_one h.2.1) L (hb γ) hd]
    exact E_congr _ (act γ h1 n) _ _ _
  have mem : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → γ ∈ H := fun γ w h1 =>
    show PadicHodge.res j γ ∈ x.D from h1 ▸ (weil.le x).2 w.2
  have rc : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → inO x (a γ) = weilReciprocityMap x w :=
    fun γ w h1 h2 => lubinTateAction_eq_reciprocity hc h hp ht hz h1 h2 (hb γ) (act γ (mem γ w h1))
  refine ⟨fun γ => inO x (a γ), f, W, ⟨by simp [one], fun γ h1 δ h2 => by
      simp [mul γ h1 δ h2], fun γ m => Metric.tendsto_nhds.2 fun ε h0 => ?_⟩, rc, w1, w2,
      fun g m => w3 g m _ _ (hb g) (act g m)⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (norm_io_lt_one_of_unif h.2.1 hp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul γ⁻¹).tendsto' γ 1
    (inv_mul_cancel γ)).eventually (ev_fix (t n)))] with g h1 h2
  have := (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb g) (hb γ)).1 (by
    rw [← act g h1, ← act γ m]
    exact (PadicHodge.σC_coe _ _).trans ((congrArg (cC l) (γ.symm_apply_eq.1 h2)).trans (PadicHodge.σC_coe _ _).symm))
  rw [dist_eq_norm, ← map_sub, ← map_sub, ← norm_integerEmbedding_eq]
  exact (dvd_le h.2.1 this).trans_lt hn

theorem unif_prime (h : T.Emb x j e) (hu : ∀ a, ‖e a‖ < 1 → ‖e a‖ ≤ ‖(l : Ql l)‖) :
    x.Unif (inO x (l : O x)) := by
  obtain ⟨p₀, hp⟩ := ex_unif x
  have el : e (inO x (l : O x)) = (l : Ql l) := by rw [map_natCast, map_natCast]
  have nl : ‖e (inO x (l : O x))‖ < 1 := by rw [el]; exact PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃
  have nu : ¬IsUnit (l : O x) := fun u => nl.ne ((norm_integerEmbedding_eq _).symm.trans ((unit_of h.2.1).1 u))
  obtain ⟨r, hr⟩ := (dvd_iff_nu hp).2 nu
  have p0 : ‖e (inO x p₀)‖ < 1 := (norm_integerEmbedding_eq _).symm.trans_lt (norm_io_lt_one_of_unif h.2.1 hp)
  have p1 : (0 : ℝ) < ‖e (inO x p₀)‖ := norm_pos_iff.2 ((map_ne_zero e).2 (p_ne hp))
  have e1 : ‖(l : Ql l)‖ = ‖e (inO x p₀)‖ * ‖e (inO x r)‖ := by rw [← el, hr, map_mul, map_mul, norm_mul]
  have r1 : ‖e (inO x r)‖ = 1 := by
    have r2 : ‖e (inO x r)‖ ≤ 1 := (norm_integerEmbedding_eq r).symm.trans_le (norm_integerEmbedding_le_one h.2.1 r)
    have := hu _ p0
    rw [e1] at this
    exact le_antisymm r2 ((le_mul_iff_one_le_right p1).1 this)
  obtain ⟨u, rfl⟩ := (unit_of h.2.1).2 ((norm_integerEmbedding_eq r).trans r1)
  have vu : Valued.v (inO x (u : O x)) = 1 := by
    refine le_antisymm (valued_integerInclusion_le_one _) ?_
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (inO x (u : O x)) * Valued.v (inO x ((u⁻¹ : (O x)ˣ) : O x)) := by
          rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
      _ ≤ _ := mul_le_of_le_one_right' (valued_integerInclusion_le_one _)
  show Valued.v _ = _
  rw [hr, map_mul, map_mul, vu, mul_one]
  exact hp

open ArtinAllFieldsProofs.CrystallinePath in
theorem chi_exists (p : ℕ) [Fact p.Prime] : ∃ χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ, IsChi χ := by
  obtain ⟨x, j, e, h, eH⟩ := PeriodModule.OpenSubgroupDecompositionGroup.setup (H0 p) H0_open
  have mem : ∀ a, e a ∈ K0 p := fun a => mem_K0 fun g hg => (mem_decompositionSubgroup_iff_fixes h).1 (eH ▸ hg) a
  have hp := unif_prime h fun a ha => unram (mem a) ha
  obtain ⟨ψ, f, w, c, rc, hq, w1, w2⟩ := lt_char_at h hp
  have rd : PeriodModule.RDx (PadicHodge.localGaloisComap j x.k x.P) 2 := eH.symm ▸ isResidueDegree_unramifiedQuadratic_two
  obtain rfl : f = 2 := PeriodModule.PlaceOverPointData.f_eq h hq rd
  obtain ⟨E, -, hB⟩ := SemistableCompatibility.FiniteExtContainingConjugates.exists_big (H := PadicHodge.localGaloisComap j x.k x.P) (eH.symm ▸ H0_open)
  obtain ⟨A, -, cr, -, dbs⟩ := PeriodModule.WeightZeroCharacterProduct.crystalline_conjugate_weight_neg_one h c hB w w2 rc rd 1
  have ep : e (inO x (p : O x)) = (p : PadicHodge.Qp p) := by rw [map_natCast, map_natCast]
  have F := PeriodModule.CharacterFrobeniusScalar.frobeniusMatrix_chi_inv h c hB 1 w w2 (π := inO x (p : O x)) w1
  have F' := PeriodModule.CharacterGroupOperations.frobeniusMatrix_char_inv _ _ _ _ F
  rw [inv_inv, ep, map_natCast] at F'
  let η := PeriodModule.CrystallineCharacterPower.chi h c hB 1
  refine ⟨fun g => Units.map (PadicHodge.OE E).val.toRingHom (η g), ?_, fun γ => ?_, ?_, fun g hg => ?_⟩
  · rw [eH] at cr; exact cr
  · have hh := ((PhiModuleTheory.T.deRhamBasis_laws p).hb 1 _ γ _ (dbs γ)).has cr.1
    rw [eH] at hh
    have sk : Classicality.SameFixedFieldEmbedding (H0 p) γ 1 ↔ γ ∈ H0 p :=
      ⟨fun k => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => k a fun g hg => fix_K0 hg ha,
        fun hg a ha => fix_K0 hg (mem_K0 ha)⟩
    simp only [sk] at hh
    convert hh using 1
    all_goals rfl
  · rw [eH] at F'; exact F'
  · show ((η g : (PadicHodge.OE E)ˣ) : PadicHodge.OE E).1 ∈ K0 p
    rw [PeriodModule.CrystallineCharacterPower.chi_val h c hB 1 (eH.symm ▸ hg)]
    exact mem (ψ g)

end ArtinAllFieldsProofs.LubinTateCrystallineCharacter
