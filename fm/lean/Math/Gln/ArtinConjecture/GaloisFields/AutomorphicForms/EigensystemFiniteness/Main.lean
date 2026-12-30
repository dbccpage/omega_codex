import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.FixedVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.BoundedLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open CharactersWithLocalConditions (Fld)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.B3fin
variable {k : Fld} [NumberField k] [IsCMField k]

theorem v_unif {w : RamanujanSelberg.Pl k} {ϖ : (w.adicCompletion k)ˣ} (h : RamanujanSelberg.Unif w ϖ) (d : ℕ) :
    Valued.v (ϖ.val ^ d) = WithZero.exp (-(d : ℤ)) := by
  rw [map_pow, show Valued.v ϖ.val = WithZero.exp (-1 : ℤ) from h, ← WithZero.exp_nsmul]
  simp

theorem exists_fixed_vector_of_elliptic {w : RamanujanSelberg.Pl k} {e L : ℕ} {f : RamanujanSelberg.Form k} (h : ArtinGalois.FieldTowers.Elliptic e w f) (hL : e ≤ L) :
    ∃ ψ, ArtinGalois.FieldTowers.InSpan f.φ ψ ∧ ψ ≠ 0 ∧ ψ ∈ fixSub w L := by
  obtain ⟨he, ϖ, ψ₀, β, φ', hu, -, -, hs, h0, hh⟩ := h
  refine ⟨φ', hs, h0, fun g hg x => ?_⟩
  have lt : ∀ i j, Valued.v ((ϖ.val ^ (e - 1))⁻¹ * (g.val - 1) i j) < 1 := fun i j => by
    rw [map_mul, map_inv₀, v_unif hu, ← WithZero.exp_neg]
    refine (mul_le_mul_right (hg i j) _).trans_lt ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  let X : Matrix (Fin f.n) (Fin f.n) (w.adicCompletionIntegers k) := fun i j =>
    ⟨(ϖ.val ^ (e - 1))⁻¹ * (g.val - 1) i j, (lt i j).le⟩
  have hX : X.map (IsLocalRing.residue _) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2
    (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 (lt i j))
  have := hh X g (Matrix.ext fun i j => by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
    show g.val i j = _ + ϖ.val ^ (e - 1) • ((ϖ.val ^ (e - 1))⁻¹ * (g.val - 1) i j)
    rw [smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ ϖ.ne_zero), Matrix.sub_apply, add_sub_cancel]) x
  rw [this, hX, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one, one_mul]

theorem exists_fixed_vector_of_conductor_le {w : RamanujanSelberg.Pl k} {e₀ L : ℕ} {f : RamanujanSelberg.Form k} (h : ArtinGalois.FieldTowers.CondLe e₀ w f) (hL : e₀ ≤ L) :
    ∃ ψ, ArtinGalois.FieldTowers.InSpan f.φ ψ ∧ ψ ≠ 0 ∧ ψ ∈ fixSub w L := by
  obtain ⟨ϖ, φ', hu, hs, h0, hh⟩ := h
  refine ⟨φ', hs, h0, fun g hg x => hh g (mem_integral_of_congruent_one hg) (fun i j _ => ?_) x⟩
  rw [v_unif hu]
  refine le_trans ?_ ((hg i j).trans (WithZero.exp_le_exp.2 (by omega)))
  rw [Matrix.sub_apply]
  rcases eq_or_ne i j with rfl | hne
  · rw [if_pos rfl, Matrix.one_apply_eq]
  · rw [if_neg hne.symm, Matrix.one_apply_ne hne]

theorem exists_congruenceSubgroup_fixed_vector {n : ℕ} {P : AutomorphicRepresentationsGL.Cusp k (Fin n)} {w : RamanujanSelberg.Pl k} {L m : ℕ} (h : HasCongruenceFixedVector₂ (P.loc w) L) (hm : L + 1 ≤ m) :
    ∃ y, y ≠ 0 ∧ ∀ z ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m, (P.loc w).π z y = y := by
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨y, y0, fun z hz => hy z fun i j => ?_⟩
  have h2 := ((((UnitaryTraceFormula.os0 k w n).2.2.2.2.2.1 _).2.2.1 _).1 (AutomorphicCohomology.CongruenceLevelFixedVectors.congruenceSubgroup_antitone₂ w n hm hz)).2 i j
  by_cases y0 : (z.val - 1) i j = 0
  · rw [y0, map_zero]; exact zero_le
  obtain ⟨a, e⟩ : ∃ a, Valued.v ((z.val - 1) i j) = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v)).2 y0)).symm⟩
  rw [e, WithZero.exp_le_exp]
  rw [SymplecticTransfer.norm_of_val w e, inv_pow, ← zpow_natCast, ← zpow_neg, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w)] at h2
  push_cast at h2
  exact h2

theorem member_cusp (Tw : ArtinGalois.FieldTowers.Tower2 k) {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (h : Tw.Member e t f) :
    ∃ P : AutomorphicRepresentationsGL.Cusp k (Fin Tw.N), P.IsRegularAlgebraic ∧ (∀ τ, P.inf τ = (Tw.l τ).map fun m : ℤ => (m : ℂ)) ∧
      (∀ w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, (P.loc w.1).Sph ∧ AutomorphicTensorProduct.sat (P.loc w.1) = t w ∧ (t w).card = Tw.N) ∧
      ∀ w ∈ Tw.S, HasCongruenceFixedVector₂ (P.loc w) (max e Tw.e₀) := by
  obtain ⟨⟨hn, -, hSph, hr, -⟩, hl, ht, hd, hf⟩ := h
  suffices H : ∀ N, f.n = N → ∃ P : AutomorphicRepresentationsGL.Cusp k (Fin N), P.IsRegularAlgebraic ∧
      (∀ τ, P.inf τ = (Tw.l τ).map fun m : ℤ => (m : ℂ)) ∧
      (∀ w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, (P.loc w.1).Sph ∧ AutomorphicTensorProduct.sat (P.loc w.1) = t w ∧ (t w).card = N) ∧
      ∀ w ∈ Tw.S, HasCongruenceFixedVector₂ (P.loc w) (max e Tw.e₀) from H Tw.N hn
  rintro N rfl
  obtain ⟨⟨⟨n, P⟩, hpos, hu⟩, hn, hs, hi, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  dsimp only at hn
  subst hn
  choose l h1 h2 h3 using hr
  choose a ha hla using fun τ => UnitaryTraceFormula.WeakGaloisSubfieldModel.wt_of (l τ) (RamanujanSelberg.ParameterCardinality.inf_card (h1 τ)) (h2 τ) (h3 τ)
  refine ⟨P, ⟨a, fun τ => ⟨ha τ, (hi τ (l τ) (h1 τ)).trans (hla τ)⟩⟩, fun τ => hi τ _ (hl τ),
    fun w => ⟨(hs w.1 _ (ht w)).1, (hs w.1 _ (ht w)).2, (ht w).1⟩, fun w hw => ?_⟩
  obtain ⟨ψ, p1, p2, p3⟩ : ∃ ψ, ArtinGalois.FieldTowers.InSpan f.φ ψ ∧ ψ ≠ 0 ∧ ψ ∈ fixSub w (max e Tw.e₀) := by
    rcases Finset.mem_union.1 hw with hw | hw
    · exact exists_fixed_vector_of_elliptic (hd w hw) (le_max_left _ _)
    · exact exists_fixed_vector_of_conductor_le (hf w hw).1 (le_max_right _ _)
  exact local_fixed_vector_of_mem_span f hSph P (fun v a h => (hs v a h).2) p1 p2 w _ p3

theorem placesOver_finite₅ {p : ℕ} (hp : p.Prime) : (UnitaryTraceFormula.ovP k p).Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 k)}) (by simpa using hp.ne_zero)).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

theorem not_mem_placesOver_two_and_three (w : RamanujanSelberg.Pl k) (h2 : w ∈ UnitaryTraceFormula.ovP k 2) (h3 : w ∈ UnitaryTraceFormula.ovP k 3) : False := by
  refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e : (1 : 𝓞 k) = ((3 : ℕ) : 𝓞 k) - ((2 : ℕ) : 𝓞 k) := by push_cast; norm_num
  rw [e]; exact sub_mem h3 h2

theorem floor_fin (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) : (Tw.Floor e).Finite := by
  rcases (Tw.Floor e).eq_empty_or_nonempty with h | ⟨t₀, f₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  obtain ⟨P₀, ⟨a, ha⟩, hl₀, -, -⟩ := member_cusp Tw h₀
  have hN : 0 < Tw.N := Tw.prime.pos
  let L := max e Tw.e₀
  let S : ℕ → Finset (RamanujanSelberg.Pl k) := fun p => Tw.S ∪ (if hp : p.Prime then (placesOver_finite₅ (k := k) hp).toFinset else ∅)
  let m : RamanujanSelberg.Pl k → ℕ := fun _ => max (L + 1) (2 * Module.finrank ℚ k)
  have hsub : ∀ p w, w ∉ S p → w ∉ Tw.S := fun p w h h' => h (Finset.mem_union_left _ h')
  let Φ : ∀ p, Tw.Dat → (HeckeOperatorIndex₅ Tw.N (S p) → ℂ) := fun p t x =>
    UnitaryTraceFormula.ev x.1.1 Tw.N x.2 (t ⟨x.1.1, hsub p _ x.1.2⟩)
  have fin : ∀ p, p.Prime → (Φ p '' Tw.Floor e).Finite := fun p hp => by
    refine (cusp_fin hp hN (S p) m (fun w hw => ?_) (fun w _ => le_max_right _ _) a).subset ?_
    · simp only [S, dif_pos hp, Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact Or.inr hw
    rintro _ ⟨t, ⟨f, hf⟩, rfl⟩
    obtain ⟨P, -, hl, hs, hfx⟩ := member_cusp Tw hf
    refine ⟨P, fun τ => ⟨(ha τ).1, ((hl τ).trans (hl₀ τ).symm).trans (ha τ).2⟩, fun w hw => (hs ⟨w, hsub p w hw⟩).1,
      fun w hw => ?_, funext fun x => ?_⟩
    · by_cases h : w ∈ Tw.S
      · exact exists_congruenceSubgroup_fixed_vector (hfx w h) (le_max_left _ _)
      · obtain ⟨y, y0, hy⟩ := (hs ⟨w, h⟩).1
        exact ⟨y, y0, fun z hz => hy z (UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 0 (AutomorphicCohomology.CongruenceLevelFixedVectors.congruenceSubgroup_antitone₂ w _ (Nat.zero_le _) hz))⟩
    · show _ = UnitaryTraceFormula.ev x.1.1 Tw.N x.2 (AutomorphicTensorProduct.sat (P.loc x.1.1))
      rw [(hs ⟨x.1.1, hsub p _ x.1.2⟩).2.1]
  refine Set.Finite.of_finite_image (f := fun t => (Φ 2 t, Φ 3 t))
    (((fin 2 Nat.prime_two).prod (fin 3 Nat.prime_three)).subset ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, t, ht, rfl⟩
  rintro t ⟨f, hf⟩ t' ⟨f', hf'⟩ he
  obtain ⟨P, -, -, hs, -⟩ := member_cusp Tw hf
  obtain ⟨P', -, -, hs', -⟩ := member_cusp Tw hf'
  obtain ⟨he2, he3⟩ := Prod.mk.injEq .. ▸ he
  funext w
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_esymm (hs w).2.2 (hs' w).2.2 fun i hi => ?_
  have key : ∀ p, w.1 ∉ S p → Φ p t = Φ p t' → (t w).esymm i = (t' w).esymm i := fun p hp h => by
    have h1 := congrFun h (⟨w.1, hp⟩, ⟨i, Nat.lt_succ_of_le hi⟩)
    simp only [Φ, ArtinGaloisProofs.l1c.ev_eq] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (SymplecticTransfer.residueCard_pos₃ w.1)).ne')) h1
  by_cases h : w.1 ∈ UnitaryTraceFormula.ovP k 2
  · refine key 3 ?_ he3
    simp only [S, dif_pos Nat.prime_three, Finset.mem_union, Set.Finite.mem_toFinset, not_or]
    exact ⟨w.2, fun h' => not_mem_placesOver_two_and_three w.1 h h'⟩
  · refine key 2 ?_ he2
    simp only [S, dif_pos Nat.prime_two, Finset.mem_union, Set.Finite.mem_toFinset, not_or]
    exact ⟨w.2, h⟩

end ArtinGaloisProofs.B3fin

theorem ArtinGalois.AutomorphyLiftingGlobalData.floorFin_holds : ArtinGalois.AutomorphyLiftingGlobalData.FloorFin := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.FloorFin
  intro k _ _ Tw e
  exact ArtinGaloisProofs.B3fin.floor_fin Tw e
