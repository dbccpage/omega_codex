import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EigenformGL2

open NumberField Filter RamanujanSelberg Matrix Matrix.GeneralLinearGroup MeasureTheory
open RankTwoForms.Statement (diagonalGL InCompletion)
open GeneralLinearForms.Main.Top GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Examples₂ GeneralLinearForms.RankinSelbergDefinitions
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Sato2
variable {K : Type} [Field K] [NumberField K]

theorem api (K : Type) [Field K] [NumberField K] : Local.LocalRootRules K := Local.s_lr K (Descent.unr K)
theorem sat (π : CuspidalRep K) : ∀ᶠ v in cofinite, Sat v π.form.φ (π.roots v) := (Form.eigen π).mono fun v h => by
  have := s_Ra_adelesLocallyCompact K
  have s := LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat (g := π.form) h
  rw [(Factor.core (s_form K)).roots, ((api K).sat _ _ (EpsilonFactors₂.Loc.has (Form.eigen π))).2 v (LanglandsGroupStatements.FunctorialLifts₂.sat π.form v) ⟨fun _ => _, fun _ => s, by simp⟩]
  exact s

theorem cuspidal {φ : G K 2 → ℂ} (h : IsCuspForm φ) [MeasurableSpace (AdeleClassK K)] [BorelSpace (AdeleClassK K)] (ν : Measure (AdeleClassK K)) [ν.IsAddHaarMeasure] (g) :
    ∫ x, φ (upperRightHom x.out * g) ∂ν = 0 := by
  have := s_Ra_adelesLocallyCompact K
  have : CompactSpace (AdeleClassK K) := compact_cls
  let μ : Measure (Fin 2 → Fin 2 → AdeleClassK K) := Measure.addHaar
  let p : (Fin 2 → Fin 2 → AdeleClassK K) →+ AdeleClassK K := ⟨⟨fun x => x 0 1, rfl⟩, fun _ _ => rfl⟩
  have cp : Continuous p := by show Continuous fun x : Fin 2 → Fin 2 → AdeleClassK K => x 0 1; fun_prop
  have := Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ p cp fun y => ⟨fun _ _ => y, rfl⟩
  have cu : Continuous fun x : Ad K => upperRightHom x := by
    refine Units.continuous_iff.2 ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
    · fin_cases a <;> fin_cases b <;> simp <;> fun_prop
    · show Continuous fun x : Ad K => !![1, -x; 0, 1] a b
      fin_cases a <;> fin_cases b <;> simp <;> fun_prop
  have c : Continuous fun x : AdeleClassK K => φ (upperRightHom x.out * g) := by
    refine QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 ((h.cont.comp (cu.mul_const g)).congr fun x => ?_)
    obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 K) K) x
    have m : GeneralLinearGroup.map (algebraMap K (Ad K)) (upperRightHom a) = upperRightHom (algebraMap K (Ad K) a) := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      fin_cases a <;> fin_cases b <;> simp
    show φ (upperRightHom x * g) = φ (upperRightHom (x : AdeleClassK K).out * g)
    rw [e, add_comm, AddChar.map_add_eq_mul, mul_assoc, ← h.inv (upperRightHom a), m]
  have z := (isCuspK_of_isCuspForm h).cusp μ 1 one_pos one_lt_two g
  simp only [RankTwoSatakeParameters.uni_eq] at z
  rw [Measure.isAddInvariant_eq_smul_of_compactSpace ν (μ.map p), integral_smul_nnreal_measure, integral_map cp.measurable.aemeasurable c.aestronglyMeasurable]
  exact smul_eq_zero_of_right _ z

theorem eigenform {φ : G K 2 → ℂ} {a : Pl K → Multiset ℂ} (h : IsCuspForm φ) (l : FiniteLevel φ) (s : ∀ᶠ v in cofinite, Sat v φ (a v)) :
    ∃ f : RankTwoForms.Statement.Eigenform K, f.φ = φ ∧ FiniteCoverTheory.Statement.satake f =ᶠ[cofinite] a := by
  have B := adelic_analysis_basis_statement K
  obtain ⟨M, md, lv⟩ := (Form.level φ).1 l
  obtain ⟨N, N0, hN⟩ := B.den (M⁻¹).val
  obtain ⟨η, ch, ce, -⟩ := (adelic_analysis_character_statement K).1 ⟨2, two_pos, φ, h⟩
  let χ : (Ad K)ˣ →* Circle :=
    { toFun := fun z => ⟨η z, by simpa [Submonoid.unitSphere] using ch.abs z⟩
      map_one' := Circle.ext (map_one η)
      map_mul' := fun x y => Circle.ext (map_mul η x y) }
  let S := (eventually_cofinite.1 s).toFinset
  have : ∀ v, ∃ x y, Sat v φ (a v) → a v = {x, y} := fun v => by
    by_cases k : Sat v φ (a v)
    · obtain ⟨x, y, e⟩ := Multiset.card_eq_two.1 k.1
      exact ⟨x, y, fun _ => e⟩
    · exact ⟨0, 0, fun k' => absurd k' k⟩
  choose x y e using this
  have st (v : Pl K) (hv : ¬v.asIdeal ∣ Ideal.span {(N : 𝓞 K)} * ∏ w ∈ S, w.asIdeal) := (s_cos K v φ (x v) (y v)).1 (by
    have : Sat v φ (a v) := by_contra fun k => hv ((Finset.dvd_prod_of_mem _ (by simpa [S] using k)).mul_left _)
    exact e v this ▸ this)
  have sm {z : Ad K} (k : InCompletion (Ideal.span {(N : 𝓞 K)} * ∏ w ∈ S, w.asIdeal) z) (v) : ‖pv v z‖ ≤ ‖pv v M.val‖ := by
    obtain ⟨c, m, k⟩ := k.2 v
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 (Ideal.le_of_dvd (dvd_mul_right _ _) m)
    have u := hN v
    have i : pv v (M⁻¹).val * pv v M.val = 1 := by rw [← map_mul, M.inv_mul, map_one]
    have : ‖pv v z‖ ≤ ‖(N : v.adicCompletion K)‖ := ((B.nrm v _).2.2 _).1.2 (k.trans (by
      rw [map_mul, ← map_natCast (algebraMap K (v.adicCompletion K)), show Valued.v (algebraMap K (v.adicCompletion K) N) = _ from v.valuedAdicCompletion_eq_valuation' (N : K), ← map_natCast (algebraMap (𝓞 K) K),
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact mul_le_of_le_one_left' (v.intValuation_le_one d)))
    refine this.trans ?_
    rw [map_mul, map_natCast] at u
    rw [← mul_one (N : v.adicCompletion K), ← i, ← mul_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) u
  have le {k : G K 2} (v a b) (i : ‖pv v ((k.val - 1) a b)‖ ≤ ‖pv v M.val‖) : ‖(gv v k).val a b‖ ≤ 1 ∧ ‖((gv v k).val - 1) a b‖ ≤ ‖pv v M.val‖ := by
    have : ((gv v k).val - 1) a b = pv v ((k.val - 1) a b) := by
      show _ = (pv v).mapMatrix (k.val - 1) a b
      rw [map_sub, map_one]; rfl
    refine ⟨?_, this ▸ i⟩
    rw [← sub_add_cancel (gv v k).val 1, Matrix.add_apply, this]
    refine ((B.nrm v _).2.2 _).2.trans (max_le (i.trans (md.2.1 v)) ?_)
    rw [one_apply]; split_ifs <;> simp
  refine ⟨⟨φ, h.ne, h.cont, h.bdd, h.inv, ⟨χ, ch.cont.subtype_mk _⟩, fun z g => by rw [← RankTwoSatakeParameters.dia_two_eq_diagonalGL]; exact ce z g, _,
    mul_ne_zero (by simpa using N0) (Finset.prod_ne_zero_iff.2 fun w _ => w.ne_bot), fun g k i => lv k g ⟨(Form.norm_archComponent_sub_one_iff k).2 fun a b => (i a b).1.1, fun _ n => absurd trivial n, fun v =>
      ⟨((adelicAnalysis_aux_three_holds K 2).ko v _).2 fun a b => ⟨(le v a b (sm (i a b).1 v)).1, (le v a b (sm (i a b).2 v)).1⟩, fun a b => (le v a b (sm (i a b).1 v)).2⟩⟩,
    fun μ _ g => cuspidal h μ g, x, y, fun v ϖ hv hϖ g => ?_, fun v ϖ hv hϖ => ?_⟩, rfl, s.mono fun v k => (e v k).symm⟩
  · have := ((st v hv).2 ϖ hϖ g).1
    rw [RankTwoSatakeParameters.heckeOperatorU_eq_finsum, opV] at this
    simp only [EigenformCuspidality.jFin_eq, map_mul, Automorphic.localGL_upper, Automorphic.localGL_diagonal, map_one, ← mul_assoc] at this
    exact this
  · obtain ⟨g, ne⟩ := Function.ne_iff.1 h.ne
    have := ((st v hv).2 ϖ hϖ g).2
    have c (z : (Ad K)ˣ) : g * diagonalGL z z = diagonalGL z z * g := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      fin_cases a <;> fin_cases b <;> simp [diagonalGL, mul_apply, mul_comm]
    rw [RankTwoSatakeParameters.dia_two_eq_diagonalGL, EigenformCuspidality.jFin_eq, Automorphic.localGL_diagonal] at this
    refine mul_right_cancel₀ ne (this.symm.trans ((congrArg _ (c _)).trans ?_))
    rw [← RankTwoSatakeParameters.dia_two_eq_diagonalGL]; exact ce _ g

theorem one (π : CuspidalRep K) (h : π.n = 2) : ∃ f : RankTwoForms.Statement.Eigenform K, FiniteCoverTheory.Statement.satake f =ᶠ[cofinite] π.roots := by
  have s := sat π
  have l := (Level.mem (s_form K) π).2.2
  have c := π.form.cusp
  obtain ⟨n, _, _, _, _⟩ := π
  obtain rfl : n = 2 := h
  exact (eigenform c l s).imp fun _ => And.right

end GeneralLinearForms.MainStatements₂.Sato2
