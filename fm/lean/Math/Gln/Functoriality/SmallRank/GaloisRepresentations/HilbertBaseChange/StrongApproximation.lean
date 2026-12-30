import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.CMEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.SkolemNoether
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory.F WeilDeligneTheory.A
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup FiniteAdelicGL2)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
variable {d : CMQuaternionData}
theorem fix_F (x : d.K) (hx : star x = x) : ∃ a : d.F, algebraMap d.F d.K a = x := by
  by_contra hn
  push Not at hn
  have li : LinearIndependent d.F ![(1 : d.K), x] := by
    refine LinearIndependent.pair_iff.2 fun s t e => ?_
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at e
    by_cases ht : t = 0
    · subst ht
      simp only [map_zero, zero_mul, add_zero, map_eq_zero] at e
      exact ⟨e, rfl⟩
    · have hti : algebraMap d.F d.K t ≠ 0 := (_root_.map_ne_zero _).2 ht
      refine absurd ?_ (hn (-(s / t)))
      rw [map_neg, map_div₀, neg_div', eq_comm, eq_div_iff hti]
      linear_combination e
  have sp := li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact d.two.symm)
  refine IsCMField.complexConj_ne_one d.K (AlgEquiv.ext fun y => ?_)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun d.F).1 (sp ▸ Submodule.mem_top : y ∈ _)
  rw [← hc]
  change star _ = _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, star_add,
    star_mul', QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, hx, star_one]
  rfl
theorem over_two {v : Pl d.F} {u w : Pl d.K} (hw : PlaceLiesOverAlong₂ (algebraMap d.F d.K) v w)
    (hu : PlaceLiesOverAlong₂ (algebraMap d.F d.K) v u) : u = w ∨ u = conjPlace d.K w := by
  let σ := IsCMField.ringOfIntegersComplexConj d.K
  have key : (w.asIdeal : Set (𝓞 d.K)) ⊆ (u.asIdeal : Set (𝓞 d.K)) ∪ ((conjPlace d.K u).asIdeal : Set (𝓞 d.K)) := fun x hx => by
    obtain ⟨a, ha⟩ := fix_F ((x : d.K) * star (x : d.K)) (by simp [mul_comm])
    have ia : IsIntegral ℤ a := (isIntegral_algHom_iff (algebraMap d.F d.K).toIntAlgHom
      (algebraMap d.F d.K).injective).1 (by
        change IsIntegral ℤ (algebraMap d.F d.K a); rw [ha]; exact (x * σ x).2)
    obtain ⟨a', e⟩ : ∃ a' : 𝓞 d.F, RingOfIntegers.mapRingHom (algebraMap d.F d.K) a' = x * σ x :=
      ⟨⟨a, ia⟩, RingOfIntegers.ext ha⟩
    have h1 : a' ∈ v.asIdeal := by rw [← hw, Ideal.mem_comap, e]; exact Ideal.mul_mem_right _ _ hx
    rw [← hu, Ideal.mem_comap, e] at h1
    exact u.isPrime.mem_or_mem h1
  rcases Ideal.subset_union.1 key with h | h
  · exact Or.inl (IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top h)).symm
  · have e : w = conjPlace d.K u := IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le (conjPlace d.K u).isPrime.ne_top h)
    exact Or.inr (by rw [e, cPl_cPl])
theorem component_baseChange_eq_map₂ (u : Pl d.K) (y : FiniteAdelicGL2 d.F) : SimpleTraceFormula.cp u (QuaternionJacquetLanglands.bc d.F d.K y) =
    Matrix.GeneralLinearGroup.map (UnitaryTraceComparison.CMClassFieldTheory.fu u) (SimpleTraceFormula.cp (und (algebraMap d.F d.K) u) y) := by
  ext a b; rfl
theorem two_ne' {E : Type} [Field E] [NumberField E] (w : Pl E) : (2 : AdelicSymplecticBasics.Fv E w) ≠ 0 ∧ (2 : AdelicSymplecticBasics.Fv E w) ≠ 1 := by
  have h := (algebraMap E (AdelicSymplecticBasics.Fv E w)).injective
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have : algebraMap E (AdelicSymplecticBasics.Fv E w) 2 = algebraMap E _ 0 := by rw [map_ofNat, map_zero, e]
    exact two_ne_zero (h this)
  · have : algebraMap E (AdelicSymplecticBasics.Fv E w) 2 = algebraMap E _ 1 := by rw [map_ofNat, map_one, e]
    exact OfNat.ofNat_ne_one 2 (h this)
theorem det_jf_eq_one {E : Type} [Field E] [NumberField E] (v : Pl E) (h : GLv (Fin 2) v) (hh : h.val.det = 1) :
    (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v h).val.det = 1 := by
  have e := kill (Matrix.GeneralLinearGroup.det.comp (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v)) (two_ne' v).1 (two_ne' v).2 h hh
  have := congrArg Units.val e
  simpa using this
theorem baseChange_mem_unitary_of_det_eq_one (hH : QuaternionJacquetLanglands.AdelicHilbert90) (y : FiniteAdelicGL2 d.F) (hy : y.val.det = 1) : QuaternionJacquetLanglands.bc d.F d.K y ∈ U2 d.C := by
  obtain ⟨-, -, -, -, -, -, hmem, -⟩ := hH d.F d.K d.C d.Q (coe d) d.two
  have h := (hmem y 1).2 (by
    have : Matrix.GeneralLinearGroup.det y = 1 := Units.ext (by simpa using hy)
    simp [this])
  simpa using h
theorem exists_d (hH : QuaternionJacquetLanglands.AdelicHilbert90) (g : d.Γ) (hg : g.1.val.det = 1) :
    ∃ d₀ : FiniteAdelicGL2 d.F, g.1 = QuaternionJacquetLanglands.bc d.F d.K d₀ ∧ d₀.val.det = 1 := by
  obtain ⟨-, -, hinj, hfix, -⟩ := hH d.F d.K d.C d.Q (coe d) d.two
  have h1 : QuaternionJacquetLanglands.θ d.C g.1 = g.1 := g.2
  have hd : (Matrix.GeneralLinearGroup.map d.C.c.toRingHom g.1).val.det = 1 := by
    have e := RingHom.map_det d.C.c.toRingHom g.1.val
    rw [hg, map_one] at e; exact e.symm
  have hm : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map d.C.c.toRingHom g.1) = 1 := Units.ext hd
  have hθ : Matrix.GeneralLinearGroup.map d.C.c.toRingHom g.1 = g.1 := by
    have e : QuaternionJacquetLanglands.θ d.C g.1 = Matrix.GeneralLinearGroup.scalar _ (Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map d.C.c.toRingHom g.1))⁻¹ * Matrix.GeneralLinearGroup.map d.C.c.toRingHom g.1 := rfl
    rw [e, hm, inv_one, map_one, one_mul] at h1; exact h1
  have hent : ∀ a b, d.C.c (g.1.val a b) = g.1.val a b := fun a b => congrArg (fun x => x.val a b) hθ
  choose M hM using fun a b => RingHom.mem_range.1 ((hfix _).1 (hent a b))
  have hMg : (Matrix.of M).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) = g.1.val := Matrix.ext fun a b => hM a b
  have hdet : (Matrix.of M).det = 1 := hinj (by
    rw [map_one, RingHom.map_det]
    show ((Matrix.of M).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)).det = 1
    rw [hMg, hg])
  refine ⟨Matrix.GeneralLinearGroup.mk'' (Matrix.of M) (by rw [hdet]; exact isUnit_one), Units.ext ?_, hdet⟩
  exact hMg.symm
theorem det_baseChange_eq_one (y : FiniteAdelicGL2 d.F) (hy : y.val.det = 1) : (QuaternionJacquetLanglands.bc d.F d.K y).val.det = 1 := by
  have e := RingHom.map_det (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) y.val
  rw [hy, map_one] at e; exact e.symm
theorem det_component_eq_one (u : Pl d.K) (y : FiniteAdelicGL2 d.K) (hy : y.val.det = 1) : (SimpleTraceFormula.cp u y).val.det = 1 := by
  have e := RingHom.map_det (AutomorphicRepresentationsGL.ev u) y.val
  rw [hy, map_one] at e; exact e.symm
theorem sa (hH : QuaternionJacquetLanglands.AdelicHilbert90) (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) (hA : QuaternionJacquetLanglands.NormOneStrongApproximation) : ∀ w i (U : Subgroup d.Γ) (g : d.Γ), conjPlace d.K w ≠ w →
    IsSplitPlaceEmbedding d.C w i → IsOpen (U : Set d.Γ) → g.1.val.det = 1 →
    ∃ δ ∈ d.Δ, ∃ h : GLw w 2, h.val.det = 1 ∧ ∃ u ∈ U, g = δ * i h * u := by
  intro w i U g hw hi hU hg
  obtain ⟨-, hPh, -, -, -, -, -, -, hΔ, -⟩ := hH d.F d.K d.C d.Q (coe d) d.two
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsp⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  obtain ⟨-, hUv, -, -⟩ := (hsp w hw).2 i hi
  obtain ⟨d₀, hd₀, hd₁⟩ := exists_d hH g hg
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  have h1 : (1 : FiniteAdelicGL2 d.K) ∈ O := by
    have : (1 : d.Γ) ∈ ((↑) : d.Γ → FiniteAdelicGL2 d.K) ⁻¹' O := hOU ▸ U.one_mem
    simpa using this
  have hbc : Continuous (QuaternionJacquetLanglands.bc d.F d.K) := SymplecticTransfer.glMap_cont hPh
  have hnb : QuaternionJacquetLanglands.bc d.F d.K ⁻¹' O ∈ 𝓝 (1 : FiniteAdelicGL2 d.F) := (hO.preimage hbc).mem_nhds (by simpa using h1)
  obtain ⟨J, hJo, -, hJ⟩ := SimpleTraceFormula.Soft.locallyProfinite_finiteAdelicGL _ hnb
  obtain ⟨v, hv⟩ : ∃ v, PlaceLiesOverAlong₂ (algebraMap d.F d.K) v w := ⟨_, liesOver_placeBelow₂ _ w⟩
  obtain ⟨e, h, hne, hh, k, hk, hdec⟩ := hA d.F d.Q v J d₀ hJo hd₁
  have he : (d.Q.u e).val.det = 1 := by
    have := ((QuaternionJacquetLanglands.alg d.F d.Q).2.1 e.val).2.1
    rw [hne, map_one] at this; exact this
  have hj := det_jf_eq_one v h hh
  have hk1 : k.val.det = 1 := by
    have := congrArg (fun x : FiniteAdelicGL2 d.F => x.val.det) hdec
    simpa [Matrix.det_mul, he, hj, hd₁] using this.symm
  let m : d.Γ := ⟨_, baseChange_mem_unitary_of_det_eq_one hH _ hj⟩
  have hm : m ∈ LocalUnitarySubgroup d.C w := Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => MonoidHom.mem_ker.2 (by
    show SimpleTraceFormula.cp u (QuaternionJacquetLanglands.bc d.F d.K (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v h)) = 1
    have hv' : und (algebraMap d.F d.K) u ≠ v := fun e =>
      (over_two hv (e ▸ liesOver_placeBelow₂ _ u)).elim hu.1 hu.2
    rw [component_baseChange_eq_map₂, show SimpleTraceFormula.cp _ (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v h) = 1 from AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ hv' h, map_one])
  refine ⟨⟨_, baseChange_mem_unitary_of_det_eq_one hH _ he⟩, (hΔ _).2 ⟨e, 1, by simp⟩, pw d.C w m, det_component_eq_one w _ (det_baseChange_eq_one _ hj),
    ⟨_, baseChange_mem_unitary_of_det_eq_one hH _ hk1⟩, ?_, ?_⟩
  · have h' : (⟨_, baseChange_mem_unitary_of_det_eq_one hH _ hk1⟩ : d.Γ) ∈ ((↑) : d.Γ → FiniteAdelicGL2 d.K) ⁻¹' O := hJ hk
    rw [hOU] at h'; exact h'
  · rw [← hUv m hm]
    refine Subtype.ext ?_
    rw [hd₀, hdec, map_mul, map_mul]; rfl
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup FiniteAdelicGL2)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
section gen
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev IntertwinerImageSum {τ : Rp G} {R : G →* Module.End ℂ V} (s : Finset {j : τ.Y →ₗ[ℂ] V // ∀ g y, j (τ.π g y) = R g (j y)}) :
    Submodule ℂ V := ⨆ i ∈ s, LinearMap.range i.1
theorem apply_mem_Ys {τ : Rp G} {R : G →* Module.End ℂ V} (s : Finset {j : τ.Y →ₗ[ℂ] V // ∀ g y, j (τ.π g y) = R g (j y)})
    (g : G) {z : V} (hz : z ∈ IntertwinerImageSum s) : R g z ∈ IntertwinerImageSum s := by
  have : IntertwinerImageSum s ≤ (IntertwinerImageSum s).comap (R g) := iSup₂_le fun i hi => by
    rintro _ ⟨y, rfl⟩
    show R g (i.1 y) ∈ IntertwinerImageSum s
    rw [← i.2]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨_, rfl⟩)
  exact this hz
theorem triv_of (R : G →* Module.End ℂ V) (τ : Rp G) (hτ : SymplecticTransfer.Irred τ.π) (S : Subgroup G) [S.Normal] {f : V}
    (hf : f ∈ Submodule.span ℂ {f | ∃ j : τ.Y →ₗ[ℂ] V, (∀ g y, j (τ.π g y) = R g (j y)) ∧ ∃ y, f = j y})
    (h0 : f ≠ 0) (hS : ∀ s ∈ S, R s f = f) : ∀ s ∈ S, ∀ y, τ.π s y = y := by
  let T : Submodule ℂ τ.Y :=
    { carrier := {y | ∀ s ∈ S, τ.π s y = y}
      add_mem' := fun ha hb s hs => by rw [map_add, ha s hs, hb s hs]
      zero_mem' := fun s _ => map_zero _
      smul_mem' := fun c y hy s hs => by rw [map_smul, hy s hs] }
  have hT : ∀ h, ∀ y ∈ T, τ.π h y ∈ T := fun g y hy s hs => by
    have e : τ.π s (τ.π g y) = τ.π g (τ.π (g⁻¹ * s * g) y) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; congr 2; group
    have hc : g⁻¹ * s * g ∈ S := by simpa using Subgroup.Normal.conj_mem ‹_› s hs g⁻¹
    rw [e, hy _ hc]
  rcases hτ.2 T hT with hb | ht
  swap
  · exact fun s hs y => (ht ▸ Submodule.mem_top : y ∈ T) s hs
  exfalso
  refine h0 ?_
  let ι := {j : τ.Y →ₗ[ℂ] V // ∀ g y, j (τ.π g y) = R g (j y)}
  have hf' : f ∈ ⨆ i : ι, LinearMap.range i.1 := by
    refine (Submodule.span_le.2 ?_) hf
    rintro _ ⟨j, hj, y, rfl⟩
    exact Submodule.mem_iSup_of_mem (⟨j, hj⟩ : ι) ⟨y, rfl⟩
  obtain ⟨s₀, hs₀⟩ := (Submodule.mem_iSup_iff_exists_finset).1 hf'
  suffices H : ∀ s : Finset ι, ∀ f ∈ IntertwinerImageSum s, (∀ t ∈ S, R t f = f) → f = 0 from H s₀ f hs₀ hS
  intro s
  induction s using Finset.induction_on with
  | empty => intro f hf _; simpa [IntertwinerImageSum] using hf
  | insert a s ha ih =>
    intro f hf hfS
    rw [IntertwinerImageSum, Finset.iSup_insert] at hf
    obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    let A : Submodule ℂ τ.Y := (IntertwinerImageSum s).comap a.1
    have hA : ∀ g, ∀ y ∈ A, τ.π g y ∈ A := fun g y hy => by
      show a.1 (τ.π g y) ∈ IntertwinerImageSum s
      rw [a.2]; exact apply_mem_Ys s g hy
    rcases hτ.2 A hA with hb' | ht'
    · have hy : y ∈ T := fun t ht => by
        have e := hfS t ht
        rw [map_add, ← a.2] at e
        have h1 : a.1 (τ.π t y - y) ∈ IntertwinerImageSum s := by
          rw [map_sub, sub_eq_sub_iff_add_eq_add.2 (e.trans (add_comm _ _))]
          exact sub_mem hz (apply_mem_Ys s t hz)
        have h2 : τ.π t y - y ∈ A := h1
        rw [hb', Submodule.mem_bot] at h2
        exact sub_eq_zero.1 h2
      rw [hb, Submodule.mem_bot] at hy
      subst hy
      simp only [map_zero, zero_add] at hfS ⊢
      exact ih z hz hfS
    · have hy : a.1 y ∈ IntertwinerImageSum s := (ht' ▸ Submodule.mem_top : y ∈ A)
      exact ih _ (add_mem hy hz) hfS
end gen
variable {d : CMQuaternionData}
theorem allAdelicUnitaryGroupFacts_of_hypotheses : QuaternionJacquetLanglands.AdelicHilbert90 → QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → QuaternionJacquetLanglands.RestrictionToUnitaryGroup → QuaternionJacquetLanglands.UnitaryFormsSpannedByQuaternionic → QuaternionJacquetLanglands.NormOneStrongApproximation → AllAdelicUnitaryGroupFacts := fun hH hS hR hP hA d =>
  { top := inferInstance, inc := inc hS, good := good hS, cls := cls hS, fin := fin hS, lev := lev hS,
    sa := sa hH hS hA, span := span hP hR, scal := scal }
theorem split_ex (d : CMQuaternionData) : ∃ w : Pl d.K, conjPlace d.K w ≠ w := by
  obtain ⟨w, -, ⟨x, hx, -, hx2⟩, -⟩ := UnitarySimilitudeShimura.E.eSplit d.K d.E₀ d.base ∅ ∅ (by simp)
  exact ⟨w, fun e => hx2 (e.symm ▸ hx)⟩
theorem det_one_acts_trivially_of_split_component {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] (χ : AutomorphicRepresentationsGL.Hecke L) {v : Pl F} {w : Pl L}
    (e : AdelicSymplecticBasics.Fv F v ≃+* AdelicSymplecticBasics.Fv L w) (ρ : Rp (GLv (Fin 2) v))
    (T : ∀ s : GLv (Fin 2) w, s.val.det = 1 → ∀ y, (QuaternionJacquetLanglands.locU χ e ρ).π s y = y) (h : GLv (Fin 2) v)
    (hh : h.val.det = 1) (y : ρ.Y) : ρ.π h y = y := by
  let s : GLv (Fin 2) w := Matrix.GeneralLinearGroup.map e.toRingHom h
  have hd : s.val.det = 1 := by
    have e1 := RingHom.map_det e.toRingHom h.val
    rw [hh, map_one] at e1; exact e1.symm
  have hs1 : Matrix.GeneralLinearGroup.det s = 1 := Units.ext hd
  have e2 : Matrix.GeneralLinearGroup.map e.symm.toRingHom s = h := by
    ext a b; simp [s]
  have e3 : (QuaternionJacquetLanglands.locU χ e ρ).π s y = (((χ.loc w) (Matrix.GeneralLinearGroup.det s) : ℂˣ) : ℂ) •
      ρ.π (Matrix.GeneralLinearGroup.map e.symm.toRingHom s) y := rfl
  have := T s hd y
  rw [e3, hs1, map_one, Units.val_one, one_smul, e2] at this
  exact this
theorem notDet : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → QuaternionJacquetLanglands.RestrictionToUnitaryGroup → QuaternionJacquetLanglands.One → NotDet := by
  intro hS hR hO d σ χ hc hp hn Φ hΦ h0 hdet
  obtain ⟨w, hw⟩ := split_ex d
  obtain ⟨-, -, -, -, -, -, -, -, hsp, -⟩ := hR d.F d.K d.C d.Q (coe d) d.two σ χ hc hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsp2⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  obtain ⟨⟨i, hi⟩, -⟩ := hsp2 w hw
  obtain ⟨⟨τ, hτ⟩, H⟩ := hsp w hw
  obtain ⟨hg, -, hIs⟩ := H τ i hτ hi
  obtain ⟨v, e, ρ, -, ⟨-, j, hj0, hjσ, hjq⟩, rfl⟩ := hτ
  have hk : ∀ s : GLw w 2, s ∈ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := AdelicSymplecticBasics.Fv d.K w)).ker → s.val.det = 1 :=
    fun s hs => congrArg Units.val (MonoidHom.mem_ker.1 hs)
  have T := triv_of (d.ρ i) (QuaternionJacquetLanglands.locU χ e ρ) hg.2 (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := AdelicSymplecticBasics.Fv d.K w)).ker
    (f := Φ) (Submodule.span_mono (by
      rintro _ ⟨J, -, hJ, y, rfl⟩
      exact ⟨J, hJ, y, rfl⟩) (hIs hΦ)) h0 fun s hs => hdet (i s) (det_i d i s (hk s hs))
  have T' := det_one_acts_trivially_of_split_component χ e ρ (fun s hs y => T s (MonoidHom.mem_ker.2 (Units.ext hs)) y)
  obtain ⟨y, hy⟩ : ∃ y, j y ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hj0 (LinearMap.ext hh)
  refine hy (((hO d.F d.Q).2.2 σ hc).2.1 hn v (j y) (hjσ y) fun h hh => ?_)
  rw [← hjq, T' h hh]
end HilbertGaloisRepresentation.A.UnitaryGroupElements
namespace HilbertGaloisRepresentation.A
theorem adelicUnitaryGroupFacts_of_strongApproximation : QuaternionJacquetLanglands.AdelicHilbert90 → QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → QuaternionJacquetLanglands.RestrictionToUnitaryGroup → QuaternionJacquetLanglands.UnitaryFormsSpannedByQuaternionic → QuaternionJacquetLanglands.NormOneStrongApproximation → AllAdelicUnitaryGroupFacts := UnitaryGroupElements.allAdelicUnitaryGroupFacts_of_hypotheses
theorem notDet : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → QuaternionJacquetLanglands.RestrictionToUnitaryGroup → QuaternionJacquetLanglands.One → NotDet := UnitaryGroupElements.notDet
end HilbertGaloisRepresentation.A
end
