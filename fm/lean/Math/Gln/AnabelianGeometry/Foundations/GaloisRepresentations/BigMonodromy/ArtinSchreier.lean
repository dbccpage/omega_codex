import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.ComplexRoots
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.PointsAndPlaces
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.ArtinSchreierMonodromy
open HE TestFunctionExceptionalSet IsCompactTestForm TestFunctionFixedPoints TestFunctionOrthogonality ComplexPowerSumRoots
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K}
theorem admissibleChart_mono (h : IsAdmissibleCurveCoordinates C ka S) (hS : S ⊆ S') (hS' : S'.Finite) : IsAdmissibleCurveCoordinates C ka S' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hS', fun V hV => h.2.2.2.2.2.1 V fun e => hV (hS e), h.2.2.2.2.2.2⟩
theorem mem_XQ_of_subset (hS : S ⊆ S') {n z} (hz : z ∈ RationalChartPoints C S' n) : z ∈ RationalChartPoints C S n := ⟨hz.1.imp fun _ h => ⟨h.1, fun e => h.2 (hS e)⟩, hz.2⟩
theorem fx_of_dvd {n m : ℕ} (h : n ∣ m) {x : Cl K} (hx : Fx C n x) : Fx C m x := by
  obtain ⟨k, rfl⟩ := h
  rw [Fx, ← mul_assoc]; exact LabelledCurveModuli.pow_pow_mul_eq_self_of_pow_pow_eq₄ hx k
theorem gc_le {n m : ℕ} (h : n ∣ m) : ConstantExtensionFixingSubgroup C m ≤ ConstantExtensionFixingSubgroup C n := fixingSubgroup_antitone _ _ fun _ hx => fx_of_dvd h hx
theorem bar_gc (h : IsAdmissibleCurveCoordinates C ka S) {n : ℕ} (hn : 1 ≤ n) {g : GK K} (hg : g ∈ barPart C.p (⊤ : Subgroup (GK K))) : g ∈ ConstantExtensionFixingSubgroup C n :=
  (mem_fixingSubgroup_iff _).2 fun x hx => hg.2 x ⟨_, Nat.mul_pos (f_pos h) hn, hx⟩
def rs (R : Sys C l S) (hS : S ⊆ S') : Sys C l S' := ⟨R.c, R.d, R.hc, R.ρ, R.cont, R.fin, fun s hs hb => R.unr s hs fun e => hb (hS e)⟩
structure Chr (C : CoordinateChart K) (l : ℕ) [Fact l.Prime] (S : ValuationSubringSet K) (n : ℕ) where
  θ : ConstantExtensionFixingSubgroup C n →* PadicAlgCl l
  cont : Continuous θ
  ord : ∃ m, 0 < m ∧ ∀ g, θ g ^ m = 1
  unr : ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S → ∀ g : ConstantExtensionFixingSubgroup C n, InertAt (g : GK K) s → θ g = 1
theorem fin_roots {F : Type} [Field F] {m : ℕ} (hm : 0 < m) : {x : F | x ^ m = 1}.Finite := by
  simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hm (1 : F))
def tw (R : Sys C l S) {n : ℕ} (hn : 1 ≤ n) (hd : R.c ∣ n) (χ : Chr C l S n) : Sys C l S where
  c := n
  d := R.d
  hc := hn
  ρ := MonoidHom.toHomUnits ⟨⟨fun g => χ.θ g • (R.ρ (Subgroup.inclusion (gc_le hd) g)).val, by simp⟩, fun g g' => by simp [smul_smul, mul_comm]⟩
  cont i j := χ.cont.mul ((R.cont i j).comp (continuous_inclusion (gc_le hd)))
  fin := by
    obtain ⟨m, hm, h⟩ := χ.ord
    obtain ⟨E, _, hE⟩ := R.fin
    have := (fin_roots (F := PadicAlgCl l) hm).to_subtype
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[l]) (S := {x : PadicAlgCl l | x ^ m = 1}) fun x _ => Algebra.IsIntegral.isIntegral x
    exact ⟨IntermediateField.adjoin _ {x | x ^ m = 1} ⊔ E, inferInstance, fun g i j =>
      mul_mem (le_sup_left (b := E) (IntermediateField.subset_adjoin _ _ (h g))) (le_sup_right (b := E) (hE _ i j))⟩
  unr s hs hb g hg := Units.ext (by
    show χ.θ g • (R.ρ _).val = 1
    rw [χ.unr s hs hb g hg, R.unr s hs hb _ hg]; simp)
theorem tw_val (R : Sys C l S) {n : ℕ} (hn : 1 ≤ n) (hd : R.c ∣ n) (χ : Chr C l S n) (g : ConstantExtensionFixingSubgroup C n) : ((tw R hn hd χ).ρ g).val = χ.θ g • (R.ρ ⟨g, gc_le hd g.2⟩).val := rfl
theorem Chr.ne {n : ℕ} (χ : Chr C l S n) (g) : χ.θ g ≠ 0 := (χ.θ.toHomUnits g).ne_zero
theorem roots_smul {E : Type} [Field E] [IsAlgClosed E] [CharZero E] {d : ℕ} (M : GL (Fin d) E) {c : E} (hc : c ≠ 0) : (c • M.val).charpoly.roots = M.val.charpoly.roots.map (c * ·) := by
  refine (localSystem_roots_holds E _ _ (zero_notMem (N := c⁻¹ • M⁻¹.val) (by simp [smul_smul, hc])) (by simpa [hc] using zero_notMem M.mul_inv)).2 1 fun n hn => ?_
  refine Eq.trans ?_ (powerSum_map_mul_left _ c n).symm
  rw [psm, CharpolyRootsOfBlocks.psum_eq _ n hn, CharpolyRootsOfBlocks.psum_eq _ n hn, smul_pow, Matrix.trace_smul, smul_eq_mul]
theorem tw_simple (R : Sys C l S) (χ : Chr C l S R.c) (h : R.Simple) : (tw R R.hc dvd_rfl χ).Simple := by
  refine ⟨h.1, ?_⟩
  show Submodule.span (PadicAlgCl l) ((fun g => χ.θ g • (R.ρ g).val) '' R.geo) = ⊤
  refine eq_top_iff.2 (h.2.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨g, hg, rfl⟩
  exact (Submodule.smul_mem_iff _ (χ.ne g)).1 (Submodule.subset_span ⟨g, hg, rfl⟩)
theorem tw_pure (R : Sys C l S) [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S) {n : ℕ} (hn : 1 ≤ n) (hd : R.c ∣ n) (χ : Chr C l S n) (hR : R.Pure) : (tw R hn hd χ).Pure := by
  intro io m z hz a ha
  rw [Sys.ev] at ha
  split_ifs at ha with e
  · obtain ⟨s, hs, hg⟩ := e.choose_spec
    change a ∈ (χ.θ e.choose⁻¹ • (R.ρ ⟨_, gc_le hd e.choose.2⟩⁻¹).val).charpoly.roots at ha
    rw [roots_smul _ (χ.ne e.choose⁻¹)] at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨k, hk, h1⟩ := χ.ord
    rw [map_mul, norm_mul, hR io m z hz b (DegreeCharacterDensity.ev_eq h R hz hs ⟨_, gc_le hd e.choose.2⟩ hg ▸ hb), mul_one]
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h1, map_one]) hk.ne'
  · simp at ha
variable [hp : Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem ex_g {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hd : n ∣ m) {z} (hz : z ∈ RationalChartPoints C S m) : ∃ (s : _) (g : ConstantExtensionFixingSubgroup C n), ValuationLiesOverPoint C s z ∧ Fr C.p g.1 s (C.f * m) := by
  obtain ⟨s, g, hs, hg⟩ := DegreeCharacterDensity.ex_fr h hm hz
  exact ⟨s, ⟨g, (DegreeCharacterDensity.fr_mem h hn hg).2 (Nat.mul_dvd_mul_left _ hd)⟩, hs, hg⟩
theorem tw_tr (R : Sys C l S) {n : ℕ} (hn : 1 ≤ n) (hd : R.c ∣ n) (χ : Chr C l S n) {m z} (hz : z ∈ RationalChartPoints C S m) {s} {g : ConstantExtensionFixingSubgroup C n} (hs : ValuationLiesOverPoint C s z) (hg : Fr C.p g.1 s (C.f * m)) :
    (tw R hn hd χ).tr m z = R.tr m z * χ.θ g⁻¹ := by
  rw [Sys.tr, Sys.tr, DegreeCharacterDensity.ev_eq h (tw R hn hd χ) hz hs g hg, DegreeCharacterDensity.ev_eq h R hz hs ⟨g, gc_le hd g.2⟩ hg, ← Matrix.trace_eq_sum_roots_charpoly, ← Matrix.trace_eq_sum_roots_charpoly, mul_comm]
  exact Matrix.trace_smul _ _
omit hp h in
def ofOne (R : Sys C l S) {k : ℕ} (hk : 0 < k) (h4 : ∀ g, R.ρ g ^ k = 1) {n : ℕ} (hd : R.c ∣ n) : Chr C l S n where
  θ := Matrix.detMonoidHom.comp ((Units.coeHom _).comp (R.ρ.comp (Subgroup.inclusion (gc_le hd))))
  cont := ((continuous_matrix R.cont).comp (continuous_inclusion (gc_le hd))).matrix_det
  ord := ⟨k, hk, fun g => by simp only [MonoidHom.comp_apply]; rw [← map_pow, ← map_pow, h4, map_one, map_one]⟩
  unr s hs hb g hg := by simp only [MonoidHom.comp_apply]; rw [R.unr s hs hb _ hg]; simp
omit hp h in
theorem det_tr {E : Type} [Field E] {d : ℕ} (hd : d = 1) (M : Matrix (Fin d) (Fin d) E) : M.det = M.trace := by subst hd; simp [Matrix.trace]
theorem one_tr (R : Sys C l S) (h1 : R.d = 1) {k : ℕ} (hk : 0 < k) (h4) {n : ℕ} (hd : R.c ∣ n) {m z} (hz : z ∈ RationalChartPoints C S m) {s} {g : ConstantExtensionFixingSubgroup C n} (hs : ValuationLiesOverPoint C s z) (hg : Fr C.p g.1 s (C.f * m)) :
    (ofOne R hk h4 hd).θ g⁻¹ = R.tr m z := by
  rw [Sys.tr, DegreeCharacterDensity.ev_eq h R hz hs ⟨g, gc_le hd g.2⟩ hg, ← Matrix.trace_eq_sum_roots_charpoly, ← det_tr h1]; rfl
theorem exists_point_of_below_notMem (hl : l ≠ C.p) {s : ValuationSubring (Cl K)} (hs : s ≠ ⊤) (hb : below s ∉ S) : ∃ z, ValuationLiesOverPoint C s z := by
  have := h.2.2.1
  have := cK h
  have := cp (p := C.p) (K := K)
  obtain ⟨r, hr, -⟩ := (FermatCoverSystems.pc_holds₂ C.p l hl.symm ka K h.2.2.2.1 ⟨⊥, ∅⟩ s inferInstance hs).1
  exact ⟨fun i => r ⟨_, (h.2.2.2.2.2.1 _ hb).1 i⟩, hs, fun i => ⟨LabelledCurveModuli.mem_constants_of_mem_constantField (r _).2, hr ⟨_, (h.2.2.2.2.2.1 _ hb).1 i⟩⟩⟩
theorem inert_bar (hl : l ≠ C.p) {s : ValuationSubring (Cl K)} (hs : s ≠ ⊤) {g} (hg : InertAt g s) : g ∈ barPart C.p (⊤ : Subgroup (GK K)) := by
  have := h.2.2.1
  have := cK h
  exact (((FermatCoverSystems.pc_holds₂ C.p l hl.symm ka K h.2.2.2.1 ⟨⊥, ∅⟩ s inferInstance hs).2.2.1 g (by ext a; exact ((absGaloisInertiaSubgroup s).inv_mem hg).1 a)).1).2 hg
omit h hp in
def Tr (C : CoordinateChart K) (N : ℕ) (x : Cl K) : Cl K := ∑ i ∈ Finset.range N, x ^ C.p ^ i
omit h hp in
def TestFunctionValue {D : ℕ} (u : Fin D → MvPolynomial (Fin C.m) ka) (v : MvPolynomial (Fin C.m) ka) (g : Fin D → Cl K) (z : ClosureCoordinateTuple C) : Cl K := (∑ i, g i * aeval z (u i)) / aeval z v
theorem as_ex (hl : l ≠ C.p) {D : ℕ} (u : Fin D → MvPolynomial (Fin C.m) ka) (v : MvPolynomial (Fin C.m) ka) (hc : LocalSystemEquidistribution.Cut C S v) (ψ : AddChar (Cl K) (PadicAlgCl l)) (hψ : ψ 1 ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (g : Fin D → Cl K) (hg : ∀ i, Fx C n (g i)) : ∃ (χ : Chr C l S n) (y : Cl K),
      (y ^ C.p - y) * algebraMap K _ (aeval C.t v) = ∑ i, g i * algebraMap K _ (aeval C.t (u i)) ∧ (∀ γ : ConstantExtensionFixingSubgroup C n, γ.1 y ≠ y → χ.θ γ ≠ 1) ∧
      ∀ s z (γ : ConstantExtensionFixingSubgroup C n) N, ValuationLiesOverPoint C s z → below s ∉ S → Fr C.p γ.1 s N → χ.θ γ⁻¹ = ψ (Tr C N (TestFunctionValue u v g z)) := by
  have := h.2.2.1
  have := cK h
  have := cp (p := C.p) (K := K)
  have hv0 : algebraMap K (Cl K) (aeval C.t v) ≠ 0 := by
    obtain ⟨V, h1, h2⟩ := (GoodPlacesInfinite.good_infinite h.2.2.2.1 (RingHom.id K) S h.2.2.2.2.1).nonempty
    obtain ⟨s, hs, rfl⟩ := FunctionFieldLFunctionRoots₂.exists_valuationSubring_closure_above V h1
    obtain ⟨z, hz⟩ := exists_point_of_below_notMem h hl hs h2
    exact (map_ne_zero _).2 fun e => (hc s z hz).2 h2 ((ev_zero h hl hz v).2 (by simp [e]))
  obtain ⟨y, hy⟩ := LocalSystemEquidistribution.exists_pow_sub_self_eq₂ h.1.one_lt ((∑ i, g i * algebraMap K (Cl K) (aeval C.t (u i))) / algebraMap K _ (aeval C.t v))
  have hfix : ∀ γ : ConstantExtensionFixingSubgroup C n, (γ.1 y - y) ^ C.p = γ.1 y - y := fun γ => by
    have : γ.1 (y ^ C.p - y) = y ^ C.p - y := by simp only [hy, map_div₀, map_sum, map_mul, AlgEquiv.commutes, DegreeCharacterDensity.mem_gc.1 γ.2 _ (hg _)]
    rw [map_sub, map_pow] at this; rw [sub_pow_char]; linear_combination this
  let θ : ConstantExtensionFixingSubgroup C n →* PadicAlgCl l := ⟨⟨fun γ => ψ (-(γ.1 y - y)), by simp⟩, fun γ γ' => by
    have := fix_fp h γ.1 (hfix γ')
    rw [map_sub] at this
    rw [← AddChar.map_add_eq_mul]
    exact congrArg ψ (by show -(γ.1 (γ'.1 y) - y) = _; linear_combination -this)⟩
  have loc : ∀ s z (γ : ConstantExtensionFixingSubgroup C n) N, ValuationLiesOverPoint C s z → below s ∉ S → FrobeniusElementsAtPlace.FrP C.p γ.1 s N → θ γ⁻¹ = ψ (Tr C N (TestFunctionValue u v g z)) := by
    intro s z γ N hz hb hγ
    rw [map_inv]
    show (ψ (-_))⁻¹ = _
    rw [AddChar.map_neg_eq_inv, inv_inv]
    congr 1
    obtain ⟨r, hr⟩ := res hl.symm h.2.2.2.1 s hz.1
    obtain ⟨v', v1, v2⟩ := r_ev h hz r hr v
    choose u' u1 u2 using fun i => r_ev h hz r hr (u i)
    have gk : ∀ i, g i ∈ kSet (K := K) C.p := fun i => ⟨_, Nat.mul_pos (f_pos h) hn, hg i⟩
    let g' : Fin D → s := fun i => ⟨g i, (s.valuation_le_one_iff _).1 (k_le s (gk i))⟩
    have v0 := (hc s z hz).2 hb
    have v3 : s.valuation v' = 1 := le_antisymm (s.valuation_le_one v') (not_lt.1 fun e => v0 (v2 ▸ (hr _ _ k_zero).2 (by simpa using e)))
    have e0 : (y ^ C.p - y) * v' = (∑ i, g' i * u' i : s) := by rw [hy, v1, div_mul_cancel₀ _ hv0]; simp [g', u1]
    let y' : s := ⟨y, mem_of_as (p := C.p) s (by
      have := s.valuation_le_one (∑ i, g' i * u' i)
      rwa [← e0, map_mul, v3, mul_one, s.valuation_le_one_iff] at this)⟩
    have e1 : r y' ^ C.p - r y' = TestFunctionValue u v g z := by
      rw [TestFunctionValue, eq_div_iff v0, ← v2, ← map_pow, ← map_sub, ← map_mul, show (y' ^ C.p - y') * v' = ∑ i, g' i * u' i from Subtype.ext e0, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, u2, (hr (g' i) _ (gk i)).2 (by simp [g'])]
    have e2 : r ⟨γ.1 y, (hγ.1 _).2 y'.2⟩ = r y' ^ C.p ^ N := by
      rw [← sub_eq_zero, ← map_pow, ← map_sub, hr _ _ k_zero]; simpa using hγ.2 y y'.2
    rw [← (hr (⟨γ.1 y, (hγ.1 _).2 y'.2⟩ - y') (γ.1 y - y) ⟨1, le_rfl, by rw [pow_one]; exact hfix γ⟩).2 (by simp [y']), map_sub, e2, Tr, ← e1]
    simp only [sub_pow_char_pow, ← pow_mul, ← pow_succ']
    rw [Finset.sum_range_sub fun i => r y' ^ C.p ^ i]; simp
  have hord : ∀ x, ψ x ^ C.p = 1 := fun x => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
  refine ⟨⟨θ, (IsLocallyConstant.comp (f := fun γ : GK K => γ y) (fun t => InertiaClosedness.isOpen_eval y (· ∈ t)) fun x => ψ (-(x - y))).continuous.comp continuous_subtype_val,
    ⟨_, h.1.pos, fun γ => hord _⟩, fun s hs hb γ hγ => ?_⟩, y, by rw [hy, div_mul_cancel₀ _ hv0], fun γ hγ e => hψ ?_, fun s z γ N hz hb hγ => loc s z γ N hz hb hγ.2⟩
  · obtain ⟨z, hz⟩ := exists_point_of_below_notMem h hl hs hb
    simpa [Tr] using loc s z γ 0 hz hb ⟨hγ.1, by simpa using hγ.2⟩
  · obtain ⟨k, hk⟩ := (mem_bot_iff_intCast C.p (Cl K)).1 (inv_mem (neg_mem ((Subfield.mem_bot_iff_pow_eq_self _ C.p).2 (hfix γ))))
    rw [← inv_mul_cancel₀ (neg_ne_zero.2 (sub_ne_zero.2 hγ)), ← hk, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow, show ψ _ = 1 from e, one_zpow]
end PadicSections.G.FunctionFieldLanglands.ArtinSchreierMonodromy
