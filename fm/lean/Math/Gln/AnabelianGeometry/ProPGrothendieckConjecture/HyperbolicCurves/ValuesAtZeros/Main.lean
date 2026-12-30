import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.RatioRelations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open MvPolynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionLimitTower.C Filter
section
variable {k L ι : Type} [Field k] [Field L] [Algebra k L]
theorem i3_gen (u : ι → L) {M : IntermediateField k L} (e : M = IntermediateField.adjoin k (Set.range u)) :
    ∃ φ : MvPolynomial ι k →+* M, (∀ q, (φ q).1 = aeval u q) ∧ ∀ z, ∃ a b, z = φ a / φ b := by
  have hm : ∀ q : MvPolynomial ι k, aeval u q ∈ M := fun q => by
    rw [e, IntermediateField.mem_adjoin_range_iff]; exact ⟨q, 1, by simp⟩
  refine ⟨(aeval (R := k) u).toRingHom.codRestrict M hm, fun _ => rfl, fun z => ?_⟩
  obtain ⟨a, b, h1⟩ := (IntermediateField.mem_adjoin_range_iff k _ z.1).1 (e.le z.2)
  exact ⟨a, b, Subtype.ext h1⟩
theorem i3_rat {P : Place k L} {u : ι → L} {y : ι → k} {z : L} (hz : ∀ i, hasValueAtPlace₂ P (z * u i) (y i)) {j : ι} (hy : y j ≠ 0)
    (q : MvPolynomial ι k) : hasValueAtPlace₂ P (aeval (fun i => u i / u j) q) (eval (fun i => y i / y j) q) := by
  refine cg_aeval (fun i => ?_) q
  have h1 := valuation_eq_one_of_hasValueAtPlace (hz j) hy
  have h0 : z ≠ 0 := by rintro rfl; simp at h1
  have := hasValueAtPlace_mul (hz i) (hasValueAtPlace_inv (hz j) hy)
  rwa [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ h0] at this
theorem i3_lin [Fintype ι] (u : ι → L) (j : ι) (a : ι → k) :
    aeval (fun i => u i / u j) (∑ i, a i • X i : MvPolynomial ι k) = (∑ i, a i • u i) / u j := by
  simp [Finset.sum_div, Algebra.smul_def, mul_div_assoc]
theorem i3_two {h : ℕ} {g : Fin h → L} (H : 2 ≤ Module.finrank k (Submodule.span k (Set.range g))) :
    ∃ i j, g j ≠ 0 ∧ ∀ c, g i / g j - algebraMap k L c ≠ 0 := by
  by_contra! hc
  have : ∃ w : L, ∀ i, g i ∈ Submodule.span k {w} := by
    by_cases h0 : ∃ j, g j ≠ 0
    · obtain ⟨j, hj⟩ := h0
      refine ⟨g j, fun i => ?_⟩
      obtain ⟨c, e⟩ := hc i j hj
      exact Submodule.mem_span_singleton.2 ⟨c, by rw [Algebra.smul_def, ← sub_eq_zero.1 e, div_mul_cancel₀ _ hj]⟩
    · push Not at h0
      exact ⟨0, fun i => by simp [h0]⟩
  obtain ⟨w, hw⟩ := this
  have h1 := Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hw))
  have h2 := finrank_span_le_card (R := k) ({w} : Set L)
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
  omega
end
section
variable {k Q Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [Field Ω] [Algebra k Ω] {T : BranchedGaloisCover k Q} {h : ℕ} {ω : Fin h → T.KK} {g : Fin h → Ω}
theorem i3_fin {u w : T.KK} (hu : ∀ c, algebraMap k T.KK c ≠ u) (hw : w ≠ 0) :
    {c : k | ∃ P : Place k T.KK, P.1.valuation w < 1 ∧ hasValueAtPlace₂ P u c}.Finite := by
  obtain ⟨M, hM, hf⟩ := exists_level_finite_poles T (Set.toFinite {u, w})
  have mu : u ∈ M := hM (by simp)
  have mw : w ∈ M := hM (by simp)
  have lt : ∀ (P : Place k T.KK) f, f ≠ 0 → (P.1.valuation f < 1 ↔ 1 / f ∉ P.1) := fun P f f0 => by
    rw [← map_one P.1.valuation, valuation_lt_iff_eq_zero_or_div_notMem one_ne_zero]; simp [f0]
  have n0 : ∀ c, u - algebraMap k _ c ≠ 0 := fun c => sub_ne_zero.2 (hu c).symm
  have mc : ∀ c, 1 / (u - algebraMap k _ c) ∈ M := fun c => div_mem (one_mem _) (sub_mem mu (M.algebraMap_mem c))
  refine ((hf (1 / w) (div_mem (one_mem _) mw)).biUnion (t := fun A => {c | 1 / (u - algebraMap k _ c) ∉ A}) ?_).subset ?_
  · rintro _ ⟨P, -, rfl⟩
    refine Set.Subsingleton.finite fun c hc c' hc' => ?_
    have h1 : hasValueAtPlace₂ P u c := (lt P _ (n0 c)).2 fun e => hc ⟨e, mc c⟩
    have h2 : P.1.valuation (u - algebraMap k _ c') < 1 := (lt P _ (n0 c')).2 fun e => hc' ⟨e, mc c'⟩
    have h3 := hasValueAtPlace_add h1 (cg_c (P := P) (-c'))
    rw [map_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3
    exact sub_eq_zero.1 ((value_eq_zero_iff_valuation_lt_one h3).2 h2)
  · rintro c ⟨P, h1, h2⟩
    exact Set.mem_biUnion ⟨P, (lt P w hw).1 h1, rfl⟩ fun e => (lt P _ (n0 c)).1 h2 e.1
theorem i3_ker (hω : LinearIndependent k ω) {i j : Fin h} (hj : g j ≠ 0) (hi : ∀ c, g i / g j - algebraMap k Ω c ≠ 0)
    (HG : ∀ s : Set Ω, s.Finite → 0 ∉ s → ∃ (V : Place k Ω) (P : _) (y : _), Im T ω P y ∧ (∀ i, hasValueAtPlace₂ V (g i) (y i)) ∧ ∀ f ∈ s, V.1.valuation f = 1)
    (q : MvPolynomial (Fin h) k) : aeval (fun i => ω i / ω j) q = 0 ↔ aeval (fun i => g i / g j) q = 0 := by
  have H : ∀ s : Set Ω, s.Finite → 0 ∉ s → ∃ (V : Place k Ω) (P : Place k T.KK) (e : MvPolynomial (Fin h) k → k),
      (∀ q, hasValueAtPlace₂ P (aeval (fun i => ω i / ω j) q) (e q) ∧ hasValueAtPlace₂ V (aeval (fun i => g i / g j) q) (e q)) ∧ ∀ f ∈ s, V.1.valuation f = 1 := by
    intro s hs h0
    obtain ⟨V, P, y, ⟨-, z, hz⟩, h2, h3⟩ := HG (insert (g j) s) (hs.insert _) (by simp [h0, hj.symm])
    have hy : y j ≠ 0 := fun e => ((value_eq_zero_iff_valuation_lt_one (h2 j)).1 e).ne (h3 _ (Or.inl rfl))
    exact ⟨V, P, _, fun q => ⟨i3_rat hz hy q, i3_rat (z := 1) (by simpa using h2) hy q⟩, fun f hf => h3 f (Or.inr hf)⟩
  constructor
  · intro e
    by_contra hn
    obtain ⟨V, P, y, h1, h2⟩ := H {_} (Set.finite_singleton _) (Ne.symm hn)
    exact ((value_eq_zero_iff_valuation_lt_one (h1 q).2).1 ((value_eq_zero_iff_valuation_lt_one (h1 q).1).2 (by simp [e]))).ne (h2 _ rfl)
  · intro e
    by_contra hn
    have hij : i ≠ j := by rintro rfl; exact hi 1 (by simp [hj])
    obtain ⟨V, P, y, h1, h2⟩ := H _ ((i3_fin (algebraMap_ne_div_of_linearIndependent hω hij) hn).image fun c => g i / g j - algebraMap k Ω c)
      (by rintro ⟨c, -, hc⟩; exact hi c hc)
    have h3 := h1 (X i)
    rw [aeval_X, aeval_X] at h3
    exact LT.lt.ne h3.2 (h2 _ ⟨_, ⟨P, (value_eq_zero_iff_valuation_lt_one (h1 q).1).1 ((value_eq_zero_iff_valuation_lt_one (h1 q).2).2 (by simp [e])), h3.1⟩, rfl⟩)
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem i3_map (hω : LinearIndependent k ω) {j : Fin h} (hj : g j ≠ 0)
    (K : ∀ q : MvPolynomial (Fin h) k, aeval (fun i => ω i / ω j) q = 0 ↔ aeval (fun i => g i / g j) q = 0) :
    LinearIndependent k g ∧ ∃ θ : rt T ω →ₐ[k] Ω, ∀ (a b : Fin h → k) (z : rt T ω),
      z.1 = (∑ i, a i • ω i) / ∑ i, b i • ω i → θ z = (∑ i, a i • g i) / ∑ i, b i • g i := by
  have w0 := hω.ne_zero j
  constructor
  · refine Fintype.linearIndependent_iff.2 fun a ha => Fintype.linearIndependent_iff.1 hω a ?_
    have := (K (∑ i, a i • X i)).2 (by rw [i3_lin, ha, zero_div])
    rw [i3_lin] at this
    exact (div_eq_zero_iff.1 this).resolve_right w0
  have e : rt T ω = IntermediateField.adjoin k (Set.range fun i => ω i / ω j) := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin.mono _ _ _ ?_)
    · rintro _ ⟨a, b, rfl⟩
      rw [← div_div_div_cancel_right₀ w0]
      exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
    · rintro _ ⟨a, rfl⟩
      exact ⟨a, j, rfl⟩
  obtain ⟨φ, h1, s1⟩ := i3_gen _ e
  obtain ⟨ψ, h2, s2⟩ := i3_gen (k := k) (fun i => g i / g j) rfl
  obtain ⟨θ, hθ⟩ := is1_frac φ ψ (fun q => by
    rw [Subtype.ext_iff, Subtype.ext_iff, h1, h2]; exact K q) s1 s2
  refine ⟨⟨(IntermediateField.val _).toRingHom.comp θ.toRingHom, fun c => ?_⟩, fun a b z hz => ?_⟩
  · have : algebraMap k (rt T ω) c = φ (C c) := Subtype.ext (by simp [h1])
    change (θ (algebraMap k (rt T ω) c)).1 = _
    rw [this, hθ, h2, aeval_C]
  · have : z = φ (∑ i, a i • X i) / φ (∑ i, b i • X i) := Subtype.ext (by
      rw [hz, IntermediateField.coe_div, h1, h1, i3_lin, i3_lin, div_div_div_cancel_right₀ w0])
    change (θ z).1 = _
    rw [this, map_div₀, hθ, hθ, IntermediateField.coe_div, h2, h2, i3_lin, i3_lin, div_div_div_cancel_right₀ hj]
end
open ProPGrothendieck.SenTheoryCharts in
theorem i3_holds : ProPGrothendieck.HyperbolicCurves.I3 := by
  intro p _ X hp t B Y T G _ _ r h ω ρ F g ht hL ⟨h2, hz⟩
  have hh : 2 ≤ h := h2.trans ((finrank_range_le_card g).trans (Fintype.card_fin h).le)
  obtain ⟨i, j, hj, hi⟩ := i3_two h2
  refine i3_map hL.1 hj (i3_ker hL.1 hj hi fun s hs h0 => ?_)
  have h3 : ∀ᶠ z in cofinite, ∀ f ∈ s, ∀ V ∈ X.PP t {z}, V.valuation f = 1 :=
    (eventually_all_finite hs).2 fun f hf => ((ev_holds₂ p X hp).2 t ht).2.2 f fun e => h0 (e ▸ hf)
  obtain ⟨z, ⟨V, ⟨hg, hy⟩, e⟩, h4⟩ := (hz.sdiff h3).nonempty
  rw [(allTowerFirstProperty_of_allTowerSecondProperty allTowerSecondProperty_holds _ _ T G r h ω ρ F hh hL).1] at hy
  obtain ⟨P, hP⟩ := hy
  exact ⟨⟨V.1, bas_c_mem V.2.1, V.2.1.1⟩, P, _, hP, fun i => bas_ev_spec ev_holds₂ hp V.2.1 (hg i),
    fun f hf => not_not.1 h4 f hf V.1 ⟨V.2.1, V.2.2.1, e⟩⟩
end ProPGrothendieck.HyperbolicCurves
