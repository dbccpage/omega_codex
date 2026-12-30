import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.RealIwasawa
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.VolumeAndSpectrum
import Gln.Functoriality.SmallRank.RealGroups.HarishChandraXi.UnipotentIntegralBound
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
theorem exists_quotient_measure_of_cocompact {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [T2Space H] {Γ U : Subgroup H} [LocallyCompactSpace U]
    [Countable Γ] [DiscreteTopology Γ] {C : Set U} (hC : IsCompact C)
    (h : ∀ u : U, ∃ γ : U, γ.1 ∈ Γ ∧ γ * u ∈ C) : ∃ ν E, IsQ Γ U ν E := by
  classical
  let Γ' := Γ.subgroupOf U
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ'))
  have o1 : (1 : U) ∈ O := show (1 : Γ') ∈ Subtype.val ⁻¹' O from e ▸ rfl
  obtain ⟨V1, v1, v2⟩ := exists_nhds_split_inv (hO.mem_nhds o1)
  obtain ⟨V0, w1, w2⟩ := exists_compact_mem_nhds (1 : U)
  obtain ⟨W, hW, Wo, W1⟩ := mem_nhds_iff.1 (inter_mem v1 w2)
  obtain ⟨s, s1, s2, s3⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := C) (f := fun x => (· * x⁻¹) ⁻¹' W)
    fun x _ => mem_nhdsWithin_of_mem_nhds ((Wo.preimage (continuous_mul_const _)).mem_nhds (by simpa using W1))
  have sn : s.Nonempty := by
    obtain ⟨γ, -, hγ⟩ := h 1
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (s3 hγ)
    exact ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := s2.exists_eq_range sn
  let V : ℕ → Set U := fun k => (· * (x k)⁻¹) ⁻¹' W
  let T : ℕ → Set U := fun k => ⋃ γ : Γ', (γ.1 * ·) ⁻¹' V k
  have Vo : ∀ k, IsOpen (V k) := fun k => Wo.preimage (continuous_mul_const _)
  have To : ∀ k, IsOpen (T k) := fun k => isOpen_iUnion fun γ => (Vo k).preimage (continuous_const_mul _)
  have Ti : ∀ k (γ : Γ') u, γ.1 * u ∈ T k ↔ u ∈ T k := fun k γ u => by
    simp only [T, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨a, ha⟩ => ⟨a * γ, by simpa [mul_assoc] using ha⟩,
      fun ⟨a, ha⟩ => ⟨a * γ⁻¹, by simpa [mul_assoc] using ha⟩⟩
  let E : Set U := ⋃ k, V k \ ⋃ j, ⋃ _ : j < k, T j
  have Em : MeasurableSet E := MeasurableSet.iUnion fun k => (Vo k).measurableSet.diff
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => To j).measurableSet
  have fd : ∀ μ : Measure U, IsFundamentalDomain Γ' E μ := fun μ =>
    IsFundamentalDomain.mk' Em.nullMeasurableSet fun u => by
      have ex : ∃ k, u ∈ T k := by
        obtain ⟨γ, h1, h2⟩ := h u
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (s3 h2)
        exact ⟨k, mem_iUnion.2 ⟨⟨γ, h1⟩, hk⟩⟩
      have key : ∀ γ : Γ', γ • u ∈ E → γ.1 * u ∈ V (Nat.find ex) := fun γ hγ => by
        obtain ⟨k, h1, h2⟩ := mem_iUnion.1 hγ
        have : Nat.find ex = k := (Nat.find_eq_iff ex).2 ⟨mem_iUnion.2 ⟨γ, h1⟩, fun j hj hh =>
          h2 (mem_iUnion₂.2 ⟨j, hj, (Ti j γ u).2 hh⟩)⟩
        rw [this]; exact h1
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 (Nat.find_spec ex)
      refine ⟨γ, mem_iUnion.2 ⟨_, hγ, fun hh => ?_⟩, fun γ' h' => ?_⟩
      · obtain ⟨j, hj, hh⟩ := mem_iUnion₂.1 hh
        exact Nat.find_min ex hj ((Ti j γ u).1 hh)
      · have := v2 _ (hW (key γ' h')).1 _ (hW hγ).1
        have : γ' / γ ∈ Subtype.val ⁻¹' O := by simpa [div_eq_mul_inv, mul_assoc] using this
        rw [e] at this
        exact div_eq_one.1 this
  have sub : E ⊆ V0 * C := fun u hu => by
    obtain ⟨k, h1, -⟩ := mem_iUnion.1 hu
    exact ⟨_, (hW h1).2, _, s1 ⟨k, rfl⟩, by simp⟩
  let μ : Measure U := haar
  have e0 : μ E ≠ 0 := (fd μ).measure_ne_zero (NeZero.ne μ)
  have e1 : μ E ≠ ⊤ := ((measure_mono sub).trans_lt (w1.mul hC).measure_lt_top).ne
  exact ⟨(μ E)⁻¹ • μ, E, IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.2 e1) (ENNReal.inv_ne_top.2 e0), fd _,
    by simp [ENNReal.inv_mul_cancel e0 e1], _, w1.mul hC, sub⟩
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def toA (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) :
    F →+* RR F S0 × Af F S0 := (toSemilocalRing F S0).prod (toFiniteAdelesAway F S0)
theorem cocompact_A : ∃ C : Set (RR F S0 × Af F S0), IsCompact C ∧ 0 ∈ C ∧ 1 ∈ C ∧
    ∀ x, ∃ q, x + toA F S0 q ∈ C := by
  classical
  let b := mixedEmbedding.latticeBasis F
  let R : ℝ := 1 + ∑ i, ‖b i‖
  have R0 : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(Metric.closedBall 0 R ×ˢ Metric.closedBall 0 1) ×ˢ IntegralFiniteAdeles₃ F S0,
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_integralFiniteAdeles₃,
    ⟨⟨by simp [R]; linarith, by simp⟩, zero_mem _⟩, ⟨⟨?_, ?_⟩, one_mem _⟩, fun x => ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by simp only [R]; linarith)]
    intro w; simp [R, R0]
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro w; simp
  obtain ⟨q, h1, -, h3⟩ := strong_approx (-x.1.2) (-x.2) ∅ one_pos
  let X : mixedEmbedding.mixedSpace F := (fun w => x.1.1 w.1 + re w.1 q, 0)
  obtain ⟨a, ha⟩ := (mixedEmbedding.mem_span_latticeBasis F).1 (ZSpan.floor b X).2
  have hf := ZSpan.norm_fract_le b X
  rw [ZSpan.fract_apply, ← ha] at hf
  refine ⟨q - a, ⟨?_, ?_⟩, fun v => ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by simp only [R]; linarith)]
    intro w
    have := (norm_le_pi_norm _ ⟨w, IsTotallyReal.isReal w⟩).trans ((norm_fst_le _).trans hf)
    refine le_trans (le_of_eq ?_) (this.trans (by simp [R]))
    congr 1
    change x.1.1 w + re w (q - a) = x.1.1 w + re w q - (mixedEmbedding F a).1 _
    rw [mixedEmbedding.mixedEmbedding_apply_isReal, map_sub, add_sub_assoc]; rfl
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    change ‖x.1.2 v + toV v.1 (q - a)‖ ≤ 1
    rw [map_sub, ← add_sub_assoc]
    exact norm_sub_le_of_le_local (by simpa [add_comm] using h1 v) (norm_toCompletion_integer_le_one a)
  · change ‖finiteAdeleEval v (x.2 + toFiniteAdelesAway F S0 (q - a))‖ ≤ 1
    rw [map_add, finiteAdeleEval_toFiniteAdelesAway, map_sub, ← add_sub_assoc]
    exact norm_sub_le_of_le_local (by simpa [add_comm] using h3 v) (norm_toCompletion_integer_le_one a)
theorem rad_reduce {K R ι : Type} [CommRing K] [CommRing R] [Fintype ι] [DecidableEq ι] (f : K →+* R)
    {C : Set R} (hC : ∀ x, ∃ q, x + f q ∈ C) (wt : ι → ℤ) {g : Matrix ι ι R} (hg : Rad wt g) (d : ℕ) :
    ∃ γ : Matrix ι ι K, Rad wt γ ∧ ∀ a b, wt b < wt a → wt a - wt b ≤ d → (γ.map f * g) a b ∈ C := by
  induction d with
  | zero => exact ⟨1, Rad.one wt, fun a b h1 h2 => by omega⟩
  | succ d ih =>
    obtain ⟨γ, h1, h2⟩ := ih
    choose q hq using hC
    set u := γ.map f * g with hu
    have ru : Rad wt u := (h1.map f).mul hg
    let X : Matrix ι ι K := Matrix.of fun a b => if wt a - wt b = d + 1 then q (u a b) else 0
    refine ⟨(1 + X) * γ, Rad.mul (fun a b h => ?_) h1, fun a b k1 k2 => ?_⟩
    · have : ¬ wt a - wt b = d + 1 := by omega
      simp [X, this]
    · rw [Matrix.map_mul, Matrix.mul_assoc, ← hu, Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f),
        Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, mul_apply, Finset.sum_eq_single b]
      · rw [ru b b le_rfl, one_apply_eq, mul_one, Matrix.map_apply]
        by_cases h : wt a - wt b = d + 1
        · simpa [X, h] using hq _
        · simpa [X, h] using h2 a b k1 (by push_cast at k2; omega)
      · intro c _ hc
        by_cases h : wt a - wt c = d + 1
        · rw [ru c b (by push_cast at k2; omega), one_apply_ne hc, mul_zero]
        · simp [X, h]
      · simp
theorem cpt_GL {A ι : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [Fintype ι]
    [DecidableEq ι] {C : Set A} (hC : IsCompact C) :
    ∃ K : Set (GL ι A), IsCompact K ∧ ∀ g : GL ι A, g.val.det = 1 → (∀ a b, g.val a b ∈ C) → g ∈ K := by
  have hM : IsCompact {m : Matrix ι ι A | ∀ a b, m a b ∈ C} := by
    exact isCompact_pi_infinite (s := fun _ : ι => {r : ι → A | ∀ b, r b ∈ C})
      fun _ => isCompact_pi_infinite fun _ => hC
  refine ⟨_, gl_closedEmb.isCompact_preimage (hM.prod (hM.image (continuous_id.matrix_adjugate))),
    fun g h1 h2 => ⟨h2, g.val, h2, ?_⟩⟩
  change adjugate g.val = (g⁻¹).val
  rw [Matrix.coe_units_inv, Matrix.inv_def, h1]; simp
theorem e1Quot : E1Quot F S0 n := fun wt => by
  obtain ⟨C, c1, c0, c2, c3⟩ := cocompact_A (F := F) (S0 := S0)
  obtain ⟨K1, k1, l1⟩ := cpt_GL (ι := Fin n) (c1.image continuous_fst)
  obtain ⟨K2, k2, l2⟩ := cpt_GL (ι := Fin n) (c1.image continuous_snd)
  obtain ⟨ν, E, h⟩ := exists_quotient_measure_of_cocompact (Γ := ΓL F S0 (Fin n)) (U := adelicUnipotentRadicalGL F S0 (Fin n) wt)
    ((isClosed_adelicRadicalGL wt).isClosedEmbedding_subtypeVal.isCompact_preimage (k1.prod k2)) fun u => by
      obtain ⟨r1, r2⟩ := mem_adelicRadicalGL_iff.1 u.2
      let g : Matrix (Fin n) (Fin n) (RR F S0 × Af F S0) := fun a b => (u.1.1.val a b, u.1.2.val a b)
      have rg : Rad wt g := fun a b h => by
        simp only [g, r1 a b h, r2 a b h]; by_cases e : a = b <;> simp [one_apply, e]
      obtain ⟨γ, h1, h2⟩ := rad_reduce (toA F S0) c3 wt rg (∑ a, ∑ b, (wt a - wt b).toNat)
      have hall : ∀ a b, (γ.map (toA F S0) * g) a b ∈ C := fun a b => by
        by_cases h : wt b < wt a
        · refine h2 a b h ((Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_))
          exact (Finset.single_le_sum (f := fun b => (wt a - wt b).toNat) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, (wt a - wt b).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
        · rw [((h1.map _).mul rg) a b (not_lt.1 h), one_apply]; split_ifs <;> assumption
      let γ' : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero γ (by rw [h1.det]; exact one_ne_zero)
      have m : rationalToAdelicGL₃ γ' ∈ adelicUnipotentRadicalGL F S0 (Fin n) wt := mem_adelicRadicalGL_iff.2 ⟨h1.map _, h1.map _⟩
      obtain ⟨t1, t2⟩ := mem_adelicRadicalGL_iff.1 ((adelicUnipotentRadicalGL F S0 (Fin n) wt).mul_mem m u.2)
      refine ⟨⟨_, m⟩, mem_ΓL.2 ⟨_, rfl⟩, l1 _ t1.det fun a b => ⟨_, hall a b, ?_⟩,
        l2 _ t2.det fun a b => ⟨_, hall a b, ?_⟩⟩
      · rw [mul_apply, Prod.fst_sum]; rfl
      · rw [mul_apply, Prod.snd_sum]; rfl
  exact ⟨ν, E, h, h.isRight⟩
theorem qU : ∃ ν E, IsQ (ΓG (F := F) S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E := by
  obtain ⟨C, c1, c0, c2, c3⟩ := cocompact_A (F := F) (S0 := S0)
  have hM : IsCompact {b : Sym n (RR F S0 × Af F S0) | ∀ i j, b.1 i j ∈ C} := by
    exact sym_closedEmb.isCompact_preimage (isCompact_pi_infinite
      (s := fun _ : Fin n => {r : Fin n → _ | ∀ b, r b ∈ C}) fun _ => isCompact_pi_infinite fun _ => c1)
  let N : Sym n (RR F S0 × Af F S0) → GA F S0 n := fun b =>
    ((fun w => nS (symMap ((evR w).comp (RingHom.fst _ _)) b),
      fun v => nS (symMap ((evS v).comp (RingHom.fst _ _)) b)), nS (symMap (RingHom.snd _ _) b))
  have sc : ∀ {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
      (f : A →+* B), Continuous f → Continuous (symMap (n := n) f) := fun f hf =>
    (continuous_subtype_val.matrix_map hf).subtype_mk _
  have Nc : Continuous N :=
    ((continuous_pi fun w => continuous_siegelUnipotent.comp (sc _ ((continuous_apply w).comp continuous_fst.fst))).prodMk
      (continuous_pi fun v => continuous_siegelUnipotent.comp (sc _ ((continuous_apply v).comp continuous_fst.snd)))).prodMk
      (continuous_siegelUnipotent.comp (sc _ continuous_snd))
  refine exists_quotient_measure_of_cocompact ((isClosed_adelicRadicalSp _).isClosedEmbedding_subtypeVal.isCompact_preimage (hM.image Nc)) fun u => ?_
  obtain ⟨a1, a2, a3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 u.2
  choose b1 e1 using fun w => mem_siegelRadical_iff.1 (a1 w)
  choose b2 e2 using fun v => mem_siegelRadical_iff.1 (a2 v)
  obtain ⟨b3, e3⟩ := mem_siegelRadical_iff.1 a3
  let b : Sym n (RR F S0 × Af F S0) := ⟨fun i j => ((fun w => (b1 w).1 i j, fun v => (b2 v).1 i j), b3.1 i j),
    IsSymm.ext fun i j => Prod.ext (Prod.ext (funext fun w => (show (b1 w).1.IsSymm from (b1 w).2).apply i j)
      (funext fun v => (show (b2 v).1.IsSymm from (b2 v).2).apply i j)) ((show b3.1.IsSymm from b3.2).apply i j)⟩
  choose q hq using c3
  have bs : ∀ i j, b.1 j i = b.1 i j := (show b.1.IsSymm from b.2).apply
  let β : Sym n F := ⟨fun i j => q (b.1 i j), IsSymm.ext fun i j => congrArg q (bs i j)⟩
  refine ⟨⟨ιG S0 (nS β), rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨_, rfl⟩)⟩, mem_ΓG.2 ⟨_, rfl⟩,
    symMap (toA F S0) β + b, fun i j => by rw [add_comm]; exact hq _, ?_⟩
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) ?_
  · change _ = spMap (re w) (nS β) * u.1.1.1 w
    rw [e1, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
  · change _ = spMap (toV v.1) (nS β) * u.1.1.2 v
    rw [e2, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
  · change _ = spMap (toFiniteAdelesAway F S0) (nS β) * u.1.2
    rw [e3, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
end WhittakerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [T2Space H]
theorem mod_bdd {C : Set H} (hC : IsCompact C) : ∃ B : ℝ≥0, ∀ g ∈ C, modularCharacter g ≤ B := by
  obtain ⟨V, hV, h1⟩ := exists_compact_mem_nhds (1 : H)
  let μ : Measure H := haar
  have p0 : μ V ≠ 0 := (measure_pos_of_mem_nhds μ h1).ne'
  have p1 : μ (V * C⁻¹) ≠ ⊤ := (hV.mul hC.inv).measure_lt_top.ne
  refine ⟨(μ (V * C⁻¹) / μ V).toNNReal, fun g hg => ?_⟩
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ENNReal.div_ne_top p1 p0),
    ENNReal.le_div_iff_mul_le (Or.inl p0) (Or.inl hV.measure_lt_top.ne)]
  have := congrArg (fun ν : Measure H => ν V) (map_right_mul_eq_modularCharacterFun_smul μ g)
  simp only [map_apply (measurable_mul_const g) hV.measurableSet, Measure.smul_apply] at this
  refine le_trans (le_of_eq this.symm) (measure_mono fun x hx => ⟨x * g, hx, g⁻¹, by simpa using hg, by simp⟩)
theorem char_one {G : Type} [Group G] (χ : G →* ℝ≥0) {u : G} {B : ℝ≥0} (h : ∀ k : ℤ, χ (u ^ k) ≤ B) :
    χ u = 1 := by
  have k : ∀ x : G, (∀ k : ℕ, χ (x ^ k) ≤ B) → χ x ≤ 1 := fun x hx => by
    by_contra h1
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (not_le.1 h1)
    exact absurd (hx m) (by rw [map_pow]; exact not_le.2 hm)
  refine le_antisymm (k u fun m => by simpa using h m) ?_
  have h2 := k u⁻¹ fun m => by simpa using h (-m)
  have h3 : χ u * χ u⁻¹ = 1 := by rw [← map_mul]; simp
  calc 1 = χ u * χ u⁻¹ := h3.symm
    _ ≤ χ u * 1 := by gcongr
    _ = _ := mul_one _
theorem mod_aut (φ : H ≃ₜ* H) (g : H) : modularCharacter (φ g) = modularCharacter g := by
  let μ : Measure H := haar
  have := φ.isHaarMeasure_map μ
  have hm : Measurable φ := φ.continuous.measurable
  have e1 := map_right_mul_eq_modularCharacterFun_smul (μ.map φ) (φ g)
  have e2 := congrArg (fun ν : Measure H => ν.map φ) (map_right_mul_eq_modularCharacterFun_smul μ g)
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm (measurable_mul_const _)] at e2
  rw [Measure.map_map (measurable_mul_const _) hm] at e1
  have e3 : (fun x => x * φ g) ∘ φ = φ ∘ fun x => x * g := by ext x; simp
  rw [e3, e2] at e1
  obtain ⟨V, hV, h1⟩ := exists_compact_mem_nhds (1 : H)
  have := congrArg (fun ν : Measure H => ν V) e1
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at this
  exact (ENNReal.coe_injective ((ENNReal.mul_left_inj (measure_pos_of_mem_nhds _ h1).ne'
    hV.measure_lt_top.ne).1 this)).symm
theorem right_of_contract {U : Subgroup H} (hU : IsClosed (U : Set H))
    (h : ∀ u ∈ U, ∀ V ∈ 𝓝 (1 : H), ∃ t, (∀ x, x ∈ U ↔ t * x * t⁻¹ ∈ U) ∧ t * u * t⁻¹ ∈ V)
    (ν : Measure U) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  have := locallyCompactSpace_closed_subgroup hU
  obtain ⟨V, hV, h1⟩ := exists_compact_mem_nhds (1 : H)
  obtain ⟨B, hB⟩ := mod_bdd (H := U) (hU.isClosedEmbedding_subtypeVal.isCompact_preimage hV)
  refine right_of_mod ν fun u => char_one _ (B := B) fun k => ?_
  obtain ⟨t, a, b⟩ := h _ (u ^ k).2 V h1
  rw [← mod_aut (conjSubgroupEquiv₂ t a)]
  exact hB _ b
theorem mod_compact {K : Subgroup H} (hK : IsCompact (K : Set H)) {k : H} (hk : k ∈ K) :
    modularCharacter k = 1 :=
  let ⟨_, hB⟩ := mod_bdd hK; char_one _ fun m => hB _ (K.zpow_mem hk m)
theorem right_of_lattice {Γ : Subgroup H} [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {D : Set H}
    (h : IsFundamentalDomain Γ D μ) (hf : μ D < ⊤) : μ.IsMulRightInvariant := ⟨fun g => by
  let φ := Homeomorph.mulRight g
  have h2 : IsFundamentalDomain Γ (φ '' D) (μ.map φ) := h.image_of_equiv φ.toEquiv
    (MeasurePreserving.symm φ.toMeasurableEquiv ⟨φ.measurable, rfl⟩).quasiMeasurePreserving (Equiv.refl _)
    fun γ x => mul_assoc _ _ _
  have e : μ.map φ (φ '' D) = μ D := by rw [φ.measurableEmbedding.map_apply, φ.injective.preimage_image]
  have := isHaarMeasure_map_mul_right μ g
  obtain ⟨c, c0, hc⟩ := haar_eq_smul (μ.map (· * g)) μ
  have hc' : μ.map φ = c • μ := hc
  have h3 : IsFundamentalDomain Γ (φ '' D) μ := h2.mono (by
    rw [hc']; exact absolutelyContinuous_smul (c := (c : ℝ≥0∞)) (by simpa using c0))
  rw [hc', Measure.smul_apply, h3.measure_eq h, ENNReal.smul_def, smul_eq_mul] at e
  have d0 := h.measure_ne_zero (NeZero.ne μ)
  have : (c : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj d0 hf.ne).1 (by rw [e, one_mul])
  rw [hc, show c = 1 by exact_mod_cast this, one_smul]⟩
end
section
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ}
def tS (wt : Fin n ⊕ Fin n → ℤ) (s : Aˣ) : Sp n A := mS (dg fun i => s ^ (wt (.inl i) - wt (.inr i)))
theorem tS_conj_val (wt : Fin n ⊕ Fin n → ℤ) (s : Aˣ) (x : Sp n A) (a b) :
    (tS wt s * x * (tS wt s)⁻¹).val a b =
      (s ^ ((wt a - wt a.swap) - (wt b - wt b.swap))).val * x.val a b := by
  have e : ∀ s : Aˣ, (tS wt s).val = diagonal fun a => (s ^ (wt a - wt a.swap)).val := fun s => by
    rw [tS, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_transpose, fromBlocks_diagonal]
    congr 1; ext (a | a)
    · rfl
    · simp [← _root_.zpow_neg]
  have i : (tS wt s)⁻¹ = tS wt s⁻¹ := by
    rw [tS, tS, ← siegelLevi_inv, ← diagonalGL_inv₃]; congr 2; ext i; simp [← _root_.zpow_neg]
  rw [i, Submonoid.coe_mul, Submonoid.coe_mul, e, e, mul_diagonal, diagonal_mul, mul_right_comm,
    ← Units.val_mul, _root_.inv_zpow', ← _root_.zpow_add, sub_eq_add_neg (wt a - _)]
theorem mem_unipotentRadicalSp_iff_tS_conj (wt : Fin n ⊕ Fin n → ℤ) (s : Aˣ) (x : Sp n A) :
    x ∈ unipotentRadicalSp wt A ↔ tS wt s * x * (tS wt s)⁻¹ ∈ unipotentRadicalSp wt A :=
  ⟨diagonal_conj_mem_unipotentRadicalSp _, fun h => by
    have := diagonal_conj_mem_unipotentRadicalSp (fun i => (s ^ (wt (.inl i) - wt (.inr i)))⁻¹) h
    have e : mS (dg fun i => (s ^ (wt (.inl i) - wt (.inr i)))⁻¹) = (tS wt s)⁻¹ := by
      rw [tS, ← siegelLevi_inv, ← diagonalGL_inv₃]; rfl
    rw [e] at this
    simpa [mul_assoc] using this⟩
theorem tendsto_tS_conj_one (wt : Fin n ⊕ Fin n → ℤ) {s : ℕ → Aˣ} (hs : Tendsto (fun m => (s m).val) atTop (𝓝 0))
    {x : Sp n A} (hx : x ∈ unipotentRadicalSp wt A) :
    Tendsto (fun m => tS wt (s m) * x * (tS wt (s m))⁻¹) atTop (𝓝 1) := by
  rw [tendsto_subtype_rng]
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  simp only [tS_conj_val]
  by_cases hab : a = b
  · subst hab
    simpa [mem_unipotentRadicalSp.1 hx a a le_rfl] using tendsto_const_nhds
  have z : (1 : Sp n A).val a b = 0 := one_apply_ne hab
  rw [z]
  by_cases h0 : x.val a b = 0
  · simpa [h0] using tendsto_const_nhds
  have h1 : wt b < wt a := not_le.1 fun h => h0 ((mem_unipotentRadicalSp.1 hx a b h).trans (one_apply_ne hab))
  have h2 : wt a.swap < wt b.swap := not_le.1 fun h => h0 (by
    have := G1.symplectic_inv_apply x⁻¹ a b
    rw [inv_inv, mem_unipotentRadicalSp.1 (inv_mem hx) _ _ h, one_apply_ne (fun e => hab
      (Sum.swap_leftInverse.injective e).symm), mul_zero] at this
    exact this)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (wt a - wt a.swap) - (wt b - wt b.swap) = (k + 1 : ℕ) :=
    ⟨((wt a - wt a.swap) - (wt b - wt b.swap) - 1).toNat, by omega⟩
  simp only [hk, zpow_natCast, Units.val_pow_eq_pow_val]
  simpa using (hs.pow (k + 1)).mul_const (x.val a b)
end
theorem seq_field (K : Type) [NontriviallyNormedField K] :
    ∃ s : ℕ → Kˣ, Tendsto (fun m => (s m).val) atTop (𝓝 0) := by
  obtain ⟨x, h0, h1⟩ := NormedField.exists_norm_lt_one K
  exact ⟨fun m => Units.mk0 x (norm_pos_iff.1 h0) ^ m, by
    simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1⟩
end WhittakerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem exists_units_tendsto_zero_finiteAdeles : ∃ s : ℕ → (Af F S0)ˣ, Tendsto (fun m => (s m).val) atTop (𝓝 0) := by
  have h : (0 : Af F S0) ∈ closure (range (Units.val : (Af F S0)ˣ → _)) := by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨T, ε, h0, hT⟩ := exists_finiteAdeles_nhds_basis hU
    choose p a hp _ _ hm using fun v : Pf F S0 => qv_eq_residueChar_pow v.1
    let x : 𝓞 F := ∏ v ∈ T, (p v : 𝓞 F)
    have x0 : (x : F) ≠ 0 := by
      have : x ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Nat.cast_ne_zero.2 (hp v).ne_zero
      exact_mod_cast this
    have lt : ∀ v ∈ T, ‖toV v.1 (x : F)‖ < 1 := fun v hv =>
      (norm_toCompletion_lt_one_iff₂ _).2 (v.1.asIdeal.mem_of_dvd (Finset.dvd_prod_of_mem _ hv) (hm v))
    have ev : ∀ᶠ m : ℕ in atTop, ∀ v ∈ T, ‖toV v.1 (x : F)‖ ^ m ≤ ε :=
      (eventually_all_finset T).2 fun v hv =>
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (lt v hv)).eventually (ge_mem_nhds h0)
    obtain ⟨m, hm⟩ := ev.exists
    refine ⟨toFiniteAdelesAway F S0 ((x : F) ^ m), hT _ (fun v hv => ?_) fun v => ?_,
      Units.map (toFiniteAdelesAway F S0 : F →* Af F S0) (Units.mk0 _ (pow_ne_zero m x0)), rfl⟩
    · simpa using hm v hv
    · simpa using pow_le_one₀ (norm_nonneg _) (norm_toCompletion_integer_le_one x)
  obtain ⟨u, h1, h2⟩ := mem_closure_iff_seq_limit.1 h
  choose s hs using h1
  exact ⟨s, by simpa only [hs] using h2⟩
theorem rad_right {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    [LocallyCompactSpace A] [SecondCountableTopology A]
    (h : ∃ s : ℕ → Aˣ, Tendsto (fun m => (s m).val) atTop (𝓝 0)) (wt) (μ : Measure (unipotentRadicalSp (n := n) wt A))
    (_ : μ.IsHaarMeasure) : μ.IsMulRightInvariant :=
  let ⟨s, hs⟩ := h
  right_of_contract (unipotentRadicalSp_closed wt) (fun _ hu _ hV =>
    let ⟨m, hm⟩ := ((tendsto_tS_conj_one wt hs hu).eventually hV).exists
    ⟨tS wt (s m), mem_unipotentRadicalSp_iff_tS_conj wt _, hm⟩) μ
theorem adelicRadicalSp_haar_isMulRightInvariant (wt) (ν : Measure (adelicUnipotentRadicalSp (F := F) (n := n) S0 wt)) (_ : ν.IsHaarMeasure) :
    ν.IsMulRightInvariant := by
  obtain ⟨s1, h1⟩ := seq_field ℝ
  choose s2 h2 using fun v : S0 => seq_field (Fv F v.1)
  obtain ⟨s3, h3⟩ := exists_units_tendsto_zero_finiteAdeles (F := F) (S0 := S0)
  let t : ℕ → GA F S0 n := fun m => ((fun _ => tS wt (s1 m), fun v => tS wt (s2 v m)), tS wt (s3 m))
  refine right_of_contract (isClosed_adelicRadicalSp wt) (fun u hu V hV => ?_) ν
  obtain ⟨a, b, c⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu
  have : Tendsto (fun m => t m * u * (t m)⁻¹) atTop (𝓝 1) :=
    ((tendsto_pi_nhds.2 fun w => tendsto_tS_conj_one wt h1 (a w)).prodMk_nhds
      (tendsto_pi_nhds.2 fun v => tendsto_tS_conj_one wt (h2 v) (b v))).prodMk_nhds (tendsto_tS_conj_one wt h3 c)
  obtain ⟨m, hm⟩ := (this.eventually hV).exists
  refine ⟨t m, fun x => ?_, hm⟩
  rw [mem_adelicRadicalSp_iff_unipotentRadicalSp, mem_adelicRadicalSp_iff_unipotentRadicalSp]
  exact and_congr (forall_congr' fun w => mem_unipotentRadicalSp_iff_tS_conj wt _ _)
    (and_congr (forall_congr' fun v => mem_unipotentRadicalSp_iff_tS_conj wt _ _) (mem_unipotentRadicalSp_iff_tS_conj wt _ _))
theorem chi_conj {G : Type} [Group G] (χ : G →* ℝ≥0) (t x : G) : χ (t * x * t⁻¹) = χ x := by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
theorem symplecticReal_haar_isMulRightInvariant (μ : Measure (Sp n ℝ)) (_ : μ.IsHaarMeasure) : μ.IsMulRightInvariant := by
  refine right_of_mod μ fun g => ?_
  obtain ⟨x, T, k, hk, rfl⟩ := HeightCountXiIntegral.iwasawa_decomposition_sp_real g
  obtain ⟨s, hs⟩ := seq_field ℝ
  obtain ⟨V, hV, h1⟩ := exists_compact_mem_nhds (1 : Sp n ℝ)
  obtain ⟨B, hB⟩ := mod_bdd hV
  have e1 : modularCharacter x.1 = 1 := char_one _ (B := B) fun j => by
    obtain ⟨m, hm⟩ := ((tendsto_tS_conj_one (wtB n) hs (Subgroup.zpow_mem _ x.2 j)).eventually h1).exists
    rw [← chi_conj _ (tS (wtB n) (s m))]; exact hB _ hm
  have e2 : ∀ t : Fin n → ℝˣ, modularCharacter (mS (dg t)) = 1 := fun t => by
    have e : invTranspose (dg t) = (dg t)⁻¹ := by
      refine Units.ext ?_
      change ((dg t)⁻¹).valᵀ = _
      rw [← diagonalGL_inv₃, diagonalGL_val, diagonal_transpose]
    have h := chi_conj modularCharacter (wSp n ℝ) (mS (dg t))
    rw [weylElement_mul_siegelLevi, mul_inv_cancel_right, e] at h
    refine (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 ?_
    rw [sq]; nth_rw 2 [← h]
    rw [← map_mul, ← siegelLevi_mul, mul_inv_cancel]; exact (modularCharacter.comp siegelLeviHom₂).map_one
  rw [map_mul, map_mul, e1, mod_compact Kre_compact hk, dgR, e2]; simp
theorem inMeas_of (m : SymplecticMeasureData F S0 n) (h : InVol m) : InMeas m :=
  have := m.haar
  ⟨right_of_lattice m.μ m.fd h, adelicRadicalSp_haar_isMulRightInvariant, h, symplecticReal_haar_isMulRightInvariant, fun _ _ _ => inferInstance,
    rad_right (seq_field ℝ), fun wt v => rad_right (seq_field (Fv F v)) wt, rad_right exists_units_tendsto_zero_finiteAdeles,
    fun _ => iwasawa_decomposition_symplectic_local⟩
theorem char_GL {K : Type} [Field K] [CharZero K] (χ : GL (Fin n) K →* ℝ≥0)
    (h : ∀ c : Kˣ, χ (dg fun _ => c) = 1) (g : GL (Fin n) K) : χ g = 1 := by
  have nz : ∀ x, χ x ≠ 0 := fun x => ((Group.isUnit x).map χ).ne_zero
  have key := diagonal_transvection_induction_of_det_ne_zero
    (fun M : Matrix (Fin n) (Fin n) K => ∀ x : GL (Fin n) K, x.val = M → χ x = 1) g.val
    (GeneralLinearGroup.det_ne_zero g) ?_ ?_ ?_
  · exact key g rfl
  · intro D hD x hx
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
    let d : Fin n → Kˣ := fun i => Units.mk0 (D i) (hD i (Finset.mem_univ _))
    obtain rfl : x = dg d := Units.ext hx
    have p : ∀ σ : Equiv.Perm (Fin n), χ (dg (d ∘ σ)) = χ (dg d) := fun σ => by
      have := chi_conj χ (permGL K σ)⁻¹ (dg d)
      rw [inv_inv] at this
      rw [← this]; congr 1; ext i j
      rw [mul_permGL, permGL_inv_mul, diagonalGL_val, diagonalGL_val]; simp [diagonal_apply]
    have q := map_prod (χ.comp dgH) (fun σ : Equiv.Perm (Fin n) => d ∘ σ) Finset.univ
    have r : ∀ i j, (∏ σ : Equiv.Perm (Fin n), d ∘ σ) i = (∏ σ : Equiv.Perm (Fin n), d ∘ σ) j := fun i j => by
      simp only [Finset.prod_apply, Function.comp]
      exact Fintype.prod_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ => by simp
    have s : χ (dg (∏ σ : Equiv.Perm (Fin n), d ∘ σ)) = 1 := by
      rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
      · rw [← h 1]; congr 2; exact Subsingleton.elim _ _
      · rw [← h ((∏ σ : Equiv.Perm (Fin n), d ∘ σ) i)]; congr 2; exact funext fun j => r j i
    change χ (dg _) = ∏ σ : Equiv.Perm (Fin n), χ (dg (d ∘ σ)) at q
    rw [s] at q
    simp only [p, Finset.prod_const] at q
    exact (pow_eq_one_iff_of_nonneg zero_le (Finset.card_pos.2 Finset.univ_nonempty).ne').1 q.symm
  · rintro ⟨i, j, hij, c⟩ x hx
    let d : Fin n → Kˣ := fun a => if a = i then Units.mk0 2 two_ne_zero else 1
    have e : dg d * x * (dg d)⁻¹ = x * x := by
      ext a b
      rw [diagonalGL_conj_val, Units.val_mul, hx, TransvectionStruct.toMatrix_mk, transvection_mul_transvection_same _ _ hij]
      by_cases h0 : a = b
      · subst h0
        have : ¬ (i = a ∧ j = a) := fun h => hij (h.1.trans h.2.symm)
        simp [transvection, single_apply, this]
      by_cases h1 : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h1
        simp [transvection, one_apply, hij, hij.symm, d, two_mul]
      · simp [transvection, one_apply, single_apply, h0, h1]
    have := chi_conj χ (dg d) x
    rw [e, map_mul] at this
    exact (mul_eq_left₀ (nz x)).1 this
  · intro A B hA hB pA pB x hx
    have : x = GeneralLinearGroup.mkOfDetNeZero A hA * GeneralLinearGroup.mkOfDetNeZero B hB := Units.ext hx
    rw [this, map_mul, pA _ rfl, pB _ rfl, one_mul]
def semilocalMatrixHom : (InfinitePlace F → GL (Fin n) ℝ) × ((v : S0) → GL (Fin n) (Fv F v.1)) →*
    Matrix (Fin n) (Fin n) (RR F S0) where
  toFun p := Matrix.of fun i j => (fun w => (p.1 w).val i j, fun v => (p.2 v).val i j)
  map_one' := by
    ext i j <;> by_cases h : i = j <;> simp [one_apply, h]
  map_mul' p q := by
    ext i j <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem semilocalGL_haar_isMulRightInvariant (μ : Measure (GL (Fin n) (RR F S0))) (_ : μ.IsHaarMeasure) : μ.IsMulRightInvariant := by
  classical
  refine right_of_mod μ fun g => ?_
  let χ := (modularCharacter (G := GL (Fin n) (RR F S0))).comp (semilocalMatrixHom (F := F) (S0 := S0) (n := n)).toHomUnits
  have cen : ∀ p, (∃ c : RR F S0, semilocalMatrixHom p = c • (1 : Matrix (Fin n) (Fin n) _)) → χ p = 1 := by
    rintro p ⟨c, hc⟩
    exact mod_central fun g => Units.ext (by simp [hc])
  have h1 : χ.comp (MonoidHom.inl _ _) = 1 := MonoidHom.pi_ext fun w x =>
    char_GL ((χ.comp (MonoidHom.inl _ _)).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w))
      (fun c => cen _ ⟨(Pi.mulSingle w c.val, 1), by
        ext i j w' <;> by_cases h : i = j
        all_goals first
          | (by_cases hw : w' = w <;> simp [semilocalMatrixHom, diagonalGL_val, one_apply, h, hw, diagonal_apply]; done)
          | simp [semilocalMatrixHom, one_apply, h]⟩) x
  have h2 : χ.comp (MonoidHom.inr _ _) = 1 := MonoidHom.pi_ext fun w x =>
    char_GL ((χ.comp (MonoidHom.inr _ _)).comp (MonoidHom.mulSingle (fun v : S0 => GL (Fin n) (Fv F v.1)) w))
      (fun c => cen _ ⟨(1, Pi.mulSingle w c.val), by
        ext i j w' <;> by_cases h : i = j
        all_goals first
          | (simp [semilocalMatrixHom, one_apply, h]; done)
          | (by_cases hw : w' = w
             · subst hw; simp [semilocalMatrixHom, diagonalGL_val, one_apply, h, diagonal_apply]
             · simp [semilocalMatrixHom, one_apply, h, hw])⟩) x
  let a := fun w => GeneralLinearGroup.map (evR (S0 := S0) w) g
  let b := fun v : S0 => GeneralLinearGroup.map (evS v) g
  have e : g = semilocalMatrixHom.toHomUnits (a, b) := Units.ext (by ext i j <;> rfl)
  rw [e]
  change χ (a, b) = 1
  rw [← Prod.fst_mul_snd (a, b), map_mul]
  exact (congrArg₂ (· * ·) (DFunLike.congr_fun h1 a) (DFunLike.congr_fun h2 b)).trans (by simp)
theorem inSpecL_of (l : LeviMeasureData F S0 n) (h : InSpecL' l) : InSpecL l :=
  have := l.m.haar
  ⟨right_of_lattice l.m.μ l.m.fd h.1, h.1, fun v => by unfold localHaarGL; infer_instance, semilocalGL_haar_isMulRightInvariant, h.2⟩
end WhittakerFunctionals
end
end
