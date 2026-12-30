import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.SimpleSystemsOnChart
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.CompositionFactors
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.AsymptoticOrthogonality
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands
open HE LocalSystemEquidistribution SimpleSystemsOnChart GeometricEquivalenceCharacter ArtinSchreierMonodromy FrobeniusDegreeDensity GenericPurity
namespace TraceOrthogonality
section
variable {E : Type} [Field E] {a b : ℕ}
def mt : (Fin (a * b) → E) ≃ₗ[E] Matrix (Fin b) (Fin a) E :=
  ⟨⟨⟨fun v => of fun y x => v (finProdFinEquiv (x, y)), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun Z u => Z (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm u).1,
    fun v => funext fun u => congrArg v (finProdFinEquiv.apply_symm_apply u), fun Z => by ext y x; simp [-finProdFinEquiv_symm_apply]⟩
theorem mt_vecMul_kr_transpose (v : Fin (a * b) → E) (X : Matrix (Fin a) (Fin a) E) (Y : Matrix (Fin b) (Fin b) E) : mt (v ᵥ* kr X Yᵀ) = Y * mt v * X := by
  ext y x
  show ∑ u, v u * kr X Yᵀ u (finProdFinEquiv (x, y)) = ∑ x', (∑ y', Y y y' * v (finProdFinEquiv (x', y'))) * X x' x
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, kr, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
variable {l : ℕ} [Fact l.Prime]
theorem fx {A : Type} [CommRing A] [IsDomain A] (X Y : LadicGaloisSystem l A) (v : Fin (X.d * Y.d) → PadicAlgCl l) (g) : v ᵥ* GenericPurity.M (tensorSystem X (dual Y)) g = v ↔ mt v * GenericPurity.M X g = GenericPurity.M Y g * mt v := by
  show v ᵥ* kr (GenericPurity.M X g) (GenericPurity.M Y g⁻¹)ᵀ = v ↔ _
  rw [← mt.injective.eq_iff, mt_vecMul_kr_transpose]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · conv_rhs => rw [← h]
    simp only [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]
  · rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
theorem cj (io : PadicAlgCl l →+* ℂ) (B : Multiset (PadicAlgCl l)) (h : ∀ x ∈ B, ‖io x‖ = 1) : io (B.map (·⁻¹)).sum = starRingEnd ℂ (io B.sum) ∧ ‖io B.sum‖ ≤ B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    obtain ⟨a, b⟩ := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, a, map_inv₀, Complex.inv_eq_conj this, Multiset.card_cons, true_and]
    push_cast; linarith [norm_add_le (io x) (io B.sum)]
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} [Fact C.p.Prime]
theorem pair (hp : Pts) (hD : CurveAsChartDictionary) (hM : Mean) (hA : PointsAndPlaces l ka C S) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) {N : ℕ} (R : Fin N → Sys C l S) (io : PadicAlgCl l →+* ℂ) (hR : IsSimplePureDistinctList R) (s t : Fin N) :
    ∃ c c' de : ℝ, 0 < de ∧ ∀ n, 1 ≤ n → (R s).c ∣ n → (R t).c ∣ n → ‖(∑ᶠ z ∈ RationalChartPoints C S n, io ((R s).tr n z) * (starRingEnd ℂ) (io ((R t).tr n z))) -
      (if s = t then ((C.p ^ (C.f * n) : ℕ) : ℂ) else 0)‖ ≤ c * ((C.p ^ (C.f * n) : ℕ) : ℝ) ^ (1 - de) + c' := by
  have hc := Nat.lcm_pos (R s).hc (R t).hc
  have c1 := Nat.dvd_lcm_left (R s).c (R t).c
  have c2 := Nat.dvd_lcm_right (R s).c (R t).c
  obtain ⟨k, kb, A, _, _, _, _, _, _, i, S', a, φ, hb, d1, d2, d3, ⟨F, hF⟩, d4, d4', d5, d6, d7⟩ := dic h hp hD hl hc Set.finite_empty
  have := hb.1
  have hS := Set.subset_union_left.trans d4
  obtain ⟨x1, x2⟩ := d7 _ c1
  obtain ⟨y1, y2⟩ := d7 _ c2
  have lf := fun w => (lift (l := l) h hc d3 w).imp fun g e => (⟨e.1, e.2 _ c1, e.2 _ c2⟩ : _ ∧ _ ∧ _)
  set X := sy i (R s) c1
  set Y := sy i (R t) c2
  have u : (tensorSystem X (dual Y)).Unr kb k a := fun z hz g hg => M_one.2 (by
    rw [M_ten_eq_kr, M_one.1 (x1 z hz g hg), Ker.dual g (M_one.1 (y1 z hz g hg))]; exact finKronecker_one₄)
  have ev : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen k kb a n, (tensorSystem X (dual Y)).ev n z = mm ((R s).ev _ (φ z)) (((R t).ev _ (φ z)).map (·⁻¹)) := fun n hn z hz => by
    obtain ⟨g, hg⟩ := FrobeniusElementExistence₄.exists_Frb_of_mem_PQ hp hb d5 hz
    rw [← x2 n hn z hz, ← y2 n hn z hz, FrobeniusElementExistence₄.ev_eq hp hb d5 u hz.1 hg, FrobeniusElementExistence₄.ev_eq hp hb d5 x1 hz.1 hg, FrobeniusElementExistence₄.ev_eq hp hb d5 y1 hz.1 hg]
    exact (eigenvalues_tensorSystem _ _ _).trans (by rw [system_eigenvalues_dual, system_eigenvalues_inv Y]; rfl)
  obtain ⟨c, r, U, C₀, de, m1, m2, m3, m4, m5, m6⟩ := hM k kb l A a 1 _ io hb d5 (by simpa using d2) u ((VariableExtension.pure_iff hp hb d5 u io).2 fun n hn z hz g hg x hx => by
    have hz' : z ∈ RationalPointsOfBasicOpen k kb a n := ⟨hz, FrobeniusElementExistence₄.rat hg⟩
    rw [← FrobeniusElementExistence₄.ev_eq hp hb d5 u hz hg, ev n hn z hz', mem_pairwiseMul] at hx
    obtain ⟨x, hx, _, hy0, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy0
    have hq := mem_XQ_of_subset hS ((d6 n hn).1 hz')
    simp [(hR.1 s).2 io _ _ hq x hx, (hR.1 t).2 io _ _ hq y hy])
  obtain rfl := Nat.dvd_one.1 ((m2 1 le_rfl).2 ⟨F, hF⟩)
  have k1 : ∀ v ∈ (tensorSystem X (dual Y)).cofix {g | Geo g}, ∀ Z, mt (a := (R s).d) (b := (R t).d) v * Z = Pi.single (M := fun j => Matrix (Fin (R j).d) (Fin (R j).d) (PadicAlgCl l)) s Z t * mt (a := (R s).d) (b := (R t).d) v := fun v hv Z => by
    have := auxiliaryFullCondition h R (fun j => (hR.1 j).1) hR.2 ⟨⟨⟨{B | mt (a := (R s).d) (b := (R t).d) v * B s = B t * mt (a := (R s).d) (b := (R t).d) v}, fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at *
      simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, hx, hy]⟩, by simp⟩, fun r x hx => by
      simp only [Set.mem_ofPred_eq] at *
      simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, hx]⟩ (fun w => by
        obtain ⟨g, g1, g2, g3⟩ := lf w
        have := (fx X Y v g).1 (mem_cofix_iff.1 hv g g1)
        rwa [← M_eq, ← M_eq, g2, g3] at this) s Z
    change _ = _ at this
    rw [Subsingleton.elim (fun a b : Fin N => propDecidable (a = b)) (instDecidableEqFin N)] at this
    rwa [Pi.single_eq_same] at this
  have k2 : ∃ T : Matrix (Fin r) (Fin r) (PadicAlgCl l), (∀ g, T * U = U * GenericPurity.M (tensorSystem X (dual Y)) g) ∧ io T.trace = if s = t then 1 else 0 := by
    have hU : ∀ j, U j ∈ (tensorSystem X (dual Y)).cofix {g | Geo g} := fun j => m5 ▸ Submodule.subset_span ⟨j, rfl⟩
    split_ifs with e
    · subst e
      simp only [Pi.single_eq_same] at k1
      refine ⟨1, fun g => ?_, ?_⟩
      · rw [Matrix.one_mul]; funext j; exact ((fx X Y (U j) g).2 (k1 _ (hU j) _)).symm
      have : Nonempty (Fin (R s).d) := ⟨⟨0, (hR.1 s).1.1⟩⟩
      obtain ⟨v0, h0⟩ : ∃ v0 : Fin (tensorSystem X (dual Y)).d → PadicAlgCl l, mt (a := (R s).d) (b := (R s).d) v0 = 1 := (mt (a := (R s).d) (b := (R s).d)).surjective 1
      have e : (tensorSystem X (dual Y)).cofix {g | Geo g} = Submodule.span _ {v0} := le_antisymm (fun v hv => by
        obtain ⟨b, e⟩ := scal Submodule.span_univ _ fun Z _ => (k1 v hv Z).symm
        rw [← h0] at e
        exact Submodule.mem_span_singleton.2 ⟨b, (mt (a := (R s).d) (b := (R s).d)).injective ((mt.map_smul b v0).trans e.symm)⟩)
        ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_cofix_iff.2 fun g _ => (fx X Y _ g).2 (by
          erw [h0, Matrix.one_mul, Matrix.mul_one])))
      have := (rowBasis_iff_linearIndependent_and_span_eq.2 ⟨m4, m5.trans e⟩).rank.symm.trans (finrank_span_singleton fun e => one_ne_zero (h0.symm.trans (mt.map_eq_zero_iff.2 e)))
      simp [this]
    · obtain rfl : U = 0 := funext fun j => (mt (a := (R s).d) (b := (R t).d)).map_eq_zero_iff.1 (by simpa [Pi.single_eq_of_ne' e] using k1 _ (hU j) 1)
      exact ⟨0, by simp, by simp⟩
  obtain ⟨T, t1, t2⟩ := k2
  obtain ⟨Z, -, hZ⟩ := exists_finset_rationalChartPoints_sdiff_subset h hA d4'
  refine ⟨C₀, Z.card * ((R s).d * (R t).d), de, m3, fun n hn n1 n2 => ?_⟩
  have b := fun j z hz => cj io _ ((hR.1 j).2 io n z hz)
  have fin := (hA.1 n hn).1
  have b2 : ‖∑ᶠ z ∈ RationalChartPoints C S n \ RationalChartPoints C S' n, io ((R s).tr n z) * (starRingEnd ℂ) (io ((R t).tr n z))‖ ≤ Z.card * ((R s).d * (R t).d) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ fin.sdiff]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((R s).d * (R t).d : ℝ) fun z hz => ?_)).trans ?_
    · have hz := (fin.sdiff.mem_toFinset.1 hz).1
      rw [norm_mul, Complex.norm_conj, ← (((hA.2.2.2.2 _).1 n hn z hz).1 n1).1, ← (((hA.2.2.2.2 _).1 n hn z hz).1 n2).1]
      exact mul_le_mul (b s z hz).2 (b t z hz).2 (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [nsmul_eq_mul]; gcongr
      exact fun z hz => hZ n hn z (fin.sdiff.mem_toFinset.1 hz).1 (fin.sdiff.mem_toFinset.1 hz).2
  rw [← finsum_mem_add_sdiff (s := RationalChartPoints C S' n) (fun z => mem_XQ_of_subset hS) fin, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ b2)
  obtain ⟨n, rfl⟩ := Nat.lcm_dvd n1 n2
  have hn' := Nat.pos_of_mul_pos_left hn
  have := (m6 n _ T hn' (GeometricSubgroupClosure.deg_pow_of_deg_one hF n) (t1 _)).2
  rw [finsum_mem_eq_of_bijOn φ (d6 n hn') (g := fun z => io ((R s).tr _ z) * (starRingEnd ℂ) (io ((R t).tr _ z))) fun z hz => by
    rw [LadicGaloisSystem.tr, ev n hn' z hz, Sys.tr, Sys.tr, ← (b t _ (mem_XQ_of_subset hS ((d6 n hn').1 hz))).1, ← map_mul]
    simpa [ps] using congrArg io (powerSum_pairwiseMul _ _ 1), t2] at this
  rw [← mul_assoc C.f, pow_mul, ← d1]
  simpa using this
end TraceOrthogonality
theorem hOrth_of (hp : Pts) (hD : CurveAsChartDictionary) (hM : Mean) (hA : HAv) : OrthogonalityOnCurve := by
  intro l _ ka K _ _ _ C S N R io h hl hR
  have : Fact C.p.Prime := ⟨h.1⟩
  choose c c' de h1 h2 using TraceOrthogonality.pair hp hD hM (SimpleSystemsOnChart.av h hA hl) h hl R io hR
  obtain ⟨u, hu⟩ := Finite.exists_min fun x : Option (Fin N × Fin N) => x.elim 1 fun x => de x.1 x.2
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : Fin N × Fin N => |c x.1 x.2| + |c' x.1 x.2|
  refine ⟨B, _, (by cases u <;> simp [h1] : 0 < u.elim 1 fun x => de x.1 x.2), fun n hn s t n1 n2 => (h2 s t n hn n1 n2).trans ?_⟩
  have q : (1 : ℝ) ≤ (C.p ^ (C.f * n) : ℕ) := by exact_mod_cast Nat.pow_pos h.1.pos
  have a1 := Real.rpow_le_rpow_of_exponent_le q (sub_le_sub_left (hu (some (s, t))) 1)
  have a2 := Real.one_le_rpow q (sub_nonneg.2 (hu none))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB (s, t)) (zero_le_one.trans a2))
  rw [add_mul]
  exact add_le_add (mul_le_mul (le_abs_self _) a1 (by positivity) (abs_nonneg _)) ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) a2))
end PadicSections.G.FunctionFieldLanglands
