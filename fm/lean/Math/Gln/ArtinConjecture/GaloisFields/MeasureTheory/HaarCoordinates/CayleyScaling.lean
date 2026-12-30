import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
set_option autoImplicit false
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CayleyHaarScaling

section shear
variable {ι K : Type} [Fintype ι] [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd₂ K] [MeasurableNeg K]
variable (rk : ι → ℕ) (f : ι → (ι → K) → K)

def sh (d : ℕ) (y : ι → K) : ι → K := fun p => if rk p < d then y p + f p y else y p

def gd (d : ℕ) (y : ι → K) : ι → K := fun p => if rk p = d then f p y else 0

omit [Fintype ι] [MeasurableSpace K] [MeasurableAdd₂ K] [MeasurableNeg K] in
theorem truncatedShear_add (hdep : ∀ p y y', (∀ q, rk q < rk p → y q = y' q) → f p y = f p y') (d : ℕ) (y z : ι → K)
    (hz : ∀ q, rk q < d → z q = 0) : gd rk f d (y + z) = gd rk f d y := by
  funext p
  unfold gd
  split_ifs with h
  · exact hdep p _ _ fun q hq => by simp [hz q (h ▸ hq)]
  · rfl

theorem step (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hdep : ∀ p y y', (∀ q, rk q < rk p → y q = y' q) → f p y = f p y') (hm : ∀ p, Measurable (f p)) (d : ℕ) :
    MeasurePreserving (fun y => y + gd rk f d y) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) ∧
      MeasurableEmbedding (fun y => y + gd rk f d y) := by
  have mg : Measurable (gd rk f d) := measurable_pi_iff.2 fun p => by
    unfold gd
    by_cases h : rk p = d
    · simpa [h] using hm p
    · simp [h]
  have hz : ∀ y q, rk q < d → gd rk f d y q = 0 := fun y q hq => if_neg (by omega)
  have hz' : ∀ y q, rk q < d → (-gd rk f d y) q = 0 := fun y q hq => by simp [hz y q hq]
  refine ⟨?_, ?_⟩
  · let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => K) (fun p => rk p ≠ d)
    have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) (fun p => rk p ≠ d)
    let h : ({p // rk p ≠ d} → K) → ({p // ¬ rk p ≠ d} → K) :=
      fun z q => f q (e.symm (z, 0))
    have mh : Measurable h := measurable_pi_iff.2 fun q =>
      (hm q).comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
    have hs := (MeasurePreserving.id (Measure.pi fun _ : {p // rk p ≠ d} => μ)).skew_product
      (g := fun z (t : {p // ¬ rk p ≠ d} → K) => h z + t) (μc := Measure.pi fun _ => μ) (μd := Measure.pi fun _ => μ)
      ((mh.comp measurable_fst).add measurable_snd) (Filter.Eventually.of_forall fun z => map_add_left_eq_self _ _)
    have : (fun y => y + gd rk f d y) = e.symm ∘ (fun z => (id z.1, h z.1 + z.2)) ∘ e := by
      funext y p
      by_cases hp : rk p = d
      · simp only [e, h, gd, Pi.add_apply, Function.comp_apply, id, MeasurableEquiv.piEquivPiSubtypeProd,
          MeasurableEquiv.coe_mk, MeasurableEquiv.symm_mk, Equiv.piEquivPiSubtypeProd_apply,
          Equiv.piEquivPiSubtypeProd_symm_apply, hp, ne_eq, not_true_eq_false, dite_false, if_true]
        rw [add_comm]
        congr 1
        refine hdep p _ _ fun q hq => ?_
        simp [Equiv.piEquivPiSubtypeProd, show ¬ rk q = d by omega]
      · simp [e, gd, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hp]
    rw [this]
    exact (he.symm _).comp (hs.comp he)
  · let E : (ι → K) ≃ᵐ (ι → K) :=
      { toFun := fun y => y + gd rk f d y
        invFun := fun y => y + -gd rk f d y
        left_inv := fun y => by simp [truncatedShear_add rk f hdep d y _ (hz y)]
        right_inv := fun y => by simp [truncatedShear_add rk f hdep d y _ (hz' y)]
        measurable_toFun := measurable_id.add mg
        measurable_invFun := measurable_id.add mg.neg }
    exact E.measurableEmbedding

theorem sh_mp (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hdep : ∀ p y y', (∀ q, rk q < rk p → y q = y' q) → f p y = f p y') (hm : ∀ p, Measurable (f p)) : ∀ d : ℕ,
    MeasurePreserving (sh rk f d) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) ∧
      MeasurableEmbedding (sh rk f d)
  | 0 => by
    have : sh rk f 0 = id := by funext y p; simp [sh]
    rw [this]
    exact ⟨MeasurePreserving.id _, MeasurableEmbedding.id⟩
  | d + 1 => by
    have hi := sh_mp μ hdep hm d
    have hs := step rk f μ hdep hm d
    have : sh rk f (d + 1) = sh rk f d ∘ fun y => y + gd rk f d y := by
      funext y p
      simp only [sh, gd, Function.comp_apply, Pi.add_apply]
      rcases lt_trichotomy (rk p) d with h | h | h
      · rw [if_pos (by omega), if_pos h, if_neg (by omega), add_zero]
        congr 1
        refine hdep p _ _ fun q hq => ?_
        simp [gd, show rk q ≠ d by omega]
      · rw [if_pos (by omega), if_neg (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
    rw [this]
    exact ⟨hi.1.comp hs.1, hi.2.comp hs.2⟩

end shear

section alg
variable {K : Type} [Field K] {N : ℕ}

abbrev cm (y : QL.Tri N → K) : Matrix (Fin N) (Fin N) K := (QL.uT0 (-y))⁻¹ * QL.uT0 y

def gap (p : QL.Tri N) : ℕ := p.1.2.val - p.1.1.val

theorem cm_rec (y : QL.Tri N → K) (i j : Fin N) :
    cm y i j = QL.uT0 y i j + ∑ k, if h : i < k then y ⟨(i, k), h⟩ * cm y k j else 0 := by
  have hd : IsUnit (QL.uT0 (-y)).det := by
    rw [Matrix.det_of_isUpperTriangular (fun a b hab => by
      simp [QL.uT0, ne_of_gt (show b < a from hab), (show b < a from hab).not_gt])]
    simp [QL.uT0]
  have e : (QL.uT0 (-y) * cm y) i j = QL.uT0 y i j := by
    rw [cm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  rw [← e, Matrix.mul_apply, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · simp [QL.uT0]
  · intro k _ hk
    by_cases h : i < k <;> simp [QL.uT0, hk.symm, h]
  · simp

theorem cm_tri (y : QL.Tri N → K) : ∀ i j : Fin N, j ≤ i → cm y i j = if i = j then 1 else 0 := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro j hj
    rw [cm_rec, Finset.sum_eq_zero fun k _ => ?_, add_zero]
    · rcases hj.eq_or_lt with rfl | h
      · simp [QL.uT0]
      · simp [QL.uT0, h.ne', h.not_gt]
    · split_ifs with h
      · rw [ih k h j (hj.trans h.le), if_neg (hj.trans_lt h).ne', mul_zero]
      · rfl

theorem cm_dep (y y' : QL.Tri N → K) (g : ℕ) (hy : ∀ q, gap q ≤ g → y q = y' q) :
    ∀ i j : Fin N, j.val ≤ i.val + g → cm y i j = cm y' i j := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro j hj
    rw [cm_rec, cm_rec]
    congr 1
    · simp only [QL.uT0, Matrix.of_apply]
      split_ifs with h1 h2
      · rfl
      · exact hy _ (by simp only [gap]; omega)
      · rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · by_cases hk : k ≤ j
        · rw [ih k h j (by have : i.val < k.val := h; omega), hy _ (by
            have : k.val ≤ j.val := hk
            simp only [gap]; omega)]
        · rw [cm_tri y k j (le_of_not_ge hk), cm_tri y' k j (le_of_not_ge hk),
            if_neg (fun e : k = j => hk e.le), mul_zero, mul_zero]
      · rfl

theorem cm_shear (y y' : QL.Tri N → K) (p : QL.Tri N) (hy : ∀ q, gap q < gap p → y q = y' q) :
    cm y p.1.1 p.1.2 - 2 * y p = cm y' p.1.1 p.1.2 - 2 * y' p := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' : i.val < j.val := hij
  simp only [gap] at hy
  have h1 : ∀ z : QL.Tri N → K, QL.uT0 z i j = z ⟨(i, j), hij⟩ := fun z => by
    simp [QL.uT0, (show i < j from hij), (show i < j from hij).ne]
  simp only
  rw [cm_rec y i j, cm_rec y' i j, h1, h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), dif_pos (show i < j from hij), dif_pos (show i < j from hij),
    cm_tri y j j le_rfl, cm_tri y' j j le_rfl, if_pos rfl]
  have e : (∑ k ∈ Finset.univ.erase j, if h : i < k then y ⟨(i, k), h⟩ * cm y k j else 0) =
      ∑ k ∈ Finset.univ.erase j, if h : i < k then y' ⟨(i, k), h⟩ * cm y' k j else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k.val ≠ j.val := fun e => (Finset.mem_erase.1 hk).1 (Fin.ext e)
    split_ifs with h
    · have h' : i.val < k.val := h
      rcases Nat.lt_or_gt_of_ne hkj with h2 | h2
      · rw [hy _ (by show k.val - i.val < j.val - i.val; omega),
          cm_dep y y' (j.val - i.val - 1) (fun q hq => hy q (by simp only [gap] at hq; omega)) k j (by omega)]
      · have h3 : j < k := h2
        rw [cm_tri y k j h3.le, cm_tri y' k j h3.le, if_neg h3.ne', mul_zero, mul_zero]
    · rfl
  rw [e]
  ring

theorem cm_cont [TopologicalSpace K] [IsTopologicalRing K] :
    ∀ i j : Fin N, Continuous fun y : QL.Tri N → K => cm y i j := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro j
    simp only [cm_rec _ i j]
    refine Continuous.add ?_ (continuous_finsetSum _ fun k _ => ?_)
    · simp only [QL.uT0, Matrix.of_apply]
      split_ifs with h1 h2
      · exact continuous_const
      · exact continuous_apply _
      · exact continuous_const
    · split_ifs with h
      · exact (continuous_apply _).mul (ih k h j)
      · exact continuous_const

end alg

theorem scale {K : Type} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : (QL.Tri N → K) → ℂ,
      ∫ y, F (ArtinGalois.AutomorphicHeckeAnalysis.Fg.cay y) ∂Measure.pi (fun _ => μ) = c * ∫ b, F b ∂Measure.pi fun _ => μ := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let f : QL.Tri N → (QL.Tri N → K) → K := fun p y => cm y p.1.1 p.1.2 / 2 - y p
  have hdep : ∀ p y y', (∀ q, gap q < gap p → y q = y' q) → f p y = f p y' := by
    intro p y y' hy
    have := cm_shear y y' p hy
    simp only [f]
    field_simp
    linear_combination this
  have hm : ∀ p, Measurable (f p) := fun p =>
    (((cm_cont p.1.1 p.1.2).div_const 2).sub (continuous_apply p)).measurable
  obtain ⟨hT, eT⟩ := sh_mp gap f μ hdep hm N
  let A : K ≃ₜ K := Homeomorph.mulLeft₀ 2 h2
  have : (μ.map A).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map μ ({ A.toEquiv with map_add' := fun a b => mul_add 2 a b } : K ≃+ K) A.continuous A.symm.continuous
  let c := Measure.addHaarScalarFactor (μ.map A) μ
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hA : μ.map A = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  have hmp : MeasurePreserving (fun (y : QL.Tri N → K) p => A (y p))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => c • μ) :=
    measurePreserving_pi _ _ fun _ => ⟨A.measurable, hA⟩
  have eD : MeasurableEmbedding (fun (y : QL.Tri N → K) p => A (y p)) :=
    (MeasurableEquiv.piCongrRight fun _ : QL.Tri N => A.toMeasurableEquiv).measurableEmbedding
  have hcay : ArtinGalois.AutomorphicHeckeAnalysis.Fg.cay (K := K) (N := N) = (fun y p => A (y p)) ∘ sh gap f N := by
    funext y p
    have : gap p < N := by have := p.1.2.isLt; unfold gap; omega
    simp only [sh, this, if_true, Function.comp_apply, f, A, Homeomorph.coe_mulLeft₀, ArtinGalois.AutomorphicHeckeAnalysis.Fg.cay]
    field_simp
    ring
  have hs : (Measure.pi fun _ : QL.Tri N => c • μ) =
      (c ^ Fintype.card (QL.Tri N)) • Measure.pi fun _ : QL.Tri N => μ := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ENNReal.coe_pow]
  refine ⟨(c : ℝ) ^ Fintype.card (QL.Tri N), by positivity, fun F => ?_⟩
  rw [hcay]
  simp only [Function.comp_apply]
  refine ((hmp.comp hT).integral_comp (eD.comp eT) F).trans ?_
  rw [hs, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul, NNReal.coe_pow]

end ArtinGaloisProofs.CayleyHaarScaling

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fg.cayley_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fg.Cayley := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.Cayley
  intro x N μ hμ
  have : BorelSpace x.K := ⟨rfl⟩
  exact ArtinGaloisProofs.CayleyHaarScaling.scale μ N
