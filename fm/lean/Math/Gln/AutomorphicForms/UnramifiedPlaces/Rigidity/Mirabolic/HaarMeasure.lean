import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.QuotientIntegralFormula

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MirabolicUnfolding

section dom
variable {X Γ : Type} [MeasurableSpace X] [Countable Γ]

theorem split (μ : Measure X) (s : Γ → Set X) (hs : ∀ γ, MeasurableSet (s γ)) (u : ∀ x, ∃! γ, x ∈ s γ) (U : Set X)
    (hU : MeasurableSet U) : μ U = ∑' γ, μ (U ∩ s γ) := by
  rw [← measure_iUnion (fun a b h => ?_) fun γ => hU.inter (hs γ), ← inter_iUnion]
  · congr 1
    exact (inter_eq_left.2 fun x _ => mem_iUnion.2 (u x).exists).symm
  · exact disjoint_left.2 fun x p q => h ((u x).unique p.2 q.2)

theorem two_dom {Z : Type} [MeasurableSpace Z] (μ : Measure X) (T : Γ → X → X) (hT : ∀ γ, MeasurePreserving (T γ) μ μ)
    (A B : Set X) (B' : Γ → Set X) (mA : MeasurableSet A) (mB : MeasurableSet B) (mB' : ∀ γ, MeasurableSet (B' γ))
    (e : ∀ γ, T γ ⁻¹' B' γ = B) (uA : ∀ x, ∃! γ, T γ x ∈ A) (uB : ∀ x, ∃! γ, x ∈ B' γ)
    (f : X → Z) (mf : Measurable f) (hf : ∀ γ x, f (T γ x) = f x) : (μ.restrict B).map f = (μ.restrict A).map f := by
  ext S hS
  have m := mf hS
  rw [Measure.map_apply mf hS, Measure.map_apply mf hS, Measure.restrict_apply m, Measure.restrict_apply m,
    split μ (fun γ => T γ ⁻¹' A) (fun γ => (hT γ).measurable mA) uA _ (m.inter mB), split μ B' mB' uB _ (m.inter mA)]
  refine tsum_congr fun γ => ?_
  rw [← (hT γ).measure_preimage ((m.inter mA).inter (mB' γ)).nullMeasurableSet, ← e γ]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, hf]
  tauto
end dom

section mat
variable {R : Type} [CommRing R] {r : ℕ}

def mm (A : Matrix (Fin r) (Fin r) R) (y : Fin r → R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  of fun a b => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) b) (fun a => Fin.lastCases (y a) (A a) b) a
@[simp] theorem mirabolicMatrix_castSucc_castSucc (A : Matrix (Fin r) (Fin r) R) (y) (a b : Fin r) : mm A y a.castSucc b.castSucc = A a b := by simp [mm]
@[simp] theorem mirabolicMatrix_castSucc_last (A : Matrix (Fin r) (Fin r) R) (y) (a : Fin r) : mm A y a.castSucc (Fin.last r) = y a := by simp [mm]
@[simp] theorem mirabolicMatrix_last_castSucc (A : Matrix (Fin r) (Fin r) R) (y) (b : Fin r) : mm A y (Fin.last r) b.castSucc = 0 := by simp [mm]
@[simp] theorem mirabolicMatrix_last_last (A : Matrix (Fin r) (Fin r) R) (y) : mm A y (Fin.last r) (Fin.last r) = 1 := by simp [mm]

theorem mirabolicMatrix_mul (A B : Matrix (Fin r) (Fin r) R) (y z) : mm A y * mm B z = mm (A * B) (y + A *ᵥ z) := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct, add_comm]
theorem mirabolicMatrix_one : mm (1 : Matrix (Fin r) (Fin r) R) 0 = 1 := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [one_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
theorem mirabolicMatrix_mul_last_row (A : Matrix (Fin r) (Fin r) R) (y) (g : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    (mm A y * g) (Fin.last r) = g (Fin.last r) := by
  ext b
  simp [mul_apply, Fin.sum_univ_castSucc]
theorem det_mirabolicMatrix (A : Matrix (Fin r) (Fin r) R) (y) : (mm A y).det = A.det := by
  have e : (mm A y).submatrix Fin.castSucc Fin.castSucc = A := by ext a b; simp
  rw [det_succ_row _ (Fin.last r), Fin.sum_univ_castSucc]
  simp [e, ← two_mul]
theorem eq_mirabolicMatrix_of_last_row (g : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (h : g (Fin.last r) = (1 : Matrix _ _ R) (Fin.last r)) :
    g = mm (g.submatrix Fin.castSucc Fin.castSucc) fun a => g a.castSucc (Fin.last r) := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [h, one_apply, (Fin.castSucc_lt_last _).ne']

def pm (z : GL (Fin r) R × (Fin r → R)) : GL (Fin (r + 1)) R :=
  ⟨mm z.1.val z.2, mm (z.1⁻¹).val (-((z.1⁻¹).val *ᵥ z.2)),
    by rw [mirabolicMatrix_mul, mulVec_neg, mulVec_mulVec, Units.mul_inv, one_mulVec, add_neg_cancel, mirabolicMatrix_one],
    by rw [mirabolicMatrix_mul, Units.inv_mul, neg_add_cancel, mirabolicMatrix_one]⟩
theorem mirabolicParam_mul (z w : GL (Fin r) R × (Fin r → R)) : pm z * pm w = pm (z.1 * w.1, z.2 + z.1.val *ᵥ w.2) := Units.ext (mirabolicMatrix_mul ..)
theorem mirabolicElement_mul_last_row (z : GL (Fin r) R × (Fin r → R)) (g : GL (Fin (r + 1)) R) : (pm z * g).val (Fin.last r) = g.val (Fin.last r) :=
  mirabolicMatrix_mul_last_row ..
theorem det_mirabolicParam (z : GL (Fin r) R × (Fin r → R)) : GeneralLinearGroup.det (pm z) = GeneralLinearGroup.det z.1 := Units.ext (det_mirabolicMatrix ..)
theorem mirabolicParam_injective : Function.Injective (pm (R := R) (r := r)) := fun z w e => by
  have e' : mm z.1.val z.2 = mm w.1.val w.2 := congrArg Units.val e
  refine Prod.ext (Units.ext (Matrix.ext fun a b => ?_)) (funext fun a => ?_)
  · simpa using congrFun (congrFun e' a.castSucc) b.castSucc
  · simpa using congrFun (congrFun e' a.castSucc) (Fin.last r)
theorem last_mul (g k : GL (Fin (r + 1)) R) : (g * k).val (Fin.last r) = g.val (Fin.last r) ᵥ* k.val := rfl
theorem exists_mirabolicParam_mul_eq (g g' : GL (Fin (r + 1)) R) (h : g.val (Fin.last r) = g'.val (Fin.last r)) : ∃ z, pm z * g' = g := by
  have e := eq_mirabolicMatrix_of_last_row (g * g'⁻¹).val (by rw [last_mul, h, ← last_mul, mul_inv_cancel]; rfl)
  have u : IsUnit ((g * g'⁻¹).val.submatrix Fin.castSucc Fin.castSucc) := by
    rw [isUnit_iff_isUnit_det, ← det_mirabolicMatrix, ← e, ← isUnit_iff_isUnit_det]
    exact Units.isUnit _
  exact ⟨(u.unit, _), mul_eq_of_eq_mul_inv (Units.ext e.symm)⟩
theorem map_mirabolicParam {S : Type} [CommRing S] (f : R →+* S) (z : GL (Fin r) R × (Fin r → R)) :
    GeneralLinearGroup.map f (pm z) = pm (GeneralLinearGroup.map f z.1, fun i => f (z.2 i)) := by
  ext a b
  show f (mm z.1.val z.2 a b) = mm (z.1.val.map f) (fun i => f (z.2 i)) a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp

variable [TopologicalSpace R] [IsTopologicalRing R]
omit [IsTopologicalRing R] in
theorem continuous_mirabolicMatrix : Continuous fun z : Matrix (Fin r) (Fin r) R × (Fin r → R) => mm z.1 z.2 := by
  refine continuous_matrix fun a b => ?_
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp only [mirabolicMatrix_castSucc_castSucc, mirabolicMatrix_castSucc_last, mirabolicMatrix_last_castSucc, mirabolicMatrix_last_last]
  exacts [continuous_const, continuous_const, (continuous_apply _).comp continuous_snd, continuous_fst.matrix_elem _ _]
theorem continuous_mirabolicParam : Continuous (pm (R := R) (r := r)) := by
  have c : Continuous fun z : GL (Fin r) R × (Fin r → R) => (z.1⁻¹).val := Units.continuous_coe_inv.comp continuous_fst
  exact Units.continuous_iff.2 ⟨continuous_mirabolicMatrix.comp ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd),
    continuous_mirabolicMatrix.comp (c.prodMk (c.matrix_mulVec continuous_snd).neg)⟩
theorem exists_compact_preimage_mirabolicElement [T2Space R] (K : Set (GL (Fin (r + 1)) R)) (hK : IsCompact K) : ∃ K', IsCompact K' ∧ pm ⁻¹' K ⊆ K' := by
  have c1 : Continuous fun g : GL (Fin (r + 1)) R => g.val.submatrix (Fin.castSucc (n := r)) (Fin.castSucc (n := r)) :=
    Units.continuous_val.matrix_submatrix _ _
  have c2 := MulOpposite.continuous_op.comp (c1.comp continuous_inv)
  have c3 : Continuous fun (g : GL (Fin (r + 1)) R) (a : Fin r) => g.val a.castSucc (Fin.last r) :=
    continuous_pi fun a => Units.continuous_val.matrix_elem _ _
  refine ⟨_, (Units.isClosedEmbedding_embedProduct.isCompact_preimage ((hK.image c1).prod (hK.image c2))).prod (hK.image c3),
    fun z hz => ⟨⟨⟨_, hz, ?_⟩, ⟨_, hz, congrArg MulOpposite.op ?_⟩⟩, ⟨_, hz, ?_⟩⟩⟩
  · exact Matrix.ext fun a b => mirabolicMatrix_castSucc_castSucc ..
  · exact Matrix.ext fun a b => mirabolicMatrix_castSucc_castSucc ..
  · exact funext fun a => mirabolicMatrix_castSucc_last ..
end mat

variable {A k : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [SecondCountableTopology A]
  [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A] [Field k] [Countable k] {r : ℕ}
  [∀ n, MeasurableSpace (GL (Fin n) A)] [∀ n, BorelSpace (GL (Fin n) A)] [∀ n, LocallyCompactSpace (GL (Fin n) A)]
  [∀ n, SecondCountableTopology (GL (Fin n) A)]

theorem rho_right (ν : Measure (GL (Fin r) A)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (lam : Measure (Fin r → A))
    [lam.IsAddHaarMeasure] (g g' : GL (Fin (r + 1)) A) (h : g.val (Fin.last r) = g'.val (Fin.last r)) :
    ((ν.prod lam).map pm).map (· * g) = ((ν.prod lam).map pm).map (· * g') := by
  obtain ⟨w, rfl⟩ := exists_mirabolicParam_mul_eq g g' h
  have mp : Measurable (pm (R := A) (r := r)) := continuous_mirabolicParam.measurable
  have P := (measurePreserving_mul_right ν w.1).skew_product (g := fun h y => y + h.val *ᵥ w.2) (μc := lam) (μd := lam)
    (continuous_snd.add ((Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_const)).measurable
    (.of_forall fun h => map_add_right_eq_self lam _)
  conv_rhs => rw [← P.map_eq]
  rw [Measure.map_map (measurable_mul_const _) mp, Measure.map_map (measurable_mul_const _) mp,
    Measure.map_map ((measurable_mul_const _).comp mp) P.measurable]
  congr 1
  funext z
  simp only [Function.comp, ← mul_assoc, mirabolicParam_mul]

theorem core (ι : k →+* A) (μ : Measure (GL (Fin (r + 1)) A)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure (GL (Fin r) A)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (lam : Measure (Fin (r + 1) → A)) [lam.IsAddHaarMeasure] (lam' : Measure (Fin r → A)) [lam'.IsAddHaarMeasure]
    (l : GL (Fin (r + 1)) A → ℝ) (hl : Continuous l) (hlm : ∀ g k, l (g * k) = l g + l k)
    (hl0 : ∀ γ, l (GeneralLinearGroup.map ι γ) = 0)
    (hlam : ∀ g : GL (Fin (r + 1)) A, lam.map (· ᵥ* g.val) = ENNReal.ofReal (Real.exp (-l g)) • lam)
    (hae : ∀ᵐ x ∂lam, ∃ g : GL (Fin (r + 1)) A, g.val (Fin.last r) = x)
    (hlam' : ∀ δ : GL (Fin r) k, lam'.map ((GeneralLinearGroup.map ι δ).val *ᵥ ·) = lam')
    (hrep : ∀ ξ : {ξ : Fin (r + 1) → k // ξ ≠ 0}, ∃ γ : GL (Fin (r + 1)) k, γ.val (Fin.last r) = ξ.1)
    (D : Set (GL (Fin (r + 1)) A)) (mD : MeasurableSet D) (uD : ∀ g, ∃! γ, GeneralLinearGroup.map ι γ * g ∈ D)
    (E : Set (GL (Fin r) A)) (mE : MeasurableSet E) (uE : ∀ g, ∃! γ, GeneralLinearGroup.map ι γ * g ∈ E)
    (B : Set (Fin r → A)) (mB : MeasurableSet B) (uB : ∀ x, ∃! η : Fin r → k, (fun i => ι (η i)) + x ∈ B) :
    ∃ c > (0 : ℝ), ∀ (f : GL (Fin (r + 1)) A → ℂ) (M : ℝ≥0∞), Measurable f → (∀ γ g, f (GeneralLinearGroup.map ι γ * g) = f g) → M < ⊤ →
      (∀ y, ∫⁻ z in E ×ˢ B, ‖f (pm z * y)‖ₑ ∂ν.prod lam' ≤ M) → ∃ m : (Fin (r + 1) → A) → ℂ, Measurable m ∧
        (∀ y : GL (Fin (r + 1)) A, m (y.val (Fin.last r)) = ∫ z in E ×ˢ B, f (pm z * y) ∂ν.prod lam') ∧
        ∀ Ψ : (Fin (r + 1) → A) → ℝ, Measurable Ψ → Integrable Ψ lam →
          ∫ g in D, f g * (Real.exp (l g) * ∑' ξ : {ξ : Fin (r + 1) → k // ξ ≠ 0}, Ψ ((fun i => ι (ξ.1 i)) ᵥ* g.val) : ℝ) ∂μ =
            c * ∫ x, Ψ x * m x ∂lam := by
  have mp : Measurable (pm (R := A) (r := r)) := continuous_mirabolicParam.measurable
  let π : GL (Fin (r + 1)) A → Fin (r + 1) → A := fun g => g.val (Fin.last r)
  have hπ : Continuous π := continuous_pi fun b => Units.continuous_val.matrix_elem _ _
  set ρ := (ν.prod lam').map pm with hρ
  have : IsFiniteMeasureOnCompacts ρ := ⟨fun K hK => by
    obtain ⟨K', c, s⟩ := exists_compact_preimage_mirabolicElement K hK
    rw [hρ, Measure.map_apply mp hK.isClosed.measurableSet]
    exact (measure_mono s).trans_lt c.measure_lt_top⟩
  have h0 : ρ ≠ 0 := (Measure.map_ne_zero_iff mp.aemeasurable).2 (NeZero.ne _)
  have exists_place_above₆ : ∀ g, ∀ᵐ p ∂ρ, π (p * g) = π g := fun g =>
    (ae_map_iff mp.aemeasurable (isClosed_eq (hπ.comp (continuous_mul_const g)) continuous_const).measurableSet).2
      (.of_forall fun z => mirabolicElement_mul_last_row z g)
  obtain ⟨κ, hκ⟩ := kernel π hπ ρ (rho_right ν lam')
  obtain ⟨c, c0, hc⟩ := haar_eq μ π hπ ρ h0 exists_place_above₆ κ hκ (fun g x => x ᵥ* g.val)
    (fun g => (continuous_id.matrix_vecMul continuous_const).measurable) last_mul l hl hlm lam (NeZero.ne _) hlam hae
  refine ⟨c, c0, fun f M mf hf hM hb => ?_⟩
  choose γ hγ using hrep
  have : ∀ n, Countable (GL (Fin n) k) := fun n =>
    haveI : Countable (Matrix (Fin n) (Fin n) k) := inferInstanceAs (Countable (Fin n → Fin n → k))
    Units.val_injective.countable
  let s := fun ξ => (GeneralLinearGroup.map ι (γ ξ)⁻¹ * ·) ⁻¹' D
  have ms : ∀ ξ, MeasurableSet (s ξ) := fun ξ => measurable_const_mul _ mD
  have mP : MeasurableSet (⋃ ξ, s ξ) := .iUnion ms
  have uP : ∀ g, ∃! w : GL (Fin r) k × (Fin r → k), GeneralLinearGroup.map ι (pm w)⁻¹ * g ∈ ⋃ ξ, s ξ := fun g => by
    obtain ⟨σ, h1, h2⟩ := uD g
    have iff : ∀ w : GL (Fin r) k × (Fin r → k), GeneralLinearGroup.map ι (pm w)⁻¹ * g ∈ ⋃ ξ, s ξ ↔ ∃ ξ, pm w * γ ξ = σ⁻¹ := fun w => by
      rw [mem_iUnion]
      refine exists_congr fun ξ => ?_
      show GeneralLinearGroup.map ι (γ ξ)⁻¹ * (GeneralLinearGroup.map ι (pm w)⁻¹ * g) ∈ D ↔ _
      rw [← mul_assoc, ← map_mul, ← _root_.mul_inv_rev]
      exact ⟨fun h => inv_eq_iff_eq_inv.1 (h2 _ h), fun h => by rw [h, inv_inv]; exact h1⟩
    have nz : (σ⁻¹).val (Fin.last r) ≠ 0 := fun e =>
      GeneralLinearGroup.det_ne_zero σ⁻¹ (det_eq_zero_of_row_eq_zero (Fin.last r) (congrFun e))
    obtain ⟨w, hw⟩ := exists_mirabolicParam_mul_eq σ⁻¹ (γ ⟨_, nz⟩) (hγ ⟨_, nz⟩).symm
    refine ⟨w, (iff w).2 ⟨_, hw⟩, fun w' h => ?_⟩
    obtain ⟨ξ, h⟩ := (iff w').1 h
    have : ξ = ⟨_, nz⟩ := Subtype.ext (by rw [← hγ, ← mirabolicElement_mul_last_row w', h])
    rw [this] at h
    exact mirabolicParam_injective (mul_right_cancel (h.trans hw.symm))
  have key : ∀ y, ((ν.prod lam').restrict ((fun z => pm z * y) ⁻¹' ⋃ ξ, s ξ)).map (fun z => f (pm z * y)) =
      ((ν.prod lam').restrict (E ×ˢ B)).map fun z => f (pm z * y) := fun y => by
    have my : Measurable fun z => pm z * y := mp.mul_const y
    have pT : ∀ (w : GL (Fin r) k × (Fin r → k)) (z : GL (Fin r) A × (Fin r → A)), pm (GeneralLinearGroup.map ι w.1 * z.1,
        (fun i => ι (w.2 i)) + (GeneralLinearGroup.map ι w.1).val *ᵥ z.2) * y = GeneralLinearGroup.map ι (pm w) * (pm z * y) :=
      fun w z => by rw [← mul_assoc, map_mirabolicParam, mirabolicParam_mul]
    refine two_dom (Γ := GL (Fin r) k × (Fin r → k)) _ (fun w z => (GeneralLinearGroup.map ι w.1 * z.1,
        (fun i => ι (w.2 i)) + (GeneralLinearGroup.map ι w.1).val *ᵥ z.2)) (fun w => ?_) _ _
      (fun w => (fun z => GeneralLinearGroup.map ι (pm w)⁻¹ * (pm z * y)) ⁻¹' ⋃ ξ, s ξ) (mE.prod mB) (my mP)
      (fun w => (my.const_mul _) mP) (fun w => ?_) (fun z => ?_) (fun z => uP _) _ (mf.comp my) fun w z => by rw [pT, hf]
    · exact (measurePreserving_mul_left ν _).prod ((measurePreserving_add_left lam' _).comp
        ⟨(continuous_const.matrix_mulVec continuous_id).measurable, hlam' w.1⟩)
    · ext z
      simp only [mem_preimage, pT, map_inv, inv_mul_cancel_left]
    · obtain ⟨δ, d1, d2⟩ := uE z.1
      obtain ⟨η, e1, e2⟩ := uB ((GeneralLinearGroup.map ι δ).val *ᵥ z.2)
      refine ⟨(δ, η), ⟨d1, e1⟩, ?_⟩
      rintro ⟨δ', η'⟩ ⟨p, q⟩
      obtain rfl := d2 _ p
      exact Prod.ext rfl (e2 _ q)
  have mw : Measurable ((⋃ ξ, s ξ).indicator f) := mf.indicator mP
  refine ⟨fun x => ∫ g, (⋃ ξ, s ξ).indicator f g ∂κ x, mw.stronglyMeasurable.integral_kernel.measurable, fun y => ?_, fun Ψ mΨ iΨ => ?_⟩
  · have my : Measurable fun z => pm z * y := mp.mul_const y
    have mfy : Measurable fun z => f (pm z * y) := mf.comp my
    have e := congrArg (fun m : Measure ℂ => ∫ u, u ∂m) (key y)
    simp only [integral_map mfy.aemeasurable (continuous_id' (X := ℂ)).aestronglyMeasurable] at e
    show ∫ g, _ ∂κ (π y) = _
    rw [hκ, hρ, Measure.map_map (measurable_mul_const y) mp, integral_map ((measurable_mul_const y).comp mp).aemeasurable
      mw.aestronglyMeasurable, ← e, ← integral_indicator (my mP)]
    rfl
  obtain ⟨i1, e1⟩ := integral_eq μ π hπ ρ exists_place_above₆ κ hκ l hl lam hae c c0 hc _ mw Ψ mΨ iΨ M hM fun y => by
    have my : Measurable fun z => pm z * y := mp.mul_const y
    have mfy : Measurable fun z => f (pm z * y) := mf.comp my
    have e := congrArg (fun m : Measure ℂ => ∫⁻ u, ‖u‖ₑ ∂m) (key y)
    simp only [lintegral_map measurable_enorm mfy] at e
    refine le_of_eq_of_le ?_ (hb y)
    rw [hρ, lintegral_map (f := fun p => ‖(⋃ ξ, s ξ).indicator f (p * y)‖ₑ) (mw.comp (measurable_mul_const y)).enorm mp, ← e, ← lintegral_indicator (my mP)]
    refine lintegral_congr fun z => ?_
    exact enorm_indicator_eq_indicator_enorm ..
  rw [← e1]
  let u : GL (Fin (r + 1)) A → ℂ := fun g => f g * (Real.exp (l g) * Ψ (π g) : ℝ)
  have mu : Measurable u := mf.mul (Complex.measurable_ofReal.comp ((Real.measurable_exp.comp hl.measurable).mul (mΨ.comp hπ.measurable)))
  have eu : (fun g => (⋃ ξ, s ξ).indicator f g * (Real.exp (l g) * Ψ (π g) : ℝ)) = (⋃ ξ, s ξ).indicator u :=
    funext fun g => (indicator_mul_left _ f fun g => ((Real.exp (l g) * Ψ (π g) : ℝ) : ℂ)).symm
  have dj : Pairwise (Function.onFun Disjoint s) := fun a b h => disjoint_left.2 fun g p q =>
    h (Subtype.ext (by rw [← hγ, ← hγ, inv_injective ((uD g).unique p q)]))
  have es : ∀ ξ, μ.restrict (s ξ) = (μ.restrict D).map (GeneralLinearGroup.map ι (γ ξ) * ·) := fun ξ => by
    conv_lhs => rw [← map_mul_left_eq_self μ (GeneralLinearGroup.map ι (γ ξ)), Measure.restrict_map (measurable_const_mul _) (ms ξ)]
    congr 2
    ext g
    simp only [s, mem_preimage, map_inv, inv_mul_cancel_left]
  rw [eu, integrable_indicator_iff mP, IntegrableOn, Measure.restrict_iUnion dj ms] at i1
  rw [eu, integral_indicator mP, Measure.restrict_iUnion dj ms, integral_sum_measure i1]
  have i2 := i1.2.ne
  rw [lintegral_sum_measure] at i2
  simp only [es, lintegral_map mu.enorm (measurable_const_mul _)] at i2
  simp only [es, integral_map (measurable_const_mul _).aemeasurable mu.aestronglyMeasurable]
  rw [← integral_tsum (f := fun ξ x => u (GeneralLinearGroup.map ι (γ ξ) * x)) (fun ξ => (mu.comp (measurable_const_mul _)).aestronglyMeasurable) i2]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [u]
  rw [← tsum_mul_left, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun ξ => ?_
  rw [hf, hlm, hl0, zero_add, ← hγ]
  rfl

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MirabolicUnfolding
