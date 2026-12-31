import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.OrbitSums
open scoped Classical
open MulAction Matrix Polynomial MeasureTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (IntegralGLSubgroup mem_integralGL_iff_norm_det)
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
def ht (g : GLv (Fin 2) v) : ℝ × ℝ := (‖g.val.det‖, max ‖g.val 1 0‖ ‖g.val 1 1‖)
theorem ht_le (g : GLv (Fin 2) v) {k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : (ht (g * k)).2 ≤ (ht g).2 := by
  have h : ∀ j, ‖(g * k).val 1 j‖ ≤ (ht g).2 := fun j => by
    rw [Units.val_mul, mul_apply, Fin.sum_univ_two]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_) <;> rw [norm_mul] <;>
      exact mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGL_iff_norm_det.1 hk).1 _ _)
  exact max_le (h 0) (h 1)
theorem ht_K (g : GLv (Fin 2) v) {k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : ht (g * k) = ht g := by
  refine Prod.ext (by simp [ht, (mem_integralGL_iff_norm_det.1 hk).2]) (le_antisymm (ht_le g hk) ?_)
  simpa using ht_le (g * k) (inv_mem hk)
theorem ht_mul {s : GLv (Fin 2) v} (hs : s.val 1 0 = 0) (g : GLv (Fin 2) v) : ht (s * g) = ht s * ht g := by
  refine Prod.ext (by simp [ht]) ?_
  simp [ht, mul_apply, Fin.sum_univ_two, hs, mul_max_of_nonneg]
theorem ht_one : ht (1 : GLv (Fin 2) v) = 1 := by simp [ht, Prod.ext_iff]
theorem ht_nn (x : Fv F v) : ht (nn x) = 1 := by simp [ht, nn_val, Prod.ext_iff]
theorem nn_mem {x : Fv F v} : nn x ∈ IntegralGLSubgroup v (Fin 2) ↔ ‖x‖ ≤ 1 := by
  simp [mem_integralGL_iff_norm_det, SymplecticTransfer.IsIntegralMatrix₃, nn_val, Fin.forall_fin_two]
theorem iwasawa_exists_unipotent_mul_integral_of_height_eq_one {g : GLv (Fin 2) v} (h : ht g = 1) : ∃ x, ∃ k ∈ IntegralGLSubgroup v (Fin 2), g = nn x * k := by
  have h1 : ‖g.val.det‖ = 1 := congrArg Prod.fst h
  have h2 : max ‖g.val 1 0‖ ‖g.val 1 1‖ = 1 := congrArg Prod.snd h
  have hc := (le_max_left _ _).trans h2.le
  have hd := (le_max_right _ _).trans h2.le
  suffices ∃ x, ‖g.val 0 0 - x * g.val 1 0‖ ≤ 1 ∧ ‖g.val 0 1 - x * g.val 1 1‖ ≤ 1 by
    obtain ⟨x, e1, e2⟩ := this
    refine ⟨x, (nn x)⁻¹ * g, mem_integralGL_iff_norm_det.2 ⟨?_, ?_⟩, by simp⟩
    · simpa [SymplecticTransfer.IsIntegralMatrix₃, nn_inv, nn_val, Fin.forall_fin_two, mul_apply, vecMul, dotProduct,
        ← sub_eq_add_neg] using And.intro (And.intro e1 e2) (And.intro hc hd)
    · rw [Units.val_mul, det_mul]; simp [nn_inv, nn_val, h1]
  rw [det_fin_two] at h1
  rcases max_eq_iff.1 h2 with ⟨e, -⟩ | ⟨e, -⟩
  · have : g.val 1 0 ≠ 0 := by rw [← norm_ne_zero_iff, e]; exact one_ne_zero
    refine ⟨g.val 0 0 / g.val 1 0, by simp [this], ?_⟩
    rw [show g.val 0 1 - g.val 0 0 / g.val 1 0 * g.val 1 1 =
      -(g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) / g.val 1 0 by field_simp; ring, norm_div, norm_neg, h1, e]
    simp
  · have : g.val 1 1 ≠ 0 := by rw [← norm_ne_zero_iff, e]; exact one_ne_zero
    refine ⟨g.val 0 1 / g.val 1 1, ?_, by simp [this]⟩
    rw [show g.val 0 0 - g.val 0 1 / g.val 1 1 * g.val 1 0 =
      (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) / g.val 1 1 by field_simp, norm_div, h1, e]
    simp
theorem exists_diagonal_height_eq (g : GLv (Fin 2) v) : ∃ t : GLv (Fin 2) v, IsDiagonalGL2₂ t ∧ ht g = ht t := by
  have hd := g.det_ne_zero
  obtain ⟨e, he⟩ : ∃ e : Fv F v, ‖e‖ = (ht g).2 := by
    rcases max_choice ‖g.val 1 0‖ ‖g.val 1 1‖ with h | h <;> exact ⟨_, h.symm⟩
  have h0 : e ≠ 0 := by
    rintro rfl
    have h := max_le_iff.1 (he.symm.trans norm_zero).le
    simp only [norm_le_zero_iff] at h
    exact hd (by simp [det_fin_two, h.1, h.2])
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![g.val.det / e, 0; 0, e] (by simp [h0, hd]), ⟨rfl, rfl⟩,
    Prod.ext ?_ ?_⟩
  · simp [ht, h0]
  · simpa [ht] using he.symm
theorem ht_inv {t : GLv (Fin 2) v} (h : IsDiagonalGL2₂ t) : ht t⁻¹ * ht t = 1 := by
  rw [← ht_mul h.inv.2, inv_mul_cancel, ht_one]
theorem IsDiagonalGL2₂.mem {t : GLv (Fin 2) v} (h : IsDiagonalGL2₂ t) (e : ht t = 1) : t ∈ IntegralGLSubgroup v (Fin 2) := by
  have h1 : ‖t.val.det‖ = 1 := congrArg Prod.fst e
  have h2 : ‖t.val 1 1‖ = 1 := by simpa [ht, h.2] using congrArg Prod.snd e
  have h3 : ‖t.val 0 0‖ = 1 := by simpa [h.det, h2] using h1
  refine mem_integralGL_iff_norm_det.2 ⟨?_, h1⟩
  show ∀ i j, _
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨⟨h3.le, by rw [h.1, norm_zero]; exact zero_le_one⟩, by rw [h.2, norm_zero]; exact zero_le_one, h2.le⟩
theorem nn_cont : Continuous (nn : Fv F v → GLv (Fin 2) v) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;> refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp [nn_inv, nn_val] <;> fun_prop
variable {K' : Subgroup (GLv (Fin 2) v)} {f' : GLv (Fin 2) v → ℂ}
theorem phi_mk (hf : IsComplexHeckeFunction K' f') (g y : GLv (Fin 2) v) :
    f' ((y : GLv (Fin 2) v ⧸ K').out⁻¹ * g * (y : GLv (Fin 2) v ⧸ K').out) = f' (y⁻¹ * g * y) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K' y
  rw [ha, _root_.mul_inv_rev, mul_assoc, mul_assoc, (hf.1 _ (inv_mem a.2) _).1, ← mul_assoc, ← mul_assoc,
    (hf.1 _ a.2 _).2]
theorem mk_out_K (q : GLv (Fin 2) v) (k : IntegralGLSubgroup v (Fin 2)) :
    ((q * ((k : IntegralGLSubgroup v (Fin 2) ⧸ K'.subgroupOf (IntegralGLSubgroup v (Fin 2))).out : GLv (Fin 2) v) : GLv (Fin 2) v) :
      GLv (Fin 2) v ⧸ K') = (q * k : GLv (Fin 2) v) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (K'.subgroupOf (IntegralGLSubgroup v (Fin 2))) k
  rw [ha, Subgroup.coe_mul, ← mul_assoc]
  exact QuotientGroup.mk_mul_of_mem _ a.2
theorem fin_K (ho : IsOpen (K' : Set (GLv (Fin 2) v))) :
    Finite (IntegralGLSubgroup v (Fin 2) ⧸ K'.subgroupOf (IntegralGLSubgroup v (Fin 2))) :=
  Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
theorem fib_zero (ho : IsOpen (K' : Set (GLv (Fin 2) v))) (hK : K' ≤ IntegralGLSubgroup v (Fin 2)) (hf : IsComplexHeckeFunction K' f')
    (H : ∀ [MeasurableSpace (Fv F v)] [BorelSpace (Fv F v)] (ν : Measure (Fv F v)), ν.IsAddHaarMeasure →
    ∀ (t : GLv (Fin 2) v) (n : Fv F v → GLv (Fin 2) v), t.val 0 1 = 0 → t.val 1 0 = 0 →
    (∀ x, (n x).val = !![1, x; 0, 1]) → ∑ᶠ k : IntegralGLSubgroup v (Fin 2) ⧸ K'.subgroupOf (IntegralGLSubgroup v (Fin 2)),
      ∫ x, f' ((k.out : GLv (Fin 2) v)⁻¹ * (t * n x) * k.out) ∂ν = 0)
    (g q : GLv (Fin 2) v) (ht : IsDiagonalGL2₂ (q⁻¹ * g * q)) (hn : (q⁻¹ * g * q).val 0 0 ≠ (q⁻¹ * g * q).val 1 1)
    (E : GLv (Fin 2) v ⧸ K' → Prop)
    (hE : ∀ y : GLv (Fin 2) v, E y ↔ ∃ x, ∃ k ∈ IntegralGLSubgroup v (Fin 2), y = q * nn x * k)
    (hs : (Function.support fun y => if E y then f' (y.out⁻¹ * g * y.out) else 0).Finite) :
    ∑ᶠ y, (if E y then f' (y.out⁻¹ * g * y.out) else 0) = 0 := by
  borelize (Fv F v)
  have := fin_K ho
  have := Fintype.ofFinite (IntegralGLSubgroup v (Fin 2) ⧸ K'.subgroupOf (IntegralGLSubgroup v (Fin 2)))
  set t := q⁻¹ * g * q with htd
  let ν : Measure (Fv F v) := Measure.addHaar
  have hc : 1 - t.val 1 1 / t.val 0 0 ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq ht.ne.1]; exact hn.symm
  let e : Fv F v ≃ₜ+ Fv F v :=
    { Homeomorph.mulLeft₀ _ hc with map_add' := fun a b => mul_add _ a b }
  have H1 := H (ν.map e) (e.isAddHaarMeasure_map ν) t nn ht.1 ht.2 nn_val
  let m : Fv F v → (IntegralGLSubgroup v (Fin 2) ⧸ K'.subgroupOf (IntegralGLSubgroup v (Fin 2))) → GLv (Fin 2) v ⧸ K' :=
    fun z i => (q * nn z * i.out : GLv (Fin 2) v)
  have hmE : ∀ z i, E (m z i) := fun z i => (hE _).2 ⟨z, _, i.out.2, rfl⟩
  have H2 := sum_int ν m (fun y => if E y then f' (y.out⁻¹ * g * y.out) else 0) hs.toFinset
    (fun z i h => hs.mem_toFinset.2 h) (fun y i => ?_) (fun z i j h => ?_) (ν (Metric.closedBall 0 1))
    (isCompact_closedBall _ _).measure_lt_top.ne fun y hy => ?_
  · rw [finsum_eq_sum _ hs]
    refine (mul_eq_zero.1 (H2.symm.trans ?_)).resolve_left (Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
      ⟨(Metric.measure_closedBall_pos _ _ one_pos).ne', (isCompact_closedBall _ _).measure_lt_top.ne⟩))
    rw [← H1, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (integral_map_equiv e.toHomeomorph.toMeasurableEquiv _).symm
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hmE, if_true]
    refine (phi_mk hf _ _).trans (congrArg f' ?_)
    change _ = _ * (t * nn ((1 - t.val 1 1 / t.val 0 0) * z)) * _
    rw [← nn_conj ht, htd]; group
  · have : Continuous fun z => m z i := QuotientGroup.continuous_mk.comp
      ((continuous_const.mul nn_cont).mul continuous_const)
    have := QuotientGroup.discreteTopology ho
    exact ((isOpen_discrete {y}).preimage ‹_›).measurableSet
  · rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    refine QuotientGroup.eq.2 ?_
    have := QuotientGroup.eq.1 h
    simpa [mul_assoc, Subgroup.mem_subgroupOf] using this
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have hy : E y := by by_contra h; exact hs.mem_toFinset.1 hy (if_neg h)
    obtain ⟨x, k, hk, rfl⟩ := (hE y).1 hy
    rw [← Measure.addHaar_closedBall_center ν x]
    congr 1; ext z
    have e1 : (nn z)⁻¹ * nn x = nn (x - z) := by rw [nn_inv, nn_mul, neg_add_eq_sub]
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, ← nn_mem, ← e1, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have := mul_mem (mul_mem i.out.2 (hK (QuotientGroup.eq.1 hi))) (inv_mem hk)
      simpa [mul_assoc] using this
    · intro h
      exact ⟨(⟨_, mul_mem h hk⟩ : IntegralGLSubgroup v (Fin 2)), (mk_out_K _ _).trans (by simp [mul_assoc])⟩
end
theorem orbitalVanishingOfConstantTerm_of (H : OwF) : OrbitalVanishingOfConstantTerm := by
  intro F _ _ v K' f' ho hK hf hI g hsep hell S hS hst hfin
  obtain ⟨p, hp, hn⟩ := diag2 g hsep hell
  have hD : ∀ s : S, IsDiagonalGL2₂ (p⁻¹ * s.1 * p) := fun s => hp.of_comm hn (by
    have := hS _ s.2
    calc _ = p⁻¹ * (s * g) * p := by group
      _ = _ := by rw [this]; group)
  let φ : S →* ℝ × ℝ := ⟨⟨fun s => ht (p⁻¹ * s.1 * p), by simp [ht_one]⟩, fun a b => by
    change ht (p⁻¹ * (a.1 * b.1) * p) = _
    rw [← ht_mul (hD a).2]; congr 1; group⟩
  let _ := MulAction.compHom (ℝ × ℝ) φ
  let π : GLv (Fin 2) v ⧸ K' → ℝ × ℝ := fun y => ht (p⁻¹ * y.out)
  have hπ : ∀ y : GLv (Fin 2) v, π y = ht (p⁻¹ * y) := fun y => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K' y
    simp only [π, ha, ← mul_assoc]; exact ht_K _ (hK a.2)
  refine orbit_sum_eq_zero_of_fibre_sums H S _ _ π _ (fun s y => ?_) (fun s y => ?_) hfin (fun y => ?_) fun y hs => ?_
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    change π (s.1 * y : GLv (Fin 2) v) = ht (p⁻¹ * s.1 * p) * π y
    rw [hπ, hπ, ← ht_mul (hD s).2]; congr 1; group
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine (phi_mk hf g (s.1 * y)).trans ((congrArg f' ?_).trans (phi_mk hf g y).symm)
    calc _ = y⁻¹ * s.1⁻¹ * (g * s.1) * y := by group
      _ = _ := by rw [← hS _ s.2]; group
  · obtain ⟨t, h1, h2⟩ := exists_diagonal_height_eq (p⁻¹ * y.out)
    have := fin_K ho
    have := hst p
    have : Finite (orbit (stabilizer S (π y)) (p : GLv (Fin 2) v ⧸ K')) := by
      refine (Set.finite_range fun i : IntegralGLSubgroup v (Fin 2) ⧸ K'.subgroupOf (IntegralGLSubgroup v (Fin 2)) =>
        ((p * i.out : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ K')).subset ?_
      rintro _ ⟨s, rfl⟩
      have e : ht (p⁻¹ * s.1.1 * p) * ht (p⁻¹ * y.out) = ht (p⁻¹ * y.out) := s.2
      rw [h2] at e
      have e' : ht (p⁻¹ * s.1.1 * p) = 1 := by
        rw [← ht_inv h1, ← e, mul_left_comm, ht_inv h1, mul_one]
      refine ⟨(⟨_, (hD s.1).mem e'⟩ : IntegralGLSubgroup v (Fin 2)), (mk_out_K _ _).trans ?_⟩
      change _ = ((s.1.1 * p : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ K')
      simp [mul_assoc]
    have : Finite (stabilizer (stabilizer S (π y)) (p : GLv (Fin 2) v ⧸ K')) :=
      Finite.of_injective (fun s => (⟨s.1.1, s.2⟩ : stabilizer S (p : GLv (Fin 2) v ⧸ K')))
        fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
    exact Finite.of_equiv _ (orbitProdStabilizerEquivGroup (stabilizer S (π y)) (p : GLv (Fin 2) v ⧸ K'))
  · obtain ⟨t, h1, h2⟩ := exists_diagonal_height_eq (p⁻¹ * y.out)
    have e : (p * t)⁻¹ * g * (p * t) = p⁻¹ * g * p := by
      calc _ = t⁻¹ * (p⁻¹ * g * p * t) := by group
        _ = _ := by rw [← hp.comm h1]; group
    refine fib_zero ho hK hf hI g (p * t) (e ▸ hp) (e ▸ hn) (fun x => π x = π y) (fun x => ?_) hs
    rw [hπ, show π y = ht t from h2]
    constructor
    · intro h
      obtain ⟨z, k, hk, e⟩ := iwasawa_exists_unipotent_mul_integral_of_height_eq_one (g := t⁻¹ * (p⁻¹ * x)) (by rw [ht_mul h1.inv.2, h, ht_inv h1])
      exact ⟨z, k, hk, by rw [mul_assoc, ← e]; group⟩
    · rintro ⟨z, k, hk, rfl⟩
      rw [← mul_assoc, ht_K _ hk, mul_assoc, inv_mul_cancel_left, ht_mul h1.2, ht_nn, mul_one]
end HilbertGaloisRepresentation
