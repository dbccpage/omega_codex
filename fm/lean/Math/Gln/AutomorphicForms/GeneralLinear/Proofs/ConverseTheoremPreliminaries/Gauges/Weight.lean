import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.Bounds

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerRestrictionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

open scoped Classical Matrix.Norms.Operator in
theorem near_cut (hb : AdeleComponentProperties k) {T : Finset (Pl k)} (f : Ad k) (hf : f * f = f) (hf0 : pinf f = 0)
    (hv : ∀ v, (v ∈ T → pv v f = 1) ∧ (v ∉ T → pv v f = 0)) (M : (Ad k)ˣ) (y : G k m) (hy : Near Set.univ 1 M y) :
    Near (↑T) 0 M (idempotentCutGL f hf y) := by
  refine ⟨?_, fun v hvT => gv_kG_of_pv_eq_zero f hf v ((hv v).2 hvT) y, fun v => ?_⟩
  · rw [ginf_kG_of_pinf_eq_zero f hf hf0, Units.val_one, sub_self, norm_zero]
  · by_cases hvT : v ∈ T
    · rw [gv_kG_of_pv_eq_one f hf v ((hv v).1 hvT)]; exact hy.2.2 v
    · rw [gv_kG_of_pv_eq_zero f hf v ((hv v).2 hvT)]
      refine ⟨(KO v m).one_mem, fun a b => ?_⟩
      rw [Units.val_one, sub_self]; simp

theorem cut_key (hb : AdeleComponentProperties k) {T : Finset (Pl k)} {c : k} {a : G k m → ℂ} (ha : IsWhittakerTypeWeight T c a) (f : Ad k) (hf : f * f = f)
    (hf0 : pinf f = 0) (hv : ∀ v, (v ∈ T → pv v f = 1) ∧ (v ∉ T → pv v f = 0)) (M : (Ad k)ˣ) (hlev : Lev (↑T) M a)
    (g y : G k m) (hy : Near Set.univ 1 M y) : a (g * y) = a g := by
  rw [← hlev _ g (near_cut hb f hf hf0 hv M y hy)]
  refine ha.dep _ _ (fun v hvT => ?_)
  rw [map_mul, map_mul, gv_kG_of_pv_eq_one f hf v ((hv v).1 hvT)]

theorem loc_const {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H] {Y : Type} [TopologicalSpace Y] (F : H → Y)
    (h : {x : H | ∀ g, F (g * x) = F g} ∈ 𝓝 1) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  have hc : Tendsto (fun g : H => g0⁻¹ * g) (𝓝 g0) (𝓝 1) := by
    have := (continuous_const_mul g0⁻¹).tendsto g0
    rwa [inv_mul_cancel] at this
  have : ∀ᶠ g in 𝓝 g0, F g = F g0 := (hc.eventually h).mono fun g hg => by
    have := hg g0
    rwa [mul_inv_cancel_left] at this
  exact (continuousAt_const (y := F g0)).congr (this.mono fun g hg => hg.symm)

theorem a_cont (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) {T : Finset (Pl k)} {c : k} {a : G k m → ℂ} (ha : IsWhittakerTypeWeight T c a) :
    Continuous a := by
  obtain ⟨e, f, he, hf, -, -, -, hf0, hv⟩ := idem_exists hb T
  obtain ⟨M, -, hlev⟩ := ha.lev
  have hv' : ∀ v, (v ∈ T → pv v f = 1) ∧ (v ∉ T → pv v f = 0) := fun v =>
    ⟨fun h => ((hv v).1 h).2, fun h => ((hv v).2 h).2⟩
  exact loc_const a (Filter.mem_of_superset (hc.opn 1 M one_pos) fun y hy g => cut_key hb ha f hf hf0 hv' M hlev g y hy)

theorem a_bd (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hpsi : ∀ x : Ad k, ‖psi x‖ = 1) {T : Finset (Pl k)} {c : k}
    {a : G k m → ℂ} (ha : IsWhittakerTypeWeight T c a) : ∃ A, 0 ≤ A ∧ ∀ g, ‖a g‖ ≤ A := by
  obtain ⟨e, f, he, hf, -, -, -, hf0, hv⟩ := idem_exists hb T
  obtain ⟨Cp, hK, hcp⟩ := ha.cpt
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (a_cont hb hc ha).norm.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun g => ?_⟩
  by_cases h0 : a g = 0
  · rw [h0, norm_zero]; exact le_max_right _ _
  obtain ⟨y, x, hx, hy, hgv⟩ := hcp g h0
  have e1 : a g = a (idempotentCutGL f hf y * x) :=
    ha.dep _ _ (fun v hvT => by rw [hgv v hvT, map_mul, map_mul, gv_kG_of_pv_eq_one f hf v ((hv v).1 hvT).2])
  have hon : IsTrivialOffPlaces T (idempotentCutGL f hf y) := ⟨ginf_kG_of_pinf_eq_zero f hf hf0 y, fun v hvT => gv_kG_of_pv_eq_zero f hf v ((hv v).2 hvT).2 y⟩
  rw [e1, ha.eqv _ _ (unipotent_idempotentCut f hf y hy) hon, norm_mul, hpsi, one_mul]
  exact le_trans (by simpa using hA x hx) (le_max_left _ _)

theorem a_supp (hb : AdeleComponentProperties k) (hmv : ∀ v : Pl k, MatApi (v.adicCompletion k) m) {T : Finset (Pl k)} {c : k}
    {a : G k m → ℂ} (ha : IsWhittakerTypeWeight T c a) :
    ∃ R, 1 ≤ R ∧ ∀ (C : ℝ) (y : G k m) t o, Uni y → o ∈ (BoundedEntriesSet₂ C : Set (G k m)) → a (y * dg t * o) ≠ 0 →
      ∀ v ∈ T, ∀ j, ‖pv v (t j).val‖ ≤ R ∧ ‖pv v ((t j)⁻¹).val‖ ≤ R := by
  obtain ⟨Cp, hK, hcp⟩ := ha.cpt
  obtain ⟨R1, hR1⟩ := cpt_bound hb T Cp hK
  refine ⟨max 1 (m * R1), le_max_left _ _, fun C y t o hy ho h0 v hvT j => ?_⟩
  obtain ⟨y1, x, hx, hy1, hgv⟩ := hcp _ h0
  have he : gv v y * dg (fun j => Units.map (pv v).toMonoidHom (t j)) * gv v o = gv v y1 * gv v x := by
    rw [← localComponent_diagonal, ← map_mul, ← map_mul, ← map_mul, hgv v hvT]
  have hxb : ∀ a b, ‖(gv v x).val a b‖ ≤ R1 ∧ ‖(gv v x).inv a b‖ ≤ R1 := fun a b => by
    rw [localComponent_val₃, localComponent_inv₂]; exact hR1 x hx v hvT a b
  have := t_bound (hmv v) _ _ _ _ _ R1 (unipotent_localComponent_of_unipotent v y hy) (unipotent_localComponent_of_unipotent v y1 hy1) (norm_gv_entries_le_one_of_mem_Om o ho v) hxb he j
  have c1 : ((Units.map (pv v).toMonoidHom (t j) : (v.adicCompletion k)ˣ) : v.adicCompletion k) = pv v (t j).val := rfl
  have c2 : (((Units.map (pv v).toMonoidHom (t j))⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k) =
      pv v ((t j)⁻¹).val := by rw [← map_inv]; rfl
  rw [c1, c2] at this
  exact ⟨le_trans this.1 (le_max_right _ _), le_trans this.2 (le_max_right _ _)⟩

open scoped Classical in
theorem blockEmbed_mem_boundedSet (hm1 : MatApi (Ad k) (m + 1)) {C : ℝ} (o : G k m) (ho : o ∈ (BoundedEntriesSet₂ C : Set (G k m))) :
    up m.le_succ o ∈ (BoundedEntriesSet₂ (max (max C ‖pinf (1 : Ad k)‖) 0) : Set (G k (m + 1))) := by
  have hbx : ∀ x : Ad k, x ∈ box C → x ∈ box (max (max C ‖pinf (1 : Ad k)‖) 0) := fun x hx =>
    ⟨le_trans hx.1 (le_trans (le_max_left _ _) (le_max_left _ _)), hx.2⟩
  have hd : ∀ i j : Fin (m + 1), (if i = j then 1 else 0 : Ad k) ∈ box (max (max C ‖pinf (1 : Ad k)‖) 0) := by
    intro i j; split_ifs
    · exact ⟨le_trans (le_max_right _ _) (le_max_left _ _), fun v => by simp⟩
    · exact ⟨by simp, fun v => by simp⟩
  intro i j
  rw [up_val hm1, up_inv hm1]
  by_cases h1 : i.val < m ∧ j.val < m
  · rw [dif_pos h1, dif_pos h1]; exact ⟨hbx _ (ho _ _).1, hbx _ (ho _ _).2⟩
  · rw [dif_neg h1, dif_neg h1]; exact ⟨hd i j, hd i j⟩

theorem prod_cast (F : Fin (m + 1) → ℝ) : ∏ i : Fin (m + 1) with i.val + 1 < m + 1, F i = ∏ i : Fin m, F i.castSucc := by
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, if_neg (by simp), mul_one]
  exact Finset.prod_congr rfl fun i _ => if_pos (by simp)

section gen
variable {R : Type} [CommRing R]
def ext1 (t : Fin m → Rˣ) : Fin (m + 1) → Rˣ := fun j => if hj : j.val < m then t ⟨j, hj⟩ else 1

theorem rt_ext1_castSucc (t : Fin m → Rˣ) (i : Fin m) : rt (ext1 t) i.castSucc = rt t i := by
  unfold rt ext1
  by_cases h : i.val + 1 < m
  · simp [h]
  · simp [h]
end gen
