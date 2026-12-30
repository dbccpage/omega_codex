import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Group
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
open Filter
variable {p n q : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} {a m m' : LeviBlockGroup n (Af K)} {b : Bool} {w w' y : Fin n → Af K} {x g : GA K (n + 1)}

def HasBigCellCoordinates (S : Set (Pl K)) (x : GA K (n + 1)) (w : Fin n → Af K) (m : LeviBlockGroup n (Af K)) : Prop := ∃ y, part S x = part S (rad false w * levi m * rad true y)

theorem HasBigCellCoordinates.unique : HasBigCellCoordinates S x w m → HasBigCellCoordinates S x w' m' → idem S • w = idem S • w' ∧ part S m.1 = part S m'.1 ∧ part S m.2 = part S m'.2 := by
  rintro ⟨y, h⟩ ⟨y', k⟩
  simp only [h, map_mul (part S), part_rad, part_levi] at k
  rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← rad_neg, ← rad_add] at k
  simpa using (Blk.lu_factorization_unique k).2

theorem HasBigCellCoordinates.mul (h : HasBigCellCoordinates S x w m) (k : part S g = part S (rad true y * levi m')) : HasBigCellCoordinates S (x * g) w (m * m') := by
  obtain ⟨z, h⟩ := h
  refine ⟨(ad true m')⁻¹.val *ᵥ (z + y), ?_⟩
  rw [map_mul, h, k, ← map_mul, map_mul levi]
  simp only [mul_assoc, Blk.levi_rad m', mulVec_mulVec, Units.mul_inv, one_mulVec, rad_add]

theorem HasBigCellCoordinates.shift (h : HasBigCellCoordinates S x w m) (w') : HasBigCellCoordinates S (rad false w' * x) (w' + w) m :=
  h.imp fun y h => by rw [map_mul, h, ← map_mul]; simp only [rad_add, mul_assoc]

theorem unit_of_val {x : Af K} (e : ∀ v, ArtinSoluble.Z.K.Ad.val v x = 1) : IsUnit x := IsDedekindDomain.FiniteAdeleRing.isUnit_iff.2
  ⟨fun v (z : ev v x = 0) => by simpa [ArtinSoluble.Z.K.Ad.val_eq, z] using e v, .of_forall e⟩

theorem near_one (fin : S.Finite) (hq : q ≠ 0) : ∀ᶠ A : Mat K n n in 𝓝 1, (∀ v ∉ S, A.map (ev v) = 1) → ∃ g ∈ cong q K n, g.val = A := by
  have h1 : ∀ᶠ A : Mat K n n in 𝓝 1, ∀ v ∈ S, ArtinSoluble.Z.K.Ad.val v A.det = 1 := fin.eventually_all.2 fun v _ => by
    have := (((ArtinSoluble.Z.K.Ad.continuous_ev v).comp continuous_id.matrix_det).tendsto (1 : Mat K n n)).eventually (Valued.locally_const (by simp))
    simpa [ArtinSoluble.Z.K.Ad.val_eq] using this
  have h2 : ∀ᶠ A : Mat K n n in 𝓝 1, ∀ i j, A.adjugate i j ∈ integralFiniteAdeles₈ K := eventually_all.2 fun i => eventually_all.2 fun j =>
    ((continuous_id'.matrix_adjugate.matrix_elem i j).tendsto (1 : Mat K n n)).eventually_mem (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.mem_nhds (by simp [one_apply, ite_mem]))
  have c : Continuous fun (A : Mat K n n) (i : Fin n × Fin n) => A i.1 i.2 := by fun_prop
  have h3 := (c.tendsto 1).eventually_mem ((ArtinSoluble.Z.K.Ad.hasBasis_box _).mem_of_mem hq)
  filter_upwards [h1, h2, h3] with A h1 h2 h3 h
  have e (v) : ArtinSoluble.Z.K.Ad.val v A.det = 1 := by
    by_cases i : v ∈ S
    · exact h1 v i
    · simp [ArtinSoluble.Z.K.Ad.val_eq, RingHom.map_det, h v i]
  obtain ⟨u, hu⟩ := unit_of_val e
  obtain ⟨g, rfl⟩ := (isUnit_iff_isUnit_det A).2 ⟨u, hu⟩
  refine ⟨g, mem_cong_box.2 ⟨fun i j => ?_, h3⟩, rfl⟩
  rw [coe_units_inv, inv_def, ← hu, Ring.inverse_unit, Matrix.smul_apply, smul_eq_mul]
  exact (integralFiniteAdeles₈ K).mul_mem (fun v => by rw [map_units_inv, hu, e, inv_one]) (h2 i j)

theorem iwahori (fin : S.Finite) : ∃ (w : GA K (n + 1) → _) (m : _ → LeviBlockGroup n (Af K)), (∀ᶠ k in 𝓝 1, HasBigCellCoordinates S k (w k) (m k)) ∧ Tendsto w (𝓝 1) (𝓝 0) ∧ Tendsto m (𝓝 1) (𝓝 1) := by
  have t : Tendsto (part S) (𝓝 (1 : GA K (n + 1))) (𝓝 1) := (continuous_part S).tendsto' _ _ (map_one _)
  have h (q) (hq : q ≠ 0) : ∀ᶠ k : GA K (n + 1) in 𝓝 1, ∃ g ∈ cong q K n, g.val = (part S k).val.submatrix Fin.castSucc Fin.castSucc := by
    have := ((Units.continuous_val.matrix_submatrix Fin.castSucc Fin.castSucc).tendsto' _ 1 (submatrix_one _ (Fin.castSucc_injective n))).comp t
    refine (this.eventually (near_one fin hq)).mono fun k h => h fun v i => ?_
    rw [Function.comp_apply, ← submatrix_map, map_part, if_neg i, submatrix_one _ (Fin.castSucc_injective n)]
  obtain ⟨w, e⟩ := ((h 1 one_ne_zero).mono fun k ⟨g, _, e⟩ => Blk.exists_lu_factorization (g := part S k) ⟨g, e⟩).choice
  obtain ⟨m, e⟩ := e.choice
  have t1 : Tendsto (fun k => (m k).1) (𝓝 1) (𝓝 1) := hasBasis_cong.tendsto_right_iff.2 fun q hq => by
    filter_upwards [e, h q hq] with k ⟨y, e⟩ ⟨g, i, j⟩
    rwa [show (m k).1 = g from Units.ext (Matrix.ext fun _ _ => by simp [j, e, mul_apply, Fin.sum_univ_castSucc])]
  have t2 : Tendsto w (𝓝 1) (𝓝 0) := by
    have c : Continuous fun z : GA K (n + 1) × GA K n => fun i : Fin n => (z.1 * levi (z.2⁻¹, 1)).val (.last n) i.castSucc :=
      continuous_pi fun i => (Units.continuous_val.comp (by fun_prop)).matrix_elem _ _
    refine ((c.tendsto' (1, 1) 0 (by funext; simp)).comp (t.prodMk_nhds t1)).congr' (e.mono fun k ⟨y, e⟩ => funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [e, mul_assoc (rad _ _), Blk.levi_rad, mul_assoc, mul_assoc, ← map_mul]
    simp [mul_apply, Fin.sum_univ_castSucc, -map_mul, one_apply]
  refine ⟨w, m, e.mono fun k ⟨y, e⟩ => ⟨y, by rw [← e, part_part, Set.inter_self]⟩, t2, t1.prodMk_nhds (hasBasis_cong.tendsto_right_iff.2 fun q hq => ?_)⟩
  have := (((continuous_rad false).tendsto' _ _ (rad_zero _)).comp t2).inv.mul t
  rw [inv_mul_cancel] at this
  filter_upwards [e, hasBasis_cong.tendsto_right_iff.1 this q hq] with k ⟨y, e⟩ i
  rw [e, mul_assoc, Function.comp_apply, inv_mul_cancel_left, Blk.levi_rad] at i
  exact (par_mem_cong.1 i).2.2

variable (X S χ) in
def fac : LeviBlockGroup n (Af K) →* Rˣ := .mk' (fun m => (χ * eps p X.P R ^ n)⁻¹ (part S (X.cls m.2)) * eps p X.P R (X.cls m.1)) fun _ _ => by
  simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; exact mul_mul_mul_comm ..

theorem fac_apply : fac X S χ m = (χ * eps p X.P R ^ n)⁻¹ (part S (X.cls m.2)) * eps p X.P R (X.cls m.1) := rfl

theorem eps_part {T} (l : T ⊆ S) (u) : eps p T R (part S u) = eps p T R u := by simp [eps, part_part, Set.inter_eq_left.2 l]

theorem chart_comb (r : R) (F G : _ → W) : chart X S χ a (r • F + G) = r • chart X S χ a F + chart X S χ a G := by
  funext x
  simp only [chart, Pi.add_apply, Pi.smul_apply]
  split_ifs
  · rw [smul_add, smul_comm r]
  · simp

@[simp] theorem chart_zero : (chart X S χ a fun _ => (0 : W)) = 0 := by funext; simp only [chart, smul_zero, dite_eq_ite, ite_self, Pi.zero_apply]

theorem chart_ne {F : _ → W} (h : chart X S χ a F x ≠ 0) : (levi a)⁻¹ * x ∈ lat p _ S ∧ ∃ w m, HasBigCellCoordinates S x w m ∧ F (m.1, w) ≠ 0 := by
  obtain ⟨e, k⟩ := dite_ne_right_iff.1 h
  have k := right_ne_zero_of_smul k
  obtain ⟨l, y, j⟩ := e.choose_spec
  generalize e.choose = z at j k
  exact ⟨l, z.1, (mix S (z.2.1, a.1), z.2.2), ⟨y, by simp [j, part_levi, mix_eq, part_part]⟩, k⟩

variable {H : Hyp n R X S} {F : GA K n × (Fin n → Af K) → H.W}

theorem chart_eq (hw : wild p K ⊆ S) (i : F ∈ tens a H) (h : HasBigCellCoordinates S x w m) :
    chart X S χ a F x = if (levi a)⁻¹ * x ∈ lat p _ S then (fac X S χ m : R) • F (mix S (m.1, a.1), w) else 0 := by
  split_ifs with l
  swap; exact by_contra fun k => l (chart_ne k).1
  unfold chart
  split_ifs with e
  swap; exact (e ⟨(w, m), l, h⟩).elim
  obtain ⟨u, v, t⟩ := h.unique e.choose_spec.2
  generalize e.choose = z at u v t
  rw [fac_apply, ← eps_part (side_le X hw) (X.cls m.1), ← cls_part, ← cls_part, mix_eq, v, t, ← mix_eq, cls_part, cls_part, eps_part (side_le X hw),
    congrFun ((mem_tens.1 i).1.congr u)]

theorem chart_orbit (hw : wild p K ⊆ S) (i : F ∈ tens a H) (χ : (Af K)ˣ →* Rˣ) (x) : ∃ (c : R) (z : GA K n) (w : _), chart X S χ a F x = c • F (z, w) ∧
    ∀ g ∈ lat p _ S, ∀ y m, part S g = part S (rad true y * levi m) → chart X S χ a F (x * g) = (fac X S χ m : R) • c • F (z * part S m.1, w) := by
  by_cases h : (levi a)⁻¹ * x ∈ lat p _ S ∧ ∃ w m, HasBigCellCoordinates S x w m
  · obtain ⟨l, w, m, h⟩ := h
    refine ⟨_, _, _, (chart_eq hw i h).trans (if_pos l), fun g k y m' e => ?_⟩
    rw [chart_eq hw i (h.mul e), ← mul_assoc, if_pos (mul_mem l k), map_mul, mul_comm, Units.val_mul, mul_smul]
    congr 4; exact ga_ext fun v => by by_cases j : v ∈ S <;> simp [j]
  · refine ⟨0, 1, 0, ?_, fun g k y m' e => ?_⟩ <;> simp only [zero_smul, smul_zero] <;> by_contra z <;> obtain ⟨l, w, m, c, -⟩ := chart_ne z
    · exact h ⟨l, w, m, c⟩
    · have := c.mul (g := g⁻¹) (by rw [map_inv, e, ← map_inv, Blk.par_inv])
      rw [mul_inv_cancel_right] at this
      exact h ⟨by rwa [← mul_assoc, mul_mem_cancel_right k] at l, _, _, this⟩

theorem chart_rad (hw : wild p K ⊆ S) (i : F ∈ tens a H) : chart X S χ a F (x * part S (rad true y)) = chart X S χ a F x := by
  obtain ⟨c, z, w, e, k⟩ := chart_orbit hw i χ x
  rw [e, k _ (Lat.part_mem _) y 1 (by simp [part_part])]; simp

theorem chart_cong (hw : wild p K ⊆ S) (i : F ∈ tens a H) (h : g ∈ cong p K _) : chart X S χ a F (x * part Sᶜ g) = chart X S χ a F x := by
  obtain ⟨c, z, w, e, k⟩ := chart_orbit hw i χ x
  rw [e, k _ (Lat.of_cong (part_mem_cong _ h)) 0 1 (by simp [part_part])]; simp

theorem tens_smooth (i : F ∈ tens a H) : ∀ᶠ k in 𝓝 1, ∀ x w, F (k * x, w) = F (x, w) := by
  induction i using Submodule.span_induction with
  | mem _ h => obtain ⟨f, i, φ, -, rfl⟩ := h; exact i.1.2.2.1.mono fun _ h => by simp [h]
  | zero => simp
  | add _ _ _ _ h k => filter_upwards [h, k] with _ h k; simp [h, k]
  | smul r _ _ h => exact h.mono fun _ h => by simp [h]

theorem chart_smooth (h : H.Ok χ) (i : F ∈ tens a H) : ∀ᶠ k in 𝓝 1, ∀ x, chart X S χ a F (k * x) = chart X S χ a F x := by
  suffices ∀ᶠ k in 𝓝 1, ∀ x, chart X S χ a F x ≠ 0 → chart X S χ a F (k * x) = chart X S χ a F x by
    filter_upwards [this, (continuous_inv.tendsto' _ _ inv_one).eventually this] with k u v x
    have u := u x
    have v := v (k * x)
    rw [inv_mul_cancel_left] at v
    by_contra z
    exact z ((not_not.1 (mt v (Ne.symm z))).trans (not_not.1 (mt u z)).symm)
  have sm := (mem_tens.1 i).1.smooth
  obtain ⟨ψ, sc, e⟩ := (mem_tens.1 i).1
  obtain ⟨ω, μ, co, t1, t2⟩ := iwahori (n := n) h.lev.finite
  have f : ∀ᶠ m : LeviBlockGroup n (Af K) in 𝓝 1, fac X S χ m = 1 := by
    have c1 : Continuous fun m : LeviBlockGroup n (Af K) => X.cls m.1 := (continuous_cls X).comp continuous_fst
    have c2 : Continuous fun m : LeviBlockGroup n (Af K) => X.cls m.2 := (continuous_cls X).comp continuous_snd
    filter_upwards [((h.smooth 0).comp_continuous c2).eventually_eq 1, ((eps_smooth X.P h.nil).comp_continuous c2).eventually_eq 1,
      ((eps_smooth X.P h.nil).comp_continuous c1).eventually_eq 1] with m
    simp +contextual [fac_apply, eps_part (side_le X h.lev.wild)]
  have : ∀ᶠ k in 𝓝 1, ∀ w ∈ tsupport ψ, ∀ x m, HasBigCellCoordinates S x w m → chart X S χ a F (k * x) = chart X S χ a F x := by
    refine sc.2.eventually_forall_of_forall_eventually fun w₀ _ => ?_
    have t : Tendsto (fun z : GA K (n + 1) × _ => (rad false z.2)⁻¹ * (z.1 * rad false z.2)) (𝓝 (1, w₀)) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have ts := continuous_snd.tendsto ((1 : GA K (n + 1)), w₀)
    filter_upwards [t.eventually co, (t2.comp t).eventually f, (ts.add (t1.comp t)).eventually (sm.eventually_eq _), ts.eventually (sm.eventually_eq _),
      (((continuous_part S).tendsto' _ _ (map_one _)).comp (t2.comp t).fst_nhds).eventually (tens_smooth i),
      (continuous_fst.tendsto (1, w₀)).eventually (Lat.eventually (p := p) (S := S) (levi a))] with ⟨k, w⟩
    simp only [Function.comp_apply, add_zero]
    generalize ω _ = w₁, μ _ = m₁
    rintro co f u u' v l x m ⟨y, c⟩
    have c' : HasBigCellCoordinates S (k * x) (w + w₁) (m₁ * m) := ((co.shift w).mul (congrArg (part S) (Blk.levi_rad m y))).imp fun _ j => by
      rw [← j, map_mul, c, ← map_mul, mul_inv_cancel_left]; simp only [mul_assoc]
    have : mix S ((m₁ * m).1, a.1) = part S m₁.1 * mix S (m.1, a.1) := ga_ext fun v => by by_cases j : v ∈ S <;> simp [j]
    rw [chart_eq h.lev.wild i c', chart_eq h.lev.wild i ⟨y, c⟩, map_mul, f, one_mul, this, v, congrFun u, congrFun u']
    exact if_congr (l x) rfl rfl
  refine this.mono fun k j x z => ?_
  obtain ⟨-, w, m, c, z⟩ := chart_ne z
  exact j (idem S • w) (subset_tsupport _ fun u => z ((congrFun₂ e w _).trans (congrFun u _))) x m (c.imp fun y c => by simp [c, part_rad, smul_smul])

theorem chart_mem (h : H.Ok χ) (i : F ∈ tens a H) : chart X S χ a F ∈ coef S (cong p K _) (X.ind S H.π χ) := by
  have hw := h.lev.wild
  refine ⟨fun x y => ?_, fun _ u _ => chart_cong hw i u, chart_smooth h i, (part Sᶜ (levi a) * ·) '' cong p K (n + 1), isCompact_cong.image (by fun_prop),
    fun x k => by_contra fun z => k ⟨_, Lat.mem.1 (chart_ne z).1, by simp⟩⟩
  obtain ⟨c, z, w, e, k⟩ := chart_orbit hw i χ (x * part S y)
  have k (m) := k _ (Lat.part_mem (levi m)) 0 m (by simp [part_part])
  simp only [map_mul (part S), part_part, Set.inter_self, ← mul_assoc, chart_rad hw i, k, e, fac_apply, map_one, mul_one, one_mul, implies_true, true_and]
  convert H.π.smul_mem c (((mem_tens.1 i).2 w).1.1 z)
  simp [smul_smul]

end ArtinAllFields.Zeta.ParabolicAmalgam
