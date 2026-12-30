import Gln.GaussianModel.AllRanks.CuspForms.Operations
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Main
import Gln.GaussianModel.Foundations.Hecke.Characters

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology

section
variable {K : Type} [Field K] [NumberField K] {v : Place K}
open scoped Classical

theorem coe_atFin (u) : (atFin v u).1 = 1 + adeleAt v (u.1 - 1) :=
  Adele.ext ((arch_eq_one_iff.2 fun _ => inf_atFin u).trans (by simp)) fun w => by
    obtain rfl | ne := eq_or_ne w v
    · rw [ev_atFin_self]; simp
    · rw [ev_atFin_other ne]; simp [ne]

theorem continuous_atFin : Continuous (atFin v) :=
  have : Continuous fun u => (atFin v u).1 := by simp only [coe_atFin]; fun_prop
  Units.continuous_iff.2 ⟨this, by simpa only [← map_inv] using this.comp' continuous_inv⟩

theorem fin_prod_atFin (T : Finset (Place K)) (x : Idele K) : fin v (∏ w ∈ T, atFin w (fin w x)) = if v ∈ T then fin v x else 1 := by
  rw [map_prod, ← Finset.prod_ite_eq T v fun _ => fin v x]
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain rfl | ne := eq_or_ne v w
  · rw [fin_self, ite_eq_left rfl]
  · rw [fin_ne ne, ite_eq_right ne]

theorem mem_of_atFin_mem {H : Subgroup (Idele K)} (c : IsClosed (H : Set (Idele K))) (S : Finset (Place K)) (r : ∀ a, GaussianFoundations.Ideles.diag a ∈ H)
    (l : ∀ v ∉ S, ∀ u, atFin v u ∈ H) (x) : x ∈ H := by
  have away (x : Idele K) (a : ∀ w, inf w x = 1) (b : ∀ v ∈ S, fin v x = 1) : x ∈ H := by
    obtain ⟨U, u⟩ := (eventually_cofinite.1 (eventually_unit x)).exists_finset
    have : Tendsto (fun T : Finset _ => (∏ w ∈ T ∪ U, atFin w (fin w x)) / x) atTop (𝓝 1) := by
      refine GaussianFoundations.Ideles.tendsto_one (fun T w => by simp [a]) (fun T v => ?_) fun v =>
        tendsto_const_nhds.congr' ((eventually_ge_atTop {v}).mono fun T m => ?_)
      · rw [map_div, fin_prod_atFin]
        split_ifs with m
        · simp
        · simpa using (u v).not.1 fun h => m (by simp [h])
      · beta_reduce
        rw [map_div, fin_prod_atFin, ite_eq_left (by simp_all)]; simp
    refine c.mem_of_tendsto (by simpa only [div_mul_cancel, one_mul] using this.mul_const x) (.of_forall fun T => H.prod_mem fun v _ => ?_)
    by_cases m : v ∈ S
    exacts [by simp [b v m], l v m _]
  let π (x : Idele K) := (∏ w, atInf w (inf w x)) * ∏ v ∈ S, atFin v (fin v x)
  have same (x) : π x ∈ H ↔ x ∈ H := by
    refine (H.mul_mem_cancel_left (away (x / π x) (fun w => ?_) fun v m => ?_)).symm.trans (by rw [div_mul_cancel])
    · rw [map_div, map_mul, map_prod, Fintype.prod_eq_single w fun _ ne => inf_ne ne.symm _]; simp
    · rw [map_div, map_mul, fin_prod_atFin]; simp [m]
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  have (k : ℕ) : ∃ a, (∀ w, dist (inf w x).1 (inf w (GaussianFoundations.Ideles.diag a)).1 < 1 / (k + 1)) ∧
      ∀ v ∈ S, dist (fin v x).1 (fin v (GaussianFoundations.Ideles.diag a)).1 < 1 / (k + 1) := by
    obtain ⟨a, p, q⟩ := exists_near S x (lt_min (k.one_div_pos_of_nat (α := ℝ)) (inf w₀ x).norm_pos)
    simp only [lt_min_iff] at p q
    exact ⟨.mk0 a fun z => (p w₀).2.ne (by rw [z, map_zero, dist_zero_right]), fun w => (p w).1, fun v m => (q v m).1⟩
  choose a p q using this
  have lim {F : Type} [NormedField F] {u : ℕ → Fˣ} {y : Fˣ} (h : ∀ k, dist y.1 (u k).1 < 1 / (k + 1)) : Tendsto u atTop (𝓝 y) :=
    Units.isEmbedding_val₀.tendsto_nhds_iff.2 (tendsto_const_nhds.congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun k => (h k).le) tendsto_one_div_add_atTop_nhds_zero_nat))
  exact (same x).1 (c.mem_of_tendsto ((tendsto_finsetProd _ fun w _ => ((continuous_atInf w).tendsto _).comp (lim (p · w))).mul
    (tendsto_finsetProd _ fun v m => (continuous_atFin.tendsto _).comp (lim (q · v m)))) (.of_forall fun k => (same _).2 (r (a k))))

end

open Spectrum (centre)
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S : Finset (Place E)} {α : Place E → Fin n → ℂ} {f : GA n E → ℂ}

theorem IsForm.exchange {f' : GA n E → ℂ} (c : IsForm S α f) (d : IsForm S α f') (z g h) :
    f (centre z * g) * f' h = f g * f' (centre z * h) := by
  let H : Subgroup (Idele E) :=
    { carrier := {z | ∀ g h, f (centre z * g) * f' h = f g * f' (centre z * h)}
      one_mem' := by simp
      mul_mem' {x y} a b g h := by rw [map_mul, mul_assoc, a, b, ← mul_assoc, ← map_mul, ← map_mul, mul_comm y]
      inv_mem' {x} a g h := by 
        have := a (centre x⁻¹ * g) (centre x⁻¹ * h)
        rwa [← mul_assoc, ← mul_assoc (centre x), ← map_mul, mul_inv_cancel, map_one, one_mul, one_mul, eq_comm] at this }
  refine mem_of_atFin_mem (H := H) ?_ S (fun a g h => by rw [Spectrum.centre_diag, c.left, d.left]) (fun p o u => ?_) z g h
  · change IsClosed {z | ∀ g h, _}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun h => isClosed_eq ((c.1.1.comp' (Spectrum.continuous_centre.mul_const g)).mul_const _)
      ((d.1.1.comp' (Spectrum.continuous_centre.mul_const h)).const_mul _)
  · have (ϖ : (p.adicCompletion E)ˣ) (e : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) : ϖ ∈ H.comap (atFin p) := fun g h => by
      rw [Spectrum.apply_uniformiser (c.satake p o) e, Spectrum.apply_uniformiser (d.satake p o) e]; ring
    obtain ⟨ϖ, e⟩ := exists_uniformiser p
    obtain ⟨k, l⟩ : ∃ k : ℤ, WithZero.exp k = Valued.v u.1 := ⟨_, WithZero.exp_log (by simp)⟩
    refine ((H.comap (atFin p)).mul_mem_cancel_left (zpow_mem (this ϖ e) (k + 1))).1 (this _ ?_)
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, e, ← l, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp

variable (S α) in
theorem exists_character : ∃ ω : Idele E →ₜ* Circle, ∀ f, IsForm S α f → ∀ z g, f (Spectrum.centre z * g) = ω z * f g := by
  by_cases! h : ∀ f, IsForm S α f → ∀ g, f g = 0
  · exact ⟨1, fun f c => by simp [h f c]⟩
  obtain ⟨f, c, g, ne⟩ := h
  obtain ⟨f, rfl⟩ := c.1.exists_bounded
  obtain ⟨ω, e⟩ := Spectrum.hasCentralCharacter (φ := f) (fun z => ne (by simp [z])) fun z => ⟨f (centre z * g) / f g, DFunLike.ext _ _ fun h => by
    rw [Spectrum.rightBy_apply, ← Spectrum.commute_centre]
    exact mul_left_cancel₀ ne ((c.exchange c z g h).symm.trans (by simp [← mul_assoc, mul_div_cancel₀ _ ne]))⟩
  exact ⟨ω, fun f' d z h => mul_left_cancel₀ ne (by rw [← c.exchange d, e]; ring)⟩

variable (S α) in
theorem exists_frequency : ∃ τ : ℝ, ∀ f, IsForm S α f → ∀ t g, f (scale t * g) = Complex.exp (τ * t * .I) * f g := by
  obtain ⟨ω, e⟩ := exists_character S α
  obtain ⟨l, h⟩ := GaussianFoundations.HeckeCharacters₂.exists_linear (E := ℝ) ⟨fun t => ω (dilate E t), by simp, by simp [dilate_add]⟩ (ω.continuous.comp continuous_dilate)
  refine ⟨l 1, fun f c t g => ?_⟩
  rw [scale, e f c, show ω (dilate E t) = _ from h t, ← Complex.ofReal_mul, mul_comm _ t, ← smul_eq_mul t, ← map_smul]
  simp

theorem IsForm.norm_scale (c : IsForm S α f) (t g) : ‖f (scale t * g)‖ = ‖f g‖ := by
  obtain ⟨ω, e⟩ := exists_character S α
  simp [scale, e f c]

end Grand.Cusp
