import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.IdeleImageAtoms
import Gln.GaussianModel.AllRanks.Column.Level
import Gln.GaussianModel.AllRanks.Limit.Fibres

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Grand.Series.Twist
open Filter Topology 𝔸 Set Limit NumberField IsDedekindDomain
open GaussianFoundations.Ideles (Adele Idele Place arch ev)

variable {n : ℕ} [HasField n]

variable (n) in
abbrev FinIdele := {a : Idele (Fld n) // arch a.1 = 1}

theorem valuation_le {v : Place (Fld n)} {x y : Fld n} (h : FinitePlace.mk v x ≤ FinitePlace.mk v y) : v.valuation _ x ≤ v.valuation _ y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le.1 h

theorem frequently_near (a : Idele (Fld n)) (v : Place (Fld n)) : ∃ᶠ e in 𝓝 1, ∃ x, (finiteGL (multGL n x * (ideleGL n a)⁻¹)).1 = e ∧
    FinitePlace.mk v x.1 = ‖ev v a.1‖ ∧ ∀ w, FinitePlace.mk w x.1 ≤ ‖ev w a.1‖ := by
  have t : Tendsto (· * a⁻¹.1) (𝓝 a.1) (𝓝 1) := (continuous_mul_const _).tendsto' _ _ a.mul_inv
  have pos := norm_pos_iff.2 (a.isUnit.map (ev v)).ne_zero
  refine ((((continuous_adeleMulMatrix n).matrix_map continuous_snd).tendsto' 1 1 (by simp)).comp t).frequently <|
    ((mem_closure_iff_frequently.1 (Restrict.dense_both a.1)).and_eventually ((t.eventually_mem (GaussianFoundations.Ideles.isOpen_integral.mem_nhds (one_mem _))).and
      (((GaussianFoundations.Ideles.continuous_ev v).tendsto a.1).eventually (eventually_norm_sub_lt _ pos)))).mono ?_
  rintro _ ⟨⟨y, rfl⟩, i, l⟩
  have e (w) : FinitePlace.mk w y.2 = ‖ev w (Restrict.both _ y)‖ := by rw [Restrict.ev_both]; rfl
  have eq : FinitePlace.mk v y.2 = ‖ev v a.1‖ := by
    rw [e, ← sub_add_cancel (ev v (Restrict.both _ y)) (ev v a.1), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le]
  refine ⟨.mk0 y.2 ((map_ne_zero (FinitePlace.mk v)).1 (eq.trans_ne pos.ne')), Matrix.ext fun i j => ?_, eq, fun w => ?_⟩
  · rw [← ideleGL_diag, ← map_inv, ← map_mul]
    change ((ideleGL n _).1 i j).2 = _
    rw [val_ideleGL]
    exact Column.snd_adeleMulMatrix (a := algebraMap _ _ y.2 * a⁻¹.1) (b := Restrict.both _ y * a⁻¹.1) (fun w => by simp only [map_mul, Restrict.ev_both]; rfl) i j
  · rw [Units.val_mk0, e, ← a.inv_mul_cancel_right (Restrict.both _ y), map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (i w)

theorem finite_norm_ne (a : Idele (Fld n)) : (Function.mulSupport fun v => ‖ev v a.1‖).Finite :=
  (a.1.2.2.and a⁻¹.1.2.2).subset fun v ne ⟨x, y⟩ => ne <| by
    have u : ‖ev v a.1‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 x
    have w : ‖ev v a⁻¹.1‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 y
    have : ‖ev v a.1‖ * ‖ev v a⁻¹.1‖ = 1 := by rw [← norm_mul, ← map_mul, a.mul_inv, map_one, norm_one]
    exact u.antisymm (by nlinarith [norm_nonneg (ev v a.1)])

theorem exists_twister (a : FinIdele n) : ∃ T : Twister n, T.A = ideleGL n a.1 ∧ ∀ v, FinitePlace.mk v (T.gen v).1 = ‖ev v a.1.1‖ := by
  obtain ⟨x, f, e⟩ : ∃ x : Place (Fld n) → (Fld n)ˣ, (range x).Finite ∧ ∀ v, FinitePlace.mk v (x v).1 = ‖ev v a.1.1‖ ∧ ∀ w, FinitePlace.mk w (x v).1 ≤ ‖ev w a.1.1‖ := by
    choose _ x _ e l using fun v => (frequently_near a.1 v).exists
    obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty (Place (Fld n))
    · exact ⟨x, finite_range x, isEmptyElim⟩
    refine ⟨fun v => if FinitePlace.mk v (x o).1 = ‖ev v a.1.1‖ then x o else x v,
      ((((finite_norm_ne a.1).union (finite_norm_ne (GaussianFoundations.Ideles.diag (x o)))).image x).insert (x o)).subset (range_subset_iff.2 fun v => ?_), fun v => ?_⟩ <;>
      beta_reduce <;> split_ifs with h
    exacts [.inl rfl, .inr ⟨v, not_and_or.1 fun k => h (k.2.trans k.1.symm), rfl⟩, ⟨h, l o⟩, ⟨e v, l v⟩]
  refine ⟨⟨ideleGL n a.1, ideleGL_mem n _, Units.ext (Matrix.ext fun i j => ?_), x, f, fun v w => valuation_le (((e w).2 v).trans (e v).1.ge), fun v => ?_⟩, rfl, fun v => (e v).1⟩
  · change ((ideleGL n _).1 i j).1 = _
    rw [val_ideleGL]
    exact (Column.fst_adeleMulMatrix a.1.1 i j).trans (congrFun₂ (show (Restriction.arch n).scal (arch a.1.1) = 1 by rw [a.2, map_one]) i j)
  · exact (frequently_near a.1 v).mono fun _ => .imp fun _ => .imp_right fun h =>
      (valuation_le (h.1.trans (e v).1.symm).le).antisymm (valuation_le (h.1.trans (e v).1.symm).ge)

def twister (a : FinIdele n) : Twister n := (exists_twister a).choose

theorem twister_A (a : FinIdele n) : (twister a).A = ideleGL n a.1 := (exists_twister a).choose_spec.1

theorem fibre_eq (a : FinIdele n) (c : Chain n) : (twister a).fibre c = ∑ v ∈ (finite_norm_ne a.1).toFinset, Real.log ‖ev v a.1.1‖ * c.zFin v := by
  rw [Finset.sum_eq_single c.prime (fun v _ h => by rw [c.zFin_of_ne h, mul_zero]) (by simp +contextual), Twister.fibre, twister,
    (exists_twister a).choose_spec.2, mul_comm]

attribute [irreducible] twister

variable {P : Type} [Setting n P]

theorem tame_fibre (a : FinIdele n) : Tame fun p : P => (twister a).fibre (chain p) := by
  simp only [fibre_eq]; exact .sum fun v _ => (tame_zFin v).smul (Real.log ‖ev v a.1.1‖)

theorem cls_fibre (a : FinIdele n) : cls (fun p : P => (twister a).fibre (chain p)) = (Real.log (GaussianFoundations.Ideles.inorm a.1) / fdeg n : ℂ) • cls (z : P → ℝ) := by
  have e : GaussianFoundations.Ideles.inorm a.1 = ∏ᶠ v, ‖ev v a.1.1‖ := by
    have : a.1.1.1 = 1 := (InfiniteAdeleRing.ringEquiv_mixedSpace (Fld n)).injective (a.2.trans (map_one _).symm)
    exact (congrArg (· * _) (Finset.prod_eq_one fun w _ => by rw [show (GaussianFoundations.Ideles.inf w a.1).1 = 1 from congrFun this w, norm_one, one_pow])).trans (one_mul _)
  simp only [fibre_eq]
  rw [cls_sum fun v _ => by exact (tame_zFin v).smul (Real.log ‖ev v a.1.1‖), e, finprod_eq_prod _ (finite_norm_ne a.1),
    Real.log_prod fun v _ => norm_ne_zero_iff.2 (a.1.isUnit.map (ev v)).ne_zero, Complex.ofReal_sum, Finset.sum_div, Finset.sum_smul]
  exact Finset.sum_congr rfl fun v _ => by rw [cls_real_mul, cls_zFin, smul_smul, div_eq_mul_inv]

end Grand.Series.Twist
