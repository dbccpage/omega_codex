import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.BraidParahoricCosets

open NumberField IsDedekindDomain RamanujanSelberg Matrix IsUltrametricDist
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.Steinberg
namespace Braid
open GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.CompletedIntegersResidueField IsLocalRing
open GeneralLinearForms.WhittakerRays (act)
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

variable (v) in
abbrev Res := ResidueField (v.adicCompletionIntegers k)
instance : Fintype (Res v) := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by exact_mod_cast ((card_res v).trans_ne q0.ne')))
theorem card : (Fintype.card (Res v) : ℂ) = q v := by rw [← card_res, Nat.card_eq_fintype_card]; rfl
def s' (t : Res v) : v.adicCompletionIntegers k := Function.surjInv residue_surjective t
def s (t : Res v) : v.adicCompletion k := s' t
theorem s_res (t : Res v) : residue _ (s' t) = t := Function.surjInv_eq ..
theorem s_le (t : Res v) : ‖s t‖ ≤ 1 := ((adelic_analysis_basis_statement k).nrm v _).1.2 (s' t).2
theorem norm_lt_one_iff_residue_eq_zero (x : v.adicCompletionIntegers k) : ‖x.val‖ < 1 ↔ residue _ x = 0 := by
  rw [res_zero, ← not_le, ← not_le, ← norm_one (α := v.adicCompletion k), (((adelic_analysis_basis_statement k).nrm v _).2.2 _).1, map_one]
theorem q1 : (q v + 1 : ℂ) ≠ 0 := by exact_mod_cast (add_pos (q0 (v := v)) one_pos).ne'

variable {H : Type} [Group H] {j : AdicGeneralLinear v m →* H} {φ : H → ℂ} {a i : Fin m} {l : v.adicCompletion k}
theorem eps_mem (x : AdicGeneralLinear v m) : x⁻¹ * Classical.epsilon (· ∈ x • iwahoriSet₅ v m) ∈ IwahoriGroup m v :=
  (mem_leftCoset_iff x).1 (Classical.epsilon_spec (p := (· ∈ x • iwahoriSet₅ v m)) ⟨x, mem_own_leftCoset (IwahoriGroup m v).toSubmonoid x⟩)
theorem eps (h : Fix v j (iwahoriSet₅ v m) φ) (g x) : φ (g * j (Classical.epsilon (· ∈ x • iwahoriSet₅ v m))) = φ (g * j x) := by
  rw [← h _ (eps_mem x) (g * j x), mul_assoc, ← map_mul, mul_inv_cancel_left]
theorem parahoricMean_fixed_parahoric (h : Fix v j (iwahoriSet₅ v m) φ) : Fix v j (para v i) (eP v j i φ) := fun x hx g => by
  refine congrArg (· / _) (finsum_mem_eq_of_bijOn (x • ·) ⟨?_, (MulAction.injective x).injOn, ?_⟩ ?_)
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨x * y, (MinimalParahoricGroup v i).mul_mem hx hy, mul_smul ..⟩
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨_, ⟨x⁻¹ * y, (MinimalParahoricGroup v i).mul_mem ((MinimalParahoricGroup v i).inv_mem hx) hy, rfl⟩, by simp [mul_smul]⟩
  · rintro _ ⟨y, -, rfl⟩; simp only [← mul_smul, eps h]; rw [map_mul, mul_assoc]
theorem parahoricMean_fixed_iwahori (hm : 4 ≤ m) (h : Fix v j (iwahoriSet₅ v m) φ) : Fix v j (iwahoriSet₅ v m) (eP v j i φ) := fun x hx => parahoricMean_fixed_parahoric h x (I_le hm i hx)

def rp (a i : Fin m) (l : v.adicCompletion k) (o : Option (Res v)) : AdicGeneralLinear v m := o.elim 1 fun t => r a i l (s t)
theorem Root.rp_mem_parahoric (R : Root v a i l) : ∀ o, rp a i l o ∈ MinimalParahoricGroup v i
  | none => one_mem _
  | some t => R.r_J (s_le t)
theorem Root.sum (R : Root v a i l) (F : Set (AdicGeneralLinear v m) → ℂ) : ∑ᶠ C ∈ (· • iwahoriSet₅ v m) '' para v i, F C = ∑ o, F (rp a i l o • iwahoriSet₅ v m) := by
  have l0 := norm_pos_iff.2 R.l0
  have e (x y : AdicGeneralLinear v m) : x • iwahoriSet₅ v m = y • iwahoriSet₅ v m ↔ x⁻¹ * y ∈ IwahoriGroup m v := leftCoset_eq_iff (IwahoriGroup m v)
  have n (t) : rp a i l none • iwahoriSet₅ v m ≠ rp a i l (some t) • iwahoriSet₅ v m := fun h => by
    simpa [rp, R.I_iff (R.r_J (s_le t)), r_val R.ne R.l0] using (e _ _).1 h
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range (f := F)]
  · congr! 3
    refine ⟨?_, fun ⟨o, h⟩ => ⟨_, R.rp_mem_parahoric o, h⟩⟩
    rintro ⟨g, hg, rfl⟩
    rcases (R.J_le hg).1.eq_or_lt with h | h
    · have g0 : g.val a i ≠ 0 := norm_pos_iff.1 (h ▸ l0)
      have ht : ‖l * g.val i i / g.val a i‖ ≤ 1 := by rw [norm_div, norm_mul, h, mul_div_cancel_left₀ _ l0.ne']; exact (R.J_le hg).2
      let x : v.adicCompletionIntegers k := ⟨_, ((adelic_analysis_basis_statement k).nrm v _).1.1 ht⟩
      refine ⟨some (residue _ x), (e _ _).2 ((R.I_iff (mul_mem (inv_mem (R.rp_mem_parahoric _)) hg)).2 ?_)⟩
      have := (norm_lt_one_iff_residue_eq_zero (s' (residue _ x) - x)).2 (by simp [s_res])
      rw [rp, Option.elim_some, r_inv R.ne R.l0, show s _ * g.val a i - l * g.val i i = (s' (residue _ x) - x).val * g.val a i by
        simp only [x, s, AddSubgroupClass.coe_sub]; field_simp, norm_mul, h]
      exact mul_lt_of_lt_one_left l0 this
    · exact ⟨none, (e _ _).2 (by simpa [rp] using (R.I_iff hg).2 h)⟩
  · rintro (_ | t) (_ | u) h
    exacts [rfl, absurd h (n u), absurd h.symm (n t), by
      have := (R.I_iff (mul_mem (inv_mem (R.rp_mem_parahoric _)) (R.rp_mem_parahoric _))).1 ((e _ _).1 h)
      simp only [rp, Option.elim_some, r_inv R.ne R.l0, r_val R.ne R.l0] at this
      rw [mul_comm l, ← sub_mul, norm_mul, mul_lt_iff_lt_one_left l0] at this
      simpa [s_res, sub_eq_zero] using (norm_lt_one_iff_residue_eq_zero (s' t - s' u)).1 this]

variable (j a i l) in
def T : Module.End ℂ (H → ℂ) where
  toFun φ g := ∑ t, φ (g * j (r a i l (s t)))
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => (Finset.mul_sum ..).symm
theorem T_apply (g) : T j a i l φ g = ∑ t, φ (g * j (r a i l (s t))) := rfl
theorem Root.form (R : Root v a i l) (h : Fix v j (iwahoriSet₅ v m) φ) : eP v j i φ = (q v + 1 : ℂ)⁻¹ • (φ + T j a i l φ) := funext fun g => by
  rw [eP, R.sum]; simp [eps h, rp, T_apply, div_eq_inv_mul]
theorem idem (hm : 4 ≤ m) (h : Fix v j (para v i) φ) : eP v j i φ = φ := by
  obtain ⟨a, l, R⟩ := ex_root (v := v) hm i
  ext g
  have := q1 (v := v)
  simp [R.form fun x hx => h x (I_le hm i hx), T_apply, h _ (R.r_J (s_le _)), card]; field_simp; ring
theorem Root.braid {c l'} (R : Root v a i l) (R' : Root v i c l') (h : Fix v j (iwahoriSet₅ v m) φ) :
    T j a i l (T j i c l' (T j a i l φ)) = T j i c l' (T j a i l (T j i c l' φ)) := funext fun g => by
  have ac : a ≠ c := fun h => by
    have := R.nx; have := R'.nx; have := R.big; have := Layer.succ_mod a; have := Layer.succ_mod i; rw [← h] at *; omega
  simp only [T_apply, mul_assoc, ← map_mul]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Fintype.sum_equiv (Equiv.subLeft (w * t)) _ _ fun u => ?_
  rw [r_braid R.ne R'.ne ac R.l0 R'.l0 _ _ _ (s (w * t - u)), map_mul, ← mul_assoc]
  refine h _ (X_mem (x := fun a => a.val) ac ?_) _
  have := nrm_lt ((norm_lt_one_iff_residue_eq_zero (s' u + s' (w * t - u) - s' w * s' t)).2 (by simp [s_res]))
  rw [norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
  rw [R.nl, R'.nl, ← Real.rpow_neg_one, ← Real.rpow_add q0, ← Real.rpow_add q0, Real.rpow_le_rpow_left_iff hq]
  have h4 : (4 : ℝ) ≤ m := by exact_mod_cast R.big
  have : (2 : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  ring_nf at this ⊢; linarith

theorem rel (hm : 4 ≤ m) (h : Fix v j (iwahoriSet₅ v m) φ) (i c : Fin m) : letI e := eP v j
    if Next i c then e i φ = 0 → e c (e i (e c φ)) = (q v / (q v + 1) ^ 2 : ℝ) • e c φ else e i (e c φ) = e c (e i φ) := by
  obtain ⟨a, l, R⟩ := ex_root (v := v) hm i
  obtain ⟨b, l', R'⟩ := ex_root (v := v) hm c
  have q1 := q1 (v := v)
  split_ifs with n
  · intro h0
    have br : T j a i l (T j b c l' (T j a i l φ)) = T j b c l' (T j a i l (T j b c l' φ)) := by
      rcases n with n | n
      · obtain rfl := R'.iff.1 n; exact R.braid R' h
      · obtain rfl := R.iff.1 n; exact (R'.braid R h).symm
    rw [R.form h, smul_eq_zero_iff_right (inv_ne_zero q1), add_eq_zero_iff_neg_eq] at h0
    rw [← h0, map_neg, map_neg] at br
    have e1 := idem hm (parahoricMean_fixed_parahoric (i := c) h)
    rw [R'.form (parahoricMean_fixed_iwahori hm h), inv_smul_eq_iff₀ q1, ← eq_sub_iff_add_eq'] at e1
    have e2 : T j b c l' (T j a i l (eP v j c φ)) = -eP v j c φ - T j a i l (eP v j c φ) := by
      simp only [R'.form h, map_smul, map_add, ← br, ← h0, map_neg]; module
    rw [R'.form (parahoricMean_fixed_iwahori hm (parahoricMean_fixed_iwahori hm h)), R.form (parahoricMean_fixed_iwahori hm h), map_smul, map_add, e1, e2, ← Complex.coe_smul]
    push_cast; match_scalars <;> field_simp <;> ring
  rcases eq_or_ne i c with rfl | ic
  · rfl
  have : T j a i l (T j b c l' φ) = T j b c l' (T j a i l φ) := funext fun g => by
    simp only [T_apply, mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [r_comm R.ne R'.ne (fun e => ic (Fin.ext (R.nx.symm.trans (R'.iff.2 e)))) (fun e => n (.inr (R.iff.2 e.symm))) (fun e => n (.inl (R'.iff.2 e))) ic R.l0 R'.l0]
  rw [R.form (parahoricMean_fixed_iwahori hm h), R'.form (parahoricMean_fixed_iwahori hm h), R.form h, R'.form h]
  simp only [map_smul, map_add, this]; module

theorem act_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (x : ι → AdicGeneralLinear v m) {S : Set (AdicGeneralLinear v m)} (hx : ∀ o, x o ∈ S) : ∃ μ : AdicGeneralLinear v m →₀ ℂ, ↑μ.support ⊆ S ∧
    ∀ (H : Type) [Group H] (j : AdicGeneralLinear v m →* H) φ, act (μ.mapDomain j) φ = fun g => ∑ o, c o * φ (g * j (x o)) := by
  refine ⟨∑ o, .single (x o) (c o), fun y hy => ?_, fun H _ j φ => funext fun g => ?_⟩
  · obtain ⟨o, -, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ hx o
  · change Finsupp.linearCombination ℂ (fun y => φ (g * y)) (Finsupp.lmapDomain ℂ ℂ j _) = _
    simp [map_sum]

def Comb (S : Set (AdicGeneralLinear v m)) (A : ∀ (H : Type) [Group H], (AdicGeneralLinear v m →* H) → (H → ℂ) → H → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (x : ι → AdicGeneralLinear v m), (∀ o, x o ∈ S) ∧ ∀ (H : Type) [Group H] (j : AdicGeneralLinear v m →* H) φ, Fix v j (iwahoriSet₅ v m) φ →
    (A H j φ = fun g => ∑ o, c o * φ (g * j (x o))) ∧ Fix v j (iwahoriSet₅ v m) (A H j φ)
theorem Comb.one {S : Set (AdicGeneralLinear v m)} (h : 1 ∈ S) : Comb S fun _ _ _ φ => φ :=
  ⟨Unit, inferInstance, 1, 1, fun _ => h, fun _ _ _ _ h => ⟨by simp, h⟩⟩
theorem Comb.comp {S S' S'' : Set (AdicGeneralLinear v m)} {A A'} (h : Comb S A) (h' : Comb S' A') (hS : ∀ x ∈ S, ∀ y ∈ S', x * y ∈ S'') : Comb S'' fun H _ j φ => A H j (A' H j φ) := by
  obtain ⟨ι, _, c, x, hx, h⟩ := h
  obtain ⟨ι', _, c', x', hx', h'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun p => c p.1 * c' p.2, fun p => x p.1 * x' p.2, fun p => hS _ (hx _) _ (hx' _), fun H _ j φ hφ => ⟨?_, (h _ _ _ (h' _ _ _ hφ).2).2⟩⟩
  beta_reduce
  rw [(h _ _ _ (h' _ _ _ hφ).2).1, (h' _ _ _ hφ).1]
  simp [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
theorem comb_layer (he : Even m) (hm : 4 ≤ m) (t : ℕ) (L : List (Fin m)) (hL : ∀ i ∈ L, i.val % 2 = t % 2) :
    Comb (PointStabilizerSubgroup v fun a : Fin m => if (a.val + 1) % 2 = t % 2 then a.val + 1 else a.val) fun _ _ j φ => L.foldr (fun i y => y - eP v j i y) φ := by
  induction L with
  | nil => exact .one (one_mem _)
  | cons i L ih =>
    obtain ⟨a, l, R⟩ := ex_root (v := v) hm i
    have := hL i (by simp); have := Layer.par he (.inl R.nx)
    refine Comb.comp (A := fun _ _ j y => y - eP v j i y) ⟨_, inferInstance, fun o => o.elim 1 0 - (q v + 1 : ℂ)⁻¹, rp a i l, ?_, fun H _ j φ h => ⟨?_, fun x hx g => ?_⟩⟩
      (ih fun c hc => hL c (by simp [hc])) fun x hx y hy => mul_mem hx hy
    · rintro (_ | u)
      exacts [one_mem _, R.r_mem (ite_eq_left (by omega)) (ite_eq_right (by omega)) (s_le u)]
    · ext g; simp [R.form h, T_apply, rp, ← Finset.mul_sum]; ring
    · simp [h x hx, parahoricMean_fixed_iwahori hm h x hx]
theorem braid_layer_combination (he : Even m) (hm : 4 ≤ m) : ∀ t : ℕ,
    Comb {x : AdicGeneralLinear v m | ‖x.val.det‖ = 1 ∧ Bd (wx v fun a => a.val) (q v ^ (t / m : ℝ)) x⁻¹.val} fun _ _ j => lay v j t
  | 0 => .one ⟨by simp, by simpa using bd_one (wx0 _)⟩
  | t + 1 => (comb_layer he hm t _ fun _ => Layer.mem_cls.1).comp (braid_layer_combination he hm t) fun x hx y hy => by
    refine ⟨by rw [Units.val_mul, det_mul, norm_mul, hx.1, hy.1, mul_one], ?_⟩
    rw [_root_.mul_inv_rev, Nat.cast_succ, add_div, Real.rpow_add q0]
    refine bd_mul (wx0 _) hy.2 (bd_iff.2 fun a b => ((inv_mem hx).2 a b).trans ?_)
    rw [show ((a.val : ℝ) - b.val) / m + b.val - a.val + 1 / m = (a.val + 1 - b.val) / m + b.val - a.val by ring, exp_le hm]
    beta_reduce; split_ifs <;> linarith
end Braid
open Braid GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds

theorem s_braid (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : St_braid k := fun v m he hm => by
  refine ⟨⟨⟨⟨IwahoriGroup m v, (Braid.top _).2⟩, rfl⟩, (Braid.top _).1, fun i => ⟨I_le hm i, MinimalParahoricGroup v i, rfl⟩⟩, fun i => ?_, ⟨q v ^ (m + 1 : ℝ), fun t => ?_⟩,
    fun φ h i => ⟨parahoricMean_fixed_parahoric h, idem hm, rel hm h i⟩⟩
  · obtain ⟨a, l, R⟩ := ex_root (v := v) hm i
    obtain ⟨μ, h1, h2⟩ := act_sum (fun _ => (q v + 1 : ℂ)⁻¹) (fun o => Classical.epsilon (· ∈ rp a i l o • iwahoriSet₅ v m)) (S := MinimalParahoricGroup v i) fun o =>
      (mul_mem_cancel_left (inv_mem (R.rp_mem_parahoric o))).1 (I_le hm i (eps_mem _))
    exact ⟨μ, h1, fun H _ j φ => h2 H j φ ▸ funext fun g => by rw [eP, R.sum, div_eq_inv_mul, Finset.mul_sum]⟩
  · obtain ⟨ι, _, c, x, hx, h⟩ := braid_layer_combination (v := v) he hm t
    obtain ⟨μ, h1, h2⟩ := act_sum c x hx
    refine ⟨μ, fun y hy => ⟨(h1 hy).1, fun a b => (bd_iff.1 (h1 hy).2 a b).trans ?_⟩, fun H _ j φ hφ => h2 H j φ ▸ h H j φ hφ⟩
    rw [← Real.rpow_add q0, Real.rpow_le_rpow_left_iff hq]
    have ha : (a.val : ℝ) < m := by exact_mod_cast a.2
    have hb : (b.val : ℝ) < m := by exact_mod_cast b.2
    have := a.val.cast_nonneg (α := ℝ); have := b.val.cast_nonneg (α := ℝ)
    have : ((a.val : ℝ) - b.val) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

end GeneralLinearForms.Steinberg
