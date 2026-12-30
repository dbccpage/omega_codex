import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.AdelicDeltaMultiples

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong SimpleSupercuspidalTypeProps)
open GeneralLinearForms.Main.Top Steinberg.Base GeneralLinearForms.Proofs₂.LocalWhittakerTest
open Steinberg.Loc hiding Fam
namespace LocD
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

lemma act_smul {H : Type} [Group H] (s : ℂ) (ν : H →₀ ℂ) (F : H → ℂ) (g : H) : act (s • ν) F g = s * act ν F g := by
  rw [act, act, Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]; simp only [mul_assoc]

structure LG (v : Pl k) (J : Set (AdicGeneralLinear v m)) (ρ : ℂ) (f : AdicGeneralLinear v m → ℂ) : Prop where
  wh : IsLocalWhittakerFunction v f
  nrm : ∀ g, ‖f g‖ ≤ 1
  nb : ∃ U ∈ 𝓝 (1 : AdicGeneralLinear v m), Fix v (.id _) U f
  supp : ∀ g, f g ≠ 0 → ∃ y, Uni y ∧ y⁻¹ * g ∈ J
  cen : ∀ z, ‖z.val‖ = 1 → f (blockScalarDiagonal m z) = ρ
  cpt : IsCompact J
  det : ∀ x ∈ J, ‖x.val.det‖ = 1
section
variable {v : Pl k} {J : Set (AdicGeneralLinear v m)} {ρ : ℂ} {f : AdicGeneralLinear v m → ℂ}
lemma centralValue_one_of_localFactor (h : LF v J f) : LG v J 1 f := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
lemma LG.cont (h : LG v J ρ f) : Continuous f := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨U, hU, e⟩ := h.nb
  have : (g⁻¹ * ·) ⁻¹' U ∈ 𝓝 g := (continuous_const_mul _).continuousAt.preimage_mem_nhds (by rwa [inv_mul_cancel])
  exact (continuousAt_const (y := f g)).congr (mem_of_superset this fun x hx => by simpa using (e _ hx g).symm)
lemma LG.det_one (h : LG v J ρ f) {g} (e : f g ≠ 0) : ‖g.val.det‖ = 1 := by
  obtain ⟨y, hy, c⟩ := h.supp g e
  have := h.det _ c
  rwa [Units.val_mul, det_mul, det_uni (uni_inv hy), one_mul] at this
lemma LG.value_at_scalarMatrix (h : LG v J ρ f) (hm : m ≠ 0) (z) : f (blockScalarDiagonal m z) = ρ * if ‖z.val‖ = 1 then 1 else 0 := by
  split_ifs with c
  · rw [mul_one, h.cen z c]
  · rw [mul_zero]
    by_contra e
    exact c ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 (norm_det_scalarMatrix z ▸ h.det_one e))
lemma bound_lrow' (ρ : ℂ) (h : IsCompact J) : ∃ C ≥ (0 : ℝ), ∀ f, LG v J ρ f → ∀ g, f g ≠ 0 → ‖lastRow₄ g‖ ≤ C := by
  have c : Continuous (lastRow₄ : AdicGeneralLinear v m → _) := by
    unfold lastRow₄ lastEntry
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs; exacts [continuous_pi fun b => Units.continuous_val.matrix_elem a b, continuous_const]
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun f hf g e => ?_⟩
  obtain ⟨y, hy, d⟩ := hf.supp g e
  exact lastRow_unipotent_mul₅ (uni_inv hy) g ▸ (hC _ d).trans (le_max_left _ _)
end

variable [AdeleTopologyProperties k]
lemma localFactor_delta {v : Pl k} {h} {ν : AdicGeneralLinear v (m + 1) →₀ ℂ} (d : Delta v h ν) : ∃ (c ρ : ℂ) (J : _), ρ ≠ 0 ∧ LG v J ρ (act (c • ν) (fK m v 1)) ∧
    Fix v (.id _) (KO v (m + 1)) (act (c • ν) (fK m v 1)) := by
  obtain ⟨H, r, r0, hr⟩ := d
  have L := lf_KO_fK (n := m) (v := v) one_ne_zero
  have x : Fix v (.id _) (KO v (m + 1)) (fK m v 1) := fun x hx => fix_K 1 x (K0_one hx)
  have y := H.fix _ (.id _) _ x
  rw [MonoidHom.coe_id, Finsupp.mapDomain_id] at y
  have p : 0 < 1 + ∑ y ∈ ν.support, ‖ν y‖ := by positivity
  have y' (c : ℂ) : Fix v (.id _) (KO v (m + 1)) (act (c • ν) (fK m v 1)) := fun a b g => by rw [act_smul, act_smul, y a b]
  have o : fK m v 1 1 = 1 := by
    have := x _ (scalarMatrix_mem_maximalCompact₂ (z := 1) norm_one) 1
    rw [one_mul, MonoidHom.id_apply, L.cen 1 norm_one] at this
    exact this.symm
  refine ⟨((1 + ∑ y ∈ ν.support, ‖ν y‖)⁻¹ : ℝ), ((1 + ∑ y ∈ ν.support, ‖ν y‖)⁻¹ : ℝ) * r, ⋃ y ∈ ν.support, (· * y⁻¹) '' KO v (m + 1),
    by exact_mod_cast (mul_pos (inv_pos.2 p) r0).ne', ⟨isLocalWhittakerFunction_act L.wh, fun g => ?_, ⟨_, mem_of_superset (K0_nhds one_ne_zero) fun _ e => e.1, y' _⟩, fun g e => ?_,
      fun z e => ?_, ν.support.isCompact_biUnion fun _ _ => L.cpt.image (continuous_mul_const _), fun a e => ?_⟩, y' _⟩
  · rw [act_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_one₀ p]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans (le_add_of_nonneg_left zero_le_one))
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (L.nrm _)
  · obtain ⟨a, ha, e⟩ := act_ne e
    obtain ⟨b, hb, e⟩ := L.supp _ e
    exact ⟨b, hb, Set.mem_iUnion₂.2 ⟨a, Finsupp.support_smul ha, _, e, by simp [mul_assoc]⟩⟩
  · have := y _ (scalarMatrix_mem_maximalCompact₂ e) 1
    rw [one_mul, MonoidHom.id_apply, hr _ L.wh x L.supp, o, mul_one] at this
    rw [act_smul, this]
  · obtain ⟨b, hb, c, hc, e⟩ := Set.mem_iUnion₂.1 e
    have := norm_det_eq_one_of_maximalCompact hc
    rwa [eq_mul_of_mul_inv_eq e, Units.val_mul, det_mul, norm_mul, H.det b hb, mul_one] at this

structure Fam (D : Data k n) (J : ∀ v : Pl k, Set (AdicGeneralLinear v (m + 1))) (ρ : Pl k → ℂ) (f : D.u.adicCompletion k → ∀ v : Pl k, AdicGeneralLinear v (m + 1) → ℂ) : Prop where
  lf : ∀ τ ≠ 0, ∀ v, LG v (J v) (ρ v) (f τ v)
  one : ∀ v ∈ D.L, ρ v = 1
  onL : ∀ τ, ∀ v ∈ D.L, f τ v = unit v (iwahoriSet₅ v (m + 1))
  typ : ∀ τ u x g, InJ D.u₀ D.δ u x → f τ D.u₀ (g * x) = chi D.u₀ D.δ D.ϖ u x * f τ D.u₀ g
  conditionAtPlace : J D.u = KO D.u (m + 1) ∧ ∀ τ, f τ D.u = fK m D.u τ
  oth : ∀ τ v, v ∉ D.L → v ≠ D.u → v ≠ D.u₀ → Fix v (.id _) (KO v (m + 1)) (f τ v)
  ind : ∀ τ v, v ≠ D.u → f τ v = f 1 v
variable {D : Data k n} {J : ∀ v : Pl k, Set (AdicGeneralLinear v (m + 1))} {ρ : Pl k → ℂ} {f : D.u.adicCompletion k → ∀ v : Pl k, AdicGeneralLinear v (m + 1) → ℂ}
lemma fam_of (X : Loc.Fam D J f) : Fam D J 1 f :=
  ⟨fun τ e v => centralValue_one_of_localFactor (X.lf τ e v), fun _ _ => rfl, X.onL, X.typ, X.conditionAtPlace, fun τ v x y z => X.oth τ v x y z ▸ fun x hx => fix_K 1 x (K0_one hx), X.ind⟩
lemma Fam.upd (X : Fam D J ρ f) {w} (hw : Free D w) {J₀ ρ₀ p} (h : LG w J₀ ρ₀ p) (x : Fix w (.id _) (KO w (m + 1)) p) :
    Fam D (Function.update J w J₀) (Function.update ρ w ρ₀) fun τ => Function.update (f τ) w p := by
  obtain ⟨-, a, b, c⟩ := hw
  have l {v} (hv : v ∈ D.L) : v ≠ w := fun e => a (e ▸ hv)
  refine ⟨fun τ e v => ?_, fun v hv => ?_, fun τ v hv => ?_, fun τ => ?_, ?_, fun τ v => ?_, fun τ v e => ?_⟩
  · by_cases y : v = w
    · subst y; simpa using h
    · simpa [y] using X.lf τ e v
  · simpa [l hv] using X.one v hv
  · simpa [l hv] using X.onL τ v hv
  · simpa only [Function.update_of_ne c.symm] using X.typ τ
  · simpa only [Function.update_of_ne b.symm] using X.conditionAtPlace
  · by_cases y : v = w
    · subst y; simpa using fun _ _ _ => x
    · simpa [y] using X.oth τ v
  · by_cases y : v = w
    · subst y; simp
    · simpa [y] using X.ind τ v e
lemma Fam.cpt (X : Fam D J ρ f) : ∃ Ω : Set (G k (m + 1)), IsCompact Ω ∧ (∀ x ∈ Ω, IsTrivialOffPlaces D.S x ∧ gv D.u x ∈ KO D.u (m + 1) ∧ lnd x = 0) ∧
    ∀ τ ≠ 0, ‖τ‖ ≤ 1 → ∀ g, Loc.LocalFunctionProduct₃ D.S (f τ) g ≠ 0 → ∃ y, ∃ x ∈ Ω, Uni y ∧ gv D.u x ∈ K0 D.u (m + 1) τ ∧ ∀ v ∈ D.S, gv v g = gv v (y * x) := by
  obtain ⟨s, c, h⟩ := sec (n := m + 1) D.S
  have hu := (Finset.mem_sdiff.1 D.sets.2.2.1).1
  have e (x v) (hv : v ∈ D.S) : gv v (s x) = x v := by rw [(h x).2, ite_eq_left hv]
  refine ⟨s '' Set.univ.pi fun v => insert 1 (J v) ∩ {x | v ∈ D.S → x ∈ J v}, (isCompact_univ_pi fun v => ?_).image c, ?_, fun τ hτ _ g hg => ?_⟩
  · by_cases hv : v ∈ D.S
    · simpa [hv, Set.inter_eq_right.2 (Set.subset_insert _ _)] using (X.lf 1 one_ne_zero v).cpt
    · simpa [hv] using (X.lf 1 one_ne_zero v).cpt.insert 1
  · rintro _ ⟨x, hx, rfl⟩
    have o : IsTrivialOffPlaces D.S (s x) := ⟨(h x).1, fun v hv => ((h x).2 v).trans (ite_eq_right hv)⟩
    refine ⟨o, ?_, logNormDet_eq_zero_of_supported o fun v hv => by rw [e x v hv]; exact (X.lf 1 one_ne_zero v).det _ ((hx v trivial).2 hv)⟩
    rw [e x _ hu, ← SetLike.mem_coe, ← X.conditionAtPlace.1]; exact (hx _ trivial).2 hu
  · have ne := Finset.prod_ne_zero_iff.1 hg
    choose! y hy hj using fun v hv => (X.lf τ hτ v).supp _ (ne v hv)
    refine ⟨s y, _, ⟨fun v => if v ∈ D.S then (y v)⁻¹ * gv v g else 1, fun v _ => ?_, rfl⟩, uni_of (h y).1 fun v => ?_, ?_, fun v hv => ?_⟩
    · by_cases hv : v ∈ D.S
      · simp [hv, hj v hv]
      · simp [hv]
    · rw [(h y).2]; split_ifs with hv; exacts [hy v hv, (N _ _).one_mem]
    · rw [e _ _ hu, ite_eq_left hu]
      refine ⟨by rw [← SetLike.mem_coe, ← X.conditionAtPlace.1]; exact hj _ hu, ?_⟩
      rw [lastRow_unipotent_mul₅ (uni_inv (hy _ hu))]
      exact (line_K (X.conditionAtPlace.2 τ ▸ ne _ hu)).2
    · rw [map_mul, e _ _ hv, e _ _ hv, ite_eq_left hv, mul_inv_cancel_left]

variable (D) in
lemma loc_all (hb : St_braid k) (ht : SteinbergTwistSinglePlace k) (hk : SteinbergKirillov k) (ev : Even (m + 1)) (h4 : 4 ≤ m + 1) :
    ∃ (μ : G k (m + 1) →₀ ℂ) (Λ : _) (M : _), ∀ J ρ f (s : ℂ), Fam D J ρ f → s * ∏ v ∈ D.S, ρ v = 1 → D.Loc (fun τ => Loc.LocalFunctionProduct₃ D.S (f τ)) (s • μ) Λ M := by
  have B (v : Pl k) := hb v _ ev h4
  have o (v : Pl k) : iwahoriSet₅ v (m + 1) ∈ 𝓝 1 := let ⟨I, e⟩ := (B v).grp.1; e ▸ I.mem_nhds_one
  have T (v) (hv : v ∈ D.L) := ht v _ ev h4 (D.big.2.2.2 v hv).2 (by rw [(D.big.2.2.2 v hv).1]; exact_mod_cast D.big.1)
  obtain ⟨hL, h0, hu, ne, -⟩ := D.sets
  rw [Finset.mem_sdiff] at h0 hu
  choose a ha using fun v => hk v _ _ (o v)
  choose C l hl hl' using fun v => (B v).lay
  choose ξ ξ1 hξ using fun v => kirillov_centre_mirabolic (m := m + 1) m.succ_ne_zero (ha v)
  obtain ⟨μ, μo, -, μp⟩ := ex_tens hL a
  choose Λ Λo Λf Λp using fun t => ex_tens hL (l · t)
  obtain ⟨M, hM⟩ := ex_lev (by omega) o μo
  refine ⟨μ, Λ, M, fun J ρ f s X hs => ?_⟩
  have lay1 (v) (hv : v ∈ D.L) (t) : lay v (.id _) t (unit v (iwahoriSet₅ v (m + 1))) = act (l v t) (unit v (iwahoriSet₅ v (m + 1))) ∧
      Fix v (.id _) (iwahoriSet₅ v (m + 1)) (act (l v t) (unit v (iwahoriSet₅ v (m + 1)))) := by
    obtain ⟨x, y⟩ := hl' v t _ (.id _) _ (T v hv).2.1
    rw [MonoidHom.coe_id, Finsupp.mapDomain_id] at x
    exact ⟨x, x ▸ y⟩
  have d1 (v) (hv : v ∈ D.L) (g) : unit v (iwahoriSet₅ v (m + 1)) g ≠ 0 → ‖g.val.det‖ = 1 := X.onL 1 v hv ▸ (X.lf 1 one_ne_zero v).det_one
  have d2 (v) (hv : v ∈ D.L) (t) := det_act (d1 v hv) fun x hx => (hl v t x hx).1
  have pp (t τ) : act μ (act (Λ t) (Loc.LocalFunctionProduct₃ D.S (f τ))) = Loc.LocalFunctionProduct₃ D.S fun v => if v ∈ D.L then act (a v) (act (l v t) (unit v (iwahoriSet₅ v (m + 1)))) else f τ v := by
    rw [Λp, μp]; congr 1; funext v; split_ifs with hv; exacts [by rw [X.onL τ v hv], rfl]
  refine ⟨⟨fun y hy => μo y (Finsupp.support_smul hy), Λo⟩, fun t τ φ r => ?_,
    ⟨hM.1, fun τ φ r y g x y' z => by rw [act_smul, act_smul, hM.2 τ φ r y g x y' z]⟩, fun τ hτ _ => ⟨?_, fun g => ?_, localFunctionProduct_mul_off, Pr_unipotent_mul fun v => (X.lf τ hτ v).wh,
    ⟨fun u x g e => localFunctionProduct_right_equivariant h0.1 (fun g => X.typ τ u x g e) g, fun v hv => localFunctionProduct_fixed (hL hv) (X.onL τ v hv ▸ (T v hv).2.1), localFunctionProduct_fixed hu.1 (X.conditionAtPlace.2 τ ▸ fix_K τ),
      fun v hv x y z => localFunctionProduct_fixed hv (X.oth τ v x y z)⟩, fun v hv i hi => ?_⟩, X.cpt, ?_, fun z => ?_⟩
  · obtain ⟨x, y⟩ := foldr_lay_eq_fold_and_fix (a := (l · t)) r.2.1 (fun v _ => hl' v t _ _) D.L.toList (by simp)
    rw [← Λf] at x y
    exact ⟨x, rightCondition_act (Λo t) r y⟩
  · exact continuous_finsetProd _ fun v _ => (X.lf τ hτ v).cont.comp ((adelicAnalysis_aux_three_holds k _).cont.2.2 v)
  · rw [Loc.LocalFunctionProduct₃, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => (X.lf τ hτ v).nrm _
  · obtain ⟨e, -, he⟩ := (B v).fin i
    have := he _ (.id _) (unit v (iwahoriSet₅ v (m + 1)))
    rw [MonoidHom.coe_id, Finsupp.mapDomain_id, (T v hv).2.2.2.1 i hi.pos.ne'] at this
    funext g
    rw [he, act_localFunctionProduct (hL hv), X.onL τ v hv, ← this]; simp
  · choose A A0 hA using fun v => bound_lrow' (ρ v) (X.lf 1 one_ne_zero v).cpt
    choose E E0 hE using fun v => bd_inv (a v)
    have p0 (v) : 0 ≤ A v * (1 + |C v| * E v) := by have := A0 v; have := E0 v; positivity
    have s0 := Finset.sum_nonneg fun v (_ : v ∈ D.S) => p0 v
    refine ⟨fun t => ∏ v ∈ D.L, act (l v t) (unit v (iwahoriSet₅ v (m + 1))) 1, 2 ^ D.L.card + ∑ v ∈ D.S, A v * (1 + |C v| * E v), fun t => ⟨?_, fun τ hτ _ => ⟨fun z p hp => ?_, fun g hg => ?_⟩⟩⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right s0) (norm_nonneg _))
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine (Finset.prod_const_one (s := D.L)).symm.trans_le (Finset.prod_le_prod₀ (by simp) fun v hv => ?_)
      have := (T v hv).2.2.2.2 t
      rw [(lay1 v hv t).1, norm_sub_rev] at this
      have := (norm_sub_norm_le _ _).trans this
      rw [norm_one] at this; linarith
    · beta_reduce
      rw [act_smul, act_smul, mul_left_comm]
      congr 1
      rw [← Finset.inter_eq_right.2 hL, ← Finset.prod_ite_mem, pp, μp, Loc.LocalFunctionProduct₃, Loc.LocalFunctionProduct₃, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_mul, gv_dia_eq_dia_map]
      split_ifs with hv
      · rw [X.onL 1 v hv, hξ v _ (isLocalWhittakerFunction_act (T v hv).1) (lay1 v hv t).2 (d2 v hv t) _ _ (partialMirabolic_localComponent v hp),
          hξ v _ (T v hv).1 (T v hv).2.1 (d1 v hv) _ _ (partialMirabolic_localComponent v hp), (T v hv).2.2.1, one_mul]
      · by_cases e : v = D.u
        · subst e; rw [X.conditionAtPlace.2, X.conditionAtPlace.2, one_mul]; exact same_K τ _ (partialMirabolic_localComponent _ hp)
        · rw [X.ind τ v e, one_mul]
    · rw [act_smul] at hg
      replace hg := right_ne_zero_of_mul hg
      rw [pp] at hg
      have ne := Finset.prod_ne_zero_iff.1 hg
      beta_reduce at ne
      refine ⟨fun b hb => ?_, logNormDet_off_of_norm_det_eq_one fun v hv => ?_, fun v hv => ?_⟩
      · have := ne _ hu.1
        rw [ite_eq_right hu.2, X.conditionAtPlace.2] at this
        exact ((line_K this).2 b hb).trans (le_mul_of_one_le_right (norm_nonneg _) (line_K this).1)
      · have := ne v hv
        split_ifs at this with c
        · exact det_act (d2 v c t) (fun x hx => by rw [det_uni ((ha v).1 x hx), norm_one]) _ this
        · exact (X.lf τ hτ v).det_one this
      · have := ne v hv
        have le := (Finset.single_le_sum (fun v (_ : v ∈ D.S) => p0 v) hv).trans (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 ^ D.L.card))
        have a0 := A0 v; have e0 := E0 v
        split_ifs at this ⊢ with c
        · have q0 := (Real.rpow_pos_of_pos (q_pos v) (t / (m + 1 : ℕ))).le
          refine (norm_lastRow_le_of_act_ne_zero e0 (norm_lastRow_le_of_act_ne_zero (mul_nonneg (abs_nonneg (C v)) q0) (X.onL τ v c ▸ hA v _ (X.lf τ hτ v)) fun x hx i j =>
            ((hl v t x hx).2 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) q0)) (hE v) _ this).trans ?_
          rw [← (D.big.2.2.2 v c).1]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right le q0)
          nlinarith [mul_nonneg a0 q0]
        · refine (hA v _ (X.lf τ hτ v) _ this).trans ((le_trans ?_ le).trans_eq (mul_one _).symm)
          exact le_mul_of_one_le_right a0 (le_add_of_nonneg_right (by positivity))
  · refine (act_smul _ _ _ _).trans (Eq.trans (congrArg (s * ·) (?_ : _ = (∏ v ∈ D.S, ρ v) * _)) (by rw [← mul_assoc, hs, one_mul]))
    rw [μp, Loc.LocalFunctionProduct₃, ← Finset.prod_boole, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [gv_dia_eq_dia_map]
    by_cases hv : v ∈ D.L
    · rw [ite_eq_left hv, X.onL 1 v hv, ← mul_one (blockScalarDiagonal _ _), hξ v _ (T v hv).1 (T v hv).2.1 (d1 v hv) _ _ ((reductionTheory_matrix_holds _ _).qs _).1, (T v hv).2.2.1, ξ1, X.one v hv, mul_one]; rfl
    · rw [ite_eq_right hv, (X.lf 1 one_ne_zero v).value_at_scalarMatrix m.succ_ne_zero]; rfl

end LocD
open LocD
theorem s_loc (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (hb : St_braid k) (ht : SteinbergTwistSinglePlace k) (hk : SteinbergKirillov k) : Converse.St_locDelta k := by
  intro n m D w h ν₀ ev h4 hw d
  obtain ⟨m, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have T (v) (hv : v ∈ D.L) := ht v _ ev h4 (D.big.2.2.2 v hv).2 (by rw [(D.big.2.2.2 v hv).1]; exact_mod_cast D.big.1)
  obtain ⟨J, f, X⟩ := ex_fam (m := m) D (by omega) fun v hv => (localFactor_iwahori (hb v _ ev h4) (T v hv).1 (T v hv).2.1 (T v hv).2.2.1).2
  obtain ⟨μ, Λ, M, H⟩ := loc_all D hb ht hk ev h4
  obtain ⟨c, ρ, J₀, ρ0, a, b⟩ := localFactor_delta d
  refine ⟨_, _, ρ⁻¹ • μ, _, Λ, M, deltaMultipleProperties_of_delta d c, H _ _ _ 1 (fam_of X) (by simp), ?_⟩
  convert H _ _ _ ρ⁻¹ ((fam_of X).upd hw a b) (by rw [Finset.prod_update_of_mem hw.1]; simp [ρ0]) using 2 with τ
  funext g
  rw [act_localFunctionProduct hw.1, X.oth τ w hw.2.1 hw.2.2.1 hw.2.2.2, Loc.LocalFunctionProduct₃, Loc.LocalFunctionProduct₃, ← Finset.mul_prod_erase _ _ hw.1, Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)])

end GeneralLinearForms.Converse
