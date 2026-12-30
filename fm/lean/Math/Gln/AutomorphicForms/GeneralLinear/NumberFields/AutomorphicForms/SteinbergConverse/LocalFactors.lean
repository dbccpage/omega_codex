import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong SimpleSupercuspidalTypeProps)
open GeneralLinearForms.Main.Top Base GeneralLinearForms.Proofs₂.LocalWhittakerTest
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl (norm_sum_le_ultrametric)
namespace Loc
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
variable [AdeleTopologyProperties k] (D : Data k n)

structure Fam (J : ∀ v : Pl k, Set (AdicGeneralLinear v (m + 1))) (f : D.u.adicCompletion k → ∀ v : Pl k, AdicGeneralLinear v (m + 1) → ℂ) : Prop where
  lf : ∀ τ ≠ 0, ∀ v, LF v (J v) (f τ v)
  onL : ∀ τ, ∀ v ∈ D.L, f τ v = unit v (iwahoriSet₅ v (m + 1))
  typ : ∀ τ u x g, InJ D.u₀ D.δ u x → f τ D.u₀ (g * x) = chi D.u₀ D.δ D.ϖ u x * f τ D.u₀ g
  conditionAtPlace : J D.u = KO D.u (m + 1) ∧ ∀ τ, f τ D.u = fK m D.u τ
  oth : ∀ τ v, v ∉ D.L → v ≠ D.u → v ≠ D.u₀ → f τ v = fK m v 1
  ind : ∀ τ v, v ≠ D.u → f τ v = f 1 v
lemma ex_fam (hm : 2 ≤ m + 1) (h : ∀ v ∈ D.L, LF v (iwahoriSet₅ v (m + 1)) (unit v (iwahoriSet₅ v (m + 1)))) : ∃ J f, Fam (m := m) D J f := by
  obtain ⟨J₀, f₀, a, b, -⟩ := ex_type hm D.typ.1 D.typ.2
  obtain ⟨-, h0, hu, ne, -⟩ := D.sets
  rw [Finset.mem_sdiff] at h0 hu
  refine ⟨Function.update (fun v => if v ∈ D.L then iwahoriSet₅ v _ else ↑(KO v (m + 1))) D.u₀ J₀, fun τ => Function.update
    (Function.update (fun v => if v ∈ D.L then unit v (iwahoriSet₅ v _) else fK m v 1) D.u₀ f₀) D.u (fK m D.u τ), fun τ hτ v => ?_, fun τ v hv => ?_,
    fun τ => by simpa [ne.symm] using b, ⟨by simp [ne, hu.2], by simp⟩, fun τ v x y z => by simp [x, y, z], fun τ v y => by simp [y]⟩
  · by_cases y : v = D.u
    · subst y; simpa [ne, hu.2] using lf_KO_fK hτ
    by_cases z : v = D.u₀
    · subst z; simpa [y] using a
    by_cases x : v ∈ D.L
    · simpa [x, y, z] using h v x
    · simpa [x, y, z] using lf_KO_fK one_ne_zero
  · have y : v ≠ D.u := fun e => hu.2 (e ▸ hv)
    have z : v ≠ D.u₀ := fun e => h0.2 (e ▸ hv)
    simp [hv, y, z]

variable {D}
lemma rightCondition_act {μ : G k m →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces D.L y) {τ φ} (h : D.RightConditionsAtPlaces τ φ) (hL : ∀ v ∈ D.L, Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) (act μ φ)) : D.RightConditionsAtPlaces τ (act μ φ) :=
  ⟨fun u x g e => act_rt' (fun y hy => (hμ y hy).2 _ (Finset.mem_sdiff.1 D.sets.2.1).2) (fun g => h.1 u x g e) g, hL,
    act_fix (fun y hy => (hμ y hy).2 _ (Finset.mem_sdiff.1 D.sets.2.2.1).2) h.2.2.1,
    fun v a b c d => act_fix (fun y hy => (hμ y hy).2 _ b) (h.2.2.2 v a b c d)⟩
lemma ex_lev (hm : 2 ≤ m) (o : ∀ v : Pl k, iwahoriSet₅ v m ∈ 𝓝 1) {μ : G k m →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces D.L y) :
    ∃ M, IsModulus₂ D.S M ∧ ∀ τ φ, D.RightConditionsAtPlaces τ φ → D.FixU M τ (act μ φ) := by
  obtain ⟨M, hM, h⟩ := exists_mod D.S (fun v => {x : AdicGeneralLinear v m | v ≠ D.u → ∀ τ φ, D.RightConditionsAtPlaces τ φ → ∀ g, act μ φ (g * finitePlaceEmbedding v x) = 1 * act μ φ g}) fun v hv => by
    have V : {x : AdicGeneralLinear v m | v ≠ D.u → ∀ τ φ, D.RightConditionsAtPlaces τ φ → ∀ g, φ (g * finitePlaceEmbedding v x) = 1 * φ g} ∈ 𝓝 1 := by
      by_cases x : v ∈ D.L
      · exact mem_of_superset (o v) fun y hy _ τ φ r g => (r.2.1 v x y hy g).trans (one_mul _).symm
      by_cases z : v = D.u₀
      · subst z
        obtain ⟨-, -, -, -, b⟩ := ex_type hm D.typ.1 D.typ.2
        exact mem_of_superset b fun y ⟨u, hy, e⟩ _ τ φ r g => e ▸ r.1 u y g hy
      · exact mem_of_superset ((GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.isOpen_integralGL₇ (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k m) v).mem_nhds (one_mem _))
          fun y hy c τ φ r g => (r.2.2.2 v hv x c z y hy g).trans (one_mul _).symm
    refine mem_of_superset ((biInter_finset_mem μ.support).2 fun y _ =>
      (((continuous_const_mul (gv v y)⁻¹).mul_const (gv v y)).continuousAt (x := 1)).preimage_mem_nhds (by rw [mul_one, inv_mul_cancel]; exact V))
      fun x hx c τ φ r => act_right_equivariant fun y hy => by exact Set.mem_iInter₂.1 hx y hy c τ φ r
  refine ⟨M, hM, fun τ φ r y g a b c => fix_on D.S _ a (fun v hv g => ?_) g⟩
  by_cases e : v = D.u
  · subst e; exact act_fix (fun y hy => (hμ y hy).2 _ (Finset.mem_sdiff.1 D.sets.2.2.1).2) r.2.2.1 _ c g
  · have := b v (Finset.mem_erase.2 ⟨e, hv⟩)
    exact (h v hv _ this.1 this.2 e τ φ r g).trans (one_mul _)

variable {J : ∀ v : Pl k, Set (AdicGeneralLinear v (m + 1))} {f : D.u.adicCompletion k → ∀ v : Pl k, AdicGeneralLinear v (m + 1) → ℂ}
lemma Fam.cpt (X : Fam D J f) : ∃ Ω : Set (G k (m + 1)), IsCompact Ω ∧ (∀ x ∈ Ω, IsTrivialOffPlaces D.S x ∧ gv D.u x ∈ KO D.u (m + 1) ∧ lnd x = 0) ∧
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

end Loc
open Loc
theorem s_loc (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (hb : St_braid k) (ht : SteinbergTwistSinglePlace k) (hk : SteinbergKirillov k) : St_loc k := by
  intro n m D ev h4
  obtain ⟨m, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have B (v : Pl k) := hb v _ ev h4
  have o (v : Pl k) : iwahoriSet₅ v (m + 1) ∈ 𝓝 1 := let ⟨I, e⟩ := (B v).grp.1; e ▸ I.mem_nhds_one
  have T (v) (hv : v ∈ D.L) := ht v _ ev h4 (D.big.2.2.2 v hv).2 (by rw [(D.big.2.2.2 v hv).1]; exact_mod_cast D.big.1)
  obtain ⟨J, f, X⟩ := ex_fam (m := m) D (by omega) fun v hv => (localFactor_iwahori (B v) (T v hv).1 (T v hv).2.1 (T v hv).2.2.1).2
  obtain ⟨hL, h0, hu, ne, -⟩ := D.sets
  rw [Finset.mem_sdiff] at h0 hu
  choose a ha using fun v => hk v _ _ (o v)
  choose C l hl hl' using fun v => (B v).lay
  choose ξ ξ1 hξ using fun v => kirillov_centre_mirabolic (m := m + 1) m.succ_ne_zero (ha v)
  obtain ⟨μ, μo, -, μp⟩ := ex_tens hL a
  choose Λ Λo Λf Λp using fun t => ex_tens hL (l · t)
  obtain ⟨M, hM⟩ := ex_lev (by omega) o μo
  have lay1 (v) (hv : v ∈ D.L) (t) : lay v (.id _) t (unit v (iwahoriSet₅ v (m + 1))) = act (l v t) (unit v (iwahoriSet₅ v (m + 1))) ∧
      Fix v (.id _) (iwahoriSet₅ v (m + 1)) (act (l v t) (unit v (iwahoriSet₅ v (m + 1)))) := by
    obtain ⟨x, y⟩ := hl' v t _ (.id _) _ (T v hv).2.1
    rw [MonoidHom.coe_id, Finsupp.mapDomain_id] at x
    exact ⟨x, x ▸ y⟩
  have d1 (v) (hv : v ∈ D.L) (g) : unit v (iwahoriSet₅ v (m + 1)) g ≠ 0 → ‖g.val.det‖ = 1 := X.onL 1 v hv ▸ (X.lf 1 one_ne_zero v).det_one
  have d2 (v) (hv : v ∈ D.L) (t) := det_act (d1 v hv) fun x hx => (hl v t x hx).1
  have pp (t τ) : act μ (act (Λ t) (Loc.LocalFunctionProduct₃ D.S (f τ))) = Loc.LocalFunctionProduct₃ D.S fun v => if v ∈ D.L then act (a v) (act (l v t) (unit v (iwahoriSet₅ v (m + 1)))) else f τ v := by
    rw [Λp, μp]; congr 1; funext v; split_ifs with hv; exacts [by rw [X.onL τ v hv], rfl]
  refine ⟨fun τ => Loc.LocalFunctionProduct₃ D.S (f τ), μ, Λ, M, ⟨μo, Λo⟩, fun t τ φ r => ?_, hM, fun τ hτ _ => ⟨?_, fun g => ?_, localFunctionProduct_mul_off, Pr_unipotent_mul fun v => (X.lf τ hτ v).wh,
    ⟨fun u x g e => localFunctionProduct_right_equivariant h0.1 (fun g => X.typ τ u x g e) g, fun v hv => localFunctionProduct_fixed (hL hv) (X.onL τ v hv ▸ (T v hv).2.1), localFunctionProduct_fixed hu.1 (X.conditionAtPlace.2 τ ▸ fix_K τ),
      fun v hv x y z => localFunctionProduct_fixed hv (X.oth τ v x y z ▸ fun x hx => fix_K 1 x (K0_one hx))⟩, fun v hv i hi => ?_⟩, X.cpt, ?_, fun z => ?_⟩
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
  · choose A A0 hA using fun v => exists_norm_lastRow_le_of_isCompact (X.lf 1 one_ne_zero v).cpt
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
      rw [← Finset.inter_eq_right.2 hL, ← Finset.prod_ite_mem, pp, μp, Loc.LocalFunctionProduct₃, Loc.LocalFunctionProduct₃, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_mul, gv_dia_eq_dia_map]
      split_ifs with hv
      · rw [X.onL 1 v hv, hξ v _ (isLocalWhittakerFunction_act (T v hv).1) (lay1 v hv t).2 (d2 v hv t) _ _ (partialMirabolic_localComponent v hp),
          hξ v _ (T v hv).1 (T v hv).2.1 (d1 v hv) _ _ (partialMirabolic_localComponent v hp), (T v hv).2.2.1, one_mul]
      · by_cases e : v = D.u
        · subst e; rw [X.conditionAtPlace.2, X.conditionAtPlace.2, one_mul]; exact same_K τ _ (partialMirabolic_localComponent _ hp)
        · rw [X.ind τ v e, one_mul]
    · rw [pp] at hg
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
  · rw [μp, Loc.LocalFunctionProduct₃, ← Finset.prod_boole]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [gv_dia_eq_dia_map]
    by_cases hv : v ∈ D.L
    · rw [ite_eq_left hv, X.onL 1 v hv, ← mul_one (blockScalarDiagonal _ _), hξ v _ (T v hv).1 (T v hv).2.1 (d1 v hv) _ _ ((reductionTheory_matrix_holds _ _).qs _).1, (T v hv).2.2.1, ξ1, one_mul, mul_one]; rfl
    · rw [ite_eq_right hv, (X.lf 1 one_ne_zero v).apply_scalarMatrix_eq_ite m.succ_ne_zero]; rfl

end GeneralLinearForms.Steinberg
