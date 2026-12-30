import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Parahoric
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.Jac hiding act
open SymplecticTransfer.LB AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc PiTensorProduct
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq dm_class_eq_card Dat ClassEmbedsInProduct)
open BaseChangeAndInduction (nu ch Chr)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct.ParahoricSubgroups
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
theorem fix_cl {ρ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} {μ : ι' → ℤ} (e : cl ρ = cl ρ') (h : Fixes ρ' (ParahoricSubgroup₂ x.v μ)) :
    ∃ e : ι ≃ ι', Fixes ρ (ParahoricSubgroup₂ x.v (μ ∘ e)) := by
  obtain ⟨e, i⟩ := cl_eq.1 e.symm
  exact ⟨e, fix_iso i ((fixes_reindex_parahoricSubgroup_iff e).2 h)⟩
theorem ex_inj (μ : Fin n → ℤ) : ∃ ν : Fin n → ℤ, Function.Injective ν ∧ ParahoricSubgroup₂ x.v ν ≤ ParahoricSubgroup₂ x.v μ := by
  obtain ⟨s, a⟩ := anti μ
  refine ⟨m0 n ∘ s.symm, m0_inj.comp s.symm.injective, parahoricSubgroup_mono fun b c l => ?_⟩
  have : s.symm c < s.symm b := not_le.1 fun k => (a k).not_gt (by simpa using l)
  simpa [m0] using this
theorem cusp_fix {ρ : Rp (GLv ι x.v)} (c : Cu (cl ρ)) (h : Fixes ρ (ParahoricSubgroup₂ x.v μ)) : ∃ z, cl ρ = ch (nu x z) := by
  obtain ⟨m, σ, sc, e⟩ := c
  have d : dm (cl ρ) = 1 := by
    obtain ⟨s, y, y0, hy⟩ := fix_cl e h
    obtain ⟨ν, i, l⟩ := ex_inj (x := x) (μ ∘ s)
    rw [← e, dm_class_eq_card sc.2.1, Fintype.card_fin]
    by_contra m1
    have := sc.1
    have k := sc.2.2 ⟨m - 2, by omega⟩ ⟨⟨m - 1, by omega⟩, by simp [Fin.lt_def]; omega⟩ y
    refine y0 (inj sc.2.1.1 ⟨m - 1, by omega⟩ i (fun g hg => hy g (l hg)) ?_)
    rwa [show n0 (⟨m - 1, by omega⟩ : Fin m) = fun a => if a ≤ ⟨m - 2, by omega⟩ then 1 else 0 from funext fun a => by
      have := a.2
      simp only [n0, Fin.ext_iff, Fin.le_def]; split_ifs <;> first | rfl | omega]
  obtain ⟨χ, c, e'⟩ := BaseChangeAndInduction.exists_charClass_of_dim_eq_one d
  obtain ⟨s, y, y0, hy⟩ := fix_cl (ρ := chr x χ) e' h
  obtain ⟨z, hz⟩ := unr_char (ι := Fin 1) (χ.comp GeneralLinearGroup.det) fun g hg => by
    have := hy g ⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => by
      rw [det_fin_one] at hg; rw [Subsingleton.elim a 0, Subsingleton.elim b 0, hg], hg⟩, fun a b l => by
        simp [Subsingleton.elim a b] at l⟩
    exact Units.ext (mul_right_cancel₀ (M₀ := ℂ) y0 (this.trans (one_mul (M := ℂ) y).symm))
  refine ⟨z, e' ▸ congrArg ch (MonoidHom.ext fun u => Units.ext ?_)⟩
  have := hz (GeneralLinearGroup.scalar _ u)
  rw [MonoidHom.comp_apply, BaseChangeAndInduction.det_sc] at this
  rw [om_eq_norm_cpow]; simpa using this
theorem nu_pi {ρ : Rp (GLv ι x.v)} {z} (e : cl ρ = ch (nu x z)) (g) : ρ.π g = (‖g.val.det‖ : ℂ) ^ z • 1 := by
  obtain ⟨s, T, i⟩ := cl_eq.1 e.symm
  refine LinearMap.ext fun y => ?_
  obtain ⟨y, rfl⟩ := T.surjective y
  rw [← i, reidx_pi, LinearMap.smul_apply, Module.End.one_apply, ← map_smul, ← det_reindexGL₂ s, ← GeneralLinearGroup.val_det_apply,
    ← om_eq_norm_cpow]; rfl
theorem segment_unramifiedChar_of_fixes_parahoric {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)} {μ} (h : IsSeg σ k Δ) (f : Fixes Δ (ParahoricSubgroup₂ x.v μ)) :
    ∃ z, cl σ = ch (nu x z) := by
  obtain ⟨c, g, β, π, r, e, q⟩ := h
  obtain ⟨s, hs⟩ := mackey.1 (fix_quo g.1 q f)
  obtain ⟨t, ht⟩ := e ⟨0, by omega⟩
  obtain ⟨_, a⟩ := fix_cl (ρ := σ) (by rw [ht, LocalHarmonicAnalysis.ClassTwistDual.cl_rx']) (hs ⟨0, by omega⟩)
  exact cusp_fix ⟨_, _, c, rfl⟩ a
theorem seg_dim {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)} {z} (h : IsSeg σ k Δ) (e : cl σ = ch (nu x z)) :
    m = 1 ∧ n = k + 1 := by
  have : m = 1 := by rw [← Fintype.card_fin m, ← dm_class_eq_card h.1.2.1, e, BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont z)]
  exact ⟨this, by simpa [this] using (LocalHarmonicAnalysis.DescendingProductExponents.seg_dual h).1⟩
theorem act_borel_eq_prod_norm_cpow_smul_one {π : ∀ i, Rp (GLv ((borel n).B i) x.v)} {z w : Fin n → ℂ} (e : ∀ i, cl (π i) = ch (nu x (z i))) {l p}
    (h : (borel n).HasLeviComponent l p) : act (borel n) π w l = (∏ a, (‖p.val a a‖ : ℂ) ^ (z a + w a + rhoB n a)) • 1 := by
  have : ∀ a, (l a).val.det = p.val a a := fun a => by
    have : Unique ((borel n).B a) := ⟨⟨⟨a, rfl⟩⟩, fun b => Subtype.ext b.2⟩
    rw [det_eq_elem_of_subsingleton _ ⟨a, rfl⟩, ← h.2]
  unfold act
  simp only [nu_pi (e _)]
  rw [Lc.map_smul', smul_smul, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Complex.cpow_add _ _ (norm_det_ne_zero _), this, rho_borel]; congr 1; ring
  · exact PiTensorProduct.map_one
theorem blocks_eq_borel {β : Blocks n} (h : β.r = n) : β = borel n := by
  obtain ⟨r, b, mo, su⟩ := β
  obtain rfl : r = n := h
  obtain rfl : b = id := funext fun a => Fin.ext (Fin.coe_orderIso_apply
    ((mo.strictMono_of_injective (Finite.injective_iff_surjective.2 su)).orderIsoOfSurjective b su) a)
  rfl
theorem seg_sph {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin 2) x.v)} (h : IsSeg σ k Δ) :
    ¬ Fixes Δ (ParahoricSubgroup₂ x.v fun _ => 0) := fun f => by
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  obtain ⟨z, e⟩ := segment_unramifiedChar_of_fixes_parahoric h f
  obtain ⟨Λ, Λ0, hΛ⟩ := AutomorphicRepresentationsGL.Red.gen_iff.1 (LocalCoefficients.PrincipalSeriesSegments.gen_seg (WeilDeligneTheory.F.psi_good x) h)
  have d := (seg_dim h e).2
  obtain ⟨y, y0, hy⟩ := f
  obtain ⟨c, g, β, π, hr, e', T, t1, t2⟩ := h
  obtain rfl := blocks_eq_borel (hr.trans d.symm)
  obtain ⟨f, f1, f2⟩ := lift_quo g.1 isCompact_parahoric₂ t1 t2 hy
  have ev : ∀ u, f.1 u = (‖u.val.det‖ : ℂ) ^ z • f.1 1 := fun u => by
    obtain ⟨p, hp, s, j, hj, rfl⟩ := borel_weyl_iwahori_decomposition u
    have up : IsUpperTriangular₂ p := fun a b k => hp a b (by simpa [m0] using k)
    obtain ⟨l, hl⟩ := (borel 2).exists_hasLeviComponent (p := p) up
    have K := mul_mem (pw_mem_integralGL s) hj.1
    have : f.1 (1 * (pw x.v s * j)) = f.1 1 := congrFun (congrArg Subtype.val (f1 _ ⟨K, fun _ _ k => by simp at k⟩)) 1
    rw [mul_assoc, (mem_I.1 f.2).2 l p _ hl, act_borel_eq_prod_norm_cpow_smul_one (z := fun _ => z) (fun i => by
      obtain ⟨t, ht⟩ := e' i; rw [ht, LocalHarmonicAnalysis.ClassTwistDual.cl_rx', e]) hl, ← one_mul (_ * j), this, one_mul, Units.val_mul, det_mul,
      norm_mul, norm_det_integralGLSubgroup K, mul_one, up.det, norm_prod, cpow_prod _ _ fun _ => norm_nonneg _]
    simp only [show ∀ a, z + -rhoB (borel 2).r a + rhoB 2 a = z from fun a => neg_add_cancel_right z _]
    simp
  obtain ⟨-, li⟩ := AutomorphicRepresentationsGL.Red.line g y0 (c := fun u => (‖u.val.det‖ : ℂ) ^ z) fun u => by
    rw [← f2, ← t2 u _ f.2, ← map_smul]; congr 1; funext a
    show f.1 (a * u) = (‖u.val.det‖ : ℂ) ^ z • f.1 a
    rw [ev, ev a, smul_smul, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_comm]
  obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 (WeilDeligneTheory.F.psi_good x).2
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 Λ0
  have := hΛ ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
    (fun i j => by fin_cases i <;> fin_cases j <;> simp) w
  rw [li, superdiagonalSum_fin] at this
  simp [Fin.sum_univ_two] at this
  exact ht (Circle.ext (mul_right_cancel₀ hw (this.symm.trans (one_mul _).symm)))
theorem injective_of_segment_fixes_parahoric (n : ℕ) : ∀ {m k} {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)} {μ}, IsSeg σ k Δ →
    Fixes Δ (ParahoricSubgroup₂ x.v μ) → Function.Injective μ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m k σ Δ μ h f a b e
  by_contra ne
  by_cases h3 : ∃ c, c ≠ a ∧ c ≠ b
  swap
  · push Not at h3
    have k : ∀ c, μ c = μ a := fun c => if e' : c = a then e' ▸ rfl else (h3 c e').symm ▸ e.symm
    obtain rfl : n = 2 := by
      rw [← Fintype.card_fin n, ← Finset.card_pair ne, ← Finset.card_univ]; congr 1
      exact (Finset.eq_univ_iff_forall.2 fun c => by simpa [or_iff_not_imp_left] using h3 c).symm
    exact seg_sph h (fix_mono (parahoricSubgroup_mono fun c d l => by simp [k] at l) f)
  obtain ⟨c, ca, cb⟩ := h3
  have n1 := c.pos
  let L : Fin n := ⟨n - 1, by omega⟩
  let s := Equiv.swap c L
  have sL : ∀ d, d ≠ c → s d ≠ L := fun d k e => k (s.injective (e.trans (Equiv.swap_apply_left _ _).symm))
  have ss : ∀ d, s (s d) = d := Equiv.swap_apply_self _ _
  let β : Blocks n := ⟨2, fun d => if d = L then 1 else 0, fun d d' l => by
    dsimp only; split_ifs with e1 e2
    · rfl
    · exact absurd (Fin.ext (by have := d'.2; simp [e1, L, Fin.le_def] at l ⊢; omega)) e2
    · simp
    · rfl, fun i => by
    fin_cases i
    exacts [⟨s a, if_neg (sL a ca.symm)⟩, ⟨L, if_pos rfl⟩]⟩
  have R : unipotentRadicalGL (AutomorphicRepresentationsGL.Red.mu β) x.K = unipotentRadicalGL (n0 L) _ := Subgroup.ext fun u => by
    rw [mem_unipotentRadicalGL, mem_unipotentRadicalGL]
    refine forall₂_congr fun d d' => imp_congr_left ?_
    simp only [AutomorphicRepresentationsGL.Red.mu, β, n0]; split_ifs <;> simp
  obtain ⟨y, y0, hy⟩ := fixes_parahoricSubgroup_comp_perm s f
  obtain ⟨ν, i, l⟩ := ex_inj (x := x) (μ ∘ s)
  have nc : y ∉ cv Δ.π (unipotentRadicalGL (AutomorphicRepresentationsGL.Red.mu β) _) := fun k => y0 (inj h.2.1.1 L i (fun g hg => hy g (l hg)) (R ▸ k))
  obtain ⟨α, g, q, q1, q2, -⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.fac (β := β) h.2.1 (q0 := (cv Δ.π (unipotentRadicalGL (AutomorphicRepresentationsGL.Red.mu β) _)).mkQ)
    (fun e => nc (by simpa using LinearMap.congr_fun e y)) fun u hu w =>
      (Submodule.Quotient.eq _).2 (action_sub_mem_coinvariantsKer (Blocks.hasLeviComponent_one_iff.1 hu) w)
  have q0 : q ≠ 0 := fun e => by
    choose w hw using fun i => @exists_ne _ (g i).2.1 0
    obtain ⟨w', e'⟩ := q1 (tprod ℂ w)
    exact tprod_ne hw (by rw [← e', e]; rfl)
  have kq := (LocalHarmonicAnalysis.DescendingProductExponents.jacI x n m k σ Δ β h (LinearMap.ker q) (fun l p e w hw => by
    rw [LinearMap.mem_ker] at hw ⊢; rw [q2 l p w e, hw, map_zero]) (coinvariantsKer_le₂ fun u hu w => by
      rw [LinearMap.mem_ker, map_sub, q2 1 u w (Blocks.hasLeviComponent_one_iff.2 hu), act_one, sub_self])).resolve_right
        (mt LinearMap.ker_eq_top.1 q0)
  have F := fixes_of_act_fixed_ne_zero (z := 0) (π := α) (J := fun i => ParahoricSubgroup₂ x.v fun d : β.B i => (μ ∘ s) d.1) (fun _ => parahoricSubgroup_le_integralGL) (y := q y)
    (fun e => nc (kq ▸ e)) (fun l hl => by rw [← q2 l _ y (β.hasLeviComponent_levi l), hy _ (levi_mem_parahoricSubgroup hl)]) (0 : Fin 2)
  obtain ⟨j, hj⟩ := (LocalHarmonicAnalysis.DescendingProductExponents.jacE x n m k σ Δ β α h g).1 ((emb_fr h.2.1).2 ⟨q, q0, q2⟩) (0 : Fin 2)
  have I := ih _ ((Fintype.card_subtype_lt (x := L) (by simp [β])).trans_eq (Fintype.card_fin n)) hj ((fixes_reindex_parahoricSubgroup_iff _).2 F)
  have I' := I.of_comp_right (Equiv.surjective _)
  have := I' (a₁ := ⟨s a, if_neg (sL a ca.symm)⟩) (a₂ := ⟨s b, if_neg (sL b cb.symm)⟩) (by simpa [ss] using e)
  exact ne (s.injective (congrArg Subtype.val this))
end AutomorphicTensorProduct.ParahoricSubgroups
