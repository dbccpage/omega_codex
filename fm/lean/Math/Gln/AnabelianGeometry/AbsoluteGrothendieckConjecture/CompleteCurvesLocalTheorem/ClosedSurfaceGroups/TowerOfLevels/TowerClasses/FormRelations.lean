import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.WeightBases

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weight_one_zero_span_splitting (X : Ctx p) (M : L0.Mod X) :
    (∀ φ ∈ ContinuousPadicComplexHoms p M.V, ∃ φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 1), φ - φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) ∧
    Disjoint (Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 1)) (Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) := by
  have hG := X.hyp.1
  obtain ⟨H, m, x, w, hHo, hH0, hK, hx, hsp, hli⟩ := exists_weight_eigenbasis_hom X.ρ hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2.2 X.w01 (exists_pair_foxDerivationMatrix₂ M).1
  have hmem : ∀ i, x i ∈ HomsOfWeight₂ p X.ρ M.V (w i) := fun i => ⟨H, hHo, hH0, (hx i).2⟩
  constructor
  · intro φ hφ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφ)
    refine ⟨∑ i, if w i = 1 then c i • x i else 0, Submodule.sum_mem _ fun i _ => ?_, ?_⟩
    · split_ifs with h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (h ▸ hmem i))
      · exact zero_mem _
    · rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun i _ => ?_
      split_ifs with h
      · rw [sub_self]
        exact zero_mem _
      · rw [sub_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ((hx i).1.resolve_right h ▸ hmem i))
  · have hd := hli.disjoint_span_image (s := {i | w i = 1}) (t := {i | w i = 0})
      (Set.disjoint_left.2 fun i h1 h0 => by simp only [Set.mem_ofPred_eq] at h1 h0; omega)
    refine hd.mono (Submodule.span_le.2 fun φ hφ => ?_) (Submodule.span_le.2 fun φ hφ => ?_)
    · obtain ⟨c, h0, rfl⟩ := weight_one_hom_eq_sum_basis p X.ρ SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hG.1 hHo hH0 hK hx hsp hli φ hφ
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases (hx i).1 with h | h
      · rw [h0 i h, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
    · obtain ⟨H', hH'o, -, hφe⟩ := hφ
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφe.1)
      have hle : H ⊓ H' ≤ H := inf_le_left
      have hK2 := cl_keeps_mono p X.ρ hle hK
      have hH2o : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
        rw [Subgroup.coe_inf]; exact hHo.inter hH'o
      have hxw := fun j => weightVector_of_eigenvector p X.ρ (hle.trans hH0) hK2 (cl_eig_mono p X.ρ hle (hx j).2)
      have hφw : SenOperatorOnFunctions.WtA p (acW p X.ρ M.V) (H ⊓ H') 0 (∑ i, c i • x i) := by
        rw [hc]; exact weightVector_of_eigenvector p X.ρ (hle.trans hH0) hK2 (cl_eig_mono p X.ρ inf_le_right hφe)
      rw [← hc]
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases (hx i).1 with h | h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
      · rw [weight_one_coeff_eq_zero_of_weight_zero hG.1 _ hH2o x w hxw hli c hφw i h, zero_smul]
        exact zero_mem _

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_mem_ab_eq₃ {X : Ctx p} (M : L0.Mod X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  exact hP.2.2.2.1 a

theorem isHom_ab_coord₇ {X : Ctx p} (M : L0.Mod X) (i : Fin M.h) : IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  exact hP.2.2.1 i

theorem eq_zero_of_sum_mul_form_ab_eq_zero {X : Ctx p} {M : L0.Mod X} (z : Pt M) (la : Fin (M.d + 1) → ℂ_[p])
    (h : ∀ v ∈ M.V, ∑ j, la j * form (z.c j) (M.ab v) = 0) : la = 0 := by
  refine funext (Fintype.linearIndependent_iff.mp z.c_ind la (funext fun i => ?_))
  obtain ⟨v, hv, e⟩ := exists_mem_ab_eq₃ M (Pi.single i 1)
  have := h v hv
  rw [e, ← form_sum_smul₅, form_single_one₇] at this
  exact this

theorem exists_eq_sum_form_of_mem_span_weight_one₃ (hI : In p) (X : Ctx p) (M : L0.Mod X) (z : Pt M) (hM : M.IsFull) (φ : M.V → ℂ_[p])
    (hφ : φ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 1)) :
    ∃ la : Fin (M.d + 1) → ℂ_[p], φ = fun v : M.V => ∑ j, la j * form (z.c j) (M.ab v) := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨H, h1, h2, h3⟩ := id hφ
    obtain ⟨l, hl⟩ := ht_factor (exists_pair_foxDerivationMatrix₂ M).1 (isHom_ab_coord₇ M) (exists_mem_ab_eq₃ M) h3.1 fun v hv => (hM v).1 hv φ hφ
    have e : φ = fun v : M.V => form l (M.ab v) :=
      funext fun v => (hl v).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    have hw : M.ClosedFormHasWeight 1 l := by
      unfold Mod.ClosedFormHasWeight
      rwa [← e]
    obtain ⟨la, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp ((((hI.ex.2.2.2 X).2.2 M).2.2.2.2 z).1 l hw)
    exact ⟨la, e.trans (funext fun v => form_sum_smul₅ la z.c _)⟩
  | zero => exact ⟨0, funext fun v => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, funext fun v => by simp [add_mul, Finset.sum_add_distrib]⟩
  | smul s f _ hf =>
    obtain ⟨a, rfl⟩ := hf
    exact ⟨s • a, funext fun v => by simp [Finset.mul_sum, mul_assoc]⟩

theorem exists_matrix_eq_sum_form_of_weight_zero_vanish (hI : In p) (X : Ctx p) (M : L0.Mod X) (z : Pt M) :
    ∃ L : Matrix (Fin M.h) (Fin (M.d + 1)) ℂ_[p], ∀ (g : ℕ) (G : GaussField₂ p g) (η : Fin M.h → G.CC),
      (∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 0 c → G.frm c η = 0) → ∀ i, η i = ∑ j, G.io (L i j) * G.frm (z.c j) η := by
  classical
  obtain ⟨act, c, up, U, hP, -, hB, hc, -⟩ := (((hI.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨-, -, -, hupc, -, -, hup, hind⟩ := hB.1
  let u : Fin M.e → Fin M.h → ℂ_[p] := fun l i => up l (toV p (Pi.single i 1))
  have tadd : ∀ a b : M.B, toV p (a + b) = toV p a + toV p b := fun a b => funext fun i => by simp [toV]
  have tcont : Continuous fun a : M.B => toV p a :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have add_pow_frobenius : ∀ (w : Fin M.h → ℂ_[p]) (a b : M.B), form w (a + b) = form w a + form w b := fun w a b => by
    simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have zcc : Continuous (GaussFieldAbelConverse.zc p) := (rankOneBaseCp p).ι_cont
  have fcont : ∀ w : Fin M.h → ℂ_[p], Continuous fun a : M.B => form w a := fun w =>
    continuous_finsetSum _ fun i _ => (zcc.comp (continuous_apply i)).mul continuous_const
  have hu : ∀ l a, up l (toV p a) = form (u l) a := fun l a => by
    let D : M.B →+ ℂ_[p] := AddMonoidHom.mk' (fun a => up l (toV p a) - form (u l) a) fun a b => by
      rw [tadd, map_add, add_pow_frobenius]; ring
    have hD : Continuous D := ((hupc l).comp tcont).sub (fcont _)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isCompact_range hD).isBounded
    have := ht_lin_zero D (fun k => by simp [D, u, form_single_one₇]) C fun b => hC _ ⟨b, rfl⟩
    exact sub_eq_zero.1 (DFunLike.congr_fun this a)
  have hw : ∀ l, M.ClosedFormHasWeight 0 (u l) := fun l => by
    refine ⟨act.G, act.G_open, hP.1, ⟨(fcont _).comp (continuous_pi fun i => (hP.2.2.1 i).1.domRestrict),
      fun v w => ?_⟩, fun σ hσ v hv => ?_⟩
    · rw [← add_pow_frobenius]
      exact congrArg _ (funext fun i => (hP.2.2.1 i).2 _ v.2 _ w.2)
    · have e : toV p (M.ab (X.ρ σ v)) = act (σ : padicInertiaSubgroup p) (toV p (M.ab v)) := funext (hP.2.2.2.2 σ hσ v v.2)
      change form (u l) (M.ab (X.ρ σ v)) = _ * _ • form (u l) (M.ab v)
      rw [← hu, ← hu, e, hup σ hσ]
      simp
  have hli : LinearIndependent ℂ_[p] (Sum.elim z.c u) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h0 : ∀ a : M.B, ∑ j, g (.inl j) * c j (toV p a) + ∑ l, g (.inr l) * up l (toV p a) = 0 := fun a => by
      have := congrArg (fun w => form w a) hg
      simp only [form_sum_smul₅] at this
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
      simp only [hc, hu]
      rw [this]
      simp [form]
    have h1 := hind (fun j => g (.inl j)) (fun l => g (.inr l)) fun a => by
      obtain ⟨n, b, e⟩ : ∃ (n : ℕ) (b : M.B), p ^ n • a = toV p b := by
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ hp1
        refine ⟨n, fun i => ⟨(p : ℚ_[p]) ^ n * a i, ?_⟩, funext fun i => by simp [toV]⟩
        rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
        exact (norm_le_pi_norm a i).trans hn.le
      have := h0 b
      rw [← e] at this
      simp only [map_nsmul] at this
      simp only [nsmul_eq_mul, mul_left_comm _ ((p ^ n : ℕ) : ℂ_[p]), ← Finset.mul_sum, ← mul_add] at this
      exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    rintro (j | l)
    · exact congrFun h1.1 j
    · exact congrFun h1.2 l
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simp [Mod.h])
  have hex : ∀ i : Fin M.h, ∃ g : Fin (M.d + 1) ⊕ Fin M.e → ℂ_[p], ∑ s, g s • Sum.elim z.c u s = Pi.single i 1 :=
    fun i => (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp ▸ Submodule.mem_top)
  choose g hg using hex
  refine ⟨fun i j => g i (.inl j), fun n G η hη i => ?_⟩
  have e1 : η i = G.frm (Pi.single i 1) η := by
    simp only [GF.frm]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  have e2 : ∀ {ι : Type} [Fintype ι] (la : ι → ℂ_[p]) (w : ι → Fin M.h → ℂ_[p]),
      G.frm (∑ s, la s • w s) η = ∑ s, G.io (la s) * G.frm (w s) η := fun la w => by
    simp only [GF.frm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e1, ← hg i, e2, Fintype.sum_sum_type]
  simp [hη _ (hw _)]

theorem weightZeroOneDecomposition_holds₆ (hI : In p) : WeightZeroOneDecomposition p := by
  refine ⟨fun X M z hM => ?_, axSenTate_open_subgroup_invariants⟩
  obtain ⟨hs, hd⟩ := weight_one_zero_span_splitting X M
  have h1 : ∀ φ ∈ ContinuousPadicComplexHoms p M.V, ∃ la : Fin (M.d + 1) → ℂ_[p],
      (fun v : M.V => φ v - ∑ j, la j * form (z.c j) (M.ab v)) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0) := by
    intro φ hφ
    obtain ⟨φ1, a1, a2⟩ := hs φ hφ
    obtain ⟨la, rfl⟩ := exists_eq_sum_form_of_mem_span_weight_one₃ hI X M z hM φ1 a1
    exact ⟨la, a2⟩
  refine ⟨h1, fun Ω _ _ y => ?_, exists_matrix_eq_sum_form_of_weight_zero_vanish hI X M z⟩
  let S : (Fin (M.d + 1) → ℂ_[p]) →ₗ[ℂ_[p]] (M.V → ℂ_[p]) :=
    { toFun := fun la v => ∑ j, la j * form (z.c j) (M.ab v)
      map_add' := fun a b => funext fun v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => funext fun v => by simp [Finset.mul_sum, mul_assoc] }
  have hS1 : ∀ la, S la ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 1) := fun la => by
    have : S la = ∑ j, la j • fun v : M.V => form (z.c j) (M.ab v) := funext fun v => by simp [S]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (z.c_wt j))
  have uniq : ∀ (φ : M.V → ℂ_[p]) la la', φ - S la ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0) →
      φ - S la' ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0) → la = la' := fun φ la la' a b => by
    have c : S (la - la') ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0) := by
      have := sub_mem b a
      rwa [sub_sub_sub_cancel_left, ← map_sub] at this
    have d := (Submodule.disjoint_def.1 hd) _ (hS1 _) c
    exact sub_eq_zero.1 (eq_zero_of_sum_mul_form_ab_eq_zero z _ fun v hv => congrFun d ⟨v, hv⟩)
  choose Λ hΛ using fun φ : ContinuousPadicComplexHoms p M.V => h1 φ φ.2
  have hΛ' : ∀ φ : ContinuousPadicComplexHoms p M.V, (φ : M.V → ℂ_[p]) - S (Λ φ) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0) := hΛ
  let Λl : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] (Fin (M.d + 1) → ℂ_[p]) :=
    { toFun := Λ
      map_add' := fun a b => uniq _ _ _ (hΛ' _) (by
        have := add_mem (hΛ' a) (hΛ' b)
        rwa [sub_add_sub_comm, ← map_add] at this)
      map_smul' := fun s a => uniq _ _ _ (hΛ' _) (by
        have := Submodule.smul_mem _ s (hΛ' a)
        rwa [smul_sub, ← map_smul] at this) }
  have hsub : ∀ k, Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V k) ≤ ContinuousPadicComplexHoms p M.V := fun k =>
    Submodule.span_le.2 fun φ ⟨_, _, _, h⟩ => h.1
  have key : ∀ 𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω, IsEv z y 𝒴 → ∀ φ, 𝒴 φ = ∑ j, Λ φ j • y j := fun 𝒴 h φ => by
    have z0 : ∀ ψ (hψ : ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)), 𝒴 ⟨ψ, hsub 0 hψ⟩ = 0 := fun ψ hψ => by
      induction hψ using Submodule.span_induction with
      | mem ψ hψ => exact h.1 _ hψ
      | zero => exact map_zero 𝒴
      | add f g hf hg a b => exact (map_add 𝒴 ⟨f, hsub 0 hf⟩ ⟨g, hsub 0 hg⟩).trans (by rw [a, b, add_zero])
      | smul s f hf a => exact (map_smul 𝒴 s ⟨f, hsub 0 hf⟩).trans (by rw [a, smul_zero])
    let f : Fin (M.d + 1) → ContinuousPadicComplexHoms p M.V := fun j => ⟨fun v => form (z.c j) (M.ab v), hsub 1 (Submodule.subset_span (z.c_wt j))⟩
    have e : φ = ⟨_, hsub 0 (hΛ' φ)⟩ + ∑ j, Λ φ j • f j := Subtype.ext (funext fun v => by simp [S, f])
    conv_lhs => rw [e, map_add, z0 _ (hΛ' φ), zero_add, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h.2 j (f j) fun _ => rfl]
  refine ⟨(Fintype.linearCombination ℂ_[p] y).comp Λl, ⟨fun φ hφ => ?_, fun j φ hφ => ?_⟩, fun 𝒴 h => ?_⟩
  · have : Λ φ = 0 := uniq _ _ _ (hΛ' φ) (by simpa using Submodule.subset_span hφ)
    simp [Λl, this]
  · have : Λ φ = Pi.single j 1 := uniq _ _ _ (hΛ' φ) (by
      have : (φ : M.V → ℂ_[p]) = S (Pi.single j 1) := funext fun v => by simp [S, hφ v, Pi.single_apply]
      rw [← this, sub_self]
      exact zero_mem _)
    simp [Λl, this]
  · exact LinearMap.ext fun φ => (key 𝒴 h φ).trans (by simp [Λl, Fintype.linearCombination_apply])

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc
end
