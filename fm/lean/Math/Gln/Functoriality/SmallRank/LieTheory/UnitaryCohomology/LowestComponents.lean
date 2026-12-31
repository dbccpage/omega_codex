import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Statement
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.CochainCoefficients
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Majorisation
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
def finsetIndicatorReal (I : Finset ι) : ι → ℝ := fun a => if a ∈ I then 1 else 0
theorem creation_annihilation_apply_diag (a : ι) (y : FockSpace ι V) (I : Finset ι) : pc a (pa a y) I = if a ∈ I then y I else 0 := by
  rw [creation_annihilation_apply, Finset.sum_eq_single I (fun T _ h => by rw [eps_mul_transpose_apply]; simp [Ne.symm h]) (by simp)]
  rw [eps_mul_transpose_apply]; by_cases h : a ∈ I <;> simp [h]
theorem hi_low (E : ι → ι → End ℂ V) {r : ι → ℝ} {τ : ι → ℝ} {y : FockSpace ι V} (hw : Wt (Ep E) τ y)
    (hh : IsCompactHighestWeight sg r (Ep E) y) (y0 : y ≠ 0) :
    ∃ I, y I ≠ 0 ∧ Wt E (τ + finsetIndicatorReal I) (y I) ∧ IsCompactHighestWeight sg r E (y I) := by
  classical
  have hne : (Finset.univ.filter fun I => y I ≠ 0).Nonempty := by
    obtain ⟨I, hI⟩ := Function.ne_iff.1 y0; exact ⟨I, by simpa using hI⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image _ (fun I : Finset ι => ∑ i ∈ I, r i) hne
  have yI : y I ≠ 0 := by simpa using hI
  refine ⟨I, yI, fun a => ?_, fun a b h hab => ?_⟩
  · have := congrFun (hw a) I
    simp only [Ep, LinearMap.sub_apply, End.mul_apply, Pi.sub_apply, tX_apply₂, creation_annihilation_apply_diag, Pi.smul_apply] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]; simp only [finsetIndicatorReal, Pi.add_apply]; push_cast; split_ifs <;> simp [add_smul]
  · have hab' : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
    have := congrFun (hh a b h hab) I
    simp only [Ep, LinearMap.sub_apply, End.mul_apply, Pi.sub_apply, tX_apply₂, Pi.zero_apply, sub_eq_zero] at this
    rw [this, creation_annihilation_apply]
    refine Finset.sum_eq_zero fun K _ => ?_
    by_cases hc : (eps ℂ b * (eps ℂ a)ᵀ) I K = 0
    · simp [hc]
    obtain ⟨hb, ha, rfl⟩ := F_supp hab' hc
    by_contra hK
    have hK' : y (insert a (I.erase b)) ≠ 0 := fun e => hK (by simp [e])
    have := hmax _ (by simpa using hK')
    rw [Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h)), Finset.sum_erase_eq_sub hb] at this
    linarith
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem gen_wt (D : Dat sg V) {r : ι → ℝ} (hr : Function.Injective r) {v : V} {ν : ι → ℝ} (hv : Wt D.E ν v)
    (hvh : IsCompactHighestWeight sg r D.E v) {u : V} (hu : u ∈ Gen sg D.E v) (u0 : u ≠ 0) {σ : ι → ℝ} (hσ : Wt D.E σ u)
    (huh : IsCompactHighestWeight sg r D.E u) : σ = ν := by
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun m n h => Gn_monotone v h)).1 hu
  obtain ⟨t, ht⟩ := Gen_low D.kg hr hv hvh n u hn
  have h1 : D.ip (u - t • v) u = 0 := by
    refine Submodule.iSup_induction _ (motive := fun x => D.ip x u = 0) ht (fun p x hx => ?_) (by simp)
      (fun x y hx hy => by simp [hx, hy])
    obtain ⟨z, -, rfl⟩ := hx
    rw [D.ad _ _ p.2.1, huh _ _ p.2.1.symm p.2.2, map_zero]
  by_contra hne
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  have h2 : D.ip v u = 0 := by
    have e1 := D.ad a a rfl v u
    rw [hv a, hσ a] at e1
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, Complex.conj_ofReal] at e1
    have : ((ν a : ℂ) - σ a) * D.ip v u = 0 := by rw [sub_mul, e1, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by exact_mod_cast sub_eq_zero.1 h) (Ne.symm ha)
    · exact h
  simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, h2, smul_zero, sub_zero] at h1
  exact u0 (by by_contra h; have := D.pd.1 u h; simp [h1] at this)
theorem abs_fk_add_sub_le (r ν δ : ι → ℝ) (hδ : ∀ a, |δ a| ≤ 1) :
    |fk sg r (ν + δ) - fk sg r ν - (2 * ∑ a, ν a * δ a + ∑ a, δ a ^ 2)| ≤ 2 * (Fintype.card ι : ℝ) ^ 2 := by
  have e : fk sg r (ν + δ) - fk sg r ν - (2 * ∑ a, ν a * δ a + ∑ a, δ a ^ 2) =
      ∑ a, ∑ b, if sg a = sg b ∧ r b < r a then δ a - δ b else 0 := by
    simp only [fk, Pi.add_apply]
    have : ∀ a b, (if sg a = sg b ∧ r b < r a then ν a + δ a - (ν b + δ b) else 0) =
        (if sg a = sg b ∧ r b < r a then ν a - ν b else 0) + (if sg a = sg b ∧ r b < r a then δ a - δ b else 0) :=
      fun a b => by split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, add_sq, Finset.mul_sum]
    ring_nf
  rw [e]
  calc _ ≤ ∑ a, ∑ b, |if sg a = sg b ∧ r b < r a then δ a - δ b else 0| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : ι, ∑ _b : ι, (2 : ℝ) := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
        split_ifs
        · have := hδ a; have := hδ b; rw [abs_le] at *; constructor <;> linarith
        · simp
    _ = _ := by simp; ring
theorem top_gap {ν : ι → ℝ} {G : ℝ} (hG : ∀ a b, a ≠ b → G ≤ |ν a - ν b|) {J : Finset ι}
    (hJ : ∀ a ∈ J, ∀ b ∉ J, ν b < ν a) {I : Finset ι} (hc : I.card = J.card) (hIJ : I ≠ J) :
    ∑ a ∈ I, ν a + G ≤ ∑ a ∈ J, ν a := by
  have hne : (J \ I).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
    intro h; exact hIJ (Finset.eq_of_subset_of_card_le h (by omega)).symm
  have hc' : (J \ I).card = (I \ J).card := Finset.card_sdiff_comm hc.symm
  have hne' : (I \ J).Nonempty := by rw [← Finset.card_pos, ← hc']; exact Finset.card_pos.2 hne
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image _ ν hne
  obtain ⟨b0, hb0, hmax⟩ := Finset.exists_max_image _ ν hne'
  have hab : ν b0 + G ≤ ν a0 := by
    have h1 := hJ a0 (Finset.mem_sdiff.1 ha0).1 b0 (Finset.mem_sdiff.1 hb0).2
    have h2 := hG a0 b0 (fun e => (Finset.mem_sdiff.1 hb0).2 (e ▸ (Finset.mem_sdiff.1 ha0).1))
    rw [abs_of_pos (by linarith)] at h2; linarith
  have s1 : ((J \ I).card : ℝ) * ν a0 ≤ ∑ a ∈ J \ I, ν a := by
    rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hmin
  have s2 : ∑ a ∈ I \ J, ν a ≤ ((I \ J).card : ℝ) * ν b0 := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hmax
  have e := Finset.sum_sdiff_sub_sum_sdiff (s₁ := I) (s₂ := J) (f := ν)
  have hm : (1 : ℝ) ≤ (J \ I).card := by exact_mod_cast Finset.card_pos.2 hne
  rw [hc'] at s1 hm
  have hpos : 0 < ν a0 - ν b0 := by
    linarith [hJ a0 (Finset.mem_sdiff.1 ha0).1 b0 (Finset.mem_sdiff.1 hb0).2]
  have := mul_le_mul_of_nonneg_right hm hpos.le
  linarith
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
def MixedSignQuarticOperator (sg : ι → Bool) : End ℂ (FockSpace ι V) := ∑ a, ∑ b, if sg a = sg b then 0 else pc b * pa a * (pc a * pa b)
theorem dn_exp (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (y : FockSpace ι V) :
    (ipF ip y (MixedSignQuarticOperator sg y)).re = ∑ a, ∑ b, if sg a = sg b then 0 else nrm (ipF ip) (pc a (pa b y)) := by
  simp only [MixedSignQuarticOperator, LinearMap.sum_apply, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp
  · simp only [End.mul_apply, nrm]; rw [← ipF_pa_eq_ipF_pc, ← fockInner_creation_adjoint]
theorem gl_f : GlRelations fun a b => -((pc b * pa a : End ℂ (FockSpace ι V))) :=
  anticommutation_relations_gl (A := End ℂ (FockSpace ι V)) pc pa pa_mul_pc_eq_ite_sub pc_mul_pc_anticomm pa_mul_pa_anticomm
theorem dn_eq : (MixedSignQuarticOperator sg : End ℂ (FockSpace ι V)) = CasimirOperator₂ (fun a b => -((pc b * pa a : End ℂ (FockSpace ι V)))) -
    Om sg (fun a b => -((pc b * pa a : End ℂ (FockSpace ι V)))) := by
  simp only [MixedSignQuarticOperator, CasimirOperator₂, Om, if_true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp
  · refine LinearMap.ext fun f => ?_; simp [End.mul_apply]
theorem dn_comm (E : ι → ι → End ℂ V) (c d : ι) (h : sg c = sg d) : Ep E c d * MixedSignQuarticOperator sg = MixedSignQuarticOperator sg * Ep E c d := by
  have hK : CompactGlRelations sg (fun a b => -((pc b * pa a : End ℂ (FockSpace ι V)))) := fun a b c d _ _ => gl_f a b c d
  have hK' : CompactGlRelations (fun _ => true) (fun a b => -((pc b * pa a : End ℂ (FockSpace ι V)))) := fun a b c d _ _ => gl_f a b c d
  have c1 := commute_compactCasimir hK c d h
  have c2 := commute_compactCasimir hK' c d rfl
  have cf : Commute (-(pc d * pa c : End ℂ (FockSpace ι V))) (MixedSignQuarticOperator sg) := by
    rw [dn_eq]; exact (Commute.sub_right c2 c1)
  have ct : Commute (tX (E c d) : End ℂ (FockSpace ι V)) (MixedSignQuarticOperator sg) := by
    refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
    split_ifs
    · exact Commute.zero_right _
    · have h1 : ∀ x, Commute (tX (E c d) : End ℂ (FockSpace ι V)) (pc x) := fun x => tX_mul_tB_comm _ _
      have h2 : ∀ x, Commute (tX (E c d) : End ℂ (FockSpace ι V)) (pa x) := fun x => tX_mul_tB_comm _ _
      exact ((h1 b).mul_right (h2 a)).mul_right ((h1 a).mul_right (h2 b))
  have : Ep E c d = tX (E c d) + -(pc d * pa c) := sub_eq_add_neg _ _
  rw [this]; exact (ct.add_left cf).eq
theorem eps_mul_transpose_mul_apply {a b : ι} (hab : a ≠ b) (J K : Finset ι) :
    (eps ℂ b * (eps ℂ a)ᵀ * (eps ℂ a * (eps ℂ b)ᵀ)) J K = if J = K ∧ b ∈ J ∧ a ∉ J then 1 else 0 := by
  have ht : eps ℂ a * (eps ℂ b)ᵀ = (eps ℂ b * (eps ℂ a)ᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [ht, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  split_ifs with h
  · obtain ⟨rfl, hb, ha⟩ := h
    simp only [F_val hab, hb, ha, not_false_eq_true, true_and]
    simp
  · refine Finset.sum_eq_zero fun L _ => ?_
    by_contra h0
    obtain ⟨hb, ha, hL⟩ := F_supp hab (left_ne_zero_of_mul h0)
    obtain ⟨hb', ha', hL'⟩ := F_supp hab (right_ne_zero_of_mul h0)
    have e : J.erase b = K.erase b := by
      have := congrArg (fun S => S.erase a) (hL.symm.trans hL')
      simpa [Finset.erase_insert (fun h => ha (Finset.mem_of_mem_erase h)),
        Finset.erase_insert (fun h => ha' (Finset.mem_of_mem_erase h))] using this
    exact h ⟨by rw [← Finset.insert_erase hb, e, Finset.insert_erase hb'], hb, ha⟩
def dn (sg : ι → Bool) (J : Finset ι) : ℝ := ∑ a, ∑ b, if sg a ≠ sg b ∧ b ∈ J ∧ a ∉ J then 1 else 0
theorem dn_diag (y : FockSpace ι V) (J : Finset ι) : MixedSignQuarticOperator sg y J = (dn sg J : ℂ) • y J := by
  simp only [MixedSignQuarticOperator, LinearMap.sum_apply, Finset.sum_apply, dn]
  push_cast
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : sg a = sg b
  · simp [h]
  · have hab : a ≠ b := fun e => h (e ▸ rfl)
    rw [if_neg h]
    simp only [pc, pa, tB_mul_tB, tB_apply, eps_mul_transpose_mul_apply hab]
    rw [Finset.sum_eq_single J (fun K _ hK => by simp [Ne.symm hK]) (by simp)]
    by_cases h2 : b ∈ J ∧ a ∉ J <;> simp [h, h2]
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem noncompact_part_fockInner (D : Dat sg V) {lam : ι → ℂ} (hinf : ∀ v, v ∈ Inf D.E lam) (y : FockSpace ι V) :
    (∑ a, ∑ b, if sg a = sg b then 0 else ((ipF (ι := ι) D.ip) y (Ep D.E a b (Ep D.E b a y))).re) =
      (UnitaryWhittaker.pp lam 2).re * nrm (ipF (ι := ι) D.ip) y - ((ipF (ι := ι) D.ip) y (tX (Om sg D.E) y)).re +
      ((ipF (ι := ι) D.ip) y (MixedSignQuarticOperator sg y)).re := by
  have e4 : ∀ a b, (if sg a = sg b then 0 else ((ipF (ι := ι) D.ip) y (Ep D.E a b (Ep D.E b a y))).re) =
      (if sg a = sg b then 0 else ((ipF (ι := ι) D.ip) y (tX (D.E a b * D.E b a) y)).re) +
      (if sg a = sg b then 0 else nrm (ipF (ι := ι) D.ip) (pc a (pa b y))) := fun a b => by
    split_ifs with h
    · simp
    · rw [exp_pair]; simp [h]
  have e5 : (∑ a, ∑ b, if sg a = sg b then 0 else ((ipF (ι := ι) D.ip) y (tX (D.E a b * D.E b a) y)).re) =
      ((ipF (ι := ι) D.ip) y (tX (CasimirOperator₂ D.E) y)).re - ((ipF (ι := ι) D.ip) y (tX (Om sg D.E) y)).re := by
    rw [re_fockInner_tX, re_fockInner_tX, ← Finset.sum_sub_distrib]
    have h1 : ∀ S, (D.ip (y S) (CasimirOperator₂ D.E (y S))).re - (D.ip (y S) (Om sg D.E (y S))).re =
        ∑ a, ∑ b, if sg a = sg b then 0 else (D.ip (y S) (D.E a b (D.E b a (y S)))).re := fun S => by
      rw [Cas_split (sg := sg)]; ring
    simp only [h1, re_fockInner_tX]
    have h2 : ∀ a b, (if sg a = sg b then 0 else ∑ S, (D.ip (y S) ((D.E a b * D.E b a) (y S))).re) =
        ∑ S, (if sg a = sg b then 0 else (D.ip (y S) (D.E a b (D.E b a (y S)))).re) := fun a b => by
      split_ifs <;> simp
    simp only [h2]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  have e6 : ((ipF (ι := ι) D.ip) y (tX (CasimirOperator₂ D.E) y)).re = (UnitaryWhittaker.pp lam 2).re * nrm (ipF (ι := ι) D.ip) y := by
    rw [re_fockInner_tX, nrm_F, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [Cas_inf (hinf (y S))]; exact re_ip_self_smul D.pd _ _
  simp only [e4, Finset.sum_add_distrib, e5, e6, dn_exp]
theorem gen_le {E : ι → ι → End ℂ V} {v : V} {S : Submodule ℂ V} (hv : v ∈ S)
    (hS : ∀ a b, sg a = sg b → ∀ u ∈ S, E a b u ∈ S) : Gen sg E v ≤ S := by
  refine iSup_le fun n => ?_
  induction n with
  | zero => exact (Submodule.span_singleton_le_iff_mem _ _).2 hv
  | succ n ih =>
    refine sup_le ih (iSup_le fun p => ?_)
    rintro _ ⟨x, hx, rfl⟩; exact hS _ _ p.2 x (ih hx)
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
def HS (E : ι → ι → End ℂ V) (sg : ι → Bool) (ν : ι → ℝ) (J : Finset ι) : Submodule ℂ (FockSpace ι V) where
  carrier := {f | f ∈ Deg ι V J.card ∧ Wt (Ep E) (ν - finsetIndicatorReal J) f ∧ IsCompactHighestWeight sg ν (Ep E) f}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun a => by rw [map_add, ha.2.1 a, hb.2.1 a, smul_add],
    fun a b h h' => by rw [map_add, ha.2.2 a b h h', hb.2.2 a b h h', add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun a => by simp, fun a b _ _ => by simp⟩
  smul_mem' c f hf := ⟨Submodule.smul_mem _ _ hf.1, fun a => by rw [map_smul, hf.2.1 a, smul_comm],
    fun a b h h' => by rw [map_smul, hf.2.2 a b h h', smul_zero]⟩
theorem HS_st (E : ι → ι → End ℂ V) (ν : ι → ℝ) (J : Finset ι) (T : End ℂ (FockSpace ι V))
    (hT : ∀ a b, sg a = sg b → Ep E a b * T = T * Ep E a b) (hD : ∀ f ∈ Deg ι V J.card, T f ∈ Deg ι V J.card) :
    ∀ f ∈ HS E sg ν J, T f ∈ HS E sg ν J := fun f hf =>
  ⟨hD f hf.1, fun a => by rw [← End.mul_apply, hT a a rfl, End.mul_apply, hf.2.1 a, map_smul],
    fun a b h h' => by rw [← End.mul_apply, hT a b h, End.mul_apply, hf.2.2 a b h h', map_zero]⟩
theorem HS_J (E : ι → ι → End ℂ V) {ν : ι → ℝ} {J : Finset ι} (hJ : ∀ a ∈ J, ∀ b ∉ J, ν b < ν a)
    {f : FockSpace ι V} (hf : f ∈ HS E sg ν J) : Wt E ν (f J) ∧ IsCompactHighestWeight sg ν E (f J) := by
  refine ⟨fun a => ?_, fun a b h hab => ?_⟩
  · have := congrFun (hf.2.1 a) J
    simp only [Ep, LinearMap.sub_apply, End.mul_apply, Pi.sub_apply, tX_apply₂, creation_annihilation_apply_diag, Pi.smul_apply] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]; simp only [finsetIndicatorReal]; push_cast; split_ifs <;> simp [sub_smul]
  · have hab' : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
    have := congrFun (hf.2.2 a b h hab) J
    simp only [Ep, LinearMap.sub_apply, End.mul_apply, Pi.sub_apply, tX_apply₂, Pi.zero_apply, sub_eq_zero] at this
    rw [this, creation_annihilation_apply]
    refine Finset.sum_eq_zero fun K _ => ?_
    by_cases hc : (eps ℂ b * (eps ℂ a)ᵀ) J K = 0
    · simp [hc]
    obtain ⟨hb, ha, -⟩ := F_supp hab' hc
    exact absurd (hJ b hb a ha) (not_lt.2 hab.le)
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem tX_mul_tX (A B : End ℂ V) : (tX A : End ℂ (FockSpace ι V)) * tX B = tX (A * B) := rfl
theorem sum_mul_finsetIndicatorReal (ν : ι → ℝ) (I : Finset ι) : ∑ a, ν a * finsetIndicatorReal I a = ∑ a ∈ I, ν a := by
  simp [finsetIndicatorReal, mul_ite, Finset.sum_ite_mem]
theorem sum_finsetIndicatorReal_sq (I : Finset ι) : ∑ a, finsetIndicatorReal I a ^ 2 = I.card := by
  simp [finsetIndicatorReal, ite_pow, Finset.sum_ite_mem]
theorem ext_step (hch : CharacteristicIdentity) (D : Dat sg V) {lam : ι → ℂ} (hinf : ∀ v, v ∈ Inf D.E lam) {n} (hs : Sep n lam)
    (hn : Fintype.card ι ≤ n) {ν : ι → ℝ} (hmin : ∀ w, fk sg ν ν * nrm D.ip w ≤ (D.ip w (Om sg D.E w)).re)
    {v : V} (v0 : v ≠ 0) (hν : Wt D.E ν v) (hνh : IsCompactHighestWeight sg ν D.E v) {G : ℝ}
    (hG : ∀ a b, a ≠ b → G ≤ |ν a - ν b|) (hG' : 4 * (Fintype.card ι : ℝ) ^ 2 + 2 * Fintype.card ι < G)
    (J : Finset ι) (hJ : ∀ a ∈ J, ∀ b ∉ J, ν b < ν a) :
    ∃ I : Finset ι, I.card = J.card ∧
      2 * (∑ i ∈ I, lam i).re = fk sg ν ν - fk sg ν (ν - finsetIndicatorReal J) - dn sg J + J.card := by
  set N := (Fintype.card ι : ℝ) with hN
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set ω := fk sg ν ν
  have hr : Function.Injective ν := fun a b e => by
    by_contra h; have := hG a b h; rw [e, sub_self, abs_zero] at this; nlinarith
  have hΩ : Om sg D.E v = (ω : ℂ) • v := Om_eq_smul_of_highestWeight D.kg hr hν hνh
  have hj : J.card ≤ n := (Finset.card_le_univ J).trans hn
  have pdW : LocalHarmonicAnalysis.PD (ipF (ι := ι) D.ip) := fockInner_posDef D.pd
  have glE' : GlRelations (Ep D.E) := (FK_Ep_of_gl D.gl).gl
  have kgE' : CompactGlRelations sg (Ep D.E) := fun a b c d _ _ => glE' a b c d
  obtain ⟨U0, hU0f, hvU0, hyp312⟩ := D.fin v
  have : FiniteDimensional ℂ (Gen sg D.E v) := Submodule.finiteDimensional_of_le (gen_le hvU0 hyp312)
  have := pi_fd (ι := ι) (Gen sg D.E v)
  set SF := piS (ι := Finset ι) (Gen sg D.E v) ⊓ Deg ι V J.card
  have : FiniteDimensional ℂ SF := Submodule.finiteDimensional_of_le inf_le_left
  have stSF : ∀ a b, sg a = sg b → ∀ f ∈ SF, Ep D.E a b f ∈ SF := fun a b h f hf => ⟨mem_piS_iff_forall_mem.2 fun S => by
      simp only [Ep, LinearMap.sub_apply, End.mul_apply, Pi.sub_apply, tX_apply₂]
      rw [creation_annihilation_apply]
      exact Submodule.sub_mem _ (Gen_st v h (mem_piS_iff_forall_mem.1 hf.1 S))
        (Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (mem_piS_iff_forall_mem.1 hf.1 T)),
    Ep_mem_deg D.E a b hf.2⟩
  set w0 : FockSpace ι V := Pi.single J v with hw0
  have hwZeroMem : w0 ∈ SF := ⟨mem_piS_iff_forall_mem.2 fun S => by
      by_cases h : S = J
      · subst h; simpa [hw0] using mem_Gen (sg := sg) (E := D.E) v (n := 0) (Submodule.mem_span_singleton_self v)
      · simp [hw0, h], fun S hS => by
        have : S ≠ J := fun e => hS (e ▸ rfl)
        simp [hw0, Pi.single_apply, this]⟩
  have w00 : w0 ≠ 0 := fun e => v0 (by simpa [hw0] using congrFun e J)
  obtain ⟨u, huSF, u0, τ, hτ, hτh, hle⟩ := low pdW kgE' D.isCompactAdjoint_fockAction hr stSF hwZeroMem w00
  have nw : nrm (ipF (ι := ι) D.ip) w0 = nrm D.ip v := by
    rw [nrm_F, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h, nrm]) (by simp)]; simp [hw0]
  have nv : 0 < nrm D.ip v := D.pd.1 v v0
  have hfkτ : fk sg ν τ ≤ ω - 2 * ∑ a ∈ J, ν a + N ^ 2 := by
    have h1 := exp_w0 D hν hΩ J
    rw [show ((ipF (ι := ι) D.ip) w0 w0).re = nrm (ipF (ι := ι) D.ip) w0 from rfl, nw] at hle
    exact le_of_mul_le_mul_right (hle.trans h1) nv
  obtain ⟨I0, hI0, hw0', hh0⟩ := hi_low D.E hτ hτh u0
  have hc0 : I0.card = J.card := by by_contra h; exact hI0 (huSF.2 I0 h)
  have hτν : τ + finsetIndicatorReal I0 = ν := gen_wt D hr hν hνh (mem_piS_iff_forall_mem.1 huSF.1 I0) hI0 hw0' hh0
  have hτ' : τ = ν + (-finsetIndicatorReal I0) := by rw [← hτν]; ext a; simp
  have hd0 := abs_fk_add_sub_le (sg := sg) ν ν (-finsetIndicatorReal I0) (fun a => by simp [finsetIndicatorReal]; split_ifs <;> simp)
  rw [← hτ'] at hd0
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_sq, sum_mul_finsetIndicatorReal, sum_finsetIndicatorReal_sq] at hd0
  rw [← hN] at hd0
  have hIJ : I0 = J := by
    by_contra h
    have := top_gap hG hJ hc0 h
    rw [abs_le] at hd0
    have : (0 : ℝ) ≤ I0.card := Nat.cast_nonneg _
    nlinarith [hd0.1, hfkτ]
  have hτJ : τ = ν - finsetIndicatorReal J := by rw [hτ', ← hIJ]; ext a; simp [sub_eq_add_neg]
  have huH : u ∈ HS D.E sg ν J := ⟨huSF.2, by rw [← hτJ]; exact hτ, hτh⟩
  have hcasC : ∀ a b, sg a = sg b → Ep D.E a b * CasimirOperator₂ (Ep D.E) = CasimirOperator₂ (Ep D.E) * Ep D.E a b := fun a b _ =>
    commute_compactCasimir (sg := fun _ => true) (fun a b c d _ _ => glE' a b c d) a b rfl
  have Hst := HS_st D.E ν J (CasimirOperator₂ (Ep D.E)) hcasC (fun f hf => Cas_deg D.E hf)
  have H0 : HS D.E sg ν J ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨u, huH, u0⟩
  obtain ⟨y, hyH, y0, I, hI, hcas⟩ := exists_casimir_eigenvector_fock hch D.gl hinf hs hj (fun f (hf : f ∈ HS D.E sg ν J) => hf.1) Hst H0
  refine ⟨I, hI, ?_⟩
  have inj : ∀ f ∈ HS D.E sg ν J, f J = 0 → f = 0 := by
    intro f hf hfJ; by_contra f0
    obtain ⟨I1, h1, hw1, hh1⟩ := hi_low D.E hf.2.1 hf.2.2 f0
    have hI1J : I1 ≠ J := fun e => h1 (e ▸ hfJ)
    have hc1 : I1.card = J.card := by by_contra h; exact h1 (hf.1 I1 h)
    have hm := hmin (f I1)
    rw [Om_eq_smul_of_highestWeight D.kg hr hw1 hh1, re_ip_self_smul D.pd, Complex.ofReal_re] at hm
    have hω1 : ω ≤ fk sg ν (ν - finsetIndicatorReal J + finsetIndicatorReal I1) := le_of_mul_le_mul_right hm (D.pd.1 _ h1)
    have hd := abs_fk_add_sub_le (sg := sg) ν ν (finsetIndicatorReal I1 - finsetIndicatorReal J) (fun a => by
      simp only [finsetIndicatorReal, Pi.sub_apply]; split_ifs <;> norm_num)
    have e1 : ν + (finsetIndicatorReal I1 - finsetIndicatorReal J) = ν - finsetIndicatorReal J + finsetIndicatorReal I1 := by ext a; simp; ring
    rw [e1, ← hN] at hd
    have s1 : ∑ a, ν a * (finsetIndicatorReal I1 - finsetIndicatorReal J) a = ∑ a ∈ I1, ν a - ∑ a ∈ J, ν a := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sum_mul_finsetIndicatorReal]
    have s2 : ∑ a, (finsetIndicatorReal I1 - finsetIndicatorReal J) a ^ 2 ≤ N := by
      calc _ ≤ ∑ _a : ι, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
              simp only [finsetIndicatorReal, Pi.sub_apply]; split_ifs <;> norm_num
        _ = N := by simp [hN]
    have tg := top_gap hG hJ hc1 hI1J
    rw [abs_le, s1] at hd
    nlinarith [hd.2]
  have yJ := HS_J D.E hJ hyH
  have hOm : tX (Om sg D.E) y = (ω : ℂ) • y := by
    set T : End ℂ (FockSpace ι V) := tX (Om sg D.E) - (ω : ℂ) • 1
    have hz : T y ∈ HS D.E sg ν J := by
      refine HS_st D.E ν J T (fun a b h => ?_) (fun f hf S hS => ?_) y hyH
      · have c1 : Commute (tX (Om sg D.E) : End ℂ (FockSpace ι V)) (tX (D.E a b)) := by
          show _ = _; rw [tX_mul_tX, tX_mul_tX, commute_compactCasimir D.kg a b h]
        have h1 : Commute (tX (Om sg D.E) : End ℂ (FockSpace ι V)) (pc b) := tX_mul_tB_comm _ _
        have h2 : Commute (tX (Om sg D.E) : End ℂ (FockSpace ι V)) (pa a) := tX_mul_tB_comm _ _
        have c2 : Commute (tX (Om sg D.E) : End ℂ (FockSpace ι V)) (pc b * pa a) := h1.mul_right h2
        have c3 : Commute T (Ep D.E a b) :=
          (c1.sub_right c2).sub_left ((Commute.one_left _).smul_left _)
        exact c3.eq.symm
      · simp [T, hf S hS]
    have : T y = 0 := inj _ hz (by
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, tX_apply₂,
        Pi.smul_apply]
      rw [Om_eq_smul_of_highestWeight D.kg hr yJ.1 yJ.2, sub_self])
    simpa [T, sub_eq_zero] using this
  have hDn : MixedSignQuarticOperator sg y = (dn sg J : ℂ) • y := by
    set T : End ℂ (FockSpace ι V) := MixedSignQuarticOperator sg - (dn sg J : ℂ) • 1
    have hz : T y ∈ HS D.E sg ν J := by
      refine HS_st D.E ν J T (fun a b h => ?_) (fun f hf => ?_) y hyH
      · have c : Commute (MixedSignQuarticOperator sg) (Ep D.E a b) := (dn_comm D.E a b h).symm
        exact (c.sub_left ((Commute.one_left _).smul_left _)).eq.symm
      · refine sub_mem ?_ (Submodule.smul_mem _ _ hf)
        simp only [MixedSignQuarticOperator, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
        split_ifs
        · simp
        · simp only [End.mul_apply]; exact creation_annihilation_mem_degree a b (creation_annihilation_mem_degree b a hf)
    have : T y = 0 := inj _ hz (by simp [T, dn_diag])
    simpa [T, sub_eq_zero] using this
  have A := re_ip_self_smul pdW y (UnitaryWhittaker.pp (lam - ind I) 2)
  rw [← hcas] at A
  have B := Cas_split (sg := sg) (ipF (ι := ι) D.ip) (Ep D.E) y
  rw [noncompact_part_fockInner D hinf y, Om_eq_smul_of_highestWeight kgE' hr hyH.2.1 hyH.2.2, hOm, hDn, re_ip_self_smul pdW, re_ip_self_smul pdW, re_ip_self_smul pdW,
    Complex.ofReal_re, Complex.ofReal_re, A] at B
  have ny : 0 < nrm (ipF (ι := ι) D.ip) y := pdW.1 y y0
  have hc : (UnitaryWhittaker.pp (lam - ind I) 2).re = fk sg ν (ν - finsetIndicatorReal J) + (UnitaryWhittaker.pp lam 2).re - ω + dn sg J := by
    have : ((UnitaryWhittaker.pp (lam - ind I) 2).re - (fk sg ν (ν - finsetIndicatorReal J) + (UnitaryWhittaker.pp lam 2).re - ω + dn sg J)) *
        nrm (ipF (ι := ι) D.ip) y = 0 := by rw [Complex.ofReal_re] at B; linear_combination B
    linarith [(mul_eq_zero.1 this).resolve_right ny.ne']
  rw [pp2_ind] at hc
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re] at hc
  norm_num at hc
  rw [← hI, Complex.re_sum]
  linarith
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem glRelations_of_isGlRepresentation {W : Type} [AddCommGroup W] [Module ℂ W] {L : Matrix ι ι ℂ →ₗ[ℂ] End ℂ W} (h : Br L) :
    GlRelations fun a b => L (single a b 1) := fun a b c d => by
  rw [← h]
  by_cases h1 : b = c <;> by_cases h2 : d = a <;>
    simp [h1, h2, single_mul_single_same, single_mul_single_of_ne]
def _root_.UnitaryBaseChange.UnitaryGKModule.dat (M : UnitaryGKModule sg V) : Dat sg V where
  ip := M.ip
  pd := M.pd
  E a b := M.L (single a b 1)
  gl := glRelations_of_isGlRepresentation M.br
  adj := M.adj
  fin := M.fin
theorem _root_.UnitaryBaseChange.UnitaryGKModule.inf (M : UnitaryGKModule sg V) {lam : ι → ℂ} (h : ∀ v, GelfandInvariantsActBy M.L lam v) (v : V) : v ∈ Inf M.dat.E lam :=
  mem_Inf.2 fun m => h v m
theorem dom (D : Dat sg V) {r : ι → ℝ} {v : V} (v0 : v ≠ 0) {ν : ι → ℝ} (hν : Wt D.E ν v) (hh : IsCompactHighestWeight sg r D.E v)
    {a b : ι} (h : sg a = sg b) (hab : r b < r a) : ν b ≤ ν a := by
  have e := LinearMap.congr_fun (D.gl a b b a) v
  simp only [if_true, LinearMap.sub_apply, End.mul_apply, hh a b h hab, map_zero, sub_zero] at e
  have h1 := D.ad a b h (D.E b a v) v
  rw [e, map_sub, LinearMap.sub_apply, hν a, hν b] at h1
  have h2 : 0 ≤ nrm D.ip (D.E b a v) := nrm_nonneg D.pd _
  simp only [nrm] at h2
  rw [← h1] at h2
  simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul] at h2
  have : 0 < (D.ip v v).re := D.pd.1 v v0
  nlinarith
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem re_ip_Om_nonneg (D : Dat sg V) (w : V) : 0 ≤ (D.ip w (Om sg D.E w)).re := by
  rw [re_inner_compactCasimir]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs with h
  · rw [← D.ad b a h.symm]; exact nrm_nonneg D.pd _
  · exact le_rfl
theorem fk_nonneg_of_highestWeight (D : Dat sg V) {r : ι → ℝ} (hr : Function.Injective r) {u : V} (u0 : u ≠ 0) {σ : ι → ℝ}
    (hσ : Wt D.E σ u) (hh : IsCompactHighestWeight sg r D.E u) : 0 ≤ fk sg r σ := by
  have := re_ip_Om_nonneg D u
  rw [Om_eq_smul_of_highestWeight D.kg hr hσ hh, re_ip_self_smul D.pd, Complex.ofReal_re] at this
  exact nonneg_of_mul_nonneg_left this (D.pd.1 u u0)
theorem fk_intCast (r : ι → ℝ) (n : ι → ℤ) : fk sg r (fun a => (n a : ℝ)) =
    ((∑ a, n a ^ 2 + ∑ a, ∑ b, if sg a = sg b ∧ r b < r a then n a - n b else 0 : ℤ) : ℝ) := by
  simp only [fk]
  push_cast
  try simp
theorem exists_minimal_kType (M : UnitaryGKModule sg V) [Nontrivial V] {r : ι → ℝ} (hr : Function.Injective r) :
    ∃ v : V, v ≠ 0 ∧ ∃ ν : ι → ℝ, Wt M.dat.E ν v ∧ IsCompactHighestWeight sg r M.dat.E v ∧
      ∀ w, fk sg r ν * nrm M.dat.ip w ≤ (M.dat.ip w (Om sg M.dat.E w)).re := by
  set D := M.dat
  have integ : ∀ u : V, u ≠ 0 → ∀ σ, Wt D.E σ u → IsCompactHighestWeight sg r D.E u → ∃ m : ℕ, fk sg r σ = m := by
    intro u u0 σ hσ hh
    have hn : ∀ a, ∃ n : ℤ, σ a = n := fun a => by
      obtain ⟨n, hn⟩ := M.int a u (σ a) u0 (hσ a); exact ⟨n, by exact_mod_cast hn⟩
    choose n hn using hn
    have e : σ = fun a => (n a : ℝ) := funext hn
    have h0 := fk_nonneg_of_highestWeight D hr u0 hσ hh
    rw [e, fk_intCast] at h0 ⊢
    refine ⟨(∑ a, n a ^ 2 + ∑ a, ∑ b, if sg a = sg b ∧ r b < r a then n a - n b else 0 : ℤ).toNat, ?_⟩
    have h1 : (0 : ℤ) ≤ ∑ a, n a ^ 2 + ∑ a, ∑ b, if sg a = sg b ∧ r b < r a then n a - n b else 0 := by
      exact_mod_cast h0
    rw [show ((Int.toNat _ : ℕ) : ℝ) = ((Int.toNat _ : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg h1]
  have ex : ∃ m : ℕ, ∃ u : V, u ≠ 0 ∧ ∃ σ, Wt D.E σ u ∧ IsCompactHighestWeight sg r D.E u ∧ fk sg r σ = m := by
    obtain ⟨v, v0⟩ := exists_ne (0 : V)
    obtain ⟨S, hSf, hvS, hSst⟩ := D.fin v
    obtain ⟨u, -, u0, σ, hσ, hh⟩ := ex_hi D.pd D.kg D.ad hr hSst ((Submodule.ne_bot_iff _).2 ⟨v, hvS, v0⟩)
    obtain ⟨m, hm⟩ := integ u u0 σ hσ hh
    exact ⟨m, u, u0, σ, hσ, hh, hm⟩
  classical
  obtain ⟨v, v0, ν, hν, hh, hk⟩ := Nat.find_spec ex
  refine ⟨v, v0, ν, hν, hh, fun w => ?_⟩
  by_cases w0 : w = 0
  · simp [w0, nrm]
  obtain ⟨S, hSf, hwS, hSst⟩ := D.fin w
  obtain ⟨u, -, u0, τ, hτ, hτh, hle⟩ := low D.pd D.kg D.ad hr hSst hwS w0
  obtain ⟨m, hm⟩ := integ u u0 τ hτ hτh
  have : Nat.find ex ≤ m := Nat.find_min' ex ⟨u, u0, τ, hτ, hτh, hm⟩
  rw [hk]
  have h2 : ((Nat.find ex : ℕ) : ℝ) ≤ fk sg r τ := by rw [hm]; exact_mod_cast this
  exact (mul_le_mul_of_nonneg_right h2 (nrm_nonneg D.pd w)).trans hle
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem casimir_bound (D : Dat sg V) {lam : ι → ℂ} (hinf : ∀ v, v ∈ Inf D.E lam) {r : ι → ℝ} (hr : Function.Injective r)
    {v : V} (v0 : v ≠ 0) {ν : ι → ℝ} (hν : Wt D.E ν v) (hh : IsCompactHighestWeight sg r D.E v) :
    (UnitaryWhittaker.pp lam 2).re ≤ fk sg r ν + ∑ a, ∑ b, if sg a ≠ sg b ∧ r b < r a then ν a - ν b else 0 := by
  have nv : 0 < nrm D.ip v := D.pd.1 v v0
  have h1 := Cas_split (sg := sg) D.ip D.E v
  rw [Cas_inf (hinf v), re_ip_self_smul D.pd, Om_eq_smul_of_highestWeight D.kg hr hν hh, re_ip_self_smul D.pd, Complex.ofReal_re] at h1
  have hp := sum_pair (E := D.E) (fun a b => sg a ≠ sg b) (fun a b h => Ne.symm h) hr
    (fun a b _ _ => by
      have := D.gl a b b a; simp only [if_true] at this; exact this) hν
  have h2 : (∑ a, ∑ b, if sg a = sg b then 0 else (D.ip v (D.E a b (D.E b a v))).re) =
      ∑ a, ∑ b, if sg a ≠ sg b ∧ r b < r a then (ν a - ν b) * nrm D.ip v - 2 * nrm D.ip (D.E a b v) else 0 := by
    have e := congrArg (fun x => (D.ip v x).re) hp
    simp only [map_sum, Complex.re_sum] at e
    have l : ∀ a b, (if sg a = sg b then (0 : ℝ) else (D.ip v (D.E a b (D.E b a v))).re) =
        (D.ip v (if sg a ≠ sg b ∧ a ≠ b then D.E a b (D.E b a v) else 0)).re := fun a b => by
      by_cases h : sg a = sg b
      · simp [h]
      · have : a ≠ b := fun e => h (e ▸ rfl)
        simp [h, this]
    simp only [l, e]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · have im0 : ∀ x : V, (D.ip x x).im = 0 := fun x => by
        have := congrArg Complex.im (D.pd.2 x x); simp at this; linarith
      rw [map_add, map_smul, map_smul, Complex.add_re, D.adj' b a, if_neg (Ne.symm h.1)]
      simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, im0, nrm, neg_mul, one_mul,
        Complex.neg_re, Complex.neg_im, mul_zero, sub_zero, neg_zero]
      norm_num; ring
    · simp
  rw [h2] at h1
  have h3 : (∑ a, ∑ b, if sg a ≠ sg b ∧ r b < r a then (ν a - ν b) * nrm D.ip v - 2 * nrm D.ip (D.E a b v) else 0) ≤
      (∑ a, ∑ b, if sg a ≠ sg b ∧ r b < r a then ν a - ν b else 0) * nrm D.ip v := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · have := nrm_nonneg D.pd (D.E a b v); linarith
    · simp
  have : (UnitaryWhittaker.pp lam 2).re * nrm D.ip v ≤ (fk sg r ν + ∑ a, ∑ b, if sg a ≠ sg b ∧ r b < r a then ν a - ν b else 0) *
      nrm D.ip v := by rw [add_mul]; linarith
  exact le_of_mul_le_mul_right this nv
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
theorem sep_ap {ι : Type} [Fintype ι] {N : ℕ} (e : ι ≃ Fin N) (a k : ℝ) (hk : (N : ℝ) + 1 ≤ k) :
    Sep N (fun i => ((a + k * (e i : ℕ) : ℝ) : ℂ)) := fun i j hij m hm e' => by
  have h1 : a + k * (e i : ℕ) - (a + k * (e j : ℕ)) = (m : ℝ) := by
    apply Complex.ofReal_injective
    simp only at e'
    push_cast at e' ⊢
    linear_combination e'
  have h2 : k * ((e i : ℕ) - (e j : ℕ) : ℝ) = m := by linear_combination h1
  have hne : ((e i : ℕ) : ℝ) ≠ (e j : ℕ) := fun h => hij (e.injective (Fin.ext (by exact_mod_cast h)))
  have h3 : 1 ≤ |((e i : ℕ) : ℝ) - (e j : ℕ)| := by
    have : ((e i : ℕ) : ℤ) ≠ (e j : ℕ) := fun h => hne (by exact_mod_cast h)
    have := Int.one_le_abs (sub_ne_zero.2 this)
    exact_mod_cast this
  have h4 : |(m : ℝ)| ≤ N := by exact_mod_cast hm
  have : k ≤ |(m : ℝ)| := by
    rw [← h2, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < k)]; nlinarith
  linarith
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
theorem close (hch : CharacteristicIdentity) (hmaj : RealMajorisation) (N : ℕ) : ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [LinearOrder ι],
    Fintype.card ι = N → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (sg : ι → Bool) (D : Dat sg V) (k a : ℝ)
    (e : ι ≃ Fin N), (N : ℝ) + 1 ≤ k → (∀ v, v ∈ Inf D.E fun i => ((a + k * (e i : ℕ) : ℝ) : ℂ)) →
    ∀ (r : ι → ℝ), Function.Injective r → ∀ (v : V) (ν : ι → ℝ), v ≠ 0 → Wt D.E ν v → IsCompactHighestWeight sg r D.E v →
    (∀ w, fk sg r ν * nrm D.ip w ≤ (D.ip w (Om sg D.E w)).re) →
    ∃ w : ι ≃ ι, ∀ i, (ν i - (a + k * (e (w i) : ℕ))) ^ 2 ≤ K * k := by
  obtain ⟨K, hK⟩ := hmaj N (N ^ 2) (N ^ 2 * (N + 2 * N ^ 2) + N ^ 3)
  refine ⟨K, fun ι _ _ hN V _ _ sg D k a e hk hinf r hr v ν v0 hν hh hmin => ?_⟩
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have k1 : 1 ≤ k := by linarith
  have hap : ∀ J : Finset ι, ∃ I : Finset ι, I.card = J.card ∧
      ∑ i ∈ J, ν i ≤ ∑ i ∈ I, (a + k * (e i : ℕ)) + (N : ℝ) ^ 2 := fun J => by
    obtain ⟨I, h1, h2⟩ := exists_subset_weight_sum_le hch D hinf (sep_ap e a k hk) hN.le hmin v0 hν (Om_eq_smul_of_highestWeight D.kg hr hν hh) J
    rw [← Complex.ofReal_sum, Complex.ofReal_re, hN] at h2
    exact ⟨I, h1, h2⟩
  have htot : ∑ i, ν i = ∑ i, (a + k * (e i : ℕ)) := by
    have h := mem_Inf.1 (hinf v) 1
    have hν' : ∀ a, D.E a a v = (ν a : ℂ) • v := hν
    rw [pp1, pow_one] at h
    simp only [Matrix.trace, Matrix.diag, of_apply, LinearMap.sum_apply, hν', ← Finset.sum_smul] at h
    exact_mod_cast smul_left_injective ℂ v0 h
  refine hK ι hN k k1 a e ν hap htot ?_
  have up : ∀ i, ν i ≤ a + k * N + N ^ 2 := fun i => by
    obtain ⟨I, h1, h2⟩ := hap {i}
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h1
    have : ((e c : ℕ) : ℝ) ≤ N := by exact_mod_cast (e c).2.le
    simp only [Finset.sum_singleton] at h2; nlinarith
  have lo : ∀ i, a - N ^ 2 ≤ ν i := fun i => by
    obtain ⟨I, h1, h2⟩ := hap (Finset.univ.erase i)
    have h3 := Finset.add_sum_erase _ ν (Finset.mem_univ i)
    have h4 := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [← h1, Finset.card_univ, hN] at h4
    have h5 : (I.card : ℝ) + 1 = N := by exact_mod_cast h4
    have h6 : ∑ i ∈ I, ((e i : ℕ) : ℝ) ≤ ∑ i, ((e i : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_univ, hN]
      at h2 htot
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ k)
    rw [← h5] at htot
    linarith
  have hb := casimir_bound D hinf hr v0 hν hh
  have hs : (∑ a, ∑ b, if sg a = sg b ∧ r b < r a then ν a - ν b else 0) +
      (∑ a, ∑ b, if sg a ≠ sg b ∧ r b < r a then ν a - ν b else 0) ≤
      (Fintype.card ι : ℝ) ^ 2 * ((N + 2 * N ^ 2) * k) := by
    simp only [← Finset.sum_add_distrib]
    refine sum_le_sq fun x y => ?_
    have := up x; have := lo y
    have h0 : ν x - ν y ≤ (N + 2 * N ^ 2) * k := by nlinarith [sq_nonneg (N : ℝ)]
    have h1 : (0 : ℝ) ≤ (N + 2 * N ^ 2) * k := by positivity
    by_cases h : sg x = sg y <;> by_cases h' : r y < r x <;> simp [h, h'] <;> linarith
  rw [pp2, hN] at hb; rw [hN] at hs
  have e2 : (∑ i, ((a + k * (e i : ℕ) : ℝ) : ℂ) ^ 2 - (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12) =
      ((∑ i, (a + k * (e i : ℕ)) ^ 2 - (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 : ℝ) : ℂ) := by push_cast; rfl
  rw [e2, Complex.ofReal_re, fk] at hb
  have h3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have h4 := mul_le_mul_of_nonneg_left k1 h3
  nlinarith
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
def StEta : Prop := ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (δ : Type) [Fintype δ] [DecidableEq δ] (lam : ι → ℂ)
  (w : Coef δ lam), ∃ D : Dat (fun _ => true) (δ → ℂ), D.ip = ipU δ ∧ D.E = dualCoefficientAction w ∧ ∀ v, v ∈ Inf D.E lam
def StRank : Prop := ∀ (ι : Type) [Fintype ι] (f x : ι → ℝ) (w w' : ι ≃ ι), Function.Injective x →
  (∀ i j, f i < f j → x (w i) < x (w j)) → (∀ i j, f i < f j → x (w' i) < x (w' j)) →
  Function.Injective f → ∀ i, x (w i) = x (w' i)
def TopSetShiftDifference : Prop := ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (sg : ι → Bool) (r ν : ι → ℝ) (J : Finset ι),
  (∀ a ∈ J, ∀ b ∉ J, r b < r a) →
  fk sg r ν - fk sg r (ν - finsetIndicatorReal J) = 2 * ∑ a ∈ J, ν a - J.card + ∑ a ∈ J, ∑ b, if sg a = sg b ∧ b ∉ J then 1 else 0
def TopSetSumsDetermine : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f g r : ι → ℝ), Function.Injective r →
  (∀ J : Finset ι, (∀ a ∈ J, ∀ b ∉ J, r b < r a) → ∑ a ∈ J, f a = ∑ a ∈ J, g a) → f = g
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
theorem int_gap {k : ℝ} (hk : 0 < k) {m m' : ℕ} (h : |k * ((m : ℝ) - m')| < k) : m = m' := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
    have := Int.one_le_abs (sub_ne_zero.2 (fun h => hne (by exact_mod_cast h) : (m : ℤ) ≠ m'))
    exact_mod_cast this
  rw [abs_mul, abs_of_pos hk] at h; nlinarith
def cc {ι : Type} [Fintype ι] [DecidableEq ι] (sg : ι → Bool) (J : Finset ι) : ℝ :=
  ∑ a ∈ J, ∑ b, if sg a = sg b ∧ b ∉ J then 1 else 0
theorem gen (hch : CharacteristicIdentity) (hmaj : RealMajorisation) (hF : TopSetShiftDifference) (N : ℕ) : ∃ k0 : ℕ, ∀ (ι : Type) [Fintype ι] [LinearOrder ι],
    Fintype.card ι = N → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (sg : ι → Bool) (D : Dat sg V) (k a : ℝ)
    (e : ι ≃ Fin N), (k0 : ℝ) ≤ k → (∀ v, v ∈ Inf D.E fun i => ((a + k * (e i : ℕ) : ℝ) : ℂ)) →
    ∀ (r : ι → ℝ), Function.Injective r → ∀ (v : V) (ν : ι → ℝ), v ≠ 0 → Wt D.E ν v → IsCompactHighestWeight sg r D.E v →
    (∀ w, fk sg r ν * nrm D.ip w ≤ (D.ip w (Om sg D.E w)).re) →
    ∃ w : ι ≃ ι, Function.Injective ν ∧ (∀ i j, ν i < ν j → a + k * (e (w i) : ℕ) < a + k * (e (w j) : ℕ)) ∧
      IsCompactHighestWeight sg ν D.E v ∧ ∀ J : Finset ι, (∀ x ∈ J, ∀ y ∉ J, ν y < ν x) →
        2 * ∑ i ∈ J, (a + k * (e (w i) : ℕ)) = 2 * ∑ i ∈ J, ν i + cc sg J - dn sg J := by
  obtain ⟨K, hK⟩ := close hch hmaj N
  refine ⟨⌈64 * ((N : ℝ) + 1) ^ 2 * (|K| + 1)⌉₊, fun ι _ _ hN V _ _ sg D k a e hk hinf r hr v ν v0 hν hh hmin => ?_⟩
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hk' : 64 * ((N : ℝ) + 1) ^ 2 * (|K| + 1) ≤ k := (Nat.le_ceil _).trans hk
  have K0 := abs_nonneg K
  have M0 : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have hk1 : 64 * ((N : ℝ) + 1) ^ 2 ≤ k := by nlinarith
  have hk2 : (N : ℝ) + 1 ≤ k := by nlinarith
  have kp : 0 < k := by linarith
  obtain ⟨w, hw⟩ := hK ι hN V sg D k a e hk2 hinf r hr v ν v0 hν hh hmin
  obtain ⟨s, hs⟩ : ∃ s : ℝ, k = 8 * ((N : ℝ) + 1) * s := ⟨k / (8 * ((N : ℝ) + 1)), by field_simp⟩
  have sp : 0 < s := by by_contra h; push Not at h; nlinarith
  have hc : ∀ i, |ν i - (a + k * (e (w i) : ℕ))| ≤ s := fun i => by
    refine abs_le_of_sq_le_sq' ((hw i).trans ?_) sp.le |> abs_le.2
    have h1 : K * k ≤ |K| * k := mul_le_mul_of_nonneg_right (le_abs_self K) kp.le
    have h2 : 64 * ((N : ℝ) + 1) ^ 2 * (|K| * k) ≤ 64 * ((N : ℝ) + 1) ^ 2 * s ^ 2 := by
      have : 64 * ((N : ℝ) + 1) ^ 2 * s ^ 2 = k * k := by rw [hs]; ring
      rw [this]; nlinarith
    exact h1.trans (le_of_mul_le_mul_left h2 (by positivity))
  have s8 : 8 * s ≤ k := by nlinarith
  have sN : 8 * (N * s) ≤ k := by nlinarith
  have gl : ∀ i j, i ≠ j → k ≤ |(a + k * (e (w i) : ℕ)) - (a + k * (e (w j) : ℕ))| := fun i j hij => by
    by_contra h; push Not at h
    rw [show a + k * (e (w i) : ℕ) - (a + k * (e (w j) : ℕ)) = k * (((e (w i) : ℕ) : ℝ) - (e (w j) : ℕ)) by ring] at h
    exact hij (w.injective (e.injective (Fin.ext (int_gap kp h))))
  have hG : ∀ i j, i ≠ j → k - 2 * s ≤ |ν i - ν j| := fun i j hij => by
    have h1 := abs_le.1 (hc i); have h2 := abs_le.1 (hc j)
    rcases le_abs.1 (gl i j hij) with h | h
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  have inj : Function.Injective ν := fun i j h => by
    by_contra hij; have := hG i j hij; rw [h, sub_self, abs_zero] at this; linarith
  have hh' : IsCompactHighestWeight sg ν D.E v := fun x y h hxy => by
    refine hh x y h (lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun h' => ?_)
    · exact absurd (dom D v0 hν hh h.symm h') (not_le.2 hxy)
    · rw [hr h'] at hxy; exact lt_irrefl _ hxy
  have efk : fk sg ν ν = fk sg r ν := by
    have := (Om_eq_smul_of_highestWeight D.kg inj hν hh').symm.trans (Om_eq_smul_of_highestWeight D.kg hr hν hh)
    exact_mod_cast smul_left_injective ℂ v0 this
  refine ⟨w, inj, fun i j hij => ?_, hh', fun J hJ => ?_⟩
  · have h1 := abs_le.1 (hc i); have h2 := abs_le.1 (hc j)
    rcases le_abs.1 (gl i j fun h => by rw [h] at hij; exact lt_irrefl _ hij) with h | h <;> linarith
  obtain ⟨I, hI, h⟩ := ext_step hch D hinf (sep_ap e a k hk2) hN.le (by rw [efk]; exact hmin) v0 hν hh' hG
    (by rw [hN]; nlinarith) J hJ
  rw [← Complex.ofReal_sum, Complex.ofReal_re, hF ι sg ν ν J hJ] at h
  have h' : 2 * ∑ i ∈ I, (a + k * (e i : ℕ)) = 2 * ∑ i ∈ J, ν i + cc sg J - dn sg J := by rw [h, cc]; ring
  have c0 : 0 ≤ cc sg J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have d0 : 0 ≤ dn sg J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have d1 : dn sg J ≤ (Fintype.card ι : ℝ) ^ 2 * 1 := sum_le_sq fun _ _ => by split_ifs <;> norm_num
  have c1 : cc sg J ≤ (Fintype.card ι : ℝ) ^ 2 * 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num).trans (sum_le_sq fun _ _ => by split_ifs <;> norm_num)
  rw [hN] at c1 d1
  have hJs : |∑ i ∈ J, ν i - ∑ i ∈ J, (a + k * (e (w i) : ℕ))| ≤ N * s := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hc i).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN ▸ Finset.card_le_univ J) sp.le
  have e1 : ∑ i ∈ I, (a + k * (e i : ℕ)) - ∑ i ∈ J, (a + k * (e (w i) : ℕ)) =
      k * (((∑ i ∈ I, (e i : ℕ) : ℕ) : ℝ) - ((∑ i ∈ J, (e (w i) : ℕ) : ℕ) : ℝ)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, hI, ← Finset.mul_sum]; push_cast; ring
  have e2 := int_gap kp (m := ∑ i ∈ I, (e i : ℕ)) (m' := ∑ i ∈ J, (e (w i) : ℕ)) (by
    rw [← e1]; rw [abs_le] at hJs; rw [abs_lt]; constructor <;> nlinarith)
  rw [e2, sub_self, mul_zero] at e1
  linarith
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
theorem rn_top {ι : Type} [Fintype ι] [LinearOrder ι] (sg : ι → Bool) {r : ι → ℝ} (hr : Function.Injective r)
    {J : Finset ι} (hJ : ∀ x ∈ J, ∀ y ∉ J, r y < r x) :
    2 * ∑ a ∈ J, rn sg r a = cc (fun _ => true) J - dn (fun _ => true) J - (cc sg J - dn sg J) := by
  have h1 : dn sg J = ∑ a ∈ J, ∑ b, if sg a ≠ sg b ∧ b ∉ J then 1 else 0 := by
    rw [dn, Finset.sum_comm]
    refine (Finset.sum_subset (Finset.subset_univ J) fun b _ hb => by simp [hb]).symm.trans
      (Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a _ => by simp [hb, eq_comm])
  have h2 : cc (fun _ => true) J - cc sg J = ∑ a ∈ J, ∑ b, if sg a ≠ sg b ∧ b ∉ J then 1 else 0 := by
    simp only [cc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : sg a = sg b <;> by_cases h' : b ∈ J <;> simp [h, h']
  have h3 : dn (fun _ => true) J = 0 := by simp [dn]
  let f : ι → ι → ℝ := fun a b => if sg a ≠ sg b then (if r b < r a then 1 else -1) else 0
  have h4 : ∑ a ∈ J, ∑ b ∈ J, f a b = 0 := by
    have : ∑ a ∈ J, ∑ b ∈ J, f a b + ∑ a ∈ J, ∑ b ∈ J, f b a = 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h : sg a = sg b
      · simp [f, h]
      · rcases lt_or_gt_of_ne (hr.ne (fun e => h (congrArg sg e) : a ≠ b)) with h' | h' <;>
          simp [f, h, Ne.symm h, h', h'.not_gt]
    rw [Finset.sum_comm (f := fun a b => f b a)] at this; linarith
  have h5 : ∑ a ∈ J, rn sg r a = ∑ a ∈ J, ∑ b ∈ J, f a b +
      ∑ a ∈ J, ∑ b, if sg a ≠ sg b ∧ b ∉ J then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.univ_inter J, ← Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h' : b ∈ J
    · simp [h', f]
    · by_cases h : sg a = sg b <;> simp [h', h, hJ a ha b h']
  linarith
theorem ipU_posDef (J : Type) [Fintype J] : LocalHarmonicAnalysis.PD (ipU J) := by
  have e : ∀ x y : J → ℂ, ipU J x y = ∑ p, starRingEnd ℂ (x p) * y p := fun _ _ => rfl
  refine ⟨fun x hx => ?_, fun x y => by simp [e, mul_comm]⟩
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  simp only [e, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Finset.sum_pos' (fun q _ => Complex.normSq_nonneg _) ⟨p, Finset.mem_univ _, Complex.normSq_pos.2 hp⟩
theorem existsInvariantCochain_of_majorisation (hch : CharacteristicIdentity) (hmaj : RealMajorisation) (hF : TopSetShiftDifference) (hE : StEta) (hR : StRank) (hT : TopSetSumsDetermine) (h1 : CochainCoefficientsUnitaryModule)
    (h2 : CochainCoefficientsTopVector) : ExistsInvariantCochain := by
  intro N
  obtain ⟨k0, hk0⟩ := gen hch hmaj hF N
  refine ⟨k0, fun k hk ι _ inst sg V ν κ δ _ _ _ _ _ _ _ lam hN hAP M B w hV hinf => ?_⟩
  obtain ⟨L⟩ : Nonempty (LinearOrder ι) := ⟨LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)⟩
  obtain rfl : inst = fun a b => L.toDecidableEq a b := Subsingleton.elim _ _
  subst hN
  obtain ⟨a, e, he⟩ := hAP
  obtain rfl : lam = fun i => ((a + (k : ℝ) * (e i : ℕ) : ℝ) : ℂ) := funext fun i => by rw [he]; push_cast; rfl
  have hk' : (k0 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : Function.Injective fun i => ((e i : ℕ) : ℝ) := fun i j h =>
    e.injective (Fin.ext (by simpa using h))
  obtain ⟨v, v0, ρ, hv, hvh, hmin⟩ := exists_minimal_kType M hr0
  obtain ⟨s, inj, ord, hvh', top⟩ := hk0 ι rfl V sg M.dat k a e hk' (M.inf hinf) _ hr0 v ρ v0 hv hvh hmin
  obtain ⟨D, hip, hDE, hDi⟩ := hE ι δ _ w
  have := w.ne
  obtain ⟨u, -, u0, μ, hu, huh⟩ := ex_hi D.pd D.kg D.ad inj (S := ⊤) (fun _ _ _ _ _ => trivial) top_ne_bot
  have hc : ∀ x, Om (fun _ => true) D.E x = _ := fun x => Cas_inf (hDi x)
  have efk := smul_left_injective ℂ u0 ((Om_eq_smul_of_highestWeight D.kg inj hu huh).symm.trans (hc u))
  obtain ⟨s', inj', ord', -, top'⟩ := hk0 ι rfl _ _ D k a e hk' hDi _ inj u μ u0 hu huh (fun x => by
    rw [hc, ← efk, re_ip_self_smul D.pd, Complex.ofReal_re])
  have mono : ∀ i j, ρ i < ρ j → μ i < μ j := fun i j h =>
    lt_of_le_of_ne (dom D u0 hu huh rfl h) fun h' => by rw [inj' h'] at h; exact lt_irrefl _ h
  have eρ : ρ = μ + rn sg ρ := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact Subsingleton.elim _ _
    by_cases hx : Function.Injective fun i => a + (k : ℝ) * (e i : ℕ)
    · have hs := hR ι ρ (fun i => a + (k : ℝ) * (e i : ℕ)) s s' hx ord (fun i j h => ord' i j (mono i j h)) inj
      refine hT ι _ _ ρ inj fun J hJ => ?_
      have t1 := top J hJ
      have t2 := top' J fun x hx y hy => mono _ _ (hJ x hx y hy)
      have t3 := rn_top sg inj hJ
      simp only [hs] at t1
      simp only [Pi.add_apply, Finset.sum_add_distrib] at t1 t2 ⊢
      linarith
    · refine absurd (fun i j h => ?_) hx
      by_contra hij
      have hij' : s.symm i ≠ s.symm j := fun h => hij (s.symm.injective h)
      rcases lt_or_gt_of_ne (inj.ne hij') with h' | h' <;> have := ord _ _ h' <;>
        simp only [Equiv.apply_symm_apply] at this h <;> linarith
  rw [hDE] at hu huh
  obtain ⟨y, y0, -, hy, hyh⟩ := h2 ι sg ν κ δ _ B w ρ inj u μ u0 hu fun x z _ h => huh x z rfl h
  rw [← eρ] at hy
  obtain ⟨c1, c2, c3, -⟩ := h1 ι sg V ν κ δ _ M B w
  obtain ⟨φ, hφ, hφy⟩ := graph (ipU_posDef _) M.pd c1 M.dat.kg c2 M.dat.ad inj hy hyh hv hvh' y0
  refine ⟨_, c3 φ hφ, fun h0 => v0 ?_⟩
  rw [← hφy, pi_eq_sum_univ' y, map_sum]
  exact Finset.sum_eq_zero fun p _ => by rw [map_smul, congrFun h0 p]; simp
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
