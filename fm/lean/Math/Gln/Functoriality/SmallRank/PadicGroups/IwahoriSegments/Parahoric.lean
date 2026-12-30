import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.WhittakerHeredity
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.ParahoricSubgroups
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
def IsParahoricElement (μ : ι → ℤ) (g : GLv ι v) : Prop := g ∈ IntegralGLSubgroup v ι ∧ ∀ a b, μ a < μ b → ‖g.val a b‖ < 1
theorem IsParahoricElement.mul {g h : GLv ι v} (a : IsParahoricElement μ g) (b : IsParahoricElement μ h) : IsParahoricElement μ (g * h) := ⟨mul_mem a.1 b.1, fun i j e => by
  rw [norm_lt_one_iff, Units.val_mul, mul_apply]
  refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun k _ => ?_
  rw [norm_mul]
  rcases lt_or_ge (μ i) (μ k) with l | l
  · exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 b.1).1 _ _)).trans ((norm_lt_one_iff _).1 (a.2 _ _ l))
  · exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integralGLSubgroup.1 a.1).1 _ _)).trans
      ((norm_lt_one_iff _).1 (b.2 _ _ (l.trans_lt e)))⟩
theorem IsParahoricElement.c {g : GLv ι v} (h : g ∈ PrincipalCongruenceSubgroupGL v ι 1) : IsParahoricElement μ g := ⟨principalCongruenceSubgroupGL_le₄ 1 h, fun a b e => by
  have := h.1 a b
  rw [Matrix.sub_apply, one_apply_ne (fun h => by simp [h] at e), sub_zero, pow_one] at this
  exact (norm_lt_one_iff _).2 this⟩
theorem IsParahoricElement.p {g : GLv ι v} (h : g ∈ weightParabolicGL v μ) (k : g ∈ IntegralGLSubgroup v ι) : IsParahoricElement μ g :=
  ⟨k, fun a b e => by simp [h a b e]⟩
theorem IsParahoricElement.fac {g : GLv ι v} (h : IsParahoricElement μ g) : ∃ j ∈ PrincipalCongruenceSubgroupGL v ι 1, j * g ∈ weightParabolicGL v μ := by
  obtain ⟨h1, h2⟩ := h
  let X : Matrix ι ι (Fv F v) := of fun a b => if μ a < μ b then g.val a b else 0
  obtain ⟨j, hj, e⟩ := Cong.exists_gl one_pos (g := 1 - X * (g⁻¹).val) fun a b => by
    rw [sub_sub_cancel_left, Matrix.neg_apply, norm_neg, pow_one, ← mul_one (qv v)⁻¹]
    refine norm_mul_entry_le_nonarchimedean (inv_residueCard_pos₂ v).le zero_le_one (fun a b => ?_) (mem_integralGLSubgroup.1 h1).2 a b
    simp only [X, of_apply]; split_ifs with e
    exacts [(norm_lt_one_iff _).1 (h2 a b e), by simpa using (residueCard_pos₃ v).le]
  exact ⟨j, hj, fun a b h => by
    rw [Units.val_mul, e, sub_mul, Matrix.mul_assoc, Units.inv_mul]; simp [X, h]⟩
variable (v) in
def ParahoricSubgroup₂ (μ : ι → ℤ) : Subgroup (GLv ι v) where
  carrier := {g | IsParahoricElement μ g}
  one_mem' := IsParahoricElement.c (one_mem _)
  mul_mem' := IsParahoricElement.mul
  inv_mem' := fun {g} a => by
    obtain ⟨j, hj, e⟩ := IsParahoricElement.fac a
    have := (IsParahoricElement.p (inv_mem e) (inv_mem (mul_mem (principalCongruenceSubgroupGL_le₄ 1 hj) a.1))).mul (IsParahoricElement.c hj)
    simpa using this
theorem mem_parahoricSubgroup₂ {g : GLv ι v} : g ∈ ParahoricSubgroup₂ v μ ↔ g ∈ IntegralGLSubgroup v ι ∧ ∀ a b, μ a < μ b → ‖g.val a b‖ < 1 := Iff.rfl
theorem parahoricSubgroup_le_integralGL : ParahoricSubgroup₂ v μ ≤ IntegralGLSubgroup v ι := fun _ h => h.1
theorem c_le : PrincipalCongruenceSubgroupGL v ι 1 ≤ ParahoricSubgroup₂ v μ := fun _ h => IsParahoricElement.c h
theorem isOpen_parahoric₂ : IsOpen (ParahoricSubgroup₂ v μ : Set (GLv ι v)) := Subgroup.isOpen_mono c_le (principalCongruenceSubgroupGL_open 1)
theorem isCompact_parahoric₂ : IsCompact (ParahoricSubgroup₂ v μ : Set (GLv ι v)) :=
  integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_parahoric₂) parahoricSubgroup_le_integralGL
theorem parahoricSubgroup_mono (h : ∀ a b, ν a < ν b → μ a < μ b) : ParahoricSubgroup₂ v μ ≤ ParahoricSubgroup₂ v ν := fun _ k => ⟨k.1, fun a b e => k.2 a b (h a b e)⟩
def m0 (n : ℕ) : Fin n → ℤ := fun a => -(a : ℤ)
theorem m0_inj : Function.Injective (m0 n) := fun a b e => Fin.ext (by simpa [m0] using e)
theorem iwahori_eq_parahoricSubgroup : AutomorphicRepresentationsGL.Iw v n = ParahoricSubgroup₂ v (m0 n) := by
  rw [← Subgroup.closure_eq (ParahoricSubgroup₂ v (m0 n)), AutomorphicRepresentationsGL.Iw]; congr 1; ext g; simp [mem_parahoricSubgroup₂, m0]
theorem uni (N : Matrix ι ι (Fv F v)) (h : N * N = 0) (h1 : IsIntegralMatrix₃ v N) (h2 : ∀ a b, μ a < μ b → ‖N a b‖ < 1) :
    ∃ a ∈ ParahoricSubgroup₂ v μ, a.val = 1 - N := by
  refine ⟨⟨1 - N, 1 + N, by simp [mul_add, sub_mul, h], by simp [add_mul, mul_sub, h]⟩,
    ⟨mem_integralGLSubgroup.2 ⟨?_, IsIntegralMatrix₃.one.add h1⟩, fun a b e => ?_⟩, rfl⟩
  · show IsIntegralMatrix₃ v (1 - N)
    rw [sub_eq_add_neg]; exact IsIntegralMatrix₃.one.add h1.neg
  · have : a ≠ b := fun h => by simp [h] at e
    simpa [one_apply_ne this] using h2 a b e
theorem uni' (N : Matrix (Fin n) (Fin n) (Fv F v)) (h : N * N = 0) (h1 : IsIntegralMatrix₃ v N) (h2 : ∀ a b, b < a → ‖N a b‖ < 1) :
    ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, a.val = 1 - N := iwahori_eq_parahoricSubgroup (v := v) (n := n) ▸ uni N h h1 fun a b e => h2 a b (by simpa [m0] using e)
variable (v) in
def pw (s : ι ≃ ι) : GLv ι v := ⟨(1 : Matrix ι ι _).submatrix s id, (1 : Matrix ι ι _).submatrix id s, by
    have := submatrix_mul_equiv (1 : Matrix ι ι (Fv F v)) 1 s (Equiv.refl _) s
    simpa using this, by rw [submatrix_mul_equiv]; simp⟩
theorem permMatrix_mul_apply₅ (s : ι ≃ ι) (g : GLv ι v) (a b) : (pw v s * g).val a b = g.val (s a) b := by
  simp [pw, mul_apply, one_apply]
theorem mul_permMatrix_inv_apply₂ (s : ι ≃ ι) (g : GLv ι v) (a b) : (g * (pw v s)⁻¹).val a b = g.val a (s b) := by
  show (g.val * (1 : Matrix ι ι (Fv F v)).submatrix id s : Matrix ι ι _) a b = _
  simp [mul_apply, one_apply]
theorem pw_mem_integralGL (s : ι ≃ ι) : pw v s ∈ IntegralGLSubgroup v ι := mem_integralGLSubgroup.2 ⟨fun a b => IsIntegralMatrix₃.one _ _, fun a b => IsIntegralMatrix₃.one _ _⟩
theorem permMatrix_conj_mem_parahoricSubgroup (s : ι ≃ ι) {g : GLv ι v} (h : g ∈ ParahoricSubgroup₂ v (μ ∘ s)) : (pw v s)⁻¹ * g * pw v s ∈ ParahoricSubgroup₂ v μ :=
  ⟨mul_mem (mul_mem (inv_mem (pw_mem_integralGL s)) h.1) (pw_mem_integralGL s), fun a b e => by
    obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
    rw [← mul_permMatrix_inv_apply₂, ← permMatrix_mul_apply₅]
    have := h.2 a b e
    convert this using 3; group⟩
theorem permMatrix_apply_mem_fixedVectors {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv ι v) V} (s : ι ≃ ι) {y}
    (h : y ∈ fx π (ParahoricSubgroup₂ v μ)) : π (pw v s) y ∈ fx π (ParahoricSubgroup₂ v (μ ∘ s)) := fun g hg => by
  rw [← pi_mul, show g * pw v s = pw v s * ((pw v s)⁻¹ * g * pw v s) by group, pi_mul, h _ (permMatrix_conj_mem_parahoricSubgroup s hg)]
theorem fixes_parahoricSubgroup_comp_perm {ρ : Rp (GLv ι v)} (s : ι ≃ ι) : Fixes ρ (ParahoricSubgroup₂ v μ) → Fixes ρ (ParahoricSubgroup₂ v (μ ∘ s)) :=
  fun ⟨_, a, b⟩ => ⟨_, mt pi_eq_zero.1 a, permMatrix_apply_mem_fixedVectors s b⟩
def Fin' (S : Finset (Fin n)) (y : GLv (Fin n) v) : Prop :=
  ∀ j ∈ S, ∃ i, (∀ k ≠ i, y.val k j = 0) ∧ ∀ l ≠ j, y.val i l = 0
theorem col_ne (y : GLv (Fin n) v) (j) : ∃ i, y.val i j ≠ 0 := by
  by_contra h; push Not at h
  exact y.det_ne_zero (det_eq_zero_of_column_eq_zero j h)
theorem step {S : Finset (Fin n)} {y : GLv (Fin n) v} (h : Fin' S y) {j0} (h0 : j0 ∉ S) :
    ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, ∃ b ∈ AutomorphicRepresentationsGL.Iw v n, ∃ j ∉ S, Fin' (insert j S) (a * y * b) := by
  obtain ⟨⟨i, j⟩, hj, m⟩ := Finset.exists_max_image (Finset.univ.filter fun p : Fin n × Fin n => p.2 ∉ S)
    (fun p => toLex (‖y.val p.1 p.2‖, (p.1 : ℤ) - p.2)) ⟨(j0, j0), by simpa using h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Prod.Lex.toLex_le_toLex] at hj m
  have m1 : ∀ k l, l ∉ S → ‖y.val k l‖ ≤ ‖y.val i j‖ := fun k l e => (m k l e).elim le_of_lt fun e => e.1.le
  have p : y.val i j ≠ 0 := fun e => by
    obtain ⟨k, hk⟩ := col_ne y j
    exact hk (by simpa [e] using m1 k j hj)
  have p' := norm_pos_iff.2 p
  have z : ∀ l ∈ S, y.val i l = 0 := fun l hl => by
    obtain ⟨k, a, b⟩ := h l hl
    refine a i fun e => p (e ▸ b j fun e => hj (e ▸ hl))
  let c : Fin n → Fv F v := fun k => if k = i then 0 else y.val k j / y.val i j
  let d : Fin n → Fv F v := fun l => if l = j then 0 else y.val i l / y.val i j
  obtain ⟨a, ha, ea⟩ := uni' (v := v) (of fun k l => if l = i then c k else 0)
    (Matrix.ext fun k l => by simp [mul_apply, show c i = 0 from if_pos rfl]) (fun k l => by
      simp only [of_apply, c]; split_ifs <;> simp only [norm_zero, zero_le_one, norm_div, div_le_one p', m1 _ _ hj]) (fun k l e => by
      simp only [of_apply, c]; split_ifs with e1 e2 <;> simp only [norm_zero, one_pos, norm_div, div_lt_one p']
      subst e1; exact (m k j hj).resolve_right fun e' => by have := e'.2; omega)
  obtain ⟨b, hb, eb⟩ := uni' (v := v) (of fun k l => if k = j then d l else 0)
    (Matrix.ext fun k l => by simp [mul_apply, show d j = 0 from if_pos rfl]) (fun k l => by
      simp only [of_apply, d]; split_ifs <;> simp only [norm_zero, zero_le_one, norm_div, div_le_one p']
      by_cases e : l ∈ S
      exacts [by simp [z l e], m1 _ _ e]) (fun k l e => by
      simp only [of_apply, d]; split_ifs with e1 e2 <;> simp only [norm_zero, one_pos, norm_div, div_lt_one p']
      subst e1
      by_cases e : l ∈ S
      · simpa [z l e] using p
      · exact (m i l e).resolve_right fun e' => by have := e'.2; omega)
  have e1 : ∀ k l, (a * y).val k l = y.val k l - c k * y.val i l := fun k l => by
    rw [Units.val_mul, ea, sub_mul, one_mul]; simp [mul_apply]
  have e2 : ∀ k l, (a * y * b).val k l = (y.val k l - c k * y.val i l) - (y.val k j - c k * y.val i j) * d l :=
    fun k l => by rw [Units.val_mul, eb, mul_sub, mul_one, ← e1, ← e1]; simp [mul_apply, -Units.val_mul]
  refine ⟨a, ha, b, hb, j, hj, fun l hl => ?_⟩
  rcases Finset.mem_insert.1 hl with rfl | hl
  · exact ⟨i, fun k e => by simp [e2, c, d, e, p], fun k e => by simp [e2, c, d, e]; field_simp; simp⟩
  · obtain ⟨k, u, w⟩ := h l hl
    have jl : j ≠ l := fun e => hj (e ▸ hl)
    exact ⟨k, fun k' e => by simp [e2, u k' e, z l hl, d], fun l' e => by simp [e2, c, w l' e, w j jl]⟩
theorem mono (x : GLv (Fin n) v) : ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, ∃ b ∈ AutomorphicRepresentationsGL.Iw v n, Fin' Finset.univ (a * x * b) := by
  have : ∀ m ≤ n, ∃ S : Finset (Fin n), S.card = m ∧ ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, ∃ b ∈ AutomorphicRepresentationsGL.Iw v n, Fin' S (a * x * b) := fun m => by
    induction m with
    | zero => exact fun _ => ⟨∅, rfl, 1, one_mem _, 1, one_mem _, by simp [Fin']⟩
    | succ m ih =>
      intro l
      obtain ⟨S, c, a, ha, b, hb, h⟩ := ih (by omega)
      obtain ⟨j0, h0⟩ : ∃ j, j ∉ S := by
        by_contra e; push Not at e
        rw [Finset.eq_univ_iff_forall.2 e] at c; simp at c; omega
      obtain ⟨a', ha', b', hb', j, hj, h'⟩ := step h h0
      exact ⟨_, by rw [Finset.card_insert_of_notMem hj, c], a' * a, mul_mem ha' ha, b * b', mul_mem hb hb',
        by simpa [mul_assoc] using h'⟩
  obtain ⟨S, c, h⟩ := this n le_rfl
  rwa [Finset.eq_univ_of_card S (by simpa using c)] at h
theorem borel_weyl_iwahori_decomposition (x : GLv (Fin n) v) : ∃ p ∈ weightParabolicGL v (m0 n), ∃ s, ∃ j ∈ ParahoricSubgroup₂ v (m0 n), x = p * pw v s * j := by
  obtain ⟨p, k, hp, hk, rfl⟩ := iwasawa_parabolicGL (m0 n) x
  obtain ⟨a, ha, b, hb, h⟩ := mono k
  rw [iwahori_eq_parahoricSubgroup] at ha hb
  obtain ⟨j, hj, e⟩ := IsParahoricElement.fac ha
  set y := a * k * b with hy
  have yK : y ∈ IntegralGLSubgroup v _ := mul_mem (mul_mem ha.1 hk) hb.1
  choose w h1 h2 using fun j => h j (Finset.mem_univ j)
  have nz : ∀ j, y.val (w j) j ≠ 0 := fun j e => by
    obtain ⟨i, hi⟩ := col_ne y j
    exact hi (if e' : i = w j then e' ▸ e else h1 j i e')
  have inj : Function.Injective w := fun j j' e => by_contra fun e' => nz j (e ▸ h2 j' j e')
  let s := (Equiv.ofBijective w inj.bijective_of_finite).symm
  have hd : y * (pw v s)⁻¹ ∈ weightParabolicGL v (m0 n) := fun c d l => by
    rw [mul_permMatrix_inv_apply₂]; refine h1 _ _ fun e => ?_
    rw [show w (s d) = d from s.symm_apply_apply d] at e; simp [e] at l
  refine ⟨p * (j * a)⁻¹ * (y * (pw v s)⁻¹), mul_mem (mul_mem hp (inv_mem e)) hd, s, y⁻¹ * j * y⁻¹⁻¹ * b⁻¹,
    mul_mem (c_le (principalCongruenceSubgroupGL_conj (inv_mem yK) hj)) (inv_mem hb), ?_⟩
  rw [hy]; group
end AutomorphicTensorProduct.ParahoricSubgroups
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.ParahoricSubgroups
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem adj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : Representation ℂ G V} (hs : Smooth π)
    {I P : Subgroup G} (hP : IsCompact (P : Set G)) (hI : IsCompact (I : Set G)) (l : I ≤ P) {s} (sP : s ∈ P) {y}
    (fy : π s y ∈ fx π I) (dec : ∀ g ∈ P, π g y = π s y ∨ ∃ u ∈ I, π g y = π u y) (hc : y ∈ cv π I) : y = 0 := by
  classical
  let O := (orb_fin hs hP y).toFinset
  have mO : ∀ z, z ∈ O ↔ ∃ g ∈ P, π g y = z := fun z => by simp [O]
  have st : ∀ g ∈ P, ∀ z ∈ O, π g z ∈ O := fun g hg z hz => by
    obtain ⟨h, a, rfl⟩ := (mO z).1 hz
    exact (mO _).2 ⟨_, mul_mem hg a, pi_mul _ _ _⟩
  have o : ∀ {A : Subgroup G}, y ∈ cv π A → ∀ g ∈ A, π g y ∈ cv π A := fun h g hg => by
    simpa using add_mem (action_sub_mem_coinvariantsKer hg y) h
  have S : ∑ z ∈ O, z = 0 := eq_zero_of_fixed_of_mem_coinvariantsKer hs hP (fun g hg => by
    rw [map_sum]
    exact Finset.sum_nbij' (π g) (π g⁻¹) (st g hg) (st _ (inv_mem hg)) (fun _ _ => pi_inv _ _) (fun _ _ => pi_inv' _ _)
      fun _ _ => rfl) (Submodule.sum_mem _ fun z hz => by
    obtain ⟨h, a, rfl⟩ := (mO z).1 hz
    exact o (cv_mono l hc) h a)
  rw [← Finset.add_sum_erase _ _ ((mO _).2 ⟨s, sP, rfl⟩)] at S
  refine pi_eq_zero.1 (eq_zero_of_fixed_of_mem_coinvariantsKer hs hI fy ?_)
  rw [eq_neg_of_add_eq_zero_left S]
  refine neg_mem (Submodule.sum_mem _ fun z hz => ?_)
  obtain ⟨z1, z2⟩ := Finset.mem_erase.1 hz
  obtain ⟨h, a, rfl⟩ := (mO z).1 z2
  obtain ⟨u, b, e⟩ := (dec h a).resolve_left z1
  exact e ▸ o hc u b
def n0 (a : ι) : ι → ℤ := fun b => if b = a then 0 else 1
variable (v) in
abbrev N0 (a : ι) : Subgroup (GLv ι v) := unipotentRadicalGL (n0 a) (Fv F v) ⊓ IntegralGLSubgroup v ι
variable {π : Representation ℂ (GLv ι v) V} (hs : Smooth π)
include hs
theorem mv1 (inj : Function.Injective μ) {a a0 : ι} (lt : μ a < μ a0) (mx : ∀ b, μ b < μ a0 → μ b ≤ μ a) {y}
    (h : y ∈ fx π (ParahoricSubgroup₂ v μ)) (y0 : y ≠ 0) :
    ∃ y', y' ≠ 0 ∧ y' ∈ fx π (ParahoricSubgroup₂ v (μ ∘ Equiv.swap a a0)) ∧ y' - y ∈ cv π (N0 v a0) := by
  set s := Equiv.swap a a0
  let τ := Function.update μ a (μ a0)
  have ne : a ≠ a0 := fun e => by simp [e] at lt
  have ts : ∀ b, τ (s b) = τ b := fun b => by
    simp only [τ, s, Equiv.swap_apply_def]; split_ifs with e1 e2 <;> simp_all [ne.symm]
  have t1 : ∀ b c, τ b < τ c → μ b < μ c := fun b c => by
    simp only [τ, Function.update_apply]; split_ifs with e1 e2 e2 <;> intro k
    · omega
    · subst e1; omega
    · subst e2; exact (mx b k).lt_of_ne fun e => e1 (inj e)
    · exact k
  have cr : ∀ g ∈ ParahoricSubgroup₂ v τ, ‖g.val a a0‖ < 1 → g ∈ ParahoricSubgroup₂ v μ := fun g hg k => ⟨hg.1, fun b c l => by
    by_cases e : b = a ∧ c = a0
    · rw [e.1, e.2]; exact k
    refine hg.2 b c ?_
    simp only [τ, Function.update_apply]; split_ifs with e1 e2 e2
    · simp [e1, e2] at l
    · subst e1
      by_contra k
      have := mx c ((not_lt.1 k).lt_of_ne fun e' => e ⟨rfl, inj e'⟩); omega
    · subst e2; omega
    · exact l⟩
  have le : ParahoricSubgroup₂ v (μ ∘ s) ≤ ParahoricSubgroup₂ v τ := parahoricSubgroup_mono fun b c k => t1 _ _ (by rwa [ts, ts])
  have sP : pw v s ∈ ParahoricSubgroup₂ v τ := ⟨pw_mem_integralGL s, fun b c k => by
    have : s b ≠ c := fun e => by simp [← e, ts] at k
    show ‖(1 : Matrix ι ι (Fv F v)) (s b) c‖ < 1
    simp [one_apply_ne this]⟩
  have ss : pw v s * pw v s = 1 := Units.ext (Matrix.ext fun b c => by
    rw [permMatrix_mul_apply₅]; show (1 : Matrix ι ι (Fv F v)) (s (s b)) c = _
    rw [show s (s b) = b from Equiv.swap_apply_self _ _ _]; rfl)
  have dec : ∀ g ∈ ParahoricSubgroup₂ v τ, pw v s * g ∈ ParahoricSubgroup₂ v μ ∨ ∃ u ∈ ParahoricSubgroup₂ v (μ ∘ s) ⊓ N0 v a0, π g y = π u y := fun g hg => by
    rcases ((mem_integralGLSubgroup.1 hg.1).1 a0 a0).lt_or_eq with k | k
    · exact .inl (cr _ (mul_mem sP hg) (by rw [permMatrix_mul_apply₅]; simpa [s] using k))
    have k0 : g.val a0 a0 ≠ 0 := fun e => by simp [e] at k
    obtain ⟨u, hu, e⟩ := uni (v := v) (μ := μ ∘ s) (single a a0 (g.val a a0 / g.val a0 a0))
      (single_mul_single_of_ne _ _ _ _ ne.symm _) (fun b c => by
        rw [single_apply]; split_ifs
        · rw [norm_div, k, div_one]; exact (mem_integralGLSubgroup.1 hg.1).1 _ _
        · simp) fun b c l => by
        rw [single_apply_of_ne]; · simp
        rintro ⟨rfl, rfl⟩; simp [s] at l; omega
    refine .inr ⟨u⁻¹, inv_mem ⟨hu, mem_unipotentRadicalGL.2 fun b c l => ?_, hu.1⟩, ?_⟩
    · rw [e, Matrix.sub_apply, single_apply_of_ne, sub_zero]
      rintro ⟨rfl, rfl⟩; simp [n0, ne] at l
    · conv_lhs => rw [← inv_mul_cancel_left u g, pi_mul, h _ (cr _ (mul_mem (le hu) hg) (by
        rw [Units.val_mul, e, sub_mul, one_mul, Matrix.sub_apply, single_mul_apply_same]; simp [k0]))]
  refine ⟨ej hs isCompact_parahoric₂ y, fun e => y0 (adj hs isCompact_parahoric₂ isCompact_parahoric₂ le sP (permMatrix_apply_mem_fixedVectors s h) (fun g hg => ?_)
    ((ej_eq_zero_iff_mem_cv _ _).1 e)), ej_mem_fx _ _ _, cv_mono inf_le_right (ej_sub_mem_cv_of_orbit_subset hs _ inf_le_left y fun j hj => ?_)⟩
  · refine (dec g hg).imp (fun k => ?_) fun ⟨u, b, e⟩ => ⟨u, b.1, e⟩
    conv_lhs => rw [← one_mul g, ← ss, mul_assoc, pi_mul, h _ k]
  · refine (dec j (le hj)).resolve_left fun k => ?_
    have := (mul_mem (inv_mem (permMatrix_conj_mem_parahoricSubgroup s hj)) (show (pw v s)⁻¹ * j ∈ ParahoricSubgroup₂ v μ by
      rwa [inv_eq_of_mul_eq_one_right ss])).2
    have e : ((pw v s)⁻¹ * j * pw v s)⁻¹ * ((pw v s)⁻¹ * j) = pw v s := by
      rw [inv_mul_eq_iff_eq_mul, mul_assoc, ss, mul_one]
    rw [e] at this
    have : ‖(1 : Matrix ι ι (Fv F v)) (s a) a0‖ < 1 := this a a0 lt
    rw [show s a = a0 from Equiv.swap_apply_left _ _] at this
    simp at this
theorem mv2 (a0 : ι) (N : ℕ) : ∀ μ : ι → ℤ, Function.Injective μ → (Finset.univ.filter fun b => μ b < μ a0).card = N →
    ∀ y ∈ fx π (ParahoricSubgroup₂ v μ), y ≠ 0 → ∃ μ' y', Function.Injective μ' ∧ (∀ b, μ' a0 ≤ μ' b) ∧ y' ≠ 0 ∧ y' ∈ fx π (ParahoricSubgroup₂ v μ') ∧
      y' - y ∈ cv π (N0 v a0) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro μ inj c y h y0
  rcases (Finset.univ.filter fun b => μ b < μ a0).eq_empty_or_nonempty with e | e
  · exact ⟨μ, y, inj, fun b => not_lt.1 fun k => by simpa using e.le (by simpa using k : b ∈ _), y0, h, by simp⟩
  obtain ⟨a, ha, mx⟩ := Finset.exists_max_image _ μ e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha mx
  obtain ⟨y1, b1, b2, b3⟩ := mv1 hs inj ha mx h y0
  obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := ih _ (by
    rw [← c, Finset.card_equiv (Equiv.swap a a0) (t := Finset.univ.filter fun b => μ b < μ a) (by simp)]
    exact Finset.card_lt_card ⟨fun b => by simp; omega, fun k => by simpa using k (by simpa using ha : a ∈ _)⟩)
    _ (inj.comp (Equiv.swap a a0).injective) rfl y1 b2 b1
  exact ⟨μ', y', d1, d2, d3, d4, by simpa using add_mem d5 b3⟩
omit hs in
theorem nt (w : ι → ℤ) (g : GLv ι v) (a b) :
    ‖(tG v w * g * (tG v w)⁻¹).val a b‖ = qv v ^ (-(w a - w b)) * ‖g.val a b‖ := by
  rw [uniformizerTorus_conj_val, Cj, of_apply, norm_mul, norm_unif_zpow]
omit hs in
theorem tK {w : ι → ℤ} {g : GLv ι v} (h : g ∈ IntegralGLSubgroup v ι) (k : ∀ a b, qv v ^ (-(w a - w b)) * ‖g.val a b‖ ≤ 1) :
    tG v w * g * (tG v w)⁻¹ ∈ IntegralGLSubgroup v ι := mem_integralGL_iff_norm_det.2 ⟨fun a b => (nt w g a b).trans_le (k a b), by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul,
    norm_det_integralGLSubgroup h]⟩
theorem inj0 (a0 : ι) (k : ℕ) : ∀ μ : ι → ℤ, Function.Injective μ → ∀ y ∈ fx π (ParahoricSubgroup₂ v μ),
    π (tG v (n0 a0) ^ k) y ∈ cv π (N0 v a0) → y = 0 := by
  have q1 := one_lt_residueCard₇ v
  have ct : ∀ u ∈ N0 v a0, tG v (n0 a0) * u * (tG v (n0 a0))⁻¹ ∈ N0 v a0 := fun u hu =>
    ⟨par_norm (tG_mem_levGL (ν := n0 a0)).1 hu.1, tK hu.2 fun a b => by
      have := (mem_integralGLSubgroup.1 hu.2).1 a b
      rcases lt_or_ge (n0 a0 a) (n0 a0 b) with l | l
      · rw [rad_le_par hu.1 a b l]; simp
      · exact mul_le_one₀ (zpow_le_one_of_nonpos₀ q1.le (by omega)) (norm_nonneg _) this⟩
  have ck : ∀ k : ℕ, ∀ z ∈ cv π (N0 v a0), π (tG v (n0 a0) ^ k) z ∈ cv π (N0 v a0) := fun k z hz => by
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [pow_succ', pi_mul]; exact action_mem_coinvariantsKer_of_conj ct ih
  induction k with
  | zero =>
    intro μ inj y h c
    by_contra y0
    obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := mv2 hs a0 _ μ inj rfl y h y0
    refine d3 (eq_zero_of_fixed_of_mem_coinvariantsKer hs isCompact_parahoric₂ d4 (cv_mono (A := N0 v a0) (fun u hu => mem_parahoricSubgroup₂.2 ⟨hu.2, fun a b l => ?_⟩)
      (by simpa using add_mem d5 c)))
    have : b ≠ a0 := fun e => by have := d2 a; rw [e] at l; omega
    rw [mem_unipotentRadicalGL.1 hu.1 a b (by simp only [n0, if_neg this]; split_ifs <;> simp), one_apply_ne fun e => by simp [e] at l]
    simp
  | succ k ih =>
    intro μ inj y h c
    by_contra y0
    obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := mv2 hs a0 _ μ inj rfl y h y0
    obtain ⟨B, hB⟩ := (Set.finite_range μ').bddAbove
    have hB : ∀ b, μ' b < B + 1 := fun b => Int.lt_add_one_iff.2 (hB ⟨b, rfl⟩)
    refine d3 (pi_eq_zero.1 (ih (Function.update μ' a0 (B + 1)) (fun a b e => ?_) (π (tG v (n0 a0)) y') (fun g hg => ?_) ?_))
    · simp only [Function.update_apply] at e; split_ifs at e with e1 e2 e2
      exacts [e1.trans e2.symm, absurd e (hB b).ne', absurd e (hB a).ne, d1 e]
    · have I := (mem_integralGLSubgroup.1 hg.1).1
      have : tG v (-n0 a0) * g * (tG v (-n0 a0))⁻¹ ∈ ParahoricSubgroup₂ v μ' := ⟨tK hg.1 fun a b => ?_, fun a b l => ?_⟩
      · rw [← pi_mul, show g * tG v (n0 a0) = tG v (n0 a0) * (tG v (-n0 a0) * g * (tG v (-n0 a0))⁻¹) by
          rw [tG_map_neg]; group, pi_mul, d4 _ this]
      · simp only [Pi.neg_apply, n0]; split_ifs with e1 e2 e2
        · simpa using I a b
        · simpa using mul_le_one₀ (inv_le_one_of_one_le₀ q1.le) (norm_nonneg _) (I a b)
        · have := (norm_lt_one_iff _).1 (hg.2 a b (by simp [e1, e2, hB]))
          simpa using (mul_le_mul_of_nonneg_left this (residueCard_pos₃ v).le).trans_eq (mul_inv_cancel₀ (residueCard_ne_zero₄ v))
        · simpa using I a b
      · have : b ≠ a0 := fun e => by have := d2 a; rw [e] at l; omega
        rw [nt]; simp only [Pi.neg_apply, n0, if_neg this]; split_ifs with e1
        · simpa using mul_lt_one_of_nonneg_of_lt_one_left (inv_residueCard_pos₂ v).le (inv_lt_one_of_one_lt₀ q1) (I a b)
        · simpa using hg.2 a b (by simpa [e1, this] using l)
    · rw [← pi_mul, ← pow_succ]
      simpa using add_mem (ck (k + 1) _ d5) c
theorem inj (a0 : ι) (i : Function.Injective μ) {y} (h : y ∈ fx π (ParahoricSubgroup₂ v μ)) (c : y ∈ cv π (unipotentRadicalGL (n0 a0) (Fv F v))) :
    y = 0 := by
  obtain ⟨J, j1, j2, j3⟩ := ((glD v ι).exh (μ := n0 a0) trivial).cv c
  obtain ⟨k, hk⟩ := (glD v ι).shrink j2 j1 one_pos
  refine inj0 hs a0 k μ i y h (action_mem_coinvariantsKer_of_conj (fun u hu => ?_) j3)
  have := hk _ trivial ((glD v ι).gap_nsmul _ k) u hu
  rw [(glD v ι).t_nsmul trivial, show (glD v ι).t (n0 a0) = tG v (n0 a0) from (glD v ι).φ_t trivial] at this
  exact ⟨par_norm (pow_mem (tG_mem_levGL (ν := n0 a0)).1 k) (j1 hu), principalCongruenceSubgroupGL_le₄ 1 this⟩
end AutomorphicTensorProduct.ParahoricSubgroups
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.ParahoricSubgroups
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
open AutomorphicRepresentationsGL.Lc PiTensorProduct
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ} {κ : Fin n → ℤ}
theorem fix_iso {H : Type} [Group H] {ρ ρ' : Rp H} {J} : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → Fixes ρ J → Fixes ρ' J :=
  fun ⟨e, h⟩ ⟨y, a, b⟩ => ⟨e y, by simpa using a, fun k hk => by rw [← h, b k hk]⟩
theorem fix_mono {H : Type} [Group H] {ρ : Rp H} {J J'} (l : J' ≤ J) : Fixes ρ J → Fixes ρ J' :=
  fun ⟨y, a, b⟩ => ⟨y, a, fun k hk => b k (l hk)⟩
theorem rx_mem_parahoric (e : ι' ≃ ι) {g : GLv ι' v} (h : g ∈ ParahoricSubgroup₂ v (μ ∘ e)) : rx e g ∈ ParahoricSubgroup₂ v μ :=
  ⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => (mem_integralGLSubgroup.1 h.1).1 _ _, by rw [det_reindexGL₂, norm_det_integralGLSubgroup h.1]⟩, fun a b l => h.2 _ _ (by simpa using l)⟩
theorem fixes_reindex_parahoricSubgroup_iff (e : ι' ≃ ι) {ρ : Rp (GLv ι v)} : Fixes (reidx e ρ) (ParahoricSubgroup₂ v (μ ∘ e)) ↔ Fixes ρ (ParahoricSubgroup₂ v μ) :=
  ⟨fun ⟨y, a, b⟩ => ⟨y, a, fun k hk => by
    have := b (rx e.symm k) (rx_mem_parahoric e.symm (by rwa [show (μ ∘ e) ∘ e.symm = μ from funext fun a => by simp]))
    rwa [reidx_pi, rx_rx_symm] at this⟩, fun ⟨y, a, b⟩ => ⟨y, a, fun k hk => b _ (rx_mem_parahoric e hk)⟩⟩
theorem act_K {l : ∀ i, GLv (β.B i) v} (h : ∀ i, l i ∈ IntegralGLSubgroup v _) : act β π z l = map fun i => (π i).π (l i) := by
  simp [Lc.act, fun i => norm_det_integralGLSubgroup (h i)]
theorem fixes_of_act_fixed_ne_zero {J : ∀ i, Subgroup (GLv (β.B i) v)} (hJ : ∀ i, J i ≤ IntegralGLSubgroup v _) {y} (y0 : y ≠ 0)
    (h : ∀ l, (∀ i, l i ∈ J i) → act β π z l y = y) (k) : Fixes (π k) (J k) := by
  obtain ⟨p, p1, p2⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.exists_separating_tensor_contractions (fun i => (π i).Y) k
  obtain ⟨L, hL⟩ := not_forall.1 (mt (p1 y) y0)
  refine ⟨_, hL, fun g hg => ?_⟩
  have m : ∀ i, (Pi.mulSingle k g : ∀ i, GLv (β.B i) v) i ∈ J i := fun i => by
    by_cases e : i = k
    · subst e; simpa using hg
    · simp [Pi.mulSingle_eq_of_ne e]
  have := p2 L (fun i => (π i).π ((Pi.mulSingle k g : ∀ i, GLv (β.B i) v) i))
    (fun j e => by simp [Pi.mulSingle_eq_of_ne e]) y
  rw [← act_K fun i => hJ i (m i), h _ m] at this
  simpa using this.symm
theorem levi_mem_parahoricSubgroup {l : ∀ i, GLv (β.B i) v} (h : ∀ i, l i ∈ ParahoricSubgroup₂ v fun a : β.B i => κ a.1) : β.levi l ∈ ParahoricSubgroup₂ v κ := by
  refine ⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩, fun a b e => ?_⟩
  · simp only [Blocks.levi_val, Blocks.leviMatrix]; split_ifs
    exacts [(mem_integralGLSubgroup.1 (h _).1).1 _ _, by simp]
  · rw [(β.hasLeviComponent_levi _).det, norm_prod]; exact Finset.prod_eq_one fun j _ => norm_det_integralGLSubgroup (h j).1
  · simp only [Blocks.levi_val, Blocks.leviMatrix]; split_ifs
    exacts [(h _).2 _ _ e, by simp]
theorem leviPart_mem_parahoricSubgroup {l : ∀ i, GLv (β.B i) v} {p} (e : β.HasLeviComponent l p) (h : p ∈ ParahoricSubgroup₂ v κ) (i) : l i ∈ ParahoricSubgroup₂ v fun a : β.B i => κ a.1 :=
  ⟨mem_integralGLSubgroup.2 ⟨fun a b => e.2 i a b ▸ (mem_integralGLSubgroup.1 h.1).1 _ _, fun a b => by
    have := e.inv.2 i a b; exact this ▸ (mem_integralGLSubgroup.1 h.1).2 _ _⟩, fun a b k => e.2 i a b ▸ h.2 _ _ k⟩
variable (β π z) in
abbrev IR : Rp (GLv (Fin n) v) := AutomorphicComparison.invariantSubrepresentation (ParabolicInducedSpace β π z) (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z)
theorem sec (h : ∀ i, Fixes (π i) (ParahoricSubgroup₂ v fun a : β.B i => κ a.1)) : Fixes (IR β π z) (ParahoricSubgroup₂ v κ) := by
  classical
  choose y hy hm using h
  have fix : ∀ l p, β.HasLeviComponent l p → p ∈ ParahoricSubgroup₂ v κ → act β π z l (tprod ℂ y) = tprod ℂ y := fun l p e hp => by
    simp [act_K fun i => (leviPart_mem_parahoricSubgroup e hp i).1, fun i => hm i _ (leviPart_mem_parahoricSubgroup e hp i)]
  let D : GLv (Fin n) v → Prop := fun g => ∃ l, ∃ p, β.HasLeviComponent l p ∧ p⁻¹ * g ∈ ParahoricSubgroup₂ v κ
  let f : GLv (Fin n) v → ⨂[ℂ] i, (π i).Y := fun g => if h : D g then act β π z h.choose (tprod ℂ y) else 0
  have hf : ∀ g l p, β.HasLeviComponent l p → p⁻¹ * g ∈ ParahoricSubgroup₂ v κ → f g = act β π z l (tprod ℂ y) := fun g l p e hp => by
    have d : D g := ⟨l, p, e, hp⟩
    obtain ⟨p', e', hp'⟩ := d.choose_spec
    simp only [f, dif_pos d]
    rw [← fix _ _ (e'.inv.mul e) (by simpa [mul_assoc] using mul_mem hp' (inv_mem hp)), ← act_mul,
      fix _ _ (e'.inv.mul e) (by simpa [mul_assoc] using mul_mem hp' (inv_mem hp)), mul_inv_cancel_left]
  have fj : ∀ j ∈ ParahoricSubgroup₂ v κ, rt j f = f := fun j hj => funext fun g => by
    by_cases d : D g
    · obtain ⟨l, p, e, hp⟩ := d
      rw [hf g l p e hp]; exact hf _ l p e (by rw [← mul_assoc]; exact mul_mem hp hj)
    · simp only [rt, f, dif_neg d]
      exact dif_neg fun ⟨l, p, e, hp⟩ => d ⟨l, p, e, by simpa [mul_assoc] using mul_mem hp (inv_mem hj)⟩
  refine ⟨⟨f, mem_I.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, isOpen_parahoric₂, fj⟩, fun l p g e => ?_⟩⟩, fun e => tprod_ne hy ?_,
    fun j hj => Subtype.ext (fj j hj)⟩
  · by_cases d : D g
    · obtain ⟨l', p', e', hp⟩ := d
      rw [hf g l' p' e' hp, hf _ _ _ (e.mul e') (by simpa [mul_assoc] using hp), act_mul]
    · simp only [f, dif_neg d, map_zero]
      exact dif_neg fun ⟨l', p', e', hp⟩ => d ⟨_, _, e.inv.mul e', by simpa [mul_assoc] using hp⟩
  · rw [← act_one β π z (tprod ℂ y), ← hf 1 1 1 Blocks.HasLeviComponent.one (by simp), show f = 0 from congrArg Subtype.val e]; rfl
theorem m0_le (h : Antitone κ) : ParahoricSubgroup₂ v (m0 n) ≤ ParahoricSubgroup₂ v κ := parahoricSubgroup_mono fun a b e => by
  have : b < a := not_le.1 fun l => (h l).not_gt e
  simpa [m0] using this
theorem anti (κ : Fin n → ℤ) : ∃ s : Fin n ≃ Fin n, Antitone (κ ∘ s) :=
  ⟨Tuple.sort (-κ), fun a b l => by simpa using Tuple.monotone_sort (-κ) l⟩
theorem mackey : Fixes (IR β π z) (ParahoricSubgroup₂ v κ) ↔
    ∃ s : Fin n ≃ Fin n, ∀ i, Fixes (π i) (ParahoricSubgroup₂ v fun a : β.B i => κ (s a.1)) := by
  refine ⟨fun h => ?_, fun ⟨s, h⟩ => by
    simpa [Function.comp_def] using fixes_parahoricSubgroup_comp_perm s.symm (sec (z := z) (κ := κ ∘ s) h)⟩
  obtain ⟨s0, a0⟩ := anti κ
  obtain ⟨f, f0, hf⟩ := fixes_parahoricSubgroup_comp_perm s0 h
  obtain ⟨x, hx⟩ := not_forall.1 fun e => f0 (Subtype.ext (funext e))
  obtain ⟨p, hp, s, j, hj, rfl⟩ := borel_weyl_iwahori_decomposition x
  obtain ⟨l, e⟩ := β.exists_hasLeviComponent (p := p) fun a b k => hp a b (by simpa [m0] using β.mono.reflect_lt k)
  have e1 : f.1 (pw v s * j) = f.1 (pw v s) := congrFun (congrArg Subtype.val (hf j (m0_le a0 hj))) (pw v s)
  rw [mul_assoc, (mem_I.1 f.2).2 l p _ e, e1] at hx
  refine ⟨s.trans s0, fixes_of_act_fixed_ne_zero (z := z) (fun _ => parahoricSubgroup_le_integralGL) (y := f.1 (pw v s)) (fun k => hx (by rw [k, map_zero]; rfl)) fun l hl => ?_⟩
  have := congrFun (congrArg Subtype.val (permMatrix_apply_mem_fixedVectors (π := (IR β π z).π) s hf _ (levi_mem_parahoricSubgroup (κ := (κ ∘ s0) ∘ s) hl))) 1
  rw [← (mem_I.1 f.2).2 l _ _ (β.hasLeviComponent_levi l)]
  have : f.1 (1 * β.levi l * pw v s) = f.1 (1 * pw v s) := this
  simpa using this
theorem fix_emb {ρ : Rp (GLv (Fin n) v)} {J} : Emb (ParabolicInducedSpace β π z) ρ → Fixes ρ J → Fixes (IR β π z) J :=
  fun ⟨T, a, b, c⟩ ⟨y, y0, h⟩ => ⟨⟨T y, b y⟩, fun e => y0 (a ((congrArg Subtype.val e).trans (map_zero T).symm)),
    fun k hk => Subtype.ext (by rw [AutomorphicComparison.invariantSubrepresentation_val]; dsimp only; rw [← c, h k hk])⟩
theorem lift_quo {ρ : Rp (GLv (Fin n) v)} (hs : Smooth ρ.π) {J : Subgroup _} (hJ : IsCompact (J : Set (GLv (Fin n) v)))
    {T : (GLv (Fin n) v → _) →ₗ[ℂ] ρ.Y} (a : (ParabolicInducedSpace β π z).map T = ⊤)
    (b : ∀ g, ∀ f ∈ ParabolicInducedSpace β π z, T (rt g f) = ρ.π g (T f)) {y} (h : y ∈ fx ρ.π J) :
    ∃ f : ParabolicInducedSpace β π z, f ∈ fx (IR β π z).π J ∧ T f = y := by
  obtain ⟨f, hf, e⟩ := a.ge (Submodule.mem_top (x := y))
  have sm : Smooth (IR β π z).π := rep_smooth (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z) fun f hf => (mem_I.1 hf).1
  obtain ⟨g, -, c, d⟩ := EqOn.fx sm hJ (τ := ρ.π) (A := ⊤) (T := T ∘ₗ (ParabolicInducedSpace β π z).subtype) (fun g f _ => b g f.1 f.2)
    inv_top hs h ⟨⟨f, hf⟩, trivial, e⟩
  exact ⟨g, c, d⟩
theorem fix_quo {ρ : Rp (GLv (Fin n) v)} (hs : Smooth ρ.π) : Quo (ParabolicInducedSpace β π z) ρ → Fixes ρ (ParahoricSubgroup₂ v κ) →
    Fixes (IR β π z) (ParahoricSubgroup₂ v κ) := fun ⟨T, a, b⟩ ⟨y, y0, h⟩ =>
  let ⟨f, c, d⟩ := lift_quo hs isCompact_parahoric₂ a b h
  ⟨f, fun e => y0 (by rw [← d, show f = 0 from e]; simp), c⟩
theorem fix_inj {ρ : Rp (GLv ι v)} (i : Function.Injective ν) (j : Function.Injective μ) (h : Fixes ρ (ParahoricSubgroup₂ v μ)) :
    Fixes ρ (ParahoricSubgroup₂ v ν) := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨s, a⟩ := anti (μ ∘ e)
  obtain ⟨t, b⟩ := anti (ν ∘ e)
  have a' := a.strictAnti_of_injective ((j.comp e.injective).comp s.injective)
  have := fix_mono (m0_le a) (fixes_parahoricSubgroup_comp_perm s ((fixes_reindex_parahoricSubgroup_iff e).2 h))
  have := fixes_parahoricSubgroup_comp_perm t.symm (fix_mono (J' := ParahoricSubgroup₂ v ((ν ∘ e) ∘ t)) (parahoricSubgroup_mono fun c d l =>
    b.strictAnti_of_injective ((i.comp e.injective).comp t.injective) (by simpa [m0] using l)) this)
  exact (fixes_reindex_parahoricSubgroup_iff e).1 (by simpa [Function.comp_def] using this)
theorem fix_any {ρ : Rp (GLv ι v)} (i : Function.Injective ν) (h : Fixes ρ (ParahoricSubgroup₂ v μ)) : Fixes ρ (ParahoricSubgroup₂ v ν) := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨s, a⟩ := anti (μ ∘ e)
  exact (fixes_reindex_parahoricSubgroup_iff e).1 (fix_inj (i.comp e.injective) m0_inj (fix_mono (m0_le a) (fixes_parahoricSubgroup_comp_perm s ((fixes_reindex_parahoricSubgroup_iff e).2 h))))
end AutomorphicTensorProduct.ParahoricSubgroups
end
end
