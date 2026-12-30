import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.SectionBound

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP MvPolynomial
namespace Vl
variable {k G V ι κ σ ν ν' μ : Type} [CommRing k] [Group G] [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ] [Fintype σ] [Fintype μ]
  [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] [DecidableEq μ] {M : FiniteLengthSystem.{0} k} {α : FiniteLengthSystem.Act G M}
  {e n N : V → ℕ}
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable (V M ι) in
structure Fm where
  Φ : ∀ {ν : Type} [Fintype ν] [DecidableEq ν], PolynomialModuleStructure V k ν → M.Sub (ι × ν)
  hom : ∀ {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] (ψ : PolynomialModuleStructure V k ν) (ψ' : PolynomialModuleStructure V k ν') (c : Matrix ν' ν k),
    (∀ p, c * ψ p = ψ' p * c) → (Φ ψ).map (oneKronecker ι c) ≤ Φ ψ'
  tri : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (ψ ψ₀ : PolynomialModuleStructure V k ν) (d : ν → ℕ) (c : ℕ), (∀ p, Tri d d (ψ p) (ψ₀ p)) →
    (Φ ψ₀).map (oneKronecker ι (pjR k (d · = c))) ≤ pcR (fun y => d y.2) c (Φ ψ)
theorem projection_comm_of_triangular {d : ν → ℕ} {t t₀ : Matrix ν ν k} (h : Tri d d t t₀) (c) : pjR k (d · = c) * t₀ = t₀ * pjR k (d · = c) := by
  ext a a'
  simp only [Matrix.mul_apply, pjR, ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    (h a a').2]
  split_ifs <;> first | rfl | omega
theorem kronecker_coordProjection (E : ν → Prop) : oneKronecker ι (pjR k E) = pjR k fun y => E y.2 := by
  ext ⟨i, q⟩ ⟨i', q'⟩
  by_cases h : i = i'
  · subst h; exact (mul_comm _ _).trans ((congrArg _ (one_apply_eq i)).trans ((mul_one _).trans (by unfold pjR; congr 1; simp)))
  · exact (mul_eq_zero_of_left (one_apply_ne h) _).trans (if_neg fun a => h (congrArg Prod.fst a.1)).symm
theorem map_coordProjection_le_vanishingOnSubmodule {S : M.Sub σ} (E : σ → Prop) : S.map (pjR k E) ≤ vanishingOnSubmodule M fun a => ¬E a := by
  rintro _ ⟨z, -, rfl⟩; exact mem_vanishingOnSubmodule.2 fun a h => by rw [act_pjR, if_neg h]
namespace Fm
def cst (x : M.Sub ι) : Fm V ι M := ⟨fun _ => cpS _ x, fun _ _ c _ => copy_map_oneKronecker_le c, fun _ _ _ _ _ => le_gradedPiece (copy_map_oneKronecker_le _) (by rw [kronecker_coordProjection]; exact map_coordProjection_le_vanishingOnSubmodule _)⟩
variable (F : Fm V ι M)
def map (θ : Matrix κ ι (MvPolynomial V k)) : Fm V κ M where
  Φ ψ := (F.Φ ψ).map (atM ψ θ)
  hom ψ ψ' c h := by rw [Sub.map_map, atM_hom _ _ h, ← Sub.map_map]; exact Sub.map_mono _ (F.hom _ _ c h)
  tri ψ ψ₀ d c h := by
    rw [Sub.map_map, atM_hom _ _ fun p => projection_comm_of_triangular (h p) c, ← Sub.map_map]
    exact (Sub.map_mono _ (F.tri _ _ d c h)).trans (map_gradedPiece_le_of_triangular (atM_tri h θ))
def rn (α : FiniteLengthSystem.Act G M) (g : G) : Fm V ι M where
  Φ ψ := rnR α g (F.Φ ψ)
  hom ψ ψ' c h := by rw [← Hom.app_map]; exact Hom.mono _ (F.hom _ _ c h)
  tri ψ ψ₀ d c h := by rw [← Hom.app_map, ← translate_gradedPiece]; exact Hom.mono _ (F.tri _ _ d c h)
def cm (f : MvPolynomial V k →ₐ[k] MvPolynomial V k) : Fm V ι M :=
  ⟨fun ψ => F.Φ (ψ.comp f), fun _ _ c h => F.hom _ _ c fun _ => h _, fun _ _ d c h => F.tri _ _ d c fun _ => h _⟩
abbrev of (u : M.Sub (ι × ExponentBox₅ e)) : Fm V ι M := (cst u).map (gen k ι e)
def FamilyLe₂ (F' : Fm V ι M) : Prop := ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ψ : PolynomialModuleStructure V k ν), F.Φ ψ ≤ F'.Φ ψ
def Rk (r : ℝ) : Prop := ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ψ : PolynomialModuleStructure V k ν), lg (F.Φ ψ) ≤ r * card ν
def IsLeadingTermSubmodule (m : V → ℕ) (ψ : PolynomialModuleStructure V k ν) (P : M.Sub (ι × ν)) : Prop :=
  ∀ N (c : ExponentBox₅ N), (∀ v, m v ≤ c v) → P.map (oneKronecker ι (inc k ν c)) ≤ pcR dg (lex c) (F.Φ (T N ψ))
variable {F} {F' : Fm V ι M} {m : V → ℕ} {ψ : PolynomialModuleStructure V k ν} {ψ' : PolynomialModuleStructure V k ν'} {P P' : M.Sub (ι × ν)} {r : ℝ}
theorem IsLeadingTermSubmodule.mono (h : F.IsLeadingTermSubmodule m ψ P) (l : P' ≤ P) (l' : F.FamilyLe₂ F') : F'.IsLeadingTermSubmodule m ψ P' := fun N c a => (Sub.map_mono _ l).trans ((h N c a).trans (gradedPiece_mono₂ (l' _ _)))
theorem FamilyLe₂.rfl : F.FamilyLe₂ F := fun _ _ _ _ => le_rfl
theorem familyRelation_iSup {J : Sort*} {P : J → M.Sub (ι × ν)} (h : ∀ i, F.IsLeadingTermSubmodule m ψ (P i)) : F.IsLeadingTermSubmodule m ψ (⨆ i, P i) := fun N c a =>
  Sub.map_le_iff.2 (iSup_le fun i => Sub.map_le_iff.1 (h i N c a))
theorem IsLeadingTermSubmodule.sup (h : F.IsLeadingTermSubmodule m ψ P) (h' : F.IsLeadingTermSubmodule m ψ P') : F.IsLeadingTermSubmodule m ψ (P ⊔ P') := fun N c a => (Sub.map_sup _ _ _).trans_le (sup_le (h N c a) (h' N c a))
theorem IsLeadingTermSubmodule.le (h : F.IsLeadingTermSubmodule m ψ P) {m'} (l : m ≤ m') : F.IsLeadingTermSubmodule m' ψ P := fun N c a => h N c fun v => (l v).trans (a v)
theorem familyRelation_self : F.IsLeadingTermSubmodule m ψ (F.Φ ψ) := fun N c _ => by
  have a : oneKronecker ι (inc k ν c) = oneKronecker ι (pjR k fun y : ExponentBox₅ N × ν => lex y.1 = lex c) * oneKronecker ι (inc k ν c) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]; congr 1
    ext ⟨c', q'⟩ q; by_cases h : c' = c <;> simp [Matrix.mul_apply, mx, pjR, h]
  rw [a, ← Sub.map_map]
  exact (Sub.map_mono _ (F.hom _ _ _ (inc_hom c))).trans (F.tri _ _ _ _ (T_tri ψ))
theorem IsLeadingTermSubmodule.map (h : F.IsLeadingTermSubmodule m ψ P) (θ : Matrix κ ι (MvPolynomial V k)) : (F.map θ).IsLeadingTermSubmodule m ψ (P.map (atM ψ θ)) := fun N c a => by
  rw [Sub.map_map, atM_hom _ _ (inc_hom c), ← Sub.map_map]
  exact (Sub.map_mono _ (h N c a)).trans (map_gradedPiece_le_of_triangular (atM_tri (T_tri ψ) θ))
theorem IsLeadingTermSubmodule.rn (h : F.IsLeadingTermSubmodule m ψ P) (g) : (F.rn α g).IsLeadingTermSubmodule m ψ (rnR α g P) := fun N c a => by
  rw [← Hom.app_map]; exact (Hom.mono _ (h N c a)).trans_eq (translate_gradedPiece g)
theorem IsLeadingTermSubmodule.hom (h : F.IsLeadingTermSubmodule m ψ P) {t : Matrix ν' ν k} (i : ∀ p, t * ψ p = ψ' p * t) : F.IsLeadingTermSubmodule m ψ' (P.map (oneKronecker ι t)) := fun N c a => by
  have q : oneKronecker ι (inc k ν' c) * oneKronecker ι t = oneKronecker ι (oneKronecker (ExponentBox₅ N) t) * oneKronecker ι (inc k ν c) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]; congr 1
    ext ⟨c', q'⟩ q; by_cases h : c' = c <;> simp [Matrix.mul_apply, mx, h]
  rw [Sub.map_map, q, ← Sub.map_map]
  refine (Sub.map_mono _ (h N c a)).trans ((map_gradedPiece_le_of_triangular (t := oneKronecker ι (oneKronecker (ExponentBox₅ N) t)) fun y x => ?_).trans (gradedPiece_mono₂ (F.hom _ _ _ fun p => atM_hom _ _ i _)))
  by_cases u : y.2.1 = x.2.1 <;> simp [dg, u, lex_inj]
theorem IsLeadingTermSubmodule.length_le_of_leadingTerms (α : FiniteLengthSystem.Act G M) (h : F.IsLeadingTermSubmodule m ψ P) (a : F.Rk r) : lg P ≤ r * card ν := by
  have q : ∀ s : ℕ, lg P ≤ r * card ν * ∏ v, (1 + m v * (1 / ((s : ℝ) + 1))) := fun s => by
    have := (cnt α (f := fun (c : ExponentBox₅ fun _ : V => s + 1) v => ((c v).addNat (m v) : Fin (s + 1 + m v)))
      (fun a c h => funext fun v => Fin.ext (by simpa [Fin.ext_iff] using congrFun h v)) fun c => h _ _ fun v => by simp).trans (a _ _)
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (Nat.cast_pos.2 card_pos)
    simp only [card_prod, card_pi, Fintype.card_fin, Nat.cast_mul, Nat.cast_prod]
    rw [mul_left_comm (∏ _, _), ← Finset.prod_mul_distrib, mul_assoc, mul_comm (card ν : ℝ)]
    congr 3 with v; push_cast; field_simp
  have t := (tendsto_finset_prod Finset.univ fun v _ => (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (m v : ℝ)).const_add 1).const_mul (r * card ν)
  simpa using ge_of_tendsto' t q
end Fm
variable (ψ : PolynomialModuleStructure V k ν)
theorem tau_eq (y x) : tau ι e ψ y x = if y.1.1 = x.1.1 then ψ (bin k e e y.2 x.1.2) y.1.2 x.2 else 0 := by rw [tau, bin, sh_mon]; rfl
theorem tau_left : ∃ s : Matrix ((ι × ExponentBox₅ e) × ν) ((ι × ν) × ExponentBox₅ e) k, s * tau ι e ψ = 1 := ⟨.of fun x y => if x.1.1 = y.1.1 then ψ ((bin k e e)⁻¹ x.1.2 y.2) x.2 y.1.2 else 0, by
  ext ⟨⟨i, a⟩, q⟩ ⟨⟨i', a'⟩, q'⟩
  have := congrArg (fun p => ψ (p a a') q q') (nonsing_inv_mul (bin k e e) bin_unit)
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply] at this
  rw [Finset.sum_comm] at this
  refine Matrix.mul_apply.trans ?_
  by_cases h : i = i'
  · simp only [tau_eq, Fintype.sum_prod_type, of_apply, h, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, this]
    by_cases u : a = a' <;> simp [u, one_apply, h]
  · simp [tau_eq, Fintype.sum_prod_type, h]⟩
abbrev tz (u : M.Sub (ι × ExponentBox₅ e)) : M.Sub ((ι × ν) × ExponentBox₅ e) := (cpS ν u).map (tau ι e ψ)
def vlS (u : M.Sub (ι × ExponentBox₅ e)) : M.Sub (ι × ν) := ⨆ a, (pcR (fun y => lex y.2) (lex a) (tz ψ u)).map (sel k fun y => (y, a))
variable {ψ} {u : M.Sub (ι × ExponentBox₅ e)}
theorem gr_le : gradedTranslateSubmodule α (fun y => lex y.2) (fun _ => 1) (tz ψ u) ≤ cpS _ (vlS ψ u) := iSup_le fun y => (α.one _ _).trans_le fun z hz => Sub.mem_pi.2 fun a => by
  by_cases h : a = y.2
  · exact le_iSup (fun a => ((pcR (fun y => lex y.2) (lex a) (tz ψ u)).map (sel k fun y => (y, a)) : M.Sub _)) a (Sub.mem_map_selection_iff.2 ⟨z, h ▸ hz, rfl⟩)
  · rw [show (fun i => z (i, a)) = 0 from funext fun i => mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule hz) _ fun e => h (lex_inj.1 e)]; exact Submodule.zero_mem _
theorem card_mul_length_le_card_box_mul_length_values (α : FiniteLengthSystem.Act G M) : card ν * lg u ≤ card (ExponentBox₅ e) * lg (vlS ψ u) := by
  obtain ⟨s, h⟩ := tau_left (ι := ι) (e := e) ψ
  rw [← length_copies_eq_card_mul, ← length_copies_eq_card_mul, ← length_map_of_leftInverse h, ← length_graded_over_ring (α := α) (d := fun y => lex y.2) (ρ := fun _ => 1) fun _ _ _ => rfl]
  exact sub_length_mono gr_le
theorem familyRelation_values : (Fm.of u).IsLeadingTermSubmodule e ψ (vlS ψ u) := Fm.familyRelation_iSup fun a N c l => by
  have la : ∀ v, (a v : ℕ) ≤ c v := fun v => (a v).2.le.trans (l v)
  let s : ExponentBox₅ N := fun v => ⟨c v - a v, (Nat.sub_le _ _).trans_lt (c v).2⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, z₁, z₂⟩ := mem_gradedPiece_iff.1 hz
  have A : ∀ i (c' : ExponentBox₅ N) q, act M.W (cyc ι e (T N ψ) (inc k ν s)) y (i, c', q) = ∑ x : (ι × ExponentBox₅ e) × ν,
      (if i = x.1.1 then ψ ((sh (monomial (mon x.1.2) (1 : k)) * monomial (mon s) 1).coeff (mon c')) q x.2 else 0) • y x := fun i c' q =>
    Finset.sum_congr rfl fun x _ => by simp [cyc, Matrix.mul_apply, mx, T_apply]
  have B : ∀ i (c' : ExponentBox₅ N) q (a' : ExponentBox₅ e), mon c' = mon a' + mon s → act M.W (cyc ι e (T N ψ) (inc k ν s)) y (i, c', q) = act M.W (tau ι e ψ) y ((i, q), a') :=
    fun i c' q a' h => (A i c' q).trans (Finset.sum_congr rfl fun x _ => by rw [tau_eq, h, coeff_mul_monomial, mul_one]; rfl)
  refine mem_gradedPiece_iff.2 ⟨_, cyc_val (inc k ν s) ⟨y, hy, rfl⟩, fun ⟨i, c', q⟩ h => ?_, fun ⟨i, c', q⟩ => ?_⟩
  · by_cases g : ∃ a' : ExponentBox₅ e, mon c' = mon a' + mon s
    · obtain ⟨a', g⟩ := g
      rw [B i c' q a' g]
      refine z₁ _ (lex_lt (fun v => ?_) h)
      have := DFunLike.congr_fun g v; have := la v
      simp only [mon_apply, Finsupp.add_apply, s] at *; omega
    · refine (A i c' q).trans (Finset.sum_eq_zero fun x _ => ?_)
      by_cases z : (sh (monomial (mon x.1.2) (1 : k)) * monomial (mon s) (1 : MvPolynomial V k)).coeff (mon c') = 0
      · rw [z]; simp
      refine (g ?_).elim
      obtain ⟨z, z'⟩ := le_of_coeff z
      obtain ⟨a', g⟩ := ex_mon (e := e) (s := mon c' - mon s) fun v => lt_of_le_of_lt (not_lt.1 fun l => z' (by
        rw [sh_mon, Finset.prod_eq_zero (Finset.mem_univ v) (by rw [mon_apply, Nat.choose_eq_zero_of_lt l, Nat.cast_zero]), map_zero])) (x.1.2 v).2
      exact ⟨a', by rw [g, tsub_add_cancel_of_le z]⟩
  · simp only [dg, lex_inj]
    split_ifs with h
    · subst h
      rw [B i c' q a (Finsupp.ext fun v => (Nat.add_sub_of_le (la v)).symm), ← (z₂ ((i, q), a)).trans (if_pos rfl)]
      simp [act_apply, Fintype.sum_prod_type, one_apply, mx, ite_smul, sel]
    · exact mem_vanishingOnSubmodule.1 (map_inclusion_le_vanishingOnSubmodule (P := ⊤) c ⟨_, Submodule.mem_top, rfl⟩) _ fun e => h (lex_inj.1 e)
end Vl

end JetModuleSystems
