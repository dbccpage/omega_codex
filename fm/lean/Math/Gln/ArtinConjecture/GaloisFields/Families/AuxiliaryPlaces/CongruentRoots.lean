import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.GeneralisedEigenvectors
import Gln.ArtinConjecture.GaloisFields.Families.Coefficients.SymmetricFunctions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam (gE)
open DworkFamily.St (Ql)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem mem_maxGenEigenspace_iff_exists_pow {T : Module.End ℂ V} {a : ℂ} {v : V} :
    v ∈ T.maxGenEigenspace a ↔ ∃ k : ℕ, ((T - a • 1) ^ k) v = 0 := Module.End.mem_maxGenEigenspace _ _ _

theorem gE_disj (T : Module.End ℂ V) {P Q : Set ℂ} (h : Disjoint P Q) : Disjoint (gE T P) (gE T Q) :=
  T.independent_maxGenEigenspace.disjoint_biSup_biSup h

theorem gE_single {T : Module.End ℂ V} {P : Set ℂ} {a : ℂ} (ha : a ∉ P) {v : V} (h1 : v ∈ T.maxGenEigenspace a)
    (h2 : v ∈ gE T P) : v = 0 :=
  (Submodule.disjoint_def.1 (gE_disj T (Set.disjoint_singleton_left.2 ha))) v
    ((le_iSup₂ (f := fun b (_ : b ∈ ({a} : Set ℂ)) => T.maxGenEigenspace b) a rfl) h1) h2

theorem mem_gE {T : Module.End ℂ V} {P : Set ℂ} {a : ℂ} (ha : a ∈ P) {v : V} (h1 : v ∈ T.maxGenEigenspace a) :
    v ∈ gE T P := (le_iSup₂ (f := fun b (_ : b ∈ P) => T.maxGenEigenspace b) a ha) h1

theorem pow_map (j : W →ₗ[ℂ] V) {S : Module.End ℂ W} {T : Module.End ℂ V} (h : ∀ w, T (j w) = j (S w)) :
    ∀ (k : ℕ) (w : W), (T ^ k) (j w) = j ((S ^ k) w)
  | 0, w => rfl
  | k + 1, w => by rw [pow_succ', Module.End.mul_apply, pow_map j h k w, h, pow_succ', Module.End.mul_apply]

theorem map_mem_maxGenEigenspace_iff (j : W →ₗ[ℂ] V) (hj : Function.Injective j) {S : Module.End ℂ W} {T : Module.End ℂ V}
    (h : ∀ w, T (j w) = j (S w)) (a : ℂ) (w : W) : j w ∈ T.maxGenEigenspace a ↔ w ∈ S.maxGenEigenspace a := by
  have hh : ∀ w, (T - a • 1 : Module.End ℂ V) (j w) = j ((S - a • 1 : Module.End ℂ W) w) := fun w => by
    simp [h]
  rw [mem_maxGenEigenspace_iff_exists_pow, mem_maxGenEigenspace_iff_exists_pow]
  refine exists_congr fun k => ?_
  rw [pow_map j hh k w]
  exact ⟨fun e => hj (by rw [e, map_zero]), fun e => by rw [e, map_zero]⟩

theorem gE_map [FiniteDimensional ℂ W] (j : W →ₗ[ℂ] V) (hj : Function.Injective j) {S : Module.End ℂ W}
    {T : Module.End ℂ V} (h : ∀ w, T (j w) = j (S w)) (P : Set ℂ) (w : W) : j w ∈ gE T P ↔ w ∈ gE S P := by
  have hle : ∀ Q : Set ℂ, gE S Q ≤ (gE T Q).comap j := fun Q =>
    iSup₂_le fun a ha u hu => mem_gE ha ((map_mem_maxGenEigenspace_iff j hj h a u).2 hu)
  refine ⟨fun hw => ?_, fun hw => hle P hw⟩
  have htop : gE S P ⊔ gE S Pᶜ = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top S]
    refine iSup_le fun a => ?_
    by_cases ha : a ∈ P
    · exact le_sup_of_le_left fun v hv => mem_gE ha hv
    · exact le_sup_of_le_right fun v hv => mem_gE (show a ∈ Pᶜ from ha) hv
  obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := w) : w ∈ gE S P ⊔ gE S Pᶜ)
  have h0 : j u' = 0 := Submodule.disjoint_def.1 (gE_disj T (disjoint_compl_right (a := P))) _
    (by rw [show j u' = j w - j u by rw [← e, map_add, add_sub_cancel_left]]; exact sub_mem hw (hle P hu)) (hle Pᶜ hu')
  rw [← e, show u' = 0 from hj (by rw [h0, map_zero]), add_zero]
  exact hu

theorem joint [FiniteDimensional ℂ V] {ι : Type} (T : ι → Module.End ℂ V) (hc : ∀ a b, Commute (T a) (T b))
    (P : ι → Set ℂ) (s : Finset ι) : ∀ Z : Submodule ℂ V, (∀ k, ∀ z ∈ Z, T k z ∈ Z) →
    (∀ k ∈ s, Z ≤ gE (T k) (P k)) →
    Z ≤ Submodule.span ℂ {v | v ∈ Z ∧ ∀ k ∈ s, ∃ a ∈ P k, v ∈ (T k).maxGenEigenspace a} := by
  induction s using Finset.induction_on with
  | empty => exact fun Z _ _ v hv => Submodule.subset_span ⟨hv, by simp⟩
  | insert k s hks ih =>
    intro Z hZ hs
    have e : Z = ⨆ a, Z ⊓ (T k).maxGenEigenspace a :=
      Submodule.eq_iSup_inf_genEigenspace ⊤ (hZ k) (Module.End.iSup_maxGenEigenspace_eq_top (T k))
    refine e.le.trans (iSup_le fun a => ?_)
    by_cases ha : a ∈ P k
    · refine (ih (Z ⊓ (T k).maxGenEigenspace a) (fun l z hz => ⟨hZ l z hz.1,
        Module.End.mapsTo_maxGenEigenspace_of_comm (hc k l) a hz.2⟩) fun l hl =>
        inf_le_left.trans (hs l (Finset.mem_insert_of_mem hl))).trans (Submodule.span_mono ?_)
      rintro v ⟨hv, hv'⟩
      refine ⟨hv.1, fun l hl => ?_⟩
      rcases Finset.mem_insert.1 hl with rfl | hl
      exacts [⟨a, ha, hv.2⟩, hv' l hl]
    · intro v hv
      rw [gE_single ha hv.2 (hs k (Finset.mem_insert_self _ _) hv.1)]
      exact zero_mem _

theorem comb {A A' : Module.End ℂ V} (hc : Commute A A') {a a' : ℂ} {v : V} (h : v ∈ A.maxGenEigenspace a)
    (h' : v ∈ A'.maxGenEigenspace a') (c d : ℂ) : v ∈ (c • A - d • A').maxGenEigenspace (c * a - d * a') := by
  obtain ⟨m, hm⟩ := mem_maxGenEigenspace_iff_exists_pow.1 h
  obtain ⟨m', hm'⟩ := mem_maxGenEigenspace_iff_exists_pow.1 h'
  set X : Module.End ℂ V := c • (A - a • 1) with hX
  set Y : Module.End ℂ V := -(d • (A' - a' • 1)) with hY
  have hXY : Commute X Y := by
    refine (Commute.smul_left ((Commute.smul_right ?_ _)) _).neg_right
    exact ((hc.sub_right ((Commute.one_right _).smul_right _)).sub_left
      (((Commute.one_left _).smul_left _)))
  have hXm : (X ^ m) v = 0 := by rw [hX, smul_pow, LinearMap.smul_apply, hm, smul_zero]
  have hYm : (Y ^ m') v = 0 := by
    rw [hY, ← neg_smul, smul_pow, LinearMap.smul_apply, hm', smul_zero]
  refine mem_maxGenEigenspace_iff_exists_pow.2 ⟨m + m', ?_⟩
  rw [show c • A - d • A' - (c * a - d * a') • (1 : Module.End ℂ V) = X + Y by
    rw [hX, hY, smul_sub, smul_sub, smul_smul, smul_smul, sub_smul]; abel,
    hXY.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← (Nat.cast_commute _ _).eq, Module.End.mul_apply]
  rcases le_or_gt m k with hmk | hmk
  · rw [(hXY.pow_pow k _).eq, Module.End.mul_apply, ← Nat.sub_add_cancel hmk, pow_add X, Module.End.mul_apply, hXm]
    simp
  · rw [Module.End.mul_apply, ← Nat.sub_add_cancel (show m' ≤ m + m' - k by omega), pow_add Y, Module.End.mul_apply, hYm]
    simp

section roots
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem esymm_close {s : Ql p} (hs : ‖s‖ ≤ 1) (M : Multiset (Ql p)) (h : ∀ x ∈ M, ‖x - s‖ < 1) :
    ∀ j, ‖M.esymm j - (M.card.choose j : Ql p) * s ^ j‖ < 1 := by
  induction M using Multiset.induction_on with
  | empty => intro j; rcases j with _ | j <;> simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons x M ih =>
    have ih := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have hM : ∀ y ∈ M, ‖y‖ ≤ 1 := fun y hy => by
      rw [← sub_add_cancel y s]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h y (Multiset.mem_cons_of_mem hy)).le hs)
    intro j
    rcases j with _ | j
    · simp [Multiset.esymm]
    · rw [ArtinGaloisProofs.DescendedFormCoefficients.esymm_cons, Multiset.card_cons, Nat.choose_succ_succ', Nat.cast_add]
      have e : M.esymm (j + 1) + x * M.esymm j - ((M.card.choose j : Ql p) + (M.card.choose (j + 1) : Ql p)) * s ^ (j + 1) =
          (M.esymm (j + 1) - (M.card.choose (j + 1) : Ql p) * s ^ (j + 1)) +
            ((x - s) * M.esymm j + s * (M.esymm j - (M.card.choose j : Ql p) * s ^ j)) := by ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (ih _) ?_)
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_) <;> rw [norm_mul]
      · exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ArtinGaloisProofs.DescendedFormCoefficients.esymm_norm M hM j))
          (h x (Multiset.mem_cons_self x M))
      · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs) (ih j)

theorem roots_of (ι : Ql p ≃+* ℂ) {m : ℕ} {s : Ql p} (hs : ‖s‖ ≤ 1) (E : ℕ → ℂ) (hE0 : E 0 = 1)
    (h : ∀ j ≤ m, ‖ι.symm (E j) - (m.choose j : Ql p) * s ^ j‖ < 1) :
    ∃ α : Fin m → ℂ, (∀ k, ‖ι.symm (α k) - s‖ < 1) ∧ ∀ j ≤ m, (Finset.univ.val.map α).esymm j = E j := by
  obtain ⟨α, hα⟩ := ArtinGaloisProofs.f42.exists_esymm m E
  have hα' : ∀ j ≤ m, (Finset.univ.val.map α).esymm j = E j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · simp [Multiset.esymm, hE0]
    · exact hα j hj' hj
  refine ⟨α, fun k => ?_, hα'⟩
  set M : Multiset (Ql p) := Finset.univ.val.map fun l => ι.symm (α l) with hM
  have hcard : M.card = m := by simp [hM]
  have hEs : ∀ j ≤ m, M.esymm j = ι.symm (E j) := fun j hj => by
    rw [← hα' j hj, hM, show (fun l => ι.symm (α l)) = ι.symm ∘ α from rfl, ← Multiset.map_map]
    exact (ArtinGaloisProofs.DescendedFormCoefficients.esymm_hom (ι.symm : ℂ →+* Ql p) _ j)
  set r : Ql p := ι.symm (α k) with hr
  let N : Multiset (Ql p) := Multiset.replicate m s
  have hN : ∀ j ≤ m, N.esymm j = (m.choose j : Ql p) * s ^ j := fun j _ => by
    rw [Multiset.esymm, Multiset.map_congr rfl (g := fun _ => s ^ j) fun t ht => by
      obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.1 ht
      rw [Multiset.eq_replicate.2 ⟨hc, fun b hb => Multiset.eq_of_mem_replicate (Multiset.mem_of_le hle hb)⟩,
        Multiset.prod_replicate]]
    simp [Multiset.map_const', Multiset.card_powersetCard, N]
  have h0 : (M.map fun t => r - t).prod = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨r, Multiset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩, sub_self r⟩)
  have key : (r - s) ^ m = ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (N.esymm j - M.esymm j) * r ^ (m - j) := by
    have e1 := congrArg (Polynomial.eval r) (Multiset.prod_X_sub_X_eq_sum_esymm M)
    have e2 := congrArg (Polynomial.eval r) (Multiset.prod_X_sub_X_eq_sum_esymm N)
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C,
      eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_one, hcard, N, Multiset.card_replicate,
      Multiset.map_replicate, Multiset.prod_replicate] at e1 e2
    rw [h0] at e1
    rw [e2, ← sub_zero (∑ j ∈ _, _), e1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hd : ∀ j ≤ m, ‖N.esymm j - M.esymm j‖ < 1 := fun j hj => by
    rw [hN j hj, hEs j hj, norm_sub_rev]; exact h j hj
  by_contra hk
  push Not at hk
  set R : ℝ := max ‖r‖ 1 with hR
  have hrR : ‖r - s‖ = R ∨ ‖r‖ ≤ 1 := by
    rcases le_or_gt ‖r‖ 1 with h1 | h1
    · exact Or.inr h1
    · left
      rw [hR, max_eq_left h1.le, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (fun e => by rw [norm_neg] at e; linarith [e]), norm_neg, max_eq_left (hs.trans h1.le)]
  have hge : R ≤ ‖r - s‖ := by
    rcases hrR with e | e
    · exact e.ge
    · rw [hR, max_eq_right e]; exact hk
  have hlt : ‖(r - s) ^ m‖ < R ^ m := by
    rw [key]
    obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.range (m + 1))
      (fun j => (-1) ^ j * (N.esymm j - M.esymm j) * r ^ (m - j))
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hj ⟨0, by simp⟩))
    refine lt_of_le_of_lt hle ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    calc ‖N.esymm j - M.esymm j‖ * ‖r‖ ^ (m - j) ≤ ‖N.esymm j - M.esymm j‖ * R ^ m :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans
            (pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _))) (norm_nonneg _)
      _ < R ^ m := mul_lt_of_lt_one_left (pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _) (hd j hj')
  rw [norm_pow] at hlt
  exact absurd (pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) hge m) (not_le.2 hlt)

end roots
end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
