import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.WhittakerEigenvalues
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {V : P ka K} {j : ℤ} {c h h' : GL (Fin k) K}

theorem fp_eq_prod_of_residue_rank (M : Matrix (Fin k) (Fin k) V.1) (hM : M.map V.1.subtype = c.val)
    (hd : ∀ t, B.IsUnif V t → V.1.valuation c.val.det = V.1.valuation t ^ j) :
    (fp V j c : Om) = ∏ i ∈ Finset.Ico 1 (k - (M.map (IsLocalRing.residue V.1)).rank), (1 - (Nat.card ka : Om) ^ (V.deg * i)) := by
  have h : ∃ M : Matrix (Fin k) (Fin k) V.1, M.map V.1.subtype = c.val ∧ ∀ t, B.IsUnif V t → V.1.valuation c.val.det = V.1.valuation t ^ j := ⟨M, hM, hd⟩
  have : h.choose = M := Matrix.map_injective Subtype.val_injective (h.choose_spec.1.trans hM.symm)
  rw [fp, dif_pos h, this]

theorem exists_integral_matrix_of_fp_ne_zero (h : (fp V j c : Om) ≠ 0) : ∃ M : Matrix (Fin k) (Fin k) V.1, M.map V.1.subtype = c.val ∧
    ∀ t, B.IsUnif V t → V.1.valuation c.val.det = V.1.valuation t ^ j := by
  by_contra e; exact h (dif_neg e)

theorem doubleCoset_invariant_of_ne_zero (hh : h ∈ Kx k V) (hh' : h' ∈ Kx k V) (H : (fp V j c : Om) ≠ 0) : (fp V j (h * c * h') : Om) = fp V j c := by
  obtain ⟨M, hM, hd⟩ := exists_integral_matrix_of_fp_ne_zero H
  have d1 := valuation_det_eq_one_of_mem_Kg hh
  have d2 := valuation_det_eq_one_of_mem_Kg hh'
  obtain ⟨u, rfl⟩ := hh
  obtain ⟨u', rfl⟩ := hh'
  have hu : ∀ u : GL (Fin k) V.1, IsUnit (u.val.map (IsLocalRing.residue V.1)).det := fun u =>
    (Matrix.isUnit_iff_isUnit_det _).1 (u.isUnit.map (IsLocalRing.residue V.1).mapMatrix)
  rw [fp_eq_prod_of_residue_rank M hM hd, fp_eq_prod_of_residue_rank (u.val * M * u'.val), Matrix.map_mul, Matrix.map_mul,
    rank_mul_eq_left_of_isUnit_det _ _ (hu _), rank_mul_eq_right_of_isUnit_det _ _ (hu _)]
  · rw [Matrix.map_mul, Matrix.map_mul, hM]; rfl
  · intro t ht
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul, d1, d2, hd t ht, one_mul, mul_one]

theorem doubleCoset_invariant (hh : h ∈ Kx k V) (hh' : h' ∈ Kx k V) : (fp V j (h * c * h') : Om) = fp V j c := by
  by_cases H : (fp V j c : Om) = 0
  · by_contra e
    have := doubleCoset_invariant_of_ne_zero (inv_mem hh) (inv_mem hh') (fun e' => e (e'.trans H.symm))
    exact e (this.symm.trans (by congr 1; group))
  · exact doubleCoset_invariant_of_ne_zero hh hh' H

theorem fj_biinvariant (hh : h ∈ Kx k V) (hh' : h' ∈ Kx k V) : (fj V j (h * c * h') : Om) = fj V j c := by
  unfold fj
  rw [doubleCoset_invariant hh hh', _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc, doubleCoset_invariant (inv_mem hh') (inv_mem hh)]

theorem fj_neg_inv (hj : j ≠ 0) : (fj V (-j) c⁻¹ : Om) = fj V j c := by
  unfold fj
  rw [neg_neg, inv_inv]
  split_ifs <;> first | rfl | omega

theorem isDeg_mulSingle_of_fj_ne_zero (h : (fj V j c : Om) ≠ 0) : IsDeg (Pi.mulSingle V c : Fam ka K k) (V.deg * j) := by
  have key : ∀ j (c : GL (Fin k) K), (fp V j c : Om) ≠ 0 → IsDeg (Pi.mulSingle V c : Fam ka K k) (V.deg * j) := fun j c h => by
    obtain ⟨-, -, hd⟩ := exists_integral_matrix_of_fp_ne_zero h
    refine ⟨Finsupp.single V j, ?_, fun W t ht => ?_⟩
    · unfold B.HDiv.deg; rw [Finsupp.sum_single_index (by simp), mul_comm]
    · by_cases e : W = V
      · subst e; simpa using hd t ht
      · simp [e]
  unfold fj at h
  split_ifs at h
  · exact key _ _ h
  · simpa [Pi.mulSingle_inv] using deg_inv (key _ _ h)

theorem hk_congr_on_fj_support {φ φ' : Fam ka K k → Om} {g g' : Fam ka K k}
    (h : ∀ c, (fj V j c : Om) ≠ 0 → φ (g * Pi.mulSingle V c) = φ' (g' * Pi.mulSingle V c)) : hk V j φ g = hk V j φ' g' :=
  finsum_congr fun c => by
    by_cases e : (fj V j c.out : Om) = 0
    · simp [e]
    · rw [h _ e]

theorem hk_sum_mul {I : Type} [Fintype I] (hf : {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite) (a : I → Om) (f : I → Fam ka K k → Om) (g) :
    hk V j (fun g => ∑ i, a i * f i g) g = ∑ i, a i * hk V j (f i) g := by
  simp only [hk, Finset.mul_sum, mul_finsum, mul_left_comm]
  exact finsum_sum_comm _ _ fun i _ => hf.subset fun c hc e => hc (by simp [e])

theorem rl_of_fintype_index {k' : ℕ} {sq : Om} {N : B.HDiv ka K} {Q : (Fam ka K k → Om) → Prop} (M : Type) [Finite M] (A : M → Sat ka K Om)
    (h1 : ∀ i, ∃ j < k', Cusp j sq (Pl' N.support) (A i))
    (h2 : ∀ (I : Type) [Fintype I] (la : I → Om) (a : I → P ka K × ℤ) (n : ℤ) (φ : Fam ka K k → Om), n ≠ 0 → (∀ i, N (a i).1 = 0 ∧ (a i).1.deg * (a i).2 = n) →
      (∀ i', ∑ i, la i * ev 1 sq (A i') (a i) = 0) → Inv N φ → Q (∑ i, la i • hk (a i).1 (a i).2 φ)) : LegRelationOfDegree k k' sq N Q := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  exact ⟨m, A ∘ e.symm, fun i => h1 _, fun I _ la a n φ b c d => h2 I la a n φ b c fun i => by simpa using d (e i)⟩

theorem hk_eq_ev_mul_of_eigAt {gen K0 om ψ} (hE : TwoPlaceOperatorRelation) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {N : B.HDiv ka K} (hV : N V = 0) {φ : Fam ka K k → Om}
    (hφ : ∀ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → φ (g * h) = φ g) {sq : Om} {A : Sat ka K Om} (hs : sq ^ 2 = Nat.card ka) (hj : j ≠ 0)
    (hA : EigAt sq φ V (A V)) {g} (hg : IsAdelicFamily g) : hk V j φ g = ev k sq A (V, j) * φ g := by
  have := (hE ka K Om gen K0 om ψ k F V V j j (fun g => if IsAdelicFamily g then φ g else 0) fun g h h1 h2 => ?_).2.2 sq A g hs hj
    ⟨hA.1, fun n t ht g hg => by simpa only [if_pos hg, ad_mul_iff (ad_single _ _)] using hA.2 n t ht g hg⟩ hg
  · rw [if_pos hg] at this
    rw [← this]
    exact hk_congr_on_fj_support fun c _ => (if_pos (ad_mul hg (ad_single _ _))).symm
  · simp only [ad_mul_iff (ad_K (KN_zero_iff_forall_mem_Kx.1 h2))]
    split_ifs with e
    · refine hφ g h e fun W => ?_
      by_cases e' : W = V
      · subst e'; rw [hV]; exact h2 W
      · rw [h1 W e' e']; exact cong_one _ _
    · rfl

theorem finite_cosets_fj_ne_zero {gen K0 om ψ} (hE : TwoPlaceOperatorRelation) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (k : ℕ) (V : P ka K) (j : ℤ) :
    {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite :=
  (hE ka K Om gen K0 om ψ k F V V j j 0 fun _ _ _ _ => rfl).1
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
