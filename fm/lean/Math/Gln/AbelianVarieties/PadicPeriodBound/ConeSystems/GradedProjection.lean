import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LowHeightMembers
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemLemmas
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.BoundsOffSmallCodimension

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
variable {A : Arith} {dg : Degree A} {C : ℝ}
section
variable {ι κ P X : Type} [Fintype ι] [Fintype κ] [Fintype P] [Fintype X] {d : ι → ℕ} {ρ : ι → GG Name}
theorem gr_word (d : ι → ℕ) (ρ : ι → GG Name) {S : A.M.Sub ι} (h : A.Word S) : A.Word (grS (W := A.toLeveledPartitionPartyModel) d ρ S) :=
  word_iSup fun _ => Arith.word_act _ (graded_piece_word _ _ h)
omit [Fintype ι] [Fintype κ] in
theorem tri_self {d' : κ → ℕ} {t : Matrix κ ι ℚ} (h : ∀ a c, t a c ≠ 0 → d' a = d c) : Tri d' d t t := fun a c =>
  ⟨fun l => by_contra fun n => l.ne (h a c n), by split_ifs with e; exacts [rfl, by_contra fun n => e (h a c n)]⟩
theorem rationalDescent_graded (f : ∀ a a', d a = d a' → ρ a = ρ a') (S : A.M.Sub (ι × B ℚ)) :
    un0 (grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) (fun p => ρ p.1) S) = grS (W := A.toLeveledPartitionPartyModel) d ρ (un0 S) :=
  have k : ∀ a (c : ι × B ℚ), mx ℚ Prod.fst a c ≠ 0 → a = c.1 := fun _ _ n => by_contra fun e => n (if_neg e)
  ValLat.eq_of_le_of_val_le (graded_map_le (fun _ _ => f _ _) (tri_self fun a c n => congrArg d (k a c n)) fun a c n => congrArg ρ (k a c n))
    (le_of_eq (((length_gradedSubobject f).trans (length_rationalDescent_eq _)).trans ((length_rationalDescent_eq _).trans (length_gradedSubobject fun _ _ => f _ _)).symm))
theorem comp_mem_graded (f : ∀ a a', d a = d a' → ρ a = ρ a') (e : κ → ι) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : ∀ x ∈ S.1, x ∘ e ∈ S'.1) {x}
    (hx : x ∈ (grS (W := A.toLeveledPartitionPartyModel) d ρ S).1) : x ∘ e ∈ (grS (W := A.toLeveledPartitionPartyModel) (d ∘ e) (ρ ∘ e) S').1 :=
  have k : ∀ a c, sel ℚ e a c ≠ 0 → e a = c := fun _ _ n => by_contra fun q => n (if_neg (Ne.symm q))
  graded_mono₂ (S := S.map (sel ℚ e)) (fun _ hy => let ⟨y, m, q⟩ := Sub.mem_map_selection_iff.1 hy; q ▸ h y m)
    (graded_map_le (d' := d ∘ e) (ρ' := ρ ∘ e) f (tri_self fun a c n => congrArg d (k a c n)) (fun a c n => congrArg ρ (k a c n))
      (Sub.mem_map_selection_iff.2 ⟨x, hx, rfl⟩))
theorem gr_sum (f : ∀ a a', d a = d a' → ρ a = ρ a') (S : A.M.Sub (ι × X)) (Z : P → A.M.Sub ι) :
    grS (W := A.toLeveledPartitionPartyModel) (d ∘ Sum.elim Prod.fst Prod.fst) (ρ ∘ Sum.elim Prod.fst Prod.fst) (S.oplus (fam Z)) =
      (grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) (fun p => ρ p.1) S).oplus (fam fun p => grS (W := A.toLeveledPartitionPartyModel) d ρ (Z p)) := by
  refine ValLat.eq_of_le_of_val_le (L := A.M.Sub _) (fun x hx => ?_) (le_of_eq ?_)
  · have a := comp_mem_graded (S' := S) (fun _ _ => f _ _) Sum.inl (fun _ h => (Sub.mem_oplus.1 h).1) hx
    have c := fun p : P × Bool => comp_mem_graded (S' := Z p.1) (fun _ _ => f _ _) (fun a => Sum.inr (a, p))
      (fun _ h => Sub.mem_pi.1 (Sub.mem_oplus.1 h).2 p) hx
    exact Sub.mem_oplus.2 ⟨a, Sub.mem_pi.2 c⟩
  refine (length_oplus _ _).trans (Eq.trans (congrArg₂ (· + ·) (length_gradedSubobject fun _ _ => f _ _) ?_) ((length_gradedSubobject fun _ _ => f _ _).trans (length_oplus _ _)).symm)
  exact (length_pi₂ _).trans ((Finset.sum_congr rfl fun _ _ => length_gradedSubobject f).trans (length_pi₂ _).symm)
theorem euclidean_eq_proj_add_proj (E : ι → Prop) (x) : euc ι x = euc ι (pv E x) + euc ι (pv (¬E ·) x) := by
  simp only [euclideanForm_apply, ← Finset.sum_add_distrib, pv]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : E a <;> simp [h]
variable {L : Type} [Field L] [NumberField L]
omit [Fintype P] in
theorem embedding_mulVec_proj (σ : P → L →+* ℂ) (E : ι → Prop) (x) : embM σ ι *ᵥ pv (E ·.1) x = pv (E ·.1) (embM σ ι *ᵥ x) :=
  mulVec_coordProj (fun a b => by by_cases h : a.1 = b.1 <;> simp [embM, h]) x
theorem len_twist (hB : ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (ρ : ι → GG Name) (S : A.M.Sub ι) (Q : Form ι), A.Word S → Q.PosDef →
    (∀ a a', d a = d a' → ρ a = ρ a') → (∀ c x, Q x = Q (pv (d · = c) x) + Q (pv (d · ≠ c) x)) →
    |HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) d ρ S) Q - HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) d 1 S) Q| ≤ C * mu (card ι))
    (f : ∀ a a', d a = d a' → ρ a = ρ a') (σ : P → L →+* ℂ) {S : A.M.Sub (ι × B L)} {Z : P → A.M.Sub ι} (h : A.Word S)
    (h' : ∀ p, A.Word (Z p)) (r) :
    |((redL σ (grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) (fun p => ρ p.1) S)).add (.plain (fam fun p => grS (W := A.toLeveledPartitionPartyModel) d ρ (Z p)))).len dg r -
      ((redL σ (grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) 1 S)).add (.plain (fam fun p => grS (W := A.toLeveledPartitionPartyModel) d 1 (Z p)))).len dg r| ≤
      2 * C * mu (card (ι × B L) + card (ι × P × Bool)) := by
  have w : A.Word (S.oplus (fam Z) : A.M.Sub _) := Word.oplus h (Word.pi fun p => h' p.1)
  let I : Matrix (ι × P × Bool) (ι × P × Bool) ℝ := (Obj.plain (fam Z)).a
  have hI : ∀ v, I *ᵥ v = v := fun v => @one_mulVec _ _ _ _ (fun _ _ => propDecidable _) v
  have p₁ := (posDef_orthogonalSumForm (embeddingForm_posDef (L := L) (G := ι)) (euclideanForm_posDef (ι := ι × P × Bool))).smul two_pos
  have key := fun (c : ℝ) (c0 : 0 ≤ c) => hB (d ∘ Sum.elim Prod.fst Prod.fst) (ρ ∘ Sum.elim Prod.fst Prod.fst) _
    ((2 : ℝ) • orthogonalSumForm (EmbeddingNormSqForm L ι) (euc _) + c • normSqForm (fromCols (embM σ ι) I)) w (posDef_add p₁ fun _ => mul_nonneg c0 (euclideanForm_nonneg _))
    (fun _ _ => f _ _) fun n x => by
      have Fa : ∀ (E : ι → Prop), ((2 : ℝ) • orthogonalSumForm (EmbeddingNormSqForm L ι) (euc _) + c • normSqForm (fromCols (embM σ ι) I) : Form _)
          (pv (fun a => E (Sum.elim Prod.fst Prod.fst a)) x) = 2 * (euc _ (pv (E ·.1) (embM (fun σ : L →+* ℂ => σ) ι *ᵥ fun a => x (.inl a))) +
          euc _ (pv (E ·.1) fun a => x (.inr a))) + c * euc _ (pv (E ·.1) ((embM σ ι *ᵥ fun a => x (.inl a)) + fun a => x (.inr a))) := fun E => by
        rw [← embedding_mulVec_proj, show ∀ u v : ι × P × Bool → ℝ, pv (E ·.1) (u + v) = pv (E ·.1) u + pv (E ·.1) v from fun u v => funext fun a => by
          simp only [pv, Pi.add_apply]; split_ifs <;> simp, ← embedding_mulVec_proj]
        simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, orthogonalSumForm_apply, normSqForm_apply, fromCols_mulVec, hI, smul_eq_mul]
        rfl
      have t := Fa fun _ => True
      have e : ∀ {J : Type} (y : J → ℝ), pv (fun _ => True) y = y := fun y => funext fun _ => if_pos trivial
      rw [e, e, e, e, euclidean_eq_proj_add_proj (fun a => d a.1 = n), euclidean_eq_proj_add_proj (fun a => d a.1 = n) fun a => x (.inr a), euclidean_eq_proj_add_proj (fun a => d a.1 = n) (_ + _)] at t
      exact t.trans (Eq.trans (by ring) (congrArg₂ (· + ·) (Fa (d · = n)) (Fa (d · ≠ n))).symm)
  have a := key 0 le_rfl
  have c := key _ (Real.exp_pos (2 * r)).le
  have e := gr_sum (d := d) (ρ := 1) (fun _ _ _ => rfl) S Z
  rw [gr_sum f, card_sum] at a c
  erw [e] at a c
  rw [zero_smul, add_zero] at a
  have k : ∀ {x y u v m : ℝ}, |x - u| ≤ C * m → |y - v| ≤ C * m → |y - x - (v - u)| ≤ 2 * C * m := fun a c => by
    rw [abs_le] at *
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  exact k a c
theorem up_diag [DecidableEq ι] {t t₀ : Matrix ι ι ℂ} {h} (k : Tri d d t t₀) (u : Up 0 h t) : Up 0 h t₀ := Ga.rel_all fun v => by
  have s : ∀ y : ι → ℂ, MumfordTateTateForms.N.n2 y = ∑ c ∈ Finset.univ.image d, MumfordTateTateForms.N.n2 (pv (d · = c) y) := fun y => by
    simp only [MumfordTateTateForms.N.n2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_eq_single (d a) (fun c _ n => by simp [pv, n.symm]) (by simp)]; simp [pv]
  rw [one_mulVec, s, s v, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => le_trans (Finset.sum_le_sum fun a _ => ?_) ((Ga.all_rel u _).trans_eq (by rw [one_mulVec]))
  by_cases e : d a = c
  · refine le_of_eq (congrArg (‖·‖ ^ 2) ((if_pos e).trans (Finset.sum_congr rfl fun x _ => ?_)))
    subst e
    simp [(k a x).2, pv, eq_comm]
  · simp [pv, e]
theorem gr_prj (d : ι → ℕ) (S : A.M.Sub ι) {d' : ι → ℕ} (h : ∀ a a', d a = d a' → d' a = d' a') (i) :
    (grS (W := A.toLeveledPartitionPartyModel) d 1 S).map (diagonal fun a => if d' a = i then (1 : ℚ) else 0) ≤ grS (W := A.toLeveledPartitionPartyModel) d 1 S := by
  refine Sub.map_le_iff.2 (iSup_le fun a x hx => le_grS a ?_)
  have z := mem_vanishingSub.1 (Sub.le_def.1 ((rename_gradedPiece _).trans_le graded_piece_le_vanishing) hx)
  convert Submodule.smul_mem _ (if d' a = i then (1 : ℚ) else 0) hx using 1
  funext c
  by_cases e : d c = d a
  · simp [act_apply, diagonal_apply, ite_smul, h _ _ e]
  · simp [act_apply, diagonal_apply, ite_smul, z c e]
end

end GB
end PeriodBoundConeSystems
