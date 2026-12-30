import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestHypotheses
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.RankOneKoszul
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.MetaplecticCaps
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ChainFunctors
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.InductionInStages
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M q : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)}

theorem cong_mono {N a b : ℕ} (h : b ∣ a) : cong a K N ≤ cong b K N := by
  refine Subgroup.map_mono fun g hg => ?_
  have le : Ideal.span {((a : ℕ) : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)} ≤ Ideal.span {((b : ℕ) : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)} :=
    Ideal.span_singleton_le_span_singleton.2 (Nat.cast_dvd_cast h)
  rw [MonoidHom.mem_ker] at hg ⊢
  refine Units.ext (Matrix.ext fun i j => ?_)
  have e := congrArg (fun u : GL (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ⧸ Ideal.span {((a : ℕ) : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)}) => Ideal.Quotient.factor le (u.val i j)) hg
  simpa [Matrix.one_apply, apply_ite (Ideal.Quotient.factor le)] using e

theorem compl_mem_fine (a : GA K n) : part Sᶜ a ∈ 𝔫.fine X S := by
  refine ⟨1, ⟨?_, 1, ?_⟩, ?_⟩
  · simp [cut]
  · funext i; simp [cut]
  · rw [part_part, Set.inter_compl_self, Lc.part_empty]; exact Face.InductionInStages₄.blk_one

abbrev succBlk (B : Blk n M K) : Blk (n + 1) M K := ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩

theorem levi_eq (m : GA K n × GA K 1) : levi m = ArtinAllFields.EF.Op.levi m :=
  Units.ext rfl

theorem tri_of_fine (hq : q ∣ 𝔫.Q) {x : GA K n} (hx : x ∈ 𝔫.fine X S) :
    ∃ g t, (succBlk B).IsTri X (levi (part S x, 1)) g t ∧ g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q := by
  obtain ⟨a, ⟨ha, t', ht'⟩, hT⟩ := hx
  obtain ⟨k, hk⟩ := hq
  let T : Fin n → Set (Pl K) := fun i => {v | v ∈ S ∧ ¬ B.Has v i}
  let t₀ : Fin n → (Af K)ˣ := fun i => part (T i) (a.2 i)
  have ht₀ (i) : t₀ i = t' i ^ 𝔫.Q := congrFun ht' i
  have ha' : a.1 ∈ 𝔫.𝕂 := by simpa [cut, hT.at_] using ha
  have key (i : Fin n) : (X.nat (diag t₀)).val i i = (part (T i) (X.nat (diag a.2))).val i i := by
    have e : (X.nat (diag t₀)).val i i = (X.nat (diag fun k => part (T i) (a.2 k))).val i i := by
      simp only [Lc.nat_diag, Lc.val_diag, Matrix.diagonal_apply_eq, t₀]
    rw [e, ← Lc.part_diag, X.nat_part]
  have h₀ : B.IsTri X (part S x) a.1 t₀ := by
    refine ⟨hT.at_, hT.block, fun v i h => ?_, fun v i j l nh => ?_⟩
    · rw [Lc.ev_part, if_neg (fun m => m.2 h)]
    · by_cases hij : i = j
      · subst hij
        have nh' : ¬ B.Has v i := fun h => nh ⟨h, h⟩
        rw [key, Face.InductionInStages₄.ev_entry (S := T i)]
        by_cases hv : v ∈ S
        · rw [if_pos (show v ∈ T i from ⟨hv, nh'⟩)]; exact hT.tri v i i l nh
        · rw [if_neg (fun m : v ∈ T i => hv m.1), if_pos rfl, Face.InductionInStages₄.ev_entry (S := S), if_neg hv, if_pos rfl]
      · rw [hT.tri v i j l nh]
        simp only [Lc.nat_diag, Lc.val_diag, Matrix.diagonal_apply_ne _ hij]
  refine ⟨a.1, Fin.append t₀ 1, ?_, 𝔫.le.trans (cong_mono (mul_dvd_mul_left p (pow_dvd_pow_of_dvd ⟨k, hk⟩ 2))) ha',
    Fin.append (fun i => t' i ^ k) 1, ?_⟩
  · rw [Face.InductionInStages₄.blk_iff]
    refine ⟨hT.at_, fun v m i j => ?_, ?_⟩
    · have e (i : Fin M) : (succBlk B).idx v i = Fin.castAdd 1 (B.idx v i) := Fin.ext rfl
      rw [e, e, levi_eq, Face.InductionInStages₄.levi_val]
      simpa using hT.block v m i j
    · have e : levi (part S x, (1 : GL (Fin 1) (Af K))) = Face.rad true 0 * levi (part S x, 1) := by
        rw [show Face.rad true (0 : Fin n × Fin 1 → Af K) = 1 from Units.ext (Face.radMat_zero _), one_mul]
      have hs := (Face.InductionInStages₄.shape_append (X := X) (w := 0) (m := (part S x, (1 : GL (Fin 1) (Af K)))) (t := t₀) (t' := 1)
        (H := fun v i => (succBlk B).Has v ↑i)).2 ⟨((Face.InductionInStages₄.blk_iff (B := B)).1 h₀).2.2, fun v => ⟨fun i _ => by simp, fun i j _ _ => by simp⟩⟩
      exact (congrArg (fun g => Face.InductionInStages₄.Shape X (fun v i => (succBlk B).Has v ↑i) g (Fin.append t₀ 1)) e).mpr hs
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Pi.pow_apply, Fin.append_left, ht₀, hk, pow_mul, ← pow_mul (t' i) k q, mul_comm k q]
    · simp

end ArtinAllFieldsProofs.StageKoszulMapReduction
