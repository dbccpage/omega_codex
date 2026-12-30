import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.TwistLogarithm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.IdentityTheoremLine
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}

open Dn in
theorem dense (fixed : IsFixedField L.toSubgroup) (le : ∀ g ∈ L, toAbsoluteGalois p g ∈ F.k) (hT : IsLevel L T) {k a} (χ₁ : Z.Twist L) (n : ℤ) {X}
    (hX : X = {χ | F.InComp k τ T a χ ∧ ∀ g, ‖(χ g : Qp p) - χ₁ g‖ < 1}) {y} (h : Nice F.mix T X y)
    (z : ∀ χ ∈ X, ∀ l, IsAlgPt B T χ l → Dominant F τ n l → y χ = 0) : ∀ χ ∈ X, y χ = 0 := by
  classical
  intro χ hχ
  have ind := (hX.le hχ).1.induces
  obtain ⟨M, c, Mk, LM, cm, hM⟩ := (hX.le hχ).1.X2
  obtain ⟨c, rfl⟩ : ∃ n : ℤ, c = n := ⟨a τ + a (Qb.conj * τ), by
    have (g : GQ) : g ∈ F.embeddingsOver₂ g := by simp [Z.Flip.embeddingsOver₂]
    rw [← (hM τ ind).2, (hX.le hχ).1.X1 _ (this _) |>.1, (hX.le hχ).1.X1' _ (this _) |>.1, Int.cast_add]⟩
  let W (χ : Z.Twist L) (c : Qp p) := ∀ g, F.Induces g → (∀ h ∈ M, B.wt χ (g * h) = B.wt χ g) ∧ B.wt χ g + B.wt χ (Qb.conj * g) = c
  have alg := Dn.exists_alg B fixed hT (Mk.trans F.le_E) LM cm
  have move {χ η d} {γ : Z.Coords L (Fin d)} {u} (hχ : χ ∈ X) (w : W χ c) (H : IsTorus η γ u) (un : Z.UnrOut T η) (w' : W η 0)
      (z : ∀ g ∈ F.embeddingsOver₂ τ, B.wt η g = 0) (t) (ξ : P.Chars p (Fin d)) (e : ∀ i, P.padicLogarithm (P.coord ξ i + 1) = t * u i) :
      χ * ξ.comp γ ∈ X ∧ W (χ * ξ.comp γ) c := by
    obtain ⟨I, near⟩ := hX.le hχ
    replace e := wt_lin (B := B) (H.lg_eq e χ)
    have : W (χ * ξ.comp γ) c := fun g i => ⟨fun h m => by rw [e, e, (w g i).1 h m, (w' g i).1 h m], by
      rw [e, e]; linear_combination (w g i).2 + t * (w' g i).2⟩
    refine ⟨hX.ge ⟨⟨ind, fun w m g i => by simp [I.unr w m g i, H.unr un w m g i], fun g m => by simpa [e, z g m] using I.X1 g m,
      fun g m => ?_, M, c, Mk, LM, cm, this⟩, fun g => ?_⟩, this⟩
    · have := (w' _ (induces_of_inv_mul_mem ind (mem_embs_conj_mul_iff_conj_mul_mem.1 m))).2
      rw [z _ (mem_embs_conj_mul_iff_conj_mul_mem.1 m), Zeta.conj_conj, zero_add] at this
      simpa [e, this] using I.X1' g m
    · rw [← sub_add_sub_cancel _ (χ g : Qp p)]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (near g))
      rw [ContinuousMonoidHom.mul_apply, Units.val_mul, ← mul_sub_one, norm_mul, P.Log.norm_char, one_mul]
      exact near_one ξ _
  obtain ⟨S, fin, hS⟩ : ∃ S : Set (GQ ⧸ M.toSubgroup), S.Finite ∧ ∀ g, F.Induces g → ↑g ∉ S ∨ g ∈ F.embeddingsOver₂ τ →
      ∃ m : ℤ, B.wt χ g = m ∧ (g ∉ F.embeddingsOver₂ τ → n + |c| ≤ m) :=
    ⟨.univ, Set.finite_univ, fun g _ m => m.elim (absurd trivial) fun m => ⟨_, ((hX.le hχ).1.X1 g m).1, absurd m⟩⟩
  have embs {g g' : GQ} (e : (g : GQ ⧸ M.toSubgroup) = g') (m : g ∈ F.embeddingsOver₂ τ) : g' ∈ F.embeddingsOver₂ τ := by
    simpa [Z.Flip.embeddingsOver₂, mul_assoc] using F.k.mul_mem m (Mk (QuotientGroup.eq.1 e))
  induction S, fin using Set.Finite.induction_on generalizing χ with
  | empty =>
    have (q : GQ ⧸ M.toSubgroup) : ∃ m : ℤ, ∀ g : GQ, q = g → (F.Induces g → B.wt χ g = m) ∧ (g ∉ F.embeddingsOver₂ τ → n + |c| ≤ m) := by
      obtain ⟨x, rfl, i⟩ | i := em (∃ g : GQ, q = g ∧ F.Induces g)
      · exact (hS x i (.inl id)).imp fun m h g e => ⟨fun _ => by simpa [h.1] using (hM x i).1 _ (QuotientGroup.eq.1 e), h.2 ∘ mt (embs e)⟩
      · exact ⟨_, fun g e => ⟨fun j => absurd ⟨g, e, j⟩ i, fun _ => le_rfl⟩⟩
    choose f hf using this
    obtain ⟨η, l, un, wt, hl, pt⟩ := alg f c
    obtain ⟨η, rfl⟩ : ∃ θ, χ * θ = η := ⟨_, mul_div_cancel χ η⟩
    replace un : Z.UnrOut T η := fun w m g i => by simpa [(hX.le hχ).1.unr w m g i] using un w m g i
    have w0 (g) (i : F.Induces g) : B.wt η g = 0 ∧ B.wt η (Qb.conj * g) = 0 := by
      simpa [wt_lin (ψ := χ * η) (χ := χ) (η := η) (t := 1) (by simp [twistLog_mul]), hl g (mem_E i), eq_sub_of_add_eq' (hM g i).2,
        (hf _ g rfl).1 i] using And.intro (wt g) (wt (Qb.conj * g))
    obtain ⟨d, γ, u, H⟩ := exists_torus η
    obtain ⟨s, bd, hs⟩ := h.bdd χ hχ _ γ (H.unr_mix fixed un w0)
    obtain ⟨ξ₀, h₀⟩ := P.exists_char_padicLog_eq_sum u
    suffices s = 0 by simpa [this, show ContinuousMonoidHom.comp (1 : P.Chars p _) γ = 1 from rfl] using hs 1
    refine P.P1_1b bd ξ₀ fun ξ fin => ?_
    have e (i) : P.padicLogarithm (P.coord (ξ₀ * ξ) i + 1) = 1 * u i := by
      have (x : Multiplicative _) := (P.padicLogarithm_eq_zero_iff (P.Log.norm_char ξ x)).2
        (MonoidHom.isOfFinOrder ⟨⟨fun ξ : P.Chars p _ => (ξ x : Qp p), rfl⟩, fun _ _ => rfl⟩ fin)
      rw [P.coord, sub_add_cancel, ContinuousMonoidHom.mul_apply, Units.val_mul, P.padicLogarithm_mul₂ (P.Log.norm_char _ _) (P.Log.norm_char _ _), this, h₀,
        Fintype.sum_eq_single i] <;> simp +contextual
    have mem := (move hχ hM H un (fun g i => ⟨fun h m => by rw [(w0 g i).1, (w0 _ (induces_of_inv_mul_mem i (by simpa using Mk m))).1],
      by simp [w0 g i]⟩) (fun g m => (w0 g (induces_of_inv_mul_mem ind m)).1) _ _ e).1
    refine (hs _).symm.trans (z _ mem l (pt _ (hX.le mem).1.unr fun g => by rw [H.lg_eq e, twistLog_mul, one_mul]) fun g m => ⟨fun e => ?_, fun e => ?_⟩)
    · linarith [(hl g e).1, (hf _ g rfl).2 (m ∘ .inl), abs_nonneg c]
    · have := (hl _ ((Zeta.conj_mem_E B g).2 e)).2
      rw [Zeta.conj_conj] at this
      linarith [(hf _ (Qb.conj * g) rfl).2 (m ∘ .inr ∘ mem_embs_conj_mul_iff_conj_mul_mem.2), le_abs_self c]
  | @insert q S _ _ ih =>
    obtain i | ⟨x, rfl, i, nx⟩ := em' (∃ g : GQ, ↑g = q ∧ F.Induces g ∧ g ∉ F.embeddingsOver₂ τ)
    · exact ih χ hχ hM fun g j m => hS g j (or_iff_not_imp_right.2 fun k o => o.elim (fun e => i ⟨g, e, j, k⟩) (m.resolve_right k))
    obtain ⟨η, l, un, wt, hl, -⟩ := alg (fun q => if q = x then 1 else 0) 0
    obtain ⟨d, γ, u, H⟩ := exists_torus η
    have mv := move hχ hM H un (fun g i => ⟨fun h m => by
        rw [wt, wt, (hl g (mem_E i)).1, (hl _ (mul_mem (mem_E i) (F.le_E (Mk m)))).1, QuotientGroup.mk_mul_of_mem (s := M.toSubgroup) g m],
        by simp [wt, hl g (mem_E i)]⟩)
      fun g m => by rw [wt, (hl g (mem_E (induces_of_inv_mul_mem ind m))).1, if_neg fun e => nx (embs e m), Int.cast_zero]
    refine (congrArg y (mul_one χ)).symm.trans (P.Line.eq_zero (h.hol χ hχ _ γ (H.unr un)) u
      (t := fun j => ((n + |c| + j : ℤ) : Qp p) - B.wt χ x) (fun _ _ => by simp)
      (fun _ => norm_sub_le_of_le (IsUltrametricDist.norm_intCast_le_one _ _) le_rfl) (fun t ξ e => (mv t ξ e).1)
      fun j ξ e => ih _ (mv _ ξ e).1 (mv _ ξ e).2 fun g ig m => ?_)
    rw [wt_lin (H.lg_eq e χ), wt, (hl g (mem_E ig)).1]
    split_ifs with e
    · exact ⟨n + |c| + j, by rw [← (hM g ig).1 _ (QuotientGroup.eq.1 e)]; simp, by simp⟩
    · simpa using hS g ig (m.imp_left (not_or_intro e))

end ArtinSoluble.C.Mix.HolomorphicIdentity
