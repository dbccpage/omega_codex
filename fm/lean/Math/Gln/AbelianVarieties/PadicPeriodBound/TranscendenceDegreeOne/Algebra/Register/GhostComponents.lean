import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.IntegralRowChange
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open U
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {ι : ExponentialSizeIndexSets c.b} {σ : Type} [Fintype σ]
variable {v : Win c.F} {r : ℕ} {e : c.Fm σ} {f : ℕ → σ → NameSampleSpace → ℤ} {κ : c.Kit}
theorem IsReadAsWeightedJetSum.emb {σ' : Type} [Fintype σ'] {V : IntegerVariableFamily ι σ} {y ϱ} {a : ∀ (P : Win c.F) j, JetWeights₂ σ (P j).p.1 1} (g : σ' ↪ σ) (h : IsReadAsWeightedJetSum y (fun P j u => a P j (g u.1, u.2)) fun j s α => V j s (g α))
    (w : ∀ P j, U.Wt ϱ (a P j)) (z : ∀ P j u, u.1 ∉ Set.range g → a P j u = 0) (e : ∀ᶠ P in c.mostP, Hh (pp P) 1 c.lg V) : IsReadAsWeightedJetSum y a V :=
  Rd.congr h ((e.and scP).mono fun P s => ⟨tight_intJetSum s.2 (w P) V, (limit_intJetSum_restrict_embedding s.2 (w P) _ g (z P) s.1).symm⟩)
theorem IsReadAsWeightedJetSum.box {V : IntegerVariableFamily ι σ} {y y' a a'} (h : IsReadAsWeightedJetSum y a V) (h' : IsReadAsWeightedJetSum y' a' V) : IsReadAsWeightedJetSum (y ⊞₂ y') (fun P j => a P j + a' P j) V := by
  have := Rd.box h h'
  simp only [← intJetSum_add] at this
  exact this
theorem Kit.Run.all (hv : κ.Run v) (h : c.Sm' e f) (i : Ind (c := c) (pp v) e) {o d : σ → ℕ} (l : ∀ α, o α + d α ≤ 2 * k) {X}
    (z : IsReadAsWeightedJetSum X (fun P j u => c.rw' (o u.1) (d u.1) P j ((), u.2)) (FormVector v e f)) : c.red v X = pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v d) (FormVector v e f) := by
  have n := eventually_most_primes_of_small_fst hv.1 h
  obtain ⟨_, q⟩ := hat_q hv.1 h.1 i fr_empty
  have q := q.hh
  have s := hv.1.scale_at_large_prime
  choose 𝓘 b using h.bdd hv.1.node_le
  have : ∀ α r, ∃ y, r < 2 * k → At r (fun j s => FormVector v e f j s α) y := fun α r => by
    by_cases p : r < 2 * k
    · exact (κ.ex p (has_row n α) (b α)).imp fun _ a _ => a.2
    · exact ⟨0, fun a => absurd a p⟩
  choose y a using this
  have a := fun α => IsReadAsWeightedJetSum.bS (d α) (y := fun r => y α (o α + r)) fun r p => at_iff.1 (a α (o α + r) (by have := l α; omega))
  obtain ⟨R, a⟩ : ∃ R : σ → c.K.S.X (WindowMonomialIndex v), ∀ α, IsReadAsWeightedJetSum (R α) (c.rw' (o α) (d α)) fun j s _ => FormVector v e f j s α := ⟨_, a⟩
  have z' := IsReadAsWeightedJetSum.isReadAsWeightedJetSum_finset_box Finset.univ fun α => (a α).on (rw_le _ _) n
  simp only [sum_onRow] at z'
  have eX := Rd.uniq z z'
  have g := fun α => hv.one (l α) (has_row n α) (b α) (q.sub (e := fun _ => α) fun _ _ _ => rfl) (a α)
  have w : ∀ j, U.Wt 1 (c.qw v d j) := fun _ => sum_jetCoeff_le_one _
  have n₁ : nrm (c.red v X) ^ 2 = ∑ α, nrm (R α) ^ 2 := by
    obtain ⟨P, s, n, e₀, e₁⟩ := (scP.and (n.and (z.red.and (eventually_all.2 fun α => (a α).red)))).exists
    have w : ∀ j, U.Wt (2 * k : ℕ) fun u : σ × _ => c.rw' (o u.1) (d u.1) P j ((), u.2) := fun j α p => (rw_le _ _ P j () p).trans (by
      rw [Finset.card_range, nsmul_one]; exact Nat.cast_le.2 (le_of_add_le_right (l α)))
    rw [(redS v).2.1, ← (redS P).2.1, e₀, ← coneInner_self, gram_inner_limitJetSum_eq_sum s _ w w n]
    exact Finset.sum_congr rfl fun α _ => by rw [← (redS P).2.1, e₁, ← coneInner_self]
  have n₂ : nrm (pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v d) (FormVector v e f)) ^ 2 = ∑ α, nrm (R α) ^ 2 := by
    rw [← coneInner_self, gram_inner_limitJetSum_eq_sum s _ w w q]
    exact Finset.sum_congr rfl fun α _ => by rw [← (redS v).2.1, g, ← coneInner_self]; rfl
  refine eq_of_norm_sq_add_le_two_mul_inner ?_
  rw [n₁, n₂, ← two_mul]
  refine mul_le_mul_of_nonneg_left (le_of_le_of_eq (le_trans (Finset.sum_le_sum fun α _ => ?_) (JetTheory.inner_finsetBoxSum _ _ _))
    (congrArg _ (limit_intJetSum_eq_finsetBoxSum s w _ q).symm)) zero_le_two
  refine le_of_le_of_eq (le_trans ?_ ((redS v).ip X (R α))) (congrArg _ (g α))
  rw [coneInner_comm, eX, ← coneInner_self]
  exact (Finset.single_le_sum (f := fun γ => ip (R α) (R γ)) (fun γ _ => (a α).nn (a γ)) (Finset.mem_univ α)).trans (JetTheory.inner_finsetBoxSum _ _ _)
abbrev jg (v : Win c.F) : c.K.S.X (WindowMonomialIndex v) → c.K.S.X (WindowMonomialIndex v) := c.K.S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => jet v j _ * gamM v j _
theorem jet_int (R : ℕ → Type) [∀ j, CommRing (R j)] : (fun j => jet v j (R j)) = fun j => (jet v j ℤ).map (↑) := funext fun j => (jet_map v j (Int.castRingHom (R j))).symm
theorem ghostMap_iso (ha : Alg v) : Iso (jg v) := c.K.S.op_iso _ (ha.jetK.mul (.unit ha.gam))
theorem ghostMap_reduction (ha : Alg v) (y) : c.red v (jg v y) = (c.pl v).S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => jet v j _) (c.red v (c.K.S.op (κ := WindowMonomialIndex v) (fun j => gamM v j _) y)) := by
  rw [jg, c.K.S.op_mul _ _ ha.jetK (.unit ha.gam), jet_int c.F.L, jet_int fun j => (v j).k]
  exact (int_op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) _ v (jet_int (v := v) (fun j => (v j).k) ▸ ha.jetq)).2 _
theorem jet_nz (ha : Alg v) (d) : (c.pl v).S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => jet v j _) (nz v d e f) = pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v d) (FormVector v e f) := by
  refine ((inv_eq _ (op_bij _ ha.jetq)).1 rfl).symm.trans ?_
  simp only [zq, jetSum_eq_of_coefficients]
theorem ghostMap_honestAtom_reading (hv : c.WindowInRange v) (h : c.Sm' e f) (a : AffS v r e f) : IsReadAsWeightedJetSum (jg v (hon v r e f)) (fun P j => alR σ (c.bw (2 * k - 1 - r) P j)) (FormVector v e f) := by
  obtain ⟨y, a, z⟩ := a.jet
  have := IsReadAsWeightedJetSum.isReadAsWeightedJetSum_finset_box Finset.univ fun α => IsReadAsWeightedJetSum.on (V := FormVector v e f) (at_iff.1 (a α)) (starWeight_le_one _) (eventually_most_primes_of_small_fst hv h)
  simp only [sum_onRow] at this
  rw [jg, z]
  exact this
theorem sum_rev {M : Type} [AddCommMonoid M] (F : ℕ → M) {i d w : ℕ} (l : i + d ≤ w) :
    ∑ r ∈ Finset.range d, F (w - 1 - (i + r)) = ∑ r ∈ Finset.range d, F (w - i - d + r) :=
  (Finset.sum_congr rfl fun r p => congrArg F (by have := Finset.mem_range.1 p; omega)).trans (Finset.sum_range_reflect (fun r => F (w - i - d + r)) d)
theorem sum_act {M : Type} [AddCommMonoid M] (F : ℕ → M) {i d w : ℕ} (l : i + d ≤ w) :
    ∑ r ∈ Finset.range w, (if i ≤ r ∧ r < i + d then F r else 0) = ∑ r ∈ Finset.range d, F (i + r) := by
  rw [← Finset.sum_filter, show (Finset.range w).filter (fun r => i ≤ r ∧ r < i + d) = Finset.Ico i (i + d) from Finset.ext fun r => by
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
theorem ghS (hv : κ.Run v) (ha : Alg v) (a : c.AllK fun v _ _ r e f => AffS v r e f) (h : c.Sm' e f) (i : Ind (c := c) (pp v) e) : GhS v e f where
  run o d l := by
    refine (op_bij _ ha.jetq).1 ((ghostMap_reduction ha _).symm.trans (Eq.trans (hv.all h i (o := fun _ => 2 * k - o - d) (fun _ => by omega) ?_) (jet_nz ha _).symm))
    rw [Rc.run, (ghostMap_iso ha).boxSum]
    convert IsReadAsWeightedJetSum.bS d fun r p => ghostMap_honestAtom_reading hv.1 h (a v hv.1 σ (o + r) (by first | omega | (have := c.lam_ge; omega)) e f h) using 4 with P j u
    rw [rw', ← sum_rev (c.bw · P j) l, Finset.sum_apply, Finset.sum_apply]
  wd o d l := by
    refine (op_bij _ ha.jetq).1 ((ghostMap_reduction ha _).symm.trans (Eq.trans (hv.all h i (o := fun α => 2 * k - o α - d α) (fun α => by have := l α; omega) ?_) (jet_nz ha _).symm))
    rw [Rc.wd, (ghostMap_iso ha).boxSum]
    have := IsReadAsWeightedJetSum.bS (2 * k) fun r p => IsReadAsWeightedJetSum.emb (V := FormVector v e f) (ϱ := 1)
      (a := fun P j u => if o u.1 ≤ r ∧ r < o u.1 + d u.1 then c.bw (2 * k - 1 - r) P j ((), u.2) else 0) (.subtype fun α => o α ≤ r ∧ r < o α + d α)
      (y := jg v (hon v r (σ := {α // o α ≤ r ∧ r < o α + d α}) (fun j α => e j α.1) fun j α => f j α.1))
      (by
        have s := h.comp (Subtype.val_injective (p := fun α => o α ≤ r ∧ r < o α + d α))
        convert ghostMap_honestAtom_reading hv.1 s (a v hv.1 _ r p _ _ s) using 4 with P j u
        · exact if_pos u.1.2
        all_goals rfl)
      (fun P j α u => le_trans (Finset.sum_le_sum fun _ _ => by dsimp only; split_ifs; exacts [le_rfl, zero_le]) (starWeight_le_one (2 * k - 1 - r) P j () u))
      (fun P j u n => if_neg fun z => n ⟨⟨_, z⟩, rfl⟩) (eventually_most_primes_of_small_fst hv.1 h)
    convert this using 4 with P j u
    rw [rw', ← sum_rev (c.bw · P j) (l u.1), Finset.sum_apply, Finset.sum_apply, sum_act (fun r => c.bw (2 * k - 1 - r) P j ((), u.2)) (l u.1)]
abbrev tw' (c : Rc A 𝕂 k ℛ 𝒞) (R : σ → ℕ → Prop) (P : Win c.F) (j : ℕ) : JetWeights₂ (σ × Fin (2 * k)) (P j).p.1 1 :=
  fun u => if R u.1.1 u.1.2 then c.bw (2 * k - 1 - u.1.2) P j ((), u.2) else 0
theorem tw_le (R : σ → ℕ → Prop) (P j) : U.Wt 1 (c.tw' R P j) := fun α u =>
  le_trans (Finset.sum_le_sum fun _ _ => by dsimp only [tw']; split_ifs; exacts [le_rfl, zero_le]) (starWeight_le_one (2 * k - 1 - α.2) P j () u)
variable (κ) (hv : c.WindowInRange v) (ha : Alg v) (h : c.Sm' e f)
include κ hv ha h
theorem honestAtom_reading_turn (l : r < 2 * k) : IsReadAsWeightedJetSum (ev v c.K (hon v r e f)) (c.tw' fun _ r' => r' = r) (AllTurnsVector v e f) :=
  .emb ⟨fun α => (α, ⟨r, l⟩), fun _ _ e => congrArg Prod.fst e⟩ (by
    convert honestAtom_reading hv ha κ l h using 4 with P j u
    · exact if_pos rfl
    all_goals rfl) (tw_le _) (fun _ _ u n => if_neg fun z => n ⟨u.1.1, Prod.ext rfl (Fin.ext z.symm)⟩) (eventually_most_primes_of_small_snd hv h)
theorem run_reading_turns {o d} (l : o + d ≤ 2 * k) : IsReadAsWeightedJetSum (ev v c.K (run v o d e f)) (c.tw' fun _ r => o ≤ r ∧ r < o + d) (AllTurnsVector v e f) := by
  rw [run, (ev_iso ha).boxSum]
  convert IsReadAsWeightedJetSum.bS d fun r p => honestAtom_reading_turn κ hv ha h (r := o + r) (by first | omega | (have := c.lam_ge; omega)) using 3 with P j
  funext u
  rw [Finset.sum_apply, ← sum_act (fun r => c.tw' (fun _ r' => r' = r) P j u) l, Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 u.1.2.2) fun r _ n => by
    simp only [tw', if_neg n.symm, ite_self]]
  simp only [tw', if_true]
  congr
end Rc
theorem rGh (hA : PartsDef26) (hF : PartsDef25) : PartsDef28 := fun c κ => κ.run.mono fun v h _ _ _ _ => Rc.ghS h (hA c κ v h.1) (hF c κ)

end TranscendenceDegreeOne.E
