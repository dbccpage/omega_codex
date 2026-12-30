import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.TranslationStep
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsRegularModulo
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
variable {m r : ℕ} (f : Fin (m + 1) → Fin (r + 1)) (hf : Monotone f) (sf : Function.Surjective f)
abbrev BB : SymplecticTransfer.Blocks (m + 1) := ⟨r + 1, f, hf, sf⟩
include hf sf in
theorem f_last : f (Fin.last m) = Fin.last r := by
  obtain ⟨x, hx⟩ := sf (Fin.last r)
  exact le_antisymm (Fin.le_last _) (hx ▸ hf (Fin.le_last x))
include hf sf in
theorem ex_cut : ∃ j, j ≤ m ∧ ∀ x : Fin (m + 1), x.val < j ↔ f x ≠ Fin.last r := by
  classical
  have ne : (Finset.univ.filter fun x => f x = Fin.last r).Nonempty :=
    ⟨Fin.last m, by simp [f_last f hf sf]⟩
  set b := (Finset.univ.filter fun x => f x = Fin.last r).min' ne with hb
  have b1 : f b = Fin.last r := (Finset.mem_filter.1 (Finset.min'_mem _ ne)).2
  refine ⟨b.val, by have := b.isLt; omega, fun x => ⟨fun l e => ?_, fun e => ?_⟩⟩
  · have : b ≤ x := Finset.min'_le _ x (by simp [e])
    rw [Fin.le_def] at this
    omega
  · by_contra c
    have l : b ≤ x := by rw [Fin.le_def]; omega
    exact e (le_antisymm (Fin.le_last _) (b1 ▸ hf l))
variable {j : ℕ} (hj : j ≤ m) (H : ∀ x : Fin (m + 1), x.val < j ↔ f x ≠ Fin.last r)
def incl (x : Fin j) : Fin (m + 1) := ⟨x.val, by have := x.isLt; omega⟩
include H in
theorem incl_ne (x : Fin j) : f (incl hj x) ≠ Fin.last r := (H _).1 x.isLt
def tb (x : Fin j) : Fin r := ⟨(f (incl hj x)).val, Fin.val_lt_last (incl_ne f hj H x)⟩
theorem castSucc_tb_eq_apply_incl (x : Fin j) : (tb f hj H x).castSucc = f (incl hj x) := Fin.ext rfl
abbrev tau : SymplecticTransfer.Blocks j where
  r := r
  blk := tb f hj H
  mono := by
    intro (x : Fin j) (y : Fin j) (l : x ≤ y)
    have : f (incl hj x) ≤ f (incl hj y) := hf (show incl hj x ≤ incl hj y from l)
    exact this
  surj := fun t => by
    obtain ⟨x, hx⟩ := sf t.castSucc
    have l : x.val < j := (H x).2 (by rw [hx]; exact (Fin.castSucc_lt_last t).ne)
    exact ⟨⟨x.val, l⟩, Fin.ext (by
      have : (f x).val = t.val := by rw [hx]; rfl
      simpa [tb, incl] using this)⟩
variable {f hf sf hj H} {a : Fin (r + 1) → SymmetricPowerDeduction.RI × ℝ} {ε : Fin (r + 1) → ℕ}
theorem card_tau (h : Card (BB f hf sf) a) : Card (tau f hf sf hj H) fun t => a t.castSucc := fun t => by
  refine Eq.trans ?_ (h t.castSucc)
  refine @Fintype.card_congr _ _ _ _ ⟨fun x => ⟨incl hj x.1, ?_⟩, fun y => ⟨⟨y.1.val, ?_⟩, ?_⟩, ?_, ?_⟩
  · show f (incl hj x.1) = t.castSucc
    have e : tb f hj H x.1 = t := x.2
    rw [← castSucc_tb_eq_apply_incl f hj H, e]
  · have e : f y.1 = t.castSucc := y.2
    exact (H y.1).2 (by rw [e]; exact (Fin.castSucc_lt_last t).ne)
  · have e : f y.1 = t.castSucc := y.2
    show tb f hj H _ = t
    apply Fin.castSucc_injective
    rw [castSucc_tb_eq_apply_incl f hj H]
    exact e
  · intro x; rfl
  · intro y; rfl
theorem EU_tau_eq_EU_incl (x : Fin j) : InducingCharacterData (tau f hf sf hj H) (fun t => a t.castSucc) (fun t => ε t.castSucc) x =
    InducingCharacterData (BB f hf sf) a ε (incl hj x) := by
  have hc := castSucc_tb_eq_apply_incl f hj H x
  rcases ha : a (f (incl hj x)) with ⟨c | c, w⟩
  · have ha' : (fun t : Fin r => a t.castSucc) ((tau f hf sf hj H).blk x) = (.inl c, w) := by
      show a (tb f hj H x).castSucc = _; rw [hc, ha]
    rw [EU_eq_of_inl ha', EU_eq_of_inl (γ := BB f hf sf) ha]
  · have ha' : (fun t : Fin r => a t.castSucc) ((tau f hf sf hj H).blk x) = (.inr c, w) := by
      show a (tb f hj H x).castSucc = _; rw [hc, ha]
    by_cases hb : ∃ y, incl hj x < y ∧ f y = f (incl hj x)
    · obtain ⟨y, l, e⟩ := hb
      have yj : y.val < j := (H y).2 (by rw [e]; exact incl_ne f hj H x)
      have hb' : ∃ y, x < y ∧ (tau f hf sf hj H).blk y = (tau f hf sf hj H).blk x := ⟨⟨y.val, yj⟩, l, by
        show tb f hj H _ = tb f hj H _
        apply Fin.castSucc_injective
        rw [castSucc_tb_eq_apply_incl, castSucc_tb_eq_apply_incl]
        exact e⟩
      rw [EU_eq_of_inr_of_exists_lt ha' hb', EU_eq_of_inr_of_exists_lt (γ := BB f hf sf) ha ⟨y, l, e⟩]
      exact congrArg (fun z => (((c.1 : ℕ) + 1 + ε z, (w : ℂ) + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2) : ℕ × ℂ)) hc
    · have hb' : ¬ ∃ y, x < y ∧ (tau f hf sf hj H).blk y = (tau f hf sf hj H).blk x := fun ⟨y, l, e⟩ =>
        hb ⟨incl hj y, l, by
          have e' : tb f hj H y = tb f hj H x := e
          rw [← castSucc_tb_eq_apply_incl f hj H, ← castSucc_tb_eq_apply_incl f hj H, e']⟩
      rw [EU_eq_of_inr_of_not_exists_lt ha' hb', EU_eq_of_inr_of_not_exists_lt (γ := BB f hf sf) ha hb]
      exact congrArg (fun z => ((ε z, (w : ℂ) + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2) : ℕ × ℂ)) hc
theorem peel_tau (P : Peel (BB f hf sf) a ε) :
    Peel (tau f hf sf hj H) (fun t => a t.castSucc) (fun t => ε t.castSucc) := fun b hb => by
  have hb' : ∀ c, incl hj b < c → (BB f hf sf).blk c ≠ (BB f hf sf).blk (incl hj b) := fun c l e => by
    have e' : f c = f (incl hj b) := e
    have yj : c.val < j := (H c).2 (by rw [e']; exact incl_ne f hj H b)
    refine hb ⟨c.val, yj⟩ l ?_
    show tb f hj H _ = tb f hj H _
    apply Fin.castSucc_injective
    rw [castSucc_tb_eq_apply_incl, castSucc_tb_eq_apply_incl]
    exact e'
  rcases P (incl hj b) hb' with L | R
  · left
    intro c hc
    rw [EU_tau_eq_EU_incl, EU_tau_eq_EU_incl]
    exact L _ hc
  · right
    intro t ht
    have l : t.castSucc ≤ f (incl hj b) := by
      rw [← castSucc_tb_eq_apply_incl f hj H]; exact Fin.castSucc_le_castSucc_iff.2 ht
    have := R t.castSucc l
    refine ⟨this.1, this.2.trans ?_⟩
    show _ = (a (tb f hj H b).castSucc).2
    rw [castSucc_tb_eq_apply_incl f hj H]
theorem card_last (hj : j ≤ m) (H : ∀ x : Fin (m + 1), x.val < j ↔ f x ≠ Fin.last r) :
    Fintype.card ((BB f hf sf).B (Fin.last r)) = m + 1 - j := by
  classical
  have l : j < m + 1 := by omega
  rw [Fintype.card_subtype, ← Fin.card_Ici (⟨j, l⟩ : Fin (m + 1))]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
  have := H x
  show f x = Fin.last r ↔ _
  by_cases e : f x = Fin.last r
  · simp only [e, ne_eq, not_true_eq_false, iff_false] at this
    simp only [e, true_iff]; omega
  · have := this.2 e
    simp only [e, false_iff]; omega
end InducedModule.IsRegularModulo
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsRegularModulo
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
theorem lq' (hL : LanglandsLemmaTwoBlocks) {n j l : ℕ} (e : n = j + l) (γ₁ : SymplecticTransfer.Blocks j) (a₁ ε₁) (γ₂ : SymplecticTransfer.Blocks l) (a₂ ε₂)
    (β : SymplecticTransfer.Blocks n) (a ε) (c1 : Card γ₁ a₁) (c2 : Card γ₂ a₂) (c : Card β a) (an : Antitone fun i => (a i).2)
    (ls : (List.ofFn fun t => (a t, ε t)) = (List.ofFn fun t => (a₁ t, ε₁ t)) ++ (List.ofFn fun t => (a₂ t, ε₂ t)))
    (lt : ∀ s t, (a₂ t).2 < (a₁ s).2) (j0 : 0 < j) (l0 : 0 < l) (U : HasUniqueMaximalSubmodule (realStandardModule γ₁ a₁ ε₁))
    (S : Simp (realStandardModule γ₂ a₂ ε₂)) : HasUniqueMaximalSubmodule (realStandardModule β a ε) := by
  subst e
  exact hL j l γ₁ a₁ ε₁ γ₂ a₂ ε₂ β a ε c1 c2 c an ls lt j0 l0 U S
abbrev gL (l : ℕ) (h : 0 < l) : SymplecticTransfer.Blocks l :=
  ⟨1, fun _ => 0, fun _ _ _ => le_rfl, fun t => ⟨⟨0, h⟩, Subsingleton.elim _ _⟩⟩
theorem gL_card (l : ℕ) (h : 0 < l) (i : Fin (gL l h).r) : Fintype.card ((gL l h).B i) = l :=
  (@Fintype.card_congr _ _ _ _ (Equiv.subtypeUnivEquiv fun x => Subsingleton.elim _ _)).trans (Fintype.card_fin l)
theorem ofFn_eq_castSucc_append_last {X : Type} {r : ℕ} (g : Fin (r + 1) → X) :
    List.ofFn g = List.ofFn (fun t : Fin r => g t.castSucc) ++ List.ofFn (fun _ : Fin 1 => g (Fin.last r)) := by
  rw [List.ofFn_succ']; simp
variable {m r : ℕ} {f : Fin (m + 1) → Fin (r + 1)} {hf : Monotone f} {sf : Function.Surjective f}
  {j : ℕ} {a : Fin (r + 1) → SymmetricPowerDeduction.RI × ℝ} {ε : Fin (r + 1) → ℕ}
theorem lq_step (hL : LanglandsLemmaTwoBlocks) (dI : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → β.r = 1 → Simp (realStandardModule β a ε))
    (hj : j ≤ m) (H : ∀ x : Fin (m + 1), x.val < j ↔ f x ≠ Fin.last r) (h : Card (BB f hf sf) a)
    (an : Antitone fun i => (a i).2) (r0 : 0 < r)
    (U : HasUniqueMaximalSubmodule (realStandardModule (tau f hf sf hj H) (fun t => a t.castSucc) (fun t => ε t.castSucc))) :
    HasUniqueMaximalSubmodule (realStandardModule (BB f hf sf) (a0 (BB f hf sf) a) (e0 (BB f hf sf) ε)) := by
  have hl : lb (BB f hf sf) = Fin.last r := f_last f hf sf
  have l0 : 0 < m + 1 - j := by omega
  have j0 : 0 < j := by
    obtain ⟨x, hx⟩ := sf (⟨0, by omega⟩ : Fin (r + 1))
    have := (H x).2 (by
      rw [hx]; intro e
      have := congrArg Fin.val e
      simp at this; omega)
    omega
  have c0 := card_a0 h
  have ea : ∀ {t : Fin (r + 1)}, t ≠ Fin.last r → a0 (BB f hf sf) a t = a t := fun ht =>
    a0_ne (BB f hf sf) a (hl ▸ ht)
  have ee : ∀ {t : Fin (r + 1)}, t ≠ Fin.last r → e0 (BB f hf sf) ε t = ε t := fun ht =>
    e0_ne (BB f hf sf) ε (hl ▸ ht)
  have al : a0 (BB f hf sf) a (Fin.last r) = dn (a (Fin.last r)) := by
    have := a0_lb (BB f hf sf) a
    rw [hl] at this
    exact this
  have cs : ∀ t : Fin r, t.castSucc ≠ Fin.last r := fun t => (Fin.castSucc_lt_last t).ne
  have c2 : Card (gL _ l0) fun _ => a0 (BB f hf sf) a (Fin.last r) := fun i => by
    refine (gL_card _ l0 i).trans ?_
    show _ = (a0 (BB f hf sf) a (Fin.last r)).1.dim
    rw [al, dn_dim, ← h (Fin.last r), card_last hj H]
  have an0 : Antitone fun i => (a0 (BB f hf sf) a i).2 := by
    intro i i' l
    by_cases hi' : i' = Fin.last r
    · subst hi'
      by_cases hi : i = Fin.last r
      · subst hi; exact le_rfl
      · show (a0 (BB f hf sf) a _).2 ≤ (a0 (BB f hf sf) a _).2
        rw [ea hi, al]
        exact (dn_lt _).le.trans (an l)
    · have hi : i ≠ Fin.last r := fun e => hi' (le_antisymm (Fin.le_last _) (e ▸ l))
      show (a0 (BB f hf sf) a _).2 ≤ (a0 (BB f hf sf) a _).2
      rw [ea hi, ea hi']
      exact an l
  have E : (fun t : Fin r => (a0 (BB f hf sf) a t.castSucc, e0 (BB f hf sf) ε t.castSucc)) =
      fun t => (a t.castSucc, ε t.castSucc) := funext fun t => by rw [ea (cs t), ee (cs t)]
  refine lq' hL (show m + 1 = j + (m + 1 - j) by omega) (tau f hf sf hj H) (fun t => a t.castSucc)
    (fun t => ε t.castSucc) (gL _ l0) (fun _ => a0 (BB f hf sf) a (Fin.last r))
    (fun _ => e0 (BB f hf sf) ε (Fin.last r)) _ _ _ (card_tau h) c2 c0 an0
    ((ofFn_eq_castSucc_append_last _).trans (by rw [E])) (fun s t => ?_) j0 l0 U (dI _ _ _ _ c2 rfl)
  show (a0 (BB f hf sf) a (Fin.last r)).2 < (a s.castSucc).2
  rw [al]
  exact (dn_lt _).trans_le (an (Fin.le_last _))
end InducedModule.IsRegularModulo
end
end
