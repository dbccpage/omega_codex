import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
import Gln.Functoriality.Statements.RealGroups.StandardModules.BlockSwaps
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsRegularModulo
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
variable {n : ℕ}
theorem PD_congr_of_mod_two_eq_of_eqOn {e e' : Fin n → ℕ} {u u' : Fin n → ℂ} {D : Set (Adj n)} {κ κ' : Adj n → ℕ}
    (he : ∀ x, e x % 2 = e' x % 2) (hu : ∀ x, u x = u' x) (hk : ∀ q ∈ D, κ q = κ' q) :
    PD e u D κ = PD e' u' D κ' := by
  have E : ∀ a x, x ≠ 0 → ch e u a x = ch e' u' a x := fun a x h => realChar_congr_mod_two (he a) (hu a) h
  have E' : ∀ a x, x ≠ 0 → ch e' u' a x = ch e u a x := fun a x h => (E a x h).symm
  ext f
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mem_prin_congr E h1, fun q x m y => h2 q x m (by rw [hk q x]; exact y)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mem_prin_congr E' h1, fun q x m y => h2 q x m (by rw [← hk q x]; exact y)⟩
theorem step (tc : TrCore) (ms : PrincipalSeriesMultipliers) {e : Fin (n + 1) → ℕ} {u : Fin (n + 1) → ℂ} {D : Set (Adj (n + 1))} {κ}
    (g : Good e u D κ) (k0 : ∀ q ∈ D, 0 < κ q) (dj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q)
    (hu : ∀ a, a ≠ Fin.last n → u a ≠ u (Fin.last n)) (U : IsSumIrreducibleGK (PD (eDn e) (lowerLastExponent u) D (kUp κ))) :
    IsSumIrreducibleGK (PD e u D κ) := by
  intro N₁ h₁ N₂ h₂ G₁ G₂ hs
  obtain ⟨-, m2, m3, m4⟩ := ms n e u D κ g k0 dj
  obtain ⟨p, p1, p2⟩ := tc n e u hu
  have le : PD e u D κ ≤ PrincipalSeriesSubmodule₂ (ch e u) := fun f h => h.1
  obtain ⟨M₁, l₁, Q₁, i₁⟩ := m4 N₁ (h₁.trans le) G₁
  obtain ⟨M₂, l₂, Q₂, i₂⟩ := m4 N₂ (h₂.trans le) G₂
  have s₁ : M₁ ≤ PD (eDn e) (lowerLastExponent u) D (kUp κ) := fun g hg =>
    (m2 g (l₁ hg)).2 fun j => h₁ ((i₁ g (l₁ hg)).1 hg j)
  have s₂ : M₂ ≤ PD (eDn e) (lowerLastExponent u) D (kUp κ) := fun g hg =>
    (m2 g (l₂ hg)).2 fun j => h₂ ((i₂ g (l₂ hg)).1 hg j)
  have S : M₁ ⊔ M₂ = PD (eDn e) (lowerLastExponent u) D (kUp κ) := by
    refine le_antisymm (sup_le s₁ s₂) fun g hg => ?_
    have gP : g ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)) := hg.1
    have dec : ∀ j, ∃ a ∈ N₁, ∃ b ∈ N₂, a + b = lastRow j * g := fun j =>
      Submodule.mem_sup.1 (by rw [hs]; exact (m2 g gP).1 hg j)
    choose a ha b hb ab using dec
    have e1 := p2 N₁ (h₁.trans le) G₁ a ha
    have e2 := p2 N₂ (h₂.trans le) G₂ b hb
    have E : g = p a + p b := calc
      g = p (fun j => lastRow j * g) := (p1 g gP).symm
      _ = p (a + b) := by congr 1; funext j; exact (ab j).symm
      _ = p a + p b := map_add _ _ _
    rw [E]
    exact Submodule.add_mem_sup ((i₁ _ e1.1).2 e1.2) ((i₂ _ e2.1).2 e2.2)
  rcases U M₁ s₁ M₂ s₂ Q₁ Q₂ S with E | E
  · left
    refine le_antisymm h₁ fun f hf => ?_
    obtain ⟨g, hg, rfl⟩ := m3 f hf
    exact Submodule.sum_mem _ fun j _ => (i₁ (g j) (hg j).1).1 (E ▸ hg j) j
  · right
    refine le_antisymm h₂ fun f hf => ?_
    obtain ⟨g, hg, rfl⟩ := m3 f hf
    exact Submodule.sum_mem _ fun j _ => (i₂ (g j) (hg j).1).1 (E ▸ hg j) j
theorem ne_bot (ms : PrincipalSeriesMultipliers) {e : Fin (n + 1) → ℕ} {u : Fin (n + 1) → ℂ} {D : Set (Adj (n + 1))} {κ}
    (g : Good e u D κ) (k0 : ∀ q ∈ D, 0 < κ q) (dj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q)
    (h : PD (eDn e) (lowerLastExponent u) D (kUp κ) ≠ ⊥) : PD e u D κ ≠ ⊥ := by
  intro hb
  obtain ⟨-, m2, -, -⟩ := ms n e u D κ g k0 dj
  obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  apply f0
  funext y
  by_contra hy
  have z : ∀ j, y.val (Fin.last n) j = 0 := fun j => by
    have t := (m2 f hf.1).1 hf j
    rw [hb, Submodule.mem_bot] at t
    have t2 := congrFun t y
    simp only [Pi.mul_apply, lastRow, Pi.zero_apply, mul_eq_zero] at t2
    rcases t2 with t2 | t2
    · exact_mod_cast t2
    · exact absurd t2 hy
  have d := Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) z
  exact ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero d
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
open InducedModule.Flat (AA kap three isInr EU_pair_eq_add_sub_half standardModule_eq_discreteSubmodule good)
def dn : SymmetricPowerDeduction.RI × ℝ → SymmetricPowerDeduction.RI × ℝ
  | (.inl c, x) => (.inl (!c.1, c.2), x - 1)
  | (.inr c, x) => (.inr (c.1 + 1, c.2), x - 1 / 2)
theorem dn_dim (p : SymmetricPowerDeduction.RI × ℝ) : (dn p).1.dim = p.1.dim := by
  rcases p with ⟨c | c, x⟩ <;> simp [dn, SymmetricPowerDeduction.RI.dim]
theorem dn_lt (p : SymmetricPowerDeduction.RI × ℝ) : (dn p).2 < p.2 := by
  rcases p with ⟨c | c, x⟩ <;> simp [dn]
variable {m : ℕ} (β : SymplecticTransfer.Blocks (m + 1)) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ)
abbrev lb : Fin β.r := β.blk (Fin.last m)
def a0 : Fin β.r → SymmetricPowerDeduction.RI × ℝ := Function.update a (lb β) (dn (a (lb β)))
def e0 : Fin β.r → ℕ := Function.update ε (lb β) (ε (lb β) + 1)
theorem a0_ne {t : Fin β.r} (h : t ≠ lb β) : a0 β a t = a t := Function.update_of_ne h _ _
theorem e0_ne {t : Fin β.r} (h : t ≠ lb β) : e0 β ε t = ε t := Function.update_of_ne h _ _
theorem a0_lb : a0 β a (lb β) = dn (a (lb β)) := Function.update_self _ _ _
theorem e0_lb : e0 β ε (lb β) = ε (lb β) + 1 := Function.update_self _ _ _
variable {β a ε}
theorem card_a0 (h : Card β a) : Card β (a0 β a) := fun i => by
  by_cases e : i = lb β
  · subst e; rw [a0_lb, dn_dim]; exact h _
  · rw [a0_ne β a e]; exact h _
variable {n : ℕ} {γ : SymplecticTransfer.Blocks n} {b : Fin γ.r → SymmetricPowerDeduction.RI × ℝ} {δ : Fin γ.r → ℕ} {x : Fin n}
theorem EU_eq_of_inl {c w} (h : b (γ.blk x) = (.inl c, w)) : InducingCharacterData γ b δ x = (c.1.toNat, w + c.2 * Complex.I) := by
  simp only [InducingCharacterData, h]
theorem EU_eq_of_inr_of_exists_lt {c w} (h : b (γ.blk x) = (.inr c, w)) (hb : ∃ y, x < y ∧ γ.blk y = γ.blk x) :
    InducingCharacterData γ b δ x = ((c.1 : ℕ) + 1 + δ (γ.blk x), w + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2) := by
  simp only [InducingCharacterData, h, hb, if_true]
theorem EU_eq_of_inr_of_not_exists_lt {c w} (h : b (γ.blk x) = (.inr c, w)) (hb : ¬ ∃ y, x < y ∧ γ.blk y = γ.blk x) :
    InducingCharacterData γ b δ x = (δ (γ.blk x), w + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2) := by
  simp only [InducingCharacterData, h, hb, if_false]
theorem EU_a0_e0_eq_of_blk_ne_lb {x : Fin (m + 1)} (hx : β.blk x ≠ lb β) : InducingCharacterData β (a0 β a) (e0 β ε) x = InducingCharacterData β a ε x := by
  simp only [InducingCharacterData, a0_ne β a hx, e0_ne β ε hx]
theorem no_after : ¬ ∃ y, Fin.last m < y ∧ β.blk y = β.blk (Fin.last m) := fun ⟨y, l, _⟩ =>
  absurd l (not_lt.2 (Fin.le_last y))
theorem EU_a0_e0_characters_of_blk_eq_lb (h : Card β a) {x : Fin (m + 1)} (hx : β.blk x = lb β) :
    (InducingCharacterData β (a0 β a) (e0 β ε) x).2 = lowerLastExponent (fun i => (InducingCharacterData β a ε i).2) x ∧
    (InducingCharacterData β (a0 β a) (e0 β ε) x).1 % 2 = eDn (fun i => (InducingCharacterData β a ε i).1) x % 2 := by
  rcases ha : a (lb β) with ⟨c | c, w⟩
  · obtain rfl : x = Fin.last m := by
      by_contra ne
      obtain ⟨c', w', h'⟩ := isInr h ne hx
      rw [hx, ha] at h'
      simp at h'
    have h0 : a0 β a (β.blk (Fin.last m)) = (.inl (!c.1, c.2), w - 1) := by
      rw [a0_lb, ha]; rfl
    rw [EU_eq_of_inl h0]
    simp only [lowerLastExponent, eDn, Function.update_self]
    rw [EU_eq_of_inl ha]
    refine ⟨by push_cast; ring, ?_⟩
    cases c.1 <;> simp
  · have h0 : a0 β a (lb β) = (.inr (c.1 + 1, c.2), w - 1 / 2) := by
      rw [a0_lb, ha]; rfl
    have h0' : a0 β a (β.blk x) = (.inr (c.1 + 1, c.2), w - 1 / 2) := by rw [hx]; exact h0
    have ha' : a (β.blk x) = (.inr c, w) := by rw [hx]; exact ha
    by_cases e : x = Fin.last m
    · subst e
      rw [EU_eq_of_inr_of_not_exists_lt h0' no_after]
      simp only [lowerLastExponent, eDn, Function.update_self]
      rw [EU_eq_of_inr_of_not_exists_lt ha' no_after, e0_lb]
      refine ⟨by simp only [PNat.add_coe, PNat.one_coe]; push_cast; ring, rfl⟩
    · have hb : ∃ y, x < y ∧ β.blk y = β.blk x := ⟨Fin.last m, Fin.lt_last_iff_ne_last.2 e, hx.symm⟩
      rw [EU_eq_of_inr_of_exists_lt h0' hb]
      simp only [lowerLastExponent, eDn, Function.update_of_ne e]
      rw [EU_eq_of_inr_of_exists_lt ha' hb, hx, e0_lb]
      refine ⟨by simp only [PNat.add_coe, PNat.one_coe]; push_cast; ring, ?_⟩
      simp only [PNat.add_coe, PNat.one_coe]; omega
theorem kap_a0_eq_kUp (h : Card β a) {q : Adj (m + 1)} (x : q ∈ AA β) : kap β (a0 β a) q = kUp (kap β a) q := by
  have x' : β.blk q.a = β.blk q.b := x
  obtain ⟨c, w, ha⟩ := isInr h q.ne x
  by_cases hq : q.b = Fin.last m
  · have e : β.blk q.a = lb β := by rw [x', hq]
    have h0 : a0 β a (β.blk q.a) = (.inr (c.1 + 1, c.2), w - 1 / 2) := by
      rw [e, a0_lb, ← e, ha]; rfl
    simp only [kUp, hq, if_true, kap, h0, ha, PNat.add_coe, PNat.one_coe]
  · have e : β.blk q.a ≠ lb β := fun e => by
      have := q.h
      have l := Fin.lt_last_iff_ne_last.2 hq
      rw [Fin.lt_def] at l
      exact three h (x := q.a) (y := q.b) (z := Fin.last m) x' e (by omega) l
    simp only [kUp, hq, if_false, kap, a0_ne β a e]
theorem S0_eq (h : Card β a) : realStandardModule β (a0 β a) (e0 β ε) =
    PD (eDn fun i => (InducingCharacterData β a ε i).1) (lowerLastExponent fun i => (InducingCharacterData β a ε i).2) (AA β) (kUp (kap β a)) := by
  rw [standardModule_eq_discreteSubmodule (card_a0 h)]
  refine PD_congr_of_mod_two_eq_of_eqOn (fun x => ?_) (fun x => ?_) (fun q x => kap_a0_eq_kUp h x)
  · by_cases e : β.blk x = lb β
    · exact (EU_a0_e0_characters_of_blk_eq_lb h e).2
    · have ne : x ≠ Fin.last m := fun z => e (by rw [z])
      simp only [eDn, Function.update_of_ne ne]; rw [EU_a0_e0_eq_of_blk_ne_lb e]
  · by_cases e : β.blk x = lb β
    · exact (EU_a0_e0_characters_of_blk_eq_lb h e).1
    · have ne : x ≠ Fin.last m := fun z => e (by rw [z])
      simp only [lowerLastExponent, Function.update_of_ne ne]; rw [EU_a0_e0_eq_of_blk_ne_lb e]
theorem k0 (h : Card β a) : ∀ q ∈ AA β, 0 < kap β a q := fun q x => by
  obtain ⟨c, w, -, k, -⟩ := EU_pair_eq_add_sub_half h (fun _ => 0) x
  rw [k]; exact c.1.pos
theorem up_pair (tc : TrCore) (ms : PrincipalSeriesMultipliers) (h : Card β a)
    (hu : ∀ c < Fin.last m, (InducingCharacterData β a ε c).2 ≠ (InducingCharacterData β a ε (Fin.last m)).2)
    (U : IsSumIrreducibleGK (realStandardModule β (a0 β a) (e0 β ε))) : IsSumIrreducibleGK (realStandardModule β a ε) := by
  rw [S0_eq h] at U
  rw [standardModule_eq_discreteSubmodule h]
  exact step tc ms (good h ε) (k0 h) (InducedModule.Flat.dj h) (fun c hc => hu c (Fin.lt_last_iff_ne_last.2 hc)) U
theorem up_ne (ms : PrincipalSeriesMultipliers) (h : Card β a) (U : realStandardModule β (a0 β a) (e0 β ε) ≠ ⊥) : realStandardModule β a ε ≠ ⊥ := by
  rw [S0_eq h] at U
  rw [standardModule_eq_discreteSubmodule h]
  exact ne_bot ms (good h ε) (k0 h) (InducedModule.Flat.dj h) U
end InducedModule.IsRegularModulo
end
end
