import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.Flat
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
variable {n : ℕ}
variable {p : Adj n} {e e' : Fin n → ℕ} {u u' : Fin n → ℂ} {D : Set (Adj n)} {κ : Adj n → ℕ}
  {M : Submodule ℂ (Fn n)} {T : Fn n →ₗ[ℂ] Fn n}
theorem isLieCompactModuleMap_id {P : Submodule ℂ (Fn n)} (hP : IsGK P) : IsGKModuleMap (MonoidHom.id _) P P LinearMap.id :=
  fun f hf => ⟨hf, fun _ _ => rfl, fun X g => hasDerivAt_lD_of_smoothG (hP f hf).1 X g⟩
theorem coeffProd_neg_natCast_ne_zero (k j : ℕ) : DD (-(k : ℂ)) j ≠ 0 :=
  stepTwoProduct_ne_zero (ε := j) (fun i _ => by rw [sub_neg_eq_add]; norm_cast; omega) j ⟨j, rfl⟩
open Classical in
def dd (k : ℕ) (j : ℕ) : ℂ := if j ≤ k then 0 else (DD (-(k : ℂ)) j)⁻¹
theorem swapCoeff_ne_zero_of_lt {k j : ℕ} (h : k < j) : dd k j ≠ 0 := by
  rw [dd, if_neg (by omega)]; exact inv_ne_zero (coeffProd_neg_natCast_ne_zero k j)
theorem swapCoeff_recurrence (k : ℕ) {j : ℕ} (hj : j ≠ k) :
    dd k (j + 2) * ((j : ℂ) + 1 - k) = dd k j * ((j : ℂ) + 1 + k) := by
  rcases lt_trichotomy (j + 1) k with l | l | l
  · rw [dd, dd, if_pos (by omega), if_pos (by omega)]; simp
  · unfold dd; rw [if_pos (show j ≤ k by omega)]
    have : (j : ℂ) + 1 - k = 0 := by rw [← l]; push_cast; ring
    rw [this]; simp
  · have a : (j : ℂ) + 1 + -(k : ℂ) ≠ 0 := by rw [← sub_eq_add_neg, sub_ne_zero]; norm_cast; omega
    have b : (j : ℂ) + 1 - -(k : ℂ) ≠ 0 := by rw [sub_neg_eq_add]; norm_cast; omega
    have r := DD_add_two_mul a b
    have n0 := coeffProd_neg_natCast_ne_zero k j
    have n2 := coeffProd_neg_natCast_ne_zero k (j + 2)
    rw [dd, dd, if_neg (by omega), if_neg (by omega)]
    field_simp
    linear_combination (-1) * r
theorem d1z {k ε : ℕ} {m : ℤ} (h : Even (m + ε)) (o : Odd (k + ε)) : d1 (cc ε (dd k)) k (-k) m = 0 :=
  cc_d1 h fun j q => swapCoeff_recurrence k fun z => by
    subst z; obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := o
    rcases abs_cases (m - 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
theorem step (X : LocalHarmonicAnalysis.Lr.Ext ℝ) (se : Sw p e e') (su : Sw p u u') (s : u p.a - u p.b = κ p) (o : Odd (κ p + (e p.a + e p.b)))
    (g : Good e u (insert p D) κ) (g' : Good e' u' D κ) (cm : ∀ q ∈ D, RotationsCommute q p)
    (hT : IsGKModuleMap (MonoidHom.id _) (PD e u (insert p D) κ) M T)
    (sT : ∀ f ∈ M, ∃ f₀ ∈ PD e u (insert p D) κ, T f₀ = f) :
    ∃ T', IsGKModuleMap (MonoidHom.id _) (PD e' u' D κ) M T' ∧ ∀ f ∈ M, ∃ f' ∈ PD e' u' D κ, T' f' = f := by
  have ε : e p.b + e' p.b = e p.a + e p.b := by rw [se.b, add_comm]
  obtain ⟨T', t, -, s3, -⟩ := move X (se.sy (dd (κ p))) su.su (P := PD e u (insert p D) κ) (P' := PD e' u' D κ)
    (fun _ a => a.1) (fun _ a => a.1) (isGK_PD g) (isGK_PD g')
    (fun f' a f b G => ⟨b, fun q x m y => x.elim (by
      rintro rfl k hk; rw [G m k hk]; simp [cc, dd, show m.natAbs ≤ κ q by have := Int.natCast_natAbs m; omega])
      fun x => gr_van X (se.sy _) a.1 b G (cm q x) (a.2 q x m y)⟩)
    (fun f a f' b G => ⟨b, fun q x m y => gr_van X (se.sy _).inv a.1 b G (cm q x) (a.2 q (.inr x) m y)⟩) hT
    fun f' a h hh v => by
      rw [van_zero (p := p) hh.1 fun m => van_par hh.1 fun q => v m (.inl ?_) (.inl ?_), map_zero]
      · rw [su.neg, s, ε]; exact d1z q o
      · rw [su.neg, s, ε, d2_d1]; exact d1z (by obtain ⟨r, hr⟩ := q; exact ⟨r + 1, by omega⟩) o
  refine ⟨T', t, fun f hf => ?_⟩
  obtain ⟨f₀, h0, rfl⟩ := sT f hf
  obtain ⟨f', a', b'⟩ := s3 f₀ h0 fun m z => van_par h0.1 fun q => by
    by_cases l : |m| ≤ κ p
    · exact h0.2 p (.inl rfl) m l
    · rw [ε] at z; exact absurd z (cc_ne q (swapCoeff_ne_zero_of_lt (by have := Int.natCast_natAbs m; omega)))
  exact ⟨f', a', b'⟩
end InducedModule.Flat
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.Flat
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
variable {n : ℕ}
variable {e : Fin n → ℕ} {u : Fin n → ℂ} {κ : Adj n → ℕ}
theorem good_comp_of_fixes_blocks {B : Set (Adj n)} {τ : Fin n → Fin n} (g : Good e u B κ)
    (h : ∀ q ∈ B, τ q.a = q.a ∧ τ q.b = q.b) : Good (e ∘ τ) (u ∘ τ) B κ := fun q x => by
  simp only [Function.comp, (h q x).1, (h q x).2]; exact g q x
theorem PD_empty_eq_PR : PD e u ∅ κ = PrincipalSeriesSubmodule₂ (ch e u) := by
  ext f; exact ⟨fun h => h.1, fun h => ⟨h, fun q x => x.elim⟩⟩
theorem chain (X : LocalHarmonicAnalysis.Lr.Ext ℝ) (A : Set (Adj n)) (dj : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → AdjacentPairsDisjoint p q) (g : Good e u A κ)
    (D : Set (Adj n)) (fin : D.Finite) : D ⊆ A → ∃ σ : Fin n → Fin n, Function.Bijective σ ∧
      (∀ p ∈ D, σ p.a = p.b ∧ σ p.b = p.a) ∧ (∀ c, (∀ p ∈ D, c ≠ p.a ∧ c ≠ p.b) → σ c = c) ∧
      ∃ T, IsGKModuleMap (MonoidHom.id _) (PD (e ∘ σ) (u ∘ σ) (A \ D) κ) (PD e u A κ) T ∧
        ∀ f ∈ PD e u A κ, ∃ f' ∈ PD (e ∘ σ) (u ∘ σ) (A \ D) κ, T f' = f := by
  induction D, fin using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨id, Function.bijective_id, by simp, by simp, LinearMap.id, ?_, fun f hf => ⟨f, ?_, rfl⟩⟩
    · rw [Set.sdiff_empty]; exact isLieCompactModuleMap_id (isGK_PD g)
    · rw [Set.sdiff_empty]; exact hf
  | @insert p D np _ ih =>
    intro sub
    have sub' : D ⊆ A := fun x a => sub (.inr a)
    have pA : p ∈ A := sub (.inl rfl)
    obtain ⟨σ, bj, a, b, T, t, sT⟩ := ih sub'
    have fx (q) (qA : q ∈ A) (qD : q ∉ D) : σ q.a = q.a ∧ σ q.b = q.b := by
      have j (r) (x : r ∈ D) : AdjacentPairsDisjoint q r := dj q qA r (sub' x) fun z => qD (z ▸ x)
      exact ⟨b _ fun r x => ⟨(j r x).1, (j r x).2.1⟩, b _ fun r x => ⟨(j r x).2.2.1, (j r x).2.2.2⟩⟩
    have sa := (fx p pA np).1
    have sb := (fx p pA np).2
    have j (q) (x : q ∈ D) : AdjacentPairsDisjoint q p := dj q (sub' x) p pA fun z => np (z ▸ x)
    have a' : ∀ q ∈ insert p D, (σ ∘ Equiv.swap p.a p.b) q.a = q.b ∧ (σ ∘ Equiv.swap p.a p.b) q.b = q.a := by
      rintro q (rfl | x)
      · simp [sa, sb]
      · obtain ⟨j1, j2, j3, j4⟩ := j q x
        simp [Equiv.swap_apply_of_ne_of_ne, a q x, *]
    have sw {α : Type} (v : Fin n → α) : Sw p (v ∘ σ) (v ∘ σ ∘ Equiv.swap p.a p.b) :=
      ⟨fun c x y => by simp [Equiv.swap_apply_of_ne_of_ne x y], by simp, by simp⟩
    have eqD : A \ D = insert p (A \ insert p D) := by
      ext q; by_cases h : q = p
      · subst h; simp [pA, np]
      · simp [h]
    have mem (q) (x : q ∈ insert p (A \ insert p D)) : q ∈ A ∧ q ∉ D := by rw [← eqD] at x; exact x
    rw [eqD] at t sT
    obtain ⟨T', t', sT'⟩ := step X (sw e) (sw u) (by simpa [sa, sb] using (g p pA).1)
      (by simpa [sa, sb] using (g p pA).2)
      (good_comp_of_fixes_blocks (fun q x => g q (mem q x).1) fun q x => fx q (mem q x).1 (mem q x).2)
      (good_comp_of_fixes_blocks (τ := σ ∘ Equiv.swap p.a p.b) (fun q x => g q x.1) fun q x => by
        have jq := dj q x.1 p pA fun z => x.2 (.inl z)
        obtain ⟨j1, j2, j3, j4⟩ := jq
        have := fx q x.1 fun z => x.2 (.inr z)
        exact ⟨by rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne j1 j2, this.1],
          by rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne j3 j4, this.2]⟩)
      (fun q x => (dj q x.1 p pA fun z => x.2 (.inl z)).cm) t sT
    refine ⟨σ ∘ Equiv.swap p.a p.b, bj.comp (Equiv.bijective _), a', fun c x => ?_, T', t', sT'⟩
    rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (x p (.inl rfl)).1 (x p (.inl rfl)).2, b c fun q y => x q (.inr y)]
end InducedModule.Flat
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.Flat
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ}
def kap (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (p : Adj n) : ℕ :=
  match (a (β.blk p.a)).1 with
  | .inr c => c.1
  | .inl _ => 0
def AA (β : SymplecticTransfer.Blocks n) : Set (Adj n) := {p | β.blk p.a = β.blk p.b}
theorem dim_le (r : SymmetricPowerDeduction.RI) : r.dim ≤ 2 := by rcases r with _ | _ <;> simp [SymmetricPowerDeduction.RI.dim]
theorem three (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) {x y z : Fin n} (h1 : β.blk x = β.blk y)
    (h2 : β.blk x = β.blk z) (xy : x.val < y.val) (yz : y.val < z.val) : False := by
  have le : ({⟨x, rfl⟩, ⟨y, h1.symm⟩, ⟨z, h2.symm⟩} : Finset (β.B (β.blk x))).card ≤
      Fintype.card (β.B (β.blk x)) := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, Fin.ext_iff]; omega),
    Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, Fin.ext_iff]; omega), Finset.card_singleton, h] at le
  have := dim_le (a (β.blk x)).1
  omega
theorem succ (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) {x y : Fin n} (l : x < y) (e : β.blk x = β.blk y) :
    y.val = x.val + 1 := by
  rw [Fin.lt_def] at l
  by_contra c
  let z : Fin n := ⟨x.val + 1, by omega⟩
  have m1 : β.blk x ≤ β.blk z := β.mono (show x ≤ z by rw [Fin.le_def]; simp [z])
  have m2 : β.blk z ≤ β.blk y := β.mono (show z ≤ y by rw [Fin.le_def]; simp [z]; omega)
  exact three h (x := x) (y := z) (z := y) (le_antisymm m1 (e ▸ m2)) e (by simp [z]) (by simp [z]; omega)
theorem isInr (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) {x y : Fin n} (xy : x ≠ y) (e : β.blk x = β.blk y) :
    ∃ c w, a (β.blk x) = (.inr c, w) := by
  rcases ha : a (β.blk x) with ⟨c | c, w⟩
  · exfalso
    have le : ({⟨x, rfl⟩, ⟨y, e.symm⟩} : Finset (β.B (β.blk x))).card ≤ Fintype.card (β.B (β.blk x)) :=
      Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, xy]), Finset.card_singleton, h, ha] at le
    simp [SymmetricPowerDeduction.RI.dim] at le
  · exact ⟨c, w, rfl⟩
theorem EU_pair_eq_add_sub_half (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (ε : Fin β.r → ℕ) {q : Adj n} (x : q ∈ AA β) :
    ∃ c w, a (β.blk q.a) = (.inr c, w) ∧ kap β a q = c.1 ∧
      InducingCharacterData β a ε q.a = ((c.1 : ℕ) + 1 + ε (β.blk q.a), w + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2) ∧
      InducingCharacterData β a ε q.b = (ε (β.blk q.a), w + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2) := by
  obtain ⟨c, w, hc⟩ := isInr h q.ne x
  have x' : β.blk q.a = β.blk q.b := x
  have hx : ∃ b, q.a < b ∧ β.blk b = β.blk q.a := ⟨q.b, q.lt, x'.symm⟩
  have hy : ¬ ∃ b, q.b < b ∧ β.blk b = β.blk q.a := fun ⟨b, l, e⟩ => by
    have := q.h; rw [Fin.lt_def] at l
    exact three h (x := q.a) (y := q.b) (z := b) x' e.symm (by omega) l
  refine ⟨c, w, hc, by simp [kap, hc], ?_, ?_⟩
  · simp only [InducingCharacterData, hc, hx, if_true]
  · simp only [InducingCharacterData, ← x', hc, hy, if_false]
theorem good (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (ε : Fin β.r → ℕ) :
    Good (fun i => (InducingCharacterData β a ε i).1) (fun i => (InducingCharacterData β a ε i).2) (AA β) (kap β a) := fun q x => by
  obtain ⟨c, w, -, k, e1, e2⟩ := EU_pair_eq_add_sub_half h ε x
  simp only [e1, e2, k]
  refine ⟨by ring, ⟨(c.1 : ℕ) + ε (β.blk q.a), by ring⟩⟩
theorem standardModule_eq_discreteSubmodule (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (ε : Fin β.r → ℕ) :
    realStandardModule β a ε = PD (fun i => (InducingCharacterData β a ε i).1) (fun i => (InducingCharacterData β a ε i).2) (AA β) (kap β a) := by
  rw [realStandardModule_eq_span, ← Submodule.span_eq (PD _ _ _ _)]
  congr 1; ext f
  rw [SetLike.mem_coe, mem_PD_iff (good h ε)]
  have E : realInducingCharacter β a ε = ch (fun i => (InducingCharacterData β a ε i).1) (fun i => (InducingCharacterData β a ε i).2) := funext (realInducingCharacter_eq_realCharacter β a ε)
  refine and_congr (by rw [E]; rfl) ⟨fun H q x => ?_, fun H x y k l Q => ?_⟩
  · obtain ⟨c, w, hc, -⟩ := EU_pair_eq_add_sub_half h ε x
    exact H q.a q.b (kap β a q) q.lt ⟨x, c, w, hc, by simp [kap, hc]⟩
  · obtain ⟨hb, c, w, hc, rfl⟩ := Q
    have s := succ h l hb
    have := H ⟨x, y, s⟩ hb
    simpa [kap, hc] using this
theorem adj_ext {p q : Adj n} (e : p.a = q.a) : p = q := by
  obtain ⟨a1, b1, h1⟩ := p; obtain ⟨a2, b2, h2⟩ := q
  simp only at e; subst e
  obtain rfl : b1 = b2 := Fin.ext (by omega)
  rfl
theorem dj (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) : ∀ p ∈ AA β, ∀ q ∈ AA β, p ≠ q → AdjacentPairsDisjoint p q := by
  intro p x q y ne
  have x' : β.blk p.a = β.blk p.b := x
  have y' : β.blk q.a = β.blk q.b := y
  have hp := p.h; have hq := q.h
  refine ⟨fun e => ne (adj_ext e), fun e => ?_, fun e => ?_, fun e => ne (adj_ext (Fin.ext (by
    have := congrArg Fin.val e; omega)))⟩
  · exact three h (x := q.a) (y := q.b) (z := p.b) y' (by rw [y', ← e, x']) (by omega) (by rw [← e]; omega)
  · exact three h (x := p.a) (y := p.b) (z := q.b) x' (by rw [x', e, y']) (by omega) (by rw [e]; omega)
end InducedModule.Flat
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.Flat
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter sum_inducingCharacterData_eq_sum_blocks GG)
theorem cnt {ι : Type} [Fintype ι] (y : ℂ) (f : ι → ℂ) :
    Multiset.count y (Finset.univ.val.map f) = ∑ i, if y = f i then 1 else 0 := by
  classical
  rw [Multiset.count_map, ← Finset.card_filter]; rfl
theorem exponents_restrict_eq_map_blockExponents {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (ε : Fin β.r → ℕ)
    (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    pz (restrictRealParameterToComplex (Finset.univ.val.map a)) = Finset.univ.val.map fun i => (InducingCharacterData β a ε i).2 := by
  classical
  ext y
  rw [cnt, sum_inducingCharacterData_eq_sum_blocks ε a0 (fun _ p => if y = p.2 then 1 else 0), restrictRealParameterToComplex, pz, Multiset.map_bind, Multiset.bind_map,
    Multiset.count_bind]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases a b with ⟨c | c, x⟩
  · simp [GG, Multiset.count_singleton]
  · simp only [GG, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.count_cons,
      Multiset.count_singleton]
    simp only [Int.cast_neg, Int.cast_natCast, neg_div, ← sub_eq_add_neg]
    split_ifs <;> simp_all
end InducedModule.Flat
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D in
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData) in
theorem InducedModule.flat : InducedModule.Flat := by
  intro n β a ε h
  classical
  have fin : Finite (Adj n) := .of_injective (fun p : Adj n => (p.a, p.b)) fun p q e =>
    InducedModule.Flat.adj_ext (congrArg Prod.fst e)
  obtain ⟨σ, bj, -, -, T, t, sT⟩ := InducedModule.Flat.chain LocalHarmonicAnalysis.Lr.ext (InducedModule.Flat.AA β) (InducedModule.Flat.dj h) (InducedModule.Flat.good h ε)
    (InducedModule.Flat.AA β) (Set.toFinite _) le_rfl
  rw [Set.sdiff_self, InducedModule.Flat.PD_empty_eq_PR, ← InducedModule.Flat.standardModule_eq_discreteSubmodule h ε] at t sT
  have hσ : Finset.univ.val.map σ = Finset.univ.val := Multiset.map_univ_val_equiv (Equiv.ofBijective σ bj)
  refine ⟨(fun i => (InducingCharacterData β a ε i).1) ∘ σ, (fun i => (InducingCharacterData β a ε i).2) ∘ σ, T, ⟨?_, fun z => ?_⟩, t, sT⟩
  · rw [InducedModule.Flat.exponents_restrict_eq_map_blockExponents ε h, ← Multiset.map_map, hσ]
  · rw [← LocalHarmonicAnalysis.Lr.P.parity_count_EU_eq_PC ε h z]
    exact bj.sum_comp (fun i => if ∃ m : ℤ, (InducingCharacterData β a ε i).2 + (InducingCharacterData β a ε i).1 = z + 2 * m then 1 else 0)
end
end
