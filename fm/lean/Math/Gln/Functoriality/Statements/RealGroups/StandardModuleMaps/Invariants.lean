import Gln.Functoriality.Statements.RealGroups.StandardModuleMaps.MaximalExponents
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.StandardModuleInvariants
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D LocalHarmonicAnalysis.Lr.G
variable {n : ℕ}
theorem infinitesimalCharacter_eq_exponents {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (ε : Fin β.r → ℕ)
    (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    pz (restrictRealParameterToComplex (Finset.univ.val.map a)) = Finset.univ.val.map fun x => (InducingCharacterData β a ε x).2 := by
  ext y
  have h1 := sum_inducingCharacterData_eq_sum_blocks ε a0 fun _ p => if y = p.2 then 1 else 0
  rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter, h1]
  simp only [pz, restrictRealParameterToComplex, Multiset.map_bind, Multiset.bind_map, Multiset.count_bind]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases a b with ⟨c | c, x⟩
  · simp [GG, Multiset.count_singleton]
  · simp [GG, Multiset.count_cons, Multiset.count_singleton, sub_eq_add_neg, neg_div]; exact add_comm _ _
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : G ℝ n → V →ₗ[ℂ] V} {dρ : MM n → V →ₗ[ℂ] V}
theorem finalA (X : Ext ℝ) {e₀ : Fin n → ℕ} {u₀ : Fin n → ℂ} (H : AMs ρ dρ (PrincipalSeriesSubmodule₂ (ch e₀ u₀))) :
    ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ), (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧
      (Antitone fun i => (a i).2) ∧ Invt e₀ u₀ (Finset.univ.val.map a) ∧ AMs ρ dρ (realStandardModule β a ε) := by
  classical
  obtain ⟨u, e, κ, T, iv, t, ⟨f, hf, f0⟩, na, an, hκ⟩ := exMax X H
  let A : Set (Adj n) := {p | Asc n u p.a}
  have ad (p : Adj n) (h : p.a.val + 1 < n) : adj p.a h = p := by
    obtain ⟨a, b, e⟩ := p; simp only [adj]; congr; exact e.symm
  have : Finite (Adj n) := .of_injective (fun p : Adj n => (p.a, p.b)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    cases h; rfl
  have s (p) (h : p ∈ A) : u p.a - u p.b = -(κ p.a : ℕ) ∧ Odd (κ p.a + (e p.a + e p.b)) := by
    rw [p.h]; exact ⟨(hκ _ h).1, (hκ _ h).2.1⟩
  obtain ⟨σ, s1, s2, T', t', zz, -⟩ := convAll (κ := fun p => κ p.a) X A (fun _ => (κ _).pos) (fun p a q b c => by
    have := p.h; have := q.h
    have c1 : p.a.val ≠ q.a := fun x => c (by rw [← ad p a.1, ← ad q b.1]; congr)
    have c2 : p.a.val ≠ q.a + 1 := fun x => na _ b (x ▸ a)
    have c3 : q.a.val ≠ p.a + 1 := fun x => na _ a (x ▸ b)
    simp only [AdjacentPairsDisjoint, ne_eq, Fin.ext_iff]; omega) s t (fun p a => ad p a.1 ▸ (hκ _ a).2.2) hf f0 A (Set.toFinite _) le_rfl
  obtain ⟨β, r, r1, r2, r3, r4⟩ := ex_blocks (n := n) na fun _ h => h.1
  let a (j : Fin β.r) : SymmetricPowerDeduction.RI × ℝ := if Asc n u (r j) then
    (.inr (κ (r j), ((u (r j) + u (r j + 1)) / 2).im), ((u (r j) + u (r j + 1)) / 2).re)
    else (.inl (decide (e (r j) % 2 = 1), (u (r j)).im), (u (r j)).re)
  have gd : Good ((fun i : Fin n => e i) ∘ σ) ((fun i : Fin n => u i) ∘ σ) A fun p => κ p.a := fun q x => by
    simp only [Function.comp, s1 q x]
    exact ⟨by linear_combination -(s q x).1, add_comm (e q.a) _ ▸ (s q x).2⟩
  have ceu (x : Fin n) : (InducingCharacterData β a (fun j => e (r j)) x).2 = u (σ x) ∧
      (InducingCharacterData β a (fun j => e (r j)) x).1 % 2 = e (σ x) % 2 := by
    have hx := (r4 x _).1 rfl
    by_cases h : Asc n u (r (β.blk x))
    · obtain ⟨k1, k2, -⟩ := hκ _ h
      have q := s1 (adj _ h.1) h
      rw [Nat.odd_iff] at k2
      simp only [InducingCharacterData, a, h, if_true, re_add_im]
      rcases hx with hx | ⟨-, hx⟩
      · rw [if_pos ⟨⟨_, h.1⟩, by rw [Fin.lt_def, hx]; simp, (r4 _ _).2 (.inr ⟨h, rfl⟩)⟩,
          show σ x = (adj _ h.1).b from (congrArg σ (Fin.ext hx)).trans q.1]
        exact ⟨by simp only [adj]; linear_combination k1 / 2, by simp only [adj]; omega⟩
      · rw [if_neg, show σ x = (adj _ h.1).a from (congrArg σ (Fin.ext hx)).trans q.2]
        · exact ⟨by simp only [adj]; linear_combination -k1 / 2, rfl⟩
        rintro ⟨b, l, e⟩
        have := (r4 _ _).1 e
        rw [Fin.lt_def] at l; omega
    · have hx : x.1 = r (β.blk x) := hx.resolve_right fun x => h x.1
      rw [s2 x fun p b => ⟨fun z => h (hx ▸ z ▸ b), fun z => r3 _ p.a (by rw [← hx, z, p.h]) b⟩]
      simp only [InducingCharacterData, a, h, if_false, re_add_im]
      rw [← hx]
      exact ⟨rfl, by by_cases o : e x % 2 = 1 <;> simp [o]; omega⟩
  have c (x : Fin n) (y : ℝ) (hy : y ≠ 0) : realInducingCharacter β a (fun j => e (r j)) x y = chR (e (σ x)) (u (σ x)) y := by
    rw [realInducingCharacter_eq_realCharacter]; exact realChar_congr_mod_two (ceu x).2 (ceu x).1 hy
  have E : realStandardModule β a (fun j => e (r j)) =
      PD ((fun i : Fin n => e i) ∘ σ) ((fun i : Fin n => u i) ∘ σ) A fun p => κ p.a := by
    rw [realStandardModule_eq_span, ← Submodule.span_eq (PD _ _ _ _)]
    congr 1; ext g
    rw [SetLike.mem_coe, mem_PD_iff gd]
    refine and_congr ⟨mem_prin_congr c, mem_prin_congr fun x y h => (c x y h).symm⟩ ⟨fun h q b => ?_, fun h x y k l q => ?_⟩
    · have e1 : q.a.val = r (β.blk q.a) := ((r4 _ _).1 rfl).resolve_right fun x => na _ x.1 (x.2 ▸ b)
      refine h _ _ _ q.lt ⟨((r4 _ _).2 (.inr ⟨e1 ▸ b, by rw [← e1, q.h]⟩)).symm, _, _, if_pos (e1 ▸ b), ?_⟩
      rw [← e1]
    · obtain ⟨q, c, w, v, rfl⟩ := q
      have e1 := (r4 x _).1 rfl; have e2 := (r4 y _).1 q.symm
      rw [Fin.lt_def] at l
      have e3 : x.1 = r (β.blk x) := by omega
      have e4 := e2.resolve_left (by omega)
      simp only [a, e4.1, if_true, Prod.mk.injEq, Sum.inr.injEq] at v
      rw [← v.1, ← e3]
      exact h ⟨x, y, by omega⟩ (show Asc n u x from e3 ▸ e4.1)
  have inv : Function.Involutive σ := fun x => by
    by_cases h : ∃ p ∈ A, x = p.a ∨ x = p.b
    · obtain ⟨p, hp, rfl | rfl⟩ := h
      · rw [(s1 p hp).1, (s1 p hp).2]
      · rw [(s1 p hp).2, (s1 p hp).1]
    · push_neg at h; rw [s2 x fun p hp => h p hp, s2 x fun p hp => h p hp]
  have a0 : ∀ j, Fintype.card (β.B j) = (a j).1.dim := fun j => by
    by_cases h : Asc n u (r j)
    · rw [Fintype.card_of_subtype {⟨r j, r1 j⟩, ⟨r j + 1, h.1⟩} fun x => by simp [r4, h, Fin.ext_iff]]
      simp [a, h, SymmetricPowerDeduction.RI.dim]
    · rw [Fintype.card_of_subtype {⟨r j, r1 j⟩} fun x => by simp [r4, h, Fin.ext_iff]]
      simp [a, h, SymmetricPowerDeduction.RI.dim]
  refine ⟨β, a, fun j => e (r j), a0, fun i j l => ?_, ⟨?_, fun z => ?_⟩, E ▸ ⟨T', t', zz⟩⟩
  · have q (j) : (a j).2 = cen n u (r j) := by
      simp only [a, cen]
      split_ifs with h h'
      · simp
      · obtain ⟨b, x, y⟩ := h'; exact absurd y (r3 j b x)
      · rfl
    simp only [q]; exact an _ _ (r2 l) (r1 j)
  · calc Finset.univ.val.map u₀ = Finset.univ.val.map (fun x : Fin n => u x) := iv.1.symm
      _ = Finset.univ.val.map ((fun x : Fin n => u x) ∘ Function.Involutive.toPerm σ inv) := by
        rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
      _ = Finset.univ.val.map (fun x => (InducingCharacterData β a (fun j => e (r j)) x).2) :=
        Multiset.map_congr rfl fun x _ => (ceu x).1.symm
      _ = _ := (infinitesimalCharacter_eq_exponents _ a0).symm
  · calc _ = ∑ i : Fin n, cls (u i) (e i) z := (iv.2 z).symm
      _ = ∑ i : Fin n, cls (u (σ i)) (e (σ i)) z :=
        (Equiv.sum_comp (Function.Involutive.toPerm σ inv) fun i : Fin n => cls (u i) (e i) z).symm
      _ = ∑ i, cls (InducingCharacterData β a (fun j => e (r j)) i).2 (InducingCharacterData β a (fun j => e (r j)) i).1 z := Finset.sum_congr rfl fun i _ => by
        have hp := (ceu i).2
        obtain ⟨j, hj⟩ : ∃ j : ℤ, (e (σ i) : ℤ) = (InducingCharacterData β a (fun j => e (r j)) i).1 + 2 * j :=
          ⟨((e (σ i) : ℤ) - (InducingCharacterData β a (fun j => e (r j)) i).1) / 2, by omega⟩
        have hj' : ((e (σ i) : ℕ) : ℂ) = ((InducingCharacterData β a (fun j => e (r j)) i).1 : ℕ) + 2 * (j : ℂ) := by exact_mod_cast hj
        exact class_eq_of_add_eq_add_even j (by rw [(ceu i).1, hj']; ring) z
      _ = _ := LocalHarmonicAnalysis.Lr.P.parity_count_EU_eq_PC _ a0 z
end InducedModule.StandardModuleInvariants
