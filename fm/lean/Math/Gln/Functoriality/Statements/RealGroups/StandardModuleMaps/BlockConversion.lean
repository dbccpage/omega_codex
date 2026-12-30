import Gln.Functoriality.Statements.RealGroups.StandardModuleMaps.MultiplierMove
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.StandardModuleInvariants
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ρ : G ℝ n → V →ₗ[ℂ] V} {dρ : MM n → V →ₗ[ℂ] V}
variable {p : Adj n} {f f' h : G ℝ n → ℂ} {e e' : Fin n → ℕ} {u u' : Fin n → ℂ} {T : Fn n →ₗ[ℂ] V} {k : ℕ}
variable {D : Set (Adj n)} {κ : Adj n → ℕ}
theorem r1A (X : Ext ℝ) (se : Sw p e e') (su : Sw p u u') (l : ¬ IsLinkedParameterPair (u p.a) (u p.b) (e p.a + e p.b))
    (H : AMs ρ dρ (PrincipalSeriesSubmodule₂ (ch e u))) : AMs ρ dρ (PrincipalSeriesSubmodule₂ (ch e' u')) := by
  obtain ⟨T, hT, f, hf, f0⟩ := H
  have ε : e p.b + e' p.b = e p.a + e p.b := by rw [se.b, add_comm]
  have a (j : ℕ) (h : Even (j + (e p.a + e p.b))) : j + 1 - (u p.a - u p.b) ≠ 0 := fun z =>
    l ⟨j + 1, by omega, by push_cast; linear_combination -z, by grind⟩
  have b (j : ℕ) (h : Even (j + (e p.a + e p.b))) : j + 1 + (u p.a - u p.b) ≠ 0 := fun z =>
    l ⟨-(j + 1), by omega, by push_cast; linear_combination z, by grind⟩
  have d (m : ℤ) (h : Even (m + (e p.a + e p.b : ℕ))) := cc_d1 (d := DD (u p.a - u p.b)) h fun j q =>
    DD_add_two_mul (b j (by grind)) (a j (by grind))
  obtain ⟨T', t, -, -, s⟩ := mvA X (se.sy (DD (u p.a - u p.b))) su.su le_rfl le_rfl isGK_PR isGK_PR (fun _ _ _ a _ => a)
    (fun _ _ _ a _ => a) hT fun f' _ h hh v => by
      rw [van_zero (p := p) hh fun m => van_par hh fun q => v m (.inl ?_) (.inl ?_), map_zero]
      · rw [su.neg, ε, d m q]
      · rw [su.neg, ε, d2_d1, d _ (by grind)]
  obtain ⟨f', a', b'⟩ := s (fun h hh v => by
    rw [van_zero (p := p) hh fun m => van_par hh fun q => v m (ε ▸ cc_ne q (stepTwoProduct_ne_zero a _ (by grind))), map_zero]) f hf
  exact ⟨T', t, f', a', b' ▸ f0⟩
theorem r2A (X : Ext ℝ) (se : Sw p e e') (su : Sw p u u') (s : u p.a - u p.b = -k) (o : Odd (k + (e p.a + e p.b)))
    (hT : IsGKMapToModule ρ dρ (PrincipalSeriesSubmodule₂ (ch e u)) T) :
    AMs ρ dρ (PrincipalSeriesSubmodule₂ (ch e' u')) ∨ KillsBoundedWeights p k (PrincipalSeriesSubmodule₂ (ch e u)) T := by
  have ε : e p.b + e' p.b = e p.a + e p.b := by rw [se.b, add_comm]
  let D (j : ℕ) := if j ≤ k then DD (u p.a - u p.b) j else 0
  have d (m : ℤ) (h : Even (m + (e p.a + e p.b : ℕ))) := cc_d1 (d := D) (s := u p.a - u p.b) h fun j q => by
    simp only [D]
    split_ifs with a b b
    · exact asc_rel s (by omega)
    · omega
    · obtain rfl : k = j + 1 := by grind
      simp [s]
    · simp
  obtain ⟨T', t, -, s', -⟩ := mvA X (se.sy D) su.su le_rfl le_rfl isGK_PR isGK_PR (fun _ _ _ a _ => a)
    (fun _ _ _ a _ => a) hT fun f' _ h hh v => by
      rw [van_zero (p := p) hh fun m => van_par hh fun q => v m (.inl ?_) (.inl ?_), map_zero]
      · rw [su.neg, ε, d m q]
      · rw [su.neg, ε, d2_d1, d _ (by grind)]
  refine or_iff_not_imp_left.2 fun c h hh v => by_contra fun z => ?_
  obtain ⟨f', a', b'⟩ := s' h hh fun m z => van_par hh fun q => v m (by_contra fun w =>
    cc_ne q (by simp only [D]; rw [if_pos (by grind)]; exact stepTwoProduct_ne_zero (ε := m.natAbs) (fun j _ => asc_ne s j) _ ⟨_, rfl⟩) (ε ▸ z))
  exact c ⟨T', t, f', a', b' ▸ z⟩
theorem abstractMap_flip (X : Ext ℝ) (off : ∀ c, c ≠ p.a → c ≠ p.b → e c = e' c) (ea : e' p.a = e p.a + 1) (eb : e' p.b = e p.b + 1)
    (s : u p.a - u p.b = -k) (o : Odd (k + (e p.a + e p.b))) (hT : IsGKMapToModule ρ dρ (PrincipalSeriesSubmodule₂ (ch e u)) T)
    (K : KillsBoundedWeights p k (PrincipalSeriesSubmodule₂ (ch e u)) T) (hf : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) (f0 : T f ≠ 0) : AMs ρ dρ (PrincipalSeriesSubmodule₂ (ch e' u)) := by
  let c (m : ℤ) : ℂ := if k < m then 1 else if m < -k then -1 else 0
  obtain ⟨T', t, -, -, s'⟩ := mvA (c := c) (p := p) (u' := u) (e' := e') X ⟨off, by rw [ea, eb]; grind, fun m => by
    rw [eb, Odd.neg_one_pow (by grind)]; simp only [c]; split_ifs <;> first | omega | simp⟩
    ⟨fun _ _ _ => rfl, rfl⟩ le_rfl le_rfl isGK_PR isGK_PR (fun _ _ _ a _ => a)
    (fun _ _ _ a _ => a) hT fun f' _ h hh v => K h hh fun m l => van_par hh fun q => v m (.inl (by
      by_cases z : m = k + 1
      · simp [d1, s, z]
      · simp only [d1, c]; split_ifs <;> grind)) (.inl (by
      by_cases z : m = -k - 1
      · simp [d2, s, z]
      · simp only [d2, c]; split_ifs <;> grind))
  obtain ⟨f', a', b'⟩ := s' (fun h hh v => K h hh fun m l => v m (by
    simp only [c]; split_ifs <;> grind)) f hf
  exact ⟨T', t, f', a', b' ▸ f0⟩
theorem abstractMap_blockConversion (X : Ext ℝ) (se : Sw p e e') (su : Sw p u u') (s : u p.a - u p.b = -κ p) (o : Odd (κ p + (e p.a + e p.b)))
    (k0 : 0 < κ p) (g : Good e u D κ) (g' : Good e' u' (insert p D) κ) (cm : ∀ q ∈ D, RotationsCommute q p)
    (hT : IsGKMapToModule ρ dρ (PD e u D κ) T) (K : KillsBoundedWeights p (κ p) (PD e u D κ) T) (hf : f ∈ PD e u D κ) (f0 : T f ≠ 0) :
    ∃ T', IsGKMapToModule ρ dρ (PD e' u' (insert p D) κ) T' ∧ (∃ f ∈ PD e' u' (insert p D) κ, T' f ≠ 0) ∧
      ∀ q k, RotationsCommute q p → KillsBoundedWeights q k (PD e u D κ) T → KillsBoundedWeights q k (PD e' u' (insert p D) κ) T' := by
  have ε : e p.b + e' p.b = e p.a + e p.b := by rw [se.b, add_comm]
  let d (j : ℕ) := if j ≤ κ p then 0 else DD (u p.a - u p.b) j
  have hd (m : ℤ) (h : Even (m + (e p.a + e p.b : ℕ))) (x : |m - 1| ≠ κ p) :=
    cc_d1 (d := d) (s := u p.a - u p.b) h fun j q => by
      simp only [d]
      split_ifs with a b b
      · simp
      · omega
      · grind
      · exact asc_rel s (by omega)
  obtain ⟨T', t, s1, -, s2⟩ := mvA X (se.sy d) su.su (P := PD e u D κ) (P' := PD e' u' (insert p D) κ) (fun _ a => a.1)
    (fun _ a => a.1) (isGK_PD g) (isGK_PD g')
    (fun f' a f b G => ⟨b, fun q x m y => gr_van X (se.sy d) a.1 b G (cm q x) (a.2 q (.inr x) m y)⟩)
    (fun f a f' b G => ⟨b, fun q x m y => x.elim (by
      rintro rfl k hk; rw [G m k hk]; simp [cc, d, show m.natAbs ≤ κ q by grind])
      fun x => gr_van X (se.sy d).inv a.1 b G (cm q x) (a.2 q x m y)⟩) hT
    fun f' a h hh v => K h hh fun m l => van_par hh.1 fun q => v m (by
      by_cases z : m = κ p + 1
      · exact .inr (a.2 p (.inl rfl) _ (by grind))
      · left; rw [su.neg, ε, hd m q (by grind)]) (by
      by_cases z : m = -κ p - 1
      · exact .inr (a.2 p (.inl rfl) _ (by grind))
      · left; rw [su.neg, ε, d2_d1, hd _ (by grind) (by grind)])
  obtain ⟨f', a', b'⟩ := s2 (fun h hh v => K h hh fun m l => van_par hh.1 fun q => v m (ε ▸ cc_ne q (by
    simp only [d]; rw [if_neg (by grind)]; exact stepTwoProduct_ne_zero (ε := m.natAbs) (fun j _ => asc_ne s j) _ ⟨_, rfl⟩))) f hf
  refine ⟨T', t, ⟨f', a', b' ▸ f0⟩, fun q k c K h hh v => ?_⟩
  obtain ⟨f, a, G, b⟩ := s1 h hh
  exact b ▸ K f a fun m l => gr_van X (se.sy d) hh.1 a.1 G c (v m l)
theorem convAll (X : Ext ℝ) (A : Set (Adj n)) (k0 : ∀ p, 0 < κ p) (dj : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → AdjacentPairsDisjoint p q)
    (s : ∀ p ∈ A, u p.a - u p.b = -κ p ∧ Odd (κ p + (e p.a + e p.b)))
    (hT : IsGKMapToModule ρ dρ (PrincipalSeriesSubmodule₂ (ch e u)) T) (K : ∀ p ∈ A, KillsBoundedWeights p (κ p) (PrincipalSeriesSubmodule₂ (ch e u)) T) (hf : f ∈ PrincipalSeriesSubmodule₂ (ch e u))
    (f0 : T f ≠ 0) (D : Set (Adj n)) (fin : D.Finite) : D ⊆ A → ∃ σ : Fin n → Fin n,
      (∀ p ∈ D, σ p.a = p.b ∧ σ p.b = p.a) ∧ (∀ c, (∀ p ∈ D, c ≠ p.a ∧ c ≠ p.b) → σ c = c) ∧
      ∃ T', IsGKMapToModule ρ dρ (PD (e ∘ σ) (u ∘ σ) D κ) T' ∧ (∃ f ∈ PD (e ∘ σ) (u ∘ σ) D κ, T' f ≠ 0) ∧
        ∀ q ∈ A, q ∉ D → KillsBoundedWeights q (κ q) (PD (e ∘ σ) (u ∘ σ) D κ) T' := by
  have gd {D σ} (sub : D ⊆ A) (a : ∀ p ∈ D, σ p.a = p.b ∧ σ p.b = p.a) : Good (e ∘ σ) (u ∘ σ) D κ := fun q x => by
    simp only [Function.comp, a q x]
    exact ⟨by linear_combination -(s q (sub x)).1, add_comm (e q.a) _ ▸ (s q (sub x)).2⟩
  induction D, fin using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨id, by simp, by simp, T, fun f a => hT f a.1, ⟨f, ⟨hf, by simp⟩, f0⟩,
      fun q a _ h b => K q a h b.1⟩
  | @insert p D np _ ih =>
    intro sub
    have sub' : D ⊆ A := fun x a => sub (.inr a)
    have pA : p ∈ A := sub (.inl rfl)
    obtain ⟨σ, a, b, T', t, ⟨f', c, d⟩, K'⟩ := ih sub'
    have j (q) (x : q ∈ D) : AdjacentPairsDisjoint q p := dj q (sub' x) p pA fun z => np (z ▸ x)
    have sa := b p.a fun q x => ⟨(j q x).1.symm, (j q x).2.2.1.symm⟩
    have sb := b p.b fun q x => ⟨(j q x).2.1.symm, (j q x).2.2.2.symm⟩
    have a' : ∀ q ∈ insert p D, (σ ∘ Equiv.swap p.a p.b) q.a = q.b ∧ (σ ∘ Equiv.swap p.a p.b) q.b = q.a := by
      rintro q (rfl | x)
      · simp [sa, sb]
      · obtain ⟨j1, j2, j3, j4⟩ := j q x
        simp [Equiv.swap_apply_of_ne_of_ne, a q x, *]
    have sw {α : Type} (v : Fin n → α) : Sw p (v ∘ σ) (v ∘ σ ∘ Equiv.swap p.a p.b) :=
      ⟨fun c x y => by simp [Equiv.swap_apply_of_ne_of_ne x y], by simp, by simp⟩
    obtain ⟨T₂, t₂, z, K₂⟩ := abstractMap_blockConversion X (sw e) (sw u) (by simpa [sa, sb] using (s p pA).1) (by simpa [sa, sb] using (s p pA).2)
      (k0 p) (gd sub' a) (gd sub a') (fun q x => (j q x).cm) t (K' p pA np) c d
    refine ⟨σ ∘ Equiv.swap p.a p.b, a', fun c x => ?_, T₂, t₂, z, fun q x y =>
      K₂ q _ (dj q x p pA fun z => y (.inl z)).cm (K' q x fun z => y (.inr z))⟩
    rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (x p (.inl rfl)).1 (x p (.inl rfl)).2, b c fun q y => x q (.inr y)]
end InducedModule.StandardModuleInvariants
