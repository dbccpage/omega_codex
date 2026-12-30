import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SL2Algebra
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
section
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem quotientMapComposition_holds : QuotientMapComposition := by
  intro 𝕜 _ n H _ j W V P hP hW ⟨T, ⟨f₀, hf₀, hT⟩, hTP⟩
  refine ⟨P ⊓ W.comap T, lt_of_le_of_ne inf_le_left fun e => hT (?_), fun f hf => ?_, ?_⟩
  · have h : f₀ ∈ P ⊓ W.comap T := by rw [e]; exact hf₀
    exact h.2
  · obtain ⟨s1, s2, s3, s4⟩ := hP f hf.1
    obtain ⟨-, t2, t3⟩ := hTP f hf.1
    have hw : T f ∈ W := hf.2
    refine ⟨s1, s2, fun k hk => ⟨s3 k hk, ?_⟩, fun X => ⟨s4 X, ?_⟩⟩
    · have := W.add_mem (t2 k hk) ((hW _ hw).1 k hk)
      simpa using this
    · have := W.add_mem (t3 X) ((hW _ hw).2 X)
      simpa using this
  · rintro M ⟨A, ⟨f, hf, hA⟩, hAM⟩
    refine ⟨T ∘ₗ A, ⟨f, hf, fun h => hA ⟨(hAM f hf).1, h⟩⟩, fun y hy => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hAM y hy
    obtain ⟨t1, t2, t3⟩ := hTP _ a1
    refine ⟨t1, fun k hk => ?_, fun X => ?_⟩
    · have b : T (A (rt k y) - rt k (A y)) ∈ W := (a2 k hk).2
      have := W.add_mem b (t2 k hk)
      simpa [map_sub] using this
    · have b : T (A (lieDerivativeAlong (.id _) X y) - lieDerivativeAlong (.id _) X (A y)) ∈ W := (a3 X).2
      have := W.add_mem b (t3 X)
      simpa [map_sub] using this
end InducedModule
end
end
section
open Matrix Module Complex
open scoped ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.QuotientMapComposite
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n : ℕ}
def IsLieCompactModuleImage (P' P : Submodule ℂ (Fn n)) : Prop :=
  ∃ A : Fn n →ₗ[ℂ] Fn n, IsGKModuleMap (MonoidHom.id _) P' P A ∧ ∀ f ∈ P, ∃ f' ∈ P', A f' = f
theorem isLieCompactModuleMap_id₂ {P : Submodule ℂ (Fn n)} (hP : IsGK P) : IsGKModuleMap (MonoidHom.id _) P P LinearMap.id :=
  fun f hf => ⟨hf, fun _ _ => rfl, fun X g => hasDerivAt_lD_of_smoothG (hP f hf).1 X g⟩
theorem IsLieCompactModuleImage.refl {P : Submodule ℂ (Fn n)} (hP : IsGK P) : IsLieCompactModuleImage P P :=
  ⟨LinearMap.id, isLieCompactModuleMap_id₂ hP, fun f hf => ⟨f, hf, rfl⟩⟩
theorem lie_map {P P' : Submodule ℂ (Fn n)} {A} (h : IsGKModuleMap (MonoidHom.id _) P' P A) {f} (hf : f ∈ P') (X) :
    lieDerivativeAlong (MonoidHom.id _) X (A f) = A (lieDerivativeAlong (MonoidHom.id _) X f) :=
  funext fun g => ((h f hf).2.2 X g).deriv
theorem IsLieCompactModuleImage.trans {P P' P'' : Submodule ℂ (Fn n)} (hP' : IsGK P') (h : IsLieCompactModuleImage P'' P') (h' : IsLieCompactModuleImage P' P) : IsLieCompactModuleImage P'' P := by
  obtain ⟨B, b, bs⟩ := h
  obtain ⟨A, a, as⟩ := h'
  refine ⟨A ∘ₗ B, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := b f hf
    obtain ⟨a1, a2, a3⟩ := a _ b1
    refine ⟨a1, fun k hk => ?_, fun X g => ?_⟩
    · simp only [LinearMap.comp_apply]; rw [b2 k hk]; exact a2 k hk
    · simp only [LinearMap.comp_apply]
      rw [← lie_map b hf]
      exact a3 X g
  · obtain ⟨y, hy, rfl⟩ := as f hf
    obtain ⟨z, hz, rfl⟩ := bs y hy
    exact ⟨z, hz, rfl⟩
theorem sur_of_isHom_of_surjective {P' P : Submodule ℂ (Fn n)} (hP' : IsGK P') (hP : IsGK P) {A : P' →ₗ[ℂ] P} (h : IsHom hP' hP A)
    (s : Function.Surjective A) : IsLieCompactModuleImage P' P := by
  obtain ⟨B, hB⟩ := (P.subtype ∘ₗ A).exists_extend
  have b (w : P') : B w.1 = (A w).1 := LinearMap.congr_fun hB w
  refine ⟨B, fun f hf => ?_, fun f hf => ?_⟩
  · have b0 : B f = _ := b ⟨f, hf⟩
    refine ⟨b0 ▸ (A ⟨f, hf⟩).2, fun k hk => ?_, fun X g => ?_⟩
    · rw [show B (rt k f) = _ from b (RR hP' ⟨k, hk⟩ ⟨f, hf⟩), h.1, b0]; rfl
    · rw [show B (lieDerivativeAlong _ X f) = _ from b (DD hP' X ⟨f, hf⟩), h.2, b0]
      exact hasDerivAt_lD_of_smoothG (hP _ (A ⟨f, hf⟩).2).1 X g
  · obtain ⟨w, hw⟩ := s ⟨f, hf⟩
    exact ⟨w.1, w.2, by rw [b, hw]⟩
theorem sur_of_comp_cjG {P P' Q Q' : Submodule ℂ (Fn n)} (h1 : ∀ f ∈ Q', f ∘ cjG ∈ P') (h2 : ∀ f ∈ P, f ∘ cjG ∈ Q)
    (h3 : ∀ f ∈ Q, f ∘ cjG ∈ P) (h4 : ∀ f ∈ P', f ∘ cjG ∈ Q') (h : IsLieCompactModuleImage P' P) : IsLieCompactModuleImage Q' Q := by
  obtain ⟨A, a, as⟩ := h
  let C : Fn n →ₗ[ℂ] Fn n := LinearMap.funLeft ℂ ℂ cjG
  have cc : ∀ f, C (C f) = f := fun f => funext fun g => congrArg f (conjGL_conjGL₃ g)
  refine ⟨C ∘ₗ A ∘ₗ C, fun y hy => ⟨h2 _ (a _ (h1 y hy)).1, fun k hk => funext fun g => ?_, fun X g => ?_⟩, fun f hf => ?_⟩
  · show A (rt k y ∘ cjG) (cjG g) = A (y ∘ cjG) (cjG (g * k))
    rw [map_mul, show rt k y ∘ cjG = rt (cjG k) (y ∘ cjG) from funext fun x => by simp [rt, conjGL_conjGL₃],
      (a _ (h1 y hy)).2.1 _ (conjGL_mem_unitaryMaximalCompact hk)]; rfl
  · obtain ⟨Y, hY⟩ := exists_conjGL_expG_eq X
    show HasDerivAt (fun t => A (y ∘ cjG) (cjG _)) (A (lieDerivativeAlong (MonoidHom.id _) X y ∘ cjG) (cjG g)) 0
    simp only [map_mul, MonoidHom.id_apply, hY]
    rw [show lieDerivativeAlong (MonoidHom.id _) X y ∘ cjG = lieDerivativeAlong (MonoidHom.id _) Y (y ∘ cjG) from funext fun x => by simp [lieDerivativeAlong, ← hY, conjGL_conjGL₃]]
    exact (a _ (h1 y hy)).2.2 Y _
  · obtain ⟨y, hy, e⟩ := as _ (h3 f hf)
    refine ⟨_, h4 y hy, ?_⟩
    show C (A (C (C y))) = f
    rw [cc, e]; exact cc f
theorem comp_cjG_mem_PR {k k' : Fin n → ℤ} {u : Fin n → ℂ} (e : ∀ a, k' a = -k a) :
    ∀ f ∈ PrincipalSeriesSubmodule₂ (ch k u), f ∘ cjG ∈ PrincipalSeriesSubmodule₂ (ch k' u) :=
  fun _ hf => mem_prin_congr (fun i x hx => by simp [ch, chC_conj _ _ hx, e]) (comp_cjG_mem_prin hf)
variable {i j : Fin n} {k : Fin n → ℤ} {u : Fin n → ℂ}
theorem sw0 (ij : i.val + 1 = j.val) {r : ℕ} (hr : (k i : ℂ) - k j = r) (hu : (u i).re ≤ (u j).re)
    (hu' : (u j).re < (u i).re + 1) : IsLieCompactModuleImage (PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j))) (PrincipalSeriesSubmodule₂ (ch k u)) := by
  have hE : Ext ℂ := LocalHarmonicAnalysis.Lr.ext
  have ne : i ≠ j := by grind
  by_cases hx : ∀ N : ℕ, u j - u i + r / 2 + N ≠ 0
  swap
  · push Not at hx
    obtain ⟨N, hN⟩ := hx
    have := congrArg re hN
    simp at this
    have r0 : (r : ℝ) = 0 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have N0 : (N : ℝ) = 0 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    obtain rfl : r = 0 := by exact_mod_cast r0
    obtain rfl : N = 0 := by exact_mod_cast N0
    have e1 : k i = k j := by exact_mod_cast (by simpa [sub_eq_zero] using hr : (k i : ℂ) = k j)
    have e2 : u j = u i := by simpa [sub_eq_zero] using hN
    rw [funext (Equiv.apply_swap_eq_self e1) (f := k ∘ _), funext (Equiv.apply_swap_eq_self e2.symm) (f := u ∘ _)]
    exact IsLieCompactModuleImage.refl (gk _)
  obtain ⟨A, a, b⟩ := opA hE ij (k' := k ∘ Equiv.swap i j) (u' := u ∘ Equiv.swap i j) hr
    (fun a h h' => ⟨swp k a h h', swp u a h h'⟩) (by simp) (by simp) (by simp) (by simp) rfl hx
  refine sur_of_isHom_of_surjective (gk _) (gk _) a fun f => ?_
  obtain ⟨N, hN⟩ := exists_leftRootOperator_pow_coeff_eq_zero (gk _) ne.symm ev f
  refine b _ _ hN fun m _ => cc_ne hx r m fun s' _ e' => ?_
  have := congrArg re e'
  simp at this
  linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r), (Nat.cast_nonneg s' : (0 : ℝ) ≤ s')]
theorem sw1 (ij : i.val + 1 = j.val) (hu : (u i).re ≤ (u j).re) (hu' : (u j).re < (u i).re + 1) :
    IsLieCompactModuleImage (PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j))) (PrincipalSeriesSubmodule₂ (ch k u)) := by
  rcases le_total (k j) (k i) with l | l
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 l)
    exact sw0 ij (by exact_mod_cast hr) hu hu'
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 l)
    have hr' : ((-k) i : ℂ) - (-k) j = r := by
      have : (k j : ℂ) - k i = r := by exact_mod_cast hr
      simp [← this]; ring
    exact sur_of_comp_cjG (comp_cjG_mem_PR (k := k ∘ Equiv.swap i j) (k' := (-k) ∘ Equiv.swap i j) (by simp)) (comp_cjG_mem_PR (k := -k) (k' := k) (by simp))
      (comp_cjG_mem_PR (k := k) (k' := -k) (by simp)) (comp_cjG_mem_PR (k := (-k) ∘ Equiv.swap i j) (k' := k ∘ Equiv.swap i j) (by simp))
      (sw0 ij hr' hu hu')
end InducedModule.QuotientMapComposite
end
end
section
open Matrix Module Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.QuotientMapComposite
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n : ℕ}
theorem map_to_quotient_of_surjection {N P P' : Submodule ℂ (Fn n)} (hN : N < P) (h : IsLieCompactModuleImage P' P) : HasNonzeroMapToQuotient N P P' := by
  obtain ⟨A, a, s⟩ := h
  obtain ⟨f, hf, hn⟩ := SetLike.exists_of_lt hN
  obtain ⟨f', hf', rfl⟩ := s f hf
  refine ⟨A, ⟨f', hf', hn⟩, fun y hy => ⟨(a y hy).1, fun k hk => ?_, fun X => ?_⟩⟩
  · rw [(a y hy).2.1 k hk]; simp
  · rw [lie_map a hy X]; simp
theorem swap_lt {i j p q : Fin n} (ij : i.val + 1 = j.val) (h : p < q) (ne : ¬(p = i ∧ q = j)) :
    Equiv.swap i j p < Equiv.swap i j q := by
  have h' := Fin.lt_def.1 h
  rw [Fin.lt_def]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
theorem anti (g : Fin n → ℝ) (h : ∀ i j : Fin n, i.val + 1 = j.val → g j ≤ g i) : Antitone g := by
  rcases n with _ | n
  · exact fun a => a.elim0
  · exact Fin.antitone_iff_succ_le.2 fun i => h _ _ (by simp)
end InducedModule.QuotientMapComposite
namespace InducedModule
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E QuotientMapComposite
theorem t5C : T5C := by
  intro n a ha N hN hG
  let S : Set (Equiv.Perm (Fin n)) := {σ | IsLieCompactModuleImage (PrincipalSeriesSubmodule₂ fun i => chC (a (σ i)).1 (a (σ i)).2) (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) ∧
    ∀ i j, i < j → (a (σ j)).2.re < (a (σ i)).2.re + 1}
  obtain ⟨σ, ⟨hs, hp⟩, mn⟩ := Set.exists_min_image S (fun σ => ∑ x : Fin n, (x : ℝ) * (a (σ x)).2.re) S.toFinite
    ⟨1, IsLieCompactModuleImage.refl (gk _), ha⟩
  have key : ∀ i j : Fin n, i.val + 1 = j.val → (a (σ j)).2.re ≤ (a (σ i)).2.re := fun i j ij => not_lt.1 fun l => by
    have ij' : i < j := Fin.lt_def.2 (by omega)
    have s1 := sum_swap ij fun x => (a (σ x)).2.re
    have h1 : IsLieCompactModuleImage (PrincipalSeriesSubmodule₂ fun x => chC (a ((σ * Equiv.swap i j) x)).1 (a ((σ * Equiv.swap i j) x)).2) (PrincipalSeriesSubmodule₂ fun x => chC (a x).1 (a x).2) :=
      IsLieCompactModuleImage.trans (gk _) (sw1 (k := fun x => (a (σ x)).1) (u := fun x => (a (σ x)).2) ij l.le (hp i j ij')) hs
    have h2 : ∀ p q, p < q → (a ((σ * Equiv.swap i j) q)).2.re < (a ((σ * Equiv.swap i j) p)).2.re + 1 := fun p q pq => by
      by_cases e : p = i ∧ q = j
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        linarith
      · exact hp _ _ (swap_lt ij pq e)
    have := mn (σ * Equiv.swap i j) ⟨h1, h2⟩
    simp only [Equiv.Perm.mul_apply, s1] at this
    linarith
  have mu : Finset.univ.val.map a = Finset.univ.val.map (fun i => a (σ i)) := by
    calc _ = (Finset.univ.val.map σ).map a := by rw [Multiset.map_univ_val_equiv]
      _ = _ := by rw [Multiset.map_map]; rfl
  refine ⟨fun i => a (σ i), anti _ key, mu, ?_⟩
  rw [span_principalSeriesKFinite]
  exact map_to_quotient_of_surjection hN hs
end InducedModule
end
end
