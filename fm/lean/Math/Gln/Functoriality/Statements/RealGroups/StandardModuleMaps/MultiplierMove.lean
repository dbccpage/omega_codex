import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.StandardModuleInvariants
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def IsGKMapToModule (ρ : G ℝ n → V →ₗ[ℂ] V) (dρ : MM n → V →ₗ[ℂ] V) (P : Submodule ℂ (Fn n)) (T : Fn n →ₗ[ℂ] V) : Prop :=
  ∀ f ∈ P, (∀ k ∈ MaximalCompactGL ℝ n, T (rt k f) = ρ k (T f)) ∧ ∀ Y, T (lD Y f) = dρ Y (T f)
def AMs (ρ : G ℝ n → V →ₗ[ℂ] V) (dρ : MM n → V →ₗ[ℂ] V) (P : Submodule ℂ (Fn n)) : Prop :=
  ∃ T, IsGKMapToModule ρ dρ P T ∧ ∃ f ∈ P, T f ≠ 0
def KillsBoundedWeights (q : Adj n) (k : ℕ) (P : Submodule ℂ (Fn n)) (T : Fn n →ₗ[ℂ] V) : Prop :=
  ∀ h ∈ P, (∀ m : ℤ, k < |m| → Van q m h) → T h = 0
variable {ρ : G ℝ n → V →ₗ[ℂ] V} {dρ : MM n → V →ₗ[ℂ] V}
variable {p : Adj n} {f f' h : G ℝ n → ℂ} {e e' : Fin n → ℕ} {u u' : Fin n → ℂ} {c : ℤ → ℂ}
theorem mvA (X : Ext ℝ) (hs : AdjacentFourierRelation p e e' c) (hu : AdjacentExponentRelation p u u') {P P' : Submodule ℂ (Fn n)} (le : P ≤ PrincipalSeriesSubmodule₂ (ch e u))
    (le' : P' ≤ PrincipalSeriesSubmodule₂ (ch e' u')) (gk : IsGK P) (gk' : IsGK P')
    (hP : ∀ f' ∈ P', ∀ f ∈ PrincipalSeriesSubmodule₂ (ch e u), Gr p c f' f → f ∈ P)
    (hP' : ∀ f ∈ P, ∀ f' ∈ PrincipalSeriesSubmodule₂ (ch e' u'), Gr p (fun m => (c m)⁻¹) f f' → f' ∈ P')
    {T : Fn n →ₗ[ℂ] V} (hT : IsGKMapToModule ρ dρ P T)
    (kill : ∀ f' ∈ P', ∀ h ∈ P, (∀ m, (d1 c (u p.a - u p.b) (u' p.a - u' p.b) m = 0 ∨ Van p (m - 2) f') →
      (d2 c (u p.a - u p.b) (u' p.a - u' p.b) m = 0 ∨ Van p (m + 2) f') → Van p m h) → T h = 0) :
    ∃ T', IsGKMapToModule ρ dρ P' T' ∧ (∀ f' ∈ P', ∃ f ∈ P, Gr p c f' f ∧ T' f' = T f) ∧
      (∀ f ∈ P, (∀ m, c m = 0 → Van p m f) → ∃ f' ∈ P', T' f' = T f) ∧
      ((∀ h ∈ P, (∀ m, c m ≠ 0 → Van p m h) → T h = 0) → ∀ f ∈ P, ∃ f' ∈ P', T' f' = T f) := by
  choose N N1 N2 _ using fun x : P' => ex_Gr (u := u) X hs (le' x.2)
  let L : P' →ₗ[ℂ] Fn n :=
    { toFun := N
      map_add' := fun x y => gr_uniq (N1 _) (add_mem (N1 _) (N1 _)) (N2 _) fun m k hk => by
        rw [Fc_add_of_smooth (N1 _).1 (N1 _).1, N2 _ m k hk, N2 _ m k hk, Submodule.coe_add, Fc_add_of_smooth (le' x.2).1 (le' y.2).1, mul_add]
      map_smul' := fun a x => gr_uniq (N1 _) (Submodule.smul_mem _ _ (N1 _)) (N2 _) fun m k hk => by
        rw [Fc_const_smul, N2 _ m k hk, Submodule.coe_smul, Fc_const_smul, mul_left_comm]; rfl }
  obtain ⟨L', hL⟩ := L.exists_extend
  have a (f') (h : f' ∈ P') : L' f' = N ⟨f', h⟩ := LinearMap.congr_fun hL ⟨f', h⟩
  have b (f') (h : f' ∈ P') : L' f' ∈ P ∧ Gr p c f' (L' f') := by
    rw [a f' h]; exact ⟨hP _ h _ (N1 _) (N2 _), N2 _⟩
  have bk (f) (hf : f ∈ P) : ∃ f' ∈ P', ∀ m, ∀ k ∈ MaximalCompactGL ℝ n, Fc p m (L' f') k = c m * (c m)⁻¹ * Fc p m f k := by
    obtain ⟨f', a, g, -⟩ := ex_Gr (u := u') X hs.inv (le hf)
    have := hP' f hf f' a g
    exact ⟨f', this, fun m k hk => by rw [(b f' this).2 m k hk, g m k hk, mul_assoc]⟩
  refine ⟨T ∘ₗ L', fun f' h => ⟨fun k hk => ?_, fun Y => ?_⟩,
    fun f' h => ⟨_, (b f' h).1, (b f' h).2, rfl⟩, fun f hf v => ?_, fun k0 f hf => ?_⟩
  · have h' := (gk' f' h).2.2.1 k hk
    have : L' (rt k f') = rt k (L' f') := gr_uniq (le (b _ h').1) (rightTranslate_mem_principalSeriesKFinite (le (b _ h).1) hk) (b _ h').2 fun m x hx => by
      simpa only [Fc, rt, mul_assoc] using (b _ h).2 m _ (mul_mem hx hk)
    rw [LinearMap.comp_apply, this]; exact (hT _ (b f' h).1).1 k hk
  · have h' := (gk' f' h).2.2.2 Y
    have := kill f' h _ (sub_mem ((gk _ (b _ h).1).2.2.2 Y) (b _ h').1)
      (gr_lie hu (le' h) (le (b _ h).1) (le (b _ h').1).1 Y (b _ h).2 (b _ h').2)
    rw [map_sub, sub_eq_zero] at this
    simp only [LinearMap.comp_apply, ← this]
    exact (hT _ (b f' h).1).2 Y
  · obtain ⟨f', a, g⟩ := bk f hf
    refine ⟨f', a, congrArg T (sub_eq_zero.1 (van_zero (p := p) (le (sub_mem (b _ a).1 hf)) fun m k hk => ?_))⟩
    rw [Fc_sub_of_smooth (le (b _ a).1).1 (le hf).1, g m k hk]
    by_cases z : c m = 0
    · simp [v m z k hk]
    · simp [z]
  · obtain ⟨f', a, g⟩ := bk f hf
    refine ⟨f', a, sub_eq_zero.1 ((map_sub T _ _).symm.trans (k0 _ (sub_mem (b _ a).1 hf) fun m z k hk => ?_))⟩
    rw [Fc_sub_of_smooth (le (b _ a).1).1 (le hf).1, g m k hk]; simp [z]
end InducedModule.StandardModuleInvariants
