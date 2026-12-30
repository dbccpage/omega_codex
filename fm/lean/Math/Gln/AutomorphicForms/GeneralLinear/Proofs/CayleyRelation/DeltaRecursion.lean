import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyDeltaRecursion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem tfD (hDs : DeterminantOperators.DeterminantOperatorSmoothCommute) (σ : k →+* ℂ) {b : (Fin (n * n) → EE k) → ℂ} (hb : IsArchimedeanTestFunction₂ b) : IsArchimedeanTestFunction₂ (Dsg σ b) := by
  have hD := hDs k n σ b hb.1
  exact ⟨hD.1, hb.2.1.of_isClosed_subset (isClosed_tsupport _) hD.2.1, hD.2.1.trans hb.2.2⟩

variable [AdeleTopologyProperties k]

theorem two (hDs : DeterminantOperators.DeterminantOperatorSmoothCommute) (hstep : CayleyRelation.St_step) (M : (Ad k)ˣ) (Φ : G k n → ℂ) (l : (k →+* ℂ) → Multiset ℂ) (hΦ : Continuous Φ) (hW : HasWeakInfinitesimalCharacter Φ l) (s : ℂ) (σ : k →+* ℂ) (t : (k →+* ℂ) → ℕ) (ht : t σ = 0)
    {b : (Fin (n * n) → EE k) → ℂ} (hb : IsArchimedeanTestFunction₂ b) : A1 M (Dsg σ (Dsg σ b)) Φ (s + ((n : ℂ) - 1) / 2) t =
      ((l σ).map fun z => (s - 1 + z) * (s - 2 + z)).prod * A1 M b Φ (s + ((n : ℂ) - 1) / 2) (t + Pi.single σ 1 + Pi.single σ 1) := by
  rw [hstep k n σ M Φ l t _ _ hΦ hW (tfD hDs σ hb), hstep k n σ M Φ l (t + Pi.single σ 1) _ _ hΦ hW hb, Multiset.prod_map_mul]
  have e1 : ((l σ).map fun z => z + (s + ((n : ℂ) - 1) / 2) - (t σ : ℕ) - ((n : ℂ) + 1) / 2) = (l σ).map fun z => s - 1 + z := by
    apply Multiset.map_congr rfl; intro z _; rw [ht]; push_cast; ring
  have e2 : ((l σ).map fun z => z + (s + ((n : ℂ) - 1) / 2) - (((t + Pi.single σ 1 : (k →+* ℂ) → ℕ) σ : ℕ) : ℂ) - ((n : ℂ) + 1) / 2) = (l σ).map fun z => s - 2 + z := by
    apply Multiset.map_congr rfl; intro z _; simp only [Pi.add_apply, ht, Pi.single_eq_same]; push_cast; ring
  rw [e1, e2]
  have e3 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (((l σ).map fun z => s - 1 + z).prod * ((l σ).map fun z => s - 2 + z).prod * A1 M b Φ (s + ((n : ℂ) - 1) / 2) (t + Pi.single σ 1 + Pi.single σ 1)) * e3

theorem fold (hDs : DeterminantOperators.DeterminantOperatorSmoothCommute) (hstep : CayleyRelation.St_step) (M : (Ad k)ˣ) (Φ : G k n → ℂ) (l : (k →+* ℂ) → Multiset ℂ) (hΦ : Continuous Φ) (hW : HasWeakInfinitesimalCharacter Φ l) (s : ℂ) {b : (Fin (n * n) → EE k) → ℂ} (hb : IsArchimedeanTestFunction₂ b) :
    ∀ L : List (k →+* ℂ), L.Nodup → IsArchimedeanTestFunction₂ (L.foldr (fun σ h => Dsg σ (Dsg σ h)) b) ∧ ∀ t : (k →+* ℂ) → ℕ, (∀ σ ∈ L, t σ = 0) →
      A1 M (L.foldr (fun σ h => Dsg σ (Dsg σ h)) b) Φ (s + ((n : ℂ) - 1) / 2) t =
        (L.map fun σ => ((l σ).map fun z => (s - 1 + z) * (s - 2 + z)).prod).prod * A1 M b Φ (s + ((n : ℂ) - 1) / 2) (t + fun τ => if τ ∈ L then 2 else 0) := by
  intro L
  induction L with
  | nil => intro _; refine ⟨hb, fun t _ => ?_⟩; simp; congr 1
  | cons σ L ih =>
    intro hnd
    obtain ⟨hσ, hL⟩ := List.nodup_cons.1 hnd
    obtain ⟨ih1, ih2⟩ := ih hL
    refine ⟨tfD hDs σ (tfD hDs σ ih1), fun t ht => ?_⟩
    rw [List.foldr_cons, two hDs hstep M Φ l hΦ hW s σ t (ht σ (List.mem_cons_self)) ih1, ih2 _ (fun τ hτ => by
      have hne : τ ≠ σ := fun h => hσ (h ▸ hτ)
      simp [Pi.single_eq_of_ne hne, ht τ (List.mem_cons_of_mem _ hτ)]), List.map_cons, List.prod_cons, mul_assoc]
    congr 3
    funext τ
    by_cases h : τ = σ
    · subst h; simp [hσ]
    · simp [Pi.single_eq_of_ne h, h]

theorem main : MatrixZetaIntegrals.St_mc → DeterminantOperators.DeterminantOperatorSmoothCommute → CayleyRelation.St_step → CayleyRelation.St_Wpi → CayleyRelation.St_nrm → CayleyRelation.FinitePartSetClopenCompact → CayleyRelation.St_rec := by
  intro hmc hDs hstep hWpi hnrm hd k _ _ _ n T M a φ l b s hn vec hWI hb
  have hΦ : Continuous (SpinorDefinitions.TranslatedInnerProduct φ φ) := (hmc k n T M a φ hn vec).bc.1
  have hW := hWpi k n T M a φ l hn vec hWI
  have h := (fold hDs hstep M _ l hΦ hW s hb (Finset.univ : Finset (k →+* ℂ)).toList (Finset.nodup_toList _)).2 0 (fun _ _ => rfl)
  have e0 : ∀ (b' : (Fin (n * n) → EE k) → ℂ) (w : ℂ), A1 M b' (SpinorDefinitions.TranslatedInnerProduct φ φ) w 0 = LocalZetaFunction.A0 M b' φ w := by
    intro b' w; simp [A1, LocalZetaFunction.A0, sP]
  have e2 : A1 M b (SpinorDefinitions.TranslatedInnerProduct φ φ) (s + ((n : ℂ) - 1) / 2) ((0 : (k →+* ℂ) → ℕ) + fun τ => if τ ∈ (Finset.univ : Finset (k →+* ℂ)).toList then 2 else 0) = LocalZetaFunction.A0 M b φ (s - 2 + ((n : ℂ) - 1) / 2) := by
    have : ((0 : (k →+* ℂ) → ℕ) + fun τ : k →+* ℂ => if τ ∈ (Finset.univ : Finset (k →+* ℂ)).toList then 2 else 0) = fun _ => 2 := by funext τ; simp
    rw [this, A1, LocalZetaFunction.A0]
    refine setIntegral_congr_fun (hd k n M ∅).1.isOpen.measurableSet fun y hy => ?_
    rw [hnrm k n M y hy, mul_div_assoc, ← Complex.exp_sub]
    congr 2; ring
  rw [e0, e2, Finset.prod_map_toList] at h
  rw [← ProductSquaredCayleyOperator] at h
  rw [h, ← Multiset.prod_sum]
  congr 2
  exact (map_sum (Multiset.mapAddMonoidHom fun z => (s - 1 + z) * (s - 2 + z)) l Finset.univ).symm

end GeneralLinearForms.Proofs₂.CayleyDeltaRecursion
