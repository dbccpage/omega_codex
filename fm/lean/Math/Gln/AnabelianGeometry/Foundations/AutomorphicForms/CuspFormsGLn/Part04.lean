import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part01
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.ElementaryDivisors
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k j : ℕ}

theorem un_uj_self (u : PlaceIndexedVector ka K (Fin k × Fin k)) : IsParabolicUnipotentBlock j u (uj j u) := fun V a b => by
  simp only [uj_val_eq_one_add_upperRightAdelicMatrix, UpperRightAdelicMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs with p q
  · subst p; omega
  all_goals simp

theorem isAdelicFamily_unipotent_of_adelic (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {u : PlaceIndexedVector ka K (Fin k × Fin k)} (hu : AdV u) : IsAdelicFamily (uj j u) := by
  refine (Set.finite_iUnion fun p => finite_nonintegral_places_of_adele hB (hu p)).subset fun V hV => ?_
  by_contra H
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at H
  refine hV ((mem_kx_iff_of_up upperUnipotent_blockUnipotent).2 fun a b _ => ?_)
  rw [un_uj_self u V a b]
  split_ifs
  exacts [one_mem _, H _, zero_mem _]

omit [Field Om] in
theorem au_Nk_of_le {Δ : Subgroup (GL (Fin k) K)} {N} {φ : Fam ka K k → Om} (h : UpperUnitriangularSubgroup₂ k K ≤ Δ) (au : IsLeftRightInvariantOfLevel Δ N φ) : IsLeftRightInvariantOfLevel (UpperUnitriangularSubgroup₂ k K) N φ :=
  ⟨au.1, fun g hg γ p => au.2 g hg γ (h p)⟩

theorem maximalUnipotent_le : UpperUnitriangularSubgroup₂ k K ≤ MaximalParabolicSubgroup₂ k j K := Subgroup.closure_mono fun n hn a b p q => by
  have : b < a := lt_of_lt_of_le (α := ℕ) p q
  exact (hn a b this.le).trans (if_neg this.ne')

omit [Field Om] in
theorem sm_apply_uj_mul (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (V : P ka K) {N} {φ : Fam ka K k → Om} (au : IsLeftRightInvariantOfLevel (UpperUnitriangularSubgroup₂ k K) N φ) {g : Fam ka K k} (hg : IsAdelicFamily g) :
    IsInvariantModDivisorAndRational fun u => φ (uj j u * g) := by
  obtain ⟨N', l, -, h⟩ := exists_level_conj_mem hB au.1 hg
  refine ⟨-N', fun u y a hu ha => ?_⟩
  have := au.2 _ (adelic_mul (isAdelicFamily_unipotent_of_adelic (j := j) hB hu) hg) (uj j (cV y) V) (Subgroup.subset_closure upperUnipotent_blockUnipotent) _
    (h _ (kn_uj_of_inV_neg (j := j) (au.1.trans l) hB.1 ha))
  refine Eq.trans (congrArg φ ?_) this
  rw [add_comm u, uj_add₂, uj_add₂]
  change _ = uj j (cV y) * _ * _
  group

theorem cuspForm_properties_holds : C0 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k fr N φ
  have := fr.1
  have hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  obtain ⟨V⟩ := nonempty_places_of_isFunField fr.2.1 hB
  have f1 := adelicFourier_mean_holds ka K Om gen K0 om ψ k fr (Fin k × Fin k)
  have k1 : IsInPrincipalCongruenceLevel N (1 : Fam ka K k) := fun V => cong_one₂ V _
  refine ⟨⟨fun ⟨h0, h1, h2, h3⟩ => ?_, fun ⟨au, h⟩ => ⟨au.1, fun g hg γ => ?_, fun g h hg hh => ?_, fun j p q g hg => ?_⟩⟩,
    fun j => ⟨fun au => ⟨au.1, fun g hg γ hγ h hh => ?_⟩, fun g u au hg hu => ⟨sm_apply_uj_mul hB V au hg, isAdelicFamily_unipotent_of_adelic hB hu, ?_⟩⟩⟩
  · have au : IsLeftRightInvariantOfLevel ⊤ N φ := ⟨h0, fun g hg γ _ h hh => (h2 _ h (adelic_mul (isAdelicFamily_const_and_isDeg_zero hB γ).1 hg) hh).trans (h1 g hg γ)⟩
    refine ⟨au, fun j p q g hg => (((f1 _ (sm_apply_uj_mul hB V (au_Nk_of_le le_top au) hg)).1 0).1 ?_).symm⟩
    obtain ⟨D, hD⟩ := h3 j p q g hg
    exact ⟨D, fun E hE R hR => by rw [mul_zero]; exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans (hD E hE R hR _ fun u => un_uj_self _)⟩
  · simpa only [mul_one] using au.2 g hg γ trivial 1 k1
  · have := au.2 g hg 1 trivial h hh
    rwa [show (cst 1 : Fam ka K k) = 1 from rfl, one_mul] at this
  · obtain ⟨D, hD⟩ := ((f1 _ (sm_apply_uj_mul hB V (au_Nk_of_le le_top au) hg)).1 0).2 (h j p q g hg).symm
    refine ⟨D, fun E hE R hR nu hn => ?_⟩
    have := hD E hE R hR
    rw [mul_zero] at this
    refine Eq.trans (Finset.sum_congr (by ext; simp) fun u _ => ?_) this
    have e : nu u = uj j fun ab => (u ab).1 := by
      funext W; ext a b; exact (hn u W a b).trans (un_uj_self (j := j) (fun ab => (u ab).1) W a b).symm
    rw [e]
  · have hc : (cst γ : Fam ka K k) ∈ cG ka (MaximalParabolicSubgroup₂ k j K) := Subgroup.subset_closure ⟨γ, hγ, rfl⟩
    have ac := (isAdelicFamily_const_and_isDeg_zero hB γ).1
    obtain ⟨L, hL, e⟩ := exists_surjective_mul_unipotent_eq (inv_mem hc)
    refine Eq.trans (average_congr_adelic fun u hu => ?_) ((f1 _ (sm_apply_uj_mul hB V (au_Nk_of_le maximalUnipotent_le au) hg)).2.2.2.2.2 _ L hL)
    beta_reduce
    rw [← eq_mul_inv_iff_mul_eq.1 (e u)]
    refine Eq.trans (congrArg φ ?_)
      (au.2 _ (adelic_mul (adelic_mul (adelic_mul (adelic_inv ac) (isAdelicFamily_unipotent_of_adelic (j := j) hB hu)) ac) hg) γ hγ h hh)
    group
  · refine Eq.trans ?_ ((f1 _ (sm_apply_uj_mul hB V au hg)).2.2.2.2.1 u hu)
    simp only [ct, uj_add₂, mul_assoc]
end PadicSections.G.FunctionFieldLanglands.B2
