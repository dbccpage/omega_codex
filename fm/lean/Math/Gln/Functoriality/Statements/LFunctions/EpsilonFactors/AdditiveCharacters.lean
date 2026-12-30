import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
section
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace CompletedLFunctionTheory.StandardAdditiveCharacters
open SymplecticTransfer AdelicSymplecticBasics
open LocalHarmonicAnalysis.WeilRepresentationPresentation (eT eT_int norm_toV_le_one_iff int_of poles)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_eq psi_triv psi_cont exists_ap)
variable {F : Type} [Field F] [NumberField F]
theorem psi_prod (T : Finset (Pl F)) (q : F) (h : ∀ v ∉ T, ‖toV v q‖ ≤ 1) :
    ∏ v ∈ T, psi v (toV v q) = eT (-q) := by
  classical
  choose r hr using fun v => exists_ap v (toV v q)
  obtain ⟨a, ha⟩ := int_of (q := ∑ v ∈ T, r v - q) fun w => by
    by_cases e : w ∈ T
    · rw [← Finset.add_sum_erase _ _ e, map_sub, map_add, add_sub_right_comm, map_sum]
      exact norm_add_le_of_le_local (hr w).1 (norm_sum_le_of_le_local _ _ zero_le_one fun v hv => (hr v).2 w (Finset.ne_of_mem_erase hv).symm)
    · rw [map_sub, map_sum]
      exact norm_sub_le_of_le_local (norm_sum_le_of_le_local _ _ zero_le_one fun v hv => (hr v).2 w (by rintro rfl; exact e hv)) (h w e)
  have : -q = ∑ v ∈ T, -r v + a := by rw [ha, Finset.sum_neg_distrib]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
  refine (Finset.prod_congr rfl fun v _ => psi_eq (hr v)).trans ?_
  clear this ha h
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih => rw [Finset.prod_insert hv, Finset.sum_insert hv, AddChar.map_add_eq_mul, ih]
theorem psi_fin (q : F) : (Function.mulSupport fun v : Pl F => psi v (toV v q)).Finite :=
  (poles q).subset fun v hv h => hv (psi_triv v _ h)
theorem psi_finprod (q : F) : ∏ᶠ v : Pl F, psi v (toV v q) = eT (-q) := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := (poles q).toFinset) _ fun v hv => by
    simpa using fun h => hv (psi_triv v _ h)]
  exact psi_prod _ q fun v hv => by simpa using hv
theorem ex_small (w : Pl F) {δ : ℝ} (hδ : 0 < δ) : ∃ N : F, N ≠ 0 ∧ (∀ u : Pl F, ‖toV u N‖ ≤ 1) ∧ ‖toV w N‖ ≤ δ := by
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have a0 : (a : F) ≠ 0 := by simpa using h0
  have hl : w.valuation F (a : F) < 1 := (w.valuation_lt_one_iff_mem a).2 ha
  have hn : ‖toV w (a : F)‖ < 1 := by
    have p : 0 < ‖toV w (a : F)‖ := norm_pos_iff.2 (by simpa using a0)
    have : ¬ ‖toV w (a : F)⁻¹‖ ≤ 1 := fun h => by
      have := (norm_toV_le_one_iff w _).1 h
      rw [map_inv₀] at this
      exact absurd (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 a0)) |>.1 this) (not_le.2 hl)
    rw [map_inv₀, norm_inv, not_le] at this
    exact (one_lt_inv₀ p).1 this
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hδ hn
  refine ⟨(a : F) ^ n, pow_ne_zero _ a0, fun u => ?_, ?_⟩
  · rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_toCompletion_integer_le_one a)
  · rw [map_pow, norm_pow]; exact hn'.le
theorem ex_smalls (S : Finset (Pl F)) (δ : Pl F → ℝ) (hδ : ∀ w, 0 < δ w) :
    ∃ N : F, N ≠ 0 ∧ (∀ u : Pl F, ‖toV u N‖ ≤ 1) ∧ ∀ w ∈ S, ‖toV w N‖ ≤ δ w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | insert w S hw ih =>
    obtain ⟨N, a, b, c⟩ := ih
    obtain ⟨M, a', b', c'⟩ := ex_small w (hδ w)
    refine ⟨N * M, mul_ne_zero a a', fun u => ?_, fun u hu => ?_⟩
    · rw [map_mul, norm_mul]; exact mul_le_one₀ (b u) (norm_nonneg _) (b' u)
    · rw [map_mul, norm_mul]
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact (mul_le_of_le_one_left (norm_nonneg _) (b _)).trans c'
      · exact (mul_le_of_le_one_right (norm_nonneg _) (b' _)).trans (c u hu)
theorem eta_one (η : ∀ v : Pl F, AddChar (Fv F v) Circle) (hc : ∀ v, Continuous (η v))
    (hu : ∀ᶠ v in cofinite, ∀ x, ‖x‖ ≤ 1 → η v x = 1) (hp : ∀ x : F, ∏ᶠ v, η v (toV v x) = 1) (v : Pl F) (y : Fv F v) :
    η v y = 1 := by
  classical
  choose δ hδ hδ' using fun w => char_triv' (η w) (hc w)
  obtain ⟨N, n0, n1, n2⟩ := ex_smalls (insert v (Filter.eventually_cofinite.1 hu).toFinset) δ hδ
  have nv : toV v N ≠ 0 := by simpa using n0
  obtain ⟨q, hq1, hq2⟩ := exists_ap v (y / toV v N)
  have e1 : ∀ w, w ≠ v → η w (toV w (N * q)) = 1 := fun w hw => by
    have b : ‖toV w (N * q)‖ ≤ ‖toV w N‖ := by
      rw [map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hq2 w hw)
    by_cases hS : w ∈ (Filter.eventually_cofinite.1 hu).toFinset
    · exact hδ' w _ (b.trans (n2 w (Finset.mem_insert_of_mem hS)))
    · have : ∀ x, ‖x‖ ≤ 1 → η w x = 1 := by simpa using hS
      exact this _ (b.trans (n1 w))
  have e2 : η v (toV v (N * q)) = 1 := by rw [← finprod_eq_single _ v e1]; exact hp _
  have e3 : η v (y - toV v (N * q)) = 1 := by
    refine hδ' v _ (le_trans ?_ (n2 v (Finset.mem_insert_self _ _)))
    have : y - toV v (N * q) = -(toV v N * (toV v q - y / toV v N)) := by
      rw [map_mul]; field_simp; ring
    rw [this, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hq1
  rw [show y = (y - toV v (N * q)) + toV v (N * q) by ring, AddChar.map_add_eq_mul, e2, e3, one_mul]
end CompletedLFunctionTheory.StandardAdditiveCharacters
end
end
section
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace CompletedLFunctionTheory.StandardAdditiveCharacters
open SymplecticTransfer AdelicSymplecticBasics
open LocalHarmonicAnalysis.WeilRepresentationPresentation (eT eT_int norm_toV_le_one_iff int_of poles)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_eq psi_triv psi_cont exists_ap)
variable {F : Type} [Field F] [NumberField F]
def eta (A : CompletedLFunctionResults.Aux F) (v : Pl F) : AddChar (Fv F v) Circle where
  toFun x := A.ψ v x * (psi v (toV v (A.c : F) * x))⁻¹
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
theorem eta_ap (A : CompletedLFunctionResults.Aux F) (v : Pl F) (x) : eta A v x = A.ψ v x * (psi v (toV v (A.c : F) * x))⁻¹ := rfl
theorem psi_shift_cont (a : F) (v : Pl F) : Continuous fun x : Fv F v => psi v (toV v a * x) :=
  (psi_cont v).comp (continuous_const_mul _)
theorem uniq (A : CompletedLFunctionResults.Aux F) (v : Pl F) (x : Fv F v) : A.ψ v x = psi v (toV v (A.c : F) * x) := by
  have h := eta_one (eta A) (fun w => (A.cont w).mul (psi_shift_cont _ w).inv) ?_ ?_ v x
  · rw [eta_ap] at h
    exact mul_inv_eq_one.1 h
  · filter_upwards [A.unr, (poles (A.c : F)).compl_mem_cofinite] with w hw hc y hy
    have hc' : ‖toV w (A.c : F)‖ ≤ 1 := by simpa using hc
    rw [eta_ap, hw y hy, psi_triv w _ (by rw [norm_mul]; exact mul_le_one₀ hc' (norm_nonneg _) hy)]
    simp
  · intro q
    have f1 : (Function.mulSupport fun w : Pl F => A.ψ w (toV w q)).Finite :=
      ((Filter.eventually_cofinite.1 A.unr).union (poles q)).subset fun w hw => by
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at c
        exact hw (c.1 _ c.2)
    have f2 : (Function.mulSupport fun w : Pl F => (psi w (toV w ((A.c : F) * q)))⁻¹).Finite := by
      simpa [Function.mulSupport] using psi_fin ((A.c : F) * q)
    have e : ∀ w : Pl F, eta A w (toV w q) = A.ψ w (toV w q) * (psi w (toV w ((A.c : F) * q)))⁻¹ := fun w => by
      rw [eta_ap, RingHom.map_mul]
    simp only [e]
    rw [finprod_mul_distrib f1 f2, finprod_inv_distrib, psi_finprod, AddChar.map_neg_eq_inv, inv_inv]
    exact A.triv q
def stdAux (c : Fˣ) : CompletedLFunctionResults.Aux F where
  c := c
  ψ v := (psi v).mulShift (toV v (c : F))
  cont v := psi_shift_cont _ v
  unr := by
    filter_upwards [(poles (c : F)).compl_mem_cofinite] with w hc y hy
    have hc' : ‖toV w (c : F)‖ ≤ 1 := by simpa using hc
    exact psi_triv w _ (by
      show ‖toV w (c : F) * y‖ ≤ 1
      rw [norm_mul]; exact mul_le_one₀ hc' (norm_nonneg _) hy)
  triv q := by
    have e : ∀ w : Pl F, (psi w).mulShift (toV w (c : F)) (algebraMap F _ q) = psi w (toV w ((c : F) * q)) := fun w => by
      rw [RingHom.map_mul]; rfl
    simp only [e]
    rw [psi_finprod, AddChar.map_neg_eq_inv]
    exact inv_mul_cancel (eT ((c : F) * q))
  Φ v := ((LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi (LocalCorrespondence.lf v)).choose
  frob v := ((LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi (LocalCorrespondence.lf v)).choose_spec
  t w := w.embedding
  pl w := w.mk_embedding
theorem psi_tr' {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) (v : Pl K)
    (c : Fv k (AutomorphicRepresentationsGL.plE σ v) ≃+* Fv K v) (hn : ∀ a, ‖c a‖ = ‖a‖) (hc : ∀ b : k, c (toV _ b) = toV v (σ b))
    (y : Fv k (AutomorphicRepresentationsGL.plE σ v)) : psi v (c y) = psi (AutomorphicRepresentationsGL.plE σ v) y := by
  obtain ⟨q, h1, h2⟩ := exists_ap (AutomorphicRepresentationsGL.plE σ v) y
  have key : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsGlobalPrincipalPart v (c y) (σ q) := ⟨?_, fun w hw => ?_⟩
  · rw [psi_eq key, psi_eq (show LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsGlobalPrincipalPart _ y q from ⟨h1, h2⟩), ← map_neg σ]
    have tr : Algebra.trace ℚ K (σ (-q)) = Algebra.trace ℚ k (-q) :=
      Algebra.trace_eq_of_algEquiv (AlgEquiv.ofRingEquiv (f := σ) (R := ℚ) (fun r => by simp)) (-q)
    show Circle.exp _ = Circle.exp _
    rw [tr]
  · rw [← hc, ← map_sub, hn]
    exact h1
  · refine (norm_toV_le_one_iff w _).2 ?_
    rw [(AutomorphicRepresentationsGL.over_placeTransport σ w).val]
    refine (norm_toV_le_one_iff (AutomorphicRepresentationsGL.plE σ w) q).1 (h2 _ fun e => hw ?_)
    exact (AutomorphicRepresentationsGL.plE σ).injective e
theorem psi_tr {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (v : Pl K)
    (c : (WeilDeligneDictionary.ptOf σ v).K ≃+* (LocalCorrespondence.lf v).K) (h : AutomorphicRepComparison.ExtendsToCompletion σ v c) (y : (WeilDeligneDictionary.ptOf σ v).K) :
    psi v (c y) = WeilDeligneTheory.psi (WeilDeligneDictionary.ptOf σ v) y :=
  (psi_tr' σ v c h.1.nrm (fun b => h.2 b b rfl) y).trans (DFunLike.congr_fun (UnitaryLift.PsiM.std_eq (WeilDeligneDictionary.ptOf σ v)).symm y)
end CompletedLFunctionTheory.StandardAdditiveCharacters
namespace CompletedLFunctionTheory
open AdelicSymplecticBasics
theorem psiE : PsiE := fun _ _ _ c => ⟨StandardAdditiveCharacters.stdAux c, rfl⟩
theorem additiveCharacterUniqueness_holds : AdditiveCharacterUniqueness := by
  intro k _ K _ _ σ A v c h y
  have e : ∀ y' : Fv k (AutomorphicRepresentationsGL.plE σ v), toV v (A.c : K) * c y' = c (toV (AutomorphicRepresentationsGL.plE σ v) ((cOf σ A : kˣ) : k) * y') := fun y' => by
    refine Eq.trans ?_ (map_mul c _ _).symm
    congr 1
    refine Eq.trans ?_ (h.2 _ ((cOf σ A : kˣ) : k) rfl).symm
    simp [cOf]
    rfl
  exact (StandardAdditiveCharacters.uniq A v (c y)).trans ((congrArg _ (e y)).trans (StandardAdditiveCharacters.psi_tr σ v c h _))
end CompletedLFunctionTheory
end
end
