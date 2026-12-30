import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k K : Fld} [NumberField k] [NumberField K]
theorem isobaric_satake_add (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + B) v = satI A v + satI B v := Multiset.add_bind _ _ _
theorem isobaric_spherical_add {A B : Isob k} {v : AutomorphicTensorProduct.Pl k} (a : SphI A v) (b : SphI B v) : SphI (A + B) v := fun π m =>
  (Multiset.mem_add.1 m).elim (a π) (b π)
theorem isobaric_unitary_add {A B : Isob k} (a : AutomorphicTensorProduct.Unit A) (b : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit (A + B) := fun π m =>
  (Multiset.mem_add.1 m).elim (a π) (b π)
theorem eulerPolynomial_add (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂, Multiset.map_add]
theorem inducedEuler_zero (h : k ≤ K) (v : AutomorphicTensorProduct.Pl k) : inducedEulerFactor h (0 : Isob K) v = 1 := by simp [inducedEulerFactor, satI, eulerPolynomial₂]
theorem inducedEuler_add (h : k ≤ K) (B C : Isob K) (v : AutomorphicTensorProduct.Pl k) : inducedEulerFactor h (B + C) v = inducedEulerFactor h B v * inducedEulerFactor h C v := by
  simp only [inducedEulerFactor, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [isobaric_satake_add, eulerPolynomial_add, map_mul]
theorem weakBaseChange_add {h : k ≤ K} {A B : Isob k} {A' B' : Isob K} (a : WBC h A A') (b : WBC h B B') : WBC h (A + B) (A' + B') := by
  filter_upwards [a, b] with w x y
  rw [isobaric_satake_add, isobaric_satake_add, x, y, Multiset.map_add]
theorem unitary_isobaric_singleton {b : CF k} (u : b.f.Unitary) : AutomorphicTensorProduct.Unit ({b} : Isob k) := fun π m => by
  rw [Multiset.mem_singleton.1 m]; exact u
theorem inductionGoodCase_holds (I : In) (g : AIg) : InductionGoodCase := by
  intro k _ _ hb K L _ _ _ _ h gl R hKL hU hR B uB sB
  have one : ∀ b : CF K, b.f.Unitary → (∀ w, und h w ∉ R → (b.f.loc w).Sph) →
      ∃ A, AutomorphicTensorProduct.Unit A ∧ ∀ v ∉ R, SphI A v ∧ eulerPolynomial₂ (satI A v) = inducedEulerFactor h {b} v := by
    intro b ub sb
    obtain ⟨A, uA, wA, -⟩ := g k hb L gl hU K h R ∅ b hKL hR (by simp) ub sb
    refine ⟨A, uA, fun v hv => ?_⟩
    obtain ⟨A₂, u₂, w₂, e⟩ := g k hb L gl hU K h R {v} b hKL hR (by simpa using hv) ub sb
    rw [isWeakInduction_unique I uA u₂ wA w₂]
    exact e v (by simp)
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, fun π m => by simp at m, fun v _ => ⟨fun π m => by simp at m, by
      rw [inducedEuler_zero]; simp [satI, eulerPolynomial₂]⟩⟩
  | cons b B ih =>
    obtain ⟨A₁, u₁, e₁⟩ := one b (uB b (by simp)) fun w hw => sB w hw b (by simp)
    obtain ⟨A₂, u₂, e₂⟩ := ih (fun π m => uB π (Multiset.mem_cons_of_mem m))
      fun w hw π m => sB w hw π (Multiset.mem_cons_of_mem m)
    refine ⟨A₁ + A₂, isobaric_unitary_add u₁ u₂, fun v hv => ⟨isobaric_spherical_add (e₁ v hv).1 (e₂ v hv).1, ?_⟩⟩
    rw [← Multiset.singleton_add, inducedEuler_add, isobaric_satake_add, eulerPolynomial_add, (e₁ v hv).2, (e₂ v hv).2]
theorem aIa (F : FieldInductionPrinciple) (G : InductionGoodCase) (D : InductionDescent₃) (I : In) : AIa := by
  intro k _ _ hb K _ _ h B uB
  have fin : (und h '' {w | ¬ SphI B w}).Finite :=
    (Filter.eventually_cofinite.1 (BaseChangeAndInduction.ae_sph I.glob B)).image _
  obtain ⟨R, hR, X⟩ := F (fun _ _ _ _ h R => AIx h R) G D k hb K h fin.toFinset
  obtain ⟨A, uA, e⟩ := X B uB fun w hw => by
    by_contra c
    exact hw (hR (fin.mem_toFinset.2 ⟨w, c, rfl⟩))
  exact ⟨A, uA, PolarisedDeformation.da.isWeakInduction_iff.2 (R.finite_toSet.eventually_cofinite_notMem.mono fun v hv => (e v hv).2)⟩
theorem bCa (F : FieldInductionPrinciple) (G : BaseChangeGoodCase) (D : BaseChangeDescent₂) (I : In) : BCa := by
  intro k _ _ hb K _ _ h A uA
  have fin : {v | ¬ SphI A v}.Finite := Filter.eventually_cofinite.1 (BaseChangeAndInduction.ae_sph I.glob A)
  obtain ⟨R, hR, X⟩ := F (fun _ _ _ _ h R => BCx h R) G D k hb K h fin.toFinset
  obtain ⟨A', u, e⟩ := X A uA fun v hv => by
    by_contra c
    exact hv (hR (fin.mem_toFinset.2 c))
  exact ⟨A', u, BaseChangeAndInduction.ev_ov'.2 (R.finite_toSet.eventually_cofinite_notMem.mono fun v hv w hw => (e w (hw ▸ hv)).2)⟩
theorem baseChangeGoodCase_holds (I : In) (bg : TotallyRealFunctoriality.BCg) (f0 : F0) (f1 : F1) (a : AIa) (xa : ExA) (xb : ExB) : BaseChangeGoodCase := by
  intro k _ _ hb K L _ _ _ _ h gl R hKL hU hR A uA sA
  have bK : Base K := (f0 k hb K h).1
  have hai : ∀ τ : CF K, τ.f.Unitary → HasAutomorphicInduction h {τ} := fun τ u => by
    obtain ⟨X, uX, w⟩ := a k hb K h {τ} (unitary_isobaric_singleton u)
    exact ⟨X, uX, w, xa k hb K h _ _ (unitary_isobaric_singleton u) uX w⟩
  have sp : ∀ v ∈ R, SplitIn h v := fun v hv => by
    obtain ⟨P, hP, rfl⟩ := (f1 k L gl).2.2.2.2.2.1 v
    exact ((f1 k L gl).2.2.2.1 k K h P hP).2.2 le_rfl hKL (hR _ hv).2.2
  have ex : ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' := by
    clear hU
    induction A using Multiset.induction_on with
    | empty => exact ⟨0, fun π m => by simp at m, Eventually.of_forall fun w => by simp [satI]⟩
    | cons b A ih =>
      obtain ⟨X, uX, wX, -⟩ := bg k K h bK.1 hai b (uA b (by simp)) fun v => by
        by_cases m : v ∈ R
        · exact Or.inl (sp v m)
        · exact Or.inr (sA v m b (by simp))
      obtain ⟨Y, uY, wY⟩ := ih (fun π m => uA π (Multiset.mem_cons_of_mem m))
        fun v hv π m => sA v hv π (Multiset.mem_cons_of_mem m)
      exact ⟨X + Y, isobaric_unitary_add uX uY, by rw [← Multiset.singleton_add]; exact weakBaseChange_add wX wY⟩
  obtain ⟨A', u, w⟩ := ex
  exact ⟨A', u, fun x hx => (xb k hb K h A A' uA u w).2 x (sA _ hx)⟩
theorem weakInductionBaseChangeOverBase_of_AIa_BCa (a : AIa) (b : BCa) : TotallyRealFunctoriality.WeakInductionBaseChangeOverBase := fun k _ _ hb K _ _ h _ => ⟨a k hb K h, b k hb K h⟩
theorem cmInductionBaseChangeExist_of_AIa_BCa (a : AIa) (b : BCa) (xa : ExA) (xb : ExB) : TensorProductLocalParameters.CMInductionBaseChangeExist := fun k _ _ hb K _ _ h _ =>
  ⟨fun B u => by
    obtain ⟨A, uA, w⟩ := a k hb K h B u
    exact ⟨A, uA, w, xa k hb K h B A u uA w⟩, fun A u => by
    obtain ⟨A', uA, w⟩ := b k hb K h A u
    exact ⟨A', uA, w, (xb k hb K h A A' u uA w).1⟩⟩
end CMBaseChange
