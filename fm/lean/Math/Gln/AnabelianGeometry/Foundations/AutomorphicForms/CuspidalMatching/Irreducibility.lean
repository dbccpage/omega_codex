import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.Part03
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands.SemisimpleTraceIrreducible
open HE HR DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent ConjugateConstituents CuspidalMatchingPowerSums
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem ss {E G ι : Type} [Field E] [CharZero E] [Monoid G] [Fintype ι] {d : ℕ} {e : ι → ℕ} (ρ : G →* Matrix (Fin d) (Fin d) E) (σ : (i : ι) → G →* Matrix (Fin (e i)) (Fin (e i)) E)
    (hs : Submodule.span E (Set.range ρ) = ⊤) (he : ∀ i, 1 ≤ e i) (H : ∀ g, (ρ g).trace = ∑ i, (σ i g).trace) (i j : ι) : i = j := by
  let L := MonoidAlgebra.lift E _ G ρ
  let P := fun i => MonoidAlgebra.lift E _ G (σ i)
  have su : LinearMap.range L.toLinearMap = ⊤ := eq_top_iff.2 (hs.ge.trans (Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact ⟨MonoidAlgebra.of E G w, by simp [L]⟩)))
  have h2 : ∀ x, (L x).trace = ∑ i, (P i x).trace := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of w => simpa [L, P] using H w
    | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
    | smul r a ha => simp [ha, Finset.mul_sum]
  obtain ⟨s, hs'⟩ := L.toLinearMap.exists_rightInverse_of_surjective su
  have inj : Function.Injective ((LinearMap.pi fun i => (P i).toLinearMap).comp s) := (injective_iff_map_eq_zero _).2 fun X hX => Matrix.ext_iff_trace_mul_right.2 fun Y => by
    have a : ∀ X, L (s X) = X := fun X => congr($hs' X)
    have b : ∀ i, P i (s X) = 0 := congrFun hX
    rw [← a X, ← a Y, ← map_mul, h2]; simp [b]
  have a := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at a
  have b : d = ∑ i, e i := by have := H 1; simp at this; exact_mod_cast this
  by_contra x
  refine a.not_gt ?_
  rw [b, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) ⟨i, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left ?_ (he i)⟩
  have := Finset.add_le_sum (f := e) (s := Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) x
  have := he j; omega
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem trc {ι : Type} [Fintype ι] (R : Sys C l S) (U : ι → Sys C l S) {c : ℕ} (hc : 1 ≤ c) (d : R.c ∣ c) (d' : ∀ i, (U i).c ∣ c)
    (H : ∀ n, 1 ≤ n → c ∣ n → ∀ z ∈ RationalChartPoints C S n, R.tr n z = ∑ i, (U i).tr n z) (g : ConstantExtensionFixingSubgroup C c) :
    (R.ρ (Subgroup.inclusion (gc_le d) g)).val.trace = ∑ i, ((U i).ρ (Subgroup.inclusion (gc_le (d' i)) g)).val.trace := by
  have := Continuous.ext_on (dense h hc) (f := fun g => (R.ρ (Subgroup.inclusion (gc_le d) g)⁻¹).val.trace) (g := fun g => ∑ i, ((U i).ρ (Subgroup.inclusion (gc_le (d' i)) g)⁻¹).val.trace)
    ((ct R).comp (Continuous.inv (continuous_inclusion (gc_le d)))).matrix_trace
    (continuous_finsetSum _ fun i _ => ((ct (U i)).comp (Continuous.inv (continuous_inclusion (gc_le (d' i))))).matrix_trace) (by
      rintro g ⟨k, z, s, a, hz, hs, hg⟩
      dsimp only
      rw [Matrix.trace_eq_sum_roots_charpoly, ← ev_eq h R hz hs _ hg]
      exact (H _ (Nat.mul_pos hc a) (dvd_mul_right _ _) z hz).trans (Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_eq_sum_roots_charpoly, ← ev_eq h (U i) hz hs _ hg]; rfl))
  have := congrFun this g⁻¹
  simpa only [map_inv, inv_inv] using this
theorem one {ι : Type} [Fintype ι] (R : Sys C l S) (U : ι → Sys C l S) (hs : Submodule.span (PadicAlgCl l) (Set.range fun g => (R.ρ g).val) = ⊤) (hU : ∀ i, (U i).c = 1 ∧ 1 ≤ (U i).d)
    (H : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R.tr n z = ∑ i, (U i).tr n z) (i j : ι) : i = j :=
  have d : ∀ i, (U i).c ∣ R.c := fun i => (hU i).1 ▸ one_dvd _
  ss ((Units.coeHom _).comp R.ρ) (fun i => (Units.coeHom _).comp ((U i).ρ.comp (Subgroup.inclusion (gc_le (d i))))) hs (fun i => (hU i).2) (trc h R U R.hc dvd_rfl d fun n hn _ => H n hn) i j
theorem tr0 {W T : Sys C l S} (I : HasInducedTraces W T) (g : ConstantExtensionFixingSubgroup C W.c) (hg : g.1 ∉ ConstantExtensionFixingSubgroup C T.c) : (W.ρ g).val.trace = 0 := by
  have a : IsClosed ({g : ConstantExtensionFixingSubgroup C W.c | (W.ρ g⁻¹).val.trace = 0} ∪ Subtype.val ⁻¹' (ConstantExtensionFixingSubgroup C T.c : Set (GK K))) :=
    (isClosed_eq ((ct W).comp continuous_inv).matrix_trace continuous_const).union ((Subgroup.isClosed_of_isOpen _ (gc_open h T.hc)).preimage continuous_subtype_val)
  have := (fun H => a.closure_subset_iff.2 H (dense h W.hc g⁻¹)) (by
    rintro g ⟨k, z, s, a, hz, hs, hg⟩
    refine or_iff_not_imp_right.2 fun x => ?_
    rw [Set.mem_ofPred_eq, Matrix.trace_eq_sum_roots_charpoly, ← ev_eq h W hz hs _ hg]
    exact (I.2 _ (Nat.mul_pos W.hc a) z hz).trans (by simp [Sys.tr, InductionUnramifiedTrace.ev0 h T (mt (mem_constantExtensionGroup_iff_dvd h T.hc (hasDegreeOnConstants_of_frobenius h hg)).2 x)]))
  simpa [hg] using this
theorem irr (av : PointsAndPlaces l ka C S) {W T : Sys C l S} (I : HasInducedTraces W T) (hT : T.Simple) {F} (hF : HasDegreeOnConstants C F 1) (m : HasMinimalFieldOfDefinition h F T) : Submodule.span (PadicAlgCl l) (Set.range fun g => (W.ρ g).val) = ⊤ := by
  let U := fun a : Fin T.c => cj T (F ^ (a : ℕ))
  let L := MonoidAlgebra.lift (PadicAlgCl l) _ _ ((Units.coeHom _).comp (pi h W))
  let P : Fin T.c → _ →ₐ[_] Matrix (Fin T.d) (Fin T.d) (PadicAlgCl l) := fun a => MonoidAlgebra.lift (PadicAlgCl l) _ _ ((Units.coeHom _).comp (pi h (U a)))
  let f : ConstantExtensionFixingSubgroup C W.c := ⟨F, (mem_constantExtensionGroup_iff_dvd h W.hc hF).2 I.1.dvd⟩
  have t : ∀ (a b : Fin T.c) x, ((W.ρ (f ^ (a : ℕ))).val * L x * (W.ρ (f ^ (b : ℕ))⁻¹).val).trace = if a = b then ∑ i, (P i x).trace else 0 := fun a b x => by
    induction x using MonoidAlgebra.induction_on with
    | of w =>
      simp only [L, P, MonoidAlgebra.lift_of]
      split_ifs with u
      · rw [u, map_inv]
        refine (Matrix.trace_units_conj _ _).trans (trc h W U T.hc (I.1 ▸ one_dvd _) (fun _ => dvd_rfl) (fun n hn _ z hz => ?_) ⟨w, N_le h T.hc w.2⟩)
        rw [I.2 n hn z hz, Finset.sum_range]; simp only [U, Sys.tr, conjugate_eigenvalues_eq h T hF _ hn hz]
      · have := tr0 h I (f ^ (a : ℕ) * ⟨w, N_le h W.hc w.2⟩ * (f ^ (b : ℕ))⁻¹) fun y => u ((InductionUnramifiedTrace.tv h hF T.hc (F ^ (a : ℕ) * w)).unique (by simpa using N_le h T.hc w.2) ((nG _).mem_comm y))
        rw [map_mul, map_mul] at this; exact this
    | add a b ha hb => rw [map_add, mul_add, add_mul, Matrix.trace_add, ha, hb]; split_ifs <;> simp [Finset.sum_add_distrib]
    | smul r a ha => rw [map_smul, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, ha]; simp [Finset.mul_sum]
  have mem : ∀ g x, (W.ρ g).val * L x ∈ Submodule.span (PadicAlgCl l) (Set.range fun g => (W.ρ g).val) := fun g x => by
    induction x using MonoidAlgebra.induction_on with
    | of w => exact Submodule.subset_span ⟨g * ⟨w, N_le h W.hc w.2⟩, by simp only [L, MonoidAlgebra.lift_of, map_mul]; rfl⟩
    | add a b ha hb => rw [map_add, mul_add]; exact add_mem ha hb
    | smul r a ha => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  choose x hx using fun (b : Fin T.c) (i j : Fin T.d) => SimpleSystemsOnChart.auxiliaryFullCondition h U (fun _ => simple_cj h hT _) (conjugate_pow_inj_of_hasMinimalFieldOfDefinition h m) (LinearMap.range (LinearMap.pi fun i => (P i).toLinearMap))
    (fun w => ⟨MonoidAlgebra.of _ _ w, funext fun a => MonoidAlgebra.lift_of _ w⟩) b (Matrix.single i j 1)
  have hx' : ∀ b i j a, P a (x b i j) = if a = b then Matrix.single i j 1 else 0 := fun b i j a => (congrFun (hx b i j) a).trans (by split_ifs with u; exacts [by subst u; exact @Pi.single_eq_same _ (fun j => Matrix (Fin (U j).d) (Fin (U j).d) (PadicAlgCl l)) _ (fun _ _ => propDecidable _) _ _, @Pi.single_eq_of_ne _ _ _ (fun _ _ => propDecidable _) _ _ u _])
  have li : LinearIndependent (PadicAlgCl l) fun p : Fin T.c × Fin T.c × Fin T.d × Fin T.d => (W.ρ (f ^ (p.1 : ℕ))).val * L (x p.2.1 p.2.2.1 p.2.2.2) :=
    Fintype.linearIndependent_iff.2 fun c hc ⟨a, b, i, j⟩ => by
      have := congrArg (fun X => (X * L (x b j i) * (W.ρ (f ^ (a : ℕ))⁻¹).val).trace) hc
      simp only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, mul_assoc _ (L _) (L _), ← map_mul L, t, map_mul (P _), hx', zero_mul, Matrix.trace_zero] at this
      rw [Finset.sum_eq_single (a, b, i, j) ?_ (by simp)] at this
      · simpa [apply_ite Matrix.trace] using this
      · rintro ⟨a', b', i', j'⟩ - u
        by_cases u1 : a' = a; swap; · simp [u1]
        by_cases u2 : b' = b; swap; · simp [apply_ite Matrix.trace, Ne.symm u2, u2]
        by_cases u3 : j' = j; swap; · simp [Matrix.single_mul_single_of_ne _ _ _ _ u3]
        have u4 : i' ≠ i := by rintro rfl; simp [u1, u2, u3] at u
        simp [u3, apply_ite Matrix.trace, u4]
  have : Nonempty (Fin T.c × Fin T.c × Fin T.d × Fin T.d) := ⟨⟨0, T.hc⟩, ⟨0, T.hc⟩, ⟨0, hT.1⟩, ⟨0, hT.1⟩⟩
  refine eq_top_iff.2 ((li.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix, rank_eq_degree_mul_rank_of_induced h av I]; ring)).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨p, rfl⟩; exact mem _ _
end PadicSections.G.FunctionFieldLanglands.SemisimpleTraceIrreducible
