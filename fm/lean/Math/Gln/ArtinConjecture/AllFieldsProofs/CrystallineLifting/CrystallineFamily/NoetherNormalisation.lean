import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.PowerSeriesExpansion
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteAlgebraDilation
open IsLocalRing MvPowerSeries ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
variable {p : ℕ} [Fact p.Prime]

theorem noether {E : PField p} (X : Dom E) {π : IntegerSubring₂ E} (hπ : ¬ IsUnit π) (hπ0 : π ≠ 0) :
    ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] X), Function.Injective φ ∧ φ.toRingHom.Finite ∧
      ringKrullDim X = (n + 1 : ℕ) ∧ ∀ i, φ (MvPowerSeries.X i) ∈ maximalIdeal X := by
  have := X.fd
  let π' : X := algebraMap (IntegerSubring₂ E) X π
  have pm : π' ∈ maximalIdeal X := fun h => hπ (isUnit_of_map_unit _ _ h)
  have injO : Function.Injective (algebraMap (IntegerSubring₂ E) X) := IntegerSubring₂.injective _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have p0 : π' ≠ 0 := (map_ne_zero_iff _ injO).2 hπ0
  obtain ⟨n, y, hn, ym, hy⟩ := CA.exists_system_of_parameters (R := X) (I := Ideal.span {π'}) ((Ideal.span_singleton_le_iff_mem _).2 pm)
  obtain ⟨φ, hφ⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal X) y ym
  have : CA.IsCNL (MvPowerSeries (Fin n) (IntegerSubring₂ E)) := { isAdicComplete := CA.isAdicComplete_mvPowerSeries _ }
  have loc : IsLocalHom φ.toRingHom := ⟨fun h hu => MvPowerSeries.isUnit_iff_constantCoeff.2 (by
    by_contra hc
    obtain ⟨r, hr⟩ := expands_zero h
    have e : r = constantCoeff h := by
      have := (Ideal.span_le (I := RingHom.ker constantCoeff)).2 (by rintro _ ⟨i, rfl⟩; simp) hr
      exact (sub_eq_zero.1 (by simpa using this)).symm
    subst e
    have h1 : φ (h - C (constantCoeff h)) ∈ maximalIdeal X :=
      (Ideal.span_le (I := (maximalIdeal X).comap φ)).2 (by rintro _ ⟨i, rfl⟩; simpa [hφ] using ym i) hr
    rw [map_sub, show φ (C (constantCoeff h)) = algebraMap _ X (constantCoeff h) from φ.commutes _] at h1
    exact (by simpa using add_mem h1 (show algebraMap (IntegerSubring₂ E) X (constantCoeff h) ∈ maximalIdeal X from fun hh => hc (isUnit_of_map_unit _ _ hh)) :
      φ h ∈ maximalIdeal X) hu)⟩
  let _ := φ.toRingHom.toAlgebra
  have : IsLocalHom (algebraMap (MvPowerSeries (Fin n) (IntegerSubring₂ E)) X) := loc
  have fin : Module.Finite (MvPowerSeries (Fin n) (IntegerSubring₂ E)) X := DomainFamilyAlgebra.finite_of_le (hy.trans (Ideal.radical_mono (sup_le
    ((Ideal.span_singleton_le_iff_mem _).2 ((show φ (MvPowerSeries.C π) = π' from φ.commutes π) ▸ Ideal.mem_map_of_mem φ.toRingHom (C_mem_max hπ)))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => hφ i ▸ Ideal.mem_map_of_mem _ (X_mem_max i))))))
  have hfin : φ.toRingHom.Finite := fin
  have hO : ringKrullDim (IntegerSubring₂ E) = 1 := IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)
  have hps : ringKrullDim (MvPowerSeries (Fin n) (IntegerSubring₂ E)) = (n + 1 : ℕ) := by
    rw [CA.ringKrullDim_mvPowerSeries, hO, Fintype.card_fin]; push_cast; ring
  have ge : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim X := by
    push_cast; rw [← hn]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero p0)
  have le1 := CA.ringKrullDim_le_of_isIntegral φ.toRingHom hfin.to_isIntegral
  refine ⟨n, φ, (RingHom.injective_iff_ker_eq_bot φ.toRingHom).2 (by_contra fun hk => ?_), hfin,
    le_antisymm (le1.trans hps.le) ge, fun i => hφ i ▸ ym i⟩
  obtain ⟨h, hh, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have le2 := CA.ringKrullDim_le_of_isIntegral (RingHom.kerLift φ.toRingHom) (RingHom.IsIntegral.tower_top (Ideal.Quotient.mk _) _ hfin.to_isIntegral)
  have : IsDomain (MvPowerSeries (Fin n) (IntegerSubring₂ E)) := NoZeroDivisors.to_isDomain _
  have le3 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker φ.toRingHom)) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero h0) (Ideal.Quotient.eq_zero_iff_mem.2 hh)
  have := ((add_le_add (ge.trans le2) le_rfl).trans le3).trans hps.le
  norm_cast at this
  omega

theorem exists_label {N K : Type} (f : N → K) : ∀ {d : ℕ} (a : Fin d → K) (m : Multiset N),
    m.map f = Finset.univ.val.map a → ∃ β : Fin d → N, Finset.univ.val.map β = m ∧ ∀ i, f (β i) = a i := by
  classical
  intro d
  induction d with
  | zero => exact fun a m h => ⟨Fin.elim0, by simpa [eq_comm] using h, fun i => i.elim0⟩
  | succ d ih =>
    intro a m h
    have u : ∀ {α : Type} (v : Fin (d + 1) → α), Finset.univ.val.map v = v 0 ::ₘ Finset.univ.val.map fun i : Fin d => v i.succ := fun v => by
      simp [Fin.univ_succ, Function.comp_def, Multiset.map_map]
    obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 (show a 0 ∈ m.map f by rw [h, u]; exact Multiset.mem_cons_self _ _)
    rw [← Multiset.cons_erase hr, Multiset.map_cons, u, e, Multiset.cons_inj_right] at h
    obtain ⟨β, hβ, hfa⟩ := ih _ _ h
    refine ⟨Fin.cons r β, ?_, Fin.cases (by simpa using e) (by simpa using hfa)⟩
    rw [u]
    simp [hβ, Multiset.cons_erase hr]

theorem prod_scale {K : Type} [Field K] {d : ℕ} {c : K} (hc : c ≠ 0) (a b : Fin d → K)
    (h : ∏ i, (Polynomial.X - Polynomial.C (c * a i)) = ∏ i, (Polynomial.X - Polynomial.C (c * b i))) :
    ∏ i, (Polynomial.X - Polynomial.C (a i)) = ∏ i, (Polynomial.X - Polynomial.C (b i)) := by
  have key : ∀ a : Fin d → K, (∏ i, (Polynomial.X - Polynomial.C (c * a i))).comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ d) * ∏ i, (Polynomial.X - Polynomial.C (a i)) := fun a => by
    rw [Polynomial.prod_comp]
    simp [Polynomial.sub_comp, map_mul, ← mul_sub, Finset.prod_mul_distrib]
  have := congrArg (fun P => P.comp (Polynomial.C c * Polynomial.X)) h
  simp only [key] at this
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.2 (pow_ne_zero d hc)) this

theorem split {R A : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Module.Finite R A]
    (inj : Function.Injective (algebraMap R A)) {K : Type} [Field K] [IsAlgClosed K] (y : A →+* K)
    {I : Type} [Finite I] {d : ℕ} (P : I → Polynomial A) (hm : ∀ u, (P u).Monic) (a : I → Fin d → K)
    (ha : ∀ u, (P u).map y = ∏ i, (Polynomial.X - Polynomial.C (a u i))) :
    ∃ (N : Type) (_ : CommRing N) (_ : IsDomain N) (_ : Algebra R N) (_ : Module.Finite R N) (j : A →ₐ[R] N)
      (n₀ : N →+* K) (β : I → Fin d → N), Function.Injective (algebraMap R N) ∧ (∀ x, n₀ (j x) = y x) ∧
      (∀ u i, n₀ (β u i) = a u i) ∧ (∀ u, (P u).map j.toRingHom = ∏ i, (Polynomial.X - Polynomial.C (β u i))) ∧
      Algebra.adjoin R (Set.range j ∪ Set.range fun q : I × Fin d => β q.1 q.2) = ⊤ := by
  classical
  let Ω := AlgebraicClosure (FractionRing A)
  let roots (u) := ((P u).map (algebraMap A Ω)).roots
  let T : Set Ω := ⋃ u, {r | r ∈ roots u}
  have hT : T.Finite := Set.finite_iUnion fun u => Multiset.finite_toSet _
  let N := Algebra.adjoin A T
  have hint : ∀ r ∈ T, IsIntegral A r := fun r hr => by
    obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hr
    refine ⟨P u, hm u, ?_⟩
    simpa [Polynomial.eval_map] using (Polynomial.mem_roots'.1 hu).2
  have fA : Module.Finite A N := Module.Finite.iff_fg.2 (fg_adjoin_of_finite hT hint)
  have fR : Module.Finite R N := Module.Finite.trans A N
  have inA : Function.Injective (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) Ω]
    exact (algebraMap (FractionRing A) Ω).injective.comp (IsFractionRing.injective A (FractionRing A))
  have injN : Function.Injective (algebraMap A N) := fun x x' h => inA (congrArg Subtype.val h)
  obtain ⟨n₀, hn₀⟩ := DomainFamilyAlgebra.exists_extend injN y
  have spl : ∀ u, ∃ m : Multiset N, (P u).map (algebraMap A N) = (m.map fun r => Polynomial.X - Polynomial.C r).prod := fun u => by
    refine ⟨(roots u).attach.map fun r => ⟨r.1, Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨u, r.2⟩)⟩, Polynomial.map_injective N.val.toRingHom Subtype.val_injective ?_⟩
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine ((IsAlgClosed.splits ((P u).map (algebraMap A Ω))).eq_prod_roots_of_monic ((hm u).map _)).trans ?_
    simpa [Function.comp_def, roots] using (congrArg Multiset.prod (Multiset.attach_map_val' (roots u) fun x => Polynomial.X - Polynomial.C x)).symm
  choose m hm' using spl
  have e : ∀ u, (m u).map n₀ = Finset.univ.val.map (a u) := fun u => by
    have h1 := congrArg (Polynomial.map n₀) (hm' u)
    rw [Polynomial.map_map, show n₀.comp (algebraMap A N) = y from RingHom.ext hn₀, ha, Polynomial.map_multiset_prod, Multiset.map_map] at h1
    have h2 := congrArg Polynomial.roots h1
    rw [show (Polynomial.map n₀ ∘ fun r : N => Polynomial.X - Polynomial.C r) = fun r => Polynomial.X - Polynomial.C (n₀ r) by funext r; simp,
      ← Function.comp_def (fun r : K => Polynomial.X - Polynomial.C r) n₀, ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C] at h2
    rw [← h2, Finset.prod_eq_multiset_prod, ← Function.comp_def (fun r : K => Polynomial.X - Polynomial.C r) (a u), ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  choose β hβ hβa using fun u => exists_label n₀ (a u) (m u) (e u)
  refine ⟨N, inferInstance, inferInstance, inferInstance, fR, IsScalarTower.toAlgHom R A N, n₀, β, ?_, hn₀, hβa, fun u => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_eq R A N]; exact injN.comp inj
  · refine (hm' u).trans ?_
    rw [← hβ u, Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  · refine eq_top_iff.2 ?_
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem r hr =>
      obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hr
      have h0 : (⟨r, Algebra.subset_adjoin hr⟩ : N) ∈ m u := by
        have h1 := congrArg (Polynomial.eval (⟨r, Algebra.subset_adjoin hr⟩ : N)) (hm' u)
        have h2 : ((P u).map (algebraMap A N)).eval ⟨r, Algebra.subset_adjoin hr⟩ = 0 := Subtype.val_injective (by
          rw [Polynomial.eval_map, ← Polynomial.aeval_def]
          show N.val (Polynomial.aeval _ (P u)) = N.val 0
          rw [← Polynomial.aeval_algHom_apply, map_zero]
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using (Polynomial.mem_roots'.1 hu).2)
        rw [h2, Polynomial.eval_multiset_prod, eq_comm, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h1
        obtain ⟨q, hq, e⟩ := h1
        simp [sub_eq_zero] at e
        exact e ▸ hq
      rw [← hβ u, Multiset.mem_map] at h0
      obtain ⟨i, -, ei⟩ := h0
      exact Algebra.subset_adjoin (Or.inr ⟨(u, i), ei⟩)
    | algebraMap x => exact Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
end ArtinAllFieldsProofs.FiniteAlgebraDilation
