import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.TwistedGroupRingMap
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.TruncatedEulerProduct
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.LogarithmicDerivative
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.LeadingCoefficient
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Correspondences.CharacterPullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Lemmas
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TopTermFormula
open HE FoxDerivatives UniversalCocycleFamily GaussianElimination TruncatedEulerProduct ConstantField₂ TwistedGroupRingMap
theorem spl {R ι : Type} [CommRing R] (s s' : ι → Prop) (T : Finset ι) (dg : ι → ℕ) (h : ∀ o, s o ↔ s' o ∨ o ∈ T) (h' : ∀ o ∈ T, ¬ s' o) (n : ℕ)
    (hf : {o | s' o ∧ dg o < n}.Finite) (E : ι → R[X]) (hE : ∀ o, (E o).coeff 0 = 1) (P Q : R[X])
    (H : X ^ n ∣ P * (∏ᶠ (o : ι) (_ : s' o ∧ dg o < n), expand R (dg o) (E o)) - Q) :
    X ^ n ∣ P * (∏ᶠ (o : ι) (_ : s o ∧ dg o < n), expand R (dg o) (E o)) - Q * ∏ o ∈ T, expand R (dg o) (E o) := by
  have e : {o | s o ∧ dg o < n} = {o | s' o ∧ dg o < n} ∪ ↑(T.filter fun o => dg o < n) := by
    ext o; simp only [Set.mem_union, Set.mem_setOf_eq, Finset.coe_filter, h, or_and_right]
  show _ ∣ _ * (∏ᶠ o ∈ {o | s o ∧ dg o < n}, _) - _
  rw [e, finprod_mem_union (Set.disjoint_left.2 fun o a b => h' o (Finset.mem_filter.1 b).1 a.1) hf (Finset.finite_toSet _), finprod_mem_coe_finset]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at H ⊢
  rw [← mul_assoc, map_mul, map_mul _ Q, ← H]
  congr 1
  rw [map_prod, map_prod]
  refine Finset.prod_filter_of_ne fun o _ ho => not_le.1 fun hn => ho ?_
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have := map_dvd (expand R (dg o)) (X_dvd_sub_C (p := E o))
  rw [hE, expand_X, map_one, map_sub, map_one] at this
  exact (pow_dvd_pow _ hn).trans this
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {O : Type} [CommRing O] [Algebra O (PadicAlgClosure₃ l)]
  [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgClosure₃ l)] [Module.Finite ℤ_[l] O]
theorem core (hTM : TM) (hFG : GeometricProEllGroup) (h1 : E1) (hS : DworkTheory.GroupRingSeriesDetEqOne) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hi : Function.Injective (algebraMap O (PadicAlgClosure₃ l))) (hm : (Ideal.span {(l : O)}).IsMaximal)
    (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite)
    (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H) (ψ : H →* Oˣ) (ψo : IsOpen (ψ.ker : Set H)) (ψI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → ψ g = 1)
    (a : ℕ) (ha : ¬ l ∣ a) (ψa : ∀ g, ψ g ^ a = 1) {G : Type} [Group G] [Finite G] (π : H →* G) (hP : IsPGroup l (De.map π)) (πo : IsOpen (π.ker : Set H))
    (πI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → π g = 1) : ∃ (n : ℤ) (k : G) (u : MonoidAlgebra O (De.map π)), IsUnit (MonoidAlgebra.lift O O _ 1 u) ∧
    ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra O R] d (ρ : MonoidAlgebra O G →ₐ[O] Matrix (Fin d) (Fin d) R) (κ : GK K → R[X]),
      (∀ g : H, κ g.1⁻¹ = (ρ (TwistedGroupRingMap.tw π ψ g)).charpolyRev) →
      HasLFunctionTopTerm p H Z κ (d * n) ((ρ (MonoidAlgebra.mapDomainAlgHom O O (Subgroup.subtype _) u)).det * (ρ (MonoidAlgebra.of O G k)).det) := by
  obtain ⟨⟨V, -, hV⟩⟩ := FunctionFieldLFunctionRoots₂.nonempty_place_of_isFunField hB.2.2.2.2
  have hV' : ∃ W ∈ insert V Z, W ≠ ⊤ := ⟨V, Set.mem_insert _ _, hV⟩
  have zz : InertiaOff₂ (insert V Z) ⊆ InertiaOff₂ Z := fun g ⟨s, ⟨a, b⟩, c⟩ => ⟨s, ⟨a, fun h => b (Or.inr h)⟩, c⟩
  let π₀ : De →* De.map π := π.subgroupMap De
  obtain ⟨J, _, ξ, y, hξ⟩ := fam hFG hB H _ hH (hZ.insert V) hV' De hD ψ ψo (fun g hg => ψI g (zz hg)) a ha ψa hP π₀
    (by convert πo.preimage (continuous_subtype_val (p := (· ∈ De))); ext g; exact Subtype.ext_iff) fun g hg => Subtype.ext (πI _ (zz hg))
  obtain ⟨r, hr, c1, c2, F', hF, c3⟩ := cst hB H hH
  obtain ⟨F, rfl⟩ : ∃ F : H, F.1 = F' := ⟨⟨_, hF⟩, rfl⟩
  obtain ⟨e1, e2⟩ := h1 l p ka K hB H hH
  have hn : De.Normal := ⟨fun g hg h => (hD _).2 ⟨Subtype.prop _, fun x ⟨n, hn, hx⟩ => by
    have := ((hD g).1 hg).2 (h.1.symm x) ⟨n, hn, by rw [← map_pow, hx]⟩
    show h.1 (g.1 (h.1.symm x)) = x
    rw [this, AlgEquiv.apply_symm_apply]⟩⟩
  have := JacobsonUnits.loc hm
  let ε : MonoidAlgebra O (De.map π) →ₐ[O] O := MonoidAlgebra.lift O O _ 1
  have hε := JacobsonUnits.jac hP ε (by simp [ε])
  let _ := Fintype.ofFinite (De.map π)
  let cj : H → De →* De := fun h => (MulAut.conjNormal h : MulAut De).toMonoidHom
  have cc : ∀ h, Continuous (cj h) := fun h => Continuous.subtype_mk (f := fun g : De => h * g.1 * h⁻¹) (by fun_prop) _
  obtain ⟨m, A, hA, tr⟩ := CocycleTrace.main hi hξ ε hε ((Algebra.ofId O (PadicAlgClosure₃ l)).mapMatrix.comp (Algebra.leftMulMatrix (MonoidAlgebra.basis _ O)))
    ((Matrix.map_injective hi).comp (Algebra.leftMulMatrix_injective _)) (cj F⁻¹) (cj F) (cc _) (fun g hg => conj_mem_inertiaOff₂ _ _ hg _) (cc _) (fun g hg => conj_mem_inertiaOff₂ _ _ hg _)
    (fun g => by simp [cj]) (fun g => by simp [cj, ε, TwistedGroupRingMap.tw])
  obtain ⟨hp, hlp, _, _, -⟩ := id hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨q, hq⟩ := nu (l := l) (O := O) (p ^ r) fun h => hlp ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 ((Fact.out : l.Prime).dvd_of_dvd_pow h))
  obtain ⟨x, hx⟩ : ∃ x : PlaceOrbitQuotient H → H, ∀ o : PlaceOrbitQuotient H, o.out ≠ ⊤ → (x o).1 = fr p H o.out :=
    ⟨fun o => if h : o.out ≠ ⊤ then ⟨_, (e2 _ h).1⟩ else 1, fun o h => by simp only [dif_pos h]⟩
  let T := ((fin H hH V).inter_of_left {o | IsPlaceOff Z o.out}).toFinset
  have hT : ∀ o, o ∈ T ↔ below o.out = V ∧ IsPlaceOff Z o.out := fun o => Set.Finite.mem_toFinset _
  let i := MonoidAlgebra.mapDomainAlgHom O O (De.map π).subtype
  have d1 : ∀ o : PlaceOrbitQuotient H, o.out ≠ ⊤ → 1 ≤ dg p H o.out := fun o ho => (e2 _ ho).2.1.1
  obtain ⟨n, k, u, hu, top⟩ := LeadingCoefficient.top ε hε m A hA i T (fun o => dg p H o.out) (fun o ho => d1 o ((hT o).1 ho).2.1) (fun o => π (x o)) (fun o => ψ (x o))
    r hr (π F) (q * ψ F)
  have hf : ∀ n, {o : PlaceOrbitQuotient H | IsPlaceOff (insert V Z) o.out ∧ dg p H o.out = n}.Finite := fun n => (e1 n).subset fun o ho => ⟨ho.1.1, ho.2⟩
  obtain ⟨D, w, w0, hw⟩ := exU _ _ (fun o => TwistedGroupRingMap.tw π ψ (x o)) hf (fun o ho => d1 o ho.1) m r hr
    (Matrix.of fun b b' => MonoidAlgebra.single (π F) (q * ψ F).val * i (A b b')) (MonoidAlgebra.single (π F) (q * ψ F).val)
  refine ⟨n, k, u, hu, fun R _ _ _ d ρ κ hκ => ⟨_, _, ⟨?_, fun N => ?_⟩, top R d ρ _ _ rfl rfl⟩⟩
  · rw [← constantCoeff_apply, map_mul, map_prod, Finset.prod_eq_one fun o ho => ?_]
    · simp [coeff_expand hr, coeff_zero_eq_eval_zero]
    · simp [coeff_expand (d1 o ((hT o).1 ho).2.1), coeff_zero_eq_eval_zero]
  rw [finprod_congr fun o : PlaceOrbitQuotient H => finprod_congr fun ho : IsPlaceOff Z (Quot.out o) ∧ _ => by rw [← hx o ho.1.1, hκ]]
  refine spl _ (fun o : PlaceOrbitQuotient H => IsPlaceOff (insert V Z) o.out) T _ (fun o => ?_) (fun o ho h => h.2 (Or.inl ((hT o).1 ho).1)) N (fin_lt _ _ hf N) _
    (fun o => by rw [coeff_zero_eq_eval_zero, eval_charpolyRev]) _ _ ((hw R _ ρ.toRingHom).1 ?_ N)
  · rw [hT]; simp only [IsPlaceOff, Set.mem_insert_iff]; tauto
  refine LeadingCoefficient.det_powerSeries_block_matrix_eq_one hS (PadicAlgClosure₃ l) hi D (fun n => w.map (PowerSeries.coeff n)) w0 (fun d τ => (hw _ _ τ.toRingHom).2 ?_) R d ρ
  let σ : H →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) := τ.toMonoidHom.comp (TwistedGroupRingMap.tw π ψ)
  obtain ⟨f, f1, f2⟩ := rc H hH (insert V Z) σ (((FoxDerivatives.lc π πo).prodMk (FoxDerivatives.lc ψ ψo)).comp fun b => τ (MonoidAlgebra.single b.1 b.2.val))
    fun g hg => by simp [σ, TwistedGroupRingMap.tw, πI g (zz hg), ψI g (zz hg), ← MonoidAlgebra.one_def]
  have f3 : ∀ g : H, du f g = σ g := fun g => by rw [du, ← Subgroup.coe_inv, f2, inv_inv, transpose_transpose]
  have f4 : ∀ g : De, (τ.comp i) (TwistedGroupRingMap.tw π₀ (ψ.comp De.subtype) g) = σ g := fun g => by simp [σ, TwistedGroupRingMap.tw, i, π₀]
  refine LogarithmicDerivative.main _ _ (fun o => σ (x o)) (fin_lt _ _ hf) (fun o ho => d1 o ho.1) r hr
    (fun o ho => c2 _ (e2 _ ho.1).1 _ fun c hc => AffineCurveCorrespondences.frobenius_apply_of_mem_kSet p (e2 _ ho.1).2.1 hc) _ _ fun j hj => ?_
  obtain ⟨T', t1, t2⟩ := (hTM l p ka K hB H _ d f hH (hZ.insert V) hV' f1).2 (F ^ j : H) (F ^ j).2 (r * j) r (Nat.mul_pos hr hj) (c3 j) c1
  obtain ⟨e, he⟩ := zc H (insert V Z) De hD f _ fun g => (f4 g).trans (f3 g).symm
  have it : ∀ (j : ℕ) (g : De), ((cj F⁻¹)^[j] g).1 = (F ^ j)⁻¹ * g * F ^ j := fun j g => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', pow_succ]; simp [cj, mul_assoc] at ih ⊢; simp [ih, mul_assoc]
  have t3 := tr _ (τ.comp i) (σ F) (fun g => by rw [f4, f4, ← map_mul, ← map_mul]; simp [cj, mul_assoc]) j (e.conj T') fun z g => by
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, he, he, t1, f3, map_pow, it]; rfl
  rw [LinearMap.trace_conj'] at t3
  have s1 : τ (MonoidAlgebra.single (π F) (q * ψ F).val) = ((p : PadicAlgClosure₃ l) ^ r) • σ F := by
    rw [Units.val_mul, ← MonoidAlgebra.smul_single', map_smul, hq, ← algebraMap_smul (PadicAlgClosure₃ l), map_natCast, Nat.cast_pow]; rfl
  have s2 : bm τ.toRingHom (Matrix.of fun b b' => MonoidAlgebra.single (π F) (q * ψ F).val * i (A b b')) =
      ((p : PadicAlgClosure₃ l) ^ r) • Matrix.of fun a b : Fin m × Fin d => (σ F * (τ.comp i) (A a.1 b.1)) a.2 b.2 := by
    ext a b
    show τ (_ * _) a.2 b.2 = _
    rw [map_mul, s1, smul_mul_assoc]; rfl
  rw [t3, f3, map_pow, sn] at t2
  show _ = _ * ((τ _ ^ j).trace - _)
  rw [s1, s2, _root_.smul_pow, _root_.smul_pow, trace_smul, trace_smul, ← smul_sub, smul_eq_mul, ← mul_assoc, ← pow_mul, ← t2]
  refine finsum_congr fun o => finsum_congr fun ho => ?_
  rw [← hx o ho.1.1, ← Subgroup.coe_inv, ← Subgroup.coe_pow, f2, trace_transpose, inv_pow, inv_inv, map_pow]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TopTermFormula
