import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.ResidueField
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.Products
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.KappaLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteFourierExpansion
section
open Polynomial Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.PowerBasisDecomposition
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F} {A : Type} [CommRing A] [Algebra F A]

lemma repr_aeval (pb : PowerBasis F A) {f : F[X]} (hf : f.natDegree < pb.dim) (j : Fin pb.dim) :
    pb.basis.repr (aeval pb.gen f) j = f.coeff j := by
  have h : aeval pb.gen f = ∑ i : Fin pb.dim, f.coeff i • pb.basis i := by
    rw [aeval_eq_sum_range' hf, ← Fin.sum_univ_eq_sum_range (fun i => f.coeff i • pb.gen ^ i)]
    simp [PowerBasis.coe_basis]
  rw [h, Basis.repr_sum_self]

lemma repr_int (pb : PowerBasis F A) (hn : 0 < pb.dim) {P : (oF F)[X]} (hP : P.Monic)
    (hd : P.natDegree = pb.dim) (h0 : aeval pb.gen (P.map (algebraMap (oF F) F)) = 0) (k : ℕ) (j : Fin pb.dim) :
    pb.basis.repr (pb.gen ^ k) j ∈ oF F := by
  have hr : ((X ^ k : (oF F)[X]) %ₘ P).natDegree < pb.dim := hd ▸ natDegree_modByMonic_lt _ hP (by
    rintro rfl; simp at hd; omega)
  have h1 : (X ^ k : (oF F)[X]) %ₘ P + P * ((X ^ k : (oF F)[X]) /ₘ P) = X ^ k := modByMonic_add_div _ _
  have h2 := congrArg (fun p => aeval pb.gen (p.map (algebraMap (oF F) F))) h1
  simp only [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, h0, zero_mul, add_zero,
    Polynomial.map_pow, map_X, map_pow, aeval_X] at h2
  rw [← h2, repr_aeval pb (natDegree_map_le.trans_lt hr), coeff_map]
  exact (((X ^ k : (oF F)[X]) %ₘ P).coeff j).2

lemma mul_mem_monogenicOrder {X : A} {x y : A} (hx : x ∈ MonogenicOrder (F := F) X) (hy : y ∈ MonogenicOrder (F := F) X) : x * y ∈ MonogenicOrder (F := F) X := by
  have h : MonogenicOrder (F := F) X * MonogenicOrder (F := F) X ≤ MonogenicOrder (F := F) X := by
    rw [MonogenicOrder, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨m + n, pow_add _ _ _⟩
  exact h (Submodule.mul_mem_mul hx hy)

theorem isSelfDualOrder_powerBasis_last_coord (hF : LF F q ϖ) (pb : PowerBasis F A) (hn : 0 < pb.dim)
    (hk : ∀ k j, pb.basis.repr (pb.gen ^ k) j ∈ oF F) :
    IsSelfDualOrder (pb.basis.coord ⟨pb.dim - 1, by omega⟩) pb.gen := by
  let l : Fin pb.dim := ⟨pb.dim - 1, by omega⟩
  change IsSelfDualOrder (pb.basis.coord l) pb.gen
  have hcR : ∀ r ∈ MonogenicOrder (F := F) pb.gen, pb.basis.coord l r ∈ oF F := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x h => obtain ⟨k, rfl⟩ := h; exact hk k l
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul s x _ hx =>
      have h1 : pb.basis.coord l (s • x) = (s : F) * pb.basis.coord l x := by
        rw [show s • x = (s : F) • x from rfl, map_smul, smul_eq_mul]
      rw [h1]; exact mul_mem s.2 hx
  have hb : ∀ i : Fin pb.dim, pb.basis i = pb.gen ^ (i : ℕ) := fun i => by simp [PowerBasis.coe_basis]
  have hb0 : ∀ k, k + 1 < pb.dim → pb.basis.coord l (pb.gen ^ k) = 0 := by
    intro k hk'
    have h1 := hb ⟨k, by omega⟩
    simp only at h1
    rw [← h1, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg]
    intro e
    have := congrArg Fin.val e
    simp [l] at this
    omega
  have hb1 : ∀ k, k + 1 = pb.dim → pb.basis.coord l (pb.gen ^ k) = 1 := by
    intro k hk'
    have h1 := hb ⟨k, by omega⟩
    simp only at h1
    rw [← h1, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_pos]
    exact Fin.ext (by simp [l]; omega)
  intro y
  constructor
  · intro hy
    have key : ∀ d, ∀ hd : d < pb.dim, pb.basis.repr y ⟨pb.dim - 1 - d, by omega⟩ ∈ oF F := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        let j : Fin pb.dim := ⟨pb.dim - 1 - d, by omega⟩
        change pb.basis.repr y j ∈ oF F
        have hc : pb.basis.coord l (pb.gen ^ d * y) ∈ oF F :=
          (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ hF).2 ((hy _ (Submodule.subset_span ⟨d, rfl⟩) : _))
        have hexp : pb.basis.coord l (pb.gen ^ d * y) =
            ∑ i, pb.basis.repr y i * pb.basis.coord l (pb.gen ^ (d + (i : ℕ))) := by
          conv_lhs => rw [← pb.basis.sum_repr y]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_smul_comm, map_smul, smul_eq_mul, hb, ← pow_add]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hb1 (d + (j : ℕ)) (by simp [j]; omega), mul_one] at hexp
        have h2 : pb.basis.repr y j = pb.basis.coord l (pb.gen ^ d * y) -
            ∑ i ∈ Finset.univ.erase j, pb.basis.repr y i * pb.basis.coord l (pb.gen ^ (d + (i : ℕ))) := by
          rw [hexp]; ring
        rw [h2]
        refine sub_mem hc (sum_mem fun i hi => ?_)
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have hij' : (i : ℕ) ≠ pb.dim - 1 - d := fun e => hij (Fin.ext e)
        have hi' := i.2
        by_cases hlt : d + (i : ℕ) + 1 < pb.dim
        · rw [hb0 _ hlt, mul_zero]; exact zero_mem _
        · have h3 := ih (pb.dim - 1 - i) (by omega) (by omega)
          have e : (⟨pb.dim - 1 - (pb.dim - 1 - (i : ℕ)), by omega⟩ : Fin pb.dim) = i := Fin.ext (by simp; omega)
          rw [e] at h3
          exact mul_mem h3 (hk _ l)
    rw [← pb.basis.sum_repr y]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi' := i.2
    have h3 := key (pb.dim - 1 - i) (by omega)
    have e : (⟨pb.dim - 1 - (pb.dim - 1 - (i : ℕ)), by omega⟩ : Fin pb.dim) = i := Fin.ext (by simp; omega)
    rw [e] at h3
    rw [hb]
    exact Submodule.smul_mem _ (⟨_, h3⟩ : oF F) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hy x hx
    exact (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ hF).1 (hcR _ (mul_mem_monogenicOrder hx hy))
end UnitaryTraceFormula.Fl.PowerBasisDecomposition

namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.PowerBasisDecomposition

theorem lastCoeffSelfDual_holds : LastCoeffSelfDual := by
  intro F _ q ϖ hF f0 hf0
  have hf := hf0.map (algebraMap (oF F) F)
  have hdeg : (f0.map (algebraMap (oF F) F)).natDegree = f0.natDegree := hf0.natDegree_map _
  by_cases hn : f0.natDegree = 0
  · have h1 : f0 = 1 := hf0.natDegree_eq_zero.1 hn
    have h2 : ∀ y : AdjoinRoot (f0.map (algebraMap (oF F) F)), y = 0 := fun y => by
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
      rw [AdjoinRoot.mk_eq_zero, h1, Polynomial.map_one]
      exact one_dvd _
    intro y
    rw [h2 y]
    exact ⟨fun _ => zero_mem _, fun _ x _ => by simp⟩
  · let pb := AdjoinRoot.powerBasis' hf
    have hd : pb.dim = f0.natDegree := hdeg
    have hpos : 0 < pb.dim := by omega
    have h0 : aeval pb.gen (f0.map (algebraMap (oF F) F)) = 0 := by
      change aeval (AdjoinRoot.root _) _ = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h1 := isSelfDualOrder_powerBasis_last_coord hF pb hpos (repr_int pb hpos hf0 hd.symm h0)
    have e : topCoefficientFunctional f0 hf0 = pb.basis.coord ⟨pb.dim - 1, by omega⟩ := LinearMap.ext fun y => by
      change ((AdjoinRoot.modByMonicHom hf) y).coeff (f0.natDegree - 1) =
        ((AdjoinRoot.modByMonicHom hf) y).coeff ((f0.map (algebraMap (oF F) F)).natDegree - 1)
      rw [hdeg]
    rw [e]
    exact h1

theorem selfDualNondegenerate_holds : SelfDualNondegenerate := by
  intro F _ q ϖ A _ _ X lam hF hfd hint hs z hz
  haveI := UnitaryTraceFormula.SchwartzProductAlgebras.gd hF
  by_contra h
  obtain ⟨x, hx⟩ := UnitaryTraceFormula.SchwartzProductAlgebras.exists_apply_mul_ne_zero_of_isSelfDualOrder hF hint hs z h
  exact hx (by rw [mul_comm]; exact hz x)
end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
section
open Polynomial Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.PowerBasisDecomposition
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F} {A : Type} [CommRing A] [Algebra F A]

lemma mp_int (hF : LF F q ϖ) [FiniteDimensional F A] {X : A} (hint : IsIntegral (oF F) X) :
    ∃ P : (oF F)[X], P.Monic ∧ P.map (algebraMap (oF F) F) = minpoly F X := by
  haveI hg := UnitaryTraceFormula.SchwartzProductAlgebras.gd hF
  haveI := hg.dvr
  haveI := UnitaryTraceFormula.IntegralClosureIndex.frac hF
  obtain ⟨f, hf, h0⟩ := hint
  have hd : minpoly F X ∣ f.map (algebraMap (oF F) F) :=
    minpoly.dvd F X (by rw [aeval_map_algebraMap, aeval_def]; exact h0)
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hf hd
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) X)
  rw [hm.leadingCoeff, C_1, mul_one] at hg
  exact ⟨g, monic_of_injective (IsFractionRing.injective (oF F) F) (hg ▸ hm), hg⟩

theorem exists_isSelfDualOrder (hF : LF F q ϖ) [FiniteDimensional F A] {X : A} (hadj : Algebra.adjoin F {X} = ⊤)
    (hint : IsIntegral (oF F) X) : ∃ c : A →ₗ[F] F, IsSelfDualOrder c X := by
  have hXF : IsIntegral F X := Algebra.IsIntegral.isIntegral X
  let pb := PowerBasis.ofAdjoinEqTop hXF hadj
  by_cases hn : pb.dim = 0
  · haveI : IsEmpty (Fin pb.dim) := by rw [hn]; infer_instance
    have h2 : ∀ y : A, y = 0 := fun y => by
      rw [← pb.basis.sum_repr y]; simp
    exact ⟨0, fun y => by
      rw [h2 y]
      exact ⟨fun _ => zero_mem _, fun _ x _ => by simp⟩⟩
  · obtain ⟨P, hP, hm⟩ := mp_int hF hint
    have hpos : 0 < pb.dim := by omega
    have hd : P.natDegree = pb.dim := by
      rw [PowerBasis.ofAdjoinEqTop_dim, ← hm, hP.natDegree_map]
    have h0 : aeval pb.gen (P.map (algebraMap (oF F) F)) = 0 := by
      rw [hm]; exact minpoly.aeval F X
    exact ⟨_, isSelfDualOrder_powerBasis_last_coord hF pb hpos (repr_int pb hpos hP hd h0)⟩

theorem fac (hF : LF F q ϖ) [FiniteDimensional F A] {X : A} (hadj : Algebra.adjoin F {X} = ⊤)
    (hint : IsIntegral (oF F) X) (l : A →ₗ[F] F) (hnd : ∀ y : A, y ≠ 0 → ∃ x, l (x * y) ≠ 0) :
    ∃ u : Aˣ, IsSelfDualOrder (l ∘ₗ LinearMap.mulLeft F (u : A)) X := by
  haveI := UnitaryTraceFormula.SchwartzProductAlgebras.gd hF
  obtain ⟨c, hc⟩ := exists_isSelfDualOrder hF hadj hint
  let Φ : A →ₗ[F] Module.Dual F A := (LinearMap.mul F A).compr₂ l
  have hΦ : ∀ u x, Φ u x = l (u * x) := fun u x => rfl
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun u hu => by
    by_contra h
    obtain ⟨x, hx⟩ := hnd u h
    apply hx
    rw [mul_comm, ← hΦ, hu]
    rfl
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := F) (V := A)).symm).1 hinj
  obtain ⟨u, hu⟩ := hsurj c
  have hu' : ∀ x, l (u * x) = c x := fun x => by rw [← hΦ, hu]
  have hcnd := UnitaryTraceFormula.SchwartzProductAlgebras.exists_apply_mul_ne_zero_of_isSelfDualOrder hF hint hc
  have hi : Function.Injective (LinearMap.mulLeft F u) :=
    (injective_iff_map_eq_zero (LinearMap.mulLeft F u)).2 fun v hv => by
      have hv' : u * v = 0 := hv
      by_contra h
      obtain ⟨x, hx⟩ := hcnd v h
      apply hx
      rw [← hu', show u * (x * v) = x * (u * v) by ring, hv', mul_zero, map_zero]
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hi 1
  have hw' : u * w = 1 := hw
  refine ⟨⟨u, w, hw', by rw [mul_comm]; exact hw'⟩, ?_⟩
  have e : l ∘ₗ LinearMap.mulLeft F u = c := LinearMap.ext hu'
  change IsSelfDualOrder (l ∘ₗ LinearMap.mulLeft F u) X
  rw [e]
  exact hc
end UnitaryTraceFormula.Fl.PowerBasisDecomposition
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.KappaLatticeIdentity
theorem fib_sum {T S : Type} (f : T → S) (G : S → ℤ) (n : ℕ) (hn0 : n ≠ 0) (hfin : (Function.support G).Finite)
    (exists_place_above₆ : ∀ s, G s ≠ 0 → Nat.card {t // f t = s} = n) : ∑ᶠ t, G (f t) = n * ∑ᶠ s, G s := by
  have hf : ∀ s, G s ≠ 0 → Finite {t // f t = s} := fun s hs =>
    Nat.finite_of_card_ne_zero (by rw [exists_place_above₆ s hs]; exact hn0)
  have hT : (Function.support fun t => G (f t)).Finite := by
    refine (hfin.biUnion (t := fun s => {t | f t = s}) fun s hs => ?_).subset ?_
    · exact Set.finite_coe_iff.1 (hf s hs)
    · intro t ht; exact Set.mem_biUnion (x := f t) ht rfl
  rw [finsum_eq_sum_of_support_subset (s := hT.toFinset) _ (by simp),
    finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (by simp), Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (s := hT.toFinset) (t := hfin.toFinset) (g := f)
      (fun t ht => by simpa using ht)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : G s ≠ 0 := by simpa using hs
  have hc : (hT.toFinset.filter fun t => f t = s).card = n := by
    rw [← exists_place_above₆ s hs']
    refine (Nat.subtype_card _ fun t => ?_).symm
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hs', h⟩⟩
  rw [Finset.sum_congr rfl (g := fun _ => G s) (fun t ht => by rw [(Finset.mem_filter.1 ht).2]),
    Finset.sum_const, hc, nsmul_eq_mul]
section W
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A]
theorem wf_fin (q : ℕ) (lam : A →ₗ[F] F) (X x y : A)
    (hfs : {L : Submodule (oF F) A | L ∈ StableLatticesUnder F X ∧ x ∈ L ∧ y ∈ dl lam L}.Finite) :
    Function.HasFiniteSupport (fun L : StableLatticesUnder F X => sg q X L.1 * if x ∈ L.1 ∧ y ∈ dl lam L.1 then (1 : ℤ) else 0) := by
  refine Set.Finite.subset (hfs.preimage Subtype.val_injective.injOn) ?_
  intro L hL
  by_cases h : x ∈ L.1 ∧ y ∈ dl lam L.1
  · exact ⟨L.2, h.1, h.2⟩
  · simp [Function.mem_support, h] at hL
theorem wf_lin {ι : Type} (q : ℕ) (lam : A →ₗ[F] F) (X : A) (S : Finset ι) (w : ι → ℤ) (x y : ι → A)
    (hfs : ∀ u ∈ S, {L : Submodule (oF F) A | L ∈ StableLatticesUnder F X ∧ x u ∈ L ∧ y u ∈ dl lam L}.Finite) :
    ∑ u ∈ S, w u * SignedLatticeCount q lam X (x u) (y u) =
      ∑ᶠ L : StableLatticesUnder F X, sg q X L.1 * ∑ u ∈ S, w u * if x u ∈ L.1 ∧ y u ∈ dl lam L.1 then 1 else 0 := by
  have h1 : ∀ u ∈ S, w u * SignedLatticeCount q lam X (x u) (y u) =
      ∑ᶠ L : StableLatticesUnder F X, w u * (sg q X L.1 * if x u ∈ L.1 ∧ y u ∈ dl lam L.1 then 1 else 0) := fun u _ => by
    unfold SignedLatticeCount; rw [mul_finsum]
  rw [Finset.sum_congr rfl h1, sum_finsum_comm]
  · refine finsum_congr fun L => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; ring
  · intro u hu
    refine Set.Finite.subset (wf_fin q lam X _ _ (hfs u hu)) fun L hL => ?_
    rw [Function.mem_support] at hL ⊢
    exact right_ne_zero_of_mul hL
end W
theorem ND_prod_and_ND_factors {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂]
    [Algebra F A₂] {X₁ : A₁} {X₂ : A₂} {l₁ : A₁ →ₗ[F] F} {l₂ : A₂ →ₗ[F] F}
    (hD : Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂)) :
    NondegenerateFunctionalData F q ϖ ((X₁, X₂) : A₁ × A₂) (l₁.coprod l₂) ∧ NondegenerateFunctionalData F q ϖ X₁ l₁ ∧ NondegenerateFunctionalData F q ϖ X₂ l₂ := by
  obtain ⟨hF, hQ, hfd, hadj, hint, hs⟩ := hD
  haveI := UnitaryTraceFormula.SchwartzProductAlgebras.gd hF
  have hnd := UnitaryTraceFormula.SchwartzProductAlgebras.exists_apply_mul_ne_zero_of_isSelfDualOrder hF hint hs
  haveI f1 : FiniteDimensional F A₁ :=
    Module.Finite.of_surjective (LinearMap.fst F A₁ A₂) LinearMap.fst_surjective
  haveI f2 : FiniteDimensional F A₂ :=
    Module.Finite.of_surjective (LinearMap.snd F A₁ A₂) LinearMap.snd_surjective
  have adj1 : Algebra.adjoin F {X₁} = ⊤ := by
    have h := AlgHom.map_adjoin (AlgHom.fst F A₁ A₂) {(X₁, X₂)}
    rw [hadj, Set.image_singleton, Algebra.map_top] at h
    rw [show X₁ = AlgHom.fst F A₁ A₂ (X₁, X₂) from rfl, ← h]
    exact (AlgHom.range_eq_top _).2 fun x => ⟨(x, 0), rfl⟩
  have adj2 : Algebra.adjoin F {X₂} = ⊤ := by
    have h := AlgHom.map_adjoin (AlgHom.snd F A₁ A₂) {(X₁, X₂)}
    rw [hadj, Set.image_singleton, Algebra.map_top] at h
    rw [show X₂ = AlgHom.snd F A₁ A₂ (X₁, X₂) from rfl, ← h]
    exact (AlgHom.range_eq_top _).2 fun x => ⟨(0, x), rfl⟩
  have int1 : IsIntegral (oF F) X₁ := UnitaryTraceFormula.SchwartzProductAlgebras.int_map (AlgHom.fst F A₁ A₂) hint
  have int2 : IsIntegral (oF F) X₂ := UnitaryTraceFormula.SchwartzProductAlgebras.int_map (AlgHom.snd F A₁ A₂) hint
  have nd1 : ∀ y : A₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0 := fun y hy => by
    obtain ⟨x, hx⟩ := hnd (y, 0) (fun e => hy (congrArg Prod.fst e))
    exact ⟨x.1, by simpa using hx⟩
  have nd2 : ∀ y : A₂, y ≠ 0 → ∃ x, l₂ (x * y) ≠ 0 := fun y hy => by
    obtain ⟨x, hx⟩ := hnd (0, y) (fun e => hy (congrArg Prod.snd e))
    exact ⟨x.2, by simpa using hx⟩
  exact ⟨⟨hF, hfd, hadj, hint, hnd⟩, ⟨hF, f1, adj1, int1, nd1⟩, ⟨hF, f2, adj2, int2, nd2⟩⟩
end UnitaryTraceFormula.Fl.KappaLatticeIdentity
namespace UnitaryTraceFormula.Fl
def ShiftedProductIdentity : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ∀ (k₁ : ℕ) (e₁ π₁ : Fin k₁ → A₁) (s₁ : Finset (Fin k₁)) (k₂ : ℕ) (e₂ π₂ : Fin k₂ → A₂) (s₂ : Finset (Fin k₂)),
  Dec (F := F) a b e₁ π₁ s₁ → IsFactorUniformiserFamily (F := F) e₁ π₁ → Dec (F := F) a b e₂ π₂ s₂ → IsFactorUniformiserFamily (F := F) e₂ π₂ → ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
  ((∑ p ∈ (Finset.univ : Finset (Fin k₂)).powerset ×ˢ (Finset.univ : Finset (Fin k₁)).powerset, (-1 : ℤ) ^ (p.1.card + p.2.card) *
      SignedLatticeCount q (l₁.coprod l₂) ((X₁, X₂) : A₁ × A₂) ((1 : A₁), sh e₂ π₂ p.1 1)
        (sh e₁ π₁ p.2 (algebraMap F A₁ (ϖ ^ (2 * M))), algebraMap F A₂ (ϖ ^ (2 * M))) : ℤ) : ℚ) =
    (-(q : ℚ)) ^ (chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂))) *
      ((∑ U ∈ (Finset.univ : Finset (Fin k₁)).powerset, (-1 : ℤ) ^ U.card *
        SignedLatticeCount q l₁ X₁ 1 (sh e₁ π₁ U (algebraMap F A₁ (ϖ ^ (2 * M)))) : ℤ) : ℚ) *
      ((∑ U ∈ (Finset.univ : Finset (Fin k₂)).powerset, (-1 : ℤ) ^ U.card *
        SignedLatticeCount q l₂ X₂ (sh e₂ π₂ U 1) (algebraMap F A₂ (ϖ ^ (2 * M))) : ℤ) : ℚ)
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl
open KappaLatticeIdentity in
theorem prd (fs0 : StableLatticeFiniteness) (prj : ProjectionStableLattices) (fib : GraphLatticeFibreCount) (latticeSignProduct_holds₂ : LatticeSignProduct) (pw : AlternatingSumProductIdentity) (pw1 : AlternatingDualSumSupport) (pw2 : AlternatingSumSupport) : ShiftedProductIdentity := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD hr1 hr2 k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hu₁ hd₂ hu₂
  obtain ⟨ndP, nd1, nd2⟩ := ND_prod_and_ND_factors hD
  obtain ⟨N₀, hP⟩ := pw F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2 k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hu₁ hd₂ hu₂
  obtain ⟨N₁, hP1⟩ := pw1 F q ϖ a b A₁ X₁ l₁ nd1 hr1 k₁ e₁ π₁ s₁ hd₁ hu₁
  obtain ⟨N₂, hP2⟩ := pw2 F q ϖ a b A₂ X₂ l₂ nd2 hr2 k₂ e₂ π₂ s₂ hd₂ hu₂
  obtain ⟨hm, hsg⟩ := latticeSignProduct_holds₂ F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2
  have exists_place_above₆ := fib F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2
  have hprj := prj F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2
  refine ⟨N₀ + N₁ + N₂, fun M hM => ?_⟩
  replace hP := hP M (by omega)
  replace hP1 := hP1 M (by omega)
  replace hP2 := hP2 M (by omega)
  have hϖ : ϖ ≠ 0 := hD.1.ne
  generalize hc₁ : algebraMap F A₁ (ϖ ^ (2 * M)) = c₁ at hP hP1 ⊢
  generalize hc₂ : algebraMap F A₂ (ϖ ^ (2 * M)) = c₂ at hP hP2 ⊢
  have uc₁ : IsUnit c₁ := hc₁ ▸ (isUnit_iff_ne_zero.2 (pow_ne_zero _ hϖ)).map (algebraMap F A₁)
  have uc₂ : IsUnit c₂ := hc₂ ▸ (isUnit_iff_ne_zero.2 (pow_ne_zero _ hϖ)).map (algebraMap F A₂)
  have v1 : ∀ U, IsUnit (sh e₁ π₁ U 1) := unit_shU hd₁ hu₁
  have v2 : ∀ U, IsUnit (sh e₂ π₂ U 1) := unit_shU hd₂ hu₂
  have w1 : ∀ U, IsUnit (sh e₁ π₁ U c₁) := fun U => by
    rw [show sh e₁ π₁ U c₁ = c₁ * sh e₁ π₁ U 1 by simp [sh]]; exact uc₁.mul (v1 U)
  have fs : ∀ {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}, NondegenerateFunctionalData F q ϖ X lam → ∀ {x y : A}, IsUnit x → IsUnit y →
      {L : Submodule (oF F) A | L ∈ StableLatticesUnder F X ∧ x ∈ L ∧ y ∈ dl lam L}.Finite := fun {A} _ _ {X lam} nd {x y} hx hy => by
    have := fs0 F q ϖ A X lam nd hx.unit hy.unit
    rwa [hx.unit_spec, hy.unit_spec] at this
  have fsP : ∀ p : Finset (Fin k₂) × Finset (Fin k₁), {L : Submodule (oF F) (A₁ × A₂) | L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂) ∧
      ((1 : A₁), sh e₂ π₂ p.1 1) ∈ L ∧ (sh e₁ π₁ p.2 c₁, c₂) ∈ dl (l₁.coprod l₂) L}.Finite := fun p =>
    fs ndP (Prod.isUnit_iff.2 ⟨isUnit_one, v2 _⟩) (Prod.isUnit_iff.2 ⟨w1 _, uc₂⟩)
  have fs1 : ∀ U, {L : Submodule (oF F) A₁ | L ∈ StableLatticesUnder F X₁ ∧ (1 : A₁) ∈ L ∧ sh e₁ π₁ U c₁ ∈ dl l₁ L}.Finite := fun U =>
    fs nd1 isUnit_one (w1 U)
  have fs2 : ∀ U, {L : Submodule (oF F) A₂ | L ∈ StableLatticesUnder F X₂ ∧ sh e₂ π₂ U 1 ∈ L ∧ c₂ ∈ dl l₂ L}.Finite := fun U =>
    fs nd2 (v2 U) uc₂
  have f1 : {P : StableLatticesUnder F X₁ | AlternatingDualMembershipSum l₁ e₁ π₁ c₁ P.1 ≠ 0}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Finset.univ : Finset (Fin k₁)).powerset)
      (fun U _ => (fs1 U).preimage Subtype.val_injective.injOn)) ?_
    intro P hPn
    have h1 := hP1 P.1 P.2 hPn
    by_contra hno
    apply hPn
    unfold AlternatingDualMembershipSum
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [if_neg, mul_zero]
    intro hU'
    exact hno (Set.mem_biUnion hU ⟨P.2, h1, hU'⟩)
  have f2 : {Q : StableLatticesUnder F X₂ | AlternatingMembershipSum e₂ π₂ Q.1 ≠ 0}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Finset.univ : Finset (Fin k₂)).powerset)
      (fun U _ => (fs2 U).preimage Subtype.val_injective.injOn)) ?_
    intro Q hQn
    have h2 := hP2 Q.1 Q.2 hQn
    by_contra hno
    apply hQn
    unfold AlternatingMembershipSum
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [if_neg, mul_zero]
    intro hU'
    exact hno (Set.mem_biUnion hU ⟨Q.2, hU', h2⟩)
  have hE : (∑ U ∈ (Finset.univ : Finset (Fin k₁)).powerset, (-1 : ℤ) ^ U.card * SignedLatticeCount q l₁ X₁ 1 (sh e₁ π₁ U c₁)) =
      ∑ᶠ P : StableLatticesUnder F X₁, sg q X₁ P.1 * AlternatingDualMembershipSum l₁ e₁ π₁ c₁ P.1 := by
    rw [wf_lin q l₁ X₁ _ (fun U => (-1 : ℤ) ^ U.card) (fun _ => 1) (fun U => sh e₁ π₁ U c₁) (fun U _ => fs1 U)]
    refine finsum_congr fun P => ?_
    by_cases h1 : (1 : A₁) ∈ P.1
    · simp only [h1, true_and]; rfl
    · have h0 : AlternatingDualMembershipSum l₁ e₁ π₁ c₁ P.1 = 0 := by_contra fun h => h1 (hP1 P.1 P.2 h)
      rw [h0]; simp [h1]
  have hF : (∑ U ∈ (Finset.univ : Finset (Fin k₂)).powerset, (-1 : ℤ) ^ U.card * SignedLatticeCount q l₂ X₂ (sh e₂ π₂ U 1) c₂) =
      ∑ᶠ Q : StableLatticesUnder F X₂, sg q X₂ Q.1 * AlternatingMembershipSum e₂ π₂ Q.1 := by
    rw [wf_lin q l₂ X₂ _ (fun U => (-1 : ℤ) ^ U.card) (fun U => sh e₂ π₂ U 1) (fun _ => c₂) (fun U _ => fs2 U)]
    refine finsum_congr fun Q => ?_
    by_cases h2 : c₂ ∈ dl l₂ Q.1
    · simp only [h2, and_true]; rfl
    · have h0 : AlternatingMembershipSum e₂ π₂ Q.1 = 0 := by_contra fun h => h2 (hP2 Q.1 Q.2 h)
      rw [h0]; simp [h2]
  set m := chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)) with hmdef
  let f : StableLatticesUnder F ((X₁, X₂) : A₁ × A₂) → StableLatticesUnder F X₁ × StableLatticesUnder F X₂ := fun L => (⟨prL L.1, (hprj L.1 L.2).1⟩, ⟨scL L.1, (hprj L.1 L.2).2⟩)
  let G : StableLatticesUnder F X₁ × StableLatticesUnder F X₂ → ℤ := fun s => (sg q X₁ s.1.1 * AlternatingDualMembershipSum l₁ e₁ π₁ c₁ s.1.1) * (sg q X₂ s.2.1 * AlternatingMembershipSum e₂ π₂ s.2.1)
  have hFiniteAdelicSubgroup : (Function.support G).Finite := by
    refine (f1.prod f2).subset fun s hs => ?_
    have hs' : G s ≠ 0 := hs
    refine ⟨fun h => hs' ?_, fun h => hs' ?_⟩
    · simp only [G]; rw [show AlternatingDualMembershipSum l₁ e₁ π₁ c₁ s.1.1 = 0 from h]; ring
    · simp only [G]; rw [show AlternatingMembershipSum e₂ π₂ s.2.1 = 0 from h]; ring
  have hq0 : q ≠ 0 := by
    obtain ⟨s, hs, -, -, hy⟩ := hD.1.card
    obtain ⟨y, hy, -⟩ := hy 0 (by simp)
    rw [← hs]; exact Finset.card_ne_zero.2 ⟨y, hy⟩
  have hcard : ∀ s, G s ≠ 0 → Nat.card {t // f t = s} = q ^ m.toNat := fun s _ => by
    rw [← exists_place_above₆ s.1.1 s.1.2 s.2.1 s.2.2]
    refine Nat.card_congr ⟨fun t => ⟨t.1.1, t.1.2, congrArg (fun z => z.1.1) t.2, congrArg (fun z => z.2.1) t.2⟩,
      fun t => ⟨⟨t.1, t.2.1⟩, Prod.ext (Subtype.ext t.2.2.1) (Subtype.ext t.2.2.2)⟩, fun t => rfl, fun t => rfl⟩
  have step := fib_sum f G _ (pow_ne_zero _ hq0) hFiniteAdelicSubgroup hcard
  have hG2 : ∑ᶠ s, G s = (∑ᶠ P : StableLatticesUnder F X₁, sg q X₁ P.1 * AlternatingDualMembershipSum l₁ e₁ π₁ c₁ P.1) * ∑ᶠ Q : StableLatticesUnder F X₂, sg q X₂ Q.1 * AlternatingMembershipSum e₂ π₂ Q.1 := by
    rw [finsum_curry G hFiniteAdelicSubgroup, finsum_mul]
    refine finsum_congr fun P => ?_
    rw [mul_finsum]
  have hA : (∑ p ∈ (Finset.univ : Finset (Fin k₂)).powerset ×ˢ (Finset.univ : Finset (Fin k₁)).powerset, (-1 : ℤ) ^ (p.1.card + p.2.card) *
      SignedLatticeCount q (l₁.coprod l₂) ((X₁, X₂) : A₁ × A₂) ((1 : A₁), sh e₂ π₂ p.1 1) (sh e₁ π₁ p.2 c₁, c₂)) =
      (-1) ^ m.natAbs * ∑ᶠ L, G (f L) := by
    rw [wf_lin q (l₁.coprod l₂) ((X₁, X₂) : A₁ × A₂) _ (fun p => (-1 : ℤ) ^ (p.1.card + p.2.card)) (fun p => ((1 : A₁), sh e₂ π₂ p.1 1))
      (fun p => (sh e₁ π₁ p.2 c₁, c₂)) (fun p _ => fsP p), mul_finsum]
    refine finsum_congr fun L => ?_
    have h3 := hP L.1 L.2
    have h4 := hsg L.1 L.2
    have h5 : (∑ p ∈ (Finset.univ : Finset (Fin k₂)).powerset ×ˢ (Finset.univ : Finset (Fin k₁)).powerset, (-1 : ℤ) ^ (p.1.card + p.2.card) *
        if ((1 : A₁), sh e₂ π₂ p.1 1) ∈ L.1 ∧ (sh e₁ π₁ p.2 c₁, c₂) ∈ dl (l₁.coprod l₂) L.1 then 1 else 0) =
        AlternatingMembershipSum e₂ π₂ (scL L.1) * AlternatingDualMembershipSum l₁ e₁ π₁ c₁ (prL L.1) := by
      rw [← h3, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
      by_cases hx : ((1 : A₁), sh e₂ π₂ U 1) ∈ L.1 <;> by_cases hy : (sh e₁ π₁ V c₁, c₂) ∈ dl (l₁.coprod l₂) L.1 <;>
        simp [hx, hy, pow_add]
    rw [h5, h4]
    simp only [f, G]
    ring
  rw [hA, hE, hF, step, hG2]
  have hz : (-(q : ℚ)) ^ m = (-1) ^ m.natAbs * (q : ℚ) ^ m.toNat := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm
    rw [hn, zpow_natCast, Int.natAbs_natCast, Int.toNat_natCast, neg_pow]
  rw [hz]; push_cast; ring
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.KappaLatticeIdentity
variable {k₁ k₂ : ℕ}
theorem finsetAppend_sdiff (U₁ s₁ : Finset (Fin k₁)) (U₂ s₂ : Finset (Fin k₂)) :
    finsetAppend U₁ U₂ \ finsetAppend s₁ s₂ = finsetAppend (U₁ \ s₁) (U₂ \ s₂) := by
  ext i; induction i using Fin.addCases with
  | left i => simp
  | right j => simp
theorem finsetAppend_inter (U₁ s₁ : Finset (Fin k₁)) (U₂ s₂ : Finset (Fin k₂)) :
    finsetAppend U₁ U₂ ∩ finsetAppend s₁ s₂ = finsetAppend (U₁ ∩ s₁) (U₂ ∩ s₂) := by
  ext i; induction i using Fin.addCases with
  | left i => simp
  | right j => simp
theorem disjoint_map_castAddEmb_map_natAddEmb (U₁ : Finset (Fin k₁)) (U₂ : Finset (Fin k₂)) :
    Disjoint (U₁.map (Fin.castAddEmb k₂)) (U₂.map (Fin.natAddEmb k₁)) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hi hj
  obtain ⟨x, -, rfl⟩ := hi
  obtain ⟨y, -, hy⟩ := hj
  have := congrArg Fin.val hy
  simp at this; omega
theorem card_finsetAppend (U₁ : Finset (Fin k₁)) (U₂ : Finset (Fin k₂)) : (finsetAppend U₁ U₂).card = U₁.card + U₂.card := by
  unfold finsetAppend
  rw [Finset.card_union_of_disjoint (disjoint_map_castAddEmb_map_natAddEmb U₁ U₂), Finset.card_map, Finset.card_map]
theorem sum_split (g : Finset (Fin (k₁ + k₂)) → ℤ) :
    ∑ U ∈ (Finset.univ : Finset (Fin (k₁ + k₂))).powerset, g U =
      ∑ p ∈ (Finset.univ : Finset (Fin k₂)).powerset ×ˢ (Finset.univ : Finset (Fin k₁)).powerset, g (finsetAppend p.2 p.1) := by
  refine (Finset.sum_bij' (fun U _ => ((Finset.univ.filter fun j => Fin.natAdd k₁ j ∈ U), (Finset.univ.filter fun i => Fin.castAdd k₂ i ∈ U)))
    (fun p _ => finsetAppend p.2 p.1) (by simp) (by simp) ?_ ?_ ?_)
  · intro U _
    ext i; induction i using Fin.addCases with
    | left i => simp
    | right j => simp
  · rintro ⟨U₂, U₁⟩ _
    ext i <;> simp
  · intro U _
    congr 1
    ext i; induction i using Fin.addCases with
    | left i => simp
    | right j => simp
theorem pow_split {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (g : Finset ι → Finset ι → ℤ) :
    ∑ p ∈ (Finset.univ \ s).powerset, ∑ S ∈ s.powerset, g p S = ∑ U ∈ (Finset.univ : Finset ι).powerset, g (U \ s) (U ∩ s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => p.1 ∪ p.2) (fun U _ => (U \ s, U ∩ s)) (by simp) ?_ ?_ ?_ ?_
  · intro U _
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl, Finset.inter_subset_right⟩
  · rintro ⟨p, S⟩ h
    simp only [Finset.mem_product, Finset.mem_powerset] at h
    have hd : Disjoint p s := Finset.disjoint_of_subset_left h.1 Finset.sdiff_disjoint
    refine Prod.ext ?_ ?_
    · ext x; have h1 : x ∈ p → x ∉ s := fun hx => Finset.disjoint_left.1 hd hx; have h2 : x ∈ S → x ∈ s := fun hx => h.2 hx
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    · ext x; have h1 : x ∈ p → x ∉ s := fun hx => Finset.disjoint_left.1 hd hx; have h2 : x ∈ S → x ∈ s := fun hx => h.2 hx
      simp only [Finset.mem_inter, Finset.mem_union]; tauto
  · intro U _
    exact Finset.sdiff_union_inter U s
  · rintro ⟨p, S⟩ h
    simp only [Finset.mem_product, Finset.mem_powerset] at h
    have hd : Disjoint p s := Finset.disjoint_of_subset_left h.1 Finset.sdiff_disjoint
    congr 1
    · ext x; have h1 : x ∈ p → x ∉ s := fun hx => Finset.disjoint_left.1 hd hx; have h2 : x ∈ S → x ∈ s := fun hx => h.2 hx
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    · ext x; have h1 : x ∈ p → x ∉ s := fun hx => Finset.disjoint_left.1 hd hx; have h2 : x ∈ S → x ∈ s := fun hx => h.2 hx
      simp only [Finset.mem_inter, Finset.mem_union]; tauto
theorem neg_sub_pow {S b : ℕ} (h : b ≤ S) : (-1 : ℤ) ^ (S - b) = (-1) ^ S * (-1) ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : ((-1 : ℤ) ^ b) * ((-1) ^ b) = 1 := by rw [← mul_pow]; norm_num
  rw [Nat.add_sub_cancel_left, pow_add]
  linear_combination (-(-1 : ℤ) ^ d) * h1
end UnitaryTraceFormula.Fl.KappaLatticeIdentity
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.KappaLatticeIdentity
section one
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A]
theorem sh_union {k : ℕ} (e π : Fin k → A) (p S : Finset (Fin k)) (hd : Disjoint p S) (c : A) :
    sh e π S (sh e π p 1 * c) = sh e π (p ∪ S) c := by
  unfold sh; rw [Finset.prod_union hd]; ring
theorem double_sum_powerset_alternating {k : ℕ} (e π : Fin k → A) (s : Finset (Fin k)) (g : Finset (Fin k) → ℤ) (f : A → ℤ) (c : A) :
    ∑ p ∈ (Finset.univ \ s).powerset, g p * dif f e π s (sh e π p 1 * c) =
    ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, g (U \ s) * ((-1) ^ (s.card - (U ∩ s).card) * f (sh e π U c)) := by
  have h : ∀ p ∈ (Finset.univ \ s).powerset, g p * dif f e π s (sh e π p 1 * c) =
      ∑ S ∈ s.powerset, g p * ((-1) ^ (s.card - S.card) * f (sh e π S (sh e π p 1 * c))) := fun p _ => by
    unfold dif; rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl h]
  refine (pow_split s (fun p S => g p * ((-1) ^ (s.card - S.card) * f (sh e π S (sh e π p 1 * c))))).trans ?_
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [sh_union _ _ _ _ (Finset.disjoint_sdiff_inter U s), Finset.sdiff_union_inter]
theorem sh_eq {k : ℕ} (e π : Fin k → A) (U : Finset (Fin k)) (c : A) : sh e π U c = sh e π U 1 * c := by
  simp only [sh]; ring
theorem blk1 (cw : GeneralLinearCountEqSigned) (etaUniformiserProduct_holds₂ : EtaUniformiserProduct) {q : ℕ} {ϖ a b : F} {X : A} {l : A →ₗ[F] F} (nd : NondegenerateFunctionalData F q ϖ X l) (hQ : IsUnramifiedQuadratic F a b)
    (hr : IsReduced A) {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)} (hd : Dec (F := F) a b e π s) (hu : IsFactorUniformiserFamily (F := F) e π)
    (c : A) (hc : IsUnit c) :
    ∑ p ∈ (Finset.univ \ s).powerset, elementNormParitySign ϖ (sh e π p 1) * dif (LinearLatticeCount q l X) e π s (sh e π p 1 * c) =
      (-1) ^ s.card * ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, (-1) ^ U.card * SignedLatticeCount q l X 1 (sh e π U c) := by
  rw [double_sum_powerset_alternating e π s (fun p => elementNormParitySign ϖ (sh e π p 1)) (LinearLatticeCount q l X) c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hE := etaUniformiserProduct_holds₂ F q ϖ a b A nd.1 hQ nd.2.1 hr k e π s hd hu (U \ s)
  have hU : IsUnit (sh e π U c) := by rw [sh_eq]; exact (unit_shU hd hu U).mul hc
  have hC := cw F q ϖ A X l nd hU.unit
  rw [hU.unit_spec] at hC
  rw [hE, hC, sdiff_idem, neg_sub_pow (Finset.card_le_card Finset.inter_subset_right),
    ← Finset.card_sdiff_add_card_inter U s, pow_add]
  ring
theorem blk2 (cw : GeneralLinearCountEqSigned) (ws : SignedCountScaling) (etaUniformiserProduct_holds₂ : EtaUniformiserProduct) {q : ℕ} {ϖ a b : F} {X : A} {l : A →ₗ[F] F} (nd : NondegenerateFunctionalData F q ϖ X l) (hQ : IsUnramifiedQuadratic F a b)
    (hr : IsReduced A) {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)} (hd : Dec (F := F) a b e π s) (hu : IsFactorUniformiserFamily (F := F) e π)
    (c : A) (hc : IsUnit c) :
    ∑ p ∈ (Finset.univ \ s).powerset, dif (LinearLatticeCount q l X) e π s (sh e π p 1 * c) =
      (-1) ^ s.card * ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, (-1) ^ U.card * SignedLatticeCount q l X (sh e π U 1) c := by
  have h := double_sum_powerset_alternating e π s (fun _ => 1) (LinearLatticeCount q l X) c
  simp only [one_mul] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hE := etaUniformiserProduct_holds₂ F q ϖ a b A nd.1 hQ nd.2.1 hr k e π s hd hu U
  have ht := unit_shU hd hu U
  have hU : IsUnit (sh e π U c) := by rw [sh_eq]; exact ht.mul hc
  have hC := cw F q ϖ A X l nd hU.unit
  rw [hU.unit_spec] at hC
  have hW := ws F q ϖ A X l nd ht.unit 1 c
  rw [ht.unit_spec, mul_one, ← sh_eq, hE] at hW
  rw [hC, hW, neg_sub_pow (Finset.card_le_card Finset.inter_subset_right)]
  conv_rhs => rw [← Finset.card_sdiff_add_card_inter U s, pow_add]
  ring
end one
theorem sh_splP {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] {k₁ k₂ : ℕ} (e₁ π₁ : Fin k₁ → A₁) (e₂ π₂ : Fin k₂ → A₂)
    (U₁ : Finset (Fin k₁)) (U₂ : Finset (Fin k₂)) (x₁ : A₁) (x₂ : A₂) :
    sh (decP e₁ e₂) (decP π₁ π₂) (finsetAppend U₁ U₂) (x₁, x₂) = (sh e₁ π₁ U₁ x₁, sh e₂ π₂ U₂ x₂) := by
  unfold sh finsetAppend
  rw [Finset.prod_union (disjoint_map_castAddEmb_map_natAddEmb U₁ U₂), Finset.prod_map, Finset.prod_map]
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, decP_l, decP_r]
  refine Prod.ext ?_ ?_ <;> simp [Prod.fst_prod, Prod.snd_prod]
end UnitaryTraceFormula.Fl.KappaLatticeIdentity
namespace UnitaryTraceFormula.Fl
open KappaLatticeIdentity in
theorem gg3 (cw : GeneralLinearCountEqSigned) (ws : SignedCountScaling) (etaUniformiserProduct_holds₂ : EtaUniformiserProduct) (prd : ShiftedProductIdentity) : GeneralLinearIdentityDeepPoints := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD hr1 hr2 k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hu₁ hd₂ hu₂
  obtain ⟨ndP, nd1, nd2⟩ := ND_prod_and_ND_factors hD
  have hdP := productDecomposition_holds F a b A₁ A₂ k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hd₂
  have huP := uniformiserDecomposition_prod hu₁ hu₂
  obtain ⟨N, hN⟩ := prd F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2 k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hu₁ hd₂ hu₂
  refine ⟨N, fun M hM => ?_⟩
  have H := hN M hM
  have hϖ : ϖ ≠ 0 := hD.1.ne
  have hcP : algebraMap F (A₁ × A₂) (ϖ ^ (2 * M)) = (algebraMap F A₁ (ϖ ^ (2 * M)), algebraMap F A₂ (ϖ ^ (2 * M))) := rfl
  rw [hcP]
  have uc₁ : IsUnit (algebraMap F A₁ (ϖ ^ (2 * M))) := (isUnit_iff_ne_zero.2 (pow_ne_zero _ hϖ)).map (algebraMap F A₁)
  have uc₂ : IsUnit (algebraMap F A₂ (ϖ ^ (2 * M))) := (isUnit_iff_ne_zero.2 (pow_ne_zero _ hϖ)).map (algebraMap F A₂)
  generalize algebraMap F A₁ (ϖ ^ (2 * M)) = c₁ at H uc₁ ⊢
  generalize algebraMap F A₂ (ϖ ^ (2 * M)) = c₂ at H uc₂ ⊢
  have E1 := blk1 cw etaUniformiserProduct_holds₂ nd1 hD.2.1 hr1 hd₁ hu₁ c₁ uc₁
  have E2 := blk2 cw ws etaUniformiserProduct_holds₂ nd2 hD.2.1 hr2 hd₂ hu₂ c₂ uc₂
  have hL : (∑ p ∈ (Finset.univ \ finsetAppend s₁ s₂).powerset, elementNormParitySign ϖ (sh (decP e₁ e₂) (decP π₁ π₂) p 1).1 *
      dif (LinearLatticeCount q (l₁.coprod l₂) (X₁, X₂)) (decP e₁ e₂) (decP π₁ π₂) (finsetAppend s₁ s₂) (sh (decP e₁ e₂) (decP π₁ π₂) p 1 * (c₁, c₂))) =
      (-1) ^ (s₁.card + s₂.card) * ∑ p ∈ (Finset.univ : Finset (Fin k₂)).powerset ×ˢ (Finset.univ : Finset (Fin k₁)).powerset,
        (-1 : ℤ) ^ (p.1.card + p.2.card) * SignedLatticeCount q (l₁.coprod l₂) ((X₁, X₂) : A₁ × A₂) ((1 : A₁), sh e₂ π₂ p.1 1) (sh e₁ π₁ p.2 c₁, c₂) := by
    rw [double_sum_powerset_alternating _ _ _ (fun p => elementNormParitySign ϖ (sh (decP e₁ e₂) (decP π₁ π₂) p 1).1), sum_split, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨U₂, U₁⟩ := p
    simp only []
    have h1 : (sh (decP e₁ e₂) (decP π₁ π₂) (finsetAppend U₁ U₂ \ finsetAppend s₁ s₂) 1).1 = sh e₁ π₁ (U₁ \ s₁) 1 := by
      rw [finsetAppend_sdiff]; exact congrArg Prod.fst (sh_splP e₁ π₁ e₂ π₂ _ _ 1 1)
    have hE1 := etaUniformiserProduct_holds₂ F q ϖ a b A₁ nd1.1 hD.2.1 nd1.2.1 hr1 k₁ e₁ π₁ s₁ hd₁ hu₁ (U₁ \ s₁)
    rw [sdiff_idem] at hE1
    have ht : IsUnit (sh (decP e₁ e₂) (decP π₁ π₂) (finsetAppend ∅ U₂) (1, 1)) := unit_shU hdP huP _
    have hE2 := etaUniformiserProduct_holds₂ F q ϖ a b (A₁ × A₂) hD.1 hD.2.1 hD.2.2.1 inferInstance _ _ _ _ hdP huP (finsetAppend ∅ U₂)
    rw [finsetAppend_sdiff, card_finsetAppend] at hE2
    have hCu : IsUnit ((sh e₁ π₁ U₁ c₁, sh e₂ π₂ U₂ c₂) : A₁ × A₂) := by
      refine Prod.isUnit_iff.2 ⟨?_, ?_⟩
      · show IsUnit (sh e₁ π₁ U₁ c₁)
        rw [sh_eq]; exact (unit_shU hd₁ hu₁ U₁).mul uc₁
      · show IsUnit (sh e₂ π₂ U₂ c₂)
        rw [sh_eq]; exact (unit_shU hd₂ hu₂ U₂).mul uc₂
    have hC := cw F q ϖ (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) ndP hCu.unit
    rw [hCu.unit_spec] at hC
    have hW := ws F q ϖ (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) ndP ht.unit 1 (sh e₁ π₁ U₁ c₁, c₂)
    rw [ht.unit_spec, mul_one, sh_splP] at hW
    have hy : ((sh e₁ π₁ ∅ 1, sh e₂ π₂ U₂ 1) : A₁ × A₂) * (sh e₁ π₁ U₁ c₁, c₂) = (sh e₁ π₁ U₁ c₁, sh e₂ π₂ U₂ c₂) := by
      refine Prod.ext ?_ ?_
      · simp [sh]
      · exact (sh_eq e₂ π₂ U₂ c₂).symm
    have hx : ((sh e₁ π₁ ∅ 1, sh e₂ π₂ U₂ 1) : A₁ × A₂) = ((1 : A₁), sh e₂ π₂ U₂ 1) := by simp [sh]
    rw [hy, hx] at hW
    have hE2' : elementNormParitySign ϖ (((1 : A₁), sh e₂ π₂ U₂ 1) : A₁ × A₂) = (-1) ^ (U₂ \ s₂).card := by
      have h3 := hE2
      rw [show (1 : A₁ × A₂) = (1, 1) from rfl, sh_splP, hx] at h3
      simpa using h3
    rw [hE2'] at hW
    rw [h1, hE1, sh_splP, hC, hW, finsetAppend_inter, card_finsetAppend, card_finsetAppend,
      neg_sub_pow (Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right) (Finset.card_le_card Finset.inter_subset_right))]
    conv_rhs => rw [← Finset.card_sdiff_add_card_inter U₁ s₁, ← Finset.card_sdiff_add_card_inter U₂ s₂]
    simp only [pow_add]
    ring
  rw [hL, E1, E2]
  push_cast at H ⊢
  linear_combination ((-1 : ℚ) ^ s₁.card * (-1) ^ s₂.card) * H
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl

theorem main_eq {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} {A : Type} [CommRing A] [Algebra F A]
    [FiniteDimensional F A] {X : A} {lam : A →ₗ[F] F} {n : ℕ} (hn : JRn n Set.univ) (h : LF F q ϖ)
    (hab : IsUnramifiedQuadratic F a b) (hX : Algebra.adjoin F {X} = ⊤) (hi : IsIntegral (oF F) X) (hsdr : IsSelfDualOrder lam X)
    (hdim : Module.finrank F A = n + 1) (c : Aˣ) (hl : ‖lam (c : A)‖ = 1)
    (H0 : ∀ y ∈ MonogenicOrder (F := F) X, ‖lam ((c : A) * y)‖ ≤ 1) :
    LinearLatticeCount q lam X c = (UnitaryLatticeCount (a := a) (b := b) lam X c : ℤ) := by
  have hc0 : lam (c : A) ≠ 0 := by intro h0; rw [h0, norm_zero] at hl; exact zero_ne_one hl
  have hroot := root_integral hc0 h X hX hi H0 hl
  have hadj : Algebra.adjoin F {AdjoinRoot.root (minpoly F (ProjectedMultiplication hc0 X))} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  have hfdP : FiniteDimensional F (ProjectedMinpolyAdjoinRoot hc0 X) := LinearEquiv.finiteDimensional (evE hc0 X hX).symm
  obtain ⟨lam', hsdr'⟩ := UnitaryTraceFormula.Fl.PowerBasisDecomposition.exists_isSelfDualOrder h hadj hroot
  have hnd' := selfDualNondegenerate_holds F q ϖ (ProjectedMinpolyAdjoinRoot hc0 X) (AdjoinRoot.root _) lam' h hfdP hroot hsdr'
  have hnd := selfDualNondegenerate_holds F q ϖ A X lam h inferInstance hi hsdr
  let μ : ProjectedMinpolyAdjoinRoot hc0 X →ₗ[F] F := lam ∘ₗ LinearMap.mulLeft F (c : A) ∘ₗ LinearMap.mulLeft F X ∘ₗ evP hc0 X
  obtain ⟨c2, hc2⟩ := exists_c2 (F := F) (B := ProjectedMinpolyAdjoinRoot hc0 X) lam' hnd' μ
  have hS := spl hc0 X hX hl lam' c2 hc2
  have hu : IsUnit c2 := by
    refine isUnit_of_inj (F := F) c2 fun φ hφ => ?_
    have h1 : ∀ ψ, lam ((c : A) * (evP hc0 X φ * evP hc0 X ψ)) = 0 := fun ψ => by
      rw [hS.form, ← mul_assoc, hφ, zero_mul, map_zero]
    have h2 : (c : A) * evP hc0 X φ = 0 := hnd _ fun y => by
      obtain ⟨t, ψ, rfl⟩ := hS.span y
      rw [mul_add, mul_smul_comm, mul_one, mul_assoc, map_add, map_smul, hS.ker, h1, smul_zero, add_zero]
    have h3 : evP hc0 X φ = 0 := by
      have := congrArg (fun z => ((c⁻¹ : Aˣ) : A) * z) h2
      simpa [← mul_assoc] using this
    exact hS.inj (h3.trans (map_zero _).symm)
  have hfin : Module.finrank F (ProjectedMinpolyAdjoinRoot hc0 X) = n := by
    have := finrank_twistedFunctionalKernel_add_one hc0 (lam := lam)
    rw [(evE hc0 X hX).finrank_eq]; omega
  have hDat : Dat F q ϖ a b (ProjectedMinpolyAdjoinRoot hc0 X) (AdjoinRoot.root _) lam' := ⟨h, hab, hfdP, hadj, hroot, hsdr'⟩
  have key := hn F q ϖ a b (ProjectedMinpolyAdjoinRoot hc0 X) (AdjoinRoot.root _) lam' hDat hfin hu.unit (Set.mem_univ _)
  rw [linearLatticeCount_split hS h H0, unitaryLatticeCount_split hS h hab H0]
  rw [IsUnit.unit_spec] at key
  exact key

end UnitaryTraceFormula.SelfDualFunctionalCount

theorem UnitaryTraceFormula.Fl.jr1 : UnitaryTraceFormula.Fl.JacquetRallisLargeNormStep := by
  intro n hn F _ q ϖ a b A _ _ X lam hD hdim c hc1
  obtain ⟨h, hab, hfd, hX, hi, hsdr⟩ := hD
  rcases lt_or_eq_of_le (Set.mem_Ici.1 hc1) with hgt | heq
  · rw [UnitaryTraceFormula.SelfDualFunctionalCount.linearLatticeCount_eq_zero q lam X c hgt, UnitaryTraceFormula.SelfDualFunctionalCount.unitaryLatticeCount_eq_zero lam X c hgt]; rfl
  · by_cases H0 : ∀ y ∈ UnitaryTraceFormula.Fl.MonogenicOrder (F := F) X, ‖lam ((c : A) * y)‖ ≤ 1
    · exact UnitaryTraceFormula.SelfDualFunctionalCount.main_eq hn h hab hX hi hsdr hdim c heq.symm H0
    · push_neg at H0
      rw [UnitaryTraceFormula.SelfDualFunctionalCount.linearLatticeCount_zero_of_exists H0, UnitaryTraceFormula.SelfDualFunctionalCount.unitaryLatticeCount_zero_of_exists H0]; rfl

end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.ProductLatticeIndex
open UnitaryTraceFormula.SchwartzProductAlgebras UnitaryTraceFormula.Fl.LatticeVolumeRatio
variable {F : Type} [NormedField F] [Gd F] {q : ℕ} {ϖ : F}

section one
variable {A : Type} [CommRing A] [Algebra F A]

theorem mem_R1 {X y : A} : y ∈ MonogenicOrder (F := F) X ↔ ∃ g : (oF F)[X], aeval X g = y := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨Polynomial.X ^ j, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := hy
      exact ⟨g + k, by simp⟩
    | smul c x _ hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨c • g, by simp⟩
  · rintro ⟨g, rfl⟩
    rw [aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem X_mem {X : A} : X ∈ MonogenicOrder (F := F) X := Submodule.subset_span ⟨1, by simp⟩

theorem one_mem {X : A} : (1 : A) ∈ MonogenicOrder (F := F) X := Submodule.subset_span ⟨0, by simp⟩

theorem R_stable {X y : A} (hy : y ∈ MonogenicOrder (F := F) X) : X * y ∈ MonogenicOrder (F := F) X := UnitaryTraceFormula.Fl.PowerBasisDecomposition.mul_mem_monogenicOrder X_mem hy

theorem mul_L {X ρ v : A} {L : Submodule (oF F) A} (hs : ∀ y ∈ L, X * y ∈ L) (hρ : ρ ∈ MonogenicOrder (F := F) X) (hv : v ∈ L) : ρ * v ∈ L := by
  induction hρ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    show X ^ j * v ∈ L
    induction j with
    | zero => simpa using hv
    | succ j ih => rw [pow_succ', mul_assoc]; exact hs _ ih
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact L.add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact L.smul_mem c hx

theorem lat_R {X : A} (hi : IsIntegral (oF F) X) (hadj : Algebra.adjoin F {X} = ⊤) : Lat (F := F) (MonogenicOrder (F := F) X) := by
  refine ⟨?_, ?_⟩
  · have h := hi.fg_adjoin_singleton
    have e : (Algebra.adjoin (oF F) {X}).toSubmodule = MonogenicOrder (F := F) X := by
      rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]; rfl
    rwa [e] at h
  · have e : (Algebra.adjoin F {X}).toSubmodule = Submodule.span F (Set.range (X ^ ·)) := by
      rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
    rw [hadj] at e
    rw [eq_top_iff]
    have : (⊤ : Submodule F A) = Submodule.span F (Set.range (X ^ ·)) := by
      rw [← e]; rfl
    rw [this]
    exact Submodule.span_mono fun y hy => Submodule.subset_span hy

theorem fg_R {X : A} (hi : IsIntegral (oF F) X) : (MonogenicOrder (F := F) X).FG := by
  have h := hi.fg_adjoin_singleton
  have e : (Algebra.adjoin (oF F) {X}).toSubmodule = MonogenicOrder (F := F) X := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]; rfl
  rwa [e] at h
end one

variable {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]

theorem mem_R2 {X₁ : A₁} {X₂ : A₂} {y : A₁ × A₂} :
    y ∈ MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂) ↔ ∃ g : (oF F)[X], (aeval X₁ g, aeval X₂ g) = y := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨Polynomial.X ^ j, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := hy
      exact ⟨g + k, by simp⟩
    | smul c x _ hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨c • g, by simp only [map_smul]; rfl⟩
  · rintro ⟨g, rfl⟩
    induction g using Polynomial.induction_on' with
    | add p r hp hr =>
      have := Submodule.add_mem _ hp hr
      simpa using this
    | monomial n c =>
      have h1 : ((X₁, X₂) : A₁ × A₂) ^ n ∈ MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂) := Submodule.subset_span ⟨n, rfl⟩
      have h2 := Submodule.smul_mem _ c h1
      have e : ∀ {B : Type} [CommRing B] [Algebra F B] (x : B), aeval x (monomial n c) = c • x ^ n := fun x => by
        rw [aeval_monomial, Algebra.smul_def]
      rw [e, e]
      exact h2

theorem fst_R {X₁ : A₁} {X₂ : A₂} {y : A₁ × A₂} (hy : y ∈ MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)) : y.1 ∈ MonogenicOrder (F := F) X₁ := by
  obtain ⟨g, rfl⟩ := mem_R2.1 hy
  exact mem_R1.2 ⟨g, rfl⟩

theorem snd_R {X₁ : A₁} {X₂ : A₂} {y : A₁ × A₂} (hy : y ∈ MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)) : y.2 ∈ MonogenicOrder (F := F) X₂ := by
  obtain ⟨g, rfl⟩ := mem_R2.1 hy
  exact mem_R1.2 ⟨g, rfl⟩

theorem ex_R {X₁ : A₁} {X₂ : A₂} {x : A₁} (hx : x ∈ MonogenicOrder (F := F) X₁) : ∃ ρ ∈ MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂), ρ.1 = x := by
  obtain ⟨g, rfl⟩ := mem_R1.1 hx
  exact ⟨_, mem_R2.2 ⟨g, rfl⟩, rfl⟩

structure OrderGeneratorProperties (X₁ : A₁) (X₂ : A₂) (u : A₂) : Prop where
  unit : IsUnit u
  mem : ∀ y, y ∈ scL (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)) ↔ ∃ r ∈ MonogenicOrder (F := F) X₂, y = u * r

theorem exists_orderGeneratorProperties [FiniteDimensional F A₁] (h : LF F q ϖ) {X₁ : A₁} {X₂ : A₂} (hi : IsIntegral (oF F) X₁)
    (hp : ∃ p : F[X], aeval X₁ p = 0 ∧ aeval X₂ p = 1) : ∃ u, OrderGeneratorProperties (F := F) X₁ X₂ u := by
  obtain ⟨G, hm, hG⟩ := UnitaryTraceFormula.Fl.PowerBasisDecomposition.mp_int h hi
  have hinj : Function.Injective (algebraMap (oF F) F) := Subtype.val_injective
  have e1 : ∀ {B : Type} [CommRing B] [Algebra F B] (x : B), aeval x (minpoly F X₁) = aeval x G := fun x => by
    rw [← hG, aeval_map_algebraMap]
  have h0 : aeval X₁ G = 0 := by rw [← e1, minpoly.aeval]
  have hdvd : ∀ g : (oF F)[X], aeval X₁ g = 0 → G ∣ g := fun g hg => by
    have : minpoly F X₁ ∣ g.map (algebraMap (oF F) F) := minpoly.dvd F X₁ (by rw [aeval_map_algebraMap]; exact hg)
    rw [← hG] at this
    exact (Polynomial.map_dvd_map _ hinj hm).1 this
  refine ⟨aeval X₂ G, ?_, fun y => ?_⟩
  · obtain ⟨p, hp0, hp1⟩ := hp
    obtain ⟨k, rfl⟩ := minpoly.dvd F X₁ hp0
    rw [map_mul, e1] at hp1
    exact IsUnit.of_mul_eq_one _ hp1
  · rw [mem_latticeSndSection, mem_R2]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hg
      obtain ⟨k, rfl⟩ := hdvd g h1
      exact ⟨aeval X₂ k, mem_R1.2 ⟨k, rfl⟩, by rw [← h2, map_mul]⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨k, rfl⟩ := mem_R1.1 hr
      exact ⟨G * k, by simp [h0]⟩
end UnitaryTraceFormula.Fl.ProductLatticeIndex
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.ProductLatticeIndex
open UnitaryTraceFormula.SchwartzProductAlgebras UnitaryTraceFormula.Fl.LatticeVolumeRatio
variable {F : Type} [NormedField F] [Gd F] {q : ℕ} {ϖ : F}
variable {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]

abbrev RR (F : Type) [NormedField F] {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) :
    Submodule (oF F) (A₁ × A₂) := MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)
abbrev OrderInterSecondFactor (F : Type) [NormedField F] {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) :
    Submodule (oF F) A₂ := scL (RR F X₁ X₂)

variable {X₁ : A₁} {X₂ : A₂} {u : A₂}

theorem I_mul (hB : OrderGeneratorProperties (F := F) X₁ X₂ u) {z y : A₂} (hz : z ∈ MonogenicOrder (F := F) X₂) (hy : y ∈ OrderInterSecondFactor F X₁ X₂) : z * y ∈ OrderInterSecondFactor F X₁ X₂ := by
  obtain ⟨r, hr, rfl⟩ := (hB.mem y).1 hy
  exact (hB.mem _).2 ⟨z * r, UnitaryTraceFormula.Fl.PowerBasisDecomposition.mul_mem_monogenicOrder hz hr, by ring⟩

theorem I_le {y : A₂} (hy : y ∈ OrderInterSecondFactor F X₁ X₂) : y ∈ MonogenicOrder (F := F) X₂ := snd_R (mem_latticeSndSection.1 hy)

theorem lat_I (h : LF F q ϖ) (hR : Lat (F := F) (RR F X₁ X₂)) (hi₂ : IsIntegral (oF F) X₂) : Lat (F := F) (OrderInterSecondFactor F X₁ X₂) := by
  refine lat_of_pow h (fg_of_le h (fg_R hi₂) fun y hy => I_le hy) fun x => ?_
  obtain ⟨N, hN⟩ := pow_mem h hR ((0 : A₁), x)
  exact ⟨N, mem_latticeSndSection.2 (by simpa using hN)⟩

theorem lat_R₁ (h : LF F q ϖ) (hR : Lat (F := F) (RR F X₁ X₂)) (hi₁ : IsIntegral (oF F) X₁) : Lat (F := F) (MonogenicOrder (F := F) X₁) := by
  refine lat_of_pow h (fg_R hi₁) fun x => ?_
  obtain ⟨N, hN⟩ := pow_mem h hR (x, (0 : A₂))
  exact ⟨N, by simpa using fst_R hN⟩

theorem lat_R₂ (h : LF F q ϖ) (hR : Lat (F := F) (RR F X₁ X₂)) (hi₂ : IsIntegral (oF F) X₂) : Lat (F := F) (MonogenicOrder (F := F) X₂) := by
  refine lat_of_pow h (fg_R hi₂) fun x => ?_
  obtain ⟨N, hN⟩ := pow_mem h hR ((0 : A₁), x)
  exact ⟨N, by simpa using snd_R hN⟩

def GraphGeneratedLattice (F : Type) [NormedField F] {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (z : A₂) :
    Submodule (oF F) (A₁ × A₂) where
  carrier := {v | ∃ ρ ∈ RR F X₁ X₂, v.1 = ρ.1 ∧ v.2 - z * ρ.2 ∈ OrderInterSecondFactor F X₁ X₂}
  add_mem' := by
    rintro v w ⟨ρ, h1, h2, h3⟩ ⟨σ, k1, k2, k3⟩
    refine ⟨ρ + σ, Submodule.add_mem _ h1 k1, by simp [h2, k2], ?_⟩
    have e : (v + w).2 - z * (ρ + σ).2 = (v.2 - z * ρ.2) + (w.2 - z * σ.2) := by simp; ring
    rw [e]; exact Submodule.add_mem _ h3 k3
  zero_mem' := ⟨0, Submodule.zero_mem _, rfl, by simp⟩
  smul_mem' := by
    rintro c v ⟨ρ, h1, h2, h3⟩
    refine ⟨c • ρ, Submodule.smul_mem _ c h1, by simp [h2], ?_⟩
    have e : (c • v).2 - z * (c • ρ).2 = c • (v.2 - z * ρ.2) := by simp [smul_sub]
    rw [e]; exact Submodule.smul_mem _ c h3

theorem mem_graphGeneratedLattice {z : A₂} {v : A₁ × A₂} : v ∈ GraphGeneratedLattice F X₁ X₂ z ↔ ∃ ρ ∈ RR F X₁ X₂, v.1 = ρ.1 ∧ v.2 - z * ρ.2 ∈ OrderInterSecondFactor F X₁ X₂ := Iff.rfl

theorem graphGeneratedLattice_mem (h : LF F q ϖ) (hB : OrderGeneratorProperties (F := F) X₁ X₂ u) (hR : Lat (F := F) (RR F X₁ X₂)) (hi₁ : IsIntegral (oF F) X₁)
    (hi₂ : IsIntegral (oF F) X₂) {z : A₂} (hz : z ∈ MonogenicOrder (F := F) X₂) :
    GraphGeneratedLattice F X₁ X₂ z ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂) ∧ prL (GraphGeneratedLattice F X₁ X₂ z) = MonogenicOrder (F := F) X₁ ∧ scL (GraphGeneratedLattice F X₁ X₂ z) = OrderInterSecondFactor F X₁ X₂ := by
  have hI := lat_I h hR hi₂
  refine ⟨⟨lat_of_pow h (fg_of_le h ((fg_R hi₁).prod (fg_R hi₂)) ?_) ?_, ?_⟩, ?_, ?_⟩
  · rintro v ⟨ρ, h1, h2, h3⟩
    refine ⟨by show v.1 ∈ _; rw [h2]; exact fst_R h1, ?_⟩
    have e : v.2 = (v.2 - z * ρ.2) + z * ρ.2 := by ring
    show v.2 ∈ _
    rw [e]
    exact Submodule.add_mem _ (I_le h3) (UnitaryTraceFormula.Fl.PowerBasisDecomposition.mul_mem_monogenicOrder hz (snd_R h1))
  · intro v
    obtain ⟨n, hn⟩ := pow_mem h hR (v.1, (0 : A₂))
    obtain ⟨m, hm⟩ := pow_mem h hI v.2
    refine ⟨max n m, ϖ ^ (max n m) • (v.1, (0 : A₂)), pow_mem_mono h (le_max_left _ _) hn, by simp, ?_⟩
    simpa using pow_mem_mono h (le_max_right _ _) hm
  · rintro v ⟨ρ, h1, h2, h3⟩
    refine ⟨(X₁, X₂) * ρ, R_stable h1, by simp [h2], ?_⟩
    have e : ((X₁, X₂) * v).2 - z * ((X₁, X₂) * ρ).2 = X₂ * (v.2 - z * ρ.2) := by simp; ring
    rw [e]
    exact I_mul hB X_mem h3
  · ext x
    rw [mem_latticeFstProjection]
    constructor
    · rintro ⟨y, ρ, h1, h2, h3⟩
      have : x = ρ.1 := h2
      rw [this]; exact fst_R h1
    · intro hx
      obtain ⟨ρ, h1, h2⟩ := ex_R (X₂ := X₂) hx
      exact ⟨z * ρ.2, ρ, h1, h2.symm, by simp⟩
  · ext y
    rw [mem_latticeSndSection]
    constructor
    · rintro ⟨ρ, h1, h2, h3⟩
      have e0 : ρ = ((0 : A₁), ρ.2) := Prod.ext h2.symm rfl
      have e1 : ρ.2 ∈ OrderInterSecondFactor F X₁ X₂ := mem_latticeSndSection.2 (e0 ▸ h1)
      have e : y = (y - z * ρ.2) + z * ρ.2 := by ring
      rw [e]
      exact Submodule.add_mem _ h3 (I_mul hB hz e1)
    · intro hy
      exact ⟨0, Submodule.zero_mem _, rfl, by simpa using hy⟩

theorem graphGeneratedLattice_surj (hB : OrderGeneratorProperties (F := F) X₁ X₂ u) {L : Submodule (oF F) (A₁ × A₂)} (hL : L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂))
    (hpr : prL L = MonogenicOrder (F := F) X₁) (hsc : scL L = OrderInterSecondFactor F X₁ X₂) : ∃ z ∈ MonogenicOrder (F := F) X₂, GraphGeneratedLattice F X₁ X₂ z = L := by
  obtain ⟨z, hz⟩ : ∃ z, ((1 : A₁), z) ∈ L := mem_latticeFstProjection.1 (by rw [hpr]; exact one_mem)
  have hu : ((0 : A₁), u) ∈ RR F X₁ X₂ := mem_latticeSndSection.1 ((hB.mem u).2 ⟨1, one_mem, by simp⟩)
  have hzR : z ∈ MonogenicOrder (F := F) X₂ := by
    have h1 := mul_L hL.2 hu hz
    have h2 : u * z ∈ scL L := mem_latticeSndSection.2 (by simpa using h1)
    rw [hsc] at h2
    obtain ⟨r, hr, e⟩ := (hB.mem _).1 h2
    rwa [hB.unit.mul_left_cancel e]
  refine ⟨z, hzR, ?_⟩
  have hm : ∀ ρ ∈ RR F X₁ X₂, (ρ.1, z * ρ.2) ∈ L := fun ρ hρ => by
    have := mul_L hL.2 hρ hz
    have e : ρ * ((1 : A₁), z) = (ρ.1, z * ρ.2) := by ext <;> simp [mul_comm]
    rwa [e] at this
  ext v
  constructor
  · rintro ⟨ρ, h1, h2, h3⟩
    rw [← hsc, mem_latticeSndSection] at h3
    have := L.add_mem (hm ρ h1) h3
    have e : (ρ.1, z * ρ.2) + ((0 : A₁), v.2 - z * ρ.2) = v := by ext <;> simp [h2]
    rwa [e] at this
  · intro hv
    have h1 : v.1 ∈ MonogenicOrder (F := F) X₁ := by rw [← hpr]; exact mem_latticeFstProjection.2 ⟨v.2, hv⟩
    obtain ⟨ρ, h2, h3⟩ := ex_R (X₂ := X₂) h1
    refine ⟨ρ, h2, h3.symm, ?_⟩
    rw [← hsc, mem_latticeSndSection]
    have := L.sub_mem hv (hm ρ h2)
    have e : v - (ρ.1, z * ρ.2) = ((0 : A₁), v.2 - z * ρ.2) := by ext <;> simp [h3]
    rwa [e] at this

theorem graphGeneratedLattice_le (hB : OrderGeneratorProperties (F := F) X₁ X₂ u) {a b : A₂} (hab : a - b ∈ OrderInterSecondFactor F X₁ X₂) : GraphGeneratedLattice F X₁ X₂ a ≤ GraphGeneratedLattice F X₁ X₂ b := by
  rintro v ⟨ρ, h1, h2, h3⟩
  refine ⟨ρ, h1, h2, ?_⟩
  have e : v.2 - b * ρ.2 = (v.2 - a * ρ.2) + ρ.2 * (a - b) := by ring
  rw [e]
  exact Submodule.add_mem _ h3 (I_mul hB (snd_R h1) hab)

theorem graphGeneratedLattice_eq (hB : OrderGeneratorProperties (F := F) X₁ X₂ u) {a b : A₂} (hb : b ∈ MonogenicOrder (F := F) X₂) (e : GraphGeneratedLattice F X₁ X₂ a = GraphGeneratedLattice F X₁ X₂ b) :
    a - b ∈ OrderInterSecondFactor F X₁ X₂ := by
  have h1 : ((1 : A₁), a) ∈ GraphGeneratedLattice F X₁ X₂ a := ⟨1, one_mem, rfl, by simp⟩
  rw [e] at h1
  obtain ⟨ρ, k1, k2, k3⟩ := h1
  have k4 : ρ - 1 ∈ RR F X₁ X₂ := Submodule.sub_mem _ k1 one_mem
  have k5 : ρ - 1 = ((0 : A₁), ρ.2 - 1) := by
    ext
    · simp [← show (1 : A₁) = ρ.1 from k2]
    · simp
  rw [k5] at k4
  have k6 : ρ.2 - 1 ∈ OrderInterSecondFactor F X₁ X₂ := mem_latticeSndSection.2 k4
  have e2 : a - b = (a - b * ρ.2) + b * (ρ.2 - 1) := by ring
  rw [e2]
  exact Submodule.add_mem _ k3 (I_mul hB hb k6)
end UnitaryTraceFormula.Fl.ProductLatticeIndex
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.ProductLatticeIndex
open UnitaryTraceFormula.SchwartzProductAlgebras UnitaryTraceFormula.Fl.LatticeVolumeRatio
variable {F : Type} [NormedField F] [Gd F] {q : ℕ} {ϖ : F}
variable {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]
variable {X₁ : A₁} {X₂ : A₂} {u : A₂}

theorem card_base [FiniteDimensional F A₁] [FiniteDimensional F A₂] (h : LF F q ϖ) (hB : OrderGeneratorProperties (F := F) X₁ X₂ u)
    (hR : Lat (F := F) (RR F X₁ X₂)) (hi₁ : IsIntegral (oF F) X₁) (hi₂ : IsIntegral (oF F) X₂) :
    Nat.card (Fib X₁ X₂ (MonogenicOrder (F := F) X₁) (OrderInterSecondFactor F X₁ X₂)) = ix (MonogenicOrder (F := F) X₂) (OrderInterSecondFactor F X₁ X₂) := by
  symm
  refine card_of_surj _ (fun z : MonogenicOrder (F := F) X₂ =>
    (⟨GraphGeneratedLattice F X₁ X₂ z.1, graphGeneratedLattice_mem h hB hR hi₁ hi₂ z.2⟩ : Fib X₁ X₂ (MonogenicOrder (F := F) X₁) (OrderInterSecondFactor F X₁ X₂))) ?_ ?_
  · rintro ⟨L, hL, hpr, hsc⟩
    obtain ⟨z, hz, rfl⟩ := graphGeneratedLattice_surj hB hL hpr hsc
    exact ⟨⟨z, hz⟩, rfl⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Subtype.mk.injEq]
    constructor
    · exact graphGeneratedLattice_eq hB hb
    · intro e
      have e1 : a - b ∈ OrderInterSecondFactor F X₁ X₂ := e
      have e2 : b - a ∈ OrderInterSecondFactor F X₁ X₂ := by
        have := Submodule.neg_mem _ e1
        rwa [neg_sub] at this
      exact le_antisymm (graphGeneratedLattice_le hB e1) (graphGeneratedLattice_le hB e2)

theorem ix_RX_base : ix (MonogenicOrder (F := F) X₂) (OrderInterSecondFactor F X₁ X₂) = ix ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (RR F X₁ X₂) := by
  refine card_of_surj _ (fun z : MonogenicOrder (F := F) X₂ => Submodule.Quotient.mk
    (⟨((0 : A₁), z.1), Submodule.zero_mem _, z.2⟩ : (MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂))) ?_ ?_
  · intro t
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    obtain ⟨ρ, h1, h2⟩ := ex_R (X₂ := X₂) hv.1
    refine ⟨⟨v.2 - ρ.2, Submodule.sub_mem _ hv.2 (snd_R h1)⟩, (Submodule.Quotient.eq _).2 ?_⟩
    have e : ((0 : A₁), v.2 - ρ.2) - v = - ρ := by ext <;> simp [h2]
    show ((0 : A₁), v.2 - ρ.2) - v ∈ RR F X₁ X₂
    rw [e]
    exact Submodule.neg_mem _ h1
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Submodule.Quotient.eq]
    have e : ((0 : A₁), a) - ((0 : A₁), b) = ((0 : A₁), a - b) := by ext <;> simp
    show ((0 : A₁), a) - ((0 : A₁), b) ∈ RR F X₁ X₂ ↔ ((0 : A₁), a - b) ∈ RR F X₁ X₂
    rw [e]
end UnitaryTraceFormula.Fl.ProductLatticeIndex

namespace UnitaryTraceFormula.Fl
open UnitaryTraceFormula.Fl.ProductLatticeIndex

theorem fib : GraphLatticeFibreCount := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ D r₁ r₂ P hP Q hQ
  obtain ⟨h, -, hfd, hadj, hint, -⟩ := D
  haveI := UnitaryTraceFormula.SchwartzProductAlgebras.gd h
  haveI : FiniteDimensional F A₁ := Module.Finite.of_surjective (LinearMap.fst F A₁ A₂) LinearMap.fst_surjective
  haveI : FiniteDimensional F A₂ := Module.Finite.of_surjective (LinearMap.snd F A₁ A₂) LinearMap.snd_surjective
  have hi₁ : IsIntegral (oF F) X₁ := hint.map ((AlgHom.fst F A₁ A₂).restrictScalars (oF F))
  have hi₂ : IsIntegral (oF F) X₂ := hint.map ((AlgHom.snd F A₁ A₂).restrictScalars (oF F))
  have hp : ∃ p : F[X], aeval X₁ p = 0 ∧ aeval X₂ p = 1 := by
    have h1 : ((0 : A₁), (1 : A₂)) ∈ Algebra.adjoin F {((X₁, X₂) : A₁ × A₂)} := by rw [hadj]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨p, hp⟩ := h1
    have hp' : aeval ((X₁, X₂) : A₁ × A₂) p = (0, 1) := hp
    refine ⟨p, ?_, ?_⟩
    · have := aeval_algHom_apply (AlgHom.fst F A₁ A₂) ((X₁, X₂) : A₁ × A₂) p
      rw [hp'] at this
      simpa using this
    · have := aeval_algHom_apply (AlgHom.snd F A₁ A₂) ((X₁, X₂) : A₁ × A₂) p
      rw [hp'] at this
      simpa using this
  obtain ⟨u, hB⟩ := exists_orderGeneratorProperties h hi₁ hp
  have hR : Lat (F := F) (RR F X₁ X₂) := lat_R hint hadj
  have hR₁ := lat_R₁ h hR hi₁
  have hR₂ := lat_R₂ h hR hi₂
  have hm₁ : MonogenicOrder (F := F) X₁ ∈ StableLatticesUnder F X₁ := ⟨hR₁, fun y hy => R_stable hy⟩
  have hm₂ : OrderInterSecondFactor F X₁ X₂ ∈ StableLatticesUnder F X₂ := ⟨lat_I h hR hi₂, fun y hy => I_mul hB X_mem hy⟩
  have e1 : Nat.card (Fib X₁ X₂ P Q) = ix ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (RR F X₁ X₂) := by
    rw [card_indep h hp hP hQ hm₁ hm₂, card_base h hB hR hi₁ hi₂, ix_RX_base]
  have hprod := isLattice_prod₂ h hR₁ hR₂
  have hle : RR F X₁ X₂ ≤ (MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂) := fun y hy => ⟨fst_R hy, snd_R hy⟩
  have e2 := UnitaryTraceFormula.IntegralClosureIndex.chi_le h hprod hR hle
  have e3 := UnitaryTraceFormula.IntegralClosureIndex.latticeIndex_pow h hprod hR
  show Nat.card (Fib X₁ X₂ P Q) = _
  rw [e1, e3, e2, Int.toNat_natCast, ← e3]
end UnitaryTraceFormula.Fl
end
end
