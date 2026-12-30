import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.Statements
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.N.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs)
theorem hasProd_of_compl {ι : Type*} (s : Finset ι) {x : ι → ℂ} {a : ℂ} (h : HasProd (fun i : {i // i ∉ s} => x i) a) :
    HasProd x (a * ∏ i ∈ s, x i) := by
  have h1 := (hasProd_subtype_iff_mulIndicator (s := {i | i ∉ s})).1 h
  have hy : HasProd (fun i => if i ∈ s then x i else 1) (∏ i ∈ s, x i) := by
    have := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ι)
      (f := fun i => if i ∈ s then x i else 1) (s := s) (fun i hi => by simp [hi])
    rwa [Finset.prod_congr rfl (fun i hi => by simp [hi] : ∀ i ∈ s, (if i ∈ s then x i else 1) = x i)] at this
  have h2 := h1.mul hy
  convert h2 using 1
  funext i
  by_cases hi : i ∈ s <;> simp [hi, Set.mulIndicator]
variable {k : Fld} [NumberField k] {n m : ℕ} {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)}
theorem not_dual_of_rank_ne (h : n ≠ m) (t : ℝ) : ¬ RankinSelbergTheory.Du π π' t := fun ⟨e, _⟩ => h e
set_option maxHeartbeats 1000000 in
theorem pair_fin (I : In) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) (h : n ≠ m) {P Pd ε}
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) : ∃ f, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 f ∧
      ∀ s : ℂ, 1 < s.re → f s ≠ 0 ∧ HasProd (fun v => (evq v (P v) s)⁻¹) (f s) := by
  obtain ⟨f, df, pf, lf⟩ := (I.ent k n m π π' P Pd ε hn hm u u' J).1 (not_dual_of_rank_ne h)
  refine ⟨f, df, pf, lf, ?_⟩
  obtain ⟨S1, α, a⟩ := AutomorphicTensorProduct.Ar.ex_sat I π hn
  obtain ⟨S2, β, b⟩ := AutomorphicTensorProduct.Ar.ex_sat I π' hm
  have a' : RankinSelbergTheory.Sat π (S1 ∪ S2) α := fun v hv => a v fun h => hv (Finset.mem_union_left _ h)
  have b' : RankinSelbergTheory.Sat π' (S1 ∪ S2) β := fun v hv => b v fun h => hv (Finset.mem_union_right _ h)
  generalize S1 ∪ S2 = S at a' b'
  obtain ⟨L, dL, -, hL, nL⟩ := (I.part k n m π π' S α β hn hm u u' a' b').1 (not_dual_of_rank_ne h)
  have ne : ∀ v (s : ℂ), 1 ≤ s.re → evq v (P v) s ≠ 0 := fun v s hs =>
    ((I.exp k n π v hn u).2.1 m π' (P v) (Pd v) (ε v) hm u' (J v) s hs).1
  have loc : ∀ v (hv : v ∉ S) (s : ℂ), RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = evq v (P v) s := by
    intro v hv s
    obtain ⟨g, gn, G, -⟩ := I.glob k n π v hn
    obtain ⟨g', gn', -⟩ := I.glob k m π' v hm
    rw [evq, (RankinSelbergTheory.le_unr hn hm g g' (a' v hv) (b' v hv) G.1 G.2 gn gn' (J v)).1, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval]
  have hl : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (evq v.1 (P v.1) s)⁻¹) (L s) := fun s hs => by
    have := hL s hs
    convert this using 2 with v
    rw [loc v.1 v.2 s]
  have dP : Differentiable ℂ fun s => ∏ v ∈ S, evq v (P v) s := by
    have := Differentiable.finsetProd (u := S) (fun w _ => BaseChangeAndInduction.Ai.differentiable_evalq w (P w))
    simpa [Finset.prod_fn] using this
  have key : (fun s => f s * ∏ v ∈ S, evq v (P v) s) = L := by
    refine RankinSelbergTheory.C4.ext_lR (df.mul dP) dL (ev_lR.2 ?_)
    obtain ⟨x, hx⟩ := lf
    refine ⟨max x 1, fun s hs => ?_⟩
    obtain ⟨a, ha, e⟩ := hx s ((le_max_left _ _).trans_lt hs)
    have h1 : 1 < s.re := (le_max_right _ _).trans_lt hs
    have g2 := BaseChangeAndInduction.Ai.hasProd_compl S (x := fun v => (evq v (P v) s)⁻¹) (fun v _ => inv_ne_zero (ne v s h1.le)) ha
    have := (hl s h1).unique g2
    simp only [inv_inv] at this
    rw [this, e]; simp
  intro s hs
  have ee := congrFun key s
  have n1 := nL s hs.le
  rw [← ee] at n1
  refine ⟨left_ne_zero_of_mul n1, ?_⟩
  have h2 := hasProd_of_compl S (x := fun v => (evq v (P v) s)⁻¹) (hl s hs)
  convert h2 using 1
  rw [← ee, Finset.prod_inv_distrib, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul n1), mul_one]
theorem eps_fin (I : In) (hn : 0 < n) (hm : 0 < m) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) :
    ∃ F : Finset (AutomorphicTensorProduct.Pl k), (∀ v ∉ F, ε v = 1) ∧ ∀ v, LocalHarmonicAnalysis.Ja.Mono v (ε v) := by
  obtain ⟨S1, α, a⟩ := AutomorphicTensorProduct.Ar.ex_sat I π hn
  obtain ⟨S2, β, b⟩ := AutomorphicTensorProduct.Ar.ex_sat I π' hm
  have fu := Filter.eventually_cofinite.1 (RankinSelbergTheory.psi_unr k)
  refine ⟨S1 ∪ S2 ∪ fu.toFinset, fun v hv => ?_, fun v => ?_⟩
  · simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
    obtain ⟨g, gn, G, -⟩ := I.glob k n π v hn
    obtain ⟨g', gn', -⟩ := I.glob k m π' v hm
    exact (RankinSelbergTheory.le_unr hn hm g g' (a v hv.1.1) (b v hv.1.2) G.1 G.2 gn gn' (J v)).2.2 hv.2
  · obtain ⟨g, gn, G, -⟩ := I.glob k n π v hn
    obtain ⟨g', gn', -⟩ := I.glob k m π' v hm
    exact LocalHarmonicAnalysis.Ja.mono_LE g g' G.1 G.2 gn gn' (J v)
theorem pair_finitePart_functional_equation {a b : ℂ → ℂ} (G : RankinSelbergTheory.Gam π π' a b) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) {f fd : ℂ → ℂ}
    (df : Differentiable ℂ f) (dfd : Differentiable ℂ fd) (lf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) (lfd : RankinSelbergTheory.HasEulerProductFarRight Pd 1 fd)
    (hc : Continuous fun s => ∏ᶠ v, ε v s) (s : ℂ) : f s * b s = a s * (∏ᶠ v, ε v s) * fd (1 - s) := by
  obtain ⟨da, db, -, -, H⟩ := G
  obtain ⟨f', g', Q, df', dg', dQ, Q0, lf', lg', E⟩ := H P Pd ε J
  have d1 : Differentiable ℂ (1 : ℂ → ℂ) := differentiable_const (1 : ℂ)
  have C1 := AutomorphicTensorProduct.Ar.completedLFunction_cross_mul_eq dQ d1 df' df lf' lf
  have C2 := AutomorphicTensorProduct.Ar.completedLFunction_cross_mul_eq (RankinSelbergTheory.C4.refl_d dQ) d1 dg' dfd lg' lfd
  have c : Continuous fun s => f s * b s - a s * (∏ᶠ v, ε v s) * fd (1 - s) :=
    (df.continuous.mul db.continuous).sub ((da.continuous.mul hc).mul
      ((dfd.continuous).comp (by fun_prop : Continuous fun s : ℂ => 1 - s)))
  have := RankinSelbergTheory.C4.cancel dQ Q0 (x := s.re - 1) c.continuousOn (fun s _ => by
    have e1 := E s
    have c1 := C1 s
    have c2 := C2 (1 - s)
    simp only [sub_sub_cancel, Pi.one_apply, mul_one] at c1 c2
    rw [c1, c2] at e1
    linear_combination e1) s (by simp)
  linear_combination this
end UnitaryConverseTheorem.N.B
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.N.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open BaseChangeAndInduction.G (IsClassRankinSelbergData)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b A B : Cl x} {P Pd : ℂ[X]} {ε : ℂ → ℂ}
theorem Lp_thc_eq_of_GD (G : GoodPsi x ψ) (h : IsClassRankinSelbergData ψ a b P Pd ε) : InverseLocalLPolynomial ψ (mirrorClass a) (mirrorClass b) = Pd := by
  obtain ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩ := h
  have l := LocalHarmonicAnalysis.WhittakerTypeLFactors.lPolynomial_of_lEpsilonFactors G.1 G.2 i.2.1.1 i'.2.1.1 L
  have j := BaseChangeAndInduction.G.irreducibleGeneric_dual i
  have j' := BaseChangeAndInduction.G.irreducibleGeneric_dual i'
  have c := BaseChangeAndInduction.G.cl_th ρ
  have c' := BaseChangeAndInduction.G.cl_th ρ'
  obtain ⟨Qd, e, D⟩ := lp_spec G (ψ := ψ) (a := mirrorClass (cl ρ)) (b := mirrorClass (cl ρ'))
    (c ▸ (BaseChangeAndInduction.G.generic_class_of_irreducibleGeneric j).1) (c' ▸ (BaseChangeAndInduction.G.generic_class_of_irreducibleGeneric j').1) (c ▸ (BaseChangeAndInduction.G.generic_class_of_irreducibleGeneric j).2) (c' ▸ (BaseChangeAndInduction.G.generic_class_of_irreducibleGeneric j').2)
  rw [← c, ← c'] at D ⊢
  have L2 := D.any j.2.1 j'.2.1
  exact (LocalHarmonicAnalysis.WhittakerTypeLFactors.lPolynomial_of_lEpsilonFactors G.1 G.2 j.2.1.1 j'.2.1.1 L2).1.uniq l.2
theorem generic_and_irreducible_of_allUnitaryChars (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) {D : Multiset (Cl x)} (h : AllUnitaryChars D) : AllClassesGenericPosDim ψ D ∧ BaseChangeAndInduction.IrrM ψ D := by
  have g : AllClassesGenericPosDim ψ D := fun a m => by
    obtain ⟨χ, k, -, rfl⟩ := h a m
    exact ⟨(cuspidal_charClass k).pos, (cuspidal_charClass k).gp G⟩
  refine ⟨g, (hC x ψ D G g).2.1 fun a m => ?_⟩
  obtain ⟨χ, k, u, rfl⟩ := h a m
  refine ⟨_, isUnlinkedSegmentProduct_character hA G k, ?_⟩
  simp only [Sm, Multiset.mem_singleton]
  rintro p rfl
  exact ⟨cuspidal_charClass k, 0, fun y => by rw [centralChar_charClass k]; simp [u], by norm_num⟩
theorem allUnitaryChars_map {D : Multiset (Cl x)} (h : AllUnitaryChars D) : AllUnitaryChars (D.map mirrorClass) := fun c m => by
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨χ, k, u, rfl⟩ := h e he
  exact ⟨χ⁻¹, cont_inv' k, fun y => by simp [u], classDual_character _⟩
theorem lPolynomial_eq_prod_of_allUnitaryChars (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) (ha : 0 < dm a) (ga : IsGenericClass ψ a) (hb : 0 < dm b) (gb : IsGenericClass ψ b)
    (h : AllUnitaryChars (supp b)) : InverseLocalLPolynomial ψ a b = ((supp b).map fun e => InverseLocalLPolynomial ψ a e).prod := by
  obtain ⟨g, irr⟩ := generic_and_irreducible_of_allUnitaryChars hA hC G h
  rw [lp_symm G ha hb ga gb, (hC x ψ _ G g).1 irr b a hb gb (bind_support_of_cuspidal (allCuspidal_support hb)).symm ha ga, lPolynomialMultiset_singleton_right]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun e m => lp_symm G (g e m).1 ha (g e m).2 ga)
theorem gamma_eq_multisetGamma_supp (G : GoodPsi x ψ) (h : IsClassRankinSelbergData ψ a b P Pd ε) : MeromorphicEq (gam a b ψ) (multisetGammaFactor (supp a) (supp b) ψ) := by
  obtain ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩ := h
  obtain ⟨-, e1, e2⟩ := gamLE x n m ρ ρ' ψ i.1 i'.1 G i.2.1 i'.2.1 i.2.2 i'.2.2
  rw [e1]; exact e2
theorem multisetGamma_bind {ι : Type*} (S : Multiset (Cl x)) (X : Multiset ι) (f : ι → Multiset (Cl x)) (s : ℂ) :
    multisetGammaFactor S (X.bind f) ψ s = (X.map fun i => multisetGammaFactor S (f i) ψ s).prod := by
  simp only [multisetGammaFactor, Multiset.map_bind, Multiset.prod_bind]
  exact Multiset.prod_map_prod_map _ _
theorem ev_prod {ι : Type*} (Z : Multiset ι) (f g : ι → ℂ[X]) (e : ι → ℂ → ℂ) (s : ℂ) :
    (Z.map fun i => e i s * evq x.v (f i) s / evq x.v (g i) (1 - s)).prod =
      (Z.map fun i => e i s).prod * evq x.v (Z.map f).prod s / evq x.v (Z.map g).prod (1 - s) := by
  induction Z using Multiset.induction_on with
  | empty => simp [evq]
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [ih]
    simp only [evq, Polynomial.eval_mul]
    ring
section fam
variable {ι : Type*} (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) (ha : 0 < dm A) (ga : IsGenericClass ψ A) (X : Multiset ι)
  (B : ι → Cl x) (p pd : ι → ℂ[X]) (ε : ι → ℂ → ℂ)
include hA hC G ha ga
theorem side (hX : ∀ i ∈ X, IsClassRankinSelbergData ψ A (B i) (p i) (pd i) (ε i)) (hU : ∀ i ∈ X, AllUnitaryChars (supp (B i))) :
    (X.map p).prod = ((X.bind fun i => supp (B i)).map (InverseLocalLPolynomial ψ A)).prod ∧
    (X.map pd).prod = ((X.bind fun i => supp (B i)).map fun e => InverseLocalLPolynomial ψ (mirrorClass A) (mirrorClass e)).prod ∧
    MeromorphicEq (fun s => (X.map fun i => ε i s * evq x.v (p i) s / evq x.v (pd i) (1 - s)).prod)
      (multisetGammaFactor (supp A) (X.bind fun i => supp (B i)) ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Multiset.map_bind, Multiset.prod_bind]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun i m => ?_)
    obtain ⟨-, hb, gb⟩ := (hX i m).pos
    rw [← lp_eq G (hX i m), lPolynomial_eq_prod_of_allUnitaryChars hA hC G ha ga hb gb (hU i m)]
  · rw [Multiset.map_bind, Multiset.prod_bind]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun i m => ?_)
    obtain ⟨-, hb, gb⟩ := (hX i m).pos
    have hb' : 0 < dm (mirrorClass (B i)) := (rank_classDual _).symm ▸ hb
    have ha' : 0 < dm (mirrorClass A) := (rank_classDual _).symm ▸ ha
    have h2 : AllUnitaryChars (supp (mirrorClass (B i))) := by rw [support_classDual hb]; exact allUnitaryChars_map (hU i m)
    rw [← Lp_thc_eq_of_GD G (hX i m), lPolynomial_eq_prod_of_allUnitaryChars hA hC G ha' (ga.dualClass_generic G) hb' (gb.dualClass_generic G) h2, support_classDual hb, Multiset.map_map]
    rfl
  · refine MeromorphicEq.trans (MeromorphicEq.mprod X (G := fun i => multisetGammaFactor (supp A) (supp (B i)) ψ) fun i m => ?_) (.of_eq fun s => ?_)
    · refine MeromorphicEq.trans (.of_eq fun s => ?_) (gamma_eq_multisetGamma_supp G (hX i m))
      rw [(hX i m).gam G]
    · rw [multisetGamma_bind]
theorem two {κ : Type*} (Y : Multiset κ) (B' : κ → Cl x) (p' pd' : κ → ℂ[X]) (ε' : κ → ℂ → ℂ)
    (hX : ∀ i ∈ X, IsClassRankinSelbergData ψ A (B i) (p i) (pd i) (ε i)) (hU : ∀ i ∈ X, AllUnitaryChars (supp (B i)))
    (hY : ∀ i ∈ Y, IsClassRankinSelbergData ψ A (B' i) (p' i) (pd' i) (ε' i)) (hV : ∀ i ∈ Y, AllUnitaryChars (supp (B' i)))
    (hS : (X.bind fun i => supp (B i)) = Y.bind fun i => supp (B' i)) :
    (X.map p).prod = (Y.map p').prod ∧ (X.map pd).prod = (Y.map pd').prod ∧
      ∀ s, (X.map fun i => ε i s).prod = (Y.map fun i => ε' i s).prod := by
  obtain ⟨a1, a2, a3⟩ := side hA hC G ha ga X B p pd ε hX hU
  obtain ⟨b1, b2, b3⟩ := side hA hC G ha ga Y B' p' pd' ε' hY hV
  rw [← hS] at b1 b2 b3
  have e1 := a1.trans b1.symm
  have e2 := a2.trans b2.symm
  refine ⟨e1, e2, fun s => congrFun (MeromorphicEq.eq_of_cont (f := fun s => (X.map fun i => ε i s).prod)
    (g := fun s => (Y.map fun i => ε' i s).prod) ?_ ?_ ?_) s⟩
  · have h1 : ((X.map p).prod).eval 0 = 1 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_one fun y m => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 m; exact (hX i hi).one.1
    have h2 : ((X.map pd).prod).eval 0 = 1 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_one fun y m => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 m; exact (hX i hi).one.2
    have n1 := (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) h1).ne
    have n2 := ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) h2).refl 1).ne
    filter_upwards [a3.trans b3.symm, n1, n2] with s h u1 u2
    rw [ev_prod, ev_prod, ← e1, ← e2] at h
    field_simp at h
    exact h
  · exact continuous_multiset_prod _ fun i hi => (BaseChangeAndInduction.G.mono_diff ((hX i hi).mono G)).continuous
  · exact continuous_multiset_prod _ fun i hi => (BaseChangeAndInduction.G.mono_diff ((hY i hi).mono G)).continuous
end fam
theorem cl_chr {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SymplecticTransfer.SqInt x.v ι) (c : Chr x) (hι : Fintype.card ι = 1)
    (h : ∀ (g : GLv ι x.v) y, δ.π g y = (c (Matrix.GeneralLinearGroup.det g) : ℂ) • y) : cl (AutomorphicComparison.squareIntegrableRep δ) = ch c := by
  have g : (AutomorphicComparison.squareIntegrableRep δ).Good := ⟨δ.smooth, δ.irr⟩
  obtain ⟨χ, k, e⟩ := exists_charClass_of_dim_eq_one ((LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g).trans hι)
  have cc1 : cc (cl (AutomorphicComparison.squareIntegrableRep δ)) = c := cc_cl g fun z => by
    ext y
    show δ.π _ y = _
    rw [h, det_sc, hι, pow_one]; rfl
  rw [← e, centralChar_charClass k] at cc1
  rw [← e, cc1]
theorem poly_one {v : AdelicSymplecticBasics.Pl x.k} (h0 : P.eval 0 = 1) (h : ∀ s, evq v P s ≠ 0) : P = 1 := by
  by_cases hd : 0 < P.degree
  · exfalso
    obtain ⟨y, hy⟩ := Complex.exists_root hd
    have y0 : y ≠ 0 := by rintro rfl; rw [IsRoot.def, h0] at hy; exact one_ne_zero hy
    have q1 : 1 < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
    have lq : (Real.log (SymplecticTransfer.qv v) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos q1).ne'
    have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : SymplecticTransfer.qv v ≠ 0)
    refine h (-(Complex.log y / Real.log (SymplecticTransfer.qv v))) ?_
    rw [evq, neg_neg, Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (by linarith), mul_div_cancel₀ _ lq,
      Complex.exp_log y0]
    exact hy
  · rw [not_lt] at hd
    rw [eq_C_of_degree_le_zero hd, coeff_zero_eq_eval_zero, h0, C_1]
theorem finitePart_eq_zero_of_rank_lt (c : Cu A) (hB : 0 < dm B) (hd : dm B < dm A) (s : ℂ) : FF (supp A) (supp B) s = 0 := by
  simp only [FF, ip, c.supp, Multiset.map_singleton, Multiset.sum_singleton]
  refine Multiset.count_eq_zero.2 fun m => ?_
  obtain ⟨e, he, h⟩ := Multiset.mem_map.1 m
  have := congrArg dm h
  rw [rank_classDual, rank_class_twist (nu_cont s)] at this
  have l : dm e ≤ rk (supp B) := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ he)
  rw [rk_supp hB] at l
  omega
theorem lPolynomial_eq_one_of_cuspidal_of_dim_lt (G : GoodPsi x ψ) (c : Cu A) (hd : dm B < dm A) (h : IsClassRankinSelbergData ψ A B P Pd ε) : P = 1 ∧ Pd = 1 := by
  obtain ⟨-, hB, -⟩ := h.pos
  obtain ⟨l1, l2⟩ := h.ld G
  obtain ⟨o1, o2⟩ := h.one
  refine ⟨poly_one (v := x.v) o1 fun s e => l1.root G e (finitePart_eq_zero_of_rank_lt c hB hd s),
    poly_one (v := x.v) o2 fun s e => l2.root G e (finitePart_eq_zero_of_rank_lt c.dualClass_supercuspidal ?_ ?_ s)⟩
  · rwa [rank_classDual]
  · rwa [rank_classDual, rank_classDual]
theorem epsilon_twist_eq_shift (G : GoodPsi x ψ) {t : ℂ} {P' Pd' : ℂ[X]} {ε' : ℂ → ℂ} (c : Cu A) (hd : dm B < dm A) (h : IsClassRankinSelbergData ψ A B P Pd ε)
    (h' : IsClassRankinSelbergData ψ (tw (nu x t) A) B P' Pd' ε') : ε' = fun s => ε (s + t) := by
  have H : nu x t * 1 = nu x t := by ext u; simp
  have := BaseChangeAndInduction.G.IsClassRankinSelbergData.tw H (nu_cont t) (continuous_const : Continuous (1 : Chr x)) h
  rw [tw_one] at this
  exact (BaseChangeAndInduction.G.uniq_aux G h' (.inl this)).2.2
end UnitaryConverseTheorem.N.B
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.N.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open BaseChangeAndInduction.G (IsClassRankinSelbergData)
variable {k : Fld} [NumberField k] {N m : ℕ}
theorem gammaData_localComponentClass (I : In) (π : Cusp k (Fin N)) (π' : Cusp k (Fin m)) (hn : 0 < N) (hm : 0 < m) {v : AutomorphicTensorProduct.Pl k} {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (ψv v) P Pd ε) : IsClassRankinSelbergData (ψv v) (localComponentClass π v) (localComponentClass π' v) P Pd ε :=
  let ⟨g, gn, G, _⟩ := I.glob k N π v hn
  let ⟨g', gn', _⟩ := I.glob k m π' v hm
  ⟨N, m, _, _, ⟨hn, g, gn⟩, ⟨hm, g', gn'⟩, rfl, rfl, L⟩
theorem pair_all (I : In) (τ : Cusp k (Fin N)) (hN : 0 < N) (u : τ.Unitary) (π : CF k) (uπ : π.f.Unitary) (hr : N ≠ π.rk) :
    ∃ P Pd ε f fd, RankinSelbergTheory.AreFiniteLocalFactors τ π.f P Pd ε ∧ Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 f ∧ Differentiable ℂ fd ∧ RankinSelbergTheory.HasEulerProductFarRight Pd 1 fd ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v => (evq v (P v) s)⁻¹) (f s) ∧ fd s ≠ 0 ∧
        HasProd (fun v => (evq v (Pd v) s)⁻¹) (fd s) := by
  obtain ⟨P, Pd, ε, J⟩ := AutomorphicTensorProduct.Ar.exists_jpss_factors I τ π.f hN π.2
  obtain ⟨P₂, Pd₂, ε₂, J₂⟩ := AutomorphicTensorProduct.Ar.exists_jpss_factors I τ.dual π.f.dual hN π.2
  have e : P₂ = Pd := funext fun v => by
    have d := gammaData_localComponentClass I τ π.f hN π.2 (J v)
    have d₂ := gammaData_localComponentClass I τ.dual π.f.dual hN π.2 (J₂ v)
    obtain ⟨-, -, -, -, -, h1, -⟩ := I.glob k N τ v hN
    obtain ⟨-, -, -, -, -, h2, -⟩ := I.glob k π.rk π.f v π.2
    rw [h1, h2] at d₂
    rw [← lp_eq (standardAddChar_good v) d₂, Lp_thc_eq_of_GD (standardAddChar_good v) d]
  subst e
  obtain ⟨f, df, pf, lf, hf⟩ := pair_fin I hN π.2 u uπ hr J
  obtain ⟨fd, dfd, -, lfd, hfd⟩ := pair_fin I hN π.2 u.dual uπ.dual hr J₂
  exact ⟨P, P₂, ε, f, fd, J, df, pf, lf, dfd, lfd, fun s hs => ⟨(hf s hs).2, (hfd s hs).1, (hfd s hs).2⟩⟩
theorem out_loc (I : In) (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (τ : Cusp k (Fin N)) (hN : 0 < N) (X : Isob k) (v : AutomorphicTensorProduct.Pl k)
    (P Pd : CF k → ℂ[X]) (ε : CF k → ℂ → ℂ) (hX : ∀ π ∈ X, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) (π.f.loc v) (ψv v) (P π) (Pd π) (ε π))
    {n : ℕ} (c : Fin n → Chr (ptV k v)) (p pd : Fin n → ℂ[X]) (e : Fin n → ℂ → ℂ)
    (hc : ∀ i, Continuous (c i) ∧ ∀ u, ‖(c i u : ℂ)‖ = 1)
    (hY : ∀ i, IsClassRankinSelbergData (ψv v) (localComponentClass τ v) (ch (c i)) (p i) (pd i) (e i))
    (hS : isobaricSupport X v = Finset.univ.val.map fun i => ch (c i)) :
    (X.map P).prod = (Finset.univ.val.map p).prod ∧ (X.map Pd).prod = (Finset.univ.val.map pd).prod ∧
      ∀ s, (X.map fun π => ε π s).prod = (Finset.univ.val.map fun i => e i s).prod := by
  obtain ⟨-, -, -, d, g, -⟩ := I.glob k N τ v hN
  refine two hA hC (standardAddChar_good v) (d.symm ▸ hN) g X (fun π => localComponentClass π.f v) P Pd ε Finset.univ.val (fun i => ch (c i)) p pd e
    (fun π m => gammaData_localComponentClass I τ π.f hN π.2 (hX π m)) (fun π m y hy => ?_) (fun i _ => hY i) (fun i _ y hy => ?_) ?_
  · have : y ∈ isobaricSupport X v := Multiset.mem_bind.2 ⟨π, m, hy⟩
    rw [hS] at this
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 this
    exact ⟨c i, (hc i).1, (hc i).2, rfl⟩
  · rw [(cuspidal_charClass (hc i).1).supp, Multiset.mem_singleton] at hy
    exact ⟨c i, (hc i).1, (hc i).2, hy⟩
  · show isobaricSupport X v = _
    rw [hS, ← Multiset.bind_singleton]
    exact Multiset.bind_congr fun i _ => ((cuspidal_charClass (hc i).1).supp).symm
theorem gammaData_characterDatum [IsCMField k] (I : In) {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} {φ : AutomorphicTensorProduct.Datum S n 0} {c : ∀ v : SymplecticTransfer.Pf k S, Fin n → Chr (ptV k v.1)}
    (hφ : UnitaryConverseTheorem.N.IsUnitaryCharacterDatum φ c) (τ : Cusp k (Fin N)) (hN : 0 < N) (v : SymplecticTransfer.Pf k S) (a : Fin n) (hk : Continuous (c v a)) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v.1) (reindexToFin (AutomorphicComparison.squareIntegrableRep ((φ.fam v).δ ((φ.fam v).β.blk a)))) (ψv v.1) P Pd ε) :
    IsClassRankinSelbergData (ψv v.1) (localComponentClass τ v.1) (ch (c v a)) P Pd ε := by
  obtain ⟨-, inj, hδ⟩ := hφ v
  obtain ⟨g, gn, G, _⟩ := I.glob k N τ v.1 hN
  have card : Fintype.card ((φ.fam v).β.B ((φ.fam v).β.blk a)) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨a, rfl⟩, fun y => Subtype.ext (inj y.2)⟩
  have e := cl_chr (x := ptV k v.1) ((φ.fam v).δ ((φ.fam v).β.blk a)) (c v a) card (hδ a)
  have g0 : (AutomorphicComparison.squareIntegrableRep ((φ.fam v).δ ((φ.fam v).β.blk a))).Good := ⟨((φ.fam v).δ _).smooth, ((φ.fam v).δ _).irr⟩
  have e' : cl (x := ptV k v.1) (reindexToFin (AutomorphicComparison.squareIntegrableRep ((φ.fam v).δ ((φ.fam v).β.blk a)))) = ch (c v a) :=
    (LocalHarmonicAnalysis.LinkedSegments.class_reindex _ g0).trans e
  refine ⟨N, _, _, _, ⟨hN, g, gn⟩, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class ?_ ?_, rfl, e', L⟩
  · rw [e', dim_charClass hk]; exact one_pos
  · rw [e']; exact (cuspidal_charClass hk).gp G
theorem s_loc (I : In) (τ₀ τ : Cusp k (Fin N)) (π : CF k) (hN : 0 < N) (u : AutomorphicTensorProduct.Pl k) (t : ℂ) (cu : Cu (localComponentClass τ₀ u))
    (hr : π.rk < N) (e : localComponentClass τ u = tw (nu _ t) (localComponentClass τ₀ u)) {P₀ Pd₀ ε₀ P Pd ε}
    (L₀ : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ₀.loc u) (π.f.loc u) (ψv u) P₀ Pd₀ ε₀) (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc u) (π.f.loc u) (ψv u) P Pd ε) :
    P = 1 ∧ Pd = 1 ∧ ε = fun s => ε₀ (s + t) := by
  have d₀ := gammaData_localComponentClass I τ₀ π.f hN π.2 L₀
  have d := gammaData_localComponentClass I τ π.f hN π.2 L
  obtain ⟨-, -, G, dτ, -⟩ := I.glob k N τ u hN
  obtain ⟨-, -, -, dτ₀, -⟩ := I.glob k N τ₀ u hN
  obtain ⟨-, -, -, dπ, -⟩ := I.glob k π.rk π.f u π.2
  have cu' : Cu (localComponentClass τ u) := e ▸ cu.tw (nu_cont t)
  obtain ⟨h1, h2⟩ := lPolynomial_eq_one_of_cuspidal_of_dim_lt G cu' (by rw [dτ, dπ]; exact hr) d
  exact ⟨h1, h2, epsilon_twist_eq_shift G cu (by rw [dτ₀, dπ]; exact hr) d₀ (e ▸ d)⟩
end UnitaryConverseTheorem.N.B
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.N.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
section alg
variable {ι : Type*}
theorem diff_mprod (X : Multiset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ X, Differentiable ℂ (F i)) :
    Differentiable ℂ fun s => (X.map fun i => F i s).prod := by
  induction X using Multiset.induction_on with
  | empty => simpa using differentiable_const (1 : ℂ)
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (by simp)).mul (ih fun i m => h i (by simp [m]))
theorem ne_mprod (X : Multiset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ X, Differentiable ℂ (F i)) (h0 : ∀ i ∈ X, F i ≠ 0) :
    (fun s => (X.map fun i => F i s).prod) ≠ 0 := by
  induction X using Multiset.induction_on with
  | empty => intro e; simpa using congrFun e 0
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact RankinSelbergTheory.C4.mul_ne (h a (by simp)) (diff_mprod t F fun i m => h i (by simp [m])) (h0 a (by simp))
      (ih (fun i m => h i (by simp [m])) fun i m => h0 i (by simp [m]))
theorem poly_mul' {f g : ℂ → ℂ} (hf : RankinSelbergTheory.Poly f) (hg : RankinSelbergTheory.Poly g) : RankinSelbergTheory.Poly fun s => f s * g s := by
  intro a b
  obtain ⟨C, N, h⟩ := hf a b
  obtain ⟨C', N', h'⟩ := hg a b
  refine ⟨C * C', N + N', fun s h1 h2 => ?_⟩
  rw [norm_mul]
  have e1 := h s h1 h2
  have e2 := h' s h1 h2
  calc ‖f s‖ * ‖g s‖ ≤ (C * (1 + |s.im|) ^ N) * (C' * (1 + |s.im|) ^ N') :=
        mul_le_mul e1 e2 (norm_nonneg _) ((norm_nonneg _).trans e1)
    _ = C * C' * (1 + |s.im|) ^ (N + N') := by rw [pow_add]; ring
theorem poly_mprod (X : Multiset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ X, RankinSelbergTheory.Poly (F i)) :
    RankinSelbergTheory.Poly fun s => (X.map fun i => F i s).prod := by
  induction X using Multiset.induction_on with
  | empty =>
    intro a b
    exact ⟨1, 0, fun s _ _ => by simp⟩
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact poly_mul' (h a (by simp)) (ih fun i m => h i (by simp [m]))
theorem hasProd_mprod {J : Type*} (X : Multiset ι) (x : ι → J → ℂ) (a : ι → ℂ) (h : ∀ i ∈ X, HasProd (x i) (a i)) :
    HasProd (fun j => (X.map fun i => x i j).prod) (X.map a).prod := by
  induction X using Multiset.induction_on with
  | empty => simpa using hasProd_one
  | cons b t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h b (by simp)).mul (ih fun i m => h i (by simp [m]))
theorem mono_prod (X : Multiset ι) {q : ℂ} (hq : q ≠ 0) (C C' : ι → ℂ) (a b : ι → ℤ) (y y' : ℂ) :
    (X.map fun i => (C i * q ^ (-((a i : ℂ) * y))) * (C' i * q ^ (-((b i : ℂ) * y')))).prod =
      (X.map fun i => C i * C' i).prod * q ^ (-((((X.map a).sum : ℤ) : ℂ) * y)) * q ^ (-((((X.map b).sum : ℤ) : ℂ) * y')) := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons i t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, Int.cast_add]
    rw [show -(((a i : ℂ) + (((t.map a).sum : ℤ) : ℂ)) * y) = -((a i : ℂ) * y) + -((((t.map a).sum : ℤ) : ℂ) * y) by ring,
      show -(((b i : ℂ) + (((t.map b).sum : ℤ) : ℂ)) * y') = -((b i : ℂ) * y') + -((((t.map b).sum : ℤ) : ℂ) * y') by ring,
      Complex.cpow_add _ _ hq, Complex.cpow_add _ _ hq]
    ring
end alg
theorem lim_id {aa bb H E Ep D : ℂ → ℂ} {c : ℂ} {x₀ : ℝ} (hc : c ≠ 0) (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0)
    (hE : Continuous E) (hD : ContinuousOn D {s | x₀ ≤ s.re}) (hEp : ContinuousOn Ep {s | x₀ ≤ s.re})
    (hn : ∀ s : ℂ, x₀ ≤ s.re → D s ≠ 0 ∧ Ep s ≠ 0)
    (key : ∀ s : ℂ, x₀ ≤ s.re → E (1 - s) * bb (1 - s) = aa (1 - s) * (H s * c) * Ep s * D s)
    (s : ℂ) (hs : x₀ ≤ s.re) : E (1 - s) = BaseChangeAndInduction.Ai.gLim aa bb H s * c * Ep s * D s := by
  set R : ℂ → ℂ := fun u => E (1 - u) / (Ep u * D u) with hR
  have hRc : ContinuousWithinAt (fun t : ℝ => R (s + t)) (Set.Ioi 0) 0 := by
    have hRo : ContinuousOn R {s | x₀ ≤ s.re} := by
      refine ContinuousOn.div ?_ (hEp.mul hD) fun u hu => mul_ne_zero (hn u hu).2 (hn u hu).1
      exact (hE.comp (by fun_prop : Continuous fun u : ℂ => 1 - u)).continuousOn
    have hm : Set.MapsTo (fun t : ℝ => s + t) (Set.Ioi 0) {s | x₀ ≤ s.re} := fun t (ht : 0 < t) => by
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re]; linarith
    have hs' : s + ((0 : ℝ) : ℂ) ∈ {s | x₀ ≤ s.re} := by simpa using hs
    have hc : ContinuousWithinAt (fun t : ℝ => s + (t : ℂ)) (Set.Ioi 0) 0 :=
      (by fun_prop : Continuous fun t : ℝ => s + (t : ℂ)).continuousWithinAt
    exact ContinuousWithinAt.comp (g := R) (hRo _ hs') hc hm
  have hlim : Tendsto (fun t : ℝ => aa (1 - (s + t)) * H (s + t) / bb (1 - (s + t))) (𝓝[>] (0 : ℝ)) (𝓝 (R s / c)) := by
    have hR0 : Tendsto (fun t : ℝ => R (s + t) / c) (𝓝[>] (0 : ℝ)) (𝓝 (R s / c)) := by
      have := hRc.tendsto.div_const c
      simpa using this
    refine hR0.congr' ?_
    filter_upwards [BaseChangeAndInduction.Ai.ev_ne hb hb0 s, self_mem_nhdsWithin] with t hbt (ht : 0 < t)
    have hst : x₀ ≤ (s + t).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    obtain ⟨hD1, hEp1⟩ := hn (s + t) hst
    have h4 := key (s + t) hst
    simp only [hR]
    field_simp
    linear_combination h4
  have hg : BaseChangeAndInduction.Ai.gLim aa bb H s = R s / c := hlim.limUnder_eq
  obtain ⟨h1, h2⟩ := hn s hs
  rw [hg]
  simp only [hR]
  field_simp
end UnitaryConverseTheorem.N.B
end
end
