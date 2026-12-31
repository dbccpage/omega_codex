import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
variable {ι : Type*}
theorem hasProd_add_fin (s : Finset ι) {x : ι → ℂ} {a : ℂ} (h : HasProd (fun i : {i // i ∉ s} => x i) a) :
    HasProd x (a * ∏ i ∈ s, x i) := by
  have h1 := (hasProd_subtype_iff_mulIndicator (s := {i | i ∉ s})).1 h
  have hy : HasProd (fun i => if i ∈ s then x i else 1) (∏ i ∈ s, x i) := by
    have := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ι)
      (f := fun i => if i ∈ s then x i else 1) (s := s) (fun b hb => by simp [hb])
    rwa [Finset.prod_congr rfl fun b hb => if_pos hb] at this
  convert h1.mul hy using 1
  funext i; by_cases hi : i ∈ s <;> simp [hi]
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem evq_eulP_eq_eul (v : Pl k) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    evq v (RankinSelbergTheory.rankinSelbergEulerPolynomial α β) s = RankinSelbergTheory.eul α β ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := by
  simp [evq, RankinSelbergTheory.rankinSelbergEulerPolynomial, RankinSelbergTheory.eul, eval_prod]
set_option maxHeartbeats 2000000 in
theorem evq_ne_zero_of_one_le_re (I : In) {π : Cusp k (Fin n)} {ρ : Cusp k (Fin m)} (hm : 0 < m) (hn : 0 < n) (uπ : π.Unitary)
    (uρ : ρ.Unitary) {P Pd : Pl k → ℂ[X]} {ε : Pl k → ℂ → ℂ} (J : RankinSelbergTheory.AreFiniteLocalFactors π ρ P Pd ε) (v : Pl k) (s : ℂ)
    (hs : 1 ≤ s.re) : evq v (P v) s ≠ 0 ∧ evq v (Pd v) s ≠ 0 := by
  have h := (I.exp k n π v hn uπ).2.1
  exact h m ρ (P v) (Pd v) (ε v) hm uρ (J v) s hs
set_option maxHeartbeats 1000000 in
theorem pair_euler_product_hasProd (I : In) {π : Cusp k (Fin n)} {ρ : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (uπ : π.Unitary)
    (uρ : ρ.Unitary) (nd : ∀ t, ¬ RankinSelbergTheory.Du π ρ t) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors π ρ P Pd ε) :
    ∃ f, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 f ∧
      ∀ s : ℂ, 1 < s.re → f s ≠ 0 ∧ HasProd (fun v => (evq v (P v) s)⁻¹) (f s) := by
  obtain ⟨f, df, pf, lf⟩ := (I.ent k n m π ρ P Pd ε hn hm uπ uρ J).1 nd
  obtain ⟨S1, α, a⟩ := Ar.ex_sat I π hn
  obtain ⟨S2, β, b⟩ := Ar.ex_sat I ρ hm
  set S' := S1 ∪ S2
  have a' : RankinSelbergTheory.Sat π S' α := fun v hv => a v fun h => hv (Finset.mem_union_left _ h)
  have b' : RankinSelbergTheory.Sat ρ S' β := fun v hv => b v fun h => hv (Finset.mem_union_right _ h)
  obtain ⟨L, dL, -, iL, nL⟩ := (I.part k n m π ρ S' α β hn hm uπ uρ a' b').1 nd
  have hP : ∀ v ∉ S', P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (β v) := fun v hv => by
    obtain ⟨g, gn, G, -⟩ := I.glob k n π v hn
    obtain ⟨g', gn', -⟩ := I.glob k m ρ v hm
    exact (RankinSelbergTheory.le_unr hn hm g g' (a' v hv) (b' v hv) G.1 G.2 gn gn' (J v)).1
  have ne := evq_ne_zero_of_one_le_re I hm hn uπ uρ J
  have dP : Differentiable ℂ fun s => ∏ v ∈ S', evq v (P v) s := by
    exact Differentiable.fun_finsetProd fun v _ => BaseChangeAndInduction.SupportCharacterSeparation.differentiable_eval_qpow₂ (v := v) (P v)
  have key : (fun s => f s * ∏ v ∈ S', evq v (P v) s) = L := by
    obtain ⟨x₀, lf⟩ := lf
    refine RankinSelbergTheory.C4.ext_lR (df.mul dP) dL (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨max x₀ 1, fun s hs => ?_⟩)
    obtain ⟨c, hc, e⟩ := lf s ((le_max_left _ _).trans_lt hs)
    have hs1 : 1 < s.re := (le_max_right _ _).trans_lt hs
    have h2 := Ai.hasProd_compl S' (fun v _ => inv_ne_zero (ne v s hs1.le).1) hc
    have h3 := iL s hs1
    have : (fun v : {v // v ∉ S'} => (evq v.1 (P v.1) s)⁻¹) =
        fun v : {v // v ∉ S'} => (RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := by
      funext v; rw [hP v.1 v.2, evq_eulP_eq_eul]
    rw [this] at h2
    rw [h3.unique h2, e]; simp
  refine ⟨f, df, pf, lf, fun s hs => ?_⟩
  have h3 := iL s hs
  have e1 : (fun v : {v // v ∉ S'} => (RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) =
      fun v : {v // v ∉ S'} => (evq v.1 (P v.1) s)⁻¹ := by
    funext v; rw [hP v.1 v.2, evq_eulP_eq_eul]
  rw [e1] at h3
  have h4 := hasProd_add_fin S' (x := fun v => (evq v (P v) s)⁻¹) h3
  have hk := congrFun key s
  have hprod : (∏ v ∈ S', evq v (P v) s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => (ne v s hs.le).1
  have ef : L s * ∏ v ∈ S', (evq v (P v) s)⁻¹ = f s := by
    rw [← hk, Finset.prod_inv_distrib]; field_simp
  refine ⟨?_, ef ▸ h4⟩
  rw [← ef]
  exact mul_ne_zero (nL s hs.le) (Finset.prod_ne_zero_iff.2 fun v _ => inv_ne_zero (ne v s hs.le).1)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
theorem gammaData_of_local_lEpsilon (I : In) (π : Cusp k (Fin n)) (ρ : Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m) (v : Pl k)
    {P Pd : ℂ[X]} {ε : ℂ → ℂ} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (ρ.loc v) (ψv v) P Pd ε) :
    BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass π v) (localComponentClass ρ v) P Pd ε := by
  obtain ⟨-, -, -, d, g, -⟩ := I.glob k n π v hn
  obtain ⟨-, -, -, d', g', -⟩ := I.glob k m ρ v hm
  exact ⟨n, m, π.loc v, ρ.loc v, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (by rw [d]; exact hn) g, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (by rw [d']; exact hm) g', rfl, rfl, L⟩
theorem exists_local_data_dual_pair (I : In) (π : Cusp k (Fin n)) (ρ : Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m)
    {P Pd : Pl k → ℂ[X]} {ε : Pl k → ℂ → ℂ} (J : RankinSelbergTheory.AreFiniteLocalFactors π ρ P Pd ε) :
    ∃ Pd' ε', RankinSelbergTheory.AreFiniteLocalFactors π.dual ρ.dual Pd Pd' ε' := by
  obtain ⟨P', Pd', ε', J'⟩ := Ar.exists_jpss_factors I π.dual ρ.dual hn hm
  have e : P' = Pd := funext fun v => by
    have d1 := gammaData_of_local_lEpsilon I π.dual ρ.dual hn hm v (J' v)
    have d2 := gammaData_of_local_lEpsilon I π ρ hn hm v (J v)
    obtain ⟨-, -, G, -⟩ := I.glob k n π v hn
    have e1 := AutomorphicTensorProduct.lp_dual G d2
    obtain ⟨-, -, -, -, -, c1, -⟩ := I.glob k n π v hn
    obtain ⟨-, -, -, -, -, c2, -⟩ := I.glob k m ρ v hm
    rw [← c1, ← c2, AutomorphicTensorProduct.lp_eq G d1] at e1
    exact e1
  exact ⟨Pd', ε', e ▸ J'⟩
theorem pair_functional_equation (I : In) {π : Cusp k (Fin n)} {ρ : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (uπ : π.Unitary)
    (uρ : ρ.Unitary) (nd : ∀ t, ¬ RankinSelbergTheory.Du π ρ t) (nd' : ∀ t, ¬ RankinSelbergTheory.Du π.dual ρ.dual t) {P Pd ε}
    (J : RankinSelbergTheory.AreFiniteLocalFactors π ρ P Pd ε) {a b : ℂ → ℂ} (G : RankinSelbergTheory.Gam π ρ a b) :
    ∃ f D, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ D ∧
      (∀ s : ℂ, 1 < s.re → f s ≠ 0 ∧ D s ≠ 0 ∧ HasProd (fun v => (evq v (P v) s)⁻¹) (f s) ∧
        HasProd (fun v => (evq v (Pd v) s)⁻¹) (D s)) ∧
      ∀ᶠ s in codiscrete ℂ, f (1 - s) * b (1 - s) = a (1 - s) * (∏ᶠ v, ε v (1 - s)) * D s := by
  obtain ⟨f, df, pf, lf, hf⟩ := pair_euler_product_hasProd I hn hm uπ uρ nd J
  obtain ⟨Pd', ε', J'⟩ := exists_local_data_dual_pair I π ρ hn hm J
  obtain ⟨D, dD, -, lD, hD⟩ := pair_euler_product_hasProd I hn hm uπ.dual uρ.dual nd' J'
  obtain ⟨-, -, -, -, H⟩ := G
  obtain ⟨F, G', Q, dF, dG', dQ, Q0, lF, lG', E⟩ := H P Pd ε J
  refine ⟨f, D, df, pf, dD, fun s hs => ⟨(hf s hs).1, (hD s hs).1, (hf s hs).2, (hD s hs).2⟩, ?_⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 Q0
  have dQ' : Differentiable ℂ fun s => Q (1 - s) := RankinSelbergTheory.C4.refl_d dQ
  have hz' : (fun s => Q (1 - s)) (1 - z) ≠ 0 := by simpa using hz
  filter_upwards [(BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire dQ' hz').ne] with s hs
  have C1 := Ar.completedLFunction_cross_mul_eq dQ (differentiable_const 1) dF df lF lf (1 - s)
  have C2 := Ar.completedLFunction_cross_mul_eq (RankinSelbergTheory.C4.refl_d dQ) (differentiable_const 1) dG' dD lG' lD s
  have E1 := E (1 - s)
  simp only [sub_sub_cancel, mul_one] at C1 C2 E1
  apply mul_left_cancel₀ hs
  rw [C1, C2] at E1
  linear_combination E1
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
theorem poly_one : RankinSelbergTheory.Poly (fun _ : ℂ => (1 : ℂ)) := fun a b => ⟨1, 0, fun s _ _ => by simp⟩
theorem poly_mul {f g : ℂ → ℂ} (hf : RankinSelbergTheory.Poly f) (hg : RankinSelbergTheory.Poly g) : RankinSelbergTheory.Poly fun s => f s * g s := fun a b => by
  obtain ⟨C, N, h⟩ := hf a b
  obtain ⟨C', N', h'⟩ := hg a b
  refine ⟨|C| * |C'|, N + N', fun s h1 h2 => ?_⟩
  have p0 : 0 ≤ (1 + |s.im|) := by positivity
  have e1 : ‖f s‖ ≤ |C| * (1 + |s.im|) ^ N := (h s h1 h2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have e2 : ‖g s‖ ≤ |C'| * (1 + |s.im|) ^ N' :=
    (h' s h1 h2).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity))
  rw [norm_mul, pow_add]
  calc ‖f s‖ * ‖g s‖ ≤ (|C| * (1 + |s.im|) ^ N) * (|C'| * (1 + |s.im|) ^ N') :=
        mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
    _ = _ := by ring
variable {k : Fld} [NumberField k]
theorem family_functional_equation (I : In) (ps : Multiset (AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k)) (hu : ∀ p ∈ ps, p.1.f.Unitary ∧ p.2.f.Unitary)
    (nd : ∀ p ∈ ps, ∀ t, ¬ RankinSelbergTheory.Du p.1.f p.2.f t ∧ ¬ RankinSelbergTheory.Du p.1.f.dual p.2.f.dual t)
    (P Pd : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → AutomorphicTensorProduct.Pl k → ℂ[X]) (ε : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → AutomorphicTensorProduct.Pl k → ℂ → ℂ)
    (J : ∀ p ∈ ps, RankinSelbergTheory.AreFiniteLocalFactors p.1.f p.2.f (P p) (Pd p) (ε p)) (a b : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → ℂ → ℂ)
    (G : ∀ p ∈ ps, RankinSelbergTheory.Gam p.1.f p.2.f (a p) (b p)) :
    ∃ E D, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ D ∧
      (∀ s : ℂ, 1 < s.re → D s ≠ 0 ∧ HasProd (fun v => ((ps.map fun p => evq v (P p v) s).prod)⁻¹) (E s) ∧
        HasProd (fun v => ((ps.map fun p => evq v (Pd p v) s).prod)⁻¹) (D s)) ∧
      ∀ᶠ s in codiscrete ℂ, E (1 - s) * (ps.map fun p => b p (1 - s)).prod =
        (ps.map fun p => a p (1 - s)).prod * (ps.map fun p => ∏ᶠ v, ε p v (1 - s)).prod * D s := by
  induction ps using Multiset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun _ => 1, differentiable_const 1, poly_one, differentiable_const 1, fun s _ => ?_,
      .of_forall fun s => by simp⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, inv_one]
    exact ⟨one_ne_zero, hasProd_one, hasProd_one⟩
  | cons p ps ih =>
    obtain ⟨E', D', dE', pE', dD', hs', fe'⟩ := ih (fun q m => hu q (Multiset.mem_cons_of_mem m))
      (fun q m => nd q (Multiset.mem_cons_of_mem m)) (fun q m => J q (Multiset.mem_cons_of_mem m))
      (fun q m => G q (Multiset.mem_cons_of_mem m))
    have m0 := Multiset.mem_cons_self p ps
    obtain ⟨f, D, df, pf, dD, hs, fe⟩ := pair_functional_equation I p.1.2 p.2.2 (hu p m0).1 (hu p m0).2 (fun t => (nd p m0 t).1)
      (fun t => (nd p m0 t).2) (J p m0) (G p m0)
    refine ⟨fun s => f s * E' s, fun s => D s * D' s, df.mul dE', poly_mul pf pE', dD.mul dD', fun s h => ?_, ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hs s h
      obtain ⟨b1, b2, b3⟩ := hs' s h
      refine ⟨mul_ne_zero a2 b1, ?_, ?_⟩
      · simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]; exact a3.mul b2
      · simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]; exact a4.mul b3
    · filter_upwards [fe, fe'] with s h1 h2
      simp only [Multiset.map_cons, Multiset.prod_cons]
      linear_combination (E' (1 - s) * (ps.map fun p => b p (1 - s)).prod) * h1 +
        (a p (1 - s) * (∏ᶠ v, ε p v (1 - s)) * D s) * h2
end AutomorphicTensorProduct.TensorLocalData
end
end
