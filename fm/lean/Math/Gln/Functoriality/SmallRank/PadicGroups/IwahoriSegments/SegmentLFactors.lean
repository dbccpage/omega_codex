import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
section
open NumberField Filter Matrix Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂ IsIrreducibleProduct)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf IsSegmentClass IsStandardList unramifiedTwistClass twistClass_cl)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a a' b c c' g φ : Cl x} {χ χ' : Chr x} {S T D D' : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L L' A B : List (Cl x)}
  {P Pd Q : ℂ[X]} {ε : ℂ → ℂ} {M M' : Multiset (Cl x × ℕ)} {p q : Cl x × ℕ} {l l' : List (Cl x × ℕ)} {t : ℝ}
abbrev residueCardPowNeg (x : Pt) (s : ℂ) : ℂ := (SymplecticTransfer.qv x.v : ℂ) ^ (-s)
theorem evq_eq_zero_iff_rootMultiplicity_ne_zero (h : P ≠ 0) (s) : evq x.v P s = 0 ↔ P.rootMultiplicity (residueCardPowNeg x s) ≠ 0 := by
  rw [← Nat.pos_iff_ne_zero, rootMultiplicity_pos h]; rfl
theorem ne0 (h : P.eval 0 = 1) : P ≠ 0 := by rintro rfl; simp at h
theorem dvd_of_rootMultiplicity_le (h : P.eval 0 = 1) (h' : Q ≠ 0) (e : ∀ s, P.rootMultiplicity (residueCardPowNeg x s) ≤ Q.rootMultiplicity (residueCardPowNeg x s)) :
    P ∣ Q := by
  refine (IsAlgClosed.splits P).dvd_of_roots_le_roots (ne0 h) (Multiset.le_iff_count.2 fun z => ?_)
  rw [count_roots, count_roots]
  by_cases z0 : z = 0
  · rw [rootMultiplicity_eq_zero (by simp [z0, h])]; exact Nat.zero_le _
  · obtain ⟨s, rfl⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.X_surj (v := x.v) z0; exact e s
theorem eq_of_rootMultiplicity_eq (h : P.eval 0 = 1) (h' : Q.eval 0 = 1)
    (e : ∀ s, P.rootMultiplicity (residueCardPowNeg x s) = Q.rootMultiplicity (residueCardPowNeg x s)) : P = Q :=
  LocalHarmonicAnalysis.WhittakerTypeLFactors.eq_of_dvd (dvd_of_rootMultiplicity_le h (ne0 h') fun s => (e s).le) (dvd_of_rootMultiplicity_le h' (ne0 h) fun s => (e s).ge) h h'
theorem polynomial_eq_of_evq_eq (e : ∀ s, evq x.v P s = evq x.v Q s) : P = Q :=
  eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z hz => by
    obtain ⟨s, rfl⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.X_surj (v := x.v) hz; exact e s)
theorem rootMultiplicity_multiset_map_prod {I : Type*} (u : Multiset I) (F : I → ℂ[X]) (h : ∀ i ∈ u, F i ≠ 0) (z : ℂ) :
    (u.map F).prod.rootMultiplicity z = (u.map fun i => (F i).rootMultiplicity z).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons i u ih =>
    have h' : ∀ j ∈ u, F j ≠ 0 := fun j m => h j (by simp [m])
    rw [Multiset.map_cons, Multiset.prod_cons, rootMultiplicity_mul (mul_ne_zero (h i (by simp))
      (Multiset.prod_ne_zero fun m => let ⟨j, a, b⟩ := Multiset.mem_map.1 m; h' j a b)), ih h']; simp
theorem one_mprod {I : Type*} (u : Multiset I) (F : I → ℂ[X]) (h : ∀ i ∈ u, (F i).eval 0 = 1) : (u.map F).prod.eval 0 = 1 := by
  rw [eval_multiset_prod, Multiset.map_map]
  exact Multiset.prod_eq_one fun y m => let ⟨j, a, b⟩ := Multiset.mem_map.1 m; b ▸ h j a
theorem meromorphicOrderAt_eq_rootMultiplicity (h : P ≠ 0) (s) : meromorphicOrderAt (evq x.v P) s = ((P.rootMultiplicity (residueCardPowNeg x s) : ℕ) : ℤ) := by
  obtain ⟨R, e, r⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h (residueCardPowNeg x s)
  generalize P.rootMultiplicity (residueCardPowNeg x s) = j at e
  subst e
  have X0 : residueCardPowNeg x s ≠ 0 := LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero s
  have o1 := meromorphicOrderAt_evalQPow (x := x) (P := C (-(residueCardPowNeg x s)⁻¹) * (X - C (residueCardPowNeg x s)))
    ((separable_X_sub_C.unit_mul (isUnit_C.2 (by simp [X0])))) (by simp [X0]) s
  have an := fun P => (differentiable_evalQPow (x := x) P).analyticAt s
  have o0 : ∀ R : ℂ[X], evq x.v R s ≠ 0 → meromorphicOrderAt (evq x.v R) s = 0 := fun R r => by
    rw [(an R).meromorphicOrderAt_eq, (an R).analyticOrderAt_eq_zero.2 r]; rfl
  have mu : ∀ A B : ℂ[X], meromorphicOrderAt (evq x.v (A * B)) s = meromorphicOrderAt (evq x.v A) s + meromorphicOrderAt (evq x.v B) s :=
    fun A B => by
      rw [← meromorphicOrderAt_mul (an A).meromorphicAt (an B).meromorphicAt]; congr 1; funext z; simp [evq]
  rw [mu, o0 _ (by simp [evq, X0]), if_pos (by simp [evq]), zero_add] at o1
  clear h
  induction j with
  | zero => simpa using o0 R fun z => r (dvd_iff_isRoot.2 z)
  | succ j ih => rw [pow_succ', mul_assoc, mu, o1, ih]; norm_cast; omega
theorem AllClassesGenericPosDim.tw (h : AllClassesGenericPosDim ψ S) (k : Continuous χ) : AllClassesGenericPosDim ψ (S.map (tw χ)) :=
  Multiset.forall_mem_map_iff.2 fun a m => ⟨rank_class_twist k a ▸ (h a m).1, (h a m).2.tw k⟩
theorem generic_singleton (h : 0 < dm a) (k : IsGenericClass ψ a) : AllClassesGenericPosDim ψ {a} := by simp [AllClassesGenericPosDim, h, k]
@[simp] theorem lPolynomialMultiset_singleton_singleton : LpM ψ {a} {b} = InverseLocalLPolynomial ψ a b := by simp [LpM]
theorem lPolynomialMultiset_add_left : LpM ψ (S + T) D = LpM ψ S D * LpM ψ T D := by simp [LpM]
theorem lPolynomialMultiset_add_right : LpM ψ D (S + T) = LpM ψ D S * LpM ψ D T := by simp [LpM, Multiset.prod_map_mul]
theorem lPolynomialMultiset_bind_left {I : Type*} (u : Multiset I) (F : I → Multiset (Cl x)) :
    LpM ψ (u.bind F) T = (u.map fun i => LpM ψ (F i) T).prod := by simp [LpM, Multiset.map_bind, Multiset.prod_bind]
section
variable (G : GoodPsi x ψ)
include G
theorem gn_of_cus (h : AllCuspidal S) : AllClassesGenericPosDim ψ S := fun a m => ⟨(h a m).pos, (h a m).gp G⟩
theorem AllClassesGenericPosDim.generic_map_dual_class (h : AllClassesGenericPosDim ψ S) : AllClassesGenericPosDim ψ (S.map mirrorClass) :=
  Multiset.forall_mem_map_iff.2 fun a m => ⟨rank_classDual a ▸ (h a m).1, (h a m).2.dualClass_generic G⟩
theorem lp_spec (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) : ∃ Pd ε, IsClassRankinSelbergData ψ a b (InverseLocalLPolynomial ψ a b) Pd ε :=
  Classical.epsilon_spec (exists_classRankinSelbergData G h h' k k')
theorem lp_eq (d : IsClassRankinSelbergData ψ a b P Pd ε) : InverseLocalLPolynomial ψ a b = P :=
  let ⟨_, _, e⟩ := lp_spec G d.pos.1.1 d.pos.2.1 d.pos.1.2 d.pos.2.2; (uniq_aux G e (.inl d)).1
theorem lPolynomial_eq_of_lData : IsRankinSelbergLPolynomial ψ a b P → InverseLocalLPolynomial ψ a b = P := by
  rintro ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩
  obtain ⟨_, _, e⟩ := lp_spec G (generic_class_of_irreducibleGeneric i).1 (generic_class_of_irreducibleGeneric i').1 (generic_class_of_irreducibleGeneric i).2 (generic_class_of_irreducibleGeneric i').2
  exact (LocalHarmonicAnalysis.WhittakerTypeLFactors.lPolynomial_of_lEpsilonFactors G.1 G.2 i.2.1.1 i'.2.1.1 (e.any i.2.1 i'.2.1)).1.uniq L
theorem lp_dual (d : IsClassRankinSelbergData ψ a b P Pd ε) : InverseLocalLPolynomial ψ (mirrorClass a) (mirrorClass b) = Pd := lPolynomial_eq_of_lData G (d.ld G).2
theorem lp_le {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} (hn : 0 < n) (hm : 0 < m) (g : ρ.Good) (g' : ρ'.Good)
    (w : Generic ρ ψ) (w' : Generic ρ' ψ) (h : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) :
    InverseLocalLPolynomial ψ (cl ρ) (cl ρ') = P ∧ InverseLocalLPolynomial ψ (mirrorClass (cl ρ)) (mirrorClass (cl ρ')) = Pd :=
  have d : IsClassRankinSelbergData ψ (cl ρ) (cl ρ') P Pd ε := ⟨_, _, _, _, ⟨hn, g, w⟩, ⟨hm, g', w'⟩, rfl, rfl, h⟩
  ⟨lp_eq G d, lp_dual G d⟩
section
variable (h : 0 < dm a) (h' : 0 < dm b) (w : IsGenericClass ψ a) (w' : IsGenericClass ψ b)
include h h' w w'
theorem lp_spec' : ∃ ε, IsClassRankinSelbergData ψ a b (InverseLocalLPolynomial ψ a b) (InverseLocalLPolynomial ψ (mirrorClass a) (mirrorClass b)) ε :=
  let ⟨_, ε, d⟩ := lp_spec G h h' w w'; ⟨ε, lp_dual G d ▸ d⟩
theorem lp_one : (InverseLocalLPolynomial ψ a b).eval 0 = 1 := let ⟨_, _, d⟩ := lp_spec G h h' w w'; d.one.1
theorem lp_comm : InverseLocalLPolynomial ψ a b = InverseLocalLPolynomial ψ b a := let ⟨_, _, d⟩ := lp_spec G h h' w w'; (lp_eq G (d.symm G)).symm
theorem lp_tw {z} (H : χ * χ' = nu x z) (c : Continuous χ) (c' : Continuous χ') :
    InverseLocalLPolynomial ψ (tw χ a) (tw χ' b) = Ld.sh x.v z (InverseLocalLPolynomial ψ a b) := let ⟨_, _, d⟩ := lp_spec G h h' w w'; lp_eq G (d.tw H c c')
theorem lp_nu (z) : InverseLocalLPolynomial ψ (tw (nu x z) a) b = Ld.sh x.v z (InverseLocalLPolynomial ψ a b) := by
  simpa [tw_one] using lp_tw G h h' w w' (χ' := 1) (mul_one (nu x z)) (nu_cont z) continuous_const
theorem evq_Lp_tw_nu_eq_shift (z s) : evq x.v (InverseLocalLPolynomial ψ (tw (nu x z) a) b) s = evq x.v (InverseLocalLPolynomial ψ a b) (s + z) := by
  rw [lp_nu G h h' w w', Ld.evalQPowNeg_shift]
theorem lp_tw_move (c : Continuous χ) : InverseLocalLPolynomial ψ (tw χ a) b = InverseLocalLPolynomial ψ a (tw χ b) := by
  simpa [tw_inv, Ld.sh] using lp_tw G h ((rank_class_twist c b).symm ▸ h') w (w'.tw c) (χ' := χ⁻¹) (z := 0)
    ((mul_inv_cancel χ).trans nu_zero.symm) c c.inv
theorem gam_lp : ∃ ε, LocalHarmonicAnalysis.Ja.Mono x.v ε ∧
    gam a b ψ = fun s => ε s * evq x.v (InverseLocalLPolynomial ψ a b) s / evq x.v (InverseLocalLPolynomial ψ (mirrorClass a) (mirrorClass b)) (1 - s) :=
  let ⟨ε, d⟩ := lp_spec' G h h' w w'; ⟨ε, d.mono G, d.gam G⟩
end
theorem rootMultiplicity_lPolynomial_cuspidal (h : Cu a) (h' : Cu b) (s) : (InverseLocalLPolynomial ψ a b).rootMultiplicity (residueCardPowNeg x s) = FF {a} {b} s := by
  obtain ⟨P, Pd, ε, d, s1, -, f, -⟩ := cusp_pair G h h'
  have := meromorphicOrderAt_evalQPow (x := x) s1 d.one.1 s
  rw [meromorphicOrderAt_eq_rootMultiplicity (ne0 d.one.1), ← f] at this
  rw [lp_eq G d]; exact_mod_cast this
variable (hS : AllClassesGenericPosDim ψ S) (hT : AllClassesGenericPosDim ψ T)
include hS hT
theorem lPolynomialMultiset_eval_zero : (LpM ψ S T).eval 0 = 1 := one_mprod _ _ fun a m => one_mprod _ _ fun b m' =>
  lp_one G (hS a m).1 (hT b m').1 (hS a m).2 (hT b m').2
theorem rootMultiplicity_lPolynomialMultiset (z) : (LpM ψ S T).rootMultiplicity z = (S.map fun a => (T.map fun b => (InverseLocalLPolynomial ψ a b).rootMultiplicity z).sum).sum := by
  have o := fun a m b m' => lp_one G (hS a m).1 (hT b m').1 (hS a m).2 (hT b m').2
  rw [LpM, rootMultiplicity_multiset_map_prod _ _ fun a m => ne0 (one_mprod _ _ (o a m))]
  exact congrArg _ (Multiset.map_congr rfl fun a m => rootMultiplicity_multiset_map_prod _ _ (fun b m' => ne0 (o a m b m')) z)
theorem lPolynomialMultiset_comm : LpM ψ S T = LpM ψ T S := by
  rw [LpM, LpM, Multiset.prod_map_prod_map]
  exact congrArg _ (Multiset.map_congr rfl fun b m => congrArg _ (Multiset.map_congr rfl fun a m' =>
    lp_comm G (hS a m').1 (hT b m).1 (hS a m').2 (hT b m).2))
theorem lPolynomialMultiset_twist_left_eq_right (c : Continuous χ) : LpM ψ (S.map (tw χ)) T = LpM ψ S (T.map (tw χ)) := by
  simp only [LpM, Multiset.map_map, Function.comp]
  exact congrArg _ (Multiset.map_congr rfl fun a m => congrArg _ (Multiset.map_congr rfl fun b m' =>
    lp_tw_move G (hS a m).1 (hT b m').1 (hS a m).2 (hT b m').2 c))
end
theorem ex_cl {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) : Ex (cl ρ) t ↔ HasCentralExponent₄ ρ t := by
  rw [Ex, dm_class_eq_card g, Fintype.card_fin]
  exact ⟨fun h ω c => cc_cl g c ▸ h, fun h => h _ (cc_spec g)⟩
theorem Ex.nx (h : 0 < dm a) (e : Ex a t) : nx a = t := by
  obtain ⟨n, ρ, n0, g, rfl⟩ := rep h
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  exact LocalHarmonicAnalysis.GeometricLemma.normalizedExponent_eq_of_centralExponent g (by simpa using LocalHarmonicAnalysis.DescendingProductExponents.CE_of_expo g ((ex_cl g).1 e))
theorem tw_re (t : ℝ) (a : Cl x) : tw (nu x t) a = unramifiedTwistClass a t := by
  induction a using ind_cl with | h n ρ => rw [tw_nu, twistClass_cl]
theorem tw_nu_nu (z w : ℂ) (a : Cl x) : tw (nu x z) (tw (nu x w) a) = tw (nu x (z + w)) a := by rw [tw_tw, nu_add]
theorem tw_nu_zero (a : Cl x) : tw (nu x 0) a = a := by rw [nu_zero, tw_one]
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Matrix Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂ IsIrreducibleProduct)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf IsSegmentClass IsStandardList unramifiedTwistClass twistClass_cl)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a a' b c c' g φ : Cl x} {χ χ' : Chr x} {S T D D' : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L L' A B : List (Cl x)}
  {P Pd Q : ℂ[X]} {ε : ℂ → ℂ} {M M' : Multiset (Cl x × ℕ)} {p q : Cl x × ℕ} {l l' : List (Cl x × ℕ)} {t : ℝ}
open LocalHarmonicAnalysis.GeometricLemma (pts mem_pts unramifiedTwistClass_add unramifiedTwistClass_zero nx_twc_eq_add mem_cl)
theorem str_eq (p : Cl x × ℕ) : str p = (pts p.1 p.2 : Multiset (Cl x)) := by
  rw [str, pts, Finset.range_val, Multiset.range, Multiset.map_coe]
  refine congrArg _ (List.ext_getElem (by simp) fun i _ _ => ?_)
  simp only [← tw_re, List.getElem_map, List.getElem_range, List.getElem_ofFn]; simp
theorem mem_str : a ∈ str p ↔ ∃ i : ℕ, i ≤ p.2 ∧ unramifiedTwistClass p.1 (i - p.2 / 2) = a := by rw [str_eq, Multiset.mem_coe, mem_pts]
def qs (p : Cl x × ℕ) : Cl x := @Classical.epsilon _ ⟨p.1⟩ fun a => IsSegmentClassOf a p.1 p.2
def CuspidalMultisegment (M : Multiset (Cl x × ℕ)) : Prop := ∀ p ∈ M, Cu p.1
def LinkedSegments₂ (p q : Cl x × ℕ) : Prop := ¬ str p ⊆ str q ∧ ¬ str q ⊆ str p ∧
  ∃ r : Cl x × ℕ, Cu r.1 ∧ ∀ c, c ∈ str r ↔ c ∈ str p ∨ c ∈ str q
def IsUnlinked (M : Multiset (Cl x × ℕ)) : Prop := ∀ p ∈ M, ∀ q ∈ M, ¬ LinkedSegments₂ p q
theorem SG_qs_of_cu (h : Cu p.1) : IsSegmentClassOf (qs p) p.1 p.2 := by
  obtain ⟨c, k⟩ := p
  obtain ⟨m, σ, s, rfl⟩ := h
  obtain ⟨Δ, e⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.seg_ex (k := k) s rfl
  exact Classical.epsilon_spec (p := fun a => IsSegmentClassOf a (cl σ) k) ⟨_, _, _, Δ, σ, e, rfl, rfl⟩
theorem segmentClass_eq_of_isSegment (h : IsSegmentClassOf a c k) : qs (c, k) = a := (SG_qs_of_cu (p := (c, k)) h.cu).uniq h
theorem dm_qs_pos (h : Cu p.1) : 0 < dm (qs p) := (SG_qs_of_cu h).pos
theorem supp_qs_eq_str (h : Cu p.1) : supp (qs p) = str p := (SG_qs_of_cu h).supp.trans (str_eq p).symm
theorem nx_qs_eq_nx_fst (h : Cu p.1) : nx (qs p) = nx p.1 := (SG_qs_of_cu h).nx
theorem gp_qs_of_goodPsi (G : GoodPsi x ψ) (h : Cu p.1) : IsGenericClass ψ (qs p) :=
  let ⟨_, _, _, _, s, e, _⟩ := SG_qs_of_cu h; ⟨_, _, s.2.1, e, LocalHarmonicAnalysis.DescendingProductExponents.qGen x _ _ _ _ _ ψ G s⟩
theorem segmentClass_injective (h : Cu p.1) (h' : Cu q.1) (e : qs p = qs q) : p = q :=
  Multiset.singleton_inj.1 (LocalHarmonicAnalysis.GeometricLemma.comb (nx p.1) {p} {q} (by simp [h.pos]) (by simp [h'.pos, ← nx_qs_eq_nx_fst h, ← nx_qs_eq_nx_fst h', e])
    (by simp [← str_eq, ← supp_qs_eq_str h, ← supp_qs_eq_str h', e]))
theorem segmentClass_zero (h : Cu c) : qs (c, 0) = c := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  exact LocalHarmonicAnalysis.LinkedSegments.gu' x ψ _ _ G (gp_qs_of_goodPsi G h) (h.gp G) (by rw [supp_qs_eq_str h, h.supp]; simp [str, tw_nu_zero])
theorem str_tw (χ : Chr x) (p : Cl x × ℕ) : str (tw χ p.1, p.2) = (str p).map (tw χ) := by
  simp only [str, Multiset.map_map, Function.comp, tw_comm χ]
theorem str_thc_eq_map_thc (p : Cl x × ℕ) : str (mirrorClass p.1, p.2) = (str p).map mirrorClass := by
  simp only [str, Multiset.map_map, Function.comp, classDual_twist, ← nu_neg]
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.range _).2 (Finset.range _).2 (fun i _ => p.2 - i) ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_val, Finset.mem_range]
  · omega
  · omega
  · exact fun i h => ⟨p.2 - i, by omega, by omega⟩
  · intro i h; rw [Nat.cast_sub (by omega)]; congr 2; ring
theorem segmentClass_twist (k : Continuous χ) (h : Cu p.1) : qs (tw χ p.1, p.2) = tw χ (qs p) := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  exact LocalHarmonicAnalysis.LinkedSegments.gu' x ψ _ _ G (gp_qs_of_goodPsi G (h.tw k)) ((gp_qs_of_goodPsi G h).tw k) (by rw [supp_qs_eq_str (h.tw k), supp_tw k (dm_qs_pos h), supp_qs_eq_str h, str_tw])
theorem qs_thc_eq_thc_qs (h : Cu p.1) : qs (mirrorClass p.1, p.2) = mirrorClass (qs p) := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  exact LocalHarmonicAnalysis.LinkedSegments.gu' x ψ _ _ G (gp_qs_of_goodPsi G h.dualClass_supercuspidal) ((gp_qs_of_goodPsi G h).dualClass_generic G) (by rw [supp_qs_eq_str h.dualClass_supercuspidal, support_classDual (dm_qs_pos h), supp_qs_eq_str h, str_thc_eq_map_thc])
theorem linked_iff_linkedSegments {Δ Δ' : Sg x.v} : Δ.Linked Δ' ↔ LinkedSegments₂ (cl Δ.σ, Δ.k) (cl Δ'.σ, Δ'.k) := by
  have f : ∀ {P : Cl x → Prop}, (∀ d (τ : Rp (GLv (Fin d) x.v)), P (cl τ)) ↔ ∀ c, P c := ⟨ind_cl, fun h _ _ => h _⟩
  simp only [Sg.Linked, Sg.Sub, mem_cl, LinkedSegments₂, str_eq, Multiset.subset_iff, Multiset.mem_coe]
  refine and_congr (not_congr (f (P := fun c => c ∈ pts (cl Δ.σ) Δ.k → c ∈ pts (cl Δ'.σ) Δ'.k)))
    (and_congr (not_congr (f (P := fun c => c ∈ pts (cl Δ'.σ) Δ'.k → c ∈ pts (cl Δ.σ) Δ.k))) ⟨fun ⟨U, h⟩ => ⟨(cl U.σ, U.k), ⟨_, _, U.sc, rfl⟩, f.1 h⟩, ?_⟩)
  rintro ⟨⟨_, k⟩, ⟨m, σ, s, rfl⟩, h⟩
  exact ⟨⟨m, σ, k, s⟩, f.2 h⟩
theorem LinkedSegments₂.map {f : Cl x → Cl x} (i : Function.Injective f) (hc : ∀ c, Cu c → Cu (f c))
    (hs : ∀ p : Cl x × ℕ, str (f p.1, p.2) = (str p).map f) : LinkedSegments₂ p q → LinkedSegments₂ (f p.1, p.2) (f q.1, q.2) := fun ⟨h1, h2, r, c, h⟩ => by
  have s : ∀ p q : Cl x × ℕ, str (f p.1, p.2) ⊆ str (f q.1, q.2) → str p ⊆ str q := fun p q e a m => by
    rw [hs, hs] at e; exact (Multiset.mem_map_of_injective i).1 (e (Multiset.mem_map_of_mem f m))
  exact ⟨mt (s _ _) h1, mt (s _ _) h2, (f r.1, r.2), hc _ c, fun c => by
    simp only [hs, Multiset.mem_map, h, or_and_right, exists_or]⟩
theorem not_linked_of_abs_centre_sub_lt_one (hp : Cu p.1) (hq : Cu q.1) (e : |nx p.1 - nx q.1| < 1) : ¬ LinkedSegments₂ p q := fun ⟨h1, h2, r, c, h⟩ => by
  have k : ∀ p : Cl x × ℕ, (∀ c ∈ str p, c ∈ str r) → ∃ i : ℕ, p.1 = unramifiedTwistClass r.1 (i - r.2 / 2 + p.2 / 2) := fun p h => by
    obtain ⟨i, -, e⟩ := mem_str.1 (h _ (mem_str.2 ⟨0, by simp, rfl⟩))
    exact ⟨i, by rw [← unramifiedTwistClass_add, e, unramifiedTwistClass_add]; simp [unramifiedTwistClass_zero]⟩
  obtain ⟨i, a⟩ := k p fun c m => (h c).2 (.inl m)
  obtain ⟨j, b⟩ := k q fun c m => (h c).2 (.inr m)
  have s : ∀ {p q : Cl x × ℕ} {i j : ℕ}, p.1 = unramifiedTwistClass r.1 (i - r.2 / 2 + p.2 / 2) → q.1 = unramifiedTwistClass r.1 (j - r.2 / 2 + q.2 / 2) → j ≤ i →
      i + p.2 ≤ j + q.2 → str p ⊆ str q := fun {p q i j} a b l l' c m => by
    obtain ⟨u, hu, rfl⟩ := mem_str.1 m
    exact mem_str.2 ⟨u + i - j, by omega, by
      rw [a, b, unramifiedTwistClass_add, unramifiedTwistClass_add, Nat.cast_sub (by omega)]; congr 1; push_cast; ring⟩
  rw [a, b, nx_twc_eq_add c.pos, nx_twc_eq_add c.pos, abs_lt] at e
  have e1 : 2 * i + p.2 < 2 * j + q.2 + 2 := by exact_mod_cast (show (2 * i + p.2 : ℝ) < 2 * j + q.2 + 2 by linarith)
  have e2 : 2 * j + q.2 < 2 * i + p.2 + 2 := by exact_mod_cast (show (2 * j + q.2 : ℝ) < 2 * i + p.2 + 2 by linarith)
  by_cases u : j ≤ i ∧ i + p.2 ≤ j + q.2
  · exact h1 (s a b u.1 u.2)
  · exact h2 (s b a (by omega) (by omega))
theorem Sm.cu (h : Sm M) : CuspidalMultisegment M := fun p m => (h p m).1
theorem Sm.unl (h : Sm M) : IsUnlinked M := fun p m q m' => by
  obtain ⟨c, t, e, l⟩ := h p m
  obtain ⟨c', t', e', l'⟩ := h q m'
  refine not_linked_of_abs_centre_sub_lt_one c c' ?_
  rw [e.nx c.pos, e'.nx c'.pos]; rw [abs_lt] at *; constructor <;> linarith
theorem exists_segment_family_of_datum {β : SymplecticTransfer.Blocks n} {π} (d : Dat β π (l.map qs)) (h : CuspidalMultisegment (.ofList l)) :
    ∃ Δ, IsSegmentQuotientFamily β π Δ ∧ List.ofFn (fun i => (cl (Δ i).σ, (Δ i).k)) = l := by
  obtain ⟨u, rfl, e⟩ := d.fn
  choose m σ s f using fun i => h (u i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  exact ⟨fun i => ⟨m i, σ i, (u i).2, s i⟩, fun i => IsSegmentClassOf.any (s i) (by rw [e, f]; exact SG_qs_of_cu (f i ▸ ⟨_, _, s i, rfl⟩)),
    by simp only [f]⟩
theorem ir_map_qs_of_unlinked (h : CuspidalMultisegment (.ofList l)) (u : IsUnlinked (.ofList l)) : IsIrreducibleProduct (l.map qs) := fun n β π d => by
  obtain ⟨Δ, q, rfl⟩ := exists_segment_family_of_datum d h
  exact LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 (LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x n β π Δ q fun i j k =>
    u _ (List.mem_ofFn.2 ⟨i, rfl⟩) _ (List.mem_ofFn.2 ⟨j, rfl⟩) (linked_iff_linkedSegments.1 k))
theorem sq_supp (h : CuspidalMultisegment (.ofList l)) (s : ClassSubquotientOfProduct a (l.map qs)) : supp a = (Multiset.ofList l).bind str := by
  rw [s.supp, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe]
  exact congrArg _ (Multiset.map_congr rfl fun p m => supp_qs_eq_str (h p m))
theorem isUnlinkedSegmentProduct_iff_exists_list : IsUnlinkedSegmentProduct a M ↔ CuspidalMultisegment M ∧ IsUnlinked M ∧ ∃ l : List (Cl x × ℕ), Multiset.ofList l = M ∧ ClassSubquotientOfProduct a (l.map qs) := by
  constructor
  · rintro ⟨n, ρ, β, π, Δ, g, rfl, q, u, i, rfl⟩
    refine ⟨Multiset.forall_mem_map_iff.2 fun i _ => ⟨_, _, (Δ i).sc, rfl⟩, Multiset.forall_mem_map_iff.2 fun i _ =>
      Multiset.forall_mem_map_iff.2 fun j _ k => u i j (linked_iff_linkedSegments.2 k), _, (Fin.univ_val_map _).symm, IsQuotientOfProduct₂.sq ⟨n, _, β, π,
      CM.good_iso i g, class_eq_of_iso i, ⟨fun i => Lt.good_fin (q i).2.1, ?_⟩,
      AutomorphicComparison.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) LinearMap.id Function.surjective_id fun _ _ => rfl⟩⟩
    rw [List.map_ofFn]
    exact congrArg _ (funext fun i => (segmentClass_eq_of_isSegment ⟨_, _, _, _, q i, cl_rx' _ _, rfl⟩).symm)
  · rintro ⟨c, u, l, rfl, n, ρ, β, π, g, rfl, d, s⟩
    have ir := ir_map_qs_of_unlinked c u n β π d
    obtain ⟨Δ, q, rfl⟩ := exists_segment_family_of_datum d c
    exact ⟨n, ρ, β, π, Δ, g, rfl, q, fun i j k => u _ (List.mem_ofFn.2 ⟨i, rfl⟩) _ (List.mem_ofFn.2 ⟨j, rfl⟩) (linked_iff_linkedSegments.1 k),
      LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sq_iso (a := parabolicProduct β π) ⟨Red.smooth_induced_rep, ir⟩ g ((Red.sq_iff _).1 s), (Fin.univ_val_map _).symm⟩
theorem IsUnlinkedSegmentProduct.cu (h : IsUnlinkedSegmentProduct a M) : CuspidalMultisegment M := (isUnlinkedSegmentProduct_iff_exists_list.1 h).1
theorem IsUnlinkedSegmentProduct.unl (h : IsUnlinkedSegmentProduct a M) : IsUnlinked M := (isUnlinkedSegmentProduct_iff_exists_list.1 h).2.1
theorem IsUnlinkedSegmentProduct.supp (h : IsUnlinkedSegmentProduct a M) : supp a = M.bind str := let ⟨c, _, _, e, s⟩ := isUnlinkedSegmentProduct_iff_exists_list.1 h; e ▸ sq_supp (e ▸ c) s
theorem sorted (M : Multiset (Cl x × ℕ)) : ∃ l : List (Cl x × ℕ), Multiset.ofList l = M ∧ l.Pairwise fun p q => nx p.1 ≤ nx q.1 := by
  induction M using Quotient.inductionOn with | h l =>
  exact ⟨l.mergeSort fun a b => nx a.1 ≤ nx b.1, Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _),
    (List.pairwise_mergeSort (fun a b c h k => by simp only [decide_eq_true_eq] at *; exact h.trans k)
      (fun a b => by simpa using le_total _ _) l).imp (by simp)⟩
theorem standard_map_segmentClass (c : CuspidalMultisegment (.ofList l)) (s : l.Pairwise fun p q => nx p.1 ≤ nx q.1) : IsStandardList (l.map qs) :=
  ⟨List.forall_mem_map.2 fun p m => ⟨_, _, SG_qs_of_cu (c p m)⟩, List.pairwise_map.2 (s.imp_of_mem fun m m' e => by
    rwa [nx_qs_eq_nx_fst (c _ m), nx_qs_eq_nx_fst (c _ m')])⟩
section
variable (G : GoodPsi x ψ)
include G
theorem gp_of_mem_map_qs (c : CuspidalMultisegment (.ofList l)) : ∀ a ∈ l.map qs, IsGenericClass ψ a := List.forall_mem_map.2 fun p m => gp_qs_of_goodPsi G (c p m)
theorem IsUnlinkedSegmentProduct.gp (h : IsUnlinkedSegmentProduct a M) : IsGenericClass ψ a :=
  let ⟨c, u, _, e, s⟩ := isUnlinkedSegmentProduct_iff_exists_list.1 h; (ir_map_qs_of_unlinked (e ▸ c) (e ▸ u)).gp G (gp_of_mem_map_qs G (e ▸ c)) s
theorem sq_of_supp (w : IsGenericClass ψ a) (c : CuspidalMultisegment (.ofList l)) (e : supp a = (Multiset.ofList l).bind str) : ClassSubquotientOfProduct a (l.map qs) := by
  obtain ⟨φ, u, s⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient G (List.forall_mem_map.2 fun p m => dm_qs_pos (c p m)) (gp_of_mem_map_qs G c)
  rwa [LocalHarmonicAnalysis.LinkedSegments.gu' x ψ _ _ G w u (e.trans (sq_supp c s).symm)]
theorem isUnlinkedSegmentProduct_iff_supp_eq : IsUnlinkedSegmentProduct a M ↔ IsGenericClass ψ a ∧ CuspidalMultisegment M ∧ IsUnlinked M ∧ supp a = M.bind str :=
  ⟨fun h => ⟨h.gp G, h.cu, h.unl, h.supp⟩, fun ⟨w, c, u, e⟩ => by
    induction M using Quotient.inductionOn with | h l => exact isUnlinkedSegmentProduct_iff_exists_list.2 ⟨c, u, l, rfl, sq_of_supp G w c e⟩⟩
theorem exists_isUnlinkedSegmentProduct (h : 0 < dm a) (w : IsGenericClass ψ a) : ∃ M, IsUnlinkedSegmentProduct a M := by
  obtain ⟨n, ρ, n0, g, rfl⟩ := rep h
  obtain ⟨β, π, Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x n ρ ψ n0 g G ((generic_class_iff_generic g).1 w)
  exact ⟨_, n, ρ, β, π, Δ, g, rfl, q, u, i, rfl⟩
end
theorem IsUnlinkedSegmentProduct.el (h : IsUnlinkedSegmentProduct a (.ofList l)) : ClassEmbedsInProduct a (l.map qs) ∧ IsQuotientOfProduct₂ a (l.map qs) :=
  let ⟨_, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x; (ir_map_qs_of_unlinked h.cu h.unl).sq (sq_of_supp G (h.gp G) h.cu h.supp)
theorem IsUnlinkedSegmentProduct.langlands_classification_unique (h : IsUnlinkedSegmentProduct a M) (c : CuspidalMultisegment (.ofList l)) (s : l.Pairwise fun p q => nx p.1 ≤ nx q.1) (e : ClassEmbedsInProduct a (l.map qs)) :
    (Multiset.ofList l) = M := by
  obtain ⟨l', rfl, s'⟩ := sorted M
  have := Multiset.coe_eq_coe.2 (LocalHarmonicAnalysis.GeometricLemma.sd_uniq LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ (standard_map_segmentClass c s) (standard_map_segmentClass h.cu s') e h.el.1)
  rw [← Multiset.map_coe, ← Multiset.map_coe] at this
  have N : Nonempty (Cl x × ℕ) := ⟨(a, 0)⟩
  let dt : Cl x → Cl x × ℕ := fun a => Classical.epsilon fun p => Cu p.1 ∧ qs p = a
  have k : ∀ {M : Multiset _}, CuspidalMultisegment M → (M.map qs).map dt = M := fun {M} c => by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun p m => (Classical.epsilon_spec (p := fun q : Cl x × ℕ => Cu q.1 ∧ qs q = qs p)
      ⟨p, c p m, rfl⟩).elim fun s1 s2 => segmentClass_injective s1 (c p m) s2).trans (Multiset.map_id _)
  rw [← k c, this, k h.cu]
theorem IsUnlinkedSegmentProduct.uniq (h : IsUnlinkedSegmentProduct a M) (h' : IsUnlinkedSegmentProduct a M') : M' = M := by
  obtain ⟨l, rfl, s⟩ := sorted M'
  exact h.langlands_classification_unique h'.cu s h'.el.1
theorem IsUnlinkedSegmentProduct.map {f f' : Cl x → Cl x} (h : IsUnlinkedSegmentProduct a M) (i : Function.LeftInverse f' f) (i' : Function.LeftInverse f f')
    (hc : ∀ c, Cu c → Cu (f c)) (hc' : ∀ c, Cu c → Cu (f' c)) (hs : ∀ p : Cl x × ℕ, str (f p.1, p.2) = (str p).map f)
    (hs' : ∀ p : Cl x × ℕ, str (f' p.1, p.2) = (str p).map f') (G : GoodPsi x ψ) (w : IsGenericClass ψ (f a))
    (e : LocalHarmonicAnalysis.LinkedSegments.supp (f a) = (LocalHarmonicAnalysis.LinkedSegments.supp a).map f) : IsUnlinkedSegmentProduct (f a) (M.map fun p => (f p.1, p.2)) :=
  (isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, Multiset.forall_mem_map_iff.2 fun p m => hc _ (h.cu p m), Multiset.forall_mem_map_iff.2 fun p m =>
    Multiset.forall_mem_map_iff.2 fun q m' k => h.unl p m q m' (by simpa [i _] using k.map i'.injective hc' hs'), by
    rw [e, h.supp, Multiset.map_bind, Multiset.bind_map]; simp only [hs]⟩
theorem IsUnlinkedSegmentProduct.tw (h : IsUnlinkedSegmentProduct a M) (h0 : 0 < dm a) (k : Continuous χ) : IsUnlinkedSegmentProduct (tw χ a) (M.map fun p => (tw χ p.1, p.2)) :=
  let ⟨_, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  h.map (tw_inv χ) (tw_inv' χ) (fun _ c => c.tw k) (fun _ c => c.tw (χ := χ⁻¹) k.inv) (str_tw χ) (str_tw χ⁻¹) G ((h.gp G).tw k)
    (supp_tw k h0)
theorem IsUnlinkedSegmentProduct.isUnlinkedSegmentProduct_dual_class (h : IsUnlinkedSegmentProduct a M) (h0 : 0 < dm a) : IsUnlinkedSegmentProduct (mirrorClass a) (M.map fun p => (mirrorClass p.1, p.2)) :=
  let ⟨_, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  h.map mirrorClass_mirrorClass mirrorClass_mirrorClass (fun _ c => c.dualClass_supercuspidal) (fun _ c => c.dualClass_supercuspidal) str_thc_eq_map_thc str_thc_eq_map_thc G ((h.gp G).dualClass_generic G) (support_classDual h0)
theorem isUnlinkedSegmentProduct_qs_singleton (h : Cu p.1) : IsUnlinkedSegmentProduct (qs p) {p} :=
  let ⟨_, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  (isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨gp_qs_of_goodPsi G h, by simpa [CuspidalMultisegment], by simp [IsUnlinked, LinkedSegments₂], by simp [supp_qs_eq_str h]⟩
theorem genericClassSegments_holds : GenericClassSegments := fun x ψ a G h w => ⟨exists_isUnlinkedSegmentProduct G h w, fun M s => ⟨s.supp, s.cu, fun _ => s.uniq, fun _ => s.tw h⟩,
  fun M s e => (isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, s.cu, s.unl, e⟩, fun b _ w' e => LocalHarmonicAnalysis.LinkedSegments.gu' x ψ _ _ G w' w e⟩
theorem hasCentralExponent_of_discrete : IsSegmentClass a → Ex a (nx a) := by
  rintro ⟨c, k, n, m, Δ, σ, s, rfl, rfl⟩
  obtain ⟨e, i⟩ := LocalHarmonicAnalysis.DescendingProductExponents.essentiallySquareIntegrable_of_isSeg s
  have : Nonempty (Fin n) := ⟨⟨0, LocalHarmonicAnalysis.DescendingProductExponents.seg_pos s⟩⟩
  rw [(LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ i).2, Ex, dm_class_eq_card s.2.1]
  exact ZelevinskyClassification.d_cc s.2.1 (cc_spec s.2.1) i
theorem hasCentralExponent_of_cuspidal (h : Cu c) : Ex c (nx c) := hasCentralExponent_of_discrete ⟨c, 0, by simpa [segmentClass_zero h] using SG_qs_of_cu (p := (c, 0)) h⟩
theorem small_iff_abs_exponent_lt_half : Sm M ↔ ∀ p ∈ M, Cu p.1 ∧ |nx p.1| < 1 / 2 := forall₂_congr fun p _ => and_congr_right fun c =>
  ⟨fun ⟨_, e, l⟩ => e.nx c.pos ▸ l, fun l => ⟨_, hasCentralExponent_of_cuspidal c, l⟩⟩
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Matrix Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂ IsIrreducibleProduct)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf IsSegmentClass IsStandardList unramifiedTwistClass twistClass_cl)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a a' b c c' g φ : Cl x} {χ χ' : Chr x} {S T D D' : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L L' A B : List (Cl x)}
  {P Pd Q : ℂ[X]} {ε : ℂ → ℂ} {M M' : Multiset (Cl x × ℕ)} {p q : Cl x × ℕ} {l l' : List (Cl x × ℕ)} {t : ℝ}
open LocalHarmonicAnalysis.GeometricLemma (unramifiedTwistClass_add unramifiedTwistClass_zero nx_twc_eq_add)
variable (G : GoodPsi x ψ)
include G
theorem isLFactor_lPolynomial {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} (h : 0 < dm (cl ρ)) (h' : 0 < dm (cl ρ'))
    (w : IsGenericClass ψ (cl ρ)) (w' : IsGenericClass ψ (cl ρ')) : LF ρ ρ' ψ (InverseLocalLPolynomial ψ (cl ρ) (cl ρ')) :=
  let ⟨_, _, d⟩ := lp_spec G h h' w w'; (Ld.lFactor_and_dual_lFactor_of_le (d.any (irreducibleGeneric_of_generic_class h w).2.1 (irreducibleGeneric_of_generic_class h' w').2.1)).1
omit G in
theorem exists_langlands_type_induction (s : IsUnlinkedSegmentProduct a M) : ∃ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)), (parabolicProduct β π).Good ∧
    cl (parabolicProduct β π) = a ∧ IsLanglandsType β π ∧ M.map qs = Finset.univ.val.map fun i => cl (π i) := by
  obtain ⟨l, rfl, o⟩ := sorted M
  rw [← Multiset.coe_reverse] at s ⊢
  replace o : l.reverse.Pairwise fun p q => nx q.1 ≤ nx p.1 := List.pairwise_reverse.2 o
  generalize l.reverse = l at s o
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := s.el.1.sq
  have gi : (parabolicProduct β π).Good := ⟨Red.smooth_induced_rep, ir_map_qs_of_unlinked s.cu s.unl n β π d⟩
  refine ⟨n, β, π, gi, class_eq_of_iso (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sq_iso gi g ((Red.sq_iff _).1 e)), ?_, by rw [Multiset.map_coe, ← d.2, Fin.univ_val_map]⟩
  obtain ⟨Δ, q, rfl⟩ := exists_segment_family_of_datum d s.cu
  exact ⟨fun i => nx (cl (Δ i).σ), antitone_iff_forall_lt.2 fun i j l => List.pairwise_ofFn.1 o l,
    fun i => ⟨_, _, _, q i, (ex_cl (Δ i).sc.2.1).1 (hasCentralExponent_of_cuspidal ⟨_, _, (Δ i).sc, rfl⟩)⟩⟩
theorem lPolynomial_eq_prod_segments (h : 0 < dm a) (h' : 0 < dm b) (s : IsUnlinkedSegmentProduct a M) (s' : IsUnlinkedSegmentProduct b M') : InverseLocalLPolynomial ψ a b = LpM ψ (M.map qs) (M'.map qs) := by
  have k : ∀ {M : Multiset (Cl x × ℕ)}, CuspidalMultisegment M → AllClassesGenericPosDim ψ (M.map qs) := fun c =>
    Multiset.forall_mem_map_iff.2 fun p m => ⟨dm_qs_pos (c p m), gp_qs_of_goodPsi G (c p m)⟩
  have k1 := k s.cu
  have k2 := k s'.cu
  obtain ⟨n, β, π, g, rfl, t, e⟩ := exists_langlands_type_induction s
  obtain ⟨m, β', π', g', rfl, t', e'⟩ := exists_langlands_type_induction s'
  rw [e] at k1; rw [e'] at k2
  replace k1 := fun i => Multiset.forall_mem_map_iff.1 k1 i (Finset.mem_univ i)
  replace k2 := fun i => Multiset.forall_mem_map_iff.1 k2 i (Finset.mem_univ i)
  rw [LocalHarmonicAnalysis.j94 x n m β β' π π' ψ _ (fun i j => InverseLocalLPolynomial ψ (cl (π i)) (cl (π' j))) (by simpa [dm_class_eq_card g] using h) (by simpa [dm_class_eq_card g'] using h')
    G t t' (isLFactor_lPolynomial G h h' (s.gp G) (s'.gp G)) fun i j => by
      have := isLFactor_lPolynomial G (ρ := reindexToFin (π i)) (ρ' := reindexToFin (π' j))
      simp only [reindexToFin, cl_rx'] at this; exact this (k1 i).1 (k2 j).1 (k1 i).2 (k2 j).2, e, e']
  simp only [LpM, Multiset.map_map]; rfl
theorem evq_Lp_qs_qs_eq_prod (h : Cu p.1) (h' : Cu q.1) (s) : evq x.v (InverseLocalLPolynomial ψ (qs p) (qs q)) s =
    ∏ i ∈ Finset.range (min p.2 q.2 + 1), evq x.v (InverseLocalLPolynomial ψ p.1 q.1) (s + ((p.2 + q.2 : ℂ) / 2 - i)) := by
  have k : ∀ {c : Cl x}, Cu c → ∃ c₀, Cu c₀ ∧ nx c₀ = 0 ∧ ∃ z, tw (nu x z) c₀ = c := fun {c} h =>
    ⟨unramifiedTwistClass c (-nx c), LocalHarmonicAnalysis.GeometricLemma.cuspidal_unramifiedTwistClass h, by simp [nx_twc_eq_add h.pos], nx c, by simp [tw_re, unramifiedTwistClass_add, unramifiedTwistClass_zero]⟩
  obtain ⟨c, i⟩ := p
  obtain ⟨c', j⟩ := q
  obtain ⟨c, u, e, z, rfl⟩ := k h
  obtain ⟨c', u', e', z', rfl⟩ := k h'
  rw [segmentClass_twist (p := (c, i)) (nu_cont z) u, segmentClass_twist (p := (c', j)) (nu_cont z') u',
    lp_tw G (dm_qs_pos u) (dm_qs_pos u') (gp_qs_of_goodPsi G u) (gp_qs_of_goodPsi G u') (nu_add z z').symm (nu_cont z) (nu_cont z'),
    lp_tw G u.pos u'.pos (u.gp G) (u'.gp G) (nu_add z z').symm (nu_cont z) (nu_cont z')]
  simp only [Ld.evalQPowNeg_shift, add_right_comm _ _ (z + z')]
  have p1 := dm_qs_pos (p := (c, i)) u
  have p2 := dm_qs_pos (p := (c', j)) u'
  have g1 := gp_qs_of_goodPsi G (p := (c, i)) u
  have g2 := gp_qs_of_goodPsi G (p := (c', j)) u'
  obtain ⟨n, m, Δ, σ, a, b, rfl⟩ := SG_qs_of_cu (p := (c, i)) u
  obtain ⟨n', m', Δ', σ', a', b', rfl⟩ := SG_qs_of_cu (p := (c', j)) u'
  rw [← b] at p1 g1 ⊢; rw [← b'] at p2 g2 ⊢
  exact LocalHarmonicAnalysis.j82 x n n' m m' σ σ' i j Δ Δ' ψ _ _ G a a' ((ex_cl a.1.2.1).1 (e ▸ hasCentralExponent_of_cuspidal u)) ((ex_cl a'.1.2.1).1 (e' ▸ hasCentralExponent_of_cuspidal u'))
    (isLFactor_lPolynomial G p1 p2 g1 g2) (isLFactor_lPolynomial G u.pos u'.pos (u.gp G) (u'.gp G)) _
theorem lPolynomial_segment_pair_eq_prod (h : Cu p.1) (h' : Cu q.1) : InverseLocalLPolynomial ψ (qs p) (qs q) =
    ∏ i ∈ Finset.range (min p.2 q.2 + 1), InverseLocalLPolynomial ψ (tw (nu x ((p.2 + q.2 : ℂ) / 2 - i)) p.1) q.1 := polynomial_eq_of_evq_eq (x := x) fun s => by
  rw [evq_Lp_qs_qs_eq_prod G h h', evq, eval_prod]
  exact Finset.prod_congr rfl fun i _ => (evq_Lp_tw_nu_eq_shift G h.pos h'.pos (h.gp G) (h'.gp G) _ _).symm
theorem rootMultiplicity_Lp_qs_qs_eq_sum (h : Cu p.1) (h' : Cu q.1) (s) : (InverseLocalLPolynomial ψ (qs p) (qs q)).rootMultiplicity (residueCardPowNeg x s) =
    ∑ i ∈ Finset.range (min p.2 q.2 + 1), FF {p.1} {q.1} (s + ((p.2 + q.2 : ℂ) / 2 - i)) := by
  rw [lPolynomial_segment_pair_eq_prod G h h']
  refine (rootMultiplicity_multiset_map_prod _ _ (fun i _ => ne0 (lp_one G (h.tw (nu_cont _)).pos h'.pos ((h.tw (nu_cont _)).gp G) (h'.gp G))) _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [rootMultiplicity_lPolynomial_cuspidal G (h.tw (nu_cont _)) h', ← twistDualCount_map_twist_nu, Multiset.map_singleton]
theorem CuspidalMultisegment.gn (c : CuspidalMultisegment M) : AllClassesGenericPosDim ψ (M.map qs) := Multiset.forall_mem_map_iff.2 fun p m => ⟨dm_qs_pos (c p m), gp_qs_of_goodPsi G (c p m)⟩
omit G
theorem segmentPairLFactors_holds : SegmentPairLFactors := fun x ψ a b M M' G h h' _ _ s s' z => by
  rw [lPolynomial_eq_prod_segments G h h' s s', rootMultiplicity_lPolynomialMultiset G (s.cu.gn G) (s'.cu.gn G)]
  simp only [Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun p m => congrArg _ (Multiset.map_congr rfl fun q m' =>
    rootMultiplicity_Lp_qs_qs_eq_sum G (s.cu p m) (s'.cu q m') z))
end AutomorphicTensorProduct
end
end
