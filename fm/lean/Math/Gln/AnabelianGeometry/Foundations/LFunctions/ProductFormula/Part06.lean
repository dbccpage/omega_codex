import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.CongruenceComparison
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Part05
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductFormulaPart06
open HE HR KroneckerEigenvalues ProductFormulaPart04 ProductFormulaPart05 CongruenceComparison BrauerInductionTensorProduct EulerProducts₂ RankOneTwistsMain FunctionFieldLFunctionRoots
variable {l p d d' : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {S Rr : ValuationSubringSet K}
theorem p4 : ProductFormulaTwistImplication := by
  intro _ h2 hW hA _ h3 hR rw rt rs co l _ ka K _ _ _ C _ S j₀ sq ok hl hq
  have hB := bs ok hl
  obtain ⟨m₀, hm⟩ := hR l ka K C S j₀ sq ok hl hq
  refine ⟨m₀, fun Rr d σ fR dj nR hσ => ?_⟩
  obtain ⟨a, ta, hm⟩ := hm Rr fR dj nR
  have := lj (l := l)
  have nil : ∀ j, IsNilpotent (l : IntegersModPrimePower l j) := fun j => ⟨j + 1, by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩
  have fO : IsFractionRing (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l) := by
    have : Algebra.IsAlgebraic ℤ_[l] (PadicAlgClosure₃ l) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ_[l])).2 inferInstance
    exact integralClosure.isFractionRing_of_algebraic fun x h => FaithfulSMul.algebraMap_injective ℤ_[l] ℚ_[l] (by
      rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l]] at h; simpa using h)
  have hs := isOpenKernelRepresentation_mod_primePower (H := ⊤) isOpen_univ hσ
  choose b hb using fun j => rs l C.p ka K hB (IntegersModPrimePower l j) (.inl (nil j)) Rr a d _ ta (hs j)
  replace hb := fun j J c₀ D z f => hb j S J c₀ D z (rw l C.p ka K hB _ (.inl (nil j)) _ _ _ _ _ _ z ta (co l C.p ka K hB _ (.inl (nil j)) _ _ _ _ _ _ (nil j) z ta
    (rt l C.p ka K hB _ _ _ _ _ _ z ta (rw l C.p ka K hB _ (.inr fO) _ _ _ _ _ _ z ta f))))
  suffices e : ∀ j (x : P ka K), x.1 ∈ Rr → b j x.1 = b 0 x.1 by
    refine ⟨b 0, fun N m h ch D hD => ?_⟩
    obtain ⟨c₀, D', a1, a2, z, f⟩ := hm N m h ch D hD
    refine ⟨c₀, D', a1, a2, z, fun j d' W h => ?_⟩
    rw [reduction_scalar_twist]
    convert hb j _ _ _ z f d' W h using 3 with s
    refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    have := ok.2.2.1
    obtain ⟨x, hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) h.1
    rw [← hx, e j x (hx ▸ h.2)]
  intro j x hx
  by_contra ne
  obtain ⟨T, hT⟩ : ∃ T : Finset (P ka K), ∀ x, x ∈ T ↔ x.1 ∈ Rr := ⟨(fR.preimage Subtype.val_injective.injOn).toFinset, fun x => Set.Finite.mem_toFinset _⟩
  obtain ⟨M, hM⟩ : ∃ T : Finset (P ka K), ∀ x, x ∈ T ↔ x.1 ∈ S := ⟨(ok.2.2.2.2.1.preimage Subtype.val_injective.injOn).toFinset, fun x => Set.Finite.mem_toFinset _⟩
  have sb : (∑ v ∈ T, Finsupp.single v (b j v.1 - b 0 v.1)).support ⊆ T := fun y hy => by_contra fun e => Finsupp.mem_support_iff.1 hy (by rw [CongruenceComparison.sa, if_neg e])
  obtain ⟨et, i, e1, e2, e3, e4⟩ := (hW l C.p ka K hB M).2 ((sne ok _ x.2.2).imp fun v hv => (hM v).2 hv) _
    (fun e => ne (sub_eq_zero.1 (((CongruenceComparison.sa T _ x).trans (if_pos ((hT x).2 hx))).symm.trans (DFunLike.congr_fun e x))))
    (Finset.disjoint_left.2 fun y hy h => dj.notMem_of_mem_left ((hT y).1 (sb hy)) ((hM y).1 h))
  replace e3 : ∀ g ∈ InertiaOff₂ S, et g = 1 := fun g hg => e3 g (inertiaOff_antitone (by rintro _ ⟨y, hy, rfl⟩; exact (hM y).1 hy) hg)
  rw [Finset.prod_subset sb fun y _ h => by rw [Finsupp.notMem_support_iff.1 h, zpow_zero], Finset.prod_congr rfl fun y hy => by rw [CongruenceComparison.sa, if_pos hy]] at e4
  let N : OpenNormalSubgroup (GK K) := ⟨⟨et.ker, e1⟩, inferInstance⟩
  obtain ⟨m, h, ch, D, hD, -⟩ := hA l ka K C S j₀ sq ok hl hq ∅ (m₀ N) (by simp)
  obtain ⟨c₀, D', -, a2, z, f⟩ := hm N m h ch D hD
  have it : ∀ u : (PadicAlgClosure₃ l)ˣ, u ^ C.p ^ i = 1 → (u : PadicAlgClosure₃ l) ∈ PadicAlgClosureIntegers₅ l := fun u hu => IsIntegral.of_pow (pow_pos hB.1.pos i) (by
    rw [← Units.val_pow_eq_pow_val, hu]; exact isIntegral_one)
  let μ : GK K → PadicAlgClosureIntegers₅ l := fun g => ⟨et g, it _ (e2 g)⟩
  have m1 : IsMultiplicativeOn₄ ⊤ (o1 μ) := isMultiplicativeOn_rankOne_iff.2 ⟨Subtype.ext (by simp [μ]), fun g _ h _ => Subtype.ext (by simp [μ])⟩
  have m2 : ∀ g, et g = 1 → o1 μ g = 1 := fun g h => o1_one.2 (Subtype.ext (by simp [μ, h]))
  have w : ∀ j, IsOpenKernelRepresentation ⊤ (InertiaOff₂ S ∪ WildInertiaOver C.p S ∩ N) (rd (IntegersModPrimePower l j) (o1 μ)) := fun j => TwistingFormula.isOpenKernelRepresentation_of_trivial_on (N := et.ker) ⟨hmm _ m1, fun g hg => by simp [rd, m2 g hg]⟩ le_top e1
    fun g _ h => h.elim (e3 g) fun h => h.2
  have v := fun j => divisorCondition (W := rd (PadicAlgClosure₃ l) (o1 μ)) hB (hmm _ m1) (fun g hg => by rw [rd, m2 g (e3 g hg), Matrix.map_one _ (map_zero _) (map_one _)]) z.fin.2.2.2.2.2 a2 hT dj d (b j) _ rfl
  have zp : (∏ x ∈ T, et (frX x) ^ (b j x.1 - b 0 x.1)) ^ C.p ^ i = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun y _ => by rw [← map_zpow, e2]
  have k1 := cmp (S := Rr ∪ S) (f := sc c₀ σ) (j := j) h2 hB (hm_sc_algebraMap z.wi.2.2.1.1 (hmi hσ.1)) m1 (fun g h => ⟨by
    simp [sc, ProductFormulaPart05.m1 (hσ.2.2.2 g trivial (inertiaOff_antitone Set.subset_union_left h)), o1_one.1 (z.wi.2.2.1.2.2 g trivial (inertiaOff_antitone Set.subset_union_right h))],
    m2 g (e3 g (inertiaOff_antitone Set.subset_union_right h))⟩) (v j).1 (v 0).1 (by rw [reduction_scalar_twist]; exact hb j _ _ _ z f _ _ (w j)) (by rw [reduction_scalar_twist]; exact hb 0 _ _ _ z f _ _ (w 0)) ⟨_, it _ zp⟩ (by
    rw [(v 0).2, (v j).2, mul_assoc]
    simp only [Units.coe_prod, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun y _ => ?_)
    have : (rd (PadicAlgClosure₃ l) (o1 μ) (frX y)⁻¹).det = (et (frX y)⁻¹ : PadicAlgClosure₃ l) := Matrix.det_fin_one _
    rw [this, ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, map_inv]
    congr 1; group)
  have := TopologicallyUnipotent.geom _ k1 (C.p ^ i) fun h =>
    hl ((Nat.prime_dvd_prime_iff_eq Fact.out hB.1).1 ((Fact.out : l.Prime).dvd_of_dvd_pow h))
  rw [geom_sum_eq (fun e => e4 (Units.ext e)), ← Units.val_pow_eq_pow_val, zp] at this
  simp at this
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductFormulaPart06
