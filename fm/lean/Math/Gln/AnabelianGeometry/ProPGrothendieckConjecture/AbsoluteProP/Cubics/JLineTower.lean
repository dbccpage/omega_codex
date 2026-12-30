import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.FixedCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.Lifting

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
section
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]
theorem y1_val (V : ValuationSubring Ω) {w : Ω} (o : w ≠ 0) : V.valuation w = 1 ↔ V.valuation ((1 + w) ^ 3 / w ^ 2) ≤ 1 := by
  have n : 0 < V.valuation w := (Valuation.pos_iff _).2 o
  rw [map_div₀, map_pow, map_pow, div_le_one₀ (pow_pos n 2)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, one_pow]
    exact pow_le_one' (V.valuation.map_add_le (map_one _).le h.le) 3
  · rcases lt_trichotomy (V.valuation w) 1 with l | l | l
    · rw [V.valuation.map_one_add_of_lt l, one_pow] at h
      exact absurd (pow_lt_one₀ n.le l two_ne_zero) (not_lt.2 h)
    · exact l
    · rw [V.valuation.map_add_eq_of_lt_right (by rwa [map_one])] at h
      exact absurd (pow_lt_pow_right₀ l (by norm_num : 2 < 3)) (not_lt.2 h)
theorem y1_mem {t u : Ω} (a : t * (t - 1) ≠ 0) (b : u * (u - 1) ≠ 0) (h : (1 + u * (u - 1)) ^ 3 / (u * (u - 1)) ^ 2 = (1 + t * (t - 1)) ^ 3 / (t * (t - 1)) ^ 2) : u ∈ C⟮t⟯ := by
  rw [div_eq_div_iff (pow_ne_zero 2 b) (pow_ne_zero 2 a)] at h
  have e : (u * 1 - t) * ((u * 1 - (1 - t)) * ((u * t - 1) * ((u * (t - 1) - (-1)) * ((u * t - (t - 1)) * (u * (t - 1) - t))))) = 0 := by linear_combination h
  have m := mem_adjoin_simple_self C t
  have m1 := sub_mem m (one_mem _)
  have k : ∀ {c d}, c ≠ 0 → c ∈ C⟮t⟯ → d ∈ C⟮t⟯ → u * c - d = 0 → u ∈ C⟮t⟯ := fun n x y z => by
    rw [eq_div_of_mul_eq n (sub_eq_zero.1 z)]; exact div_mem y x
  obtain ⟨a0, a1⟩ := mul_ne_zero_iff.1 a
  simp only [mul_eq_zero] at e
  rcases e with e | e | e | e | e | e
  · exact k one_ne_zero (one_mem _) m e
  · exact k one_ne_zero (one_mem _) (sub_mem (one_mem _) m) e
  · exact k a0 m (one_mem _) e
  · exact k a1 m1 (neg_mem (one_mem _)) e
  · exact k a0 m m1 e
  · exact k a1 m1 m e
end
variable (k : Type) [Field k]
theorem y1_w : tt k * (tt k - 1) ≠ 0 := mul_ne_zero (fun o => (transcendental_coordinate_and_isAlgebraic k).1 (o ▸ isAlgebraic_zero)) fun o => (transcendental_coordinate_and_isAlgebraic k).1 (sub_eq_zero.1 o ▸ isAlgebraic_one)
theorem y1_j : jj k = (1 + tt k * (tt k - 1)) ^ 3 / (tt k * (tt k - 1)) ^ 2 := congrArg₂ (· / ·) (by ring) (by ring)
theorem y1_le : k⟮jj k⟯ ≤ k⟮tt k⟯ := by
  have m := mem_adjoin_simple_self k (tt k)
  have := mul_mem m (sub_mem m (one_mem _))
  exact adjoin_simple_le_iff.2 (y1_j k ▸ div_mem (pow_mem (add_mem (one_mem _) this) 3) (pow_mem this 2))
theorem y1_alg : Algebra.IsAlgebraic k⟮jj k⟯ (RatFuncAlgebraicClosure₃ k) := by
  have := (transcendental_coordinate_and_isAlgebraic k).2
  refine SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure k⟮tt k⟯ fun x => (adjoin_simple_le_iff (K := (algebraicClosure k⟮jj k⟯ (RatFuncAlgebraicClosure₃ k)).restrictScalars k)).2 (mem_algebraicClosure_iff.2
    ⟨(1 + X * (X - 1)) ^ 3 - .C (AdjoinSimple.gen k (jj k)) * (X * (X - 1)) ^ 2, fun o => by simpa using congrArg (eval 0) o, ?_⟩) x.2
  simp only [map_sub, map_mul, map_pow, map_add, map_one, aeval_X, aeval_C, AdjoinSimple.algebraMap_gen]
  rw [y1_j, div_mul_cancel₀ _ (pow_ne_zero 2 (y1_w k)), sub_self]
variable {k}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem y1_kl (bc : ConstantBaseChange₂) (mi : TowerDeterminedByCusps) {p : ℕ} [Fact p.Prime] [CharZero k] (hp : p ≠ 2) (e : k →+* Qb p) (s : CubicJLineGaloisGroup k) : s '' ProPTowerField p (tt k) (X * (X - 1) : k[X]) = ProPTowerField p (tt k) (X * (X - 1) : k[X]) := by
  obtain ⟨tr, al⟩ := transcendental_coordinate_and_isAlgebraic k
  let C := algebraicClosure k (RatFuncAlgebraicClosure₃ k)
  have : CharZero C := algebraRat.charZero _
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  let _ : Algebra k (Qb p) := e.toAlgebra
  have w := y1_w k
  have w' : s (tt k) * (s (tt k) - 1) ≠ 0 := by simpa only [map_mul, map_sub, map_one] using (map_ne_zero s).2 w
  have h := (congrArg s (y1_j k)).symm.trans ((algEquiv_adjoin_fixes_gen_and_constants s).1.trans (y1_j k))
  simp only [map_mul, map_sub, map_one, map_add, map_pow, map_div₀] at h
  rw [bc p k (RatFuncAlgebraicClosure₃ k) (tt k) ∅ hp ⟨e⟩ tr al C]
  refine mi p C (RatFuncAlgebraicClosure₃ k) (tt k) ∅ hp ⟨(IsAlgClosed.lift : C →ₐ[k] Qb p)⟩ (tr.extendScalars C) (isAlgebraic_adjoin_over_constants k C _) this s.toRingEquiv ((s.restrictScalars k).restrictNormal C).toRingEquiv _ _ _
    (fun c => (AlgEquiv.restrictNormal_commutes (s.restrictScalars k) C c).symm) (le_antisymm (adjoin_simple_le_iff.2 (y1_mem w w' h)) (adjoin_simple_le_iff.2 (y1_mem w' w h.symm))) fun V _ => ?_
  have a : aeval (tt k) ((X * (X - 1) : k[X]).map (algebraMap k C)) = tt k * (tt k - 1) := by simp
  rw [a, y1_val V w, ← h, ← y1_val V w', map_mul, map_sub, map_one]
  rfl
theorem y1_of (pg : NormalClosedSubgroupCover) (bc : ConstantBaseChange₂) (mi : TowerDeterminedByCusps) : Y1 := by
  classical
  intro p _ k _ _ _ S e ι q hp _ _ hS
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hf : pb S = X * (X - 1) := by
    rw [show S = {0, 1} from Finset.coe_injective (by simpa using hS), pb, Finset.prod_pair zero_ne_one]; simp
  have f0 : pb S ≠ 0 := (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
  have kl : ∀ s : CubicJLineGaloisGroup k, s '' ProPTowerField p (tt k) (pb S) = ProPTowerField p (tt k) (pb S) := hf ▸ y1_kl bc mi hp e.toRingHom
  obtain ⟨tr, al⟩ := transcendental_coordinate_and_isAlgebraic k
  have := y1_alg k
  obtain ⟨n, cl, -⟩ := pg p k (RatFuncAlgebraicClosure₃ k) (tt k) ∅ hp ⟨e.toRingHom⟩ tr al _ f0
  have := isGalois_of_isAlgClosed_of_charZero k⟮tt k⟯
  have := isGalois_of_isAlgClosed_of_charZero k⟮jj k⟯
  have : ProPGrothendieck.MeasureValuedCocycles.Pf (CubicJLineGaloisGroup k) := {}
  have nc : (PuncturedLineProPKernel p (tt k) (pb S)).normalCore = PuncturedLineProPKernel p (tt k) (pb S) := Subgroup.normalCore_eq_self _
  have cl' : IsClosed ((PuncturedLineProPKernel p (tt k) (pb S)).normalCore : Set (Au k)) := nc.symm ▸ cl
  obtain ⟨E, _, _, _, φ, φs, φk⟩ := ProPGrothendieck.CuspidalExtension.exists_profinite_quotient_ker_eq (fixingSubgroup (CubicJLineGaloisGroup k) (ProPTowerField p (tt k) (pb S))) ⟨fun a m s => (_root_.mem_fixingSubgroup_iff _).2 fun z o =>
    (congrArg s ((_root_.mem_fixingSubgroup_iff _).1 m _ ((kl s⁻¹).le ⟨z, o, rfl⟩))).trans (s.apply_symm_apply z)⟩ (by
      convert isClosed_biInter fun z (_ : z ∈ ProPTowerField p (tt k) (pb S)) => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := k⟮jj k⟯) z)
      exact Set.ext fun s => (_root_.mem_fixingSubgroup_iff _).trans (by rw [Set.mem_iInter₂]; rfl))
  choose r₀ hr using fun u : Au k => exists_algEquiv_adjoin_eq_ringEquiv (K := k) (t := jj k) u.toRingEquiv (algEquiv_adjoin_fixes_gen_and_constants u).2 (u.commutes ⟨_, y1_le k (mem_adjoin_simple_self k _)⟩)
  let r : Au k →* CubicJLineGaloisGroup k := MonoidHom.mk' r₀ fun u v => AlgEquiv.ext fun z => by simp [hr]
  replace hr : ∀ u z, r u z = u z := hr
  have rc : Continuous r := continuous_of_continuousAt_one r fun U m => by
    rw [map_one] at m
    exact (mem_nhds_one_galois_iff_exists_finset _).2 (((mem_nhds_one_galois_iff_exists_finset U).1 m).imp fun S h s o => h _ fun x y => (hr s x).trans (o x y))
  have kk : (mq p (pb S)).ker = (φ.toMonoidHom.comp r).ker := Subgroup.ext fun u => by
    rw [QuotientGroup.ker_mk', nc, ← MonoidHom.comap_ker, show φ.toMonoidHom.ker = _ from φk, Subgroup.mem_comap, ← show _ = PuncturedLineProPKernel p (tt k) (pb S) from InfiniteGalois.fixingSubgroup_fixedField ⟨_, cl⟩,
      IntermediateField.mem_fixingSubgroup_iff, _root_.mem_fixingSubgroup_iff]
    simp only [← hr u, mem_fixedField_iff]
    rfl
  have js : Function.Surjective (mq p (pb S)) := QuotientGroup.mk'_surjective _
  obtain ⟨m, mc, hm⟩ := exists_continuous_factor_of_ker_le₃ (mq p (pb S)) (φ.toMonoidHom.comp r) QuotientGroup.continuous_mk js (φ.continuous.comp rc) kk.le
  exact ⟨E, _, _, {}, φ.toMonoidHom, m, φ.continuous, φs, mc, (injective_iff_map_eq_one m).2 (js.forall.2 fun s h => kk.ge ((hm s).symm.trans h)),
    fun u b h => by rw [hm, show b = r u from AlgEquiv.ext fun z => (h z).trans (hr u z).symm]; rfl, φk⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
