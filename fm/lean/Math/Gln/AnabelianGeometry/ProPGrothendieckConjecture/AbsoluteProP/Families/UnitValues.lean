import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.Lifting

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
theorem exists_noncommutative_finite_pGroup (p : ℕ) [Fact p.Prime] : ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P ∧ ∃ x y : P, x * y ≠ y * x := by
  classical
  refine ⟨RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)), inferInstance, inferInstance,
    IsPGroup.of_card (n := p + 1) (by simp [RegularWreathProduct.card, pow_succ]), ⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩, ⟨1, .ofAdd 1⟩, fun e => ?_⟩
  simpa [Pi.mulSingle_apply] using congrFun (congrArg RegularWreathProduct.left e) 1
theorem m1_val {K L : Type} [Field K] [Field L] [Algebra K L] (U : ValuationSubring L) (c : ∀ x, algebraMap K L x ∈ U) (t : L) {g h : K[X]} (o : g * h ≠ 0) (d : (g * h).natDegree ≠ 0)
    (e : U.valuation (aeval t (g * h)) = 1) : U.valuation (aeval t g) = 1 := by
  have := Valuation.IsTrivialOn.of_le_one U.valuation fun x => (U.valuation_le_one_iff _).2 (c x)
  have m : t ∈ U := (U.valuation_le_one_iff t).1 (not_lt.1 fun l => by
    rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t l o] at e
    exact (one_lt_pow₀ l d).ne' e)
  have a : ∀ g : K[X], U.valuation (aeval t g) ≤ 1 := fun g => (U.valuation_le_one_iff _).2 (by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (c _) (pow_mem m i))
  rw [map_mul, map_mul] at e
  exact le_antisymm (a g) (e.ge.trans (mul_le_of_le_one_right' (a h)))
theorem m1_le (p : ℕ) [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (t : Ω) {g h : K[X]} (o : g * h ≠ 0) (d : (g * h).natDegree ≠ 0) : PuncturedLineProPKernel p t (g * h) ≤ PuncturedLineProPKernel p t g :=
  Subgroup.map_mono (sInf_le_sInf fun _ ⟨a, b, c, u⟩ => ⟨a, b, c, fun V v w => u V v fun y =>
    y (m1_val (V.comap (algebraMap K⟮t⟯ Ω)) (fun x => v.2 (algebraMap K Ω x) (isAlgebraic_algebraMap x)) _ o d (not_not.1 w))⟩)
theorem m1_tt (K : Type) [Field K] : Transcendental K (tt K) ∧ Algebra.IsAlgebraic K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap (RatFunc K) (RatFuncAlgebraicClosure₃ K)).injective).2 RatFunc.transcendental_X, ⟨fun x => ?_⟩⟩
  have m : ∀ r : RatFunc K, algebraMap _ (RatFuncAlgebraicClosure₃ K) r ∈ K⟮tt K⟯ := fun r => by
    have := adjoin_map K {(RatFunc.X : RatFunc K)} (IsScalarTower.toAlgHom K (RatFunc K) (RatFuncAlgebraicClosure₃ K))
    rw [RatFunc.adjoin_X, Set.image_singleton] at this
    exact this.le ⟨r, trivial, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc K) x).ringHom_of_comp_eq ((algebraMap (RatFunc K) (RatFuncAlgebraicClosure₃ K)).codRestrict K⟮tt K⟯ m) (RingHom.id _) (RingHom.injective _) rfl
theorem m1_of (pg : NormalClosedSubgroupCover) (fr : PuncturedLineFreeProP) : M1 := by
  classical
  intro p _ K _ _ f a b p2 e f0 ab ra rb
  obtain ⟨tr, al⟩ := m1_tt K
  obtain ⟨nn, cl, C, cv, eC⟩ := pg p K (RatFuncAlgebraicClosure₃ K) (tt K) ∅ p2 e tr al f f0
  have : CharZero K⟮tt K⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosure K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := ⟨inferInstance, al⟩
  have : IsGalois K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := {}
  have : ProPGrothendieck.MeasureValuedCocycles.Pf (Au K) := {}
  have nc : (PuncturedLineProPKernel p (tt K) f).normalCore = PuncturedLineProPKernel p (tt K) f := Subgroup.normalCore_eq_self _
  have k : (mq p f).ker = PuncturedLineProPKernel p (tt K) f := (QuotientGroup.ker_mk' _).trans nc
  have cl' : IsClosed ((PuncturedLineProPKernel p (tt K) f).normalCore : Set (Au K)) := nc.symm ▸ cl
  have jc : Continuous (mq p f) := QuotientGroup.continuous_mk
  have js : Function.Surjective (mq p f) := QuotientGroup.mk'_surjective _
  have t2 : T2Space (GeometricProPGroup p f) := inferInstance
  refine ⟨?_, ⟨C, cv, k.trans eC⟩, jc, js, ?_⟩
  · have := js.compactSpace jc
    obtain ⟨F, _, _, _, φ, -, φk⟩ := ProPGrothendieck.CuspidalExtension.exists_profinite_quotient_ker_eq (mq p f).ker inferInstance (isClosed_eq jc continuous_const)
    obtain ⟨g, fc, hf⟩ := exists_continuous_factor_of_ker_le₃ (mq p f) φ.toMonoidHom jc js φ.continuous φk.ge
    have : TotallyDisconnectedSpace (GeometricProPGroup p f) := ⟨isTotallyDisconnected_of_image fc.continuousOn ((injective_iff_map_eq_one g).2 (js.forall.2 fun s h => φk.le ((hf s).symm.trans h)))
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
    exact {}
  · obtain ⟨h, rfl⟩ : pb {a, b} ∣ f := by
      rw [pb, Finset.prod_pair ab]
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 ab).isUnit).mul_dvd (dvd_iff_isRoot.2 ra) (dvd_iff_isRoot.2 rb)
    obtain ⟨u, H⟩ := fr p K (RatFuncAlgebraicClosure₃ K) (tt K) {a, b} p2 e tr al
    obtain ⟨P, _, _, c, x, y, n⟩ := exists_noncommutative_finite_pGroup p
    obtain ⟨τ, ⟨-, l, t⟩, -⟩ := H P c fun i => if i.1 = a then x else y
    let A := u ⟨a, by simp⟩
    let B := u ⟨b, by simp⟩
    refine ⟨A, A.2, B, B.2, fun q => n ?_⟩
    have : τ ((A * B)⁻¹ * (B * A)) = 1 := l (m1_le p (tt K) f0 (natDegree_pos_iff_degree_pos.2 (degree_pos_of_root f0 ra)).ne' (nc.le (QuotientGroup.eq.1 q)))
    rwa [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, show τ A = x from (congrFun t _).trans (if_pos rfl), show τ B = y from (congrFun t _).trans (if_neg ab.symm)] at this
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
