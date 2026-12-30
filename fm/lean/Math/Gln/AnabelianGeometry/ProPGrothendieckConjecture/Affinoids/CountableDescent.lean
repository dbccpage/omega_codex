import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Affinoids.ReductionSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.CharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Specialisation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusAutomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.EulerProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.ClassNumber
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ReducedBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
noncomputable section
namespace ProPGrothendieck.AffinoidCountableDescent
open Function AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion Polynomial Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar (Fn DivisorDivisibleBy)
section
variable (l : ℕ) [hl : Fact l.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
theorem r0_a (h : Nonempty (k →+* PadicAlgCl l)) : ∃ f : Fin (gen k M + gen k M) → M, Ind l f ∧ ∀ j, DivisorDivisibleBy k l (f j) := by
  let Ω := AlgebraicClosure M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π, hπ⟩, -⟩ := CurveSurfaceGroup.curveGroupExists_holds l k M Ω ∅
  obtain ⟨α, β, c, -, w⟩ := pk l k M Ω E π ∅ h hπ
  choose t ht using fun j : Fin (gen k M) ⊕ Fin (gen k M) => (w (Multiplicative (ZMod l)) (.of_card (n := 1) (by simp)) (fun i => ofAdd (Pi.single (M := fun _ => ZMod l) j 1 (.inl i)))
    (fun i => ofAdd (Pi.single (M := fun _ => ZMod l) j 1 (.inr i))) (fun _ => 1) (by simp [CuspedSurfaceGroupWeights.rel])).exists
  choose x hx using fun j => hπ.2.1 (Sum.elim α β j)
  let χ j := (t (finSumFinEquiv.symm j)).comp π
  have v i j : (χ i (x j)).toAdd = Pi.single (M := fun _ => ZMod l) (finSumFinEquiv.symm i) 1 j := by
    rw [MonoidHom.comp_apply, hx]; cases j; exacts [congrArg toAdd ((ht _).2.1 _), congrArg toAdd ((ht _).2.2.1 _)]
  have : NeZero (l : k) := ⟨Nat.cast_ne_zero.2 hl.1.ne_zero⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (cyclotomic l k) (degree_cyclotomic_pos l _ hl.1.pos).ne'
  have hζ := (isRoot_cyclotomic_iff.1 hz).map_of_injective (algebraMap k M).injective
  have hζ' := hζ.map_of_injective (algebraMap M Ω).injective
  choose r r0 hr using fun j => exists_character_eigenvector (χ j) (((ht _).1.comp_continuous hπ.1) {1}) hζ
  choose f hf using fun j => (InfiniteGalois.mem_range_algebraMap_iff_fixed (r j ^ l)).2 fun γ => by
    rw [map_pow, hr j γ, mul_pow, ← pow_mul, mul_comm _ l, pow_mul, hζ'.pow_eq_one, one_pow, one_mul]
  refine ⟨f, pthPower_independent_of_eigenvectors χ (Fintype.linearIndependent_iff.2 fun a e i => ?_) hζ r r0 hr f hf, fun j V => dvd_ord_of_character_unramified (χ j) V (fun O o δ d => ?_) hζ' (r0 j) (hr j) (hf j)⟩
  · simpa [v, Pi.single_apply] using congrFun e (x (finSumFinEquiv.symm i))
  · exact (congrArg (t _) ((hπ.2.2 δ).2 fun N _ _ _ q => q V O δ (by simp) ⟨o, d⟩)).trans (map_one _)
omit hl in
theorem r0_d : ∃ (k₀ : Type) (_ : Field k₀) (_ : CharZero k₀) (_ : IsAlgClosed k₀) (_ : Algebra k₀ k) (Y : Fn k₀) (ι : Y.F →+* M), Countable k₀ ∧ IsConstExt k₀ k ι := by
  have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let pb := Field.powerBasisOfFiniteOfSeparable (RatFunc k) M
  let P := minpoly (RatFunc k) pb.gen
  let K := IntermediateField.adjoin ℚ (⋃ i, Set.range (P.coeff i).num.coeff ∪ Set.range (P.coeff i).denom.coeff)
  let k₀ := algebraicClosure K k
  have : Module.IsTorsionFree K k₀ := .of_smul_eq_zero fun r m h => by rw [Algebra.smul_def, mul_eq_zero, map_eq_zero] at h; exact h
  have : IsAlgClosed k₀ := IsAlgClosure.isAlgClosed K
  have ce (q : k₀[X]) : constExt k₀ k (algebraMap _ _ q) = algebraMap _ _ (q.map (algebraMap k₀ k)) := by
    simpa using! RatFunc.map_apply_div (mapRingHom (algebraMap k₀ k)) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ (algebraMap k₀ k).injective)) q 1
  have c : Countable k₀ := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max K k₀).trans (max_le ((IntermediateField.cardinalMk_adjoin_le ..).trans
    (max_le (max_le Cardinal.mk_le_aleph0 (Set.countable_iUnion fun i => (Set.countable_range _).union (Set.countable_range _)).le_aleph0) le_rfl)) le_rfl))
  have up (q : k[X]) (o : ∀ n, q.coeff n ∈ K) : ∃ q₀ : k₀[X], constExt k₀ k (algebraMap _ _ q₀) = algebraMap _ _ q := by
    obtain ⟨q₀, rfl⟩ := (mem_lifts (f := algebraMap k₀ k) q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, k₀.algebraMap_mem ⟨_, o n⟩⟩, rfl⟩)
    exact ⟨q₀, ce _⟩
  have m : P.Monic := minpoly.monic pb.isIntegral_gen
  obtain ⟨Q, e, d, mq⟩ := lifts_and_natDegree_eq_and_monic (f := constExt k₀ k) ((lifts_iff_coeff_lifts P).2 fun i => by
    obtain ⟨a, ha⟩ := up (P.coeff i).num fun n => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨i, .inl ⟨n, rfl⟩⟩)
    obtain ⟨b, hb⟩ := up (P.coeff i).denom fun n => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨i, .inr ⟨n, rfl⟩⟩)
    exact ⟨algebraMap _ _ a / algebraMap _ _ b, by rw [map_div₀, ha, hb, RatFunc.num_div_denom]⟩) m
  have : Fact (Irreducible Q) := ⟨mq.irreducible_of_irreducible_map _ _ (by rw [e]; exact minpoly.irreducible pb.isIntegral_gen)⟩
  have := (AdjoinRoot.powerBasis mq.ne_zero).finite
  let ι := AdjoinRoot.lift ((algebraMap (RatFunc k) M).comp (constExt k₀ k)) pb.gen (by rw [← eval₂_map, e]; exact minpoly.aeval ..)
  have b g : ι (algebraMap _ _ g) = algebraMap (RatFunc k) M (constExt k₀ k g) := AdjoinRoot.lift_of _
  refine ⟨k₀, _, inferInstance, inferInstance, _, ⟨AdjoinRoot Q⟩, ι, c, b, fun a => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply k₀ (RatFunc k₀), b, IsScalarTower.algebraMap_apply k (RatFunc k), IsScalarTower.algebraMap_apply k₀ k₀[X], IsScalarTower.algebraMap_apply k k[X]]
    exact congrArg _ ((ce _).trans (congrArg _ (map_C _)))
  · rw [pb.finrank, (AdjoinRoot.powerBasis mq.ne_zero).finrank, AdjoinRoot.powerBasis_dim, d, pb.natDegree_minpoly]
theorem r0_b : ∃ f : Fin (gen k M + gen k M) → M, Ind l f ∧ ∀ j, DivisorDivisibleBy k l (f j) := by
  obtain ⟨k₀, _, _, _, _, Y, ι, _, hι⟩ := r0_d (k := k) M
  obtain ⟨φ, -⟩ := emb_card ℚ k₀ (PadicAlgCl l) Cardinal.mk_le_aleph0 (Cardinal.aleph0_lt_continuum.trans_le ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[l]).trans
    (Cardinal.mk_le_of_injective (algebraMap ℚ_[l] _).injective))) (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _))
  obtain ⟨f, ⟨f0, f1⟩, f2⟩ := r0_a l Y.F ⟨φ⟩
  obtain ⟨e, ex⟩ := ext (k := k₀) (F := Y.F) k M ι hι
  rw [e]
  refine ⟨ι ∘ f, ⟨fun i => (map_ne_zero ι).2 (f0 i), fun a ⟨g, q⟩ => f1 a ?_⟩, fun j V => (em (∃ W, Over ι V W)).elim (fun ⟨W, o⟩ => pt_ord hι o (f j) ▸ f2 j W)
    fun o => by push Not at o; exact ex_ord_not hι o (f0 j) ▸ dvd_zero _⟩
  simp only [Function.comp, ← map_pow, ← map_prod] at q
  generalize hu : ∏ i, f i ^ a i = u at q
  have u0 : u ≠ 0 := hu ▸ Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (f0 i)
  have g0 : g ≠ 0 := fun z => (map_ne_zero ι).2 u0 (by rw [q, z, zero_pow hl.1.ne_zero])
  have l0 : (l : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hl.1.ne_zero
  let D : Dv k₀ Y.F := (dv k₀ u).mapRange (fun n => -(n / l)) (by simp)
  have og W : ord (pt_up hι W) g = -D W ∧ ord W u = l * -D W := by
    have := pt_ord hι (pt_up_over hι W) u
    rw [q, ord_pow] at this
    simp [D, principal_divisor_apply_eq_ord, ← this, Int.mul_ediv_cancel_left _ l0]
  have mg : g ∈ LL (ex_up hι D) := .inr fun V => (em (∃ W : Place k₀ Y.F, Over ι V W)).elim (fun ⟨W, o⟩ => by rw [pt_up_eq hι o, ex_up_apply_up, (og W).1]) fun o => by
    push Not at o
    have := ex_ord_not hι o u0
    rw [q, ord_pow] at this
    rw [ex_up_apply_not hι _ o, (mul_eq_zero.1 this).resolve_left l0, neg_zero]
  have sp := (ex D _ (fun V W o => by rw [pt_up_eq hι o, ex_up_apply_up]) fun V o => ex_up_apply_not hι _ o).2.2.2.1
  obtain ⟨y, y1, y0⟩ : ∃ y ∈ LL D, y ≠ 0 := by
    by_contra! n
    exact g0 ((Submodule.span_eq_bot (R := k).2 (by rintro _ ⟨y, m, rfl⟩; rw [n y m, map_zero])).le (sp.ge mg))
  obtain ⟨c, hc⟩ := const_of_regular (k := k₀) (f := y ^ l / u) fun W => by
    rw [ord_div W (pow_ne_zero _ y0) u0, ord_pow, (og W).2]
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (y1.resolve_left y0 W) (Nat.cast_nonneg _))
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hl.1.pos
  have := div_ne_zero (pow_ne_zero l y0) u0
  exact ⟨y / algebraMap _ _ b, by rw [div_pow, ← map_pow, ← hc]; field_simp⟩
end
theorem r0_holds : R0 := by
  intro k _ _ X g l m c hg hl _
  have := Fact.mk hl
  have : CharP k 0 := ringChar.of_eq c
  have := CharP.charP_to_charZero k
  obtain rfl := C.isGenus_unique hg isRiemannGenus_genus
  refine ⟨fun ⟨f, a, b⟩ => by exact_mod_cast pc l k X.F sp (pf fr (pRankBoundOfDivisorCount_of_newtonEulerProduct zn zc)) (nb k X.F) (lo k l X.F) m f a b, fun o => ?_⟩
  obtain ⟨f, ⟨f0, f1⟩, f2⟩ := r0_b l (k := k) X.F
  have le : m ≤ gen k X.F + gen k X.F := by omega
  refine ⟨f ∘ Fin.castLE le, ⟨fun i => f0 _, fun a ⟨y, e⟩ j => ?_⟩, fun j => f2 _⟩
  have := f1 (extend (Fin.castLE le) a 0) ⟨y, e ▸ (Fintype.prod_of_injective _ (Fin.castLE_injective le) _ _ (fun i n => by rw [extend_apply' _ _ _ n]; simp) fun i => by
    rw [(Fin.castLE_injective le).extend_apply]; rfl).symm⟩ (Fin.castLE le j)
  rwa [(Fin.castLE_injective le).extend_apply] at this
end ProPGrothendieck.AffinoidCountableDescent
