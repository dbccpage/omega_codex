import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreenessAtPrimes
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Operations
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.CentreSelmerCondition
open ArtinSoluble Gal RankInduction₂ Filter Topology MC.GreenLemmaOverField
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆 𝕀 cpt)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {B : Bases O A} (σ : Site k u) (P : Pt S N B)

open L.Loc in
theorem exists_inertia [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯 : Companions₂.Torus K} {t m} (γ : Companions₂.Path 𝒯 t C m) (np : ∃ x y, m x ≠ m y) :
    ∃ w : L.Blk.weil K, L.Blk.deg w.1 = 0 ∧ MC.fixingCyclotomicCharacter (weilToGalois w) = 1 ∧ (γ.χ (𝒯.π (weilToGalois w)) : C) ≠ 1 := by
  contrapose! np
  suffices e : algHom (fun x => Module.finrank ℚ_[p] K * m x) = algHom fun _ => ∑ x, m x by
    have := congrFun ((isAlg_algHom _).2.symm.trans ((congrArg L.Loc.integerWeights e).trans (isAlg_algHom _).2))
    exact fun x y => mul_left_cancel₀ (Nat.cast_ne_zero.2 Module.finrank_pos.ne') ((this x).trans (this y).symm)
  ext z
  have n := (z.isUnit.map (Algebra.norm ℚ_[p])).ne_zero
  obtain ⟨w, e⟩ := L.Blk.recip_surjective (.mk0 _ (div_ne_zero (pow_ne_zero (Module.finrank ℚ_[p] K) z.ne_zero) ((map_ne_zero (algebraMap _ K)).2 n)))
  have a := (L.Blk.algNorm_recip w).symm
  rw [e, Units.val_mk0, div_eq_mul_inv, map_mul, Algebra.norm_inv, map_pow, Algebra.norm_algebraMap, mul_inv_cancel₀ (pow_ne_zero _ n)] at a
  have d : L.Blk.deg w.1 = 0 := by
    have := congrArg norm a
    rwa [norm_mul, ← PadicInt.norm_def, PadicInt.norm_units, one_mul, norm_one, norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne] at this
  have b := np w d (show L.Blk.cyc w.1 = 1 from Units.ext (PadicInt.ext (by simpa [d] using a)))
  rw [← 𝒯.π_recip] at b
  replace b := (map_eq_one_iff _ (RingHom.injective _)).1 ((γ.centre (recip w) (by
    have h := L.Blk.norm_recip w
    rwa [d, neg_zero, zpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne'] at h)).symm.trans b)
  simp only [L.Blk.mono, e, Units.val_mk0, map_div₀, map_pow, AlgHom.commutes, Algebra.norm_eq_prod_embeddings ℚ_[p] (PadicAlgCl p), div_zpow, Finset.prod_div_distrib] at b
  have : ∏ x : Emb p K, x z ^ (Module.finrank ℚ_[p] K * m x) = ∏ x : Emb p K, x z ^ ∑ x, m x := by
    simp only [zpow_mul, zpow_natCast, eq_of_div_eq_one b, ← Finset.prod_zpow]
    refine Finset.prod_comm.trans (Finset.prod_congr rfl fun x _ => ?_)
    induction (Finset.univ : Finset (Emb p K)) using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ h => rw [Finset.prod_cons, Finset.sum_cons, h, zpow_add₀ (z.isUnit.map x).ne_zero]
  have := congrArg (algebraMap _ ℂ_[p]) this
  simp only [algHom_apply, map_prod, map_zpow₀] at this ⊢
  exact this

theorem isPlain_centrePoint : IsPlainSolution 0 D.F N.Λ S ((uP O D Empty _).map P.z) := have := N.local P.z; (LocalAtP.Std.plainSolutionIdeal_le ⟨isAssociativeExponents_zero, .inr rfl⟩ P.z).1 (le_sup_left.trans P.flag)

theorem eqn {r} (h : (Bases.zCond D 0 (2 * D.b) 0).Eqn O (uP O D Empty _).toLoc r) : P.z r = 0 := P.flag (Ideal.mem_sup_right (Ideal.subset_span h))

theorem mat_eq (g) : ((uP O D Empty _).map P.a).mat g =
    toMat (blockParameter₂ 0 _ ((uP O D Empty _).map P.z).t) ((((uP O D Empty _).map P.z).r g).submatrix (RankInduction₂.sh 0) (RankInduction₂.sh 0)) := by
  have e := NearRatio.map_subSolutionHom (O := O) (D := D) (c := 0) (k := 2 * D.b) (n := 2 * D.b + 2 * D.b + 1) (by omega)
  exact congrArg₂ (fun t y => toMat t y) ((congrArg (fun Q => (Q.map P.z).t) e).trans (Summands₂.map_blockParameter P.z.toRingHom _))
    ((congrArg (fun Q => ((Q.map P.z).x g).y) e).trans (Matrix.ext fun i j => congrArg (fun x : El _ N.Λ => x.y (RankInduction₂.sh 0 i) (RankInduction₂.sh 0 j)) ((isPlain_centrePoint P).x g)))

theorem sh_val {n} (i : Fin (n + 1)) : (RankInduction₂.sh 0 i : Fin (n + n + 1 + 1)).1 = i := (Nat.mod_eq_of_lt (by omega)).trans (zero_add _)

def mat (g : D.K.G) : Mat (2 * D.b) C := (((uP O D Empty _).map P.a).mat g).map (algebraMap N.Λ C)

theorem span_of {X Y V W : Type} [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] {f : X → V} {g : Y → W} (h : Submodule.span C (Set.range f) = ⊤)
    (l : V →ₗ[C] W) (s : Function.Surjective l) (e : ∀ x, ∃ y, g y = l (f x)) : Submodule.span C (Set.range g) = ⊤ := by
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 s, ← Submodule.map_top, ← h, Submodule.map_span, ← Set.range_comp]
  exact Submodule.span_mono (Set.range_subset_iff.2 e)

variable (k) in
theorem span_rep : Submodule.span C (Set.range (k.rep (mat P))) = ⊤ := by
  obtain ⟨w, n, e⟩ : ∃ w : _ → _ → C, (∀ i j, w i j ≠ 0) ∧ ∀ g i j, mat P g i j = w i j * P.z ((uP O D Empty _).r g (RankInduction₂.sh 0 i) (RankInduction₂.sh 0 j)) := by
    refine ⟨fun i j => (wt (blockParameter₂ 0 _ ((uP O D Empty _).map P.z).t) i j).1, fun i j => ZeroMemClass.coe_eq_zero.not.2 (Finset.prod_ne_zero_iff.2 fun l _ => ?_),
      fun g i j => by rw [mat, mat_eq]; rfl⟩
    rw [blockParameter₂, dif_pos (by omega)]
    split_ifs
    exacts [P.t _ (show 0 + l.1 ≠ _ by omega), one_ne_zero]
  have : Submodule.span C (Set.range (mat P)) = ⊤ := span_of (TwistedMatrixFreeness.spans_field (RingHom.ker_isPrime _) P.spans ((algebraMap N.Λ C).comp P.z.toRingHom) fun _ e => Subtype.ext e)
    ⟨⟨fun y => .of fun i j => w i j * y (RankInduction₂.sh 0 i) (RankInduction₂.sh 0 j), fun _ _ => Matrix.ext fun _ _ => mul_add ..⟩, fun _ _ => Matrix.ext fun _ _ => mul_left_comm ..⟩
    (fun y => ⟨.of fun i j => y (.ofNat _ i) (.ofNat _ j) / w (.ofNat _ i) (.ofNat _ j), by ext; simp [sh_val, mul_div_cancel₀, n]⟩)
    fun g => ⟨⟨g, D.Γ_le_K g.2⟩, Matrix.ext (e _)⟩
  unfold Kind.rep; split_ifs
  exacts [span_of this (Matrix.transposeLinearEquiv _ _ C C).toLinearMap (LinearEquiv.surjective _) fun g => ⟨g⁻¹, by rw [inv_inv]; rfl⟩, this]

theorem charpoly_eq (s : Dec u.1.1) (m : s.1.1 ∈ u.1.1.place.I) (e : D.K.ε s.1 = 1) (γ) : (mat P (γ⁻¹ * (s.1 * γ))).charpoly = (.X - 1) ^ (2 * D.b + 1) := by
  have := N.local P.z
  obtain ⟨Q, h, eq, ⟨z, un⟩, tri, dg⟩ : ∃ Q : Pl D Empty (2 * D.b) N.Λ, IsPlainSolution 0 D.F N.Λ S Q ∧ (∀ g, ((uP O D Empty _).map P.a).mat g = toMat Q.t (Q.r g)) ∧
      (∃ z, triangularAlgebraMul Q.t (Q.j u).y z = 1) ∧ (∀ i j, Out (up u.1.1) i j → (Q.c u s).y i j = 0) ∧ ∀ i, (Q.c u s).y i i = 1 := by
    refine ⟨_, (isPlain_centrePoint P).sub (c := 0) (isAssociativeExponents_zero.units (Pl.uP_mem P.z)) (by omega) fun j h => eqn P (.zero j (show j.1 = _ by rcases h with h | h <;> omega)), mat_eq P, ?_,
      fun i j o => eqn P (.tri u.1 s _ _ (by simpa only [Out, Fin.lt_def, sh_val] using o)), fun i => ?_⟩
    · have := (((isAssociativeExponents_zero.units (P := uP O D Empty _) Pl.uP_mem').map (subSolutionHom O D _ 0 (2 * D.b)).toRingHom).map P.z.toRingHom)
      rw [show Pl.map (subSolutionHom O D _ 0 _).toRingHom _ = _ from NearRatio.map_subSolutionHom (by omega)] at this
      refine (this.j u).imp fun z e => ?_
      rw [← e, dmul_zero_exp_eq_omul]; exact congrArg (triangularAlgebraMul · _ z) (Summands₂.map_blockParameter P.z.toRingHom _).symm
    have a := eqn P (.chr u.1 s (RankInduction₂.sh 0 i))
    have b := eqn P (.wt u.1 s (RankInduction₂.sh 0 i) _ (if_pos ⟨u.2, Nat.zero_le _, by rw [sh_val, zero_add]; exact i.2⟩) m)
    rw [map_sub, sub_eq_zero] at a b
    exact a.trans (b.trans (by simp only [epow, e, one_zpow, Units.val_one, map_one]))
  have mul (a b : D.K.G) : toMat Q.t (Q.r (a * b).1) = toMat Q.t (Q.r a) * toMat Q.t (Q.r b) := by
    rw [Subgroup.coe_mul, h.mul a (D.K_le_F a.2) b (D.K_le_F b.2), LocalAtP.star, if_pos (D.K.le a.2), Pl.mul, dmul_zero_exp_eq_omul, toMat_orderMul]
  have fr := congrArg (toMat Q.t) (h.frame u s)
  simp only [Pl.mul, dmul_zero_exp_eq_omul, toMat_orderMul] at fr
  rw [mat, Matrix.charpoly_map, eq, mul, Matrix.charpoly_mul_comm, ← mul, mul_inv_cancel_right, ← mul_one (toMat _ _), ← toMat_one (t := Q.t), ← un, toMat_orderMul,
    ← mul_assoc, fr, Matrix.charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (show toMat Q.t (Q.j u).y * toMat Q.t z = 1 by rw [← toMat_orderMul, un, toMat_one]), one_mul]
  revert tri
  cases up u.1.1 <;> intro tri
  · rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_upperTriangular (toMat Q.t (Q.c u s).y)ᵀ fun i j l => mul_eq_zero_of_right _ (tri j i l)]; simp [toMat_apply, dg]
  · rw [Matrix.charpoly_of_upperTriangular (toMat Q.t (Q.c u s).y) fun i j l => mul_eq_zero_of_right _ (tri i j l)]; simp [toMat_apply, dg]

theorem det_ne {w : L.Blk.weil σ.v.K} (d : L.Blk.deg w.1 = 0) (e : MC.fixingCyclotomicCharacter (weilToGalois w) = 1) {a : Cˣ} (n : a.1 ≠ 1) :
    (a.1 • k.rep (mat P) (D.B.loc D.K.K σ.v.emb (weilToGalois w)) - 1).det ≠ 0 := by
  obtain ⟨γ, pl, h⟩ := σ.conj
  have m : (σ.e (weilToGalois w)).1.1 ∈ u.1.1.place.I := by
    rw [h, ← pl]; exact Place.conj_mem_I_smul.2 (D.B.dec_mem_I.2 ((L.Blk.exists_weil_iff _ 0).1 ⟨w.1, rfl, d⟩))
  replace e : D.K.ε (σ.e (weilToGalois w)).1 = 1 := by rw [h, map_mul, map_mul, MC.Det.ε_loc, e, mul_one, map_inv, mul_inv_cancel]
  have : (k.rep (mat P) (D.B.loc D.K.K σ.v.emb (weilToGalois w))).charpoly = (.X - 1) ^ (2 * D.b + 1) := by
    unfold Kind.rep; split_ifs
    · rw [Matrix.charpoly_transpose, ← charpoly_eq P (σ.e (weilToGalois w))⁻¹ (inv_mem m) (by rw [Subgroup.coe_inv, map_inv, e, inv_one]) γ, Subgroup.coe_inv, h, conj_inv,
        inv_mul_cancel_right, inv_mul_cancel_left]
    · rw [← charpoly_eq P _ m e γ, h, inv_mul_cancel_right, inv_mul_cancel_left]
  generalize k.rep (mat P) _ = y at this
  rw [show a.1 • y - 1 = -a.1 • (Matrix.scalar _ a.1⁻¹ - y) by rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, neg_smul, smul_sub, smul_inv_smul₀ a.ne_zero, neg_sub],
    Matrix.det_smul, ← Matrix.eval_charpoly, this]
  simpa [sub_eq_zero] using n

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.CentreSelmerCondition
