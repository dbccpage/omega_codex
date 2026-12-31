import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Polynomial IntermediateField AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ ProPGrothendieck.CurveTowers.M
open AbsoluteGrothendieck.L0 (Qb)
theorem branch_point_to_infinity_equation {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (h : (cmf k n).Separable) : ∃ (B : Finset k) (a c : k), B.card = 2 * (n + 1) + 1 ∧ 0 ∉ B ∧ c ≠ 0 ∧ (a ^ (n + 2) - a) ^ 2 = 4 ∧
    ∀ (E : Type) [Field E] (φ : k →+* E) (s y : E), s ≠ 0 → y ^ 2 = ∏ b ∈ B, (s - φ b) → (φ c * y * s⁻¹ ^ (n + 2)) ^ 2 = ((φ a + s⁻¹) ^ (n + 2) - (φ a + s⁻¹)) ^ 2 - 4 := by
  classical
  have m1 : (X ^ (n + 2) - X : k[X]).IsMonicOfDegree (n + 2) := (isMonicOfDegree_X_pow k _).sub (by simp)
  have m2 : (cmf k n).IsMonicOfDegree ((n + 2) * 2) := (m1.pow 2).sub (by simp)
  let A : Finset k := ⟨_, nodup_roots h⟩
  have cA : A.card = (n + 2) * 2 := IsAlgClosed.card_roots_eq_natDegree.trans m2.1
  have pA : cmf k n = ∏ a ∈ A, (X - C a) := (IsAlgClosed.splits _).eq_prod_roots_of_monic m2.2
  clear_value A
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < A.card by omega)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (∏ b ∈ A.erase a, (a - b)) two_pos
  have i : Function.Injective fun b : k => (b - a)⁻¹ := inv_injective.comp sub_left_injective
  have ce := Finset.card_erase_of_mem ha
  refine ⟨(A.erase a).image fun b => (b - a)⁻¹, a, c, by rw [Finset.card_image_of_injective _ i]; omega, by simp +contextual [sub_eq_zero], fun o => ?_, ?_, fun E _ φ s y s0 e => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 (fun b m => sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm) (hc.symm.trans (by simp [o]))
  · have := congrArg (eval a) pA
    rw [eval_prod, Finset.prod_eq_zero ha (by simp)] at this
    simpa [sub_eq_zero] using this
  have := congrArg (eval₂RingHom φ (φ a + s⁻¹)) pA
  simp only [map_sub, map_pow, map_ofNat, map_prod, coe_eval₂RingHom, eval₂_X, eval₂_C] at this
  rw [this, ← Finset.mul_prod_erase _ _ ha, mul_pow, mul_pow, ← map_pow, hc, e, Finset.prod_image i.injOn, map_prod, ← Finset.prod_mul_distrib, ← pow_mul,
    show (n + 2) * 2 = (A.erase a).card + 1 by omega, pow_succ, ← Finset.prod_const, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm, add_sub_cancel_left]
  refine congrArg _ (Finset.prod_congr rfl fun b m => ?_)
  have : φ b - φ a ≠ 0 := sub_ne_zero.2 (φ.injective.ne (Finset.ne_of_mem_erase m))
  simp only [map_sub, map_inv₀]
  field_simp
  ring
theorem not_free_of_closed_surface_group {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {r g : ℕ} {x : Fin (r + 2) → Q} (fe : A.IsFreeProPOn₂ p x) (S : CuspidalExtension.ProPSurfaceGroup p g 0 Q) : False := by
  have key : ∀ (D : Type) [Group D] [Finite D], IsPGroup p D →
      Nat.card D ^ (r + 2) = Nat.card {uv : (Fin g → D) × (Fin g → D) // CuspidalExtension.rel uv.1 uv.2 (Fin.elim0 : Fin 0 → D) = 1} := fun D _ _ hD => by
    let e1 : {t : Q →* D // IsLocallyConstant t} ≃ (Fin (r + 2) → D) := Equiv.ofBijective (fun t => t.1 ∘ x)
      ⟨fun s t e => Subtype.ext ((fe.2 D hD (t.1 ∘ x)).unique ⟨s.2, e⟩ ⟨t.2, rfl⟩), fun α => let ⟨t, h, _⟩ := fe.2 D hD α; ⟨⟨t, h.1⟩, h.2⟩⟩
    have rl : ∀ t : Q →* D, CuspidalExtension.rel (fun i => t (S.a i)) (fun i => t (S.b i)) (Fin.elim0 : Fin 0 → D) = 1 := fun t =>
      (congrArg (CuspidalExtension.rel _ _) (Subsingleton.elim _ _)).trans ((CuspidalExtension.map_rel (a := S.a) (b := S.b) (c := fun i => S.c i (Multiplicative.ofAdd 1)) t).symm.trans (by rw [S.one, map_one]))
    let e2 : {t : Q →* D // IsLocallyConstant t} ≃ {uv : (Fin g → D) × (Fin g → D) // CuspidalExtension.rel uv.1 uv.2 (Fin.elim0 : Fin 0 → D) = 1} := Equiv.ofBijective
      (fun t => ⟨(fun i => t.1 (S.a i), fun i => t.1 (S.b i)), rl t.1⟩)
      ⟨fun s t e => by
        have e' := congrArg Subtype.val e
        exact Subtype.ext ((S.univ D hD _ _ _ (rl t.1)).unique ⟨s.2, congrFun (congrArg Prod.fst e'), congrFun (congrArg Prod.snd e'), fun i => i.elim0⟩ ⟨t.2, fun _ => rfl, fun _ => rfl, fun i => i.elim0⟩),
      fun ⟨⟨u, v⟩, h⟩ => let ⟨t, ht, _⟩ := S.univ D hD u v Fin.elim0 h; ⟨⟨t, ht.1⟩, Subtype.ext (Prod.ext (funext ht.2.1) (funext ht.2.2.1))⟩⟩
    rw [← Nat.card_congr e2, Nat.card_congr e1, Nat.card_fun, Nat.card_fin]
  have k1 := key (Multiplicative (ZMod p)) (.of_card (n := 1) (by rw [pow_one]; exact Nat.card_zmod p))
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun uv => by
    simp [CuspidalExtension.rel]), Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add] at k1
  have h2 : r + 2 = g + g := Nat.pow_right_injective (show 2 ≤ Nat.card (Multiplicative (ZMod p)) from (Nat.card_zmod p).symm ▸ hp.out.two_le) k1
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have := grp_heis_finite p
  have k2 := key _ (grp_heis_pgroup p)
  have lt := Finite.card_subtype_lt (p := fun uv : (Fin (g + 1) → grp_Heis p) × (Fin (g + 1) → grp_Heis p) => CuspidalExtension.rel uv.1 uv.2 (Fin.elim0 : Fin 0 → grp_Heis p) = 1)
    (x := (Fin.cons ⟨1, 0, 0⟩ fun _ => 1, Fin.cons ⟨0, 1, 0⟩ fun _ => 1)) (by
      simp only [CuspidalExtension.rel, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons, List.ofFn_zero, List.prod_nil, mul_one, inv_one, List.ofFn_const, List.prod_replicate, one_pow, grp_heis_comm]
      exact grp_heis_ne p)
  rw [← k2, Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add, h2] at lt
  exact lt_irrefl _ lt
theorem exists_commutator_notMem_of_two_le_genus {p : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {M : IntermediateField K Ω}
    (hM : Cv M ∅) (ι : algebraicClosure K Ω →+* Qb p) {g : ℕ} (G : IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField M) (g + 2)) : ∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M ∅ {p} := by
  obtain ⟨E, _, _, _, _, α, β, π, pre, πc, πs, πk⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS {p} hM ⟨ι⟩ G
  have := grp_heis_finite p
  obtain ⟨t, ⟨-, u, -⟩, -⟩ := pre.2 _ ((A.isPGroup_iff_prime_dvd_card_mem_singleton (p := p) _).1 (grp_heis_pgroup p)) (Fin.cons ⟨1, 0, 0⟩ fun _ => ⟨0, 1, 0⟩) 1 (by simp [ProPGrothendieck.rel])
  obtain ⟨x, ex⟩ := πs (α 0)
  obtain ⟨y, ey⟩ := πs (α 1)
  refine ⟨x, y, fun o => ?_⟩
  have o' : π _ = 1 := πk.ge o
  have v := congrArg (fun x => (t x).c) (show α 0 * α 1 = α 1 * α 0 by simpa [mul_inv_eq_iff_eq_mul, ex, ey] using o')
  simp [show t (α 0) = _ from congrFun u 0, show t (α 1) = _ from congrFun u 1, grp_heis_mul] at v
theorem genus_of_sq_eq_prod_sub_odd_card {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] {g : ℕ} (B : Finset k) (hB : B.card = 2 * g + 1) (h0 : 0 ∉ B) {s y : F} (ts : Transcendental k s)
    (e : y ^ 2 = ∏ b ∈ B, (s - algebraMap k F b)) : IsFunctionFieldOfGenus k k⟮s, y⟯ g := by
  obtain ⟨M, _, _, x₀, y₀, gn, -, e₀, tp, fr, e1, -⟩ := SurfaceActionWeightCriterion.openImage_hq_holds k g B hB h0
  let φ : k⟮x₀⟯ →ₐ[k] F := k⟮s⟯.val.comp ((RatFunc.algEquivOfTranscendental x₀ e1.1).symm.trans (RatFunc.algEquivOfTranscendental s ts)).toAlgHom
  have φx : φ (AdjoinSimple.gen k x₀) = s := by simp [φ]
  have : FiniteDimensional k⟮x₀⟯ M := Module.finite_of_finrank_pos (by omega)
  let _ : Algebra k⟮x₀⟯ F := φ.toRingHom.toAlgebra
  let ψ : M →ₐ[k⟮x₀⟯] F := IsAlgClosed.lift
  let Ψ : M →ₐ[k] F := ⟨ψ.toRingHom, fun c => (ψ.commutes (algebraMap k k⟮x₀⟯ c)).trans (φ.commutes c)⟩
  have Ψx : Ψ x₀ = s := (ψ.commutes (AdjoinSimple.gen k x₀)).trans φx
  have Ψy : Ψ y₀ = y ∨ Ψ y₀ = -y := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, e₀, map_prod, e]; simp [Ψx])
  have rg : Ψ.fieldRange = k⟮s, y⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← tp, adjoin_map, Set.image_pair, Ψx]
    rcases Ψy with o | o <;> rw [o]
    have a : ∀ a b : F, a ∈ k⟮a, b⟯ ∧ b ∈ k⟮a, b⟯ := fun a b => ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    exact le_antisymm (adjoin_le_iff.2 (Set.pair_subset (a _ _).1 (neg_mem (a _ _).2))) (adjoin_le_iff.2 (Set.pair_subset (a _ _).1 (neg_mem_iff.1 (a _ _).2)))
  let μ := (AlgEquiv.ofInjectiveField Ψ).trans (equivOfEq rg)
  exact ((genusBasicProperties_holds k M _ _ gn).1 (.refl _) μ.toRingEquiv μ.commutes _).2 rfl
theorem hyperelliptic_curve_over_number_field {p n : ℕ} [Fact p.Prime] (hn : p = n + 2) :
    ∃ (k K Ω : Type) (_ : Field k) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω)) (x y : Ω)
      (f : k →+* algebraicClosure K Ω) (B : Finset k) (a c : k),
      Cv K⟮x, y⟯ ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField K⟮x, y⟯) (n + 1) ∧ Transcendental K x ∧ y ^ 2 = ∏ b ∈ B, (x - (f b : Ω)) ∧ B.card = 2 * (n + 1) + 1 ∧ 0 ∉ B ∧ c ≠ 0 ∧ (a ^ (n + 2) - a) ^ 2 = 4 ∧
      ∀ (E : Type) [Field E] (φ : k →+* E) (s y : E), s ≠ 0 → y ^ 2 = ∏ b ∈ B, (s - φ b) → (φ c * y * s⁻¹ ^ (n + 2)) ^ 2 = ((φ a + s⁻¹) ^ (n + 2) - (φ a + s⁻¹)) ^ 2 - 4 := by
  classical
  obtain ⟨k, _, _, _, _⟩ : ∃ (κ : Type) (_ : Field κ) (_ : CharZero κ), IsAlgClosed κ ∧ Algebra.IsAlgebraic ℚ κ := ⟨AlgebraicClosure ℚ, _, inferInstance, inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  obtain ⟨ι⟩ : Nonempty (k →+* Qb p) := ⟨(IsAlgClosed.lift : k →ₐ[ℚ] Qb p).toRingHom⟩
  obtain ⟨B, a, c, b1, b2, c0, ra, br⟩ := branch_point_to_infinity_equation (k := k) (n := n) ((separable_map ι).1 (by simpa using (cm_sep n two_ne_zero (pow_sub_sq_ne_four_of_mul_pow_eq_one hn)).1.1))
  obtain ⟨M, _, _, x, y, gn, -, e, tp, -, e1, -⟩ := SurfaceActionWeightCriterion.openImage_hq_holds k (n + 1) B b1 b2
  obtain ⟨Ω, _, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra M Ω) (_ : Algebra k Ω), IsScalarTower k M Ω ∧ IsAlgClosed Ω ∧ Algebra.IsAlgebraic M Ω :=
    ⟨AlgebraicClosure M, _, _, _, inferInstance, inferInstance, inferInstance⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have h1 : Algebra.trdeg ℚ Ω = 1 := by
    rw [← trdeg_add_eq ℚ k (A := Ω), ← trdeg_add_eq k M (A := Ω), (fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus gn).2.1, trdeg_eq_zero, trdeg_eq_zero, add_zero, zero_add]
  obtain ⟨K, hK, hb⟩ := exists_finiteDimensional_algebraicClosure_adjoin_eq_bot h1 {algebraMap M Ω x, algebraMap M Ω y}
  have hfg := fg_adjoin_finset (F := K) {algebraMap M Ω x, algebraMap M Ω y}
  rw [Finset.coe_pair] at hb hfg
  have h2 : Algebra.trdeg K Ω = 1 := by rwa [← trdeg_add_eq ℚ K (A := Ω), trdeg_eq_zero, zero_add] at h1
  have hk : ∀ x : Ω, x ∈ algebraicClosure K Ω ↔ x ∈ Set.range (algebraMap k Ω) := fun x => by
    refine ⟨fun hx => ?_, fun ⟨c, hc⟩ => ?_⟩
    · have : IsIntegral k x := (isIntegral_trans (R := ℚ) x (mem_algebraicClosure_iff'.1 hx)).tower_top
      exact minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))
    · exact mem_algebraicClosure_iff'.2 (hc ▸ ((Algebra.IsIntegral.isIntegral (R := ℚ) c).algebraMap (B := Ω)).tower_top)
  have tx : Transcendental K (algebraMap M Ω x) := fun ha => by
    obtain ⟨d, hd⟩ := (hk _).1 (mem_algebraicClosure_iff.2 ha)
    rw [IsScalarTower.algebraMap_apply k M Ω] at hd
    exact e1.1 ((algebraMap M Ω).injective hd ▸ isAlgebraic_algebraMap d)
  have tr := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 K⟮algebraMap M Ω x, algebraMap M Ω y⟯ (subset_adjoin _ _ (by simp)) tx
  have hc' : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  refine ⟨k, K, Ω, _, _, ⟨⟩, _, _, ‹_›, inferInstance, hc', _, _, (algebraMap k Ω).codRestrict _ fun c => (hk _).2 ⟨c, rfl⟩, B, a, c, ⟨hfg, tr.1, hb, tr.2, Set.finite_empty⟩, ?_, tx,
    by simpa [map_prod, ← IsScalarTower.algebraMap_apply] using congrArg (algebraMap M Ω) e, b1, b2, c0, ra, br⟩
  rw [constantExtension_adjoin_eq_adjoin_algebraicClosure, ← Set.image_pair]
  exact gn_adjoin_algebraicClosure hk tp gn
end ProPGrothendieck.CurveTowers.W
