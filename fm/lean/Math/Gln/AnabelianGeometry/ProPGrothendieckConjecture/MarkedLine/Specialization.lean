import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.SpecializationGroup

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
theorem sz_rng {k κ Ω : Type} [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra k Ω] [IsAlgClosed κ] (θ : κ →ₐ[k] Ω) {y} (o : IsAlgebraic k y) : ∃ c, θ c = y := by
  let := θ.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := .of_algebraMap_eq fun c => (θ.commutes c).symm
  exact minpoly.mem_range_of_degree_eq_one κ y (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible (o.tower_top κ).isIntegral))
theorem exists_map_conj_of_markedPuncturedLine {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [Field κ] [Algebra k κ] {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a)
    (s : T.Ω ≃ₐ[T.M] T.Ω) : ∃ c : Q → Q, ∀ u v : Ge T.M, v.1 = s * u.1 * s⁻¹ → T.h v = c (T.h u) := by
  have := Ge_normal₃ T.M
  refine ⟨fun q => T.h (MulAut.conjNormal s (T.hs q).choose), fun u v e => T.h.eq_iff.2 ?_⟩
  obtain ⟨w, m, o⟩ := (normal_map_Nu T.M _ p).1 _ ⟨_, T.hk.le (T.h.eq_iff.1 (T.hs (T.h u)).choose_spec.symm), rfl⟩ s
  exact (congrArg (· ∈ T.h.ker) (Subtype.ext (o.trans (by simp [e, mul_assoc])))).mp (T.hk.ge m)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ζ ξ : ℕ → algebraicClosure K Ω} {b : Fin n → K} (S : MarkedPuncturedLine p x ξ b)
omit [Fact p.Prime] in
theorem sz_z {w : S.M} (o : Transcendental K w) (c) : w.1 - S.θ c ≠ 0 := fun e => o (isAlgebraic_iff.2 (sub_eq_zero.1 e ▸ (Algebra.IsAlgebraic.isAlgebraic c).algHom S.θ))
omit [Fact p.Prime] in
theorem sz_f (s : Ge S.M) (c) : s.1 (S.θ c) = S.θ c := (hs_mem _).1 s.2 _ ((Algebra.IsAlgebraic.isAlgebraic c).algHom S.θ)
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [CharZero K] [IsAlgClosed Ω] {F : IntermediateField K Ω} {D : Set (ValuationSubring F)} {V : ValuationSubring Ω}
  (ru : CompatibleRootsOfUnityExist₃) (mk : IsProPPuncturedSphereGroup p x) (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (cv : Cv F D) (ep : IsCompatiblePrimitiveRootSystem₄ p ζ) {g : Ge S.M →* Q}
include ru mk hP cv ep
theorem sz_lin (kq : KummerClassesOfCrossRatios) {a : Fin n → F} (T : MarkedPuncturedLine p x (fun m => (ζ m : Ω)) a) (ab : ∀ i, V.valuation (a i - algebraMap K Ω (b i)) < 1) {W : ValuationSubring T.Ω} {r : W →+* S.Ω} (rs : Function.Surjective r)
    {mz} (rz : r ⟨T.z, mz⟩ = S.z) (ry : ∀ y (c : algebraicClosure K Ω), V.valuation (y - c) < 1 → ∃ m, r ⟨T.θ y, m⟩ = S.θ c) (ex : ∀ t : Ge S.M, ∃ s : Ge T.M, InducesOnResidueField r s.1 t.1)
    (gh : ∀ (s : Ge T.M) (t : Ge S.M), InducesOnResidueField r s.1 t.1 → g t = T.h s) {la : ℤ_[p]} (r3 : ∀ m, ξ m = ζ m ^ (PadicInt.toZModPow m la).val) :
    ∀ j k l, IsMarkDifferenceCharacter p x j k l → ∀ u, (l (g u)).toAdd = la * (l (S.h u)).toAdd := by
  intro j k l f u
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic cv.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨r1, r2, -, -, r5⟩ := (ru p _).2 ζ ep
  have ep' : IsCompatiblePrimitiveRootSystem₄ p fun m => S.θ (ζ m) := ep.map S.θ.toRingHom
  have pp := fun m => pow_pos (Fact.out : p.Prime).pos m
  obtain ⟨u', i⟩ := ex u
  choose A A1 A2 using fun i => show ∃ A : W, A.1 = T.z - algebraMap F _ (a i) ∧ r A = S.z - algebraMap K _ (b i) from let ⟨m, o⟩ := ry (a i) (algebraMap K _ (b i)) (ab i)
    ⟨⟨_, mz⟩ - ⟨_, m⟩, congrArg (T.z.1 - ·) (T.θ.commutes (a i)), by rw [map_sub, rz, o, S.θ.commutes]⟩
  have A3 : ∀ i, r (A i) ≠ 0 := fun i => A2 i ▸ S.θ.commutes (b i) ▸ sz_z S S.tr _
  have A4 := (W.valuation_le_one (A k)).eq_of_not_lt (mt (HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ rs _).2 (A3 k))
  choose ρ h1 using fun m => show ∃ ρ : W, ρ.1 ^ p ^ m = (A j).1 / A k from let ⟨ρ, o⟩ := IsAlgClosed.exists_pow_nat_eq ((A j).1 / A k) (pp m)
    ⟨⟨ρ, (W.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le (pp m).ne').1 (by rw [← map_pow, o, map_div₀, A4, div_one]; exact W.valuation_le_one _))⟩, o⟩
  have h2 : ∀ m, r (ρ m) ^ p ^ m = r (A j) / r (A k) := fun m => eq_div_of_mul_eq (A3 k) (by
    rw [← map_pow, ← map_mul]; exact congrArg r (Subtype.ext ((eq_div_iff fun o => by simp [o] at A4).1 (h1 m))))
  refine hasKummerValue_unique (σ := u.1) (r := fun m => r (ρ m)) ep' (fun m o => div_ne_zero (A3 j) (A3 k) (by rw [← h2 m, o, zero_pow (pp m).ne'])) (fun m => ?_) fun m => ?_
  · obtain ⟨o, o'⟩ := ry (ζ m) (ζ m) (by simp)
    beta_reduce
    rw [← o', ← map_pow, ← map_mul, gh u' u i]
    exact (i.2 _ _ ((kq p Q n x mk hP F Ω _ _ T).1 j k l f (fun m => ρ m) (A1 j ▸ A1 k ▸ h1) u' m).symm).symm
  rw [← map_pow, (r2 m _ _).2, ← r3, map_pow]
  exact (kq p Q n x mk hP K _ _ _ S).1 j k l f _ (A2 j ▸ A2 k ▸ h2) u m
set_option maxHeartbeats 1000000 in
theorem sz_wt (cj : WeightOneConjugacyClasses) (ti : KummerCharactersInertiaOnLine) (v : LiesOverRationalPointOutside F D V) (g1 : Continuous g) (inf : ∀ T : Finset _, ∃ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, (∀ y ∈ T, σ y = y) ∧ ¬ IsOfFinOrder (ck p σ)) {B : MarkedOuterAction p x F Ω}
    (eqv : ∀ s σ, StabilizesPlaceInducing V s σ → ∃ (e : B.E) (t : S.Ω ≃ₐ[S.M] S.Ω), B.π e = s ∧ (∀ c, S.θ (σ c) = t (S.θ c)) ∧ ∀ u w : Ge S.M, w.1 = t * u.1 * t⁻¹ → g w = B.ρ e (g u)) :
    ∀ w : S.M, K⟮w.1⟯ = S.M → Transcendental K w → ∀ c U, IsPlaceTrivialOnConstants K U → U.valuation (w - S.θ c) < 1 → ∃ s : Ge S.M, FinitelyGeneratedFields.In U s.1 ∧ MovesRootsByKummerValue p (fun m => S.θ (ζ m)) 1 s.1 (w - S.θ c) ∧
    ((∀ j k l, IsMarkDifferenceCharacter p x j k l → l (g s) = 1) → ∀ s' : Ge S.M, FinitelyGeneratedFields.In U s'.1 → g s' = 1) ∧ ∀ i, (∀ j k l, IsMarkDifferenceCharacter p x j k l → l (g s) = l (x i)) → IsConj (g s) (x i) := by
  intro w w1 w2 c U u1 u2
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic cv.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨r1, r2, -, -, r5⟩ := (ru p _).2 ζ ep
  have ep' : IsCompatiblePrimitiveRootSystem₄ p fun m => S.θ (ζ m) := ep.map S.θ.toRingHom
  obtain ⟨t1, t2, t3⟩ := ti p K S.Ω S.M w _ w1 w2 ep'
  replace t3 := (t3 (S.θ c) ((Algebra.IsAlgebraic.isAlgebraic (R := K) c).algHom S.θ)).2
  obtain ⟨s, s1, s2⟩ := (t3 U u1 u2).2.1 1
  have pz := (t3 U u1 u2).2.2 Q hP g g1 s
  obtain ⟨σ, σ1, σ2⟩ := inf {c}
  obtain ⟨s', d⟩ := (rationalPointDecomposition_holds K Ω F D V cv).2.1 v σ
  obtain ⟨e, t, rfl, e2, e3⟩ := eqv s' σ d
  have tw : t (w - S.θ c) = w - S.θ c := by rw [map_sub, ← e2, σ1 c (by simp)]; exact congrArg (· - _) (t.commutes w)
  obtain ⟨o, o1⟩ := (t3 U u1 u2).1 _ (pl_comap_algEquiv _ u1 t) (by rwa [valuation_comap_algEquiv_lt_one_iff, tw])
  have fw : ∀ o : Ge S.M, o.1 (w - S.θ c) = w - S.θ c := fun o => by rw [map_sub, sz_f]; exact congrArg (· - _) (o.1.commutes w)
  obtain ⟨t, q, h1, h2, h3, h4⟩ : ∃ (t : S.Ω ≃ₐ[S.M] S.Ω) (q : Q), (∀ y, t y ∈ U ↔ y ∈ U) ∧ t (w - S.θ c) = w - S.θ c ∧ (∀ c, S.θ (σ c) = t (S.θ c)) ∧
      ∀ u : Ge S.M, u.1 = t * s.1 * t⁻¹ → g u = q⁻¹ * B.ρ e (g s) * q := ⟨t * o.1, (B.ρ e (g o))⁻¹, o1, by rw [AlgEquiv.mul_apply, fw, tw], fun c => by rw [AlgEquiv.mul_apply, sz_f, e2],
    fun u i => by rw [e3 (o * s * o⁻¹) u (by rw [i, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]; group), g.map_mul, g.map_mul, g.map_inv, map_mul, map_mul, map_inv, inv_inv]⟩
  obtain ⟨u, i⟩ : ∃ u : Ge S.M, u.1 = t * s.1 * t⁻¹ := ⟨⟨_, (Ge_normal₃ S.M).1 _ s.2 t⟩, rfl⟩
  have i' : ∀ y, u.1 (t y) = t (s.1 y) := fun y => by rw [i]; exact congrArg (fun y => t (s.1 y)) (t.symm_apply_apply y)
  have := pz u (ck p σ) s1 (((t2 U u1).2 u).1 (t.surjective.forall.2 fun y => by rw [i', h1, h1]; exact ((t2 U u1).2 s).2 s1 y)) s2 fun m => t.surjective.forall.2 fun y j => by
    rw [i', s2 m y (t.injective (by rw [map_pow, j, h2])), map_mul, ← map_pow, r1, ← h3, r5, map_pow]
  have c1 : ck p (B.π e) = ck p σ := congrArg Units.val (CurvesBelowTowersStatements.chi_eq p (algebraMap _ Ω) σ.toRingEquiv (B.π e).toRingEquiv d.2)
  obtain ⟨c2, c3⟩ := cj p Q n x mk hP _ _ (g s) q (c1 ▸ B.st e) σ2 (h4 u i ▸ this)
  obtain ⟨l, -, l1, -⟩ := t1 _ (sz_z S w2 c) fw
  exact ⟨s, s1, s2, fun h s' i => eq_one_of_padicPow_one (p := p) (u := (l s').toAdd) (by rw [← c2 h]; exact pz s' _ s1 i s2 ((l1 s' _).2 rfl)), c3⟩
include S in
set_option maxHeartbeats 1000000 in
theorem sz_c (cj : WeightOneConjugacyClasses) (ac : MarkedLineOuterActionExists) (kq : KummerClassesOfCrossRatios) (ti : KummerCharactersInertiaOnLine) (v : LiesOverRationalPointOutside F D V) (inf : ∀ T : Finset _, ∃ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, (∀ y ∈ T, σ y = y) ∧ ¬ IsOfFinOrder (ck p σ))
    {a : Fin n → F} (T : MarkedPuncturedLine p x (fun m => (ζ m : Ω)) a) (ab : ∀ i, V.valuation (a i - algebraMap K Ω (b i)) < 1) : ∃ S : MarkedPuncturedLine p x ζ b, ∀ s σ, StabilizesPlaceInducing V s σ → ∃ c, T.IsGaloisActionOnMarkedLine s c ∧ S.IsGaloisActionOnMarkedLine σ c := by
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic cv.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨r1, r2, -, -, r5⟩ := (ru p _).2 ζ ep
  have ep' : IsCompatiblePrimitiveRootSystem₄ p fun m => S.θ (ζ m) := ep.map S.θ.toRingHom
  obtain ⟨la, r3, -⟩ := ((ru p _).2 ζ ep).2.2.1 ξ (IsPrimitiveRoot.one_right_iff.1 (pow_zero p ▸ (S.ep 0).1)) fun m => (S.ep m).2
  obtain ⟨W, r, g, g1, rs, ⟨mz, rz⟩, ry, ex, gh, lf⟩ := sz_a cv v.1 T.gen T.tr T.θ S.gen S.tr S.θ T.hc
  obtain ⟨B, hB⟩ := ac p Q n x mk hP F Ω _ _ T
  have eqv : ∀ s σ, StabilizesPlaceInducing V s σ → ∃ (e : B.E) (t : S.Ω ≃ₐ[S.M] S.Ω), B.π e = s ∧ (∀ c, S.θ (σ c) = t (S.θ c)) ∧ ∀ u w : Ge S.M, w.1 = t * u.1 * t⁻¹ → g w = B.ρ e (g u) := B.πs.forall.2 fun e σ d => by
    obtain ⟨s0, o, -⟩ := (hB _ _).2 ⟨e, rfl, rfl⟩
    obtain ⟨s1, t, o1, o2, o3⟩ := lf _ σ s0 d o
    obtain ⟨c, o4⟩ := exists_map_conj_of_markedPuncturedLine T s1
    obtain ⟨e', o5, rfl⟩ := (hB _ _).1 ⟨s1, o1, o4⟩
    refine ⟨e', t, o5, o2, fun u w i => ?_⟩
    obtain ⟨u', j⟩ := ex u
    rw [gh u' u j, gh ⟨_, (Ge_normal₃ T.M).1 _ u'.2 s1⟩ w (by rw [i]; exact (o3.mul j).mul o3.inv)]
    exact o4 _ _ rfl
  have lin := sz_lin S ru mk hP cv ep kq T ab rs rz ry ex gh r3
  have wt := sz_wt S ru mk hP cv ep cj ti v g1 inf eqv
  clear rs rz ry ex gh lf
  have k1 : S.h.ker ≤ g.ker := S.hk.le.trans fun s m => by_contra fun ne => by
    obtain ⟨N, i⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := g s)) (Ne.symm ne)
    obtain ⟨e, he⟩ := hP N.toOpenSubgroup
    refine i (Subgroup.mem_sInf.1 m (N.toSubgroup.comap g) ⟨inferInstance, N.isOpen.preimage g1, exists_eq_pow_of_dvd_prime_pow (e := e) Fact.out (by
      rw [Subgroup.index_comap, ← he]; exact Subgroup.relIndex_dvd_index_of_normal _ _), fun U u1 u2 t t1 => Subgroup.ker_le_comap g _ ?_⟩) rfl
    obtain ⟨w, w1, w2, c, u3⟩ : ∃ w : S.M, K⟮w.1⟯ = S.M ∧ Transcendental K w ∧ ∃ c, U.valuation (w - S.θ c) < 1 := by
      by_cases o : S.z.1 ∈ U
      · obtain ⟨c, c1, c2⟩ := ((ti p K S.Ω S.M S.z _ S.gen S.tr ep').2.1 U u1).1 _ o
        obtain ⟨c, rfl⟩ := sz_rng S.θ c1
        exact ⟨_, S.gen, S.tr, c, c2⟩
      exact ⟨S.z⁻¹, le_antisymm (adjoin_simple_le_iff.2 S.z⁻¹.2) (S.gen.ge.trans (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K S.z.1⁻¹)))),
        mt IsAlgebraic.inv_iff.1 S.tr, 0, (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by simpa))⟩
    obtain ⟨s0, s1, -, s3, -⟩ := wt w w1 w2 c U u1 u3
    exact s3 (fun j k l f => by simpa [show S.h s0 = 1 from S.hk.ge (Subgroup.mem_sInf.2 fun Y y => y.2.2.2 U u1 u2 s0 s1)] using lin j k l f s0) t t1
  choose U s u1 u2 u3 u4 u5 using S.can
  choose t t1 t2 t3 t4 using fun i => wt S.z S.gen S.tr (algebraMap K _ (b i)) (U i) (u1 i) (by rw [S.θ.commutes]; exact u2 i)
  simp only [AlgHom.commutes] at t2
  replace t4 : ∀ i, IsConj (g (t i)) (x i) := fun i => t4 i i fun j k l f => Multiplicative.toAdd.injective (by
    rw [lin j k l f, ← u4 i]
    exact (toAdd_eq_mul_of_padicPow ((((ti p K S.Ω S.M S.z _ S.gen S.tr ep').2.2 _ (isAlgebraic_algebraMap (b i))).2 (U i) (u1 i) (u2 i)).2.2 Q hP S.h S.hc (t i) (s i) la (t1 i) (u3 i) (t2 i)
      fun m y o => by rw [← map_pow, ← r3]; exact u5 i m y o) f.1).symm)
  have := compactSpace_Ge S.M
  have gs : Function.Surjective g := MonoidHom.range_eq_top.1 (eq_top_of_isClosed_of_conj_marks_mem mk hP (isCompact_range g1).isClosed fun i => ⟨_, ⟨_, rfl⟩, t4 i⟩)
  obtain ⟨β, β1, β2⟩ := hs_via (.id Q) S.h g continuous_id S.hc g1 S.hs k1
  have β3 := hopfian_injective_of_continuous_surjective mk hP β1 (gs.forall.2 fun u => ⟨S.h u, β2 (S.h u) u rfl⟩)
  have k2 : g.ker ≤ S.h.ker := fun u m => MonoidHom.mem_ker.2 (β3 ((β2 (S.h u) u rfl).trans ((MonoidHom.mem_ker.1 m).trans β.map_one.symm)))
  refine ⟨⟨S.Ω, S.M, S.z, S.θ, g, ep, S.inj, S.gen, S.tr, g1, gs, (le_antisymm k2 k1).trans S.hk, fun i => ?_⟩, fun s σ d => ?_⟩
  swap
  · obtain ⟨e, t, o, h⟩ := eqv s σ d
    exact ⟨B.ρ e, (hB s _).2 ⟨e, o, rfl⟩, t, h⟩
  obtain ⟨q, o⟩ := isConj_iff.1 (t4 i)
  obtain ⟨q, rfl⟩ := gs q
  have fw : q.1⁻¹ (S.z - algebraMap K _ (b i)) = S.z - algebraMap K _ (b i) := q.1⁻¹.commutes (S.z - algebraMap K _ (b i))
  refine ⟨_, q * t i * q⁻¹, pl_comap_algEquiv _ (u1 i) q.1⁻¹, by rw [valuation_comap_algEquiv_lt_one_iff, fw]; exact u2 i, fun y m => ?_, by rw [g.map_mul, g.map_mul, g.map_inv, o], fun m y e => ?_⟩
  · rw [valuation_comap_algEquiv_lt_one_iff, map_sub, ← AlgEquiv.mul_apply, Subgroup.coe_mul, Subgroup.coe_mul, ← mul_assoc, inv_mul_cancel_left]
    exact t1 i _ m
  refine (congrArg q.1 (t2 i m (q.1⁻¹ y) (by rw [← map_pow, e, fw]))).trans ?_
  rw [map_mul, ← map_pow, r1, sz_f]
  exact congrArg _ (q.1.apply_symm_apply y)
omit ru mk hP cv ep
theorem sz_of (cj : WeightOneConjugacyClasses) (ac : MarkedLineOuterActionExists) (kq : KummerClassesOfCrossRatios) (ty : MarkedLineExists) (ti : KummerCharactersInertiaOnLine) (ru : CompatibleRootsOfUnityExist₃) : MarkedLineSpecialization := by
  intro p _ Q _ _ _ _ _ _ n x mk hP K Ω _ _ _ _ _ _ F D O cv _ V ζ a b T v bi ab
  obtain ⟨_, sp⟩ := charZero_and_subPadic_of_finiteDimensional p K
  obtain ⟨ξ, ⟨S⟩⟩ := ty p Q n x mk hP K (algebraicClosure K Ω) sp b bi
  exact sz_c S ru mk hP cv (fun m => ⟨(T.ep m).1.of_map_of_injective (f := algebraMap _ Ω) Subtype.val_injective, Subtype.ext (T.ep m).2⟩) cj ac kq ti v (exists_fixing_not_isOfFinOrder_cyclotomic p K _) T ab
end ProPGrothendieck.MarkedLine
