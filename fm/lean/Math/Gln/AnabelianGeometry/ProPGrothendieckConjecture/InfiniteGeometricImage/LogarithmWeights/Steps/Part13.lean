import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
theorem exists_det_mul_ne_zero_of_vecMul_injective {R I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J] [DecidableEq I] (q : Matrix I J R) (h : ∀ y, y ᵥ* q = 0 → y = 0) : ∃ L : Matrix J I R, (q * L).det ≠ 0 := by
  choose c c0 L hL using fun b => show ∃ c ≠ (0 : R), c • Pi.single b 1 ∈ LinearMap.range q.mulVecLin by
    by_contra! o
    obtain ⟨y, u, v⟩ := dp o
    exact v (by rw [h y (funext fun a => u _ ⟨Pi.single a 1, mulVec_single_one q a⟩), zero_dotProduct])
  exact ⟨(of L)ᵀ, by rw [show q * (of L)ᵀ = diagonal c from Matrix.ext fun a b => (congrFun (hL b) a).trans (by by_cases e : a = b <;> simp [e]), det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun b _ => c0 b⟩
theorem st_n {k I J : Type} [Field k] [Fintype I] [Fintype J] [DecidableEq I] (q : Matrix I J k⟦X⟧⟦X⟧) (h : ∀ g y z, y ᵥ* q = g • z → ∃ y', y = (g : k⟦X⟧⟦X⟧) • y') : ∃ N, ∀ f ∈ ({C X ^ N, X ^ N} : Set k⟦X⟧⟦X⟧), ∃ L : Matrix J I k⟦X⟧⟦X⟧, q * L = f • 1 := by
  let A : Ideal k⟦X⟧⟦X⟧ := (LinearMap.range ((⟨⟨(q * ·), q.mul_add⟩, q.mul_smul⟩ : Matrix J I _ →ₗ[k⟦X⟧⟦X⟧] Matrix I I _))).comap (LinearMap.toSpanSingleton _ _ 1)
  have : ∀ P : Ideal k⟦X⟧⟦X⟧, A ≤ P → P.IsPrime → ∀ g, P ≠ .span {g} := by
    rintro _ l _ g rfl
    obtain ⟨L, o⟩ := exists_det_mul_ne_zero_of_vecMul_injective (q.map (Ideal.Quotient.mk (.span {g}))) (Ideal.Quotient.mk_surjective.comp_left.forall.2 fun y o => by
      choose z hz using fun a => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((RingHom.map_vecMul _ q y a).trans (congrFun o a)))
      obtain ⟨y, rfl⟩ := h g y z (funext hz)
      exact funext fun a => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨_, rfl⟩))
    choose M hM using fun a b => Ideal.Quotient.mk_surjective (L a b)
    rw [← show (of M).map (Ideal.Quotient.mk _) = L from Matrix.ext hM, ← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at o
    exact o (Ideal.Quotient.eq_zero_iff_mem.2 (l ⟨of M * adjugate (q * of M), (Matrix.mul_assoc _ _ _).symm.trans (mul_adjugate _)⟩))
  have v : ∀ P : Ideal k⟦X⟧⟦X⟧, A ≤ P → P.IsPrime → X ∈ P := fun P l _ => by_contra fun n => by
    obtain ⟨T, e, -, c⟩ := exist_eq_span_eq_ncard_of_X_notMem n (Ideal.span_singleton_generator _) (Set.finite_singleton _)
    obtain ⟨g, rfl⟩ := Set.ncard_eq_one.1 (c.trans (Set.ncard_singleton _))
    exact this P l ‹_› g e
  obtain ⟨a, ha⟩ : X ∈ A.radical := A.radical_eq_sInf ▸ Ideal.mem_sInf.2 fun _ o => v _ o.1 o.2
  obtain ⟨b, hb⟩ : C X ∈ A.radical := A.radical_eq_sInf ▸ Ideal.mem_sInf.2 fun P ⟨l, o⟩ => by_contra fun n => this P l o X (le_antisymm (fun f m => Ideal.mem_span_singleton.2 (X_dvd_iff.2 (by_contra fun z => n (by
    have := sub_mem m (P.mul_mem_right (mk fun p => coeff (p + 1) f) (v P l o))
    rw [sub_eq_of_eq_add' (eq_X_mul_shift_add_const f), ← X_pow_order_mul_divXPowOrder (f := constantCoeff f), map_mul, P.mul_unit_mem_iff_mem ((isUnit_divided_by_X_pow_order z).map C), map_pow] at this
    exact o.mem_of_pow_mem _ this)))) ((Ideal.span_singleton_le_iff_mem _).2 (v P l o)))
  exact ⟨a + b, by rintro _ (rfl | rfl); exacts [A.pow_mem_of_pow_mem hb le_add_self, A.pow_mem_of_pow_mem ha le_self_add]⟩
theorem st_of (sf : SaturatedStableFree) : ST := by
  intro k _ _ _ α β r a0 μ S h
  obtain ⟨s, ν, p, p1, p2, p3⟩ := sf k α β r a0 μ S h
  obtain ⟨T, hT⟩ : ∃ T : Submodule (PolynomialPowerSeries k⟦X⟧) _, ∀ y, y ∈ T ↔ ∀ x ∈ S, y ⬝ᵥ x = 0 := ⟨⨅ x ∈ S, LinearMap.ker ((dotProductBilin (PolynomialPowerSeries k⟦X⟧) (PolynomialPowerSeries k⟦X⟧)).flip x), by simp⟩
  have sa : ∀ y (f : PolynomialPowerSeries k⟦X⟧), f ≠ 0 → f • y ∈ T → y ∈ T := fun y f f0 o => (hT y).2 fun x m => by simpa [f0] using (hT _).1 o x m
  obtain ⟨t, ω, q, q1, q2, q3⟩ := sf k α β r a0 (-μ) T fun y => ⟨sa y, fun o => (hT _).2 fun x m => by
    have := ((map_sum (DL α β) _ _).symm.trans ((congrArg _ ((hT _).1 o x m)).trans (map_zero _))).trans ((hT _).1 o _ ((h x).2 m)).symm
    rw [← sub_eq_zero, dotProduct, ← Finset.sum_sub_distrib] at this
    exact (Finset.sum_congr rfl fun a _ => by simp only [show ∀ f, DL α β f = D0 α β f from fun _ => rfl, D0_mul, Pi.neg_apply, Algebra.smul_def, map_neg]; ring).trans this⟩
  have qi : ∀ y, y ᵥ* qᵀ = 0 → y = 0 := fun y o => q2 (by rw [← vecMul_transpose, o, mulVec_zero])
  have qT : ∀ y, y ∈ T ↔ ∃ y', y = y' ᵥ* qᵀ := fun y => by simp [q3, vecMul_transpose, eq_comm]
  have q4 : IsWeightZeroMatrix α β (-ω) μ qᵀ := fun b a i n j o => (q1 a b i n j o).imp_right fun e => by simp only [Pi.neg_apply] at e ⊢; linear_combination e
  generalize qᵀ = Q at qi qT q4
  have kq : ∀ x, x ∈ S ↔ Q *ᵥ x = 0 := fun x => ⟨fun m => funext fun b => (hT _).1 ((qT _).2 ⟨Pi.single b 1, (single_one_vecMul b Q).symm⟩) x m, fun o => by_contra fun n => by
    obtain ⟨y, a, b⟩ := dp fun f f0 m => n ((h x).1 f f0 m)
    obtain ⟨y, rfl⟩ := (qT y).1 ((hT y).2 a)
    exact b (by rw [← dotProduct_mulVec, o, dotProduct_zero])⟩
  obtain ⟨N, hN⟩ := st_n (Q.map ev) fun g y z o => by
    replace o : (io ∘ y) ᵥ* Q = io g • io ∘ z := funext fun a => (congrArg (vecMul _ · a) q4.io.symm).trans ((RingHom.map_vecMul io _ y a).symm.trans ((congrArg (io <| · a) o).trans (map_mul _ _ _)))
    obtain rfl | g0 := eq_or_ne g 0
    · exact ⟨0, funext fun a => by simpa [eval_inclusion_eq_self] using congrArg (ev <| · a) (qi _ (o.trans (by simp)))⟩
    obtain ⟨y', e⟩ := (qT _).1 (sa _ _ (fun z => g0 (by simpa [eval_inclusion_eq_self] using congrArg ev z)) ((qT _).2 ⟨_, o.symm⟩))
    exact ⟨ev ∘ y', funext fun a => by simpa [eval_inclusion_eq_self] using congrArg (ev <| · a) (sub_eq_zero.1 (qi (io ∘ y - io g • y') (by rw [sub_vecMul, o, e, smul_vecMul, sub_self])))⟩
  refine ⟨s, t, N + N, ν, -ω, p, Q, p1, q4, p2, p3, Submodule.ext kq, fun y o => ?_, fun y o => (qT y).1 ((hT y).2 (by rw [p3]; rintro _ ⟨x, rfl⟩; exact (dotProduct_mulVec _ _ _).trans (by rw [o, zero_dotProduct]))), fun ⟨S', c⟩ y => ?_⟩
  · choose a b e using fun c => or_two (o c)
    have : ∀ f ∈ ({C X ^ N, X ^ N} : Set k⟦X⟧⟦X⟧), ∀ a, ∃ x, Q *ᵥ x = io f • a := fun f m a => (hN f m).elim fun L w => ⟨L.map io *ᵥ a, by
      rw [mulVec_mulVec, ← q4.io, ← Matrix.map_mul, w, smul_one_eq_diagonal, diagonal_map (map_zero _), ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]⟩
    obtain ⟨⟨x, u⟩, x', u'⟩ := And.intro (this _ (.inl rfl) a) (this _ (.inr rfl) b)
    exact ⟨x + x', by rw [mulVec_add, u, u']; exact (funext e).symm⟩
  obtain ⟨π, a, b⟩ : ∃ π : Module.End (PolynomialPowerSeries k⟦X⟧) _, (∀ x ∈ S, π x = 0) ∧ ∀ x, x - π x ∈ S := ⟨1 - S.subtype ∘ₗ S.projectionOnto S' c, fun x m => sub_eq_zero.2 (congrArg Subtype.val (S.projectionOnto_apply_left c ⟨x, m⟩)).symm, fun x => by simp⟩
  choose Y hY using fun i => (qT (LinearMap.toMatrix' π i)).1 ((hT _).2 fun x m => (congrFun (LinearMap.toMatrix'_mulVec π x) i).trans (congrFun (a x m) i))
  have : (Q * of Y - 1) * Q = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, ← show LinearMap.toMatrix' π = of Y * Q from funext hY, Matrix.one_mul, sub_eq_zero]
    exact toLin'.injective (LinearMap.ext fun x => by simpa [← mulVec_mulVec, mulVec_sub, sub_eq_zero, eq_comm] using (kq _).1 (b x))
  exact ⟨of Y *ᵥ y, by rw [mulVec_mulVec, sub_eq_zero.1 (funext fun i => qi _ (congrFun this i) : Q * of Y - 1 = 0), one_mulVec]⟩
end ProPGrothendieck.SO.P
