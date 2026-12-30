import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.MovingCusp.InnerAction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open IntermediateField ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q}
  (mk : ProPGrothendieck.IsProPPuncturedSphereGroup p x) (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {κ : Type} [Field κ] [Algebra k κ] [IsAlgClosure k κ] {ξ : ℕ → κ} {b : Fin n → k} (S : MarkedPuncturedLine p x ξ b)
  (inf : ∃ s : S.Ω ≃ₐ[S.M] S.Ω, ¬ IsOfFinOrder (ck p s))
include mk hP inf
theorem surjective_and_ker_eq_of_Km {ζ : ℕ → S.Ω} (ep : IsCompatiblePrimitiveRootSystem₄ p ζ) (D : (S.Ω ≃ₐ[S.M] S.Ω) → MulAut Q) (st : ∀ s, PreservesMarks p x (D s) (ck p s)) {g : Ge S.M →* Q} (g1 : Continuous g)
    (eqv : ∀ (s : S.Ω ≃ₐ[S.M] S.Ω) (u v : Ge S.M), v.1 = s * u.1 * s⁻¹ → g v = D s (g u))
    (km : ∀ j k' l, IsMarkDifferenceCharacter p x j k' l → ∃ (c : k) (r : ℕ → S.Ω), c ≠ 0 ∧ (∀ m, r m ^ p ^ m = (S.z - algebraMap k _ (b j)) / (S.z - algebraMap k _ (b k')) * algebraMap k _ c) ∧
      ∀ u, Km p ζ (l (g u)).toAdd u.1 r) : Function.Surjective g ∧ g.ker = S.h.ker := by
  have : CharZero S.Ω := charZero_of_injective_algebraMap (algebraMap k S.Ω).injective
  obtain ⟨r1, r2, r3, -, r5⟩ := (rootsOfUnity_holds p _).2 ζ ep
  have ep' : IsCompatiblePrimitiveRootSystem₄ p fun m => S.θ (ξ m) := S.ep.map S.θ.toRingHom
  obtain ⟨la, r3, -⟩ := r3 (fun m => S.θ (ξ m)) (IsPrimitiveRoot.one_right_iff.1 (pow_zero p ▸ (ep' 0).1)) fun m => (ep' m).2
  have pp := fun m => pow_pos (Fact.out : p.Prime).pos m
  have z0 : ∀ c, S.z.1 - algebraMap k _ c ≠ 0 := fun c e => S.tr (isAlgebraic_iff.2 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c))
  have lin : ∀ j k' l, IsMarkDifferenceCharacter p x j k' l → ∀ u, (l (g u)).toAdd = la * (l (S.h u)).toAdd := fun j k' l f u => by
    obtain ⟨c, r, c0, e, h⟩ := km j k' l f
    replace c0 := (map_ne_zero (algebraMap k S.Ω)).2 c0
    choose ρ h1 using fun m => IsAlgClosed.exists_pow_nat_eq (algebraMap k S.Ω c) (pp m)
    have ρ0 : ∀ m, ρ m ≠ 0 := fun m o => c0 (by rw [← h1 m, o, zero_pow (pp m).ne'])
    refine hasKummerValue_unique ep (fun m o => mul_ne_zero (div_ne_zero (z0 _) (z0 _)) c0 (by rw [← e m, o, zero_pow (pp m).ne'])) (h u) fun m => ?_
    have := (kq_holds p Q n x mk hP k _ _ _ S).1 j k' l f (fun m => r m / ρ m) (fun m => by rw [div_pow, e, h1, mul_div_cancel_right₀ _ c0]) u m
    rw [map_div₀, (hs_mem _).1 u.2 (ρ m) (.of_pow (pp m) (h1 m ▸ isAlgebraic_algebraMap c)), ← mul_div_assoc, div_left_inj' (ρ0 m)] at this
    rw [(r2 m _ _).2, ← r3]
    exact this
  have wt : ∀ w : S.M, k⟮w.1⟯ = S.M → Transcendental k w → ∀ (c : S.Ω) (U : ValuationSubring S.Ω), IsAlgebraic k c → IsPlaceTrivialOnConstants k U → U.valuation (w - c) < 1 → ∃ s : Ge S.M, FinitelyGeneratedFields.In U s.1 ∧ MovesRootsByKummerValue p ζ 1 s.1 (w - c) ∧
      ((∀ j k l, IsMarkDifferenceCharacter p x j k l → l (g s) = 1) → ∀ s' : Ge S.M, FinitelyGeneratedFields.In U s'.1 → g s' = 1) ∧ ∀ i, (∀ j k l, IsMarkDifferenceCharacter p x j k l → l (g s) = l (x i)) → IsConj (g s) (x i) := fun w w1 w2 c U al u1 u2 => by
    obtain ⟨s, u, t, s1, s2, -, t1, t2, t3⟩ := exists_generator_In_Pz_ck inf ep w1 w2 al u1 u2
    obtain ⟨a, b⟩ := t3 Q hP g g1
    obtain ⟨c2, c3⟩ := cj_holds₂ p Q n x mk hP _ _ (g s) 1 (st t) t1 (by simpa [eqv t s u t2] using a)
    exact ⟨s, s1, s2, fun h => b (c2 h), c3⟩
  have k1 : S.h.ker ≤ g.ker := S.hk.le.trans (Nu_le_ker hP g1 fun U u1 u2 => by
    obtain ⟨w, w1, w2, c, al, u3⟩ := exists_generator_valuation_sub_algebraic_lt_one ep S.gen S.tr u1
    obtain ⟨s0, s1, -, s3, -⟩ := wt w w1 w2 c U al u1 u3
    exact s3 fun j k l f => by simpa [show S.h s0 = 1 from S.hk.ge (Subgroup.mem_sInf.2 fun Y y => y.2.2.2 U u1 u2 s0 s1)] using lin j k l f s0)
  choose U s u1 u2 u3 u4 u5 using S.can
  choose t t1 t2 t3 t4 using fun i => wt S.z S.gen S.tr _ (U i) (isAlgebraic_algebraMap (b i)) (u1 i) (u2 i)
  replace t4 : ∀ i, IsConj (g (t i)) (x i) := fun i => t4 i i fun j k' l f => Multiplicative.toAdd.injective (by
    rw [lin j k' l f, ← u4 i]
    exact (toAdd_eq_mul_of_padicPow ((((ti_holds₂ p k S.Ω S.M S.z _ S.gen S.tr ep).2.2 _ (isAlgebraic_algebraMap (b i))).2 (U i) (u1 i) (u2 i)).2.2 Q hP S.h S.hc (t i) (s i) la (t1 i) (u3 i) (t2 i)
      fun m y o => by rw [← r3]; exact u5 i m y o) f.1).symm)
  have := compactSpace_Ge S.M
  have gs : Function.Surjective g := MonoidHom.range_eq_top.1 (eq_top_of_isClosed_of_conj_marks_mem mk hP (isCompact_range g1).isClosed fun i => ⟨_, ⟨_, rfl⟩, t4 i⟩)
  obtain ⟨β, β1, β2⟩ := hs_via (.id Q) S.h g continuous_id S.hc g1 S.hs k1
  have β3 := hopfian_injective_of_continuous_surjective mk hP β1 (gs.forall.2 fun u => ⟨S.h u, β2 (S.h u) u rfl⟩)
  exact ⟨gs, le_antisymm (fun u m => MonoidHom.mem_ker.2 (β3 ((β2 (S.h u) u rfl).trans ((MonoidHom.mem_ker.1 m).trans β.map_one.symm)))) k1⟩
omit inf [IsAlgClosure k κ] [CharZero k] in
theorem exists_continuous_bijective_map_generators {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] {y : Fin n → R}
    (my : ProPGrothendieck.IsProPPuncturedSphereGroup p y) (hR : ∀ U : OpenSubgroup R, ∃ e, U.toSubgroup.index = p ^ e) : ∃ t : Q →* R, Continuous t ∧ Function.Bijective t ∧ ∀ i, t (x i) = y i := by
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := (MarkedLine.marksGenerate_holds p Q n x mk hP).2 R hR y my.2.1
  obtain ⟨u, ⟨u1, u2⟩, -⟩ := (MarkedLine.marksGenerate_holds p R n y my hR).2 Q hP x mk.2.1
  have a := ((MarkedLine.marksGenerate_holds p Q n x mk hP).2 Q hP x mk.2.1).unique (y₁ := u.comp t) (y₂ := .id Q) ⟨u1.comp t1, (congrArg (u ∘ ·) t2).trans u2⟩ ⟨continuous_id, rfl⟩
  have b := ((MarkedLine.marksGenerate_holds p R n y my hR).2 R hR y my.2.1).unique (y₁ := t.comp u) (y₂ := .id R) ⟨t1.comp u1, (congrArg (t ∘ ·) u2).trans t2⟩ ⟨continuous_id, rfl⟩
  exact ⟨t, t1, Function.bijective_iff_has_inverse.2 ⟨u, DFunLike.congr_fun a, DFunLike.congr_fun b⟩, congrFun t2⟩
omit mk hP inf [IsAlgClosure k κ] [CharZero k] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
abbrev remarkedLine {R : Type} [Group R] [TopologicalSpace R] {y : Fin n → R} (t : Q →* R) (t1 : Continuous t) (t2 : Function.Bijective t) (t3 : ∀ i, t (x i) = y i) : MarkedPuncturedLine p y ξ b :=
  ⟨S.Ω, S.M, S.z, S.θ, t.comp S.h, S.ep, S.inj, S.gen, S.tr, t1.comp S.hc, t2.2.comp S.hs, by rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff t).2 t2.1, ← S.hk]; rfl,
    fun i => let ⟨V, s, a, b, c, d, e⟩ := S.can i; ⟨V, s, a, b, c, (congrArg t d).trans (t3 i), e⟩⟩
end ProPGrothendieck.CuspidalExtension
