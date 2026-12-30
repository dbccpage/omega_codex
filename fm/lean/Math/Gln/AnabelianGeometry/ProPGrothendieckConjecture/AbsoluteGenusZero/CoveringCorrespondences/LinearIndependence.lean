import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.AlgebraicConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.NormalisedCoordinate.DivisorCharacter

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem li_of_kummer_cover_of_three_le_finrank (hf : WeightOneMapsAreForms) (fm : OneFormForTwoPoles) : ForAllCoveringRepresentations fun p _ F _ _ _ u y π d m V _ _ _ _ => ∀ (N : ℕ) (c : Fin (N + 1) ↪ Qb p) (e : Option (Fin (N + 1)) → ℤ), ∑ i, e i = 0 → (∀ i, e i ≠ 0 ∧ |e i| < p ^ (m + 1)) → {i | e i < 0}.ncard = 2 →
    y ^ p ^ (m + 1) = ∏ t, (u - algebraMap _ F (c t)) ^ e (some t) → 3 ≤ finrank ℚ_[p] V → DeckEigenspaceIsLine y π d m := by
  intro p _ F _ _ _ k u y π d m V _ _ ι g h nw N c e a b n hy r
  obtain ⟨f, f0, hf'⟩ := fm p F k u y π d m V ι g h nw N c e a b n hy
  obtain ⟨ω, bj, hω⟩ := hf p F k u y π d m V ι g h nw r
  obtain ⟨-, -, -, -, d1, y0, -, ζ, z, dy⟩ := id h
  have z' := z.map_of_injective (algebraMap k (Qb p)).injective
  have z0 := z'.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have q : ∀ w ∈ WeightOneMaps y π, CarriesFunctionTo d w ((algebraMap k (Qb p) ζ)⁻¹ • w) ↔ d (ω w * y) = ω w * y := fun w o => by
    obtain ⟨w', o', mv, e⟩ := (hω w o).2 d d1
    have s := (hω w o).1 (algebraMap k (Qb p) ζ)⁻¹
    rw [map_mul, dy, ← mul_assoc, mul_left_inj' y0, ← e, mul_comm, show algebraMap k F ζ * ω w' = algebraMap k (Qb p) ζ • ω w' from (Algebra.smul_def _ _).symm, ← eq_inv_smul_iff₀ z0, ← s.2]
    exact ⟨fun x => congrArg ω (transport_unique₂ h d mv x), fun x => bj.injOn o' s.1 x ▸ mv⟩
  obtain ⟨w, o, rfl⟩ := bj.surjOn ((hf' f).2 ⟨1, (one_smul _ _).symm⟩).1
  refine ⟨_, z'.inv, w, fun x => f0 (by simpa [x] using ((hω w o).1 0).2), fun w' => ⟨fun x => ?_, ?_⟩⟩
  · exact ((hf' _).1 ⟨bj.mapsTo x.1, (q _ x.1).1 x.2⟩).imp fun c e => bj.injOn x.1 ((hω w o).1 c).1 (e.trans ((hω w o).1 c).2.symm)
  · rintro ⟨c, rfl⟩
    exact ⟨((hω w o).1 c).1, (q _ ((hω w o).1 c).1).2 ((hf' _).2 ⟨c, ((hω w o).1 c).2⟩).2⟩
theorem curve_congr_of_eq {k F : Type} [Field k] [Field F] [Algebra k F] {A B : IntermediateField k F} (e : A = B) (h : Cv A ∅) : Cv B ∅ := e ▸ h
theorem pow_mem_adjoin_and_ne_zero_of_kummer {Q K F I : Type} [Field Q] [Field K] [Field F] [Algebra Q K] [Algebra K F] [Fintype I] {k : IntermediateField Q K} {u y : F} {c : I → K} {e : I → ℤ} {n : ℕ} (ck : ∀ i, c i ∈ k) (n0 : n ≠ 0)
    (tr : Algebra.trdeg K K⟮u, y⟯ = 1) (hy : y ^ n = ∏ t, (u - algebraMap _ F (c t)) ^ e t) : y ^ n ∈ k⟮u⟯ ∧ y ≠ 0 := by
  refine ⟨hy ▸ prod_mem fun t _ => zpow_mem (sub_mem (mem_adjoin_simple_self _ _) (k⟮u⟯.algebraMap_mem ⟨_, ck t⟩)) _, ?_⟩
  rintro rfl
  rw [zero_pow n0, eq_comm, Finset.prod_eq_zero_iff] at hy
  obtain ⟨t, -, x⟩ := hy
  refine transcendental_of_trdeg_one_le_adjoin (x := u) tr (adjoin_le_iff.2 ?_) (by rw [sub_eq_zero.1 (eq_zero_of_zpow_eq_zero x)]; exact isAlgebraic_algebraMap _)
  rintro _ (rfl | rfl)
  exacts [mem_adjoin_simple_self _ _, zero_mem _]
theorem auxiliary_lemma_of (v0 : V0) (rk : KummerCoveringRankBound) (ta : TA) (hf : WeightOneMapsAreForms) (fm : OneFormForTwoPoles) (cd : CommutantIsField) (j0 : J0) (j2 : J2) : LL := by
  intro lg p _ p2 N c e z s0 e0 n2 _ hz _
  have pp : p.Prime := Fact.out
  obtain _ | N := N
  · have u : {i | e i < 0} = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [n2, Set.ncard_univ])
    exact absurd s0 (Finset.sum_neg (fun i _ => (u.ge trivial :)) Finset.univ_nonempty).ne
  have t₁ := ta p N c (fun i => e (some i)) z (fun x => e0 (some 0) (congrFun x 0)) hz
  have t₂ : ∀ᶠ m in atTop, 1 ≤ m ∧ ∀ i, (e i).natAbs ≤ m := (eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_ge_atTop (e i).natAbs)
  have t₃ : ∀ Q : ℕ → Prop, (∀ᶠ m in atTop, Q (m + 1)) → ∀ᶠ m in atTop, Q m := fun Q h => map_add_atTop_eq_nat 1 ▸ eventually_map.2 h
  apply t₃
  filter_upwards [t₁, t₂] with m ta t₂
  obtain ⟨m1, lt⟩ := t₂
  rintro k _ ζ θ fd ck pz pθ rfl hI F _ _ _ u y Y d π' τ η hY cv hy pd dy sy
  suffices ∀ (H : Type) [AddCommGroup H] [Module ℂ_[p] H] (j : H →ₗ[ℂ_[p]] CurveHomProduct p Y) (η : GaloisGroupOverLine k u →* End ℂ_[p] H), Function.Injective j → j.range = (τ d).eigenspace θ →
      (∀ γ, IsCurvePermutingAction Y (π' γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, j (η γ l) = τ γ (j l)) → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω') ε B, IsCurveMotiveRealization C π' η (Subfield.closure {θ}) ε B →
        ∀ g s ρ σ s' ρ' (M : End ℂ_[p] H), IsCurvePermutingAction Y g 1 s ρ → Commute ρ (τ d) → IsCurvePermutingAction C g σ s' ρ' → Commute ε ρ' → (∀ T ∈ B, T ∘ₗ M = ρ' ∘ₗ T) → ∃ x : ℂ_[p], ∀ l, ρ (j l) = x • j (M l) from
    this _ (Submodule.subtype _) η Subtype.val_injective (Submodule.range_subtype _) sy
  clear sy η
  intro H _ _ j η ji jr sy
  obtain ⟨⟨π, hπ⟩, v0⟩ := v0 p F k u y
  have eπ : π' = fun γ x => π γ x := funext fun γ => funext fun x => (algebraMap (Qb p) F).injective ((((sy γ).1 0).1 x).symm.trans (hπ γ x))
  subst eπ
  have cv' : Cv (Qb p)⟮u, y⟯ ∅ := curve_congr_of_eq hY cv
  obtain ⟨mem, y0⟩ := pow_mem_adjoin_and_ne_zero_of_kummer ck (pow_ne_zero _ pp.ne_zero) cv'.2.1 hy
  have h : IsCyclicCoveringOfLine y π d m := ⟨p2, fd, cv', hπ, AlgEquiv.ext (congrFun pd), y0, mem, ζ, pz, dy⟩
  obtain ⟨lf, V, _, _, ι, g, nw⟩ := v0 π d m h
  have up : ∀ s : Qb p ≃ₐ[k] Qb p, ∃ γ, ∀ x, π γ x = s x := fun s => (lf (s.restrictScalars _) fun x o => s.commutes ⟨x, o⟩).imp fun γ o x => DFunLike.congr_fun o.1 x
  obtain ⟨r, si, ce, ag⟩ := lg p F k u y π d m V ι g h nw _ (rk p F k u y π d m V ι g h nw _ c _ hy) (ta F k u y π d h ck hy fun i j => ⟨by
    obtain ⟨s, a, b⟩ := (hI i j).1
    obtain ⟨γ, o⟩ := up s
    exact ⟨γ, fun x n => o x ▸ a x n, (o _).trans b⟩, fun n => by
    obtain ⟨s, a, b, w, x, x'⟩ := (hI i j).2 n
    obtain ⟨γ, o⟩ := up s
    exact ⟨γ, fun x n => o x ▸ a x n, fun t => (o _).trans (b t), w, x, o _ ▸ x'⟩⟩)
  have p3 : 3 ≤ p := pp.two_le.lt_of_ne p2.symm
  have li := li_of_kummer_cover_of_three_le_finrank hf fm p F k u y π d m V ι g h nw _ c e s0 (fun i => ⟨e0 i, by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Nat.le_succ_of_le (lt i)).trans_lt (Nat.lt_pow_self pp.one_lt)⟩) n2 hy
    (r ▸ (p3.trans (Nat.le_self_pow (by omega) p)).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ N.succ_pos)))
  have ce := fun U => ce U (cd p F k u y π d m V ι g h nw si li U)
  exact ⟨(j0 p F k u y π d m V ι g h nw Y θ τ H j η ji jr hY pθ sy si ce).1, fun Ω' _ _ _ r C ε B mo g' s ρ σ s' ρ' M a b c _ =>
    j2 p F k u y π d m V ι g h nw Y θ τ H j η ji jr hY pθ sy si ce ag Ω' r C ε B mo g' s ρ σ s' ρ' M a b c⟩
end ProPGrothendieck.AbsoluteGenusZero.N
