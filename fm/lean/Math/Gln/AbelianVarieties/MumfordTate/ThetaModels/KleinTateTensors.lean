import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.RationalUniform
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.HodgeFormCriterion

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem cpt_periodic (Θ : Klein K n g ι Rel) {N : ℕ} (hN : N ≠ 0) (i) (m l : Fin n → ℤ) :
    bsysT Θ (Θ.θ i) (rq N (m + (8 * N ^ 2) • l)) 0 = bsysT Θ (Θ.θ i) (rq N m) 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : rq N (m + (8 * N ^ 2) • l) = rq N m + zc (8 • (N • l)) := by
    funext a
    simp only [rq, zc, Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨ε, -, h2, h3⟩ := twistedTranslate_theta_quasiperiodic Θ i (8 • (N • l))
  rw [h1, h3, h2 (fun a => by simp), one_mul]
  have h2 : IntMatrixBilinearForm Θ.E (rq N m) (zc (8 • N • l)) = 8 * ((∑ a, ∑ c, m a * Θ.E a c * l c : ℤ) : ℂ) := by
    simp only [IntMatrixBilinearForm, rq, zc, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    field_simp
  rw [h2]
  have h3 : exp (Real.pi * I * (8 * ((∑ a, ∑ c, m a * Θ.E a c * l c : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨4 * ∑ a, ∑ c, m a * Θ.E a c * l c, by push_cast; ring⟩
  rw [h3, one_mul]

theorem Klein.size [NumberField K] (Θ : Klein K n g ι Rel) : ∃ (δ : ℕ) (H : ℝ), δ ≠ 0 ∧
    ∀ N : ℕ, N ≠ 0 → ∀ m i, IsSmallAlgebraicInteger H (δ * bsysT Θ (Θ.θ i) (rq N m) 0) := by
  choose B hB using exists_klein_additionFormula Θ
  choose Nu hNu using Θ.null
  have fe0 : ∀ i j x x', bsysT Θ (Θ.θ i) (x + x') 0 * bsysT Θ (Θ.θ j) (x - x') 0
      = ∑ p, ∑ q, ∑ r, ∑ s, (B i j p q r s : ℂ) * (bsysT Θ (Θ.θ p) x 0 * bsysT Θ (Θ.θ q) x 0 *
        (bsysT Θ (Θ.θ r) x' 0 * bsysT Θ (Θ.θ s) x' 0)) := by
    intro i j x x'
    have e : bsysF Θ (x + x') 0 + bsysF Θ (x - x') 0
        = bsysF Θ x 0 + bsysF Θ x 0 + (bsysF Θ x' 0 + bsysF Θ x' 0) := by
      simp only [bsysF, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
        dotProduct_sub, dotProduct_zero]
      ring
    have e' := congrArg exp e
    simp only [exp_add] at e'
    simp only [bsysT, add_zero]
    rw [mul_mul_mul_comm, e', mulVec_add, mulVec_sub, hB]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have nu0 : ∀ i x, bsysT Θ (Θ.θ i) x 0 ^ 4 = ∑ p, (Nu i p : ℂ) * bsysT Θ (Θ.θ p) (x + x) 0 := by
    intro i x
    have e : bsysF Θ (x + x) 0 = (4 : ℕ) * bsysF Θ x 0 := by
      simp only [bsysF, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_zero]
      push_cast; ring
    simp only [bsysT, add_zero]
    rw [mul_pow, hNu, e, exp_nat_mul, mulVec_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have nz : ∀ x, ∃ i, bsysT Θ (Θ.θ i) x 0 ≠ 0 := fun x =>
    (Θ.nz _).imp fun i h => mul_ne_zero (exp_ne_zero _) h
  have fin : ∀ {N : ℕ}, N ≠ 0 → ∀ i, (Set.range fun m => bsysT Θ (Θ.θ i) (rq N m) 0).Finite :=
    fun {N} hN i => size_finite (M := 8 * N ^ 2) (by positivity) _ fun x l =>
      cpt_periodic Θ hN i x l
  have alg : ∀ {N : ℕ}, N ≠ 0 → ∀ i m, IsIntegral ℚ (bsysT Θ (Θ.θ i) (rq N m) 0) := by
    intro N hN i m
    have : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
    refine isIntegral_trans _ (orbit_deg (F := K) (fin hN i).toFinset fun γ => ?_).1
    obtain ⟨U, -, h2, -⟩ := Θ.law γ.toRingEquiv (fun z hz => γ.commutes ⟨z, hz⟩) N hN
    rw [Set.Finite.mem_toFinset]
    refine ⟨U *ᵥ m, ?_⟩
    simp only [bsysT, bsysF, dotProduct_zero, sub_zero, add_zero]
    exact (h2 m i).symm
  obtain ⟨e, he⟩ := size_core ι
  obtain ⟨j, hj⟩ := nz 0
  have hK : ∀ z : K, IsAlgebraic ℚ (z : ℂ) := fun z =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) z).map K.val).isAlgebraic
  have h0 : IsAlgebraic ℚ (bsysT Θ (Θ.θ j) 0 0) := by
    have := (alg one_ne_zero j 0).isAlgebraic
    rwa [rationalVector_zero] at this
  obtain ⟨D, A, hD, hA, hs⟩ := exists_common_denominator_small_family
    (J := (ι × ι × ι × ι × ι × ι) ⊕ (ι × ι) ⊕ Unit)
    (x := Sum.elim (fun a => (B a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 : ℂ))
      (Sum.elim (fun a => (Nu a.1 a.2 : ℂ)) fun _ => (bsysT Θ (Θ.θ j) 0 0)⁻¹))
    (by
      rintro (a | a | a)
      exacts [hK _, hK _, h0.inv])
  refine ⟨D ^ e, D ^ e * (2 * A) ^ e, by positivity, fun N hN m i => ?_⟩
  let S : Set ℂ := ⋃ p : ι, Set.range fun m => bsysT Θ (Θ.θ p) (rq N m) 0
  have hS : Finite S := Set.finite_iUnion fun p => fin hN p
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (by
      intro z hz
      obtain ⟨p, m, rfl⟩ := Set.mem_iUnion.1 hz
      exact alg hN _ _)
  let F : IntermediateField ℚ ℂ := K ⊔ IntermediateField.adjoin ℚ S
  have f2 : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  have : NumberField F := ⟨⟩
  have mK : ∀ z : K, (z : ℂ) ∈ F := fun z => (le_sup_left : K ≤ F) z.2
  have mS : ∀ i m, bsysT Θ (Θ.θ i) (rq N m) 0 ∈ F := fun i m =>
    (le_sup_right : _ ≤ F) (IntermediateField.subset_adjoin ℚ S (Set.mem_iUnion.2 ⟨i, m, rfl⟩))
  have hM : 8 * N ^ 2 ≠ 0 := by positivity
  have s0 : IsSmallAlgebraicInteger A ((D : ℂ) * 0) := by
    rw [mul_zero]; exact ⟨isIntegral_zero, fun σ => by simp; linarith⟩
  have h := (he F A D n (8 * N ^ 2) (fun x i => bsysT Θ (Θ.θ i) (rq N x) 0) (fun _ _ => 0)
    (fun _ _ _ _ => 0) (fun i j p q r s => B i j p q r s) (fun i p => Nu i p) j hD hA hM
    (fun x i => mS i x) (fun _ _ => F.zero_mem) (fun _ _ _ _ => F.zero_mem)
    (fun _ _ _ _ _ _ => mK _) (fun _ _ => mK _) (fun _ _ _ _ => s0)
    (fun i j p q r s => hs (.inl (i, j, p, q, r, s)))
    (fun i p => hs (.inr (.inl (i, p)))) (by rwa [rationalVector_zero])
    (by rw [rationalVector_zero]; exact hs (.inr (.inr ()))) (fun _ => s0) (fun x => nz _)
    (fun x l => ⟨by simp only [cpt_periodic Θ hN], rfl⟩) (by simp)
    (fun x i => by rw [rationalVector_add, nu0])
    (fun x x' i j => by rw [rationalVector_add, rationalVector_sub, fe0]) (by simp) m i).1
  convert h using 1
  push_cast; ring

theorem ThetaSystem₂.openKer [NumberField K] (T : ThetaSystem₂ X g ι) : OpenKer X := by
  intro N hN
  let S : Set ℂ := Set.range fun p : Fin n × ι => T.Y p.2 (rq N (Pi.single p.1 1)) 0
  have hS : Finite S := Set.finite_range _
  refine ⟨IntermediateField.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_,
    fun γ h => T.ker_of_fixed γ hN fun a i =>
      h _ (IntermediateField.subset_adjoin ℚ S ⟨(a, i), rfl⟩)⟩
  rintro z ⟨p, rfl⟩
  exact T.size_alg hN none _ _

theorem cpt_zmod {N : ℕ} (hN : N ≠ 0) {a b : ZMod N}
    (h : ∀ (p k : ℕ) (d : p ^ k ∣ N), p.Prime →
      ZMod.castHom d (ZMod (p ^ k)) a = ZMod.castHom d (ZMod (p ^ k)) b) : a = b := by
  have : NeZero N := ⟨hN⟩
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val (a - b), ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp d
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom d (ZMod (p ^ k))),
    ZMod.natCast_zmod_val, map_sub, h p k d hp, sub_self]

theorem fixMod_of_prime_pow {J : Type} [Fintype J] [DecidableEq J] {γ : ℂ ≃ₐ[K] ℂ} {j : ℕ}
    {w : Ten ℤ J n} (h : ∀ p k : ℕ, p.Prime → FixMod X (p ^ k) γ j w) {N : ℕ} (hN : N ≠ 0) :
    FixMod X N γ j w := by
  funext i
  refine cpt_zmod hN fun p k d hp => ?_
  have h1 := congrFun (ev_map (ZMod.castHom d (ZMod (p ^ k))) (fun i => (w i : ZMod N)) (X.r N γ)) i
  have h2 := congrFun (h p k hp) i
  simp only [map_intCast] at h1
  rw [h1, X.rep_castHom_compatible d hN, h2]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_intCast, castHom_character_of_dvd X d hN]

theorem cpt_step (core : CoreStatement) (hn : n ≠ 0) {F : IntermediateField ℚ ℂ} [NumberField F]
    (hle : K ≤ F) (hI : I ∈ F) (Θ : Klein F n g ι fun σ N U => ∀ γ : ℂ ≃ₐ[K] ℂ, γ.toRingEquiv = σ →
      U.map (Int.cast : ℤ → ZMod N) = X.r N γ) (hJ : Θ.Jets) (j : ℕ) :
    ∃ W : Submodule ℚ (Ten ℚ (Fin (2 * j)) n), ∀ p : ℕ, p.Prime → ∀ w : Ten ℤ (Fin (2 * j)) n,
      (fun i => (w i : ℚ)) ∈ W ↔
        ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ F, γ z = z) → ∀ ν, FixMod X (p ^ ν) γ j w := by
  obtain ⟨Y, ⟨T⟩, hrel⟩ := Θ.exists_thetaSystem_of_klein hn hJ
  obtain ⟨W, hW⟩ := span_fixed Y
    (fun l l' hl hl' => core F hI n Y l l' hl hl' (T.torsionData hI hl hl')) j
  refine ⟨W, fun p hp w => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  choose R hR using exists_limit Y p
  have key : ∀ (δ : ℂ ≃ₐ[F] ℂ) (γ : ℂ ≃ₐ[K] ℂ), γ.toRingEquiv = δ.toRingEquiv →
      ((∀ ν, FixMod X (p ^ ν) γ j w) ↔ FormFixed ((R δ).map (↑))
        (((cyclotomicCharacter ℂ p δ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])
        fun i => (w i : ℚ_[p])) := by
    intro δ γ e
    rw [fixMod_iff X (R := R δ) fun ν => by
      obtain ⟨U, h1, h2⟩ := hrel δ (p ^ ν) (pow_ne_zero _ hp.ne_zero)
      rw [hR, ← h2, h1 γ e], e, funext_iff]
    rfl
  rw [← mem_of_mem_padicSpan p, ← SetLike.mem_coe, hW p R hR]
  simp only [Rat.cast_intCast, Set.mem_setOf_eq]
  constructor
  · intro h γ hγ
    exact (key (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun z => hγ z z.2) γ rfl).2 (h _)
  · intro h δ
    exact (key δ (AlgEquiv.ofRingEquiv (f := δ.toRingEquiv) fun z => δ.commutes ⟨z, hle z.2⟩)
      rfl).1 (h _ fun z hz => δ.commutes ⟨z, hz⟩)

theorem cpt_le {J : Type} [Fintype J] {W W' : Submodule ℚ (J → ℚ)}
    (h : ∀ w : J → ℤ, (fun i => (w i : ℚ)) ∈ W → (fun i => (w i : ℚ)) ∈ W') : W ≤ W' := by
  intro x hx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose w hw using hb
  have e : (fun i => (w i : ℚ)) = ((b : ℤ) : ℚ) • x := by
    funext i
    have := hw i
    simpa using this
  have b0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have := h w (e ▸ W.smul_mem _ hx)
  rwa [e, W'.smul_mem_iff b0] at this

theorem Klein.isTate (core : CoreStatement) (hn : n ≠ 0) {F : IntermediateField ℚ ℂ} [NumberField F]
    (hle : K ≤ F) (Θ : Klein F n g ι fun σ N U => ∀ γ : ℂ ≃ₐ[K] ℂ, γ.toRingEquiv = σ →
      U.map (Int.cast : ℤ → ZMod N) = X.r N γ) (j : ℕ) :
    ∃ W : Submodule ℚ (Ten ℚ (Fin (2 * j)) n), IsTate X j W := by
  obtain ⟨K₁, nf, Θ₁, h₁, hJ⟩ := Θ.exists_jets
  let S : Set (Submodule ℚ (Ten ℚ (Fin (2 * j)) n)) := {W | ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ K₁ ≤ L ∧ I ∈ L ∧ ∀ p : ℕ, p.Prime → ∀ w : Ten ℤ (Fin (2 * j)) n,
      (fun i => (w i : ℚ)) ∈ W ↔
        ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ L, γ z = z) → ∀ ν, FixMod X (p ^ ν) γ j w}
  have step : ∀ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L → K₁ ≤ L → I ∈ L →
      ∃ W : Submodule ℚ (Ten ℚ (Fin (2 * j)) n), ∀ p : ℕ, p.Prime → ∀ w : Ten ℤ (Fin (2 * j)) n,
      (fun i => (w i : ℚ)) ∈ W ↔
        ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ L, γ z = z) → ∀ ν, FixMod X (p ^ ν) γ j w := by
    intro L hL h hI
    haveI : NumberField L := { to_finiteDimensional := hL }
    obtain ⟨Θ', -, -, -, -, hj⟩ := Θ₁.extend h
    exact cpt_step core hn (hle.trans (h₁.trans h)) hI Θ' (hj hJ) j
  have hS : S.Nonempty := by
    have hi : IsIntegral ℚ I := by
      refine IsIntegral.of_pow two_pos ?_
      rw [I_sq]; exact isIntegral_one.neg
    haveI := IntermediateField.adjoin.finiteDimensional hi
    have hI : I ∈ K₁ ⊔ IntermediateField.adjoin ℚ {I} :=
      (le_sup_right : _ ≤ K₁ ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ I)
    obtain ⟨W, hW⟩ := step _ (IntermediateField.finiteDimensional_sup _ _) le_sup_left hI
    exact ⟨W, _, IntermediateField.finiteDimensional_sup _ _, le_sup_left, hI, hW⟩
  obtain ⟨W, ⟨F₀, hF₀, h0, hI, hW⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance S hS
  refine ⟨W, ⟨F₀, hF₀, fun γ hγ w hw N hN =>
    fixMod_of_prime_pow (fun p k hp => (hW p hp w).1 hw γ hγ k) hN⟩, ?_⟩
  rintro p hp w ⟨L, hL, hw⟩
  have hI' : I ∈ F₀ ⊔ L := (le_sup_left : _ ≤ F₀ ⊔ L) hI
  obtain ⟨W', hW'⟩ := step _ (IntermediateField.finiteDimensional_sup F₀ L)
    (h0.trans le_sup_left) hI'
  have h2 : W ≤ W' := cpt_le fun v hv => (hW' p hp v).2 fun γ hγ =>
    (hW p hp v).1 hv γ fun z hz => hγ z ((le_sup_left : _ ≤ F₀ ⊔ L) hz)
  rw [h2.eq_of_not_lt (hmax W'
    ⟨_, IntermediateField.finiteDimensional_sup F₀ L, h0.trans le_sup_left, hI', hW'⟩)]
  exact (hW' p hp w).2 fun γ hγ => hw γ fun z hz => hγ z ((le_sup_right : _ ≤ F₀ ⊔ L) hz)

end MumfordTateTateForms
