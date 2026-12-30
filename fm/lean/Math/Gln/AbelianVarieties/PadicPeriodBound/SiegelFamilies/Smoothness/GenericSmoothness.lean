import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.NonzeroIdeals

open MvPolynomial Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {L B κ : Type} [CommRing L] [CommRing B] [Algebra L B] [Fintype κ] {g : ℕ} {u : κ → B} {d : Fin g → B →+ B}

theorem generic_smoothness_mul_mem_sq [IsDomain L] [CharZero L] (I : Ideal (MvPolynomial κ L)) [I.IsPrime] (hI : ∀ l, C l ∈ I → l = 0) {f : MvPolynomial κ L} (hf : f ∈ I)
    (h : ∀ j, pderiv j f ∈ I) : ∃ s, s ∉ I ∧ s * f ∈ I ^ 2 := by
  haveI : FaithfulSMul L I.ResidueField := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun l a =>
    hI l (Ideal.algebraMap_residueField_eq_zero.1 ((IsScalarTower.algebraMap_apply L (MvPolynomial κ L) _ l).symm.trans a)))
  letI := FractionRing.liftAlgebra L I.ResidueField
  haveI := FractionRing.isScalarTower_liftAlgebra L I.ResidueField
  haveI : Algebra.EssFiniteType L I.ResidueField := .comp _ (MvPolynomial κ L) _
  haveI : Algebra.EssFiniteType (FractionRing L) I.ResidueField := .of_comp L _ _
  haveI : Algebra.FormallySmooth L (FractionRing L) := .of_isLocalization (nonZeroDivisors L)
  haveI : Algebra.FormallySmooth L I.ResidueField := .comp L (FractionRing L) _
  haveI : Algebra.FormallySmooth (MvPolynomial κ L) (Localization.AtPrime I) := .of_isLocalization I.primeCompl
  haveI : Algebra.FormallySmooth L (Localization.AtPrime I) := .comp L (MvPolynomial κ L) _
  let π := IsScalarTower.toAlgHom L (Localization.AtPrime I) I.ResidueField
  obtain ⟨σ, hσ⟩ := (Algebra.FormallySmooth.iff_split_surjection π IsLocalRing.residue_surjective).1 inferInstance
  let j := IsScalarTower.toAlgHom L (MvPolynomial κ L) (Localization.AtPrime I)
  let φ := (Ideal.Quotient.mkₐ L (RingHom.ker π.toRingHom ^ 2)).comp j
  let ψ := σ.comp (π.comp j)
  have z : ∀ p ∈ I, ψ p = 0 := fun p hp => (congrArg σ (Ideal.algebraMap_residueField_eq_zero.2 hp)).trans (map_zero σ)
  have sqz : RingHom.ker π.kerSquareLift.toRingHom ^ 2 = ⊥ := by rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  have k : ∀ p, φ p - ψ p ∈ RingHom.ker π.kerSquareLift.toRingHom := fun p =>
    (map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun hσ (π (j p))).symm)
  have e := chain ψ.toRingHom (φ.toRingHom.toAddMonoidHom - ψ.toRingHom.toAddMonoidHom) (fun x y => ?_)
    (fun l => sub_eq_zero.2 ((φ.commutes l).trans (ψ.commutes l).symm)) f
  · replace e := e.trans (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (z _ (h j)) _)
    have e2 : j f ∈ RingHom.ker π.toRingHom ^ 2 := Ideal.Quotient.eq_zero_iff_mem.1 ((sub_eq_zero.1 e).trans (z f hf))
    have e3 : RingHom.ker π.toRingHom = I.map (algebraMap _ (Localization.AtPrime I)) :=
      IsLocalRing.ker_residue.trans Localization.AtPrime.map_eq_maximalIdeal.symm
    rw [e3, ← Ideal.map_pow] at e2
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl _ _ _).1 e2
  · have := Ideal.mul_mem_mul (k x) (k y)
    rw [← pow_two, sqz, Ideal.mem_bot] at this
    change φ (x * y) - ψ (x * y) = ψ x * (φ y - ψ y) + ψ y * (φ x - ψ x)
    rw [map_mul, map_mul]
    linear_combination this

theorem J3_ne [IsDomain L] [CharZero L] [IsNoetherianRing L] [IsDomain B] [FaithfulSMul L B] : (J3 L u).map (aeval (R := L) u) ≠ ⊥ := by
  classical
  haveI hP : (GeneratorRelationIdeal L u).IsPrime := RingHom.ker_isPrime _
  let J : Ideal (MvPolynomial κ L) :=
    { carrier := {f | f ∈ GeneratorRelationIdeal L u ∧ gr u f = 0}
      add_mem' := fun a b => ⟨add_mem a.1 b.1, funext fun j => by
        rw [gr, map_add, map_add]; exact (congrArg₂ (· + ·) (congrFun a.2 j) (congrFun b.2 j)).trans (add_zero _)⟩
      zero_mem' := ⟨zero_mem _, funext fun j => by simp [gr]⟩
      smul_mem' := fun c f a => ⟨Ideal.mul_mem_left _ _ a.1, by rw [smul_eq_mul, gr_mul, a.2, show aeval u f = 0 from a.1]; simp⟩ }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian J
  choose! s h1 h2 using fun f (hf : f ∈ J) => generic_smoothness_mul_mem_sq (GeneratorRelationIdeal L u)
    (fun l a => (FaithfulSMul.algebraMap_eq_zero_iff L B).1 ((aeval_C u l).symm.trans a)) hf.1 (congrFun hf.2)
  have m : ∀ f ∈ S, f ∈ J := fun f a => hS ▸ Submodule.subset_span a
  refine (Submodule.ne_bot_iff _).2 ⟨_, Ideal.mem_map_of_mem _ (x := ∏ f ∈ S, s f) fun f a b => ?_, ?_⟩
  · have : f ∈ Submodule.span _ (S : Set (MvPolynomial κ L)) := hS.ge ⟨a, b⟩
    clear a b
    induction this using Submodule.span_induction with
    | mem x hx =>
      rw [← Finset.prod_erase_mul _ _ hx, mul_assoc]
      exact Ideal.mul_mem_left _ _ (h2 x (m x hx))
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul c x _ a => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ a
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f a => h1 f (m f a)

theorem smooth_of [IsNoetherianRing L] (hu : Function.Surjective (aeval (R := L) u)) (hd : ∀ k, IsVerticalDerivation L (d k)) (h1 : S1 (fun k j => d k (u j)) 1)
    (h2 : S2 L u (fun k j => d k (u j)) 1) (h3 : S3 (L := L) u 1) : Algebra.Smooth L B :=
  ⟨fsm hu hd h1 h2 h3, Algebra.FinitePresentation.of_finiteType.1 (.of_surjective _ hu)⟩

theorem core [IsDomain L] [CharZero L] [IsNoetherianRing L] [IsDomain B] [FaithfulSMul L B] (hu : Function.Surjective (aeval (R := L) u))
    (hd : ∀ k, IsVerticalDerivation L (d k)) (hc : ∀ k l x, d k (d l x) = d l (d k x)) (hD : GeneratorDependenceCondition L u g) {s : L} (s0 : s ≠ 0)
    (h1 : S1 (fun k j => d k (u j)) (algebraMap L B s)) {n : ℕ} (D : Fin n → B →+ B) (D' : Fin n → L →+ L) (y : Fin n → L)
    (k1 : ∀ ν, SatisfiesLeibniz id (D ν) ∧ SatisfiesLeibniz id (D' ν) ∧ ∀ l, D ν (algebraMap L B l) = algebraMap L B (D' ν l))
    (k2 : ∀ ν, ∃ γ : Fin g → Fin g → B, ∀ k x, d k (D ν x) = D ν (d k x) + ∑ m, γ k m * d m x)
    (k3 : ∀ ν μ, D' ν (y μ) = if ν = μ then 1 else 0) (k4 : ∀ x : L, IsAlgebraic (Algebra.adjoin ℤ (Set.range y)) x) :
    ∃ m : ℤ, m ≠ 0 ∧ S1 (fun k j => d k (u j)) m ∧ S2 L u (fun k j => d k (u j)) m ∧ S3 (L := L) u m := by
  have s1 : algebraMap L B s ≠ 0 := fun a => s0 ((FaithfulSMul.algebraMap_eq_zero_iff L B).1 a)
  let J := J1 (fun k j => d k (u j)) ⊓ (J2 hu (fun k j => d k (u j)) ⊓ (J3 L u).map (aeval (R := L) u))
  have h0 : J ≠ ⊥ := Ideal.inf_ne_bot_of_ne_bot ((Submodule.ne_bot_iff _).2 ⟨_, h1, s1⟩) (Ideal.inf_ne_bot_of_ne_bot (J2_ne hu hd hD s1 h1) J3_ne)
  obtain ⟨l, l0, hl⟩ := meet' hu hd hD s0 h1 h0 fun k x hx =>
    ⟨J1_st hu hd (hd k).1 0 (fun l x => by simp [hc l k]) hx.1, J2_st hu hd (hd k).hz hx.2.1, J3_st hu (hd k).hz hx.2.2⟩
  obtain ⟨m, m0, hm⟩ := meet (L := ℤ) (B := L) (d := D') (fun ν => ⟨(k1 ν).2.1, fun l => by
      rw [Algebra.algebraMap_eq_smul_one, map_zsmul, (k1 ν).2.1.one, smul_zero]⟩) (fun P hP _ => ⟨y, by
      rw [show (of fun k l => D' k (y l)) = 1 from Matrix.ext fun k l => (k3 k l).trans one_apply.symm, det_one]
      exact (Ideal.ne_top_iff_one _).1 hP.ne_top, fun _ => k4⟩) (J := J.comap (algebraMap L B)) ((Submodule.ne_bot_iff _).2 ⟨l, hl, l0⟩)
    fun ν x hx => by
      obtain ⟨γ, hγ⟩ := k2 ν
      have hz : IsHorizontalDerivation L (D ν) := ⟨(k1 ν).1, D' ν, (k1 ν).2⟩
      rw [Ideal.mem_comap, ← (k1 ν).2.2]
      exact ⟨J1_st hu hd hz.1 γ hγ hx.1, J2_st hu hd hz hx.2.1, J3_st hu hz hx.2.2⟩
  rw [Ideal.mem_comap, eq_intCast, map_intCast] at hm
  exact ⟨m, m0, hm.1, hm.2.1, J3_mem hu (by rw [map_intCast]; exact hm.2.2)⟩

variable {L₀ B₀ : Type} [CommRing L₀] [CommRing B₀] [Algebra L₀ B₀] (ρ : L₀ →+* L)
  (hρ : ∀ x : L, ∃ e y, IsUnit (ρ e) ∧ ρ e * x = ρ y)
include hρ

theorem tr_noeth [IsNoetherianRing L₀] : IsNoetherianRing L := (isNoetherianRing_iff_ideal_fg _).2 fun J => by
  have : (J.comap ρ).map ρ = J := le_antisymm Ideal.map_comap_le fun x hx => by
    obtain ⟨e, y, a, b⟩ := hρ x
    refine (Ideal.unit_mul_mem_iff_mem _ a).1 (b ▸ Ideal.mem_map_of_mem _ ?_)
    exact Ideal.mem_comap.2 (b ▸ J.mul_mem_left _ hx)
  exact this ▸ Ideal.FG.map (IsNoetherian.noetherian _) ρ

theorem transfer (π : B₀ →+* B) (hπ : Function.Injective π) (hc : ∀ l, π (algebraMap L₀ B₀ l) = algebraMap L B (ρ l)) {u₀ : κ → B₀}
    (e1 : ∀ j, π (u₀ j) = u j) (hu : Function.Surjective (aeval (R := L) u)) {a₀ : Fin g → κ → B₀} {a : Fin g → κ → B} (e2 : ∀ k j, π (a₀ k j) = a k j)
    {m : ℤ} (hm : IsUnit (m : L)) (h1 : S1 a₀ m) (h2 : S2 L₀ u₀ a₀ m) (h3 : S3 (L := L₀) u₀ m) : S1 a 1 ∧ S2 L u a 1 ∧ S3 (L := L) u 1 := by
  classical
  have tP : ∀ p : MvPolynomial κ L, ∃ e p₀, IsUnit (ρ e) ∧ C (ρ e) * p = MvPolynomial.map ρ p₀ := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨e, y, a, b⟩ := hρ c
      exact ⟨e, C y, a, by rw [← map_mul, b, map_C]⟩
    | add p q a b =>
      obtain ⟨e, y, a, a'⟩ := a
      obtain ⟨e', y', b, b'⟩ := b
      exact ⟨e * e', C e' * y + C e * y', map_mul ρ e e' ▸ a.mul b, by simp only [map_add, map_mul, map_C, ← a', ← b']; ring⟩
    | mul_X p i a =>
      obtain ⟨e, y, a, a'⟩ := a
      exact ⟨e, y * X i, a, by rw [map_mul, map_X, ← a', mul_assoc]⟩
  have ev : ∀ p, aeval u (MvPolynomial.map ρ p) = π (aeval u₀ p) := DFunLike.congr_fun (show (aeval (R := L) u).toRingHom.comp (MvPolynomial.map ρ) =
    π.comp (aeval (R := L₀) u₀).toRingHom from ringHom_ext (fun r => by simp [hc]) fun j => by simp [e1])
  have gv : ∀ p j, gr u (MvPolynomial.map ρ p) j = π (gr u₀ p j) := fun p j => by rw [gr, pderiv_map, ev, gr]
  have hmB : IsUnit (m : B) := by simpa using hm.map (algebraMap L B)
  refine ⟨?_, fun c hk => ?_, fun f hf h => ?_⟩
  · obtain ⟨b, hb⟩ := h1
    refine (Ideal.unit_mul_mem_iff_mem (J1 a) hmB).1 ⟨fun l j => π (b l j), fun k l => ?_⟩
    simp only [← e2, ← map_mul, ← map_sum, hb, apply_ite π, map_zero, map_intCast, mul_one]
  · choose p hp using fun j => hu (c j)
    choose e q a b using fun j => tP (p j)
    have t : ∀ j, π (algebraMap L₀ B₀ (∏ i ∈ Finset.univ.erase j, e i) * aeval u₀ (q j)) = algebraMap L B (ρ (∏ i, e i)) * c j := fun j => by
      rw [map_mul, ← ev, ← b, map_mul, aeval_C, hp, hc, ← mul_assoc, ← map_mul, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    obtain ⟨f, hf, w⟩ := h2 (fun j => algebraMap L₀ B₀ (∏ i ∈ Finset.univ.erase j, e i) * aeval u₀ (q j)) fun k => hπ (by
      rw [map_sum, map_zero, Finset.sum_congr rfl fun j _ => by rw [map_mul, t, e2, mul_assoc], ← Finset.mul_sum, hk, mul_zero])
    have un : IsUnit (algebraMap L B (ρ (∏ i, e i))) := by
      rw [map_prod ρ]
      exact (IsUnit.prod_univ_iff.2 a).map _
    rw [one_smul]
    refine ((dI hu).smul_mem_iff_of_isUnit (hmB.mul un)).1 ⟨_, (ev f).trans ((congrArg π hf).trans (map_zero π)), funext fun j => ?_⟩
    rw [gv, w, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, t, map_intCast, mul_assoc]
  · obtain ⟨e, q, a, b⟩ := tP f
    have f0 : aeval u f = 0 := hf
    have w := Ideal.mem_map_of_mem (MvPolynomial.map ρ) (h3 q (hπ ((ev q).symm.trans (by rw [← b, map_mul, f0, mul_zero, map_zero])))
      (funext fun j => hπ ((gv q j).symm.trans (by rw [← b, gr_mul, f0, h]; simp))))
    rw [Ideal.map_pow, map_mul, ← b, map_intCast, ← map_intCast (C : L →+* MvPolynomial κ L), ← mul_assoc] at w
    rw [one_mul]
    refine (Ideal.unit_mul_mem_iff_mem _ ((hm.map C).mul (a.map C))).1 (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) 2 w)
    exact (ev x).trans ((congrArg π hx).trans (map_zero π))

end MumfordTateTateForms.LG.LevelRing.E
