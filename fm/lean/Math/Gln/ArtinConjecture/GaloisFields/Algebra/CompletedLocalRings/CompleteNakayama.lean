import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts
open IsLocalRing
variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]

theorem exists_lim (I : Ideal R) [IsPrecomplete I M] (f : ℕ → M)
    (h : ∀ n, f (n + 1) - f n ∈ (I ^ n • ⊤ : Submodule R M)) :
    ∃ L, ∀ n, L - f n ∈ (I ^ n • ⊤ : Submodule R M) := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f
    ((AdicCompletion.isAdicCauchy_iff I M f).2 fun n => (SModEq.sub_mem.2 (h n)).symm)
  exact ⟨L, fun n => SModEq.sub_mem.1 (hL n).symm⟩

theorem eq_zero_of_mem_pow (I : Ideal R) [IsHausdorff I R] {x : R} (h : ∀ n : ℕ, x ∈ I ^ n) : x = 0 :=
  IsHausdorff.haus' (I := I) x fun n => by simpa [SModEq.zero] using h n

theorem exists_lift (J : Ideal R) (I : Ideal S) [IsAdicComplete I S] (f : R →+* S) (h : J ≤ I.comap f) :
    ∃ F : AdicCompletion J R →+* S, ∀ a, F (algebraMap R _ a) = f a := by
  have hn : ∀ n : ℕ, J ^ n ≤ (I ^ n).comap f := fun n => (Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow f n)
  refine ⟨IsAdicComplete.liftRingHom I
    (fun n => (Ideal.quotientMap _ f (hn n)).comp (AdicCompletion.evalₐ J n).toRingHom) ?_, fun a => ?_⟩
  · intro m n hmn
    ext z
    obtain ⟨z, rfl⟩ := AdicCompletion.mk_surjective J R z
    simpa using congrArg (Ideal.quotientMap _ f (hn m)) (AdicCompletion.Ideal.mk_eq_mk J hmn z)
  · refine sub_eq_zero.1 (eq_zero_of_mem_pow I fun n => Ideal.Quotient.eq.1 ?_)
    rw [IsAdicComplete.mk_liftRingHom]
    simp

theorem completion_mem_pow {I : Ideal R} (hI : I.FG) (n : ℕ) (z : AdicCompletion I R) :
    z ∈ I.map (algebraMap R (AdicCompletion I R)) ^ n ↔ AdicCompletion.eval I R n z = 0 := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hI, Ideal.smul_top_eq_map, Ideal.map_pow]
  rfl

theorem completion_approx {I : Ideal R} (hI : I.FG) (n : ℕ) (z : AdicCompletion I R) :
    ∃ a : R, z - algebraMap R _ a ∈ I.map (algebraMap R (AdicCompletion I R)) ^ n := by
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I R n z)
  exact ⟨a, by rw [completion_mem_pow hI, map_sub, sub_eq_zero]; exact ha.symm⟩

theorem exists_eval [Algebra R S] (I : Ideal S) [IsAdicComplete I S] {σ : Type} [Finite σ] (x : σ → S)
    (hx : ∀ i, x i ∈ I) : ∃ f : MvPowerSeries σ R →ₐ[R] S, ∀ i, f (MvPowerSeries.X i) = x i := by
  obtain ⟨F, hF⟩ := exists_lift (MvPolynomial.idealOfVars σ R) I (MvPolynomial.aeval x).toRingHom
    (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simpa using hx i))
  have h : ∀ P : MvPolynomial σ R, F (MvPowerSeries.toAdicCompletion σ R P) = MvPolynomial.aeval x P := fun P => by
    rw [MvPowerSeries.toAdicCompletion_coe]; exact hF P
  refine ⟨⟨F.comp (MvPowerSeries.toAdicCompletion σ R).toRingHom, fun r => ?_⟩, fun i => ?_⟩
  · have := h (.C r); rwa [MvPolynomial.coe_C, MvPolynomial.aeval_C] at this
  · have := h (.X i); rwa [MvPolynomial.coe_X, MvPolynomial.aeval_X] at this

instance isNoetherianRing_adicCompletion [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (AdicCompletion I R) := by
  have hI : I.FG := IsNoetherian.noetherian I
  have := AdicCompletion.isAdicComplete_self I hI
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (hI.map (algebraMap R (AdicCompletion I R)))
  obtain ⟨f, hf⟩ := exists_eval (R := R) (I.map (algebraMap R (AdicCompletion I R))) v
    fun i => hv ▸ Submodule.subset_span ⟨i, rfl⟩
  have e : (Ideal.span (Set.range MvPowerSeries.X)).map f.toRingHom = I.map (algebraMap R _) := by
    rw [Ideal.map_span, ← Set.range_comp, ← hv, show f.toRingHom ∘ MvPowerSeries.X = v from funext hf]
    try rfl
  refine isNoetherianRing_of_surjective _ _ f.toRingHom
    (surjective_of_mk_map_comp_surjective (I := Ideal.span (Set.range MvPowerSeries.X)) _
      (haus := by rw [e]; infer_instance) fun z => ?_)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := completion_approx hI 1 z
  exact ⟨algebraMap R _ a, (Ideal.Quotient.eq.2 (by rw [e]; simpa using ha)).symm⟩

theorem eq_top_of_complete (I : Ideal R) [IsAdicComplete I R] [IsHausdorff I M] {N : Submodule R M}
    (hN : N.FG) (h : N ⊔ I • ⊤ = ⊤) : N = ⊤ := by
  obtain ⟨n, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hN
  have : IsPrecomplete I (Fin n → R) := AdicCompletion.of_surjective_iff.1 fun z => by
    choose r hr using fun i => AdicCompletion.of_surjective I R (AdicCompletion.piEquivFin I n z i)
    refine ⟨r, (AdicCompletion.piEquivFin I n).injective (funext fun i => ?_)⟩
    rw [← hr, AdicCompletion.piEquivFin_apply]; rfl
  rw [← Fintype.range_linearCombination] at h ⊢
  refine LinearMap.range_eq_top.2 (surjective_of_mkQ_comp_surjective (I := I) (LinearMap.range_eq_top.1 ?_))
  rwa [LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]

theorem isAdicComplete_of_finite [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    [Module.Finite R M] : IsAdicComplete I M := by
  have : IsHausdorff I M := .of_le_jacobson I M (IsAdicComplete.le_jacobson_bot I)
  have : IsPrecomplete I M := AdicCompletion.of_surjective_iff.1 fun z => by
    obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M z
    change _ ∈ LinearMap.range (AdicCompletion.of I M)
    induction z with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul r m =>
      obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I R r
      refine ⟨r • m, ?_⟩
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
      exact (algebraMap_smul (AdicCompletion I R) r _).symm
  exact {}

theorem isAdicComplete_of_pow_le {I J : Ideal R} {a b : ℕ} (h : I ^ a ≤ J) (h' : J ^ b ≤ I)
    [IsAdicComplete I M] : IsAdicComplete J M := by
  have key : ∀ {I J : Ideal R} {a : ℕ}, I ^ a ≤ J → ∀ n, (I ^ ((a + 1) * n) • ⊤ : Submodule R M) ≤ J ^ n • ⊤ :=
    fun h n => Submodule.smul_mono_left (by
      rw [pow_mul]; exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans h) n)
  refine { haus' := fun x hx => IsHausdorff.haus' (I := I) x fun n => (hx _).mono (key h' n), prec' := fun f hf => ?_ }
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun n => f ((b + 1) * n))
    fun {m n} hmn => (hf (Nat.mul_le_mul_left _ hmn)).mono (key h' m)
  exact ⟨L, fun n => (hf ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (Nat.le_mul_of_pos_left _ b.succ_pos))).trans
    ((hL _).mono (key h n))⟩

end ArtinGaloisProofs.AdicCompletionFacts
