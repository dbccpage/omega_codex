import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
namespace ArtinSoluble.CA
open IsLocalRing
variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]

theorem exists_lim (I : Ideal R) [IsPrecomplete I M] (f : ℕ → M)
    (h : ∀ n, f (n + 1) - f n ∈ (I ^ n • ⊤ : Submodule R M)) :
    ∃ L, ∀ n, L - f n ∈ (I ^ n • ⊤ : Submodule R M) := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f
    ((AdicCompletion.isAdicCauchy_iff I M f).2 fun n => (SModEq.sub_mem.2 (h n)).symm)
  exact ⟨L, fun n => SModEq.sub_mem.1 (hL n).symm⟩

theorem exists_lim' (I : Ideal R) [IsPrecomplete I R] (f : ℕ → R) (h : ∀ n, f (n + 1) - f n ∈ I ^ n) :
    ∃ L, ∀ n, L - f n ∈ I ^ n := by
  simpa using exists_lim I f (by simpa using h)

theorem eq_zero_of_mem_pow (I : Ideal R) [IsHausdorff I R] {x : R} (h : ∀ n : ℕ, x ∈ I ^ n) : x = 0 :=
  IsHausdorff.haus' (I := I) x fun n => by simpa [SModEq.zero] using h n

theorem exists_approx (I : Ideal R) [IsPrecomplete I R] (P : ℕ → R → Prop) (h0 : ∃ x, P 0 x)
    (h : ∀ n x, P n x → ∃ y, P (n + 1) y ∧ y - x ∈ I ^ n) : ∃ L, ∀ n, ∃ y, P n y ∧ L - y ∈ I ^ n := by
  obtain ⟨x, hx⟩ := h0
  choose! g hg hg' using h
  let f : ℕ → R := fun n => Nat.rec x g n
  have hf : ∀ n, P n (f n) := fun n => by
    induction n with
    | zero => exact hx
    | succ n ih => exact hg _ _ ih
  obtain ⟨L, hL⟩ := exists_lim' I f fun n => hg' _ _ (hf n)
  exact ⟨L, fun n => ⟨_, hf n, hL n⟩⟩

theorem mem_of_mem_sup_pow [IsNoetherianRing R] [IsLocalRing R] {J : Ideal R} {x : R}
    (h : ∀ n : ℕ, x ∈ J ⊔ maximalIdeal R ^ n) : x ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine IsHausdorff.haus' (I := maximalIdeal R) _ fun n => ?_
  rw [SModEq.zero, Ideal.smul_top_eq_map]
  exact Ideal.mem_quotient_iff_mem_sup.2 (sup_comm J _ ▸ h n)

theorem isPrecomplete_of_surjective {N : Type} [AddCommGroup N] [Module R N] (I : Ideal R)
    [IsPrecomplete I M] (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsPrecomplete I N := by
  refine AdicCompletion.of_surjective_iff.1 fun z => ?_
  obtain ⟨z, rfl⟩ := AdicCompletion.map_surjective I hf z
  obtain ⟨z, rfl⟩ := AdicCompletion.of_surjective I M z
  exact ⟨f z, rfl⟩

theorem isPrecomplete_map (I : Ideal R) [IsPrecomplete I R] (f : R →+* S) (hf : Function.Surjective f) :
    IsPrecomplete (I.map f) S :=
  letI := f.toAlgebra
  IsPrecomplete.map_algebraMap_iff.2 (isPrecomplete_of_surjective I (Algebra.linearMap R S) hf)

theorem exists_sum_mem (I : Ideal R) [IsPrecomplete I M] (K : Ideal R) (hK : Submodule.FG K) :
    ∀ a : ℕ → M, (∀ k, a k ∈ K • (I ^ k • ⊤ : Submodule R M)) → ∃ L ∈ (K • ⊤ : Submodule R M),
      ∀ n, L - ∑ k ∈ Finset.range n, a k ∈ (I ^ n • ⊤ : Submodule R M) := by
  induction K, hK using Submodule.fg_induction with
  | singleton x =>
    intro a ha
    have : ∀ k, ∃ b ∈ (I ^ k • ⊤ : Submodule R M), x • b = a k := fun k => by
      have := ha k
      rw [Ideal.submodule_span_eq, Submodule.ideal_span_singleton_smul] at this
      exact this
    choose b hb e using this
    obtain ⟨L, hL⟩ := exists_lim I (fun n => ∑ k ∈ Finset.range n, b k) (by simpa [Finset.sum_range_succ] using hb)
    refine ⟨x • L, Submodule.smul_mem_smul (Submodule.mem_span_singleton_self x) trivial, fun n => ?_⟩
    simpa [smul_sub, Finset.smul_sum, e] using Submodule.smul_mem _ x (hL n)
  | sup K K' _ _ ih ih' =>
    intro a ha
    simp only [Submodule.sup_smul, Submodule.mem_sup] at ha
    choose b hb c hc e using ha
    obtain ⟨L, h1, h2⟩ := ih b hb
    obtain ⟨L', h3, h4⟩ := ih' c hc
    refine ⟨L + L', by rw [Submodule.sup_smul]; exact Submodule.add_mem_sup h1 h3, fun n => ?_⟩
    convert add_mem (h2 n) (h4 n) using 1
    simp only [← e, Finset.sum_add_distrib]; abel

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

theorem completion_algebraMap_mem {I : Ideal R} (hI : I.FG) (n : ℕ) (a : R) :
    algebraMap R _ a ∈ I.map (algebraMap R (AdicCompletion I R)) ^ n ↔ a ∈ I ^ n := by
  rw [completion_mem_pow hI]
  exact (Submodule.Quotient.mk_eq_zero (I ^ n • ⊤ : Submodule R R) (x := a)).trans (by simp)

theorem completion_approx {I : Ideal R} (hI : I.FG) (n : ℕ) (z : AdicCompletion I R) :
    ∃ a : R, z - algebraMap R _ a ∈ I.map (algebraMap R (AdicCompletion I R)) ^ n := by
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I R n z)
  exact ⟨a, by rw [completion_mem_pow hI, map_sub, sub_eq_zero]; exact ha.symm⟩

section PowerSeries
open MvPowerSeries
variable {σ : Type}

theorem mem_span_X_pow (q : ℕ) (s : Finset σ) (f : MvPowerSeries σ R) :
    f ∈ Ideal.span ((fun j => (X j : MvPowerSeries σ R) ^ q) '' s) ↔
      ∀ d : σ →₀ ℕ, (∀ j ∈ s, d j < q) → coeff d f = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [MvPowerSeries.ext_iff]
  | insert i s hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert]
    simp only [Finset.forall_mem_insert]
    constructor
    · rintro ⟨a, z, hz, rfl⟩ d hd
      rw [map_add, (ih z).1 hz d hd.2, X_pow_dvd_iff.1 (dvd_mul_left _ a) d hd.1, add_zero]
    · intro h
      obtain ⟨z, hz⟩ : ∃ z : MvPowerSeries σ R, ∀ d, coeff d z = if d i < q then coeff d f else 0 :=
        ⟨fun d => if d i < q then coeff d f else 0, fun _ => rfl⟩
      obtain ⟨a, ha⟩ : X i ^ q ∣ f - z := X_pow_dvd_iff.2 fun d hd => by simp [hz, hd]
      exact ⟨a, z, (ih z).2 fun d hd => by simpa [hz] using fun h' => h d ⟨h', hd⟩, by linear_combination ha⟩

theorem X_pow_regular (q : ℕ) {s : Finset σ} {i : σ} (hi : i ∉ s) (f : MvPowerSeries σ R)
    (h : X i ^ q * f ∈ Ideal.span ((fun j => (X j : MvPowerSeries σ R) ^ q) '' s)) :
    f ∈ Ideal.span ((fun j => (X j : MvPowerSeries σ R) ^ q) '' s) := by
  rw [mem_span_X_pow] at h ⊢
  intro d hd
  have := h (Finsupp.single i q + d) fun j hj => by
    have : j ≠ i := by rintro rfl; exact hi hj
    simpa [this] using hd j hj
  rwa [X_pow_eq, coeff_add_monomial_mul, one_mul] at this

theorem constantCoeff_surj : Function.Surjective (constantCoeff : MvPowerSeries σ R → R) :=
  fun a => ⟨C a, constantCoeff_C a⟩

theorem maximalIdeal_mvPowerSeries [IsLocalRing R] :
    maximalIdeal (MvPowerSeries σ R) = (maximalIdeal R).comap constantCoeff := by
  ext f; simp [isUnit_iff_constantCoeff]

theorem coeff_mem_pow (I : Ideal R) (n : ℕ) {f : MvPowerSeries σ R} (h : f ∈ I.comap constantCoeff ^ n)
    (d : σ →₀ ℕ) : coeff d f ∈ I ^ (n - d.degree) := by
  classical
  induction n generalizing f d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by simpa using add_mem ha hb
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 he, map_add]
    by_cases h0 : e.2 = 0
    · refine Ideal.pow_le_pow_right (n := n - e.1.degree + 1) (by omega) ?_
      rw [pow_succ, h0]
      exact Ideal.mul_mem_mul (ih ha _) hb
    · have := (Finsupp.degree_eq_zero_iff _).not.2 h0
      exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (ih ha _))

variable [Finite σ]

theorem ker_constantCoeff : RingHom.ker (constantCoeff : MvPowerSeries σ R →+* R) = Ideal.span (Set.range X) := by
  have := Fintype.ofFinite σ
  ext f
  have h := mem_span_X_pow 1 Finset.univ f
  simp only [pow_one, Finset.coe_univ, Set.image_univ, Finset.mem_univ, Nat.lt_one_iff, forall_const] at h
  rw [h]
  exact ⟨fun h d hd => by rwa [show d = 0 from Finsupp.ext hd], fun h => h 0 fun _ => rfl⟩

theorem comap_constantCoeff (I : Ideal R) :
    I.comap (constantCoeff : MvPowerSeries σ R →+* R) = I.map C ⊔ Ideal.span (Set.range X) := by
  rw [← ker_constantCoeff, ← Ideal.comap_map_of_surjective' _ (constantCoeff_surj (σ := σ) (R := R)), Ideal.map_map,
    constantCoeff_comp_C, Ideal.map_id]

theorem mem_pow_of_coeff (I : Ideal R) (n : ℕ) {f : MvPowerSeries σ R}
    (h : ∀ d ≤ Finsupp.equivFunOnFinite.symm fun _ : σ => n, coeff d f ∈ I ^ n) :
    f ∈ I.comap constantCoeff ^ n := by
  classical
  have := Fintype.ofFinite σ
  rw [← sub_add_cancel f (∑ d ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => n), C (coeff d f) * monomial d 1)]
  refine add_mem ((Ideal.span_le.2 ?_) ((mem_span_X_pow n Finset.univ _).2 fun d hd => ?_)) (sum_mem fun d hd => ?_)
  · rintro _ ⟨j, -, rfl⟩
    exact Ideal.pow_mem_pow (by simp) _
  · have : d ≤ Finsupp.equivFunOnFinite.symm fun _ : σ => n := fun j => (hd j (by simp)).le
    simp [coeff_monomial, this]
  · refine Ideal.mul_mem_right _ _ (Ideal.le_comap_pow C n ?_)
    rw [Ideal.comap_comap, constantCoeff_comp_C]
    exact h d (Finset.mem_Iic.1 hd)

theorem isAdicComplete_comap_constantCoeff (I : Ideal R) [IsAdicComplete I R] :
    IsAdicComplete (I.comap (constantCoeff : MvPowerSeries σ R →+* R)) (MvPowerSeries σ R) where
  haus' f h := by
    ext d
    refine eq_zero_of_mem_pow I fun n => ?_
    simpa using coeff_mem_pow I (n + d.degree) (f := f) (by simpa [SModEq.zero] using h _) d
  prec' f h := by
    have h' : ∀ {m n}, m ≤ n → f n - f m ∈ I.comap constantCoeff ^ m := fun hmn => by
      simpa [SModEq.sub_mem] using (h hmn).symm
    have : ∀ d : σ →₀ ℕ, ∃ L, ∀ n, L - coeff d (f (n + d.degree)) ∈ I ^ n := fun d =>
      exists_lim' I _ fun n => by simpa using coeff_mem_pow I _ (h' (show n + d.degree ≤ n + 1 + d.degree by omega)) d
    obtain ⟨L, hL⟩ : ∃ L : MvPowerSeries σ R, ∀ d n, coeff d L - coeff d (f (n + d.degree)) ∈ I ^ n :=
      Classical.axiomOfChoice this
    refine ⟨L, fun n => (h (Nat.le_add_right n (Finsupp.equivFunOnFinite.symm fun _ : σ => n).degree)).trans (.symm ?_)⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine mem_pow_of_coeff I n fun d hd => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Finsupp.degree_mono hd)
    rw [hk, ← add_assoc, map_sub]
    exact Ideal.pow_le_pow_right (by omega) (hL d _)

end PowerSeries
end ArtinSoluble.CA
