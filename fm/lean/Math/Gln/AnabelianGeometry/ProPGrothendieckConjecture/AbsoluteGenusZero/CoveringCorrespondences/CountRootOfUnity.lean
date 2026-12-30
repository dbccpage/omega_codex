import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountOverExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial

theorem s1_irr (p m : ℕ) [hp : Fact p.Prime] : Irreducible (cyclotomic (p ^ (m + 1)) ℚ_[p]) := by
  have hE := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt (p := p) m
  set f := (cyclotomic (p ^ (m + 1)) ℤ).comp (X + 1) with hf
  have hm : f.Monic := by
    rw [hf, ← C_1]; exact (cyclotomic.monic _ ℤ).comp_X_add_C 1
  have hm' : (f.map (Int.castRingHom ℤ_[p])).Monic := hm.map _
  have hpr : (Ideal.span {(p : ℤ_[p])}).IsPrime :=
    (Ideal.span_singleton_prime (mod_cast hp.out.ne_zero)).2 PadicInt.prime_p
  have hE' : (f.map (Int.castRingHom ℤ_[p])).IsEisensteinAt (Ideal.span {(p : ℤ_[p])}) := by
    refine hm'.isEisensteinAt_of_mem_of_notMem hpr.ne_top (fun {n} hn => ?_) ?_
    · rw [hm.natDegree_map] at hn
      have := hE.mem hn
      rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at this
      rw [Ideal.mem_span_singleton, coeff_map]
      simpa using map_dvd (Int.castRingHom ℤ_[p]) this
    · have := hE.notMem
      rw [Ideal.submodule_span_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_map]
      intro h
      exact this ((PadicInt.pow_p_dvd_int_iff 2 _).1 h)
  have hdeg : 0 < (f.map (Int.castRingHom ℤ_[p])).natDegree := by
    rw [hm.natDegree_map, hf, natDegree_comp, ← C_1, natDegree_X_add_C, natDegree_cyclotomic, mul_one]
    exact Nat.totient_pos.2 (pow_pos hp.out.pos _)
  have h1 := (hm'.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).1
    (hE'.irreducible hpr hm'.isPrimitive hdeg)
  have h2 : (f.map (Int.castRingHom ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) =
      algEquivAevalXAddC (1 : ℚ_[p]) (cyclotomic (p ^ (m + 1)) ℚ_[p]) := by
    simp [hf, map_comp, algEquivAevalXAddC_apply, ← comp_eq_aeval]
  rw [h2] at h1
  exact (MulEquiv.irreducible_iff _).1 h1

theorem s1_mid {k V ι : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (n N : ℕ) (hn : 0 < n) (hirr : Irreducible (cyclotomic n k))
    (T : ι → End k V) (d : ι) (Q : Fin 2 → End k V) (hΦ : aeval (T d) (cyclotomic n k) = 0)
    (hTd : ∀ σ, Commute (T σ) (T d))
    (hQ : ∀ i, Injective (Q i)) (ha : Q 0 * Q 1 = -(Q 1 * Q 0)) (hT : ∀ σ, Injective (T σ))
    (hQT : ∀ i σ, Commute (Q i) (T σ)) (hd : finrank k V ≤ 2 * (N * n.totient)) (j : V) (hj : j ≠ 0)
    (γ : Fin N → ι) (ht : ∀ i i', i ≠ i' → ∃ w, ∃ a : Fin N → ℕ, ¬ a i ≡ a i' [MOD n] ∧
      ∀ s, T w ((T d ^ a s) (T (γ s) j)) = T (γ s) j) :
    finrank k V = 2 * (N * n.totient) ∧
    (∀ U : Submodule k V, (∀ x ∈ U, (∀ i, Q i x ∈ U) ∧ ∀ σ, T σ x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    ∀ h : End k V, (∀ i, Commute (Q i) h) → (∀ σ, Commute (T σ) h) →
      ∃ c : k[X], h = aeval (T d) c := by
  have : Fact (Irreducible (cyclotomic n k)) := ⟨hirr⟩
  let K := AdjoinRoot (cyclotomic n k)
  let ρ : K →ₐ[k] End k V := Ideal.Quotient.liftₐ (Ideal.span {cyclotomic n k}) (aeval (T d))
    fun a h => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 h
      rw [map_mul, hΦ, zero_mul]
  have hρ : ∀ c : k[X], ρ (AdjoinRoot.mk _ c) = aeval (T d) c := fun c => rfl
  let _ : Module K V := Module.compHom V ρ.toRingHom
  have hs : ∀ (c : k[X]) (x : V), (AdjoinRoot.mk _ c : K) • x = aeval (T d) c x := fun c x => rfl
  have : IsScalarTower k K V := ⟨fun a b x => by
    change ρ (a • b) x = a • ρ b x
    rw [map_smul]; rfl⟩
  have : FiniteDimensional K V := Module.Finite.of_restrictScalars_finite k K V
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hK : finrank k K = n.totient := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_cyclotomic]
  have hKV := Module.finrank_mul_finrank k K V
  have hpos : 0 < n.totient := Nat.totient_pos.2 hn
  have lin : ∀ f : End k V, Commute f (T d) → ∃ F : End K V, ∀ x, F x = f x := fun f hf =>
    ⟨{ toFun := f, map_add' := f.map_add, map_smul' := fun c x => by
        obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective c
        have : Commute f (aeval (T d) c) := by
          induction c using Polynomial.induction_on' with
          | add a b h1 h2 => rw [map_add]; exact h1.add_right h2
          | monomial e a =>
            rw [aeval_monomial]
            exact Commute.mul_right (Algebra.commutes a f).symm (hf.pow_right e)
        exact LinearMap.congr_fun this.eq x }, fun _ => rfl⟩
  choose T' hT' using fun σ => lin (T σ) (hTd σ)
  choose Q' hQ' using fun i => lin (Q i) (hQT i d)
  have : NeZero (n : K) := ⟨by exact_mod_cast hn.ne'⟩
  have hζ : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic n k) : K) n := by
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n (AdjoinRoot.of (cyclotomic n k))]
    exact AdjoinRoot.isRoot_root _
  obtain ⟨h1, h2, h3⟩ := s1_core N T' Q' (fun i a b e => hQ i (by rwa [hQ', hQ'] at e))
    (by ext x; simpa [hQ'] using LinearMap.congr_fun ha x)
    (fun i a b e => hT i (by rwa [hT', hT'] at e))
    (fun i σ => by ext x; simpa [hQ', hT'] using LinearMap.congr_fun (hQT i σ).eq x)
    (by rw [← hKV, hK] at hd; nlinarith) j hj γ (fun i i' h => by
      obtain ⟨w, a, h1, h2⟩ := ht i i' h
      refine ⟨w, fun s => (AdjoinRoot.root _ ^ a s)⁻¹, fun e => h1 ?_, fun s => ?_⟩
      · rw [hζ.eq_orderOf]
        exact (hζ.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq.1 (inv_injective e)
      · rw [eq_inv_smul_iff₀ (pow_ne_zero _ (hζ.ne_zero hn.ne')), ← map_smul, hT', hT',
          ← AdjoinRoot.mk_X, ← map_pow, hs]
        simpa using h2 s)
  refine ⟨by rw [← hKV, hK, h1]; ring, fun U hU => ?_, fun h hq ht => ?_⟩
  · let U' : Submodule K V :=
      { U.toAddSubmonoid with
        smul_mem' := fun c x hx => by
          obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective c
          exact aeval_apply_smul_mem_of_le_comap (q := U) hx c (T d) fun y hy => (hU y hy).2 d }
    rcases h2 U' (fun x hx => ⟨fun i => by rw [hQ']; exact (hU x hx).1 i,
      fun i => by rw [hT']; exact (hU x hx).2 i⟩) with e | e
    · left; rw [eq_bot_iff]; intro x hx; exact e.le hx
    · right; rw [eq_top_iff]; intro x _; exact e.ge (Submodule.mem_top (x := x))
  · obtain ⟨h', hh⟩ := lin h (ht d).symm
    obtain ⟨c, hc⟩ := h3 h' (fun i => by ext x; simpa [hQ', hh] using LinearMap.congr_fun (hq i).eq x)
      (fun i => by ext x; simpa [hT', hh] using LinearMap.congr_fun (ht i).eq x)
    obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective c
    exact ⟨c, LinearMap.ext fun x => by rw [← hh, hc, hs]⟩
end ProPGrothendieck.AbsoluteGenusZero.N
