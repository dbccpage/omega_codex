import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.DegreeSum
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.GaloisBrauerInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open NumberField IsDedekindDomain Filter IntermediateField
namespace SymmetricPowerDeduction.GlobalParameters₂
variable {F K L L' : TotallyRealSubfield}

noncomputable abbrev oi (h : F ≤ K) : 𝓞 F.K →+* 𝓞 K.K := RingOfIntegers.mapRingHom (incl h)

theorem eIdx_pos (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : 0 < placeRamificationIdx h w := by
  let _ := (incl h).toAlgebra
  have : w.asIdeal.LiesOver (finitePlaceBelow h w).asIdeal := ⟨rfl⟩
  have := w.isPrime
  exact Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal
    (finitePlaceBelow h w).ne_bot)
theorem fIdx_pos (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : 0 < placeResidueDeg h w := by
  let _ := (incl h).toAlgebra
  have : w.asIdeal.LiesOver (finitePlaceBelow h w).asIdeal := ⟨rfl⟩
  have := (finitePlaceBelow h w).isMaximal
  rw [fIdx_eq]; exact Ideal.inertiaDeg'_pos _ _
theorem two_le_eIdx (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) {a} (h1 : a ∈ (finitePlaceBelow h w).asIdeal)
    (h2 : a ∉ (finitePlaceBelow h w).asIdeal ^ 2) (h3 : oi h a ∈ w.asIdeal ^ 2) : 2 ≤ placeRamificationIdx h w := by
  set p := (finitePlaceBelow h w).asIdeal
  have e : Ideal.span {a} ⊔ p ^ 2 = p ^ 1 :=
    Ideal.eq_prime_pow_of_succ_lt_of_le (finitePlaceBelow h w).ne_bot
      (lt_of_le_of_ne le_sup_right fun e => h2 (e ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)))
      (by rw [pow_one]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 h1)
            (Ideal.pow_le_self two_ne_zero))
  have m : p.map (oi h) ≤ w.asIdeal := Ideal.map_le_iff_le_comap.2 le_rfl
  have : p.map (oi h) ≤ w.asIdeal ^ 2 := by
    conv_lhs => rw [← pow_one p, ← e, Ideal.map_sup, Ideal.map_pow, Ideal.map_span,
      Set.image_singleton]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 h3) (Ideal.pow_right_mono m 2)
  refine le_csSup (by_contra fun hb => (eIdx_pos h w).ne' ?_) this
  exact Nat.sSup_of_not_bddAbove hb
theorem eIdx_le (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : placeRamificationIdx h w ≤ rk F K := by
  rw [← sum_deg h (below h (.inl w))]
  exact (Nat.le_mul_of_pos_right _ (fIdx_pos h w)).trans
    (Finset.single_le_sum (f := deg h) (a := .inl w) (fun _ _ => Nat.zero_le _) (by simp))
theorem exists_above (h : F ≤ K) (v : TotallyRealFieldFinitePlace F) : ∃ w, finitePlaceBelow h w = v := by
  obtain ⟨w | w, hw, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_deg h (.inl v)).trans_ne (rk_pos h).ne')
  · exact ⟨w, by simpa using hw⟩
  · simp at hw

theorem repr_quad {θ : Om} {c : Om} (hc : c ∈ L.K) (e : θ * θ = θ + c) {x : Om}
    (hx : x ∈ L.K ⊔ ℚ⟮θ⟯) : ∃ u ∈ L.K, ∃ v ∈ L.K, x = u + v * θ := by
  let S : Subalgebra ℚ Om :=
    { carrier := {x | ∃ u ∈ L.K, ∃ v ∈ L.K, x = u + v * θ}
      mul_mem' := by
        rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
        exact ⟨u * u' + v * v' * c, add_mem (mul_mem hu hu') (mul_mem (mul_mem hv hv') hc),
          u * v' + v * u' + v * v', add_mem (add_mem (mul_mem hu hv') (mul_mem hv hu'))
            (mul_mem hv hv'), by linear_combination v * v' * e⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
        exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by ring⟩
      algebraMap_mem' := fun q => ⟨_, L.K.algebraMap_mem q, 0, zero_mem _, by simp⟩ }
  let T := S.toIntermediateField fun x hx =>
    S.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  have : L.K ⊔ ℚ⟮θ⟯ ≤ T := sup_le (fun x hx => ⟨x, hx, 0, zero_mem _, by simp⟩)
    (adjoin_simple_le_iff.2 ⟨0, zero_mem _, 1, one_mem _, by simp⟩)
  exact this hx

theorem exists_theta (h : L ≤ L') {θ : Om} (c : 𝓞 L.K) (e : θ * θ = θ + (c : L.K))
    (g : L'.K = L.K ⊔ ℚ⟮θ⟯) : ∃ t : 𝓞 L'.K, ((t : L'.K) : Om) = θ ∧ t * t = t + oi h c := by
  have m : θ ∈ L'.K := g ▸ (le_sup_right : ℚ⟮θ⟯ ≤ L.K ⊔ ℚ⟮θ⟯) (mem_adjoin_simple_self ℚ θ)
  have e' : (⟨θ, m⟩ : L'.K) * ⟨θ, m⟩ = ⟨θ, m⟩ + (oi h c : L'.K) := Subtype.ext e
  have i : IsIntegral (𝓞 L'.K) (⟨θ, m⟩ : L'.K) :=
    ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (oi h c)), by monicity!, by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [sq, e']; exact sub_self _⟩
  exact ⟨⟨⟨θ, m⟩, isIntegral_trans (A := 𝓞 L'.K) _ i⟩, rfl, RingOfIntegers.ext e'⟩

theorem quad_ext (h : L ≤ L') {θ : Om} (c : 𝓞 L.K) (e : θ * θ = θ + (c : L.K))
    (g : L'.K = L.K ⊔ ℚ⟮θ⟯) (q : TotallyRealFieldFinitePlace L) (h1 : 1 + 4 * c ∈ q.asIdeal) (h2 : 1 + 4 * c ∉ q.asIdeal ^ 2) :
    rk L L' = 2 ∧ (∀ w, c ∈ (finitePlaceBelow h w).asIdeal → deg h (.inl w) = 1) ∧
    ∀ w, 1 + 4 * c ∈ (finitePlaceBelow h w).asIdeal → 1 + 4 * c ∉ (finitePlaceBelow h w).asIdeal ^ 2 → placeRamificationIdx h w = 2 := by
  classical
  let _ := (incl h).toAlgebra
  obtain ⟨t, ht, et⟩ := exists_theta h c e g
  have rp : ∀ x : L'.K, ∃ u v : L.K, x = algebraMap _ _ u + algebraMap _ _ v * (t : L'.K) := fun x => by
    obtain ⟨u, hu, v, hv, e⟩ := repr_quad (x := x) (c : L.K).2 e (g.le x.2)
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, Subtype.ext (by rw [e, ← ht]; rfl)⟩
  have le : rk L L' ≤ 2 := by
    rw [rk_eq h]
    refine (finrank_le_of_span_eq_top (v := ![1, (t : L'.K)]) (eq_top_iff.2 fun x _ => ?_)).trans
      (by simp)
    obtain ⟨u, v, rfl⟩ := rp x
    rw [Algebra.algebraMap_eq_smul_one u, ← Algebra.smul_def]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have ram : ∀ w, 1 + 4 * c ∈ (finitePlaceBelow h w).asIdeal → 1 + 4 * c ∉ (finitePlaceBelow h w).asIdeal ^ 2 →
      2 ≤ placeRamificationIdx h w := fun w a b => by
    have e2 : oi h (1 + 4 * c) = (2 * t - 1) ^ 2 := by
      rw [map_add, map_mul, map_one, map_ofNat]; linear_combination (-4) * et
    have : oi h (1 + 4 * c) ∈ w.asIdeal := a
    refine two_le_eIdx h w a b ?_
    rw [e2] at this ⊢
    exact Ideal.pow_mem_pow (w.isPrime.mem_of_pow_mem 2 this) 2
  have r2 : rk L L' = 2 := by
    obtain ⟨w, rfl⟩ := exists_above h q
    exact le_antisymm le ((ram w h1 h2).trans (eIdx_le h w))
  refine ⟨r2, fun w hw => ?_, fun w a b => le_antisymm (r2 ▸ eIdx_le h w) (ram w a b)⟩
  have : Algebra.IsQuadraticExtension L.K L'.K := ⟨(rk_eq h).symm.trans r2⟩
  have : Nontrivial (L'.K ≃ₐ[L.K] L'.K) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, ← rk_eq h, r2]; norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : L'.K ≃ₐ[L.K] L'.K)
  let s : 𝓞 L'.K →+* 𝓞 L'.K := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  have so : ∀ x, s (oi h x) = oi h x := fun x => RingOfIntegers.ext (σ.commutes (x : L.K))
  have st : s t = 1 - t := by
    have a := congrArg s et
    rw [map_mul, map_add, so] at a
    have : (s t - t) * (s t - (1 - t)) = 0 := by linear_combination a - et
    refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun b => hσ (AlgEquiv.ext fun x => ?_))
    have b : σ t = t := congrArg (fun z : 𝓞 L'.K => (z : L'.K)) (sub_eq_zero.1 b)
    obtain ⟨u, v, rfl⟩ := rp x
    simp [b]
  have cm : (w.asIdeal.comap s).comap (oi h) = (finitePlaceBelow h w).asIdeal := by
    ext x; rw [Ideal.mem_comap, Ideal.mem_comap, so]; rfl
  have := w.isPrime
  let w' : TotallyRealFieldFinitePlace L' := ⟨w.asIdeal.comap s, inferInstance, fun e => (finitePlaceBelow h w).ne_bot (by
    rw [← cm, e]; exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective L.K L'.K))⟩
  have bw : finitePlaceBelow h w' = finitePlaceBelow h w := HeightOneSpectrum.ext cm
  have ne : w ≠ w' := fun e => by
    have a : ∀ x, x ∈ w.asIdeal → s x ∈ w.asIdeal := fun x hx => (e ▸ hx : x ∈ w'.asIdeal)
    have b : t * (t - 1) ∈ w.asIdeal := by
      rw [show t * (t - 1) = oi h c by linear_combination et]; exact hw
    refine this.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rcases this.mem_or_mem b with b | b
    · simpa [st] using add_mem (a _ b) b
    · have := a _ b
      rw [map_sub, map_one, st] at this
      have := neg_mem (add_mem this b)
      rwa [show -(1 - t - 1 + (t - 1)) = 1 by ring] at this
  have sm := sum_deg h (.inl (finitePlaceBelow h w))
  have sub : ({.inl w, .inl w'} : Finset (Pl L')) ⊆ above h (.inl (finitePlaceBelow h w)) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [bw]
  have := Finset.sum_le_sum_of_subset (f := deg h) sub
  rw [Finset.sum_pair (by simpa using ne), sm, r2] at this
  have p1 : 0 < deg h (.inl w) := Nat.mul_pos (eIdx_pos h w) (fIdx_pos h w)
  have p2 : 0 < deg h (.inl w') := Nat.mul_pos (eIdx_pos h w') (fIdx_pos h w')
  omega
end SymmetricPowerDeduction.GlobalParameters₂
end
section
open NumberField IsDedekindDomain Filter IntermediateField
namespace SymmetricPowerDeduction.GlobalParameters₂
variable {F K L : TotallyRealSubfield}

theorem infinite_FP (F : TotallyRealSubfield) : Infinite (TotallyRealFieldFinitePlace F) := by
  choose v hv using fun p : Nat.Primes => exists_liesOverRationalPrime F p p.2
  exact Infinite.of_injective v fun p q e => by
    by_contra h
    exact not_liesOverRationalPrime_and_of_coprime (v p) ((Nat.coprime_primes p.2 q.2).2 fun e => h (Subtype.ext e))
      ⟨hv p, e ▸ hv q⟩

theorem exists_c (D : Finset (TotallyRealFieldFinitePlace F)) (v : TotallyRealFieldFinitePlace F) (hD : v ∉ D) (h2 : ¬ Dv v 2) : ∃ c : 𝓞 F.K,
    (∀ p ∈ D, c ∈ p.asIdeal) ∧ 1 + 4 * c ∈ v.asIdeal ∧ 1 + 4 * c ∉ v.asIdeal ^ 2 ∧
    ∀ φ : F.K →+* ℂ, 0 < (φ (c : F.K)).re := by
  let I : Ideal (𝓞 F.K) := ∏ p ∈ D, p.asIdeal
  have hI : ∀ p ∈ D, I ≤ p.asIdeal := fun p hp => Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp)
  have mx := v.isMaximal
  have c1 : IsCoprime (Ideal.span {(4 : 𝓞 F.K)} * I) (v.asIdeal ^ 2) := by
    refine IsCoprime.pow_right (IsCoprime.mul_left ?_ (IsCoprime.prod_left fun p hp =>
      p.isCoprime_of_ne v fun e => hD (e ▸ hp)))
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    have := mx.eq_of_le h le_sup_right
    have : (2 : 𝓞 F.K) ^ 2 ∈ v.asIdeal := by
      rw [this]; exact Ideal.mem_sup_left (Ideal.subset_span (by norm_num))
    exact h2 (by simpa [Dv] using v.isPrime.mem_of_pow_mem 2 this)
  obtain ⟨x, hx, y, hy, e⟩ := Ideal.isCoprime_iff_exists.1 c1
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
  obtain ⟨π, p1, p2⟩ := Ideal.exists_mem_pow_notMem_pow_succ v.asIdeal v.ne_bot v.isPrime.ne_top 1
  rw [pow_one] at p1
  let n := Ideal.absNorm (I * v.asIdeal ^ 2)
  have n0 : n ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun p _ => p.ne_bot) (pow_ne_zero _ v.ne_bot))
  have nm : (n : 𝓞 F.K) ∈ I * v.asIdeal ^ 2 := Ideal.absNorm_mem _
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ φ : F.K →+* ℂ, ‖φ (((π - 1) * z : 𝓞 F.K) : F.K)‖)
  have key : 1 + 4 * ((π - 1) * z + N * n) - π ∈ v.asIdeal ^ 2 := by
    rw [show 1 + 4 * ((π - 1) * z + N * n) - π = (1 - π) * y + 4 * N * (n : 𝓞 F.K) by
      linear_combination (π - 1) * e]
    exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ (Ideal.mul_le_inf nm).2)
  refine ⟨(π - 1) * z + N * n, fun p hp => hI p hp (add_mem (I.mul_mem_left _ hz)
    (I.mul_mem_left _ (Ideal.mul_le_inf nm).1)), ?_, fun h => p2 ?_, fun φ => ?_⟩
  · simpa using add_mem (Ideal.pow_le_self two_ne_zero key) p1
  · simpa using sub_mem h key
  · have a := Finset.single_le_sum (f := fun φ : F.K →+* ℂ => ‖φ (((π - 1) * z : 𝓞 F.K) : F.K)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ φ)
    have b := (abs_le.1 (Complex.abs_re_le_norm (φ (((π - 1) * z : 𝓞 F.K) : F.K)))).1
    have e : φ (((π - 1) * z + N * n : 𝓞 F.K) : F.K)
        = φ (((π - 1) * z : 𝓞 F.K) : F.K) + ((N * n : ℕ) : ℂ) := by simp
    have c : (N : ℝ) ≤ (N * n : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
    rw [e, Complex.add_re, Complex.natCast_re]; linarith

theorem real_root {z c : ℂ} (e : z * z = z + c) (h : c.im = 0) (h' : 0 < c.re) :
    starRingEnd ℂ z = z := by
  rw [Complex.conj_eq_iff_im]
  have a := congrArg Complex.re e; have b := congrArg Complex.im e
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, h] at a b
  by_contra n
  have : z.re = 1 / 2 := by
    have : z.im * (2 * z.re - 1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left n; linarith
  rw [this] at a; nlinarith [sq_nonneg z.im]

theorem adj (L : TotallyRealSubfield) {θ : Om} (c : L.K) (e : θ * θ = θ + c) (hc : ∀ φ : L.K →+* ℂ, 0 < (φ c).re) :
    ∃ L' : TotallyRealSubfield, L'.K = L.K ⊔ ℚ⟮θ⟯ := by
  have := L.fd; have := L.tr
  have : FiniteDimensional ℚ ℚ⟮θ⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral θ)
  refine ⟨⟨L.K ⊔ ℚ⟮θ⟯, inferInstance, ⟨fun w => ?_⟩⟩, rfl⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  set φ := w.embedding
  let i : L.K →+* ↥(L.K ⊔ ℚ⟮θ⟯) := (IntermediateField.inclusion le_sup_left).toRingHom
  have re : ∀ x, starRingEnd ℂ (φ (i x)) = φ (i x) := fun x =>
    RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal
      (φ.comp i))) x
  let t : ↥(L.K ⊔ ℚ⟮θ⟯) := ⟨θ, (le_sup_right : ℚ⟮θ⟯ ≤ _) (mem_adjoin_simple_self ℚ θ)⟩
  have et : t * t = t + i c := Subtype.ext e
  have rt : starRingEnd ℂ (φ t) = φ t := real_root (c := φ (i c)) (by rw [← map_mul, et, map_add])
    (Complex.conj_eq_iff_im.1 (re c)) (hc (φ.comp i))
  ext x
  obtain ⟨u, hu, v, hv, e⟩ := repr_quad c.2 e x.2
  have : x = i ⟨u, hu⟩ + i ⟨v, hv⟩ * t := Subtype.ext e
  rw [ComplexEmbedding.conjugate_coe_eq, this, map_add, map_mul, map_add, map_mul, re, re, rt]

theorem quad (h : F ≤ K) (D B : Finset (TotallyRealFieldFinitePlace F)) : ∃ (F' K' : TotallyRealSubfield) (hF : F ≤ F')
    (hK : K ≤ K') (_ : F' ≤ K'), K'.K = K.K ⊔ F'.K ∧ rk F F' = 2 ∧ rk K K' = 2 ∧
    (∀ v', finitePlaceBelow hF v' ∈ D → deg hF (.inl v') = 1) ∧
    (∀ w', finitePlaceBelow h (finitePlaceBelow hK w') ∈ D → deg hK (.inl w') = 1) ∧
    ∃ v₁ ∉ B, (∀ v', finitePlaceBelow hF v' = v₁ → placeRamificationIdx hF v' = 2) ∧
      ∀ w', finitePlaceBelow h (finitePlaceBelow hK w') = v₁ → placeRamificationIdx hK w' = 2 := by
  have := infinite_FP F
  obtain ⟨v, hv⟩ := ((((unram h).image (finitePlaceBelow h)).union (finite_liesOverRationalPrime F 2 two_ne_zero)).union
    (D.finite_toSet.union B.finite_toSet)).exists_notMem
  simp only [Set.mem_union, not_or, Finset.mem_coe, Set.mem_image, not_exists, not_and] at hv
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := hv
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_c D v v3 v2
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (k := Om)
    (Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C ((c : F.K) : Om))) (by
      rw [show Polynomial.degree _ = 2 by compute_degree!]; norm_num)
  have e : θ * θ = θ + (c : F.K) := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C] at hθ
    linear_combination hθ
  have e' : θ * θ = θ + (oi h c : K.K) := e
  obtain ⟨F', gF⟩ := adj F c e c4
  obtain ⟨K', gK⟩ := adj K (oi h c : K.K) e' fun φ => c4 (φ.comp (incl h))
  have hF : F ≤ F' := show F.K ≤ F'.K from gF ▸ le_sup_left
  have hK : K ≤ K' := show K.K ≤ K'.K from gK ▸ le_sup_left
  have eK : K'.K = K.K ⊔ F'.K := by
    rw [gK, gF, ← sup_assoc, sup_eq_left.2 (show F.K ≤ K.K from h)]
  have up : ∀ q, finitePlaceBelow h q = v → 1 + 4 * oi h c ∈ q.asIdeal ∧ 1 + 4 * oi h c ∉ q.asIdeal ^ 2 := by
    rintro q rfl
    have a : oi h (1 + 4 * c) = 1 + 4 * oi h c := by rw [map_add, map_mul, map_one, map_ofNat]
    refine ⟨a ▸ c2, fun b => ?_⟩
    have := two_le_eIdx h q c2 c3 (a ▸ b)
    exact v1 q (show ¬ placeRamificationIdx h q = 1 by omega) rfl
  obtain ⟨q, hq⟩ := exists_above h v
  obtain ⟨a1, a2, a3⟩ := quad_ext hF c e gF v c2 c3
  obtain ⟨b1, b2, b3⟩ := quad_ext hK (oi h c) e' gK q (up q hq).1 (up q hq).2
  exact ⟨F', K', hF, hK, show F'.K ≤ K'.K from eK ▸ le_sup_right, eK, a1, b1,
    fun w hw => a2 w (c1 _ hw), fun w hw => b2 w (c1 _ hw), v, v4,
    fun w hw => a3 w (hw ▸ c2) (hw ▸ c3), fun w hw => b3 w (up _ hw).1 (up _ hw).2⟩

theorem fieldFacts : FieldFacts := ⟨sum_deg, unram, quad⟩
end SymmetricPowerDeduction.GlobalParameters₂
end
section
open Matrix Topology Filter
namespace SymmetricPowerDeduction.GlobalParameters₂
section
variable {k I J G : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem single_mem {W : Submodule k (I → k)} {d : I → k} (hd : Function.Injective d)
    (h : ∀ w ∈ W, diagonal d *ᵥ w ∈ W) {w} (hw : w ∈ W) {p} (hp : w p ≠ 0) :
    Pi.single p (1 : k) ∈ W := by
  have key : ∀ s : Finset I, (fun i => (∏ q ∈ s, (d i - d q)) * w i) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hw
    | insert a s ha ih =>
      convert W.sub_mem (h _ ih) (W.smul_mem (d a) ih) using 1
      funext i; simp [Finset.prod_insert ha, mulVec_diagonal]; ring
  have hc : (∏ q ∈ Finset.univ.erase p, (d p - d q)) * w p ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun q hq =>
      sub_ne_zero.2 fun e => (Finset.mem_erase.1 hq).1 (hd e).symm) hp
  convert W.smul_mem ((∏ q ∈ Finset.univ.erase p, (d p - d q)) * w p)⁻¹ (key (Finset.univ.erase p))
    using 1
  funext i
  by_cases e : i = p
  · subst e; simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc]
  · have : ∏ q ∈ Finset.univ.erase p, (d i - d q) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ i⟩) (sub_self _)
    rw [Pi.single_eq_of_ne e, Pi.smul_apply, this]; simp

def Irr (x : G → Matrix I I k) (U : Set G) : Prop :=
  ∀ V : Submodule k (I → k), (∀ u ∈ U, ∀ w ∈ V, x u *ᵥ w ∈ V) → V = ⊥ ∨ V = ⊤

theorem Irr.conn {x : G → Matrix I I k} {U} (h : Irr x U) (S : Set I)
    (hS : ∀ u ∈ U, ∀ i ∈ S, ∀ i', x u i' i ≠ 0 → i' ∈ S) {i} (hi : i ∈ S) (i') : i' ∈ S := by
  let V : Submodule k (I → k) :=
    { carrier := {v | ∀ i ∉ S, v i = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv i hi => by simp [hv i hi] }
  rcases h V (fun u hu w hw j hj => Finset.sum_eq_zero fun l _ => by
    by_cases hl : l ∈ S
    · have : x u j l = 0 := by_contra fun e => hj (hS u hu l hl j e)
      simp [this]
    · simp [hw l hl]) with e | e
  · have : Pi.single i (1 : k) ∈ V := fun j hj => Pi.single_eq_of_ne (fun e : j = i => hj (e ▸ hi)) _
    rw [e, Submodule.mem_bot] at this
    simpa using congrFun this i
  · by_contra h'
    have : Pi.single i' (1 : k) ∈ V := e ▸ Submodule.mem_top
    simpa using this i' h'

theorem core {x : G → Matrix I I k} {y : G → Matrix J J k} {U : Set G} (hx : Irr x U)
    (hy : Irr y U) (dx : ∀ u ∈ U, ∀ i, x u i i ≠ 0) (dy : ∀ u ∈ U, ∀ j, y u j j ≠ 0)
    {d : I × J → k} (hd : Function.Injective d) (W : Submodule k (I × J → k))
    (h : ∀ w ∈ W, diagonal d *ᵥ w ∈ W)
    (hW : ∀ u ∈ U, ∀ w ∈ W, kroneckerMap (· * ·) (x u) (y u) *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases e : W = ⊥
  · exact .inl e
  obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  have h1 := single_mem hd h hw hp
  have step : ∀ u ∈ U, ∀ p q : I × J, Pi.single p (1 : k) ∈ W → x u q.1 p.1 * y u q.2 p.2 ≠ 0 →
      Pi.single q (1 : k) ∈ W := fun u hu p q hp hq =>
    single_mem hd h (hW u hu _ hp) (by simpa using hq)
  have all : ∀ q : I × J, Pi.single q (1 : k) ∈ W := fun q => by
    have a : Pi.single (q.1, p.2) (1 : k) ∈ W :=
      hx.conn {i | (Pi.single (i, p.2) (1 : k) : I × J → k) ∈ W}
        (fun u hu i hi i' e => step u hu (i, p.2) (i', p.2) hi (mul_ne_zero e (dy u hu _))) h1 _
    exact hy.conn {j | (Pi.single (q.1, j) (1 : k) : I × J → k) ∈ W}
        (fun u hu j hj j' e => step u hu (q.1, j) (q.1, j') hj (mul_ne_zero (dx u hu _) e)) a _
  refine .inr (eq_top_iff.2 fun v _ => ?_)
  rw [pi_eq_sum_univ' v]
  exact W.sum_mem fun q _ => W.smul_mem _ (all q)

theorem Irr.conj {x : G → Matrix I I k} {U} (h : Irr x U) {A B : Matrix I I k} (e : A * B = 1) :
    Irr (fun u => B * x u * A) U := fun V hV => by
  have e' : B * A = 1 := mul_eq_one_comm.1 e
  rcases h (V.comap B.mulVecLin) (fun u hu w hw => by
    have := hV u hu _ hw
    simpa [mulVec_mulVec, mul_assoc, e] using this) with h | h
  · refine .inl (eq_bot_iff.2 fun v hv => ?_)
    have : A *ᵥ v ∈ V.comap B.mulVecLin := by simpa [mulVec_mulVec, e'] using hv
    rw [h, Submodule.mem_bot] at this
    have := congrArg (B *ᵥ ·) this
    simpa [mulVec_mulVec, e'] using this
  · refine .inr (eq_top_iff.2 fun v _ => ?_)
    have : A *ᵥ v ∈ V.comap B.mulVecLin := h ▸ Submodule.mem_top
    simpa [mulVec_mulVec, e'] using this

theorem zariski {x : G → Matrix I I k} {y : G → Matrix J J k} {U : Set G} {g g'}
    (hz : ∀ p : MvPolynomial ((I × I) ⊕ (J × J)) k,
      (∀ u ∈ U, p.eval (Sum.elim (fun a => x u a.1 a.2) fun a => y u a.1 a.2) = 0) →
      p.eval (Sum.elim (fun a => g a.1 a.2) fun a => g' a.1 a.2) = 0)
    (W : Submodule k (I × J → k))
    (hW : ∀ u ∈ U, ∀ w ∈ W, kroneckerMap (· * ·) (x u) (y u) *ᵥ w ∈ W) :
    ∀ w ∈ W, kroneckerMap (· * ·) g g' *ᵥ w ∈ W := fun w hw => by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have ev : ∀ (m : Matrix I I k) (m' : Matrix J J k), φ (kroneckerMap (· * ·) m m' *ᵥ w) =
      (∑ s : I × J, (∑ t : I × J, MvPolynomial.X (.inl (s.1, t.1)) * MvPolynomial.X (.inr (s.2, t.2))
        * MvPolynomial.C (w t)) * MvPolynomial.C (φ fun j => if s = j then 1 else 0) :
        MvPolynomial ((I × I) ⊕ (J × J)) k).eval
        (Sum.elim (fun a => m a.1 a.2) fun a => m' a.1 a.2) := fun m m' => by
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mulVec, dotProduct]
  rw [ev]
  exact hz _ fun u hu => by
    rw [← ev]; exact (Submodule.mem_dualAnnihilator _).1 hφ _ (hW u hu w hw)
end

theorem small_open {K : TotallyRealSubfield} {s : Set (GG K)} (hs : s ∈ 𝓝 1) :
    ∃ U : Subgroup (GG K), IsOpen (U : Set (GG K)) ∧ (U : Set (GG K)) ⊆ s := by
  obtain ⟨t, ht, e⟩ := (mem_nhds_subtype _ _ _).1 hs
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff ℚ Om t).1 ht
  exact ⟨E.fixingSubgroup.subgroupOf (GG K),
    E.fixingSubgroup_isOpen.preimage continuous_subtype_val, fun u hu => e (h hu)⟩

theorem irreducible_tensor {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} (r r' : MatrixGaloisRep ι K) (c : r.IsContinuousRep) (c' : r'.IsContinuousRep)
    (hr : ∀ U : Subgroup (GG K), IsOpen (U : Set (GG K)) → Irr r.ρ U)
    (hr' : ∀ U : Subgroup (GG K), IsOpen (U : Set (GG K)) → Irr r'.ρ U)
    {M M' : Multiset ℤ} (hM : (M.bind fun a => M'.map (a + ·)).Nodup) {g g'} (hg : HasPrimePowerEigenvalues g M)
    (hg' : HasPrimePowerEigenvalues g' M') (U : Subgroup (GG K)) (hU : IsOpen (U : Set (GG K)))
    (hz : ∀ p : MvPolynomial ((Fin r.n × Fin r.n) ⊕ (Fin r'.n × Fin r'.n)) ι.k,
        (∀ u ∈ U, p.eval (Sum.elim (fun x => r.ρ u x.1 x.2) fun x => r'.ρ u x.1 x.2) = 0) →
        p.eval (Sum.elim (fun x => g x.1 x.2) fun x => g' x.1 x.2) = 0) :
    Irr (r.kroneckerTensorProduct r').ρ U := by
  obtain ⟨A, B, a, e, rfl, hg⟩ := hg
  obtain ⟨A', B', a', e', rfl, hg'⟩ := hg'
  have f : B * A = 1 := mul_eq_one_comm.1 e
  have f' : B' * A' = 1 := mul_eq_one_comm.1 e'
  have nb : ∀ {n} (x : GG K →* Matrix (Fin n) (Fin n) ι.k) (A B : Matrix (Fin n) (Fin n) ι.k),
      Continuous x → B * A = 1 → ∀ᶠ u in 𝓝 (1 : GG K), ∀ i, (B * x u * A) i i ≠ 0 :=
    fun x A B c f => eventually_all.2 fun i => by
      have : Continuous fun u => (B * x u * A) i i :=
        ((continuous_const.matrix_mul c).matrix_mul continuous_const).matrix_elem i i
      exact this.continuousAt.eventually_ne (by simp [f])
  obtain ⟨U', o, hs⟩ := small_open
    (inter_mem (hU.mem_nhds U.one_mem) ((nb r.ρ A B c f).and (nb r'.ρ A' B' c' f')))
  intro V hV
  let E := finProdFinEquiv (m := r.n) (n := r'.n)
  let V₁ : Submodule ι.k (Fin r.n × Fin r'.n → ι.k) := V.comap (LinearMap.funLeft _ _ E.symm)
  have s1 : ∀ u ∈ U, ∀ w ∈ V₁, kroneckerMap (· * ·) (r.ρ u) (r'.ρ u) *ᵥ w ∈ V₁ := fun u hu w hw => by
    have := hV u hu _ hw
    change (kroneckerMap (· * ·) (r.ρ u) (r'.ρ u)).submatrix E.symm E.symm *ᵥ (w ∘ E.symm) ∈ V
      at this
    rw [submatrix_mulVec_equiv] at this
    simp only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this
    exact this
  have s2 := zariski hz V₁ s1
  let V₂ := V₁.comap (kroneckerMap (· * ·) A A').mulVecLin
  have tr : ∀ m m', (∀ w ∈ V₁, kroneckerMap (· * ·) m m' *ᵥ w ∈ V₁) →
      ∀ w ∈ V₂, kroneckerMap (· * ·) (B * m * A) (B' * m' * A') *ᵥ w ∈ V₂ := fun m m' h w hw => by
    have := h _ hw
    simp only [V₂, Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← mul_kronecker_mul,
      ← mul_assoc, e, e', one_mul] at this ⊢
    exact this
  have inj : Function.Injective fun p : Fin r.n × Fin r'.n => (ι.l : ι.k) ^ a p.1 * (ι.l : ι.k) ^ a' p.2 := by
    have h0 : (ι.l : ι.k) ≠ 0 := Nat.cast_ne_zero.2 ι.pr.out.ne_zero
    have hM' : (Finset.univ.val.map fun p : Fin r.n × Fin r'.n => a p.1 + a' p.2).Nodup := by
      rw [← Finset.univ_product_univ, Finset.product_val]
      simpa only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.bind_map,
        Multiset.map_map, Function.comp_def] using hM
    intro p q h
    simp only [← zpow_add₀ h0] at h
    have h : ((ι.l : ℚ) ^ (a p.1 + a' p.2)) = (ι.l : ℚ) ^ (a q.1 + a' q.2) := by
      apply (algebraMap ℚ ι.k).injective; simpa using h
    have h := zpow_right_injective₀ (by exact_mod_cast ι.pr.out.pos)
      (by exact_mod_cast ι.pr.out.one_lt.ne') h
    exact Multiset.inj_on_of_nodup_map hM' p (by simp) q (by simp) h
  have := core ((hr U' o).conj e) ((hr' U' o).conj e') (fun u hu => (hs hu).2.1)
    (fun u hu => (hs hu).2.2) inj V₂ (by
      have := tr _ _ s2
      rw [hg, hg'] at this
      simp only [← mul_assoc, f, f', one_mul] at this
      simp only [mul_assoc, f, f', mul_one, diagonal_kronecker_diagonal] at this
      exact this) fun u hu => tr _ _ (s1 u (hs hu).1)
  have AB : ∀ z, kroneckerMap (· * ·) A A' *ᵥ (kroneckerMap (· * ·) B B' *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, ← mul_kronecker_mul, e, e', one_kronecker_one, one_mulVec]
  have mem : ∀ v, v ∈ V ↔ kroneckerMap (· * ·) B B' *ᵥ (v ∘ E) ∈ V₂ := fun v => by
    simp only [V₂, Submodule.mem_comap, mulVecLin_apply, AB]
    change v ∈ V ↔ (v ∘ E) ∘ E.symm ∈ V
    rw [show (v ∘ E) ∘ E.symm = v from funext fun i => congrArg v (E.apply_symm_apply i)]
    exact Iff.rfl
  rcases this with h | h
  · refine .inl (eq_bot_iff.2 fun v hv => ?_)
    have := (mem v).1 hv
    rw [h, Submodule.mem_bot] at this
    have h2 := AB (v ∘ E)
    rw [this, mulVec_zero] at h2
    exact funext fun i => (congrArg v (E.apply_symm_apply i)).symm.trans (congrFun h2 (E.symm i)).symm
  · exact .inr (eq_top_iff.2 fun v _ => (mem v).2 (h ▸ Submodule.mem_top))
end SymmetricPowerDeduction.GlobalParameters₂
end
section
open Filter Matrix Topology
namespace SymmetricPowerDeduction.GlobalParameters₂
open Loc AutomorphicData
variable {W : AutomorphicData} {K F E : TotallyRealSubfield} {ι : PrimeWithPadicComplexIso}

theorem continuous_tensor₂ {r r' : MatrixGaloisRep ι K} (c : r.IsContinuousRep) (c' : r'.IsContinuousRep) : (r.kroneckerTensorProduct r').IsContinuousRep :=
  continuous_matrix fun i j => (c.matrix_elem _ _).mul (c'.matrix_elem _ _)
theorem orthogonal_tensor {r r' : MatrixGaloisRep ι K} (c : r.Orth) (c' : r'.Orth) : (r.kroneckerTensorProduct r').Orth := by
  obtain ⟨J, a, b, c⟩ := c
  obtain ⟨J', a', b', c'⟩ := c'
  refine ⟨reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) J J'), ?_, ?_, fun g => ?_⟩
  · ext i j
    exact congrArg₂ (· * ·) (a.apply _ _) (a'.apply _ _)
  · have := det_reindex_self finProdFinEquiv (kroneckerMap (· * ·) J J')
    rw [det_kronecker] at this
    exact this ▸ mul_ne_zero (pow_ne_zero _ b) (pow_ne_zero _ b')
  · have : (reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) (r.ρ g) (r'.ρ g)))ᵀ *
        reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) J J') *
        reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) (r.ρ g) (r'.ρ g)) =
        reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) J J') := by
      simp only [reindex_apply, transpose_submatrix, submatrix_mul_equiv, ← kroneckerMap_transpose,
        ← mul_kronecker_mul, c, c']
    exact this
theorem orth_res (h : F ≤ K) {r : MatrixGaloisRep ι F} (c : r.Orth) : (r.res h).Orth :=
  let ⟨J, a, b, c⟩ := c; ⟨J, a, b, fun _ => c _⟩
theorem cont_twist {r : MatrixGaloisRep ι K} (c : r.IsContinuousRep) {χ : GG K →* ℂˣ} {L : TotallyRealSubfield} (h : TrivOn χ L) :
    (r.twist χ).IsContinuousRep := by
  have : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    have o : IsOpen {u : GG K | (g⁻¹ * u).1 ∈ GG L} :=
      (isOpen_absoluteGaloisSubgroup L).preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id))
    filter_upwards [o.mem_nhds (by simp)] with u hu
    have := h _ hu
    rw [map_mul, map_inv, inv_mul_eq_one] at this; exact this.symm
  exact (this.comp fun x : ℂˣ => ι.e.symm x).continuous.smul c
theorem irred_twist {r : MatrixGaloisRep ι K} (c : r.Irred) (χ : GG K →* ℂˣ) : (r.twist χ).Irred :=
  ⟨c.1, fun (V : Submodule ι.k (Fin r.n → ι.k)) hV => c.2 V fun g w hw => by
    have h0 : ι.e.symm (χ g) ≠ 0 := by simp
    have : (ι.e.symm (χ g) • r.ρ g) *ᵥ w ∈ V := hV g w hw
    rw [smul_mulVec] at this
    have := Submodule.smul_mem (R := ι.k) (M := Fin r.n → ι.k) V (ι.e.symm (χ g))⁻¹ this
    rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this⟩
theorem irred_res (h : F ≤ K) {r : MatrixGaloisRep ι F} (hn : 0 < r.n)
    (hr : ∀ U : Subgroup (GG F), IsOpen (U : Set (GG F)) → Irr r.ρ U) : (r.res h).Irred :=
  ⟨hn, fun V hV => hr ((GG K).subgroupOf (GG F)) ((isOpen_absoluteGaloisSubgroup K).preimage continuous_subtype_val) V
    fun u hu w hw => hV ⟨u, hu⟩ w hw⟩

theorem schur (h : E ≤ K) {r : MatrixGaloisRep ι E} (hr : (r.res h).Irred) {χ : GG E →* ℂˣ} (hχ : TrivOn χ K)
    (i : (r.twist χ).Iso r) : χ = 1 := by
  obtain ⟨A, B, e, -, hA⟩ := i
  have hn : 0 < r.n := hr.1
  have : Nonempty (Fin r.n) := ⟨⟨0, hn⟩⟩
  change Matrix (Fin r.n) (Fin r.n) ι.k at A B
  replace hA : ∀ g, (ι.e.symm (χ g) • r.ρ g) * A = A * r.ρ g := hA
  replace e : A * B = 1 := e
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (K := ι.k) A.mulVecLin
  have hr2 : ∀ V : Submodule ι.k (Fin r.n → ι.k), (∀ g : GG K, ∀ w ∈ V,
    r.ρ ⟨g, GG_antitone h g.2⟩ *ᵥ w ∈ V) → V = ⊥ ∨ V = ⊤ := hr.2
  have := (hr2 (Module.End.eigenspace A.mulVecLin μ) fun g w hw => by
    have := hA ⟨g, GG_antitone h g.2⟩
    rw [hχ _ g.2, Units.val_one, map_one, one_smul] at this
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    change A *ᵥ (r.ρ ⟨g, GG_antitone h g.2⟩ *ᵥ w) = μ • (r.ρ ⟨g, GG_antitone h g.2⟩ *ᵥ w)
    rw [mulVec_mulVec, ← this, ← mulVec_mulVec, show A *ᵥ w = μ • w from hw, mulVec_smul]
    ).resolve_left hμ
  have hA' : ∀ w, A *ᵥ w = μ • w := fun w => Module.End.mem_eigenspace_iff.1
    (show w ∈ Module.End.eigenspace A.mulVecLin μ from this ▸ Submodule.mem_top)
  ext g
  have h1 := congrArg (· *ᵥ (r.ρ g⁻¹ *ᵥ (B *ᵥ 1))) (hA g)
  have h2 : μ • (B *ᵥ (1 : Fin r.n → ι.k)) = 1 := by rw [← hA', mulVec_mulVec, e, one_mulVec]
  simp only [← mulVec_mulVec, hA', smul_mulVec, mulVec_smul] at h1
  simp only [mulVec_mulVec (M := r.ρ g), ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
    one_mulVec, h2] at h1
  rw [smul_comm, h2] at h1
  have := congrFun h1 ⟨0, hn⟩
  simpa using this

theorem nodup_sum {M M' : Multiset ℤ} (h : M.Nodup) (h' : M'.Nodup)
    (g : ∀ a ∈ M, ∀ p ∈ M', ∀ p' ∈ M', p ≠ p' → 2 * |a| < |p - p'|) :
    (M.bind fun a => M'.map (a + ·)).Nodup := by
  refine Multiset.nodup_bind.2 ⟨fun a _ => h'.map (add_right_injective a),
    Multiset.Nodup.pairwise (fun a ha b hb hab => Multiset.disjoint_left.2 ?_) h⟩
  simp only [Multiset.mem_map]
  rintro x ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
  have h1 := g a ha p hp p' hp' (by omega)
  have h2 := g b hb p hp p' hp' (by omega)
  have := abs_sub a b
  rw [show p - p' = -(a - b) by omega, abs_neg] at h1 h2
  omega

theorem Comp.tensor₅ (H : Hyp W) {r r' : MatrixGaloisRep ι F} {Φ Φ' : W.Fam F} (c : Comp r Φ) (c' : Comp r' Φ')
    (t : ∀ v, IsTemperedParameter₂ (Φ (.inr v))) (t' : ∀ v, IsTemperedParameter₂ (Φ' (.inr v))) :
    Comp (r.kroneckerTensorProduct r') (tensorFamily₂ Φ Φ') where
  cont := continuous_tensor₂ c.cont c'.cont
  ht := ((H.gf.weilDeligne_tensor r r' c.cont c'.cont).2 c.ht c'.ht).1
  wd v hv := by rw [(H.gf.weilDeligne_tensor r r' c.cont c'.cont).1 v hv, c.wd v hv, c'.wd v hv]; rfl
  wt v := by
    rw [((H.gf.weilDeligne_tensor r r' c.cont c'.cont).2 c.ht c'.ht).2, ps_tensor H.lf, ← c.wt, ← c'.wt]
    simp [Multiset.map_bind, Multiset.bind_map]
  small v a ha := by rw [tempered_tensorParameter (t v) (t' v) a ha]; simp
  det v := detSign_tensorFamily_eq_zero H.lf _ _ v (c.det v) (c'.det v)
  cc := by
    filter_upwards [c.cc, c'.cc] with v h h'
    have l := H.lf.laws F (.inl v)
    refine ⟨l.unramified_tensorParameter h.1 h'.1, ?_⟩
    have hq : (W.loc F (.inl v)).q ≠ 0 := by rw [H.lf.q_eq]; exact_mod_cast (residueCard_pos₈ v).ne'
    rw [tensorFamily₂, l.satakeClass_tensorParameter hq h.1 h'.1, Multiset.prod_bind]
    have : ∀ (α : ℂ) (s : Multiset ℂ), (s.map (α * ·)).prod = α ^ s.card * s.prod := fun α s => by
      rw [Multiset.prod_map_mul]; simp
    simp only [this, h'.2, mul_one]
    rw [Multiset.prod_map_pow, Multiset.map_id', h.2, one_pow]

theorem restrictFamily_tensor (H : Hyp W) (h : F ≤ K) (φ ψ : W.Fam F) :
    RestrictFamily h (tensorFamily₂ φ ψ) = tensorFamily₂ (RestrictFamily h φ) (RestrictFamily h ψ) := funext fun w => H.lf.restrictTensor h _ w rfl _ _
theorem restrictFamily_dual (H : Hyp W) (h : F ≤ K) (φ : W.Fam F) :
    RestrictFamily h (dualFamily₂ φ) = dualFamily₂ (RestrictFamily h φ) := funext fun w => H.lf.res_dual h _ w rfl _
theorem tensorFamily_induced (H : Hyp W) (h : F ≤ K) (φ : W.Fam F) (ψ : W.Fam K) :
    tensorFamily₂ φ (InduceFamily h ψ) = InduceFamily h (tensorFamily₂ (RestrictFamily h φ) ψ) := funext fun v => by
  simp only [tensorFamily₂, InduceFamily, tensorParameter_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain rfl := (mem_above h).1 hw
  exact H.lf.proj h _ w rfl _ _

theorem tw_eq_iff (H : Hyp W) (h : E ≤ K) {r : MatrixGaloisRep ι E} {ρ : W.Cusp E} (c : Comp r (W.par ρ))
    (hr : (r.res h).Irred) {χ : GG E →* ℂˣ} (hχ : TrivOn χ K) : W.tw ρ (W.art χ) = ρ ↔ χ = 1 := by
  have e := H.af.par_tw ρ _ (H.gf.artinCharacter_rank χ K hχ)
  have wd : ∀ v, ¬ Dv v ι.l → W.WD (r.twist χ) v = W.par (W.tw ρ (W.art χ)) (.inl v) := fun v hv => by
    rw [H.gf.wd_twist r χ K c.cont hχ v hv, c.wd v hv, e]; rfl
  have i : r.Irred := ⟨hr.1, fun V hV => hr.2 V fun g => hV _⟩
  refine ⟨fun h' => schur h hr hχ (H.gf.cheb _ _ (cont_twist c.cont hχ) c.cont (irred_twist i χ) i
    ?_), fun h' => strong_multiplicity_one₃ H ?_⟩
  · filter_upwards [eventually_not_liesOverRationalPrime ι, c.cc] with v hv h2
    rw [wd v hv, h', c.wd v hv]; exact ⟨h2.1, rfl⟩
  · filter_upwards [eventually_not_liesOverRationalPrime ι] with v hv
    rw [← wd v hv, ← c.wd v hv]
    congr 1
    subst h'
    cases r; simp only [MatrixGaloisRep.twist]; congr 1; ext; simp

theorem tensorTransferPrimeRanks_of_hypotheses (H : Hyp W) (hO : IfOrd W) (hC : C1 W) : TensorTransferPrimeRanks W := by
  classical
  intro F m m' τ τ' hp hm hp' hm' G G' gap
  obtain ⟨g1, g2, g3, g4, -⟩ := id G
  obtain ⟨g1', g2', g3', g4', -⟩ := id G'
  have o : Odd (W.rank τ) := g1 ▸ hm
  have o' : Odd (W.rank τ') := g1' ▸ hm'
  obtain ⟨w, -, l⟩ := H.gf.auxiliaryCompatibilityDatum τ o g2 g3
  obtain ⟨w', -, l'⟩ := H.gf.auxiliaryCompatibilityDatum τ' o' g2' g3'
  set Φ := tensorFamily₂ (W.par τ) (W.par τ') with hΦ
  let R : ∀ ι, MatrixGaloisRep ι F := fun ι => (W.gal ι τ).kroneckerTensorProduct (W.gal ι τ')
  have c := fun ι => comp_gal H ι o g2 g3 g4
  have c' := fun ι => comp_gal H ι o' g2' g3' g4'
  have cR : ∀ ι, Comp (R ι) Φ := fun ι => (c ι).tensor₅ H (c' ι) (temperedAt_infinite_of_RA H g2) (temperedAt_infinite_of_RA H g2')
  have oR : ∀ ι, Odd (R ι).n := fun ι => by
    change Odd ((W.gal ι τ).n * (W.gal ι τ').n); rw [(l ι).1, (l' ι).1]; exact o.mul o'
  have orth : ∀ ι, (R ι).Orth := fun ι => orthogonal_tensor (l ι).2.2.1 (l' ι).2.2.1
  have nd : ∀ ι v, ((W.HT (W.gal ι τ) v).bind fun a => (W.HT (W.gal ι τ') v).map (a + ·)).Nodup :=
    fun ι v => by
    obtain ⟨M, hM, e⟩ := g2 v
    obtain ⟨M', hM', e'⟩ := g2' v
    have f := Multiset.map_injective Int.cast_injective (((c ι).wt v).trans e)
    have f' := Multiset.map_injective Int.cast_injective (((c' ι).wt v).trans e')
    rw [f, f']
    refine nodup_sum hM hM' fun a ha p hp q hq hne => ?_
    have := gap v a (e ▸ Multiset.mem_map_of_mem _ ha) p (e' ▸ Multiset.mem_map_of_mem _ hp) q
      (e' ▸ Multiset.mem_map_of_mem _ hq) (by exact_mod_cast hne)
    rw [← Int.cast_sub, Complex.norm_intCast, Complex.norm_intCast] at this
    exact_mod_cast this
  obtain ⟨v₀⟩ : Nonempty (TotallyRealFieldInfinitePlace F) := inferInstance
  have irr : ∀ ι : PrimeWithPadicComplexIso, ι.l ≠ 2 → ∀ {E : TotallyRealSubfield} (h : F ≤ E), ((R ι).res h).Irred := fun ι hι E h =>
    irred_res h (oR ι).pos fun U hU => by
      obtain ⟨g, g', a, a', z⟩ := H.gf.sen _ _ v₀ (c ι).cont (c' ι).cont (c ι).ht (c' ι).ht
      exact irreducible_tensor _ _ (c ι).cont (c' ι).cont
        (H.l12 F τ ι (g1 ▸ hp) o g2 g3 (galoisRep_irreducible_of_odd H hm G ι hι))
        (H.l12 F τ' ι (g1' ▸ hp') o' g2' g3' (galoisRep_irreducible_of_odd H hm' G' ι hι)) (nd ι v₀) a a' U hU (z U hU)
  obtain ⟨F₁, hg, aut⟩ := H.gf.potaut R (H.gf.weaklyCompatibleTensor _ _ w w') fun ι =>
    ⟨oR ι, (cR ι).cont, orth ι, fun v => by
      rw [((H.gf.weilDeligne_tensor _ _ (c ι).cont (c' ι).cont).2 (c ι).ht (c' ι).ht).2]; exact nd ι v,
      fun hι => irr ι hι le_rfl⟩
  obtain ⟨I, _, n, E, h, χ, hE, hsum, hcnt⟩ := brauerGal H.br hg
  obtain ⟨ι, e⟩ := exists_padicComplexIso 3 (by norm_num)
  obtain ⟨ι', e'⟩ := exists_padicComplexIso 5 (by norm_num)
  have h2 : ι.l ≠ 2 := by omega
  have au : ∀ i (ι : PrimeWithPadicComplexIso), ι.l ≠ 2 → Aut (W := W) ((R ι).res (h i)) := fun i ι hι =>
    H.gf.descent (hE i).1 _ (hE i).2.1 (oR ι) (cont_res _ (cR ι).cont) (orth_res _ (orth ι))
      (irr ι hι hg.1) (aut ι hι (irr ι hι hg.1))
  choose ρ hρ using fun i => exact2 H e e' ((cR ι).res H (h i)) ((cR ι').res H (h i)) (au i ι h2)
    (au i ι' (by omega))
  choose A uA hA using fun i => hC (h i) (W.tw (ρ i) (W.art (χ i)))
  have rk1 := fun i => H.gf.artinCharacter_rank (χ i) F₁ (hE i).2.2
  let X := fun i => InduceFamily (h i) (W.par (W.art (χ i)))
  have art : W.par (W.one F) + ∑ i, (-n i).toNat • X i = ∑ i, (n i).toNat • X i :=
    H.gf.artin I n E h χ (fun i => (hE i).2.2) hsum
  have one : ∀ φ : W.Fam F, tensorFamily₂ φ (W.par (W.one F)) = φ := fun φ => funext fun v => by
    rw [tensorFamily₂, H.af.par_one, (H.lf.laws F v).tensorParameter_one]
  have eA : ∀ i, isobaricParameter (A i) = tensorFamily₂ Φ (X i) := fun i => by
    rw [hA, tensorFamily_induced H, H.af.par_tw _ _ (rk1 i), hρ]
  have oB : ∀ i, Ord (tensorFamily₂ (tensorFamily₂ Φ (dualFamily₂ Φ)) (X i)) (if χ i = 1 then 1 else 0) := fun i => by
    have e1 : tensorFamily₂ (RestrictFamily (h i) (tensorFamily₂ Φ (dualFamily₂ Φ))) (W.par (W.art (χ i))) =
        tensorFamily₂ (W.par (W.tw (ρ i) (W.art (χ i)))) (dualFamily₂ (W.par (ρ i))) := by
      rw [restrictFamily_tensor H, restrictFamily_dual H, ← hρ, H.af.par_tw _ _ (rk1 i)]
      funext v
      have l := H.lf.laws (E i) v
      simp only [tensorFamily₂]; rw [l.tensorAssoc₂, l.tensorAssoc₂, l.tensorComm₂ (dualFamily₂ _ v)]
    rw [tensorFamily_induced H, e1]
    refine hO.ind _ ?_ ?_
    · filter_upwards [H.af.par_unr (W.tw (ρ i) (W.art (χ i))), H.af.par_unr (ρ i)] with v a b
      exact (H.lf.laws _ _).unramified_tensorParameter a ((H.lf.laws _ _).unramified_dualParameter b)
    · convert hO.rs (W.tw (ρ i) (W.art (χ i))) (ρ i) using 2
      exact (tw_eq_iff H (hE i).1.1 (hρ i ▸ (cR ι).res H (h i)) (irr ι h2 hg.1)
        (hE i).2.2).symm
  refine cancel hO Φ _ (∑ i, (n i).toNat • A i) (∑ i, (-n i).toNat • A i)
    (unitary_sum _ _ _ uA) (unitary_sum _ _ _ uA) ?_ ?_ _
    (ord_sum hO Finset.univ (fun i => (-n i).toNat) _ _ oB) ?_
  · simp only [isobaricParameter_sum_nsmul, eA, ← tensorFamily_sum_nsmul, ← art, tensorFamily_add, one]
  · intro h0
    have := congrArg parameterDim (congrFun h0 (.inr v₀))
    rw [hΦ, tensorFamily₂, (H.lf.laws F _).dim_tensorParameter, H.af.par_dim, H.af.par_dim] at this
    exact (o.mul o').pos.ne' this
  · have := ord_sum hO Finset.univ (fun i => (n i).toNat) _ _ oB
    rw [← tensorFamily_sum_nsmul, ← art, tensorFamily_add, one, tensorFamily_sum_nsmul] at this
    convert this using 1
    apply Nat.cast_injective (R := ℤ)
    push_cast
    refine (congrArg _ hcnt.symm).trans (Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    split_ifs <;> omega
end SymmetricPowerDeduction.GlobalParameters₂
end
