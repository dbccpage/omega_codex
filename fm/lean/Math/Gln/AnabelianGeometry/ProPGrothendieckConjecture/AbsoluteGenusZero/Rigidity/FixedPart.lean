import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.Statement

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ringHom_fixes_adjoin (f : F →+* F) (T : Set F) (hc : ∀ c, f (algebraMap k F c) = algebraMap k F c) (hT : ∀ z ∈ T, f z = z) :
    ∀ z ∈ adjoin k T, f z = z := by
  intro z hz
  induction hz using adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c => exact hc c
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem ringHom_map_adjoin_mem (f : F →+* F) (T : Set F) (N : IntermediateField k F) (hc : ∀ c, f (algebraMap k F c) ∈ N) (hT : ∀ z ∈ T, f z ∈ N) :
    ∀ z ∈ adjoin k T, f z ∈ N := by
  intro z hz
  induction hz using adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c => exact hc c
  | add x y _ _ a b => rw [map_add]; exact N.add_mem a b
  | inv x _ a => rw [map_inv₀]; exact N.inv_mem a
  | mul x y _ _ a b => rw [map_mul]; exact N.mul_mem a b

theorem algEquiv_fixes_constants {M : IntermediateField k F} (s : F ≃ₐ[M] F) (c : k) : s (algebraMap k F c) = algebraMap k F c :=
  s.commutes (algebraMap k M c)

theorem mem_ge_of_isAlgClosed [IsAlgClosed k] {M : IntermediateField k F} (s : F ≃ₐ[M] F) : s ∈ Ge M := by
  rintro ⟨z, hz⟩
  obtain ⟨c, rfl⟩ : z ∈ (algebraMap k F).range :=
    minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (IsAlgebraic.isIntegral hz)))
  exact algEquiv_fixes_constants s c

theorem exists_ge_conj_ringAut [IsAlgClosed k] {M : IntermediateField k F} (γ : RingAut F) (hM : ∀ z, γ z ∈ M ↔ z ∈ M) (s : Ge M) :
    ∃ s' : Ge M, ∀ z, s'.1 (γ z) = γ (s.1 z) := by
  let d : F ≃ₐ[M] F := { (RingEquiv.symm γ).trans (s.1.toRingEquiv.trans γ) with
    commutes' := fun c => by
      have h1 : (RingEquiv.symm γ) c.1 ∈ M := (hM _).1 (by simp)
      have h2 : s.1 ((RingEquiv.symm γ) c.1) = (RingEquiv.symm γ) c.1 := s.1.commutes ⟨_, h1⟩
      show γ (s.1 ((RingEquiv.symm γ) c.1)) = c.1
      rw [h2]; simp }
  refine ⟨⟨d, mem_ge_of_isAlgClosed d⟩, fun z => ?_⟩
  show γ (s.1 ((RingEquiv.symm γ) (γ z))) = _
  simp

theorem exists_map_root_eq_rootOfUnity_pow_mul {x y : F} {n : ℕ} {ζ : k} {D : Finset k} {e : k → ℤ} (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) (hy : y ≠ 0)
    (hp : y ^ n = ∏ v ∈ D, (x - algebraMap k F v) ^ e v) (γ : RingAut F) (g : k → k) (og : Og γ g) (hx : γ x = x) (hD : ∀ v ∈ D, g v = v) :
    ∃ i, γ y = algebraMap k F ζ ^ i * y := by
  have h1 : γ y ^ n = y ^ n := by
    rw [← map_pow, hp, map_prod]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [map_zpow₀, map_sub, hx, og v, hD v hv]
  have h2 : (γ y / y) ^ n = 1 := by rw [div_pow, h1, div_self (pow_ne_zero _ hy)]
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (algebraMap k F).injective).eq_pow_of_pow_eq_one h2
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hy]⟩

theorem map_mem_adjoin_pair_of_fixes {x y : F} {n : ℕ} {ζ : k} {D : Finset k} {e : k → ℤ} (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) (hy : y ≠ 0)
    (hp : y ^ n = ∏ v ∈ D, (x - algebraMap k F v) ^ e v) (γ : RingAut F) (g : k → k) (og : Og γ g) (hx : γ x = x) (hD : ∀ v ∈ D, g v = v) :
    ∀ z ∈ k⟮x, y⟯, γ z ∈ k⟮x, y⟯ := by
  obtain ⟨i, hi⟩ := exists_map_root_eq_rootOfUnity_pow_mul hn hζ hy hp γ g og hx hD
  have mx : x ∈ k⟮x, y⟯ := subset_adjoin _ _ (by simp)
  have my : y ∈ k⟮x, y⟯ := subset_adjoin _ _ (by simp)
  refine ringHom_map_adjoin_mem (γ : F →+* F) _ _ (fun c => ?_) ?_
  · show γ _ ∈ _
    rw [og c]; exact IntermediateField.algebraMap_mem _ _
  · rintro z (rfl | rfl)
    · show γ _ ∈ _
      rw [hx]; exact mx
    · show γ _ ∈ _
      rw [hi]; exact mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) my
end

theorem rigidityFixedPart_holds : RgE := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc O x y m ζ t D e hm hζ hy hp hO ht
  have onto : Function.Surjective h := mc.2.2.1
  refine ⟨fun s => ⟨fun ⟨a, b⟩ => ?_, fun a => ?_⟩, fun γ g og hx hD => ⟨fun z => ⟨fun hz => ?_, map_mem_adjoin_pair_of_fixes hm hζ hy hp γ g og hx hD z⟩, fun gz α xr q hq => ?_⟩,
    fun s γ α hγ xr q => ?_, fun k s hs => ?_⟩
  · refine ringHom_fixes_adjoin (s.1 : F →+* F) _ (algEquiv_fixes_constants s.1) ?_
    rintro z (rfl | rfl)
    · exact (hO s).1 a
    · have := ht s a
      rw [b, one_smul] at this
      exact this
  · have hs := (hO s).2 (a x (subset_adjoin _ _ (by simp)))
    refine ⟨hs, ?_⟩
    have := ht s hs
    rw [a y (subset_adjoin _ _ (by simp)), Algebra.smul_def] at this
    apply (algebraMap (PadicAlgCl p) F).injective
    rw [map_one]
    exact mul_right_cancel₀ hy (by rw [this, one_mul])
  · have := map_mem_adjoin_pair_of_fixes hm hζ hy hp (RingEquiv.symm γ) (RingEquiv.symm g) (fun c => by
      apply (RingEquiv.symm_apply_eq γ).2
      rw [og]; simp) ((RingEquiv.symm_apply_eq γ).2 hx.symm) (fun v hv => (RingEquiv.symm_apply_eq g).2 (hD v hv).symm) _ hz
    simpa using this
  · obtain ⟨s, rfl⟩ := onto q
    obtain ⟨s', hs'⟩ := exists_ge_conj_ringAut γ xr.1 s
    obtain ⟨i, hi⟩ := exists_map_root_eq_rootOfUnity_pow_mul hm hζ hy hp γ g og hx hD
    rw [← xr.2 s s' hs']
    have h1 : h s' ∈ O := (hO s').2 (by
      have := hs' x
      rwa [(hO s).1 hq, hx] at this)
    refine ⟨h1, ?_⟩
    have h2 := ht s' h1
    have h3 := congrArg γ (ht s hq)
    rw [Algebra.smul_def] at h2 h3
    rw [map_mul, og, map_pow, gz, ← hs', hi, map_mul, map_pow s'.1, algEquiv_fixes_constants, mul_left_comm] at h3
    have z0 : algebraMap (PadicAlgCl p) F ζ ^ i ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 (hζ.ne_zero hm))
    have h4 := mul_left_cancel₀ z0 h3
    apply (algebraMap (PadicAlgCl p) F).injective
    exact mul_right_cancel₀ ((map_ne_zero s'.1).2 hy) (h2.trans h4.symm)
  · obtain ⟨u, rfl⟩ := onto q
    rw [← xr.2 u (s * u * s⁻¹) fun z => ?_]
    · simp
    · rw [hγ, hγ]; simp
  · have hx := (hO s).1 hs
    have := ringHom_fixes_adjoin (k := k) (s.1 : F →+* F) {x} (fun c => algEquiv_fixes_constants s.1 c.1) (by rintro z rfl; exact hx)
    exact ⟨{ s.1.toRingEquiv with commutes' := fun c => this c.1 c.2 }, fun _ => rfl, algEquiv_fixes_constants s.1⟩
end ProPGrothendieck.AbsoluteGenusZero
