import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.WildIndex.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ExponentLinearity

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.V
open Filter Topology IntermediateField ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SenTheoryCharts ProPGrothendieck.FinitelyGeneratedFields AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt
variable {p : ℕ} [hp : Fact p.Prime]
theorem small_group_of_inertia_wild_mem {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {f : E →* padicAbsGaloisGroup p} (c : Continuous f) {Z : Subgroup E} (i : ∀ g, f g ∈ padicInertiaSubgroup p) (w : ∀ g, IsWildElement (f g) → g ∈ Z) : smG p Z Unit := fun T O t o l => by
  obtain ⟨m, d, h⟩ := exists_not_dvd_fixing_roots_mem_inf c p t o l w
  refine ⟨1, fun _ => one_mem _, fun M a _ b g s => ?_⟩
  have := a (h _ (pow_mem s m) fun y e => by
    obtain ⟨-, ω, u, v⟩ := exists_rootOfUnity_apply_root_eq_mul (ForallProSigmaSurfaceQuotients.l1_ne d) prime_cast_padicAlgClosure_ne_zero (map_natCast (f g) p) e
    have : ∀ N, (f g ^ N) y = ω ^ N * y := fun N => by
      induction N with
      | zero => simp
      | succ N ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.1 (i g) ω _ d u, v, pow_succ, mul_assoc]
    rw [map_pow, this, u, one_mul])
  have k := mul_mem (zpow_mem (zpow_natCast g p ▸ b g s :) (Nat.gcdA p m)) (zpow_mem (zpow_natCast g m ▸ this :) (Nat.gcdB p m))
  rwa [← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, (hp.out.coprime_iff_not_dvd.2 d).gcd_eq_one, Nat.cast_one, zpow_one] at k
theorem sub_one_mul_sq_mul_sub_one_eq_zero {F : Type} [Field F] {x y w : F} (x0 : x ≠ 0) (y0 : y ≠ 0) (w0 : w ≠ 0) (a : 1 - y ^ 1 * x = w * (1 - y)) (b : 1 - (y ^ 1 * x)⁻¹ = w⁻¹ * (1 - y⁻¹)) : (x - 1) * (y ^ 2 * x - 1) = 0 := by
  field_simp at b
  grind
theorem not_sm_of_fixes_roots_of_one_sub_zeta (p2 : p ≠ 2) (X : ClosedCurveField p) {Φ : Subgroup (padicAbsGaloisGroup p)} (F : ∀ σ ∈ Φ, ∀ (ζ c : Qb p) n m, ζ ^ p ^ n = 1 → c ^ p ^ m = 1 - ζ → σ c = c) : ¬ HasFewCyclicDegreePExtensions Φ := by
  classical
  rintro ⟨D, h⟩
  obtain ⟨⟨ζ, z⟩, ka⟩ := kummerExponentsExist_holds p p2 p
  replace ka := ka ζ z
  have zp : ∀ {n} {ε : Qb p}, ε ^ p ^ n = 1 → ∃ i, ζ n ^ i = ε := fun o => ((z _).1.eq_pow_of_pow_eq_one o).imp fun _ a => a.2
  have dn : ∀ {σ : padicAbsGaloisGroup p} {s}, σ (ζ s) = ζ s → ∀ m ≤ s, σ (ζ m) = ζ m := fun {σ s} o m l => by
    obtain ⟨i, e⟩ := zp (n := s) (ε := ζ m) (by rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, (z m).1.pow_eq_one, one_pow])
    rw [← e, map_pow, o]
  let Γ := {γ : padicAbsGaloisGroup p // ∀ m, γ (ζ m) = ζ m}
  let M := fun s => {a : Qb p | a ≠ 0 ∧ (∀ σ : padicAbsGaloisGroup p, σ (ζ s) = ζ s → σ a = a) ∧ ∀ σ ∈ Φ, ∀ m y, y ^ p ^ m = a → σ y = y}
  choose! κ k1 k2 using fun (a : Qb p) (γ : Γ) (o : a ≠ 0 ∧ γ.1 a = a) => (ka γ.1 a).1 γ.2 ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 o.1) ((galoisExtendCompletion_coe _ _).trans (congrArg _ o.2))
  have km : ∀ a b γ, a ≠ 0 ∧ γ.1 a = a → b ≠ 0 ∧ γ.1 b = b → κ (a * b) γ = κ a γ + κ b γ := fun a b γ u v => (k2 _ γ ⟨mul_ne_zero u.1 v.1, by rw [map_mul, u.2, v.2]⟩ _ (by
    convert ((ka γ.1 a).2 _ _ (k1 a γ u)).1 _ (k1 b γ v) using 1; exact map_mul (algebraMap (Qb p) ℂ_[p]) a b)).symm
  have kp : ∀ a γ, a ≠ 0 ∧ γ.1 a = a → ∀ n : ℕ, κ (a ^ n) γ = n * κ a γ := fun a γ u n => n.rec (by simpa using km 1 1 γ (by simp) (by simp)) fun n i => by
    rw [pow_succ, km _ _ γ ⟨pow_ne_zero n u.1, by rw [map_pow, u.2]⟩ u, i]; push_cast; ring
  let Λ : Qb p → Γ → ℚ_[p] := fun a γ => κ a γ
  have fd : ∀ s, ∃ T : Finset (Γ → ℚ_[p]), T.card ≤ D ∧ Submodule.span ℚ_[p] (Λ '' M (s + 1)) ≤ Submodule.span ℚ_[p] T := fun s => by
    choose y hy using fun a : Qb p => IsAlgClosed.exists_pow_nat_eq a hp.1.pos
    let H : OpenSubgroup (padicAbsGaloisGroup p) := ⟨MulAction.stabilizer _ (ζ (s + 1)), stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) _⟩
    have y0 : ∀ a ∈ M (s + 1), y a ≠ 0 := fun a m o => m.1 (by rw [← hy a, o, zero_pow hp.1.ne_zero])
    choose! φ f1 f2 f3 using fun a (m : a ∈ M (s + 1)) => exists_continuous_kummer_character H (pow_one p ▸ (z 1).1 :) (fun σ o => dn o 1 (by omega)) (y0 a m) fun σ o => by rw [hy]; exact m.2.1 σ o
    have fi := Set.finite_of_encard_le_coe (h H)
    refine ⟨fi.toFinset.image (Λ ∘ Function.invFunOn φ (M (s + 1))), Finset.card_image_le.trans (by exact_mod_cast fi.encard_eq_coe_toFinset_card.ge.trans (h H)), Submodule.span_le.2 ?_⟩
    rintro _ ⟨a, m, rfl⟩
    generalize hW : Submodule.span ℚ_[p] (M := Γ → ℚ_[p]) _ = W
    have : FiniteDimensional ℚ_[p] W := hW ▸ inferInstance
    choose b b1 b2 using fun k : ℕ => show ∃ b ∈ M (s + 1), Λ a - (p : ℚ_[p]) ^ k • Λ b ∈ W from k.rec ⟨a, m, by simp⟩ fun k ⟨b, u, v⟩ => by
      obtain ⟨i, j⟩ := Function.invFunOn_pos (f := φ) ⟨b, u, rfl⟩
      have w : Λ _ ∈ W := hW.le (Submodule.subset_span (Finset.mem_image_of_mem _ (fi.mem_toFinset.2 ⟨f1 b u, fun σ o => f2 b u σ (u.2.2 σ o 1 _ (by rw [pow_one, hy]))⟩)))
      generalize Function.invFunOn φ _ _ = f at i j w
      have e : b = f * (y b / y f) ^ p := by rw [div_pow, hy, hy, mul_div_cancel₀ _ i.1]
      have q : y b / y f ∈ M (s + 1) := ⟨div_ne_zero (y0 b u) (y0 f i), fun σ o => by rw [map_div₀, f3 b u ⟨σ, o⟩, f3 f i ⟨σ, o⟩, j, mul_div_mul_left _ _ (pow_ne_zero _ ((z 1).1.ne_zero (NeZero.ne _)))], fun σ o n x t => by
        obtain ⟨r, d⟩ := IsAlgClosed.exists_pow_nat_eq f (NeZero.pos (p ^ (n + 1)))
        have := u.2.2 σ o (n + 1) (r * x) (by rw [mul_pow, d, pow_succ, pow_mul, t, ← e])
        rwa [map_mul, i.2.2 σ o _ r d, mul_right_inj' fun o => i.1 (by rw [← d, o, zero_pow (NeZero.ne _)])] at this⟩
      refine ⟨_, q, ?_⟩
      convert add_mem v (W.smul_mem ((p : ℚ_[p]) ^ k) w) using 1
      ext γ
      have := km _ _ γ ⟨i.1, i.2.1 _ (γ.2 _)⟩ ⟨pow_ne_zero p q.1, by rw [map_pow, q.2.1 _ (γ.2 _)]⟩
      rw [← e, kp _ γ ⟨q.1, q.2.1 _ (γ.2 _)⟩] at this
      simp [Λ, this]; ring
    refine W.closed_of_finiteDimensional.mem_of_tendsto (b := atTop) ?_ (.of_forall b2)
    simpa using tendsto_const_nhds.sub (tendsto_pi_nhds.2 fun γ => squeeze_zero_norm (fun k => (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (κ (b k) γ).2).trans (norm_pow ..).le))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one) : Tendsto (fun k => (p : ℚ_[p]) ^ k • Λ (b k)) atTop (𝓝 0))
  obtain ⟨_, ⟨s, rfl⟩, mx⟩ := Set.exists_max_image (Set.range fun s => Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (Λ '' M (s + 1)))) id ((Set.finite_le_nat D).subset (by
    rintro _ ⟨s, rfl⟩; exact (fd s).elim fun T a => (Submodule.finrank_mono a.2).trans ((finrank_span_finset_le_card T).trans a.1))) (Set.range_nonempty _)
  have := (fd (s + 1)).elim fun T a => Submodule.finiteDimensional_of_le a.2
  have eq := Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono (show M (s + 1) ⊆ M (s + 1 + 1) from fun a m => ⟨m.1, fun σ o => m.2.1 σ (dn o _ (by omega)), m.2.2⟩))) (mx _ ⟨s + 1, rfl⟩)
  have nd : ∀ j, p ∣ j + p ^ (s + 1) → p ∣ j := fun j => (Nat.dvd_add_left (dvd_pow_self p s.succ_ne_zero)).1
  have u : IsUnit ((1 + p ^ (s + 1) : ℕ) : ℤ_[p]) := isUnit_iff.2 (norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 fun o => hp.1.not_dvd_one (nd 1 o)))
  obtain ⟨σ, hσ⟩ := padicCyclotomicChar_surjective X u.unit
  have sz : ∀ m, σ (ζ m) = ζ m ^ (1 + p ^ (s + 1)) := fun m => by rw [padicCyclotomicChar_bar m _ (z m).1.pow_eq_one, hσ, u.unit_spec, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ (z m).1.pow_eq_one]
  let τ : Γ → Γ := fun γ => ⟨σ⁻¹ * γ.1 * σ, fun m => σ.symm_apply_eq.2 (show γ.1 (σ _) = _ by rw [sz, map_pow, γ.2])⟩
  have tw : ∀ n, ∀ a ∈ M n, ∀ γ, κ (σ a) γ = (1 + p ^ (s + 1) : ℕ) * κ a (τ γ) := fun n a m γ => (k2 _ γ ⟨(map_ne_zero σ).2 m.1, σ.symm_apply_eq.1 (m.2.1 _ ((τ γ).2 n))⟩ _ ⟨(map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 ((map_ne_zero σ).2 m.1), fun i y e => by
    have := congrArg (σ • ·) ((k1 a (τ γ) ⟨m.1, m.2.1 _ ((τ γ).2 n)⟩).2 i (σ⁻¹ • y) (by rw [← padicComplex_galois_smul_pow, e]; exact (galoisExtendCompletion_coe _ _).trans (congrArg _ (σ.symm_apply_apply a))))
    simp only [← padicGalois_mul_smul, padicComplex_galois_smul_mul₂, padicComplex_galois_smul_pow, τ, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left, show ∀ y : ℂ_[p], (1 : padicAbsGaloisGroup p) • y = y from instMulSemiringActionAbsGaloisPadicComplex.one_smul] at this
    rw [this, show σ • (ζ i : ℂ_[p]) = (ζ i : ℂ_[p]) ^ (1 + p ^ (s + 1)) from (galoisExtendCompletion_coe _ _).trans ((congrArg _ (sz i)).trans (map_pow (algebraMap (Qb p) ℂ_[p]) ..)), map_mul, ZMod.val_mul, ← pow_eq_pow_mod _ (isPrimitiveRoot_of_Zs z i).pow_eq_one, map_natCast, ZMod.val_natCast, pow_mul,
      ← pow_eq_pow_mod _ (isPrimitiveRoot_of_Zs z i).pow_eq_one]
    rfl⟩).symm
  have z2 := (z (s + 2)).1
  have m : 1 - ζ (s + 2) ∈ M (s + 2) := ⟨sub_ne_zero.2 (z2.ne_one (Nat.one_lt_pow (by omega) hp.1.one_lt)).symm, fun σ o => by rw [map_sub, map_one, o], fun σ o m y e => F σ o _ y _ m z2.pow_eq_one e⟩
  have T := LinearMap.eqOn_span' (f := ((1 + p ^ (s + 1) : ℕ) : ℚ_[p]) • LinearMap.funLeft ℚ_[p] ℚ_[p] τ) (g := .id) (by
    rintro _ ⟨a, i, rfl⟩
    ext γ
    have := tw _ a i γ
    rw [i.2.1 σ (by rw [sz, pow_add, (z _).1.pow_eq_one, mul_one, pow_one])] at this
    simp [Λ, this]) (eq.ge (Submodule.subset_span ⟨_, m, rfl⟩))
  obtain ⟨ω, w⟩ : ∃ ω, 1 - ζ (s + 2) ^ (1 + p ^ (s + 1)) = ω * (1 - ζ (s + 2)) := ⟨_, (div_mul_cancel₀ _ m.1).symm⟩
  have w' : σ (1 - ζ (s + 2)) = _ := (by rw [map_sub, map_one, sz] : _ = _).trans w
  have fo : IsOfFinOrder ω := by_contra fun n => by
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (ζ (s + 2)))
    have i := mem_adjoin_simple_self ℚ_[p] (ζ (s + 2))
    have j : ω ∈ ℚ_[p]⟮ζ (s + 2)⟯ := (eq_div_of_mul_eq m.1 w.symm).symm ▸ div_mem (sub_mem (one_mem _) (pow_mem i _)) (sub_mem (one_mem _) i)
    have ω0 := left_ne_zero_of_mul (w' ▸ (map_ne_zero σ).2 m.1)
    obtain ⟨g, a, k, r, b, c⟩ := lb_mv _ j ω0 n
    let γ : Γ := ⟨g.restrictScalars _, fun m => a m _ (z m).1.pow_eq_one⟩
    have d : κ ω γ = 0 := by
      have := tw _ _ m γ
      rw [w', km _ _ γ ⟨ω0, g.commutes ⟨_, j⟩⟩ ⟨m.1, m.2.1 _ (γ.2 _)⟩] at this
      exact add_eq_right.1 (this.trans (Subtype.ext (by simpa [Λ] using congrFun T γ)))
    have := (k1 ω γ ⟨ω0, g.commutes ⟨_, j⟩⟩).2 k r ((map_pow (algebraMap (Qb p) ℂ_[p]) ..).symm.trans (congrArg _ b))
    rw [d, map_zero, ZMod.val_zero, pow_zero, one_mul] at this
    exact c ((algebraMap (Qb p) ℂ_[p]).injective ((galoisExtendCompletion_coe _ _).symm.trans this))
  obtain ⟨e⟩ := nonempty_ringEquiv_complex₂ p
  have cj : ∀ x, IsOfFinOrder x → (e.symm.toRingHom.comp ((starRingEnd ℂ).comp e.toRingHom)) x = x⁻¹ := fun x o => e.symm_apply_eq.2 ((Complex.inv_eq_conj (e.toMonoidHom.isOfFinOrder o).norm_eq_one).symm.trans (map_inv₀ e x).symm)
  have c := congrArg (e.symm.toRingHom.comp ((starRingEnd ℂ).comp e.toRingHom)) w
  have zf := z2.isOfFinOrder (NeZero.ne _)
  rw [map_sub, map_mul, map_sub, map_one, cj _ zf.pow, cj _ zf, cj _ fo] at c
  have z0 := zf.isUnit.ne_zero
  have ω0 := fo.isUnit.ne_zero
  have : (ζ (s + 2) ^ p ^ (s + 1) - 1) * (ζ (s + 2) ^ (2 + p ^ (s + 1)) - 1) = 0 := by
    rw [pow_add] at w c
    rw [pow_add _ 2]
    exact sub_one_mul_sq_mul_sub_one_eq_zero (pow_ne_zero _ z0) z0 ω0 w c
  rcases mul_eq_zero.1 this with o | o
  · exact z2.pow_ne_one_of_pos_of_lt (NeZero.ne _) (Nat.pow_lt_pow_right hp.1.one_lt (by omega)) (sub_eq_zero.1 o)
  exact p2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 (nd 2 ((dvd_pow_self p (by omega)).trans (z2.dvd_of_pow_eq_one _ (sub_eq_zero.1 o)))))
omit hp
theorem it_reduction_to_trdeg_one {K : Type} [Field K] (h : ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (t : Ω) C, Algebra.trdeg K Ω = 1 → IsThreePointSet (K := K) t C → HasInfiniteOuterImage₂ {p} _ C) : HasTripodInfiniteImage {p} K := fun C => h _ _ C (by
  have : Algebra.IsAlgebraic (Polynomial K) (RatFunc K) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  rw [← trdeg_add_eq K (RatFunc K), ← trdeg_add_eq K (Polynomial K) (A := RatFunc K), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
  simp)
theorem it_of_sm_fixing_base [hp : Fact p.Prime] (p2 : p ≠ 2) {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra K (Qb p)] [IsScalarTower ℚ_[p] K (Qb p)] {B : Subgroup (padicAbsGaloisGroup p)} (sB : HasFewCyclicDegreePExtensions B) (eB : ∀ σ ∈ B, ∀ y, σ (algebraMap K _ y) = algebraMap K _ y) : HasTripodInfiniteImage {p} K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : Algebra.IsAlgebraic K (Qb p) := .tower_top (K := ℚ_[p]) K
  refine it_reduction_to_trdeg_one fun Ω _ _ _ t C d tp U => by_contra fun o => ?_
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let f : Qb p →ₐ[K] Ω := IsAlgClosed.lift
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower K (Qb p) Ω := .of_algebraMap_eq fun x => (f.commutes x).symm
  let _ := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun x => (f.commutes (algebraMap _ K x)).symm.trans (congrArg f (IsScalarTower.algebraMap_apply ..).symm)
  let X : ClosedCurveField p := { Ω := Ω, dim := by rwa [← trdeg_add_eq K (Qb p), trdeg_eq_zero, zero_add] at d, ζ := ζ, ep := hζ }
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K t) tp.1).2
  have := isGalois_of_isAlgClosed_of_charZero K⟮t⟯
  let ρ := X.res.comp (.mk' (fun g : X.Ω ≃ₐ[K⟮t⟯] X.Ω => (g.restrictScalars K).restrictScalars ℚ_[p]) fun _ _ => rfl)
  let V : OpenSubgroup _ := U ⊓ ⟨MulAction.stabilizer _ (X.c (ζ 1)), isOpen_stabilizer_algEquiv K⟮t⟯ _⟩
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  refine not_sm_of_fixes_roots_of_one_sub_zeta p2 X (Φ := V.toSubgroup.map ρ) ?_ ((smallGroupProperties_holds p p2).1 _ _ sB fun q => V.toSubgroup.index_ne_zero_of_finite (Nat.eq_zero_of_zero_dvd ?_))
  · rintro _ ⟨s, m, rfl⟩ ξ c n k a b
    push Not at o
    obtain ⟨τ, u, v⟩ := o s m.1
    have al : ∀ y, IsAlgebraic K (X.c y) := fun y => (Algebra.IsAlgebraic.isAlgebraic (R := K) y).algebraMap
    have := fixes_root_of_one_sub_zeta (g := τ * s) (c := X.c c) (ζ := X.c ξ) (n := n) (m := k) (by rwa [← trdeg_add_eq K (algebraicClosure K X.Ω), trdeg_eq_zero, zero_add] at d) (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ C hp.1 ▸ v) (fun ε e => by
      obtain ⟨i, -, rfl⟩ := ((hζ 1).1.map_of_injective X.c.injective).eq_pow_of_pow_eq_one (ξ := ε) (by rwa [pow_one])
      rw [map_pow, AlgEquiv.mul_apply, show s _ = _ from m.2, (mem_Ge_iff_fixes_algebraic _ _).1 u _ (al _)]) tp (by rw [← map_pow, a, map_one]) (by rw [← map_pow, b, map_sub, map_one])
    exact X.c.injective ((c_res_eq_apply_c ..).trans (τ.injective (this.trans ((mem_Ge_iff_fixes_algebraic _ _).1 u _ (al c)).symm)))
  rw [← Subgroup.relIndex_eq_zero_of_le_right (show B ≤ ρ.range from fun σ m => by
    obtain ⟨s, a, rfl⟩ := exists_apply_eq_self_and_res_eq (X := X) (t := t) (fun o => tp.1 (o.restrictScalars K)) σ
    exact ⟨.ofRingEquiv (f := s.toRingEquiv) fun y => ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv {t} (fun y : K => (congrArg s (f.commutes y).symm).trans ((c_res_eq_apply_c s _).symm.trans ((congrArg X.c (eB _ m y)).trans (f.commutes y)))) (by rintro _ rfl; exact a) y y.2, rfl⟩) q, ← Subgroup.index_comap]
  exact Subgroup.index_dvd_of_le (Subgroup.le_comap_map ..)
theorem cyclotomicUnitRoot_holds : MotivicMarkedExtensions.CurveAtEachPlace.V.InfiniteOnThricePuncturedLine := by
  intro p hp p2 N n c h
  let W : Subgroup (padicAbsGaloisGroup p) := ⟨⟨⟨{σ | IsWildElement σ}, fun a b m y u v => (congrArg _ (b m y u v)).trans (a m y u v)⟩, fun _ _ _ _ => rfl⟩, fun {σ} a m y u v => σ.symm_apply_eq.2 (a m y u v).symm⟩
  have : W.Normal := ⟨fun σ a g m y u v => g.eq_symm_apply.1 (a m (g.symm y) u (by rw [← map_pow, v, map_natCast]))⟩
  have cB : IsClosed (↑(N ⊓ W) : Set (padicAbsGaloisGroup p)) := c.inter (by simp only [W, IsWildElement, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.setOf_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_setOf_galois_fixes y)
  have sB : HasFewCyclicDegreePExtensions (N ⊓ W) := by
    have := compactSpace_padicAbsGalois_subgroup_of_isClosed N c
    have k := small_map_of_small_range continuous_subtype_val (N.range_subtype.symm ▸ h) (smG_comap_inertia_unit (f := N.subtype) continuous_subtype_val)
    rw [Subgroup.map_comap_eq, N.range_subtype] at k
    have := compactSpace_padicAbsGalois_subgroup_of_isClosed (N ⊓ padicInertiaSubgroup p) (c.inter (padicInertiaSubgroup_closed p))
    exact Sm_mono₂ (Subgroup.map_comap_le _ _) (small_map_of_small_range continuous_subtype_val ((N ⊓ padicInertiaSubgroup p).range_subtype.symm ▸ k) (small_group_of_inertia_wild_mem (f := (N ⊓ padicInertiaSubgroup p).subtype) continuous_subtype_val (fun g => g.2.2) fun g w => ⟨g.2.1, w⟩))
  refine ⟨N ⊓ W, inf_le_left, ⟨cB, ⊤, le_top, .inr inferInstance, rfl⟩, fun _ m => m.2, ?_⟩
  exact it_of_sm_fixing_base p2 sB fun σ m y => y.2 ⟨σ, m⟩
end ProPGrothendieck.CurvesOverTowers.V
