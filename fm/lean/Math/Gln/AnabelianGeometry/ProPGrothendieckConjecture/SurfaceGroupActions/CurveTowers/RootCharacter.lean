import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FiniteConjugates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {f r x : X.Ω} {V : X.ValuationRings} (k : Type) [Field k] [Algebra ℚ_[p] k] [Algebra k X.Ω] [IsScalarTower ℚ_[p] k X.Ω] [FiniteDimensional ℚ_[p] k]
theorem pl_iff_pl_padic₂ : IsPlaceTrivialOnConstants k V ↔ IsPlaceTrivialOnConstants ℚ_[p] V := by simp only [IsPlaceTrivialOnConstants, isAlgebraic_iff_of_constantExtension ℚ_[p] k]
variable {k} in
theorem mem_ge_iff_fixes_const {M : IntermediateField k X.Ω} {s : X.Ω ≃ₐ[M] X.Ω} : s ∈ Ge M ↔ ∀ a, s (X.c a) = X.c a := by
  simp only [mem_Ge_iff_fixes_algebraic, isAlgebraic_iff_of_constantExtension ℚ_[p] k, isAlgebraic_padic_iff_mem_Cs]; exact Set.forall_mem_range
variable {k} in
theorem ge_apply_const {M : IntermediateField k X.Ω} (u : Ge M) (a : Qb p) : u.1 (X.c a) = X.c a := mem_ge_iff_fixes_const.1 u.2 a
theorem fixes_adjoin_of_fixes_generator (s : X.Ω ≃+* X.Ω) (a : s x = x) (b : ∀ a, s (X.c a) = X.c a) (y : k⟮x⟯) : s y = y :=
  ringEquiv_fixes_adjoin_of_fixes_generators s {x} (fun c => by
    obtain ⟨a, e⟩ := isAlgebraic_padic_iff_mem_Cs.1 ((isAlgebraic_iff_of_constantExtension ℚ_[p] k _).1 (isAlgebraic_algebraMap (A := X.Ω) c))
    exact e ▸ b a) (by simpa using a) _ y.2
theorem cv_adjoin_placesBelowFourPoints (hf : Transcendental (Qb p) f) (hx : Transcendental (Qb p) x) (h : ∀ s : X.Au, s f = f → s x = x) : Cv k⟮x⟯ (placesBelowFourPoints f k⟮x⟯) := by
  have t : Transcendental k x := fun a => hx (((isAlgebraic_iff_of_constantExtension ℚ_[p] k _).1 a).tower_top _)
  have h1 : Algebra.trdeg k X.Ω = 1 := by
    rw [← X.dim, ← zero_add (Algebra.trdeg k _), ← trdeg_eq_zero (R := ℚ_[p]) (A := k), trdeg_add_eq, ← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), trdeg_eq_zero, zero_add]
  have a := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ (mem_adjoin_simple_self k x) t
  exact ⟨fg_adjoin_of_finite (by simp), a.1, algebraicClosure_adjoin_transcendental_eq_bot t, a.2, finite_placesBelowFourPoints hf fun s a b => fixes_adjoin_of_fixes_generator k s.toRingEquiv (h s a) b⟩
theorem exists_commutator_not_mem_nuS₂ (hf : Transcendental (Qb p) f) : ∃ x y : Ge k⟮f⟯, x * y * x⁻¹ * y⁻¹ ∉ NuS k⟮f⟯ (placesBelowFourPoints f k⟮f⟯) {p} := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have cv := cv_adjoin_placesBelowFourPoints k hf hf fun _ => id
  have := cv.2.2.2.1
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out]
  refine (threePuncturedLineNonabelianQuotient_holds p k X.Ω _ _ cv).2.2 ⟨k, _, _, fg_of_noetherian _, ⟨RingHom.id k⟩⟩ ?_
  choose W w using PP_singleton_nonempty hf
  have m := mem_adjoin_simple_self k f
  have e : ({0, 1, -1} : Set ℤ).ncard = 3 := Set.ncard_eq_three.2 ⟨0, 1, -1, by norm_num, by norm_num, by norm_num, rfl⟩
  refine e.ge.trans (Set.ncard_le_ncard_of_injOn (fun n : ℤ => (W n).comap (algebraMap k⟮f⟯ X.Ω)) (fun n hn => ⟨⟨_, ⟨(w n).1, fun g => ?_⟩, rfl⟩,
    fun t => (w n).1.1 (valuationSubring_eq_top_of_isAlgebraic (A := k⟮f⟯) _ fun z => t.ge (ValuationSubring.mem_top z)), fun c => ((pl_iff_pl_padic₂ k).2 (w n).1).2 _ (isAlgebraic_algebraMap c)⟩) (fun a _ b _ h => ?_)
    (cv.2.2.2.2.subset fun _ h => h.1))
  · obtain ⟨-, a, b⟩ := (finiteAvoiding_iff_eval hf (w n).1).1 g
    rw [show X.ev _ f = n from (w n).2.2] at a b
    rcases hn with rfl | rfl | rfl <;> simp at a b
  · have q : (f - X.c a)⁻¹ ∈ W a ↔ (f - X.c a)⁻¹ ∈ W b := SetLike.ext_iff.1 h ⟨_, inv_mem (sub_mem m (by simp))⟩
    have := (mem_and_ev_eq_iff_valuation_sub_c_lt_one (w a).1).1 (w a).2
    rw [Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, q, ← Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem] at this
    exact Int.cast_injective ((ev_eq_of_valuation_sub_c_lt_one (w b).1 this).symm.trans (w b).2.2)
theorem exists_root_character (hr : Transcendental (Qb p) r) {P : Set ℕ} (hP : p ∈ P) : ∃ χ : Ge k⟮r ^ p⟯ →* Qb p, (∀ s, s.1 r = X.c (χ s) * r ∧ χ s ^ p = 1) ∧
    ∀ s ∈ NuS k⟮r ^ p⟯ (placesBelowFourPoints (r ^ p) k⟮r ^ p⟯) P, χ s = 1 := by
  have hp : p.Prime := Fact.out
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hf := hr.pow hp.pos
  have := (cv_adjoin_placesBelowFourPoints k hf hf fun _ => id).2.2.2.1
  have := compactSpace_Ge k⟮r ^ p⟯
  have m := mem_adjoin_simple_self k (r ^ p)
  have z := ne_zero_of_transcendental hr
  have a : ∀ s : Ge k⟮r ^ p⟯, s.1 r ^ p = r ^ p := fun s => (map_pow _ _ _).symm.trans (s.1.commutes ⟨_, m⟩)
  have b : ∀ s : Ge k⟮r ^ p⟯, (s.1 r / r) ^ p = 1 := fun s => by rw [div_pow, a, div_self (ne_zero_of_transcendental hf)]
  choose d hd using fun s => exists_const_eq_of_pow_eq_one (b s)
  have c : ∀ s, s.1 r = X.c (d s) * r := fun s => ((eq_div_iff z).1 (hd s)).symm
  have u : ∀ s a, s.1 r = X.c a * r → d s = a := fun s a h => X.c.injective (mul_right_cancel₀ z ((c s).symm.trans h))
  let χ : Ge k⟮r ^ p⟯ →* Qb p := ⟨⟨d, u _ _ (by simp)⟩, fun s t => u _ _ (by
    show s.1 (t.1 r) = X.c (d s * d t) * r
    rw [c t, map_mul, mem_ge_iff_fixes_const.1 s.2, c s, map_mul]; ring)⟩
  have e : ∀ s, χ s ^ p = 1 := fun s => X.c.injective (by rw [map_pow, map_one]; exact hd s ▸ b s)
  have n : ∀ s, s ∈ χ.ker ↔ s.1 r = r := fun s => ⟨fun h => by rw [c, show d s = 1 from h]; simp, fun h => u _ _ (by simpa using h)⟩
  have o : IsOpen (χ.ker : Set (Ge k⟮r ^ p⟯)) := by
    rw [show (χ.ker : Set (Ge k⟮r ^ p⟯)) = {s | s.1 r = r} from Set.ext n]
    exact (isOpen_stabilizer_algEquiv _ r).preimage continuous_subtype_val
  refine ⟨χ, fun s => ⟨c s, e s⟩, fun s hs => Subgroup.mem_sInf.1 hs χ.ker ⟨inferInstance, o, fun q q1 q2 => ?_, fun V v g s h => (n s).2 ?_⟩⟩
  · have := χ.ker.quotient_finite_of_isOpen o
    obtain ⟨i, hi⟩ := (IsPGroup.iff_card (p := p) (G := Ge k⟮r ^ p⟯ ⧸ χ.ker)).1 fun y => QuotientGroup.induction_on y fun y => ⟨1, (QuotientGroup.eq_one_iff (y ^ p ^ 1)).2 (by
      rw [MonoidHom.mem_ker, map_pow, pow_one, e])⟩
    exact (Nat.prime_dvd_prime_iff_eq q1 hp).1 (q1.dvd_of_dvd_pow (q2.trans hi.dvd)) ▸ hP
  · have v := (pl_iff_pl_padic₂ k).1 v
    exact eq_root_of_valuation_sub_lt_one hr v ((comap_notMem_placesBelowFourPoints_iff ⟨_, add_mem m (inv_mem m)⟩ rfl v).1 g) (a s) (h r)
theorem inertia_conj_and_map_nuS_normal (hf : Transcendental (Qb p) f) (P : Set ℕ) {M : IntermediateField k X.Ω} {F : IntermediateField ℚ_[p] X.Ω} [Algebra.IsAlgebraic M X.Ω] [Algebra.IsAlgebraic F X.Ω]
    (m : f ∈ M) (m' : f + f⁻¹ ∈ F) (le : ∀ y ∈ F, y ∈ M) (up : ∀ s : X.Ω ≃+* X.Ω, s f = f → (∀ a, s (X.c a) = X.c a) → ∃ u : Ge M, ∀ y, u.1 y = s y) :
    ∃ (ρ : (X.Ω ≃ₐ[M] X.Ω) →* (X.Ω ≃ₐ[F] X.Ω)) (ι : Ge M →* (X.Ω ≃ₐ[F] X.Ω)) (c : (X.Ω ≃ₐ[F] X.Ω) →* MulAut (Ge M)), (∀ s y, ρ s y = s y) ∧ Continuous ι ∧ Function.Injective ι ∧
      (∀ u, ι u = ρ u.1) ∧ (∀ s, s ∈ ι.range ↔ s f = f ∧ ∀ a, s (X.c a) = X.c a) ∧ ι.range.Normal ∧ (∀ g u, ι (c g u) = g * ι u * g⁻¹) ∧ (∀ g u y, (c g u).1 (g y) = g (u.1 y)) ∧
      (∀ (g : X.Ω ≃ₐ[F] X.Ω) (u : Ge M) (V : X.ValuationRings), (∀ y ∈ V, V.valuation (u.1 y - y) < 1) → ∀ y ∈ g.restrictScalars ℚ_[p] • V, (g.restrictScalars ℚ_[p] • V).valuation ((c g u).1 y - y) < 1) ∧
      ((NuS M (placesBelowFourPoints f M) P).map ι).Normal := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have := compactSpace_Ge M
  have := isGalois_of_isAlgClosed_of_charZero F
  have : T2Space (X.Ω ≃ₐ[F] X.Ω) := krullTopology_t2
  have gM := fun V v => comap_notMem_placesBelowFourPoints_iff (X := X) (f := f) (V := V) (⟨_, add_mem m (inv_mem m)⟩ : M) rfl v
  obtain ⟨ρ, ρc, ρ0⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := F) (L' := M) le
  have ρ1 : ∀ s y, ρ s y = s y := fun s y => DFunLike.congr_fun (ρ0 s) y
  obtain ⟨ι, ic, i0⟩ : ∃ ι : Ge M →* (X.Ω ≃ₐ[F] X.Ω), Continuous ι ∧ ∀ u, ι u = ρ u.1 := ⟨ρ.comp (Ge M).subtype, ρc.comp continuous_subtype_val, fun _ => rfl⟩
  have i1 : ∀ u y, ι u y = u.1 y := fun u y => (DFunLike.congr_fun (i0 u) y).trans (ρ1 _ y)
  have ge : ∀ (u : Ge M) a, u.1 (X.c a) = X.c a := ge_apply_const
  have ii : Function.Injective ι := fun u v e => Subtype.ext (AlgEquiv.ext fun y => (i1 u y).symm.trans ((DFunLike.congr_fun e y).trans (i1 v y)))
  have ir : ∀ s, s ∈ ι.range ↔ s f = f ∧ ∀ a, s (X.c a) = X.c a := fun s =>
    ⟨by rintro ⟨u, rfl⟩; exact ⟨(i1 u f).trans (u.1.commutes ⟨_, m⟩), fun a => (i1 u _).trans (ge u a)⟩, fun ⟨a, b⟩ => by
      obtain ⟨u, e⟩ := up s.toRingEquiv a b
      exact ⟨u, AlgEquiv.ext fun y => (i1 u y).trans (e y)⟩⟩
  have ft : ∀ s : X.Ω ≃ₐ[F] X.Ω, s.restrictScalars ℚ_[p] (f + f⁻¹) = f + f⁻¹ := fun s => s.commutes ⟨_, m'⟩
  obtain ⟨η, hη⟩ := exists_restriction_hom_constants X F
  have : ι.range.Normal := ⟨fun n hn g => by
    obtain ⟨a, b⟩ := (ir n).1 hn
    have e : ∀ y, n (g⁻¹ y) = g⁻¹ y → (g * n * g⁻¹) y = y := fun y h => (congrArg g h).trans (g.apply_symm_apply y)
    refine (ir _).2 ⟨e _ ?_, fun c => e _ (by rw [← hη, b])⟩
    rcases eq_or_eq_inv_of_fixes_add_inv (ne_zero_of_transcendental hf) (ft g⁻¹) with (h : g⁻¹ f = _) | (h : g⁻¹ f = _) <;> simp only [h, map_inv₀, a]⟩
  obtain ⟨c, hc⟩ := exists_conj_action_of_normal_range ι ii this
  have cj : ∀ g u y, (c g u).1 (g y) = g (u.1 y) := fun g u y => (i1 _ _).symm.trans ((DFunLike.congr_fun (hc g u) _).trans (congrArg g ((congrArg (ι u) (g.symm_apply_apply y)).trans (i1 u y))))
  have ci : ∀ (g : X.Ω ≃ₐ[F] X.Ω) (u : Ge M) (V : X.ValuationRings), (∀ y ∈ V, V.valuation (u.1 y - y) < 1) → ∀ y ∈ g.restrictScalars ℚ_[p] • V, (g.restrictScalars ℚ_[p] • V).valuation ((c g u).1 y - y) < 1 := fun g u V h y hy => by
    obtain ⟨z, rfl⟩ : ∃ z, g z = y := g.surjective y
    simp only [cj, ← map_sub]
    exact (valuation_smul_apply_lt_one_iff (s := g.restrictScalars ℚ_[p])).2 (h z ((apply_mem_smul_valuationSubring_iff (s := g.restrictScalars ℚ_[p])).1 hy))
  have : ((NuS M (placesBelowFourPoints f M) P).map ι).Normal := ⟨by
    rintro _ ⟨n, hn, rfl⟩ g
    refine ⟨c g n, ?_, hc g n⟩
    rw [klE] at hn ⊢
    refine klA (c g).toMonoidHom ((ic.isClosedEmbedding ii).isInducing.continuous_iff.2 ?_) ?_ hn
    · rw [show ι ∘ (c g).toMonoidHom = fun q => g * ι q * g⁻¹ from funext (hc g)]
      fun_prop
    · rintro u ⟨V, a, b, d⟩
      have a := (pl_iff_pl_padic₂ k).1 a
      have a' := Pl_smul_valuationSubring a (g.restrictScalars ℚ_[p])
      obtain ⟨b1, b2⟩ := (gM V a).1 b
      rw [← apply_mem_smul_valuationSubring_iff (s := g.restrictScalars ℚ_[p])] at b1 b2
      rw [map_inv₀, map_sub, map_pow, map_ofNat, ft] at b2
      exact ⟨_, (pl_iff_pl_padic₂ k).2 a', (gM _ a').2 ⟨ft g ▸ b1, b2⟩, ci g u V d⟩⟩
  exact ⟨ρ, ι, c, ρ1, ic, ii, i0, ir, ‹_›, hc, cj, ci, this⟩
theorem exists_conj_compatible_action (h2 : p ≠ 2) (hr : Transcendental (Qb p) r) {P : Set ℕ} (hP : p ∈ P) : ∃ (F : IntermediateField ℚ_[p] X.Ω) (D : _) (M : IntermediateField k X.Ω) (C : _)
    (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (π : E →* (X.Ω ≃ₐ[F] X.Ω)) (h : Ge M →* π.ker) (I : _) (V : X.ValuationRings),
    Cv F D ∧ Continuous π ∧ Function.Surjective π ∧ SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P I M C h ∧ (∃ x ∈ ⋃₀ I, x ≠ 1) ∧
    (∃ e, π e ∈ Ge F ∧ ∀ q : π.ker, ¬ ∀ y : π.ker, e * y * e⁻¹ = (q * y * q⁻¹ : π.ker)) ∧
    (∀ U, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U → ∀ s : X.Ω ≃ₐ[F] X.Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q : π.ker, e * q = q * e) ∧ (∀ e, ∀ x ∈ ⋃₀ I, e * x.1 * e⁻¹ ∈ Subtype.val '' ⋃₀ I) ∧
    ∀ (t : X.Ω ≃ₐ[M] X.Ω) e (d : π.ker → π.ker), (∀ y, π e y ∈ V ↔ y ∈ V) → (∀ z, π e (X.c z) = t (X.c z)) → (∀ q, (d q : E) = e * q * e⁻¹) →
      ∃ q, ∀ u v : Ge M, v.1 = t * u.1 * t⁻¹ → h v = q * d (h u) * q⁻¹ := by
  have hp : p.Prime := Fact.out
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨W, w0, w1, w2, w3, w4, w5⟩ := exists_inertia_moves_root hr
  have hf := hr.pow hp.pos
  obtain ⟨M, cM, m, uM, na, χ, x1, x2⟩ : ∃ M : IntermediateField k X.Ω, Cv M (placesBelowFourPoints (r ^ p) M) ∧ r ^ p ∈ M ∧ (∀ s : X.Ω ≃+* X.Ω, s (r ^ p) = r ^ p → (∀ a, s (X.c a) = X.c a) → ∀ y : M, s y = y) ∧
      (∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M (placesBelowFourPoints (r ^ p) M) {p}) ∧ ∃ χ : Ge M →* Qb p, (∀ s, s.1 r = X.c (χ s) * r ∧ χ s ^ p = 1) ∧ ∀ s ∈ NuS M (placesBelowFourPoints (r ^ p) M) P, χ s = 1 :=
    ⟨_, cv_adjoin_placesBelowFourPoints k hf hf fun _ => id, mem_adjoin_simple_self _ _, fixes_adjoin_of_fixes_generator k, exists_commutator_not_mem_nuS₂ k hf, exists_root_character k hr hP⟩
  obtain ⟨f, rf⟩ : ∃ f, r ^ p = f := ⟨_, rfl⟩
  rw [rf] at hf w2 cM m uM na x2
  obtain ⟨F, cF, m', uF, le⟩ : ∃ F : IntermediateField ℚ_[p] X.Ω, Cv F (placesBelowFourPoints f F) ∧ f + f⁻¹ ∈ F ∧
      (∀ s : X.Ω ≃+* X.Ω, s (f + f⁻¹) = f + f⁻¹ → (∀ a, s (X.c a) = X.c a) → ∀ y : F, s y = y) ∧ ∀ y ∈ F, y ∈ M :=
    ⟨_, cv_adjoin_placesBelowFourPoints ℚ_[p] hf (transcendental_add_inv hf) fun s h => by rw [map_add, map_inv₀, h], mem_adjoin_simple_self _ _, fixes_adjoin_of_fixes_generator ℚ_[p],
      fun _ h => (adjoin_simple_le_iff (K := M.restrictScalars ℚ_[p])).2 (add_mem m (inv_mem m) : f + f⁻¹ ∈ M) h⟩
  have := cM.2.2.2.1
  have := cF.2.2.2.1
  have := compactSpace_Ge M
  have := isGalois_of_isAlgClosed_of_charZero F
  have : T2Space (X.Ω ≃ₐ[F] X.Ω) := krullTopology_t2
  have gF := fun V v => comap_notMem_placesBelowFourPoints_iff (X := X) (f := f) (V := V) (⟨_, m'⟩ : F) rfl v
  have up : ∀ s : X.Ω ≃+* X.Ω, s f = f → (∀ a, s (X.c a) = X.c a) → ∃ u : Ge M, ∀ y, u.1 y = s y := fun s a b =>
    ⟨⟨{ s with commutes' := uM s a b }, mem_ge_iff_fixes_const.2 b⟩, fun _ => rfl⟩
  obtain ⟨ρ, ι, c, ρ1, ic, ii, i0, ir, _, hc, cj, ci, _⟩ := inertia_conj_and_map_nuS_normal k hf P m m' le up
  have i1 : ∀ u y, ι u y = u.1 y := fun u y => (DFunLike.congr_fun (i0 u) y).trans (ρ1 _ y)
  have ge : ∀ (u : Ge M) a, u.1 (X.c a) = X.c a := ge_apply_const
  have ft : ∀ s : X.Ω ≃ₐ[F] X.Ω, s.restrictScalars ℚ_[p] (f + f⁻¹) = f + f⁻¹ := fun s => s.commutes ⟨_, m'⟩
  obtain ⟨η, hη⟩ := exists_restriction_hom_constants X F
  obtain ⟨E, _, _, _, _, _, π, h, p1, p2, h1, h3, h4, e1, e2⟩ := exists_fibre_product_extension ι ic ii (NuS M (placesBelowFourPoints f M) P) (by
    rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have xh : ∀ u v, h u = h v → χ u = χ v := fun u v e => by
    rw [← mul_inv_cancel_left v u, χ.map_mul, x2 (v⁻¹ * u) (h4.le (show h _ = 1 by rw [h.map_mul, h.map_inv, e, inv_mul_cancel])), mul_one]
  obtain ⟨w, hw⟩ := up w0.toRingEquiv w2 w3
  have wn : χ w ≠ 1 := fun e => w4 ((hw r).symm.trans ((x1 w).1.trans (by simp [e])))
  obtain ⟨V, v, v1, v2 : _ = _⟩ := PP_singleton_nonempty hf 2
  have v3 := (finiteAvoiding_iff_eval hf v).2 ⟨v1, by rw [v2]; norm_num, by rw [v2]; norm_num⟩
  obtain ⟨s, s1, s2, s3⟩ := exists_aut_apply_eq_inv hf
  obtain ⟨e, he⟩ := p2 { s.toRingEquiv with commutes' := uF s.toRingEquiv s1 s2 }
  refine ⟨F, _, M, _, E, _, _, ‹_›, ‹_›, ‹_›, π, h, _, V, cF, p1, p2, ⟨v, (gF V v).2 v3⟩, ⟨cM, h1, h3, h4, na, rfl⟩, ⟨h w, ⟨_, ⟨W, (pl_iff_pl_padic₂ k).2 w1, rfl⟩, w,
    fun y hy => by simp only [hw]; exact w5 y hy, rfl⟩, fun e => wn (x2 _ (h4.le e))⟩, ⟨e, mem_ge_iff_fixes_const.2 fun a => by rw [he]; exact s2 a, fun q hq => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨g, ⟨u, g1⟩, g2⟩ := e2 e
    obtain ⟨q, rfl⟩ := h3 q
    have a := xh (c g w) (q * w * q⁻¹) (Subtype.ext ((g2 w _ (hc g w)).trans ((hq (h w)).trans (by simp))))
    rw [χ.map_mul, χ.map_mul, mul_right_comm, ← χ.map_mul, mul_inv_cancel, χ.map_one, one_mul] at a
    have b : ∀ y, g y = u.1 (s y) := fun y => by rw [← eq_mul_inv_iff_mul_eq.1 g1, he]; exact i1 u _
    obtain ⟨z, hz⟩ := exists_const_eq_of_pow_eq_one (x := g r * r) (by
      simp only [mul_pow, ← map_pow, rf, b, s3, map_inv₀, show u.1 f = f from u.1.commutes ⟨_, m⟩, inv_mul_cancel₀ (ne_zero_of_transcendental hf)])
    have d := ge (c g w) z
    simp only [hz, map_mul, cj, (x1 _).1, a, b (X.c _), s2, ge] at d
    rw [ mul_mul_mul_comm, mul_eq_right₀ (by simp [ne_zero_of_transcendental hr]), ← map_mul, ← sq,
      map_eq_one_iff _ X.c.injective] at d
    exact wn ((pow_eq_one_iff_of_coprime ((Nat.coprime_primes hp Nat.prime_two).2 h2)).1 ⟨(x1 w).2, d⟩)
  · intro U u t ht
    have a : ∀ a, t (X.c a) = X.c a := fun a => by
      have := ht _ (c_mem_valuationSubring u.1 a)
      rwa [← hη, ← map_sub, valuation_c_lt_one_iff u.1, sub_eq_zero, ← X.c.injective.eq_iff, hη] at this
    obtain ⟨y, rfl⟩ := (ir t).2 ⟨fixes_of_fixes_add_inv_and_place hf u.1 ((gF U u.1).1 u.2) (ft t) (map_mem_iff_of_valuation_sub_lt_one U t ht) (a _), a⟩
    exact e1 y
  · rintro e _ ⟨_, ⟨U, u, rfl⟩, y, hy, rfl⟩
    obtain ⟨g, -, g2⟩ := e2 e
    exact ⟨_, ⟨_, ⟨_, (pl_iff_pl_padic₂ k).2 (Pl_smul_valuationSubring ((pl_iff_pl_padic₂ k).1 u) _), rfl⟩, _, ci g y U hy, rfl⟩, g2 y _ (hc g y)⟩
  · intro t e d b1 b2 b3
    obtain ⟨g, g1, g2⟩ := e2 e
    have b : ∀ y, π e y = t y → (π e * (ρ t)⁻¹) (t y) = t y := fun y h => (congrArg (π e) ((ρ t).symm_apply_eq.2 (ρ1 t y).symm)).trans h
    have tf : t f = f := t.commutes ⟨_, m⟩
    have b4 : π e f = f := fixes_of_fixes_add_inv_and_place hf v v3 (ft _) b1 (by rw [v2, map_ofNat, map_ofNat])
    obtain ⟨y, hy⟩ := inv_mem (mul_mem g1 ((ir (π e * (ρ t)⁻¹)).2 ⟨by simpa only [tf] using b f (b4.trans tf.symm), fun z => by
      obtain ⟨z, rfl⟩ := (η (ρ t)).surjective z
      simp only [hη, ρ1]
      exact b _ (b2 z)⟩))
    refine ⟨h y, fun u v e => ?_⟩
    rw [show d (h u) = h (c g u) from Subtype.ext ((b3 _).trans (g2 u _ (hc g u)).symm), ← h.map_inv, ← h.map_mul, ← h.map_mul]
    refine congrArg h (ii ?_)
    rw [ι.map_mul, ι.map_mul, ι.map_inv, hc, hy, show ι v = ρ t * ι u * (ρ t)⁻¹ by simp only [i0, e, map_mul, map_inv]]
    group
end
theorem mm_holds₂ : SurfaceActionLimitTower.MM := by
  intro p P hp h2 hP H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, ⟨τ, hr, -⟩, -⟩ := me_holds₃ p
  generalize τ 0 = r at hr
  obtain ⟨k, _⟩ : ∃ k : IntermediateField ℚ_[p] (algebraicClosure ℚ_[p] X.Ω), FiniteDimensional ℚ_[p] k := ⟨⊥, inferInstance⟩
  obtain ⟨F, D, M, C, E, _, _, _, _, _, π, h, I, V, a1, a2, a3, a4, a5, ⟨x, a6, a7⟩, ⟨e, a8, a9⟩, b1, b2, b3⟩ := exists_conj_compatible_action k h2 hr hP
  obtain ⟨q, hq⟩ := H p P ℚ_[p] X.Ω π.ker E F D I π.ker.subtype π V k h2 hP a1 continuous_subtype_val Subtype.val_injective a2 a3 π.ker.range_subtype.symm b1 b2 a4 ‹_›
    ⟨X.Ω, _, _, inferInstance, M, C, IsScalarTower.toAlgHom _ _ _, h, a5, fun t σ d a ⟨e, c1, c2, c3⟩ => b3 t e d c1 (fun z =>
      have z0 := mem_algebraicClosure_iff.2 (isAlgebraic_padic_iff_mem_Cs.2 ⟨z, rfl⟩)
      (c2 ⟨_, z0⟩).symm.trans (a ⟨_, z0⟩)) c3⟩ rfl rfl x a6 a7 e a8
  exact a9 q hq
end ProPGrothendieck.TowerLevels₃
