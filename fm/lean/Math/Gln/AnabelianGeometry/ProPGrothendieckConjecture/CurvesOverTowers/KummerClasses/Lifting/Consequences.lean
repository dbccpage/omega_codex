import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.DualBasis

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology PadicInt
open scoped Pointwise
section
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {V : X.ValuationRings} {V' : X'.ValuationRings} {e y : X.Au → ℤ_[p]} {e' : X'.Au → ℤ_[p]} {t b : X.Ω} {ρ : Qb p} {a a' : ℂ_[p]}
theorem padic_class_surjective_of_isUnit (p2 : p ≠ 2) (h : A.IsPadicClass p e) {s} (m : s ∈ A.J) (u : IsUnit (e s)) : e.Surjective := by
  obtain ⟨S, -, j, t, ts, ht⟩ := A.lv
  obtain ⟨E, _, _, _, _, ι, c, r⟩ := p2_E p2 X ht (S ∪ X.ConstantField₃)
  rw [Set.insert_eq_of_mem (Set.mem_union_left _ ts), ← j] at r
  have iJ : ∀ g, ι g ∈ A.J := fun g => (r _).2 ⟨g, rfl⟩
  let ψ : E →* Multiplicative ℤ_[p] := .mk' (fun g => .ofAdd (e (ι g))) fun g g' => by rw [map_mul, h.1 _ (iJ g) _ (iJ g')]; rfl
  have cψ : Continuous ψ := continuous_of_tendsto_nhds_one ψ fun W w => by
    obtain ⟨H, ⟨-, ⟨T, f, k⟩, -⟩, o⟩ := h.2.2 W w
    exact mem_map.2 (mem_of_superset (c (show (X.PointwiseFixingSubgroup T : Set X.Au) ∈ nearOneFilter₂ X from ⟨T, f, fun _ m => m⟩)) fun g m => o _ (k _ (mem_Fx_iff_forall_apply_eq.2 fun z o => o.elim (mem_Fx_iff_forall_apply_eq.1 m z) (mem_Fx_iff_forall_apply_eq.1 ((l1_cs A).1 (iJ g)) z))))
  obtain ⟨g, rfl⟩ := (r s).1 m
  intro z
  obtain ⟨z, rfl⟩ := u.dvd (a := z)
  obtain ⟨g', k⟩ : Multiplicative.ofAdd (e (ι g) * z) ∈ Set.range ψ := denseRange_natCast.induction_on z ((isCompact_range cψ).isClosed.preimage (continuous_ofAdd.comp (continuous_const_mul _)))
    fun k => ⟨g ^ k, by rw [map_pow, mul_comm, ← nsmul_eq_mul]; rfl⟩
  exact ⟨_, k⟩
theorem kernel_le_curveGroup_lifting : A.K ≤ A.J := sInf_le ⟨le_rfl, (l1_cs A).2, fun _ _ _ _ m _ => m⟩
theorem class_apply_eq_zero_of_decomposition (h : A.IsPadicClass p e) (z : A.Z0 V e) {s} (m : s ∈ A.J) (d : A.KeepsUniversalPoint V s) : e s = 0 := by
  obtain ⟨k, o, d⟩ := d
  simpa [h.1 _ (kernel_le_curveGroup_lifting o) _ m, Hz_apply_eq_zero_of_mem_K h o] using z _ (mul_mem (kernel_le_curveGroup_lifting o) m) d
theorem k2_z0 (w : A.IsClosedIsomorphismGraph₂ A' n R) (d : ∀ g ∈ R, A.KeepsUniversalPoint V g.1 ↔ A'.KeepsUniversalPoint V' g.2) (h : A.IsPadicClass p e) (h' : A'.IsPadicClass p e') (m : MatchAlongGraph A R e e') : A.Z0 V e ↔ A'.Z0 V' e' := by
  refine ⟨fun z s o r => ?_, fun z s o r => ?_⟩
  · obtain ⟨s', k⟩ := w.2.1.su s o
    have j := ((w.2.1.nm _ k).2 (res_eq_one_iff_fixes_Cs.2 ((l1_cs A').1 o))).2
    obtain ⟨g, k, ⟨⟩⟩ := k
    exact (m g k j).symm.trans (class_apply_eq_zero_of_decomposition h z j ((d g k).2 ⟨1, one_mem _, by rwa [one_mul]⟩))
  · obtain ⟨s', k⟩ := w.1.su s o
    exact (m _ k o).trans (class_apply_eq_zero_of_decomposition h' z ((w.1.nm _ k).2 (res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 o))).2 ((d _ k).1 ⟨1, one_mem _, by rwa [one_mul]⟩))
theorem k2_dn {k : ℕ} {F : MvPolynomial (Fin k) ℂ_[p]} (h : F ≠ 0) (α : Fin k → ℤ_[p]) : ∃ᶠ γ in 𝓝 α, MvPolynomial.eval (zC p ∘ γ) F ≠ 0 := fun o => h (by
  rw [nhds_pi] at o
  obtain ⟨I, T, t1, t2⟩ := mem_pi'.1 o
  refine MvPolynomial.funext_set (fun i => zC p '' T i) (fun i => ?_) fun x m => ?_
  · have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by rw [norm_p]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))).const_add (α i)
    rw [add_zero] at this
    have := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto (s := {α i}ᶜ) this (.of_forall fun n => by simp [hp.out.ne_zero]))
    exact (infinite_of_mem_nhds _ (t1 i)).image (AddMonoidHomClass.isometry_of_norm _ norm_zC₂).injective.injOn
  · choose γ g1 g2 using fun i => m i trivial
    rw [← show zC p ∘ γ = x from funext g2, map_zero]
    exact not_not.1 (t2 fun i _ => g1 i))
theorem exists_pow_dvd_hasKummerExponent_div_add (p2 : p ≠ 2) {ζ} (z : IsCompatibleRootsOfUnity₃ p ζ) {σ : padicAbsGaloisGroup p} {a b : Fin 2 → ℂ_[p]} {u : ℤ_[p]} (h : HasKummerExponent ζ σ (a 0 / a 1) u) (n : ℕ) (f : ∀ i, σ • (b i / a i) = b i / a i ∧ ‖b i / a i - 1‖ * p ^ (n + 1) < 1) :
    ∃ d, (p : ℤ_[p]) ^ n ∣ d ∧ HasKummerExponent ζ σ (b 0 / b 1) (u + d) := by
  have p1 : (1 : ℝ) ≤ p ^ (n + 1) := one_le_pow₀ (Nat.one_le_cast.2 hp.out.pos)
  have n1 : ∀ i, ‖b i / a i‖ = 1 := fun i => by
    have := (le_mul_of_one_le_right (norm_nonneg _) p1).trans_lt (f i).2
    rw [← sub_add_cancel (b i / a i) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact this.ne), norm_one, max_eq_right this.le]
  have n0 : ∀ i, b i / a i ≠ 0 := fun i => norm_ne_zero_iff.1 (n1 i ▸ one_ne_zero)
  obtain ⟨k1, k2⟩ := (kummerExponentsExist_holds p p2 p).2 ζ z σ (b 0 / a 0 / (b 1 / a 1))
  obtain ⟨d, k, -⟩ := k1 (fun m => (algebraMap (Qb p) ℂ_[p]).injective ((padicAbsGalois_smul_coe σ _).symm.trans ((smul_eq_self_of_Ka z h).2 m))) (div_ne_zero (n0 0) (n0 1))
    (by rw [padicAbsGalois_smul_def, map_div₀, ← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def, (f 0).1, (f 1).1])
  refine ⟨d, (k2 d u k).2.2.1 rfl n ?_, ?_⟩
  · rw [div_sub_one (n0 1), norm_div, n1, div_one, ← sub_sub_sub_cancel_right _ _ 1, sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)).trans ?_
    rw [max_mul_of_nonneg _ _ (by positivity), norm_neg]
    exact max_le (f 0).2.le (f 1).2.le
  · have := (k2 d u k).1 _ h
    have a0 := (div_ne_zero_iff.1 (n0 0)).2
    have a1 := div_ne_zero_iff.1 (n0 1)
    rwa [add_comm, show b 0 / a 0 / (b 1 / a 1) * (a 0 / a 1) = b 0 / b 1 by have := a1.1; have := a1.2; field_simp] at this
variable (p2 : p ≠ 2) (l1 : L1) (l2 : L2) (sh : A.IsDiscSheet₂ t V ρ b)
include p2 l1
theorem class_and_vanishing_of_value (h : A.HasValueAtPlace₅ t V e a) : A.IsPadicClass p e ∧ A.Z0 V e := by
  obtain ⟨ρ, b, φ, ⟨-, h⟩, -⟩ := h
  exact ⟨h.2.1, (((l1 p X p2 A t V ρ b h.1).2 p X.ζ e X.ep h.2.1).2 _ _ h).1.1 rfl⟩
include sh
theorem k2_lo (h : A.IsPadicClass p e ∧ A.Z0 V e) : ∃ φ, A.Lo t V (p ^ 2 * ρ) b e 0 φ := by
  obtain ⟨c, φ, k⟩ := (l1 p X p2 A t V ρ b sh).1.2 e h.1
  exact ⟨φ, (((l1 p X p2 A t V _ b k.2.1).2 p X.ζ e X.ep h.1).2 _ _ k.2).1.2 h.2 ▸ k⟩
include l2
theorem k2_ad (h : A.HasValueAtPlace₅ t V e a) (h' : A.HasValueAtPlace₅ t V y a') (s : ℤ_[p]) : A.HasValueAtPlace₅ t V (e + s • y) (a + zC p s * a') := by
  obtain ⟨φ, k⟩ := k2_lo p2 l1 sh (class_and_vanishing_of_value p2 l1 h)
  obtain ⟨φ', k'⟩ := k2_lo p2 l1 sh (class_and_vanishing_of_value p2 l1 h')
  obtain ⟨_, _, _, h, rfl⟩ := h
  obtain ⟨_, _, _, h', rfl⟩ := h'
  obtain ⟨-, rfl⟩ := (l2 p X p2 A _ _ _ _ _ _ _ k).1 _ _ _ _ h
  obtain ⟨-, rfl⟩ := (l2 p X p2 A _ _ _ _ _ _ _ k').1 _ _ _ _ h'
  exact ⟨_, _, _, by simpa using (l2 p X p2 A _ _ _ _ _ _ _ k).2.1 s _ _ _ k', rfl⟩
omit l1 sh in
theorem classValue_unique (h : A.HasValueAtPlace₅ t V e a) (h' : A.HasValueAtPlace₅ t V e a') : a = a' := by
  obtain ⟨_, _, _, h, rfl⟩ := h
  obtain ⟨_, _, _, h', rfl⟩ := h'
  rw [((l2 p X p2 A _ _ _ _ _ _ _ h).1 _ _ _ _ h').2]
theorem res_smul_classValue_of_fixesParameterAndClasses {g} (tv : FixesParameterAndClasses A t V g) (h : A.HasValueAtPlace₅ t V e a) : X.res g • a = zC p (X.χ g).1 * a := by
  obtain ⟨nm, ⟨k, m, d⟩, gt, c⟩ := tv
  have j := kernel_le_curveGroup_lifting m
  have hz := (class_and_vanishing_of_value p2 l1 h).1
  have r : X.res (k * g) = X.res g := by rw [map_mul, res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 j), one_mul]
  have cc : cj ℤ_[p] (k * g) e = e := funext fun s => by
    refine (show e ((k * g)⁻¹ * s * (k * g)) = e (g⁻¹ * (k⁻¹ * s * k⁻¹⁻¹) * g) from congrArg e (by group)).trans ((congrFun (c e hz) _).trans ?_)
    by_cases o : s ∈ A.J
    · exact class_conj_eq hz (inv_mem j) o
    · rw [hz.2.1 s o, hz.2.1 _ (by rwa [inv_inv, mul_mem_cancel_right j, mul_mem_cancel_left (inv_mem j)])]
  have h1 := k2_ad p2 l1 l2 sh h h ((X.χ g).1 - 1)
  obtain ⟨_, _, _, h, rfl⟩ := h
  have h2 := (l2 p X p2 A _ _ _ _ _ _ _ h).2.2.2.1 (k * g) ⟨fun s => by
    rw [← nm.1 s, show k * g * s * (k * g)⁻¹ = k * (g * s * g⁻¹) * k⁻¹ by group, mul_mem_cancel_right (inv_mem j), mul_mem_cancel_left j], fun W => by
    rw [← nm.2 W, mul_smul]
    exact ⟨fun o => by simpa using (A.st _ o).2 _ (inv_mem j), fun o => (A.st _ o).2 _ j⟩⟩
  rw [d, cc, AlgEquiv.mul_apply, gt, mem_Fx_iff_forall_apply_eq.1 (sh.2.1 j) t rfl, show X.χ (k * g) = X.χ g from congrArg padicCyclotomicChar r, r] at h2
  rw [sub_smul, one_smul, add_sub_cancel] at h1
  rw [classValue_unique p2 l2 ⟨_, _, _, h2, rfl⟩ h1, map_sub, map_one]; ring
theorem res_smul_classValue_div_of_fixesParameterAndClasses {g} (tv : FixesParameterAndClasses A t V g) (h : A.HasValueAtPlace₅ t V e a) (h' : A.HasValueAtPlace₅ t V y a') : X.res g • (a / a') = a / a' := by
  rw [padicAbsGalois_smul_def, map_div₀, ← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def, res_smul_classValue_of_fixesParameterAndClasses p2 l1 l2 sh tv h, res_smul_classValue_of_fixesParameterAndClasses p2 l1 l2 sh tv h', mul_div_mul_left _ _ ((X.χ g).isUnit.map _).ne_zero]
theorem exists_continuous_classValue_of_spansClassesAtPlace {k : ℕ} {E : Fin k → X.Au → ℤ_[p]} (sp : SpansClassesAtPlace A V E) : ∃ w : (Fin k → ℤ_[p]) → ℂ_[p], Continuous w ∧ ∀ γ, A.HasValueAtPlace₅ t V (∑ i, γ i • E i) (w γ) := by
  have ex : ∀ x ∈ Submodule.span ℤ_[p] (Set.range E), ∃ a, A.HasValueAtPlace₅ t V x a := fun x m => (k2_lo p2 l1 sh ((sp x).2 m)).elim fun φ h => ⟨_, _, _, φ, h, rfl⟩
  choose v hv using fun i => ex _ (Submodule.subset_span ⟨i, rfl⟩)
  have := (AddMonoidHomClass.isometry_of_norm _ (norm_zC₂ (p := p))).continuous
  refine ⟨fun γ => ∑ i, zC p (γ i) * v i, by fun_prop, fun γ => ?_⟩
  beta_reduce
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => obtain ⟨a, h⟩ := ex 0 (zero_mem _); simpa using k2_ad p2 l1 l2 sh h h (-1)
  | insert i s m ih => rw [Finset.sum_insert m, Finset.sum_insert m, add_comm, add_comm (_ * _)]; exact k2_ad p2 l1 l2 sh ih (hv i) _
end
theorem k2_of (_ : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (l1 : L1) (l2 : L2) (sb : TransportAlongGraphCoverings) (ba : ClassBasesAndAction) (gf : GoodClassesGenericAtCusp) (k1 : K1) : K2 := by
  intro p _ X p2 A X' A' n R pw l _ f t t' ρ ρ' b b' r V v V' v' g₀ h1 h2 h3 h4 h5 h6 h7 h8 c4 c4' eu sh sh' dc
  obtain ⟨c, hc⟩ := k1 p X p2 A X' A' n R pw l f t t' ρ ρ' b b' r V v V' v' g₀ h1 h2 h3 h4 h5 h6 h7 h8 c4 c4' eu sh sh' dc
  obtain ⟨s1, s2, s3, -⟩ := sb p X p2 A X' A' n R pw
  replace s2 := fun e (h : A.IsPadicClass p e) => s2 ℤ_[p] (𝓝 0) e nhds_neBot.ne h fun _ => Hz_apply_eq_zero_of_mem_K h
  obtain ⟨k, E, sp, -⟩ := (ba p X p2 A t ρ b V v c4 sh).1
  obtain ⟨k', E₁, sp₁, -⟩ := (ba p X' p2 A' t' ρ' b' V' v' c4' sh').1
  have hE := fun i => (sp (E i)).2 (Submodule.subset_span ⟨i, rfl⟩)
  choose E' e1 e2 using fun i => (s2 _ (hE i).1).exists
  have le : Submodule.span ℤ_[p] (Set.range E') ≤ Submodule.span ℤ_[p] (Set.range E₁) := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (sp₁ _).1 ⟨e1 i, (k2_z0 pw dc (hE i).1 (e1 i) (e2 i)).1 (hE i).2⟩)
  have mt : ∀ γ : Fin k → ℤ_[p], MatchAlongGraph A R (∑ i, γ i • E i) (∑ i, γ i • E' i) := fun γ g m o => by simp only [Finset.sum_apply, Pi.smul_apply, fun i => e2 i g m o]
  have rp : ∀ x x', A.IsPadicClass p x → A.Z0 V x → A'.IsPadicClass p x' → MatchAlongGraph A R x x' → ∃ γ : Fin k → ℤ_[p], ∑ i, γ i • E i = x ∧ ∑ i, γ i • E' i = x' := fun x x' h z h' m => by
    obtain ⟨γ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp x).1 ⟨h, z⟩)
    exact ⟨γ, rfl, (s2 _ h).unique ⟨((sp₁ _).2 (le ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨γ, rfl⟩))).1, mt γ⟩ ⟨h', m⟩⟩
  have sp' : SpansClassesAtPlace A' V' E' := fun x' => ⟨fun ⟨h', z⟩ => by
    obtain ⟨x, h, m⟩ := s3 x' h'
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ((rp x x' h ((k2_z0 pw dc h h' m).2 z) h' m).imp fun _ o => o.2), fun m => (sp₁ _).2 (le m)⟩
  obtain ⟨F, f0, hF⟩ := gf p X p2 A t ρ b r k E V v c4 sh eu sp
  obtain ⟨F', f0', hF'⟩ := gf p X' p2 A' t' ρ' b' r k E' V' v' c4' sh' ((s1 _).1 eu) sp'
  obtain ⟨w, w1, w2⟩ := exists_continuous_classValue_of_spansClassesAtPlace p2 l1 l2 sh sp
  obtain ⟨w', w1', w2'⟩ := exists_continuous_classValue_of_spansClassesAtPlace p2 l1 l2 sh' sp'
  refine ⟨c, fun g m i1 i2 tv tv' e e' a a' u u' h ka ka' => ext_of_toZModPow.1 fun j => ?_⟩
  have a0 : ∀ i, a i ≠ 0 := Fin.forall_fin_two.2 (div_ne_zero_iff.1 ka.1)
  have a0' : ∀ i, a' i ≠ 0 := Fin.forall_fin_two.2 (div_ne_zero_iff.1 ka'.1)
  have ex : ∀ i, ∃ γ : Fin k → ℤ_[p], MvPolynomial.eval (zC p ∘ γ) (F * F') ≠ 0 ∧ (∑ i, γ i • E i).Surjective ∧ ‖w γ / a i - 1‖ * p ^ (j + 1) < 1 ∧ ‖w' γ / a' i - 1‖ * p ^ (j + 1) < 1 := fun i => by
    obtain ⟨q1, q2, q3, q4, -⟩ := h i
    obtain ⟨α, r1, r2⟩ := rp _ _ (class_and_vanishing_of_value p2 l1 q3).1 (class_and_vanishing_of_value p2 l1 q3).2 (class_and_vanishing_of_value p2 l1 q4).1 q1
    obtain ⟨s, hs⟩ := q2 1
    have sj : s ∈ A.J := by_contra fun o => one_ne_zero (hs.symm.trans ((class_and_vanishing_of_value p2 l1 q3).1.2.1 s o))
    have cs : Continuous fun γ : Fin k → ℤ_[p] => (∑ i, γ i • E i) s := by fun_prop
    refine ((k2_dn (mul_ne_zero f0 f0') α).and_eventually (.and ?_ (.and ?_ ?_))).exists
    · exact (cs.continuousAt.eventually (Units.isOpen.mem_nhds (show IsUnit ((∑ i, α i • E i) s) by rw [r1, hs]; exact isUnit_one))).mono fun γ o => padic_class_surjective_of_isUnit p2 (class_and_vanishing_of_value p2 l1 (w2 γ)).1 sj o
    · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [classValue_unique p2 l2 (w2 α) (r1 ▸ q3), a0 i])
    · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [classValue_unique p2 l2 (w2' α) (r2 ▸ q4), a0' i])
  choose γ g1 g2 g3 g4 using ex
  simp only [map_mul, mul_ne_zero_iff] at g1
  obtain ⟨d, d1, d2⟩ := exists_pow_dvd_hasKummerExponent_div_add p2 X.ep ka j (b := fun i => w (γ i)) fun i => ⟨res_smul_classValue_div_of_fixesParameterAndClasses p2 l1 l2 sh tv (w2 _) (h i).2.2.1, g3 i⟩
  obtain ⟨d', d1', d2'⟩ := exists_pow_dvd_hasKummerExponent_div_add p2 X'.ep ka' j (b := fun i => w' (γ i)) fun i => ⟨res_smul_classValue_div_of_fixesParameterAndClasses p2 l1 l2 sh' tv' (w2' _) (h i).2.2.2.1, g4 i⟩
  have := congrArg (toZModPow j) (hc g m i1 i2 tv tv' _ _ _ _ _ _ (fun i => ⟨mt (γ i), g2 i, w2 _, w2' _, hF _ (g1 i).1, hF' _ (g1 i).2⟩) d2 d2')
  have z : ∀ d : ℤ_[p], (p : ℤ_[p]) ^ j ∣ d → toZModPow j d = 0 := fun d o => (ker_toZModPow j).ge (Ideal.mem_span_singleton.2 o)
  simpa [z d d1, z d' d1'] using this
end ProPGrothendieck.CurvesOverTowers
