import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.NoIntertwiners.LinearSystem

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck ProPGrothendieck.IR Module Submodule Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {U V : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
theorem dw_of_comp_eq {Ψ : Pt p V} {L D} (h : IsDerivationAlong₅ Ψ L D) (j : U → V) {ψ : Pt p U} {l} (a : ∀ y, Ψ (j y) = ψ y) (b : ∀ y, L (j y) = l y) : IsDerivationAlong₅ ψ l D := ⟨h.1, fun c u v s t =>
  h.2 (fun n => (c n).mapDomain j) u v (s.congr fun n => by rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]; simp only [a])
    (t.congr fun n => by rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]; simp only [a, b])⟩
theorem pow_mem_finiteOrderCharacters₂ {ζ : Pt p V} (z : ζ ∈ FiniteOrderCharacters₂ p V) (k : ℕ) : ζ ^ k ∈ FiniteOrderCharacters₂ p V := show IsLocallyConstant _ from funext (MonoidHom.pow_apply ζ k) ▸ IsLocallyConstant.comp z (· ^ k)
theorem exists_finiteOrder_pow_of_generic {R : Pt p V → Prop} (h : HoldsAtGeneralFiniteOrderPoints R) {M : ℕ} (n : M ≠ 0) : ∃ ζ ∈ FiniteOrderCharacters₂ p V, R (ζ ^ M) := by
  obtain ⟨S, a, b⟩ := h
  refine exists_finiteOrderCharacter_satisfying ⟨S.image (· ^ M), Finset.forall_mem_image.2 fun y m o => a y m fun l c => ?_, fun ζ z v w => b _ (pow_mem_finiteOrderCharacters₂ z M) (fun y m => by simp [v y m]) fun y m => by simpa using w _ (Finset.mem_image_of_mem _ m)⟩
  exact (pow_eq_one_iff_left n).1 ((map_pow l y M).symm.trans (o l c))
theorem apply_ite_eq_prod_coordinate {I : Type} (Ψ : Pt p (I → U)) (T : Finset I) (y : U) : Ψ (fun a => if a ∈ T then y else 1) = (∏ j ∈ T, co Ψ j) y := by
  induction T using Finset.induction_on with
  | empty => exact Ψ.map_one
  | insert a T n ih =>
    rw [Finset.prod_insert n, MonoidHom.mul_apply, ← ih]
    refine (congrArg Ψ (funext fun b => ?_)).trans (Ψ.map_mul _ _)
    by_cases e : b = a <;> simp [e, n]
variable [IsTopologicalGroup V] (fv : HasFreeFiniteRankHomology p V)
include fv
theorem divisor_invariant_under_translation_pow {G f : Br p V} (n : G ≠ 0) {Ψ : ContinuousCharacterPoint p V} (k : RingHom.ker (vl Ψ) = Ideal.span {f}) : ∃ M ≠ 0, ∀ ζ ∈ FiniteOrderCharacters₂ p V, (∀ (i : ℕ) c, vl ⟨Ψ.1 * ζ ^ i, c⟩ G = 0) →
    ∀ Ψ₀ : ContinuousCharacterPoint p V, vl Ψ₀ f = 0 → ∀ c, vl ⟨Ψ₀.1 * ζ ^ M, c⟩ f = 0 := by
  have := fv.1
  obtain ⟨-, ⟨_, _⟩, -⟩ := boundedRingNoetherianFactorial_holds p V fv
  let F := (UniqueFactorizationMonoid.factors G).toFinset.image fun q => Ideal.span {q}
  refine ⟨F.card.factorial, Nat.factorial_ne_zero _, fun ζ z g Ψ₀ o c => ?_⟩
  let t : ContinuousCharacterPoint p V → ℕ → ContinuousCharacterPoint p V := fun Φ i => ⟨Φ.1 * ζ ^ i, Φ.2.mul (IsLocallyConstant.continuous (pow_mem_finiteOrderCharacters₂ z i))⟩
  have ta : ∀ Φ i j, t (t Φ i) j = t Φ (i + j) := fun Φ i j => Subtype.ext (by simp only [t, pow_add, mul_assoc])
  choose π hπ using fun i => exists_boundedFunctionRing_pullback fv (ω := (· * ζ ^ i)) ⟨id, _, pow_mem_finiteOrderCharacters₂ z i, continuous_id, fun _ _ => rfl⟩
  replace hπ : ∀ i Φ q, vl Φ (π i q) = vl (t Φ i) q := fun i Φ q => RingHom.congr_fun (hπ i Φ).2 q
  obtain ⟨m, hm⟩ := exists_pow_succ_eq_one_of_mem_finiteOrderCharacters z
  have t0 : ∀ Φ i, t Φ ((m + 1) * i) = Φ := fun Φ i => Subtype.ext (by simp only [t, pow_mul, hm, one_pow, mul_one])
  have sh : ∀ a b c, RingHom.ker (vl (t Ψ a)) = RingHom.ker (vl (t Ψ b)) → RingHom.ker (vl (t Ψ (a + c))) = RingHom.ker (vl (t Ψ (b + c))) := fun a b c e => Ideal.ext fun q => by
    simpa only [RingHom.mem_ker, hπ, ta] using SetLike.ext_iff.1 e (π c q)
  have mF : ∀ i, RingHom.ker (vl (t Ψ i)) ∈ F := fun i => by
    have e : RingHom.ker (vl (t Ψ i)) = Ideal.span {π (m * i) f} := Ideal.ext fun q => by
      rw [RingHom.mem_ker, ← hπ, ← RingHom.mem_ker, k, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      have i1 : ∀ q, π (m * i) (π i q) = q := fun q => boundedFunctionRing_ext fun Φ => by rw [hπ, hπ, ta, ← add_one_mul, t0]
      have i2 : ∀ q, π i (π (m * i) q) = q := fun q => boundedFunctionRing_ext fun Φ => by rw [hπ, hπ, ta, add_comm, ← add_one_mul, t0]
      exact ⟨fun o => i1 q ▸ map_dvd _ o, fun o => i2 f ▸ map_dvd _ o⟩
    have d : π (m * i) f ∣ G := Ideal.mem_span_singleton.1 (e.le (g i _))
    obtain ⟨q, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd n ((Ideal.span_singleton_prime (ne_zero_of_dvd_ne_zero n d)).1 (e ▸ RingHom.ker_isPrime _)).irreducible d
    exact Finset.mem_image.2 ⟨q, Multiset.mem_toFinset.2 a, (Ideal.span_singleton_eq_span_singleton.2 b.symm).trans e.symm⟩
  obtain ⟨a, b, lt, le, e⟩ : ∃ a b, a < b ∧ b ≤ F.card ∧ RingHom.ker (vl (t Ψ a)) = RingHom.ker (vl (t Ψ b)) := by
    obtain ⟨a, u, b, v, w, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (F.card + 1)) (t := F) (by simp) fun i _ => mF i
    simp only [Finset.mem_range] at u v
    exact w.lt_or_gt.elim (⟨a, b, ·, by omega, e⟩) (⟨b, a, ·, by omega, e.symm⟩)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt lt) ((Nat.sub_le b a).trans le)
  have pe : ∀ s, RingHom.ker (vl (t Ψ a)) = RingHom.ker (vl (t Ψ (a + (b - a) * s))) := fun s => by
    induction s with
    | zero => rfl
    | succ s ih => exact ih.trans ((sh _ _ _ e).trans (by rw [mul_add_one]; congr 3; omega))
  have := sh _ _ (m * a) (pe s)
  rw [← hs, add_right_comm, add_comm a, ← add_one_mul, ← ta, t0, k] at this
  obtain ⟨q, e⟩ := Ideal.mem_span_singleton.1 (k.le ((hπ ..).trans (this.le (Ideal.mem_span_singleton_self f))))
  exact (hπ _ Ψ₀ f).symm.trans (by rw [e, map_mul, o, zero_mul])
omit fv
variable [IsTopologicalGroup U] {K n : Type} [Group K] [Fintype n] {r : K →* MulAut U} {x : n → U} {J : K → Matrix n n (Br p U)} {Y : Fa p U}
theorem hasNoInvariantMap_open (fu : HasFreeFiniteRankHomology p U) (fv : HasFreeFiniteRankHomology p V) (hJ : ∀ Ψ : ContinuousCharacterPoint p U, ulH r x J (vl Ψ) Ψ.1) (sb : IsBoundedStableFamily (Set.range fun k => ⇑(r k)) id Y) {μ : n → Br p U} (z : ∀ (Ψ : ContinuousCharacterPoint p U) w, (fun i => vl Ψ (μ i)) ⬝ᵥ w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles Ψ.1, c ∘ x = w)
    {ω ω' : Pt p V → Pt p U} (o : pointMapCondition ω) (o' : pointMapCondition ω') {y : ContinuousCharacterPoint p V} {j} (nj : ω' y.1 (x j) - 1 ≠ 0) (rk : HoldsOffThinSet fun Φ => finrank ℂ_[p] (Y (ω y.1)) = finrank ℂ_[p] (Y (ω Φ)))
    (u : HasNoInvariantMap (Set.range fun k => ⇑(r k)) (ω y.1) (ω' y.1) (Y (ω y.1))) : ∃ φ : Br p V, vl y φ ≠ 0 ∧ ∀ Φ, vl Φ φ ≠ 0 → HasNoInvariantMap (Set.range fun k => ⇑(r k)) (ω Φ.1) (ω' Φ.1) (Y (ω Φ.1)) := by
  have := fu.1
  obtain ⟨-, ⟨dm, uf⟩, -⟩ := boundedRingNoetherianFactorial_holds p V fv
  obtain ⟨π, hπ⟩ := exists_boundedFunctionRing_pullback fv o
  obtain ⟨π', hπ'⟩ := exists_boundedFunctionRing_pullback fv o'
  choose c hπ using hπ
  choose c' hπ' using hπ'
  have m : ∀ q, (fun Φ => vl ⟨_, c Φ⟩ q) ∈ Br p V := fun q => Set.mem_of_eq_of_mem (funext fun Φ => (RingHom.congr_fun (hπ Φ) q).symm) (π q).2
  have m' : ∀ q, (fun Φ => vl ⟨_, c' Φ⟩ q) ∈ Br p V := fun q => Set.mem_of_eq_of_mem (funext fun Φ => (RingHom.congr_fun (hπ' Φ) q).symm) (π' q).2
  obtain ⟨_, s, s1, s2⟩ := exists_bounded_sections_span_eq sb fun y => (uc p U y).2
  replace sb := fun Φ => (sb.choose_spec.2 _ (c Φ)).2
  let R := (Br p V).toSubring
  have : IsDomain R := dm
  obtain ⟨φ, n0, rk⟩ := Th_iff_exists_ne_zero_function.1 rk
  obtain ⟨w, n0⟩ := Br_ne_zero_iff_exists_value_ne_zero.1 n0
  obtain ⟨d, P, ⟨_, v⟩, d0, hP⟩ := exists_matrix_pj_mem_rd (R := R) x (s := fun t Φ => s t ⟨_, c Φ⟩) (fun t y => m ⟨_, s1 t y⟩) (A := fun Φ => Y (ω Φ.1)) (fun Φ => s2 ⟨_, c Φ⟩) (fun Φ q i => ((hJ ⟨_, c Φ⟩).2.2 q ((sb Φ).2.1 i)).1)
    (φ := φ) (y := y) n0 (fun Φ q => (rk Φ q).symm) (d := ⟨_, sub_mem (m' (uc p U (x j))) (one_mem _)⟩) nj
  obtain ⟨p1, p2⟩ := hP d dvd_rfl
  have key := fun (Φ : ContinuousCharacterPoint p V) (q : d.1 Φ ≠ 0) => hasNoInvariantMap_linear_system (hJ ⟨_, c Φ⟩) (hJ ⟨_, c' Φ⟩) (sb Φ) (p2 Φ q) (j := j) (left_ne_zero_of_mul ((congrFun (congrArg Subtype.val v) Φ).symm.trans_ne q)) (z ⟨_, c' Φ⟩)
  have b' : ∀ i, (fun Φ : ContinuousCharacterPoint p V => (ω' Φ.1 ∘ x - 1) i) ∈ RegularAwayFromZeros R d := fun i => le_localisedSubring (sub_mem (m' (uc p U (x i))) (one_mem _))
  have q : matrixEntriesMemSubring (RegularAwayFromZeros R d) fun Φ => npQ (ω' Φ.1 ∘ x - 1) j := fun _ _ => sub_mem (ite_zero_mem_functions _ (b' _)) (ite_zero_mem_functions _ (b' _))
  have z0 : matrixEntriesMemSubring (RegularAwayFromZeros R d) fun _ => (0 : Matrix n n ℂ_[p]) := fun _ _ => zero_mem _
  obtain ⟨ξ, a, b⟩ := onlyZeroIntertwiner_open (R := R) uf (d := d) (L := fun t Φ => Sum.elim ![1, of fun _ => Pi.single j 1, of fun _ i => vl ⟨_, c' Φ⟩ (μ i), 1] (fun _ => npQ (ω' Φ.1 ∘ x - 1) j) t)
    (M := fun t Φ => Sum.elim ![P Φ, 1, 1, of fun i _ => ω Φ.1 (x i) - 1] (fun k => (J k).map (vl ⟨_, c Φ⟩) * P Φ) t) (L' := fun t Φ => Sum.elim ![1, 0, 0, 0] (fun k => npQ (ω' Φ.1 ∘ x - 1) j * (J k).map (vl ⟨_, c' Φ⟩)) t) (M' := fun _ _ => 1) (by
      rintro (t | k)
      · fin_cases t
        exacts [⟨matrixEntriesMemSubring_one, p1, matrixEntriesMemSubring_one, matrixEntriesMemSubring_one⟩, ⟨fun _ _ => const_single_mem_subring _ _, matrixEntriesMemSubring_one, z0, matrixEntriesMemSubring_one⟩, ⟨fun _ _ => le_localisedSubring (m' _), matrixEntriesMemSubring_one, z0, matrixEntriesMemSubring_one⟩, ⟨matrixEntriesMemSubring_one, fun i _ => le_localisedSubring (sub_mem (m (uc p U (x i))) (one_mem _)), z0, matrixEntriesMemSubring_one⟩]
      exact ⟨q, .mul (fun _ _ => le_localisedSubring (m _)) p1, q.mul fun _ _ => le_localisedSubring (m' _), matrixEntriesMemSubring_one⟩) d0 ((key y d0).1 u)
  exact ⟨ξ, a, fun Φ q => (key Φ (b Φ q).1).2 (b Φ q).2⟩
end
theorem noIntertwiners_of_noMapsAtGeneralPairs (H : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist) (_ : DerivativesAtPoint) (_ : LimitCocycleContinuous) (_ : NoMapsAtGeneralPairs) : NP := by
  obtain ⟨kz, -, -, ke, bf, -, ul, -⟩ := H
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m pe ym tt _ _ _ _ U le oU
  obtain ⟨O₁, l₁, cr⟩ := exists_characteristic_le_of_isProPSurfaceGroup hQ h3 U oU
  obtain ⟨k0, ke⟩ := ke p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU
  obtain ⟨O, d, c₂, yz⟩ := k0 _ _ (k0 _ _ (ym U le oU).1 (pe.1.2 U le oU).1.2) (k0 _ _ (tt U le oU) (ul p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU))
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U oU
  obtain ⟨f1, -, f2⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U oU oU
  obtain ⟨-, z1, z2⟩ := kz p Q g a b G₀ p2 hQ h3 h4 h5 U h x χ U u f1 (uc p U) ⟨id, 1, continuous_id, IsLocallyConstant.const _, fun _ _ => (mul_one _).symm⟩
  have := h3_dom f1
  refine ⟨O ⊓ O₁, d, cr_inf₂ c₂ cr, fun O' l' d' dl cr' I _ T i iT Ψ Ψ₀ f nT kf f0 t₀ ok => ?_⟩
  obtain ⟨k1, -, k2⟩ := ke O' (l'.trans (inf_le_right.trans l₁)) cr'
  replace k1 := (dr_le_self d').trans k1
  obtain ⟨r, e, hr⟩ := k2 _ k1
  obtain ⟨⟨tm, st⟩, tt, -, dj, -⟩ := yz O' (l'.trans inf_le_left) d' dl cr'
  have kw := stepsDeterminedByTraces_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU _ k1
  have hb := (eventually_commutator_of_eventually p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU).1 _ k1
  have ho : ∀ k ∈ rs (dr (HomologyTrivialStabilizer p κ.range O') d') U, ∀ c ∈ ContinuousTwistedCocycles (1 : Pt p U), c ∘ k = c := fun k ⟨_, i, o⟩ c z => funext fun y => cocycle_one_apply_eq_of_mem_nn oU (k1 i) z y _ (o y)
  generalize rs (dr (HomologyTrivialStabilizer p κ.range O') d') U = N at *
  have fv := f2 I
  have fd := fun ψ => ((h3_fd f1).choose_spec ψ).1
  have := f1.1
  obtain ⟨j, jT, ji⟩ : ∃ j ∈ T, j ≠ i := by_contra fun o => nT (Finset.eq_singleton_iff_unique_mem.2 ⟨iT, fun j q => by_contra fun n => o ⟨j, q, n⟩⟩)
  have cs : ∀ a : I, Continuous fun y : U => (Pi.mulSingle a y : I → U) := fun a => continuous_mulSingle (A := fun _ => U) a
  have cT : Continuous fun (y : U) a => if a ∈ T then y else 1 := continuous_pi fun a => by split_ifs; exacts [continuous_id, continuous_const]
  have c1 : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const _
  have o1 : pointMapCondition fun Φ : Pt p (I → U) => co Φ i := ⟨_, 1, c1, cs i, fun _ _ => (mul_one _).symm⟩
  have o2 : pointMapCondition fun Φ : Pt p (I → U) => ∏ j ∈ T, co Φ j := ⟨_, 1, c1, cT, fun _ _ => ((mul_one _).trans (apply_ite_eq_prod_coordinate ..)).symm⟩
  have cψ : Continuous (co Ψ.1 i) := Ψ.2.comp (cs i)
  have cχ : Continuous ⇑(∏ j ∈ T, co Ψ.1 j) := (Ψ.2.comp cT).congr (apply_ite_eq_prod_coordinate _ _)
  have su : ∀ ψ : Pt p U, Continuous ψ → ∃ Φ : Pt p (I → U), Continuous Φ ∧ co Φ i = ψ := fun ψ c => ⟨ψ.comp (Pi.evalMonoidHom _ i), c.comp (continuous_apply i), MonoidHom.ext fun y => by simp⟩
  obtain ⟨γ, γ0, hγ⟩ := Th_iff_exists_ne_zero_function.1 (Th_and_of_isDomain (holdsOffThinSet_ne_one_of_universal u) (Th_and_of_isDomain tm tt))
  by_cases gen : vl ⟨_, cψ⟩ γ = 0
  · obtain ⟨π, hπ⟩ := exists_boundedFunctionRing_pullback fv o1
    obtain ⟨M, M0, inv⟩ := divisor_invariant_under_translation_pow fv (G := π γ) (by
      obtain ⟨ψ, n⟩ := Br_ne_zero_iff_exists_value_ne_zero.1 γ0
      obtain ⟨Φ, c, q⟩ := su _ ψ.2
      exact Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨Φ, c⟩, (RingHom.congr_fun (hπ ⟨Φ, c⟩).2 γ).trans_ne (by rwa [show (⟨co Φ i, _⟩ : ContinuousCharacterPoint p U) = ψ from Subtype.ext q])⟩) kf
    have t1 : co Ψ₀.1 i ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (g := Ψ₀.1) t₀ (cs i)
    have t2 : ∏ j ∈ T, co Ψ₀.1 j ∈ FiniteOrderCharacters₂ p U := show IsLocallyConstant _ from funext (apply_ite_eq_prod_coordinate Ψ₀.1 T) ▸ IsLocallyConstant.comp_continuous (g := Ψ₀.1) t₀ cT
    obtain ⟨n, hn⟩ := exists_pow_succ_eq_one_of_mem_finiteOrderCharacters t2
    obtain ⟨-, _, pp, _, x', χ', w⟩ := id f1
    obtain ⟨ζ, z, dj, n1⟩ := exists_finiteOrder_pow_of_generic ((bf p U _ x' χ' pp w.1 w.2.1 w.2.2).2.1 _ (holdsOffThinSet_pullback_of_surjective f1 (ω := ((∏ j ∈ T, co Ψ₀.1 j) * ·)) t2 continuous_id (fun _ _ => mul_comm _ _)
      (fun ψ c => ⟨(∏ j ∈ T, co Ψ₀.1 j) ^ n * ψ, (IsLocallyConstant.continuous (pow_mem_finiteOrderCharacters₂ t2 n)).mul c, by rw [← mul_assoc, ← pow_succ', hn, one_mul]⟩) (Th_and_of_isDomain (dj _ t1) (holdsOffThinSet_ne_one_of_universal u)))) M0
    let ξ : Pt p (I → U) := ζ.comp (Pi.evalMonoidHom _ j)
    have z' : ξ ∈ FiniteOrderCharacters₂ p _ := IsLocallyConstant.comp_continuous (g := ζ) z (continuous_apply j)
    have a1 : ∀ (Φ : Pt p (I → U)) (k : ℕ) a, co (Φ * ξ ^ k) a = co Φ a * if a = j then ζ ^ k else 1 := fun Φ k a => MonoidHom.ext fun y => by
      by_cases q : a = j
      · simp [ξ, q]
      · simp [ξ, q, Ne.symm q]
    have a2 : ∀ (Φ : Pt p (I → U)) (k : ℕ), co (Φ * ξ ^ k) i = co Φ i := fun Φ k => by rw [a1, if_neg ji.symm, mul_one]
    have a3 : ∏ a ∈ T, co (Ψ₀.1 * ξ ^ M) a = (∏ j ∈ T, co Ψ₀.1 j) * ζ ^ M := by simp only [a1, Finset.prod_mul_distrib, Finset.prod_ite_eq', jT, if_true]
    let y : ContinuousCharacterPoint p (I → U) := ⟨Ψ₀.1 * ξ ^ M, Ψ₀.2.mul (IsLocallyConstant.continuous (pow_mem_finiteOrderCharacters₂ z' M))⟩
    have cy : Continuous ⇑((∏ j ∈ T, co Ψ₀.1 j) * ζ ^ M) := (IsLocallyConstant.continuous t2).mul (IsLocallyConstant.continuous (pow_mem_finiteOrderCharacters₂ z M))
    obtain ⟨j₀, nj⟩ : ∃ j₀, ((∏ j ∈ T, co Ψ₀.1 j) * ζ ^ M) (x j₀) - 1 ≠ 0 := not_forall.1 fun q => n1 (MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u) (MonoidHom.ker _) (isClosed_eq cy continuous_const) fun i => sub_eq_zero.1 (q i)))
    have nh := no_intertwiners_of_yk_eq_of_dj (st_bc_of_hbN hb cy) (st _ (IsLocallyConstant.continuous t1)) ok.2.1 dj
    subst e
    choose α _ hα using z1
    obtain ⟨J, hJ⟩ : ∃ J : _ → Matrix _ _ (Br p U), ∀ Ψ : ContinuousCharacterPoint p U, ulH r x J (vl Ψ) Ψ.1 := ⟨fun k => .of fun i => α (r k (x i)), fun Ψ => ⟨Ψ.2, fun k => (hr k).2.2 _ Ψ.2, fun c m =>
      ⟨fun o => funext fun y => by simp [hα y Ψ c m, show ∀ i, c (x i) = 0 from congrFun o], fun k => ⟨mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (hr k).1, fun s t => by
        simp only [Function.comp_apply, map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2, (hr k).2.2 _ Ψ.2]⟩, funext fun i => (hα _ Ψ c m).symm⟩⟩⟩⟩
    obtain ⟨φ, φ0, hφ⟩ := hasNoInvariantMap_open f1 fv hJ (Y := Y U) ⟨{s | (∀ y, (s · y) ∈ BoundedCharacterFunctions p U) ∧ (∀ χ : Pt p U, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ) ∧ HoldsOffThinSet fun χ => s χ ∈ Y U χ}, fun _ q => q.1, fun ψ c =>
        ⟨(congrFun (pe.1.2 U le oU).1.1 ψ).symm.trans (congrArg (TwistedCoboundaries ψ ⊔ span _ ·) (Set.ext fun _ => ⟨fun ⟨s, a, b, c, q⟩ => ⟨s, ⟨a, b, c⟩, q.symm⟩, fun ⟨s, ⟨a, b, c⟩, q⟩ => ⟨s, a, b, c, q.symm⟩⟩)), st ψ c⟩⟩
      (μ := Sum.elim (fun i => -(uc p U (x (.inr i)) - 1)) fun i => uc p U (x (.inl i)) - 1) (fun Φ w => .trans (by
        rw [mu_eq_elim_dotProduct]; refine iff_of_eq (congrArg (· ⬝ᵥ w = 0) (funext ?_)); rintro (i | i) <;> simp <;> rfl) ((z2 Φ Φ.1 rfl).2.2 w)) o1 o2 (y := y) (j := j₀) (a3 ▸ nj)
      (holdsOffThinSet_pullback_of_surjective fv c1 (cs i) (fun _ _ => (mul_one _).symm) su (holdsOffThinSubset_mono ok.2.2 fun _ _ _ q => (a2 Ψ₀.1 M).symm ▸ q.1)) (by simpa only [y, a2, a3] using nh)
    refine hφ Ψ fun q => φ0 ?_
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 (kf.le q)
    rw [map_mul, inv ξ z' (fun k c => (RingHom.congr_fun (hπ ⟨_, c⟩).2 γ).trans (by simpa only [a2] using gen)) Ψ₀ f0, zero_mul]
  obtain ⟨n1, tm, tt⟩ := hγ ⟨_, cψ⟩ gen
  refine hasNoInvariantMap_of_unlinked_steps (st_bc_of_hbN hb cχ) (st _ cψ) fun S T' T₁ cS cT' an => False.elim ?_
  obtain ⟨l, l', hl, hl', r2⟩ := tt S cS
  have zl : ∀ l : Q → ℂ_[p], IsZeroExtendedHom U₀ l → l ∘ ((↑) : U → Q) ∈ ContinuousTwistedCocycles (1 : Pt p U) ∧ (fun v : I → U => l (v i) - l (v j)) ∈ ContinuousTwistedCocycles (1 : Pt p (I → U)) ∧ l 1 = 0 := fun l q =>
    ⟨mem_continuousTwistedCocycles_iff₂.2 ⟨q.1.comp continuous_subtype_val, fun s t => by simpa using q.2.2 _ (le s.2) _ (le t.2)⟩, mem_continuousTwistedCocycles_iff₂.2 ⟨by have := q.1; fun_prop, fun s t => by
      simp only [Pi.mul_apply, Subgroup.coe_mul, q.2.2 _ (le (s _).2) _ (le (t _).2), MonoidHom.one_apply]; ring⟩, by simpa using q.2.2 1 U₀.one_mem 1 U₀.one_mem⟩
  obtain ⟨α, β, n0, D, hD⟩ : ∃ α β : ℂ_[p], (α ≠ 0 ∨ β ≠ 0) ∧ ∃ D, IsDerivationAlong₅ Ψ.1 (α • (fun v : I → U => l (v i) - l (v j)) + β • fun v : I → U => l' (v i) - l' (v j)) D := by
    have := h3_dom fv
    by_cases q : f = 0
    · exact ⟨1, 0, .inl one_ne_zero, by
        simpa using (genericPointDerivations_holds p _ fv _ Ψ.1 _ (zl l hl).2.1 _ (zl l hl).2.1 (Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 (by rw [kf, q, Ideal.span_singleton_zero])))).1 rfl⟩
    have pf := (Ideal.span_singleton_prime q).1 (kf ▸ RingHom.ker_isPrime _)
    refine (genericPointDerivations_holds p _ fv (Subtype.val '' {Ψ | vl Ψ f = 0}) Ψ.1 _ (zl l hl).2.1 _ (zl l' hl').2.1 ⟨⟨Ψ, kf.ge (Ideal.mem_span_singleton_self f), rfl⟩, Ψ.2, fun R t => ?_⟩).2 (((boundedRingNoetherianFactorial_holds p _ fv).2.2.2.2.1 _).2 ⟨f, pf, rfl⟩)
    obtain ⟨s, ⟨Φ, ⟨Φ', q, v⟩, n⟩, t⟩ := Ti_iff_exists_nonvanishing_function.1 t
    obtain rfl := Subtype.ext v
    refine t Ψ ⟨Ψ, kf.ge (Ideal.mem_span_singleton_self f), rfl⟩ fun w => n ?_
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 (kf.le w)
    exact (map_mul ..).trans (mul_eq_zero_of_left q _)
  have d1 : IsDerivationAlong₅ (co Ψ.1 i) ((α • l + β • l') ∘ ((↑) : U → Q)) D := dw_of_comp_eq hD (Pi.mulSingle i) (fun _ => rfl) fun y => by simp [ji, (zl l hl).2.2, (zl l' hl').2.2]
  have d2 : IsDerivationAlong₅ (∏ j ∈ T, co Ψ.1 j) 0 D := dw_of_comp_eq hD _ (apply_ite_eq_prod_coordinate _ _) fun y => by simp [iT, jT]
  obtain ⟨w1, w2⟩ := kw _ S _ cψ n1 cS
  refine r2 α β ((w2 _ (add_mem (smul_mem _ α (zl l hl).1) (smul_mem _ β (zl l' hl').1)) D d1).2 fun k q => ?_) |>.elim fun q1 q2 => n0.elim (· q1) (· q2)
  rw [(w1 _ _ _ cχ cT').1 an k q]
  generalize ∏ j ∈ T, co Ψ.1 j = ω at *
  by_cases n2 : ω = 1
  · subst n2
    have := finiteDimensional_of_le cT'.2.1.2.1
    have D1 : D 1 = 0 := by simpa using hD.1 1 1
    rw [subquotient_trace_eq_trace_of_model (cT'.2.1.2.2 k q) (g := T'.mkQ.submoduleMap T₁) (LinearMap.submoduleMap_surjective _ _) (fun c => Subtype.ext_iff.trans (Quotient.mk_eq_zero _)) (a := 1)
      fun c => congrArg (T'.mkQ.submoduleMap T₁) (Subtype.ext (ho k q c (cT'.2.1.2.1 c.2)).symm), LinearMap.trace_one, ← nsmul_one, map_nsmul, D1, nsmul_zero]
  have w := (kw _ _ _ cχ n2 cT').2 0 (zero_mem _)
  exact (w D d2).1 ((w 0 ⟨by simp, fun a u v _ t => by simpa using t⟩).2 (by simp)) k q
end ProPGrothendieck.VirtuallySolubleAction
