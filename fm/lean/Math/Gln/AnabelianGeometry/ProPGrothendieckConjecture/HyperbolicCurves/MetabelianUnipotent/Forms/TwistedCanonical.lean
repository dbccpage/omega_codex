import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Eigenvectors

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
theorem neBot_and_eventually_eval_ne_zero (hp : p ≠ 2) : A.𝓩.NeBot ∧ ∀ G ≠ 0, ∀ᶠ V in A.𝓩, X.ev V.1 G ≠ 0 := by
  obtain ⟨-, ne, fin⟩ := (ev_holds₂ p X hp).2 A.t A.mp.rc.1
  refine ⟨comap_neBot fun S hS => ?_, fun G G0 => eventually_comap.2 ((fin G G0).mono fun z h V e =>
    ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 (h V.1 ⟨V.2.1, V.2.2.1, e⟩)).2)⟩
  obtain ⟨z, k, zB⟩ := ((show ∀ᶠ z in cofinite, z ∈ S from hS).and A.mp.rc.2.1.eventually_cofinite_notMem).exists
  obtain ⟨W, hW⟩ := (ne z).1
  exact ⟨⟨W, PP_mono (Set.singleton_subset_iff.2 zB) hW⟩, (show X.ev W A.t = z from hW.2.2) ▸ k⟩
section
variable (hp : p ≠ 2) (nc : ∀ V, ¬ A.IsCuspPlace V) {O : OpenSubgroup Q} {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (hL : L = A.LayerFunctionSet O.toSubgroup)
include hp nc hL
theorem place_eq_of_WS_single_le (nh : ∀ V W : A.P, (∀ G, A.Lw O.toSubgroup G → X.ev V G = 0 → X.ev W G = 0) → A.AreConjugatePlaces₂ O.toSubgroup V W) : ∃ T : Set (Place (Qb p) L), T.Finite ∧
    ∀ P ∉ T, ∀ R ∉ T, FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single R 1) → P = R := by
  classical
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp O.toSubgroup := hL ▸ fx_LO_eq_co_sub hp O
  obtain ⟨ht, k2⟩ := eigenvector_mul_regular_iff_mem_differentials hp nc hL (M := 0) one_ne_zero (h := 1) (D := 0) (by simp) (by simp [ord_one]) tL
  let τ : L := ⟨A.t, tL⟩
  have rc : IsUnramifiedContinuousRep X τ.1 A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := fx ▸ co_rc0 A.mp O
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  refine ⟨_, (ord_finite (k := Qb p) τ).union (A.mp.rc.2.1.biUnion fun b _ => ord_finite (k := Qb p) (τ - algebraMap _ _ b)), ?_⟩
  have up : ∀ P ∉ (Function.support fun V : Place (Qb p) L => ord V τ) ∪ ⋃ b ∈ A.B, Function.support fun V : Place (Qb p) L => ord V (τ - algebraMap _ _ b),
      ∃ V : A.P, V.1.comap (algebraMap L _) = P.1 ∧ ∀ f : L, f * dx (Qb p) L τ ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L) →
        (X.ev V f = 0 ↔ f * dx (Qb p) L τ ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)) := fun P n => by
    simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at n
    obtain ⟨W, hW⟩ := exists_valuationSubring_extension (algebraMap L X.Ω) P.1
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := (pl_iff_exists_place_comap_eq₂ W).2 ⟨P, hW⟩
    have tW : τ.1 ∈ W := (i4_mem hW τ).2 n.1.ge
    have m : W ∈ X.PP A.t A.Bᶜ := ⟨v, tW, fun o => by
      obtain ⟨u, a, -, b, -⟩ := i4_fin hW rc.1 v tW
      rw [show u = τ - algebraMap _ _ (X.ev W τ) from Subtype.ext a, n.2 _ o] at b
      omega⟩
    refine ⟨⟨W, m⟩, hW, fun f w => ?_⟩
    rcases eq_or_ne f 0 with rfl | f0
    · simp [(ev_eq_zero_iff_valuation_lt_one v (zero_mem _)).2]
    have ur := basePoints_aux hW hp rc m
    simp only [mem_formSubspaceOfDivisor_iff, or_iff_right (mul_ne_zero f0 ht), ordw_mul_eq_ord_add_ordw _ f0 ht, τ] at w ur ⊢
    have wP := w P
    rw [Finsupp.zero_apply] at wP
    rw [ev_eq_zero_iff_valuation_lt_one v ((i4_mem hW f).2 (by omega)), i4_lt hW, or_iff_right f0]
    refine ⟨fun o R => ?_, fun o => ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs with c
      · subst c
        omega
      · exact w R
    · have := o P
      rw [Finsupp.single_eq_same] at this
      omega
  intro P hP R hR le
  obtain ⟨V, v1, v2⟩ := up P hP
  obtain ⟨W, w1, w2⟩ := up R hR
  obtain ⟨s, s1, s2⟩ := nh V W fun G g e => by
    have := (k2 ⟨G, hL.ge g.1⟩).1 (by rw [one_mul]; exact g.2)
    exact (w2 _ this).2 (le ((v2 _ this).1 e))
  exact Subtype.ext (v1.symm.trans (((comap_eq_comap_iff_exists_smul_eq _ _).2 ⟨s, by rw [fx]; exact s1, s2⟩).symm.trans w1))
theorem exists_mul_mem_twisted_differentials [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (tg : A.IsProPGroupOfCurve₂) {M : ℕ} {ζ ξ : Q → ℂ_[p]} {η η' : Q → Qb p}
    (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ 0) (hM : ∀ u ∈ O.toSubgroup, ζ u ^ p ^ M = 1) (hη : ∀ u ∈ O, algebraMap _ ℂ_[p] (η u) = ζ u)
    (z' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ξ 0) (hM' : ∀ u ∈ O.toSubgroup, ξ u ^ p ^ M = 1) (hη' : ∀ u ∈ O, algebraMap _ ℂ_[p] (η' u) = ξ u)
    {Y Y' : X.Ω} (Y0 : Y ≠ 0) (Y0' : Y' ≠ 0) (hY : rzE A O η Y) (hY' : rzE A O η' Y') {h h' : L} {D D' : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L}
    (eh : Y ^ p ^ M = h) (d2 : ∀ P, (p ^ M : ℕ) * D P = -ord P h) (eh' : Y' ^ p ^ M = h') (d2' : ∀ P, (p ^ M : ℕ) * D' P = -ord P h') (g2 : 2 ≤ gen (Qb p) L)
    (R : ∃ f : A.P → ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ξ c' ∧ ∀ᶠ V in A.𝓩, A.bz ζ c V = f V * A.bz ξ c' V) :
    ∃ φ : L, φ ≠ 0 ∧ ∀ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D, φ * ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D' := by
  have mL : ∀ f, f ∈ L ↔ ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, s f = f := fun f => Set.ext_iff.1 hL f
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  obtain ⟨ht, k2⟩ := eigenvector_mul_regular_iff_mem_differentials hp nc hL Y0 eh d2 tL
  obtain ⟨-, k2'⟩ := eigenvector_mul_regular_iff_mem_differentials hp nc hL Y0' eh' d2' tL
  generalize dx (Qb p) L ⟨A.t, tL⟩ = d at *
  obtain ⟨-, a1, -⟩ := cocycle_forms_eq_eigenforms hp tg O z hM hη
  obtain ⟨-, -, a2⟩ := cocycle_forms_eq_eigenforms hp tg O z' hM' hη'
  obtain ⟨nb, nz⟩ := neBot_and_eventually_eval_ne_zero (A := A) hp
  obtain ⟨f, hf⟩ := R
  have st : ∀ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D, cwR A (Y * (ω / d : L)) ∧ ∃ b : A.P → ℂ_[p], (∀ᶠ V in A.𝓩, (X.ev V.1 (Y * (ω / d : L)) : ℂ_[p]) = f V * b V) ∧
      ∀ φ : ℂ_[p] →ₗ[Qb p] Qb p, ∃ u : L, cwR A (Y' * u) ∧ ∀ V, φ (b V) = X.ev V.1 (Y' * u) := fun ω m => by
    have r := (k2 (ω / d)).2 (by rwa [div_mul_cancel₀ _ ht])
    obtain ⟨c, c1, c2⟩ := a1 _ (fun s hs => by rw [map_mul, ← mul_assoc, hY s hs, (mL _).1 (SetLike.coe_mem _) s hs]) r
    obtain ⟨c', c3, c4⟩ := hf c c1
    refine ⟨r, A.bz ξ c', c4.mono fun V e => c2 V ▸ e, fun φ => ?_⟩
    obtain ⟨H, e, h2, h3⟩ := a2 c' c3 φ
    let u : L := ⟨H / Y', (mL _).2 fun s hs => by
      have n : X.c (η' (A.π s)) ≠ 0 := fun o => Y0' (by rw [← hY' s hs, o, zero_mul])
      rw [map_div₀, ← mul_div_mul_left _ _ n, e s hs, hY' s hs]⟩
    have eu : Y' * u = H := mul_div_cancel₀ _ Y0'
    exact ⟨u, eu ▸ h2, eu ▸ h3⟩
  obtain ⟨ω₀, m0, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D) fun e => by
    have r := riemann_roch₂ D
    rw [dm_WW_eq_finrank_WS, e, finrank_bot, (degree_eq_zero_and_character_trivial hL Y0 eh d2 hY).1] at r
    omega
  obtain ⟨r0, b0, e0, u0⟩ := st ω₀ m0
  have G0 : Y * (ω₀ / d : L) ≠ 0 := mul_ne_zero Y0 (by simpa using ⟨n0, ht⟩)
  obtain ⟨V0, v1, v2⟩ := (e0.and (nz _ G0)).exists
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff (Qb p) (b0 V0)).1 fun o => v2 (by
    rw [o, mul_zero, PadicComplex.coe_eq] at v1
    simpa using v1))
  obtain ⟨u, r1, e1⟩ := u0 φ
  have un : u ≠ 0 := by
    rintro rfl
    exact hφ (by simp [e1, (ev_eq_zero_iff_valuation_lt_one V0.2.1 (zero_mem _)).2])
  refine ⟨u * d / ω₀, div_ne_zero (mul_ne_zero un ht) n0, fun ω m => ?_⟩
  obtain ⟨r, b, e, u1⟩ := st ω m
  obtain ⟨u', r', e'⟩ := u1 φ
  have : Y * (ω / d : L) * (Y' * u) - Y * (ω₀ / d : L) * (Y' * u') = 0 := by
    by_contra n
    obtain ⟨V, ⟨x1, x2⟩, x3⟩ := ((e0.and e).and (nz _ n)).exists
    refine x3 ?_
    rw [place_ev_sub V.2.1 (mul_mem (r.1 V) (r1.1 V)) (mul_mem (r0.1 V) (r'.1 V)), place_ev_mul V.2.1 (r.1 V) (r1.1 V), place_ev_mul V.2.1 (r0.1 V) (r'.1 V), ← e1, ← e',
      ← smul_eq_mul, ← smul_eq_mul (X.ev _ _) (φ (b V)), ← map_smul, ← map_smul, ← map_sub, Algebra.smul_def, Algebra.smul_def, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, x1, x2,
      show f V * b V * b0 V - f V * b0 V * b V = 0 by ring, map_zero]
  have q : ω / d * u = ω₀ / d * u' := Subtype.ext (mul_left_cancel₀ (mul_ne_zero Y0 Y0') (by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
    linear_combination this))
  convert (k2' u').1 r' using 1
  field_simp at q ⊢
  linear_combination q
end
theorem twistedCanonical_holds : TwistedCanonicalSystemsSameRatios := by
  rintro p _ Y S O h x sy' ch X A tg nc rfl nh h6 ⟨ζ, z, z0⟩ ⟨ξ, z', z0'⟩ R ⟨⟨M1, m1⟩, u1, -, n1⟩ ⟨⟨M2, m2⟩, u2, -, n2⟩ hR r1 r2
  rw [hR] at r1 r2
  dsimp only at *
  have hp := Y.odd
  obtain ⟨L, hL, _, _, _, rfl⟩ := sy'.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc sy'.1 k.2
  have hM : ∀ u ∈ (⊤ : OpenSubgroup Y.Q).toSubgroup, ζ u ^ p ^ (M1 + M2) = 1 := fun u hu => by rw [pow_add, pow_mul, m1 u hu, one_pow]
  have hM' : ∀ u ∈ (⊤ : OpenSubgroup Y.Q).toSubgroup, ξ u ^ p ^ (M1 + M2) = 1 := fun u hu => by rw [add_comm, pow_add, pow_mul, m2 u hu, one_pow]
  generalize M1 + M2 = M at *
  have ij : Function.Injective (algebraMap (Qb p) ℂ_[p]) := RingHom.injective _
  have q0 := prime_pow_ne_zero₂ (p := p) M
  have := NeZero.mk q0
  have sj := (galoisActionAndLayers_holds p X hp _ A tg).1
  have st : ∀ ζ : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ 0 → (∀ u ∈ (⊤ : OpenSubgroup Y.Q).toSubgroup, ζ u ^ p ^ M = 1) → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ⁻¹ 0 ∧ ∃ (η : Y.Q → Qb p) (y : X.Ω) (h : L) (D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L),
      (∀ u, algebraMap _ ℂ_[p] (η u) = ζ u) ∧ y ≠ 0 ∧ rzE A ⊤ η y ∧ y ^ p ^ M = h ∧ ∀ P, (p ^ M : ℕ) * D P = -ord P h := fun ζ z hM => by
    refine ⟨⟨z.1.inv₀ fun u hu o => by simpa [o, zero_pow q0] using hM u hu, z.2.1, by simp [z.2.2.1], fun a ha b hb => ⟨by simp [(z.2.2.2 a ha b hb).1, mul_comm], by simp⟩⟩, ?_⟩
    have : ∀ u, ∃ c : Qb p, algebraMap _ ℂ_[p] c = ζ u := fun u => by
      obtain ⟨i, -, k⟩ := ((X.ep M).1.map_of_injective ij).eq_pow_of_pow_eq_one (hM u trivial)
      exact ⟨_ ^ i, (map_pow _ _ _).trans k⟩
    choose η hη using this
    obtain ⟨⟨y, y0, hy⟩, -⟩ := cocycle_forms_eq_eigenforms hp tg ⊤ z hM fun u _ => hη u
    obtain ⟨h, D, e⟩ := exists_divisor_of_eigenvector_pow hp nc (O := ⊤) hL y0 (M := M) (ij (by rw [hη, z.2.2.1, map_one])) (fun u hu => ij (by rw [map_pow, hη, hM u hu, map_one])) hy
    exact ⟨η, y, h, D, hη, y0, hy, e⟩
  obtain ⟨zi, η, y, a, D, hη, y0, hy, eh, d2⟩ := st ζ z hM
  obtain ⟨zi', η', y', a', D', hη', y0', hy', eh', d2'⟩ := st ξ z' hM'
  have iv : ∀ {η y}, rzE A ⊤ η y → rzE A ⊤ η⁻¹ y⁻¹ := fun e s hs => by rw [Pi.inv_apply, map_inv₀, map_inv₀, ← mul_inv, e s hs]
  have ie : ∀ {y : X.Ω} {a : L}, y ^ p ^ M = a → y⁻¹ ^ p ^ M = (a⁻¹ : L) := fun e => by rw [inv_pow, e]; rfl
  have id : ∀ {D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L} {a : L}, (∀ P, (p ^ M : ℕ) * D P = -ord P a) → ∀ P, (p ^ M : ℕ) * (-D) P = -ord P a⁻¹ := fun e P => by
    rw [Finsupp.neg_apply, ord_inv, mul_neg, e]
  have a0 : ∀ {y : X.Ω} {a : L}, y ≠ 0 → y ^ p ^ M = a → a ≠ 0 := fun y0 eh o => pow_ne_zero _ y0 (by rw [eh, o]; rfl)
  have l0 : ∀ {η : Y.Q → Qb p} {y : X.Ω} {a : L} {D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L}, y ≠ 0 → rzE A ⊤ η y → y ^ p ^ M = a → (∀ P, (p ^ M : ℕ) * D P = -ord P a) →
      0 < dm (Qb p) (LL D) → ∀ u, η u = 1 := fun y0 hy eh d2 o u => by
    obtain ⟨s, hs, rfl⟩ := sj u
    exact (degree_eq_zero_and_character_trivial (O := ⊤) hL y0 eh d2 hy).2 o s ⟨hs, trivial⟩
  obtain ⟨T, hT, nh'⟩ := place_eq_of_WS_single_le hp nc (O := ⊤) hL nh
  obtain ⟨φ, φ0, hφ⟩ := exists_mul_mem_twisted_differentials hp nc (O := ⊤) hL tg z hM (fun u _ => hη u) z' hM' (fun u _ => hη' u) y0 y0' hy hy' eh d2 eh' d2' (by omega) r1
  obtain ⟨ψ, ψ0, hψ⟩ := exists_mul_mem_twisted_differentials hp nc (O := ⊤) hL tg zi (fun u hu => by simp [hM u hu]) (fun u _ => by simp [hη]) zi' (fun u hu => by simp [hM' u hu]) (fun u _ => by simp [hη'])
    (inv_ne_zero y0) (inv_ne_zero y0') (iv hy) (iv hy') (ie eh) (id d2) (ie eh') (id d2') (by omega) r2
  have o := finrank_riemannRoch_sub_pos_of_twisted_canonical hT nh' (degree_eq_zero_and_character_trivial (O := ⊤) hL y0 eh d2 hy).1 (degree_eq_zero_and_character_trivial (O := ⊤) hL y0' eh' d2' hy').1
    (Nat.eq_zero_of_not_pos fun o => n1 (by rw [← hη, l0 y0 hy eh d2 o, map_one]))
    (Nat.eq_zero_of_not_pos fun o => n1 (by rw [← hη, inv_eq_one.1 (l0 (inv_ne_zero y0) (iv hy) (ie eh) (id d2) o u1), map_one]))
    (Nat.eq_zero_of_not_pos fun o => n2 (by rw [← hη', l0 y0' hy' eh' d2' o, map_one])) φ0 ψ0 hφ hψ
  have e := l0 (η := η / η') (a := a / a') (div_ne_zero y0 y0') (fun s hs => by rw [Pi.div_apply, map_div₀, map_div₀, div_mul_div_comm, hy s hs, hy' s hs])
    (by rw [div_pow, eh, eh']; rfl) (fun P => by rw [Finsupp.sub_apply, ord_div _ (a0 y0 eh) (a0 y0' eh'), mul_sub, d2, d2']; ring) o
  exact Subtype.ext (funext fun u => show ζ u = ξ u by rw [← hη, ← hη', eq_of_div_eq_one (e u)])
end ProPGrothendieck.HyperbolicCurves
