import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.BranchCycle
open AbsoluteGrothendieck.CurveSurfaceGroup Multiplicative
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (IsUnif exists_isUnif_thm)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord ord_unif)
open scoped Pointwise

variable (ℓ : ℕ) [Fact ℓ.Prime]

section cyclotomic
variable {Ω Ω' : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']

theorem toZModPow_cyclotomicCharacter {s : Ω ≃+* Ω} {ζ : Ω} {m a : ℕ}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ m)) (hs : s ζ = ζ ^ a) :
    (cyclotomicCharacter Ω ℓ s).val.toZModPow m = a := by
  have h := (cyclotomicCharacter.spec ℓ s ζ hζ.pow_eq_one).symm.trans hs
  rwa [(hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h

theorem cyclotomicCharacter_extension (θ : Ω →+* Ω') {σ : Ω ≃+* Ω} {s : Ω' ≃+* Ω'}
    (h : ∀ y, θ (σ y) = s (θ y)) : cyclotomicCharacter Ω' ℓ s = cyclotomicCharacter Ω ℓ σ := by
  have : CharZero Ω' := charZero_of_injective_ringHom θ.injective
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ m)
  refine (toZModPow_cyclotomicCharacter ℓ (hζ.map_of_injective θ.injective) ?_).trans
    (ZMod.natCast_zmod_val _)
  rw [← h, cyclotomicCharacter.spec ℓ σ ζ hζ.pow_eq_one, map_pow]

theorem exists_exponent (s : Ω ≃+* Ω) {N m : ℕ} (hN : 0 < N) (hm : ℓ ^ m ∣ N) :
    ∃ a : ℕ, (∀ ζ, ζ ^ N = 1 → s ζ = ζ ^ a) ∧ (cyclotomicCharacter Ω ℓ s).val.toZModPow m = a := by
  have := NeZero.of_pos hN
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω N
  obtain ⟨a, -, ha⟩ := hξ.eq_pow_of_pow_eq_one (hξ.map_of_injective s.injective).pow_eq_one
  have h (ζ) (hζ : ζ ^ N = 1) : s ζ = ζ ^ a := by
    obtain ⟨i, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one hζ
    rw [map_pow, ← ha, pow_right_comm]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ m)
  exact ⟨a, h, toZModPow_cyclotomicCharacter ℓ hζ (h ζ ((hζ.pow_eq_one_iff_dvd N).2 hm))⟩

end cyclotomic

section closed
variable {k M Ω : Type} [Field k] [Field M] [Algebra k M] {P Q : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k M}
  {b : M ≃+* M} {u g : M}

theorem isUnif_map (hb : ∀ z, b z ∈ Q.1 ↔ z ∈ P.1) (hu : IsUnif P u) : IsUnif Q (b u) := by
  have e : P.1.valuation.IsEquiv (Q.1.valuation.comap b.toRingHom) :=
    Valuation.isEquiv_of_val_le_one fun z => by simp [ValuationSubring.valuation_le_one_iff, hb]
  exact ⟨(map_ne_zero b).2 hu.1, e.lt_one_iff_lt_one.1 hu.2.1, b.surjective.forall.2 fun z hz =>
    e.le_iff_le.1 (hu.2.2 z (e.lt_one_iff_lt_one.2 hz))⟩

variable [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
  [IsScalarTower k (RatFunc k) M] [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω]
  [IsGalois M Ω] {O O' : ValuationSubring Ω} {δ δ' : Ω ≃ₐ[M] Ω} {s : Ω ≃+* Ω} {N a : ℕ} {r y ζ : Ω}

theorem apply_root (hδ : Ine P O δ) (hN : 0 < N) (hu : IsUnif P u) (hr : r ^ N = algebraMap M Ω u)
    (hζ : δ r = ζ * r) (hg : g ≠ 0) (hy : y ^ N = algebraMap M Ω g) : δ y = ζ ^ ord P g * y := by
  obtain ⟨w, hw, ⟨v, hv⟩, rfl⟩ := exists_root_eq_uniformiserRoot_pow_mul_unit hδ.1 hu hN hr hg hy
  rw [map_mul, map_zpow₀, hζ, stabiliser_fixes_root_of_unit hδ.1 hN hw hδ.2 (by rw [hv, δ.commutes]), mul_zpow, mul_assoc]

variable (hb : ∀ z, algebraMap M Ω (b z) = s (algebraMap M Ω z))
include hb

theorem conj_apply_root (hs : ∀ z, s z ∈ O' ↔ z ∈ O) (hQ : O'.comap (algebraMap M Ω) = Q.1)
    (hδ : Ine P O δ) (hδ' : ∀ z, δ' (s z) = s (δ z)) (hN : 0 < N) (hu : IsUnif P u)
    (hr : r ^ N = algebraMap M Ω u) (hζ : δ r = ζ * r) (hg : g ≠ 0)
    (hy : y ^ N = algebraMap M Ω g) : δ' y = s ζ ^ ord Q g * y := by
  refine apply_root (r := s r) (u := b u) ⟨hQ, s.surjective.forall.2 fun z => ?_⟩ hN
    (isUnif_map (fun z => ?_) hu) (by rw [hb, ← hr, map_pow]) (by rw [hδ', hζ, map_mul]) hg hy
  · rw [hδ', hs, hs, hδ.2 z]
  · rw [← hQ, ← hδ.1, ValuationSubring.mem_comap, hb, hs, ValuationSubring.mem_comap]

variable [IsAlgClosed Ω]

theorem map_conj_eq_pow (hs : ∀ z, s z ∈ O ↔ z ∈ O) (hδ : Ine P O δ)
    (hδ' : ∀ z, δ' (s z) = s (δ z)) {G : Type} [Group G] (φ : (Ω ≃ₐ[M] Ω) →* G)
    (hφ : IsLocallyConstant φ) (hN : 0 < N) (hG : Nat.card G ∣ N)
    (ha : ∀ ζ, ζ ^ N = 1 → s ζ = ζ ^ a) : φ δ' = φ δ ^ a := by
  obtain ⟨u, hu⟩ := exists_isUnif_thm P
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω u) hN
  obtain ⟨ν, ζ, -, hζ, -, hν⟩ := stabiliser_cyclic_mod_open_subgroup hδ.1 hu φ.ker (hφ.isOpen_fiber 1) hN hr
  obtain ⟨i, hi, hir⟩ := hν δ hδ.2
  obtain ⟨j, hj, hjr⟩ := hν δ' (s.surjective.forall.2 fun z => by rw [hδ', hs, hs, hδ.2 z])
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_pow] at hi hj
  have h := conj_apply_root hb hs hδ.1 hδ hδ' hN hu hr hir hu.1 hr
  rw [hjr, ord_unif P hu, zpow_one, mul_left_inj' (ne_zero_pow hN.ne' (by simpa [hr] using hu.1)),
    ha _ (by rw [← map_pow, pow_right_comm, hζ.pow_eq_one, one_pow, map_one]), ← map_pow, ← pow_mul,
    (algebraMap k Ω).injective.eq_iff, (hζ.isOfFinOrder hN.ne').pow_eq_pow_iff_modEq,
    ← hζ.eq_orderOf] at h
  rw [hi, hj, ← pow_mul, pow_eq_pow_iff_modEq]
  exact h.of_dvd ((orderOf_dvd_natCard _).trans hG)

theorem exists_kummerCharacter (hs : ∀ z, s z ∈ O' ↔ z ∈ O) (hP : O.comap (algebraMap M Ω) = P.1)
    (hQ : O'.comap (algebraMap M Ω) = Q.1) (hPQ : P ≠ Q) {m : ℕ}
    (ha : ∀ ζ, ζ ^ ℓ ^ m = 1 → s ζ = ζ ^ a) :
    ∃ χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod (ℓ ^ m)), IsLocallyConstant χ ∧
      (∀ R W δ, Ine R W δ → χ δ ≠ 1 → P = R ∨ Q = R) ∧ ∃ δ, Ine P O δ ∧ χ δ = ofAdd 1 ∧
        ∀ δ' : Ω ≃ₐ[M] Ω, (∀ z, δ' (s z) = s (δ z)) → χ δ' = ofAdd (-(a : ZMod (ℓ ^ m))) := by
  have hN := NeZero.pos (ℓ ^ m)
  obtain ⟨g, hg, hD⟩ := tateAlgebraLinearDivision_holds ℓ k M m (.single P 1 - .single Q 1)
    (by simp [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_sub, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_single])
  have order (R) := ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (ℓ ^ m)).2 (hD R)).symm
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω g) hN
  obtain ⟨u, hu⟩ := exists_isUnif_thm P
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω u) hN
  obtain ⟨ν, ζ, hν, hζ, hνr, -⟩ := stabiliser_cyclic_mod_open_subgroup hP hu ⊤ isOpen_univ hN hr
  obtain ⟨χ, hχ, value⟩ := exists_kummer_character₂ (M := M) (s := y) hN hζ
    (ne_zero_pow hN.ne' (by simpa [hy] using hg)) fun δ => by rw [hy, δ.commutes]
  refine ⟨χ, hχ, fun R W δ hδ h => ?_, ν, ⟨hP, hν⟩, ?_, fun δ' hδ' => ?_⟩
  · contrapose! h
    simpa using value δ 0
      (by simpa using inertia_fixes_root_of_dvd_ord hδ.1 hδ.2 hN hg (by simpa [h.1, h.2] using hD R) hy)
  · simp [value ν _ (apply_root ⟨hP, hν⟩ hN hu hr hνr hg hy), order, hPQ]
  · have h := conj_apply_root hb hs hQ ⟨hP, hν⟩ hδ' hN hu hr hνr hg hy
    rw [ha _ (by rw [← map_pow, hζ.pow_eq_one, map_one]), ← zpow_natCast, ← zpow_mul] at h
    simp [value δ' _ h, order, hPQ]

end closed

variable {k : Type} [Field k] [CharZero k] (C : FieldCurve k) {V : ValuationSubring C.Ω}

theorem exists_geometricField : ∃ (κ M : Type) (_ : Field κ) (_ : CharZero κ) (_ : IsAlgClosed κ)
    (_ : Field M) (_ : Algebra κ M) (_ : Algebra (RatFunc κ) M) (_ : FiniteDimensional (RatFunc κ) M)
    (_ : IsScalarTower κ (RatFunc κ) M) (_ : Algebra M C.Ω) (_ : Algebra κ C.Ω)
    (_ : IsScalarTower κ M C.Ω) (_ : IsGalois M C.Ω) (ψ : (C.Ω ≃ₐ[M] C.Ω) ≃ₜ* C.geometric),
    (∀ δ z, (ψ δ).1 z = δ z) ∧
    (∀ s : C.Ω ≃ₐ[C.F] C.Ω, ∃ b : M ≃+* M, ∀ z, algebraMap M C.Ω (b z) = s (algebraMap M C.Ω z)) ∧
    ∀ V ∈ C.places, ∃ P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M, V.comap (algebraMap M C.Ω) = P.1 ∧
      ∀ δ, (ψ δ).1 ∈ C.inertia V ↔ Ine P V δ := by
  have : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
  obtain ⟨⟨-, _, finite, tower, -⟩, algebraic, fixed, inertia, ψ, -, hψ, hψ', hψz, -⟩ :=
    ProPGrothendieck.geometricGroup_comparison 2 k C.Ω C.F C.cusps ⟨C.fg, C.trdeg, C.constants, C.algebraic, C.finite⟩
  have galois {M : Type} [Field M] [CharZero M] [Algebra M C.Ω] (h : Algebra.IsAlgebraic M C.Ω) :
      IsGalois M C.Ω :=
    have : IsAlgClosure M C.Ω := ⟨inferInstance, h⟩
    {}
  have keeps (s : C.Ω ≃ₐ[C.F] C.Ω) {z} (hz : z ∈ ProPGrothendieck.CurvesBelowTowersStatements.GeometricFunctionField C.F) : s z ∈ ProPGrothendieck.CurvesBelowTowersStatements.GeometricFunctionField C.F :=
    (fixed _).2 fun t => s.symm_apply_eq.1 ((fixed z).1 hz ⟨_, C.normal_geometric.conj_mem' _ t.2 s⟩)
  refine ⟨algebraicClosure k C.Ω, ProPGrothendieck.CurvesBelowTowersStatements.GeometricFunctionField C.F, _, inferInstance, ‹_›, _, _, _, finite, tower, _,
    inferInstance, inferInstance, galois algebraic, ⟨ψ, hψ, hψ'⟩, hψz, fun s => ?_, fun V hV => ?_⟩
  · exact ⟨s.toRingEquiv.restrict _ _ fun z => ⟨keeps s, fun h => by simpa using keeps s.symm h⟩,
      fun _ => rfl⟩
  · obtain ⟨P, hP⟩ := (C.mem_places_iff_exists_geometric V).1 hV
    exact ⟨P, hP, fun δ => (inertia V hV (ψ δ)).symm.trans (by simp only [Ine, hP, hψz, true_and])⟩

theorem conj_mem_closure (hV : V ∈ C.places) {s t : C.Ω ≃ₐ[C.F] C.Ω} (hs : s • V = V)
    (ht : t ∈ C.inertia V) : (s * t * s⁻¹, (cyclotomicCharacter C.Ω ℓ s.toRingEquiv).val) ∈
      closure (Set.range fun n : ℤ => (t ^ n, (n : ℤ_[ℓ]))) := by
  have : CharZero C.Ω := charZero_of_injective_algebraMap (algebraMap k _).injective
  rw [mem_closure_iff_nhds_basis ((nhds_basis_opens _).prod_nhds Metric.nhds_basis_ball)]
  rintro ⟨U, η⟩ ⟨hU, hη⟩
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt ℓ hη
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.2.preimage (f := (s * t * s⁻¹ * ·)) (by fun_prop)) (by simpa using hU.1)
  have hN : 0 < Nat.card (_ ⧸ H.toSubgroup) * ℓ ^ m := mul_pos Nat.card_pos (NeZero.pos _)
  obtain ⟨a, ha, ham⟩ := exists_exponent ℓ s.toRingEquiv hN (dvd_mul_left _ _)
  refine ⟨_, ⟨a, rfl⟩, ?_, lt_of_le_of_lt ?_ hm⟩
  · obtain ⟨κ, M, _, _, _, _, _, _, _, _, _, _, _, _, ψ, hψ, restrict, point⟩ := exists_geometricField C
    obtain ⟨b, hb⟩ := restrict s
    obtain ⟨P, -, hP⟩ := point V hV
    lift t to C.geometric using C.inertia_subset_geometric hV ht
    have h := map_conj_eq_pow (s := s.toRingEquiv) (δ' := ψ.symm (MulAut.conjNormal s t)) hb
      (fun z => by
        rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := s) (x := z), hs]
        rfl)
      ((hP (ψ.symm t)).1 (by simpa using ht)) (by simp [← hψ])
      ((QuotientGroup.mk' H.toSubgroup).comp (C.geometric.subtype.comp (.mk' ψ (map_mul ψ))))
      ((IsLocallyConstant.iff_continuous _).2
        (QuotientGroup.continuous_mk.comp ψ.continuous.subtype_val)) hN (dvd_mul_right _ _) ha
    have h := hH ((QuotientGroup.eq (a := s * t * s⁻¹) (b := t.1 ^ a)).1 (by simpa using h))
    rwa [Set.mem_preimage, mul_inv_cancel_left, ← zpow_natCast] at h
  · rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, ham]
    simp

theorem exists_character (hV : V ∈ C.places) {s : C.Ω ≃ₐ[C.F] C.Ω}
    (hs : ∀ d : C.geometric, d.1 • s • V ≠ V) (m : ℕ) :
    ∃ χ : C.geometric →* Multiplicative (ZMod (ℓ ^ m)), IsLocallyConstant χ ∧
      (∀ W ∈ C.places, ∀ t : C.geometric, t.1 ∈ C.inertia W → χ t ≠ 1 →
        ∃ d : C.geometric, d.1 • V = W ∨ d.1 • s • V = W) ∧
      ∃ t : C.geometric, t.1 ∈ C.inertia V ∧ χ t = ofAdd 1 ∧ χ (MulAut.conjNormal s t) =
        ofAdd (-(cyclotomicCharacter C.Ω ℓ s.toRingEquiv).val.toZModPow m) := by
  have : CharZero C.Ω := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨κ, M, _, _, _, _, _, _, _, _, _, _, _, _, ψ, hψ, restrict, point⟩ := exists_geometricField C
  have conjugate {W W' : ValuationSubring C.Ω} {v} (h : W.comap (algebraMap M _) = v)
      (h' : W'.comap (algebraMap M _) = v) : ∃ d : C.geometric, d.1 • W = W' := by
    obtain ⟨δ, rfl⟩ := Layers.Places.exists_smul_eq_of_comap_eq h h'
    exact ⟨ψ δ, SetLike.coe_injective (Set.image_congr' (hψ δ))⟩
  obtain ⟨b, hb⟩ := restrict s
  obtain ⟨P, hP, inertia⟩ := point V hV
  obtain ⟨Q, hQ, -⟩ := point _ (C.smul_mem_places hV s)
  obtain ⟨a, ha, ham⟩ := exists_exponent ℓ s.toRingEquiv (NeZero.pos (ℓ ^ m)) dvd_rfl
  obtain ⟨χ, hχ, ramified, δ, hδ, h₁, h₂⟩ := exists_kummerCharacter ℓ (s := s.toRingEquiv) hb
    (fun _ => ValuationSubring.smul_mem_pointwise_smul_iff (g := s)) hP hQ
    (fun h => (conjugate hQ (h ▸ hP)).elim hs) ha
  refine ⟨χ.comp (ψ.symm : C.geometric →* _), hχ.comp_continuous ψ.symm.continuous,
    fun W hW t ht h => ?_, ψ δ, (inertia δ).2 hδ, by simpa using h₁, ham ▸ h₂ _ (by simp [← hψ])⟩
  obtain ⟨R, hR, inertia⟩ := point W hW
  obtain rfl | rfl := ramified R W (ψ.symm t) ((inertia _).1 (by simpa using ht)) h
  exacts [(conjugate hP hR).imp fun _ => .inl, (conjugate hQ hR).imp fun _ => .inr]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.BranchCycle
