import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.X Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Filter Topology Module
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)
open IsLocalRing in
theorem p2_l {k : Type} [Field k] [CharZero k] (hk : ∀ c : k, IsAlgebraic ℤ c) {A : ValuationSubring k} (v : A ≠ ⊤) : ∃ l : ℕ, l.Prime ∧ A.valuation l < 1 ∧ ∀ a : ℚ, (a : k) ∈ A → ∃ m : ℕ, A.valuation (a - m) < 1 := by
  obtain ⟨l, _⟩ := CharP.exists (ResidueField A)
  have z (y : A) : residue A y = 0 ↔ A.valuation y < 1 := by rw [residue_eq_zero_iff, A.valuation_lt_one_iff]
  have hl : l.Prime := (CharP.char_is_prime_or_zero (ResidueField A) l).resolve_right fun o => v (top_unique fun y _ => by
    obtain ⟨N, n, i⟩ := (hk y).exists_integral_multiple
    obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := A))
    have u := (A.valuation_le_one N).eq_of_not_lt (mt (z N).2 (by rw [map_intCast, CharP.intCast_eq_zero_iff _ l, o]; simpa))
    have := A.valuation_le_one w
    rwa [show w.1 = (N : A) * y from e.trans (zsmul_eq_mul ..), map_mul, u, one_mul, A.valuation_le_one_iff] at this)
  have := Fact.mk hl
  refine ⟨l, hl, (z l).1 (by simp), fun a m => ⟨((a.num : ZMod l) / a.den).val, (z (⟨a, m⟩ - Nat.cast _)).1 ?_⟩⟩
  have e : residue A ⟨a, m⟩ * a.den = a.num := by rw [← map_natCast (residue A), ← map_intCast (residue A), ← map_mul]; exact congrArg _ (Subtype.ext (show (a : k) * a.den = a.num by exact_mod_cast a.mul_den_eq_num))
  have d : (a.den : ResidueField A) ≠ 0 := fun o => hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes a.reduced (Int.natCast_dvd.1 ((CharP.intCast_eq_zero_iff (ResidueField A) l _).1 (by rw [← e, o, mul_zero]))) ((CharP.cast_eq_zero_iff _ l _).1 o))
  rw [map_sub, map_natCast, ← map_natCast (ZMod.castHom (dvd_refl l) (ResidueField A)), ZMod.natCast_zmod_val, map_div₀, map_intCast, map_natCast, ← e, mul_div_cancel_right₀ _ d, sub_self]
set_option maxHeartbeats 800000 in
theorem p2_1 (wk : MarkedExtensions₂.WK) : ForallPadicRepresentations fun p _ _ κ Γ _ _ _ _ _ _ _ _ π ρ => ∀ T : Finset (RingAut κ), ∀ U ∈ 𝓝 (1 : Γ), ∃ c : Finset κ, ∀ A ≠ (⊤ : ValuationSubring κ), ↑c ⊆ (A : Set κ) → ∃ g : RingAut κ, ∃ q > (1 : ℕ), (∀ y ∈ A, A.valuation (g y - y ^ q) < 1) ∧
    (cyclotomicCharacter κ p g : ℤ_[p]) = q ∧ ∀ τ ∈ T, ∃ e ∈ U, (π e).toRingEquiv = τ * g * τ⁻¹ ∧ ∀ α : PadicAlgCl p, (ρ e).HasEigenvalue α → ∀ ι : PadicAlgCl p →+* ℂ, ‖ι α‖ ^ 2 * q ≤ 1 := by
  classical
  intro p hp K Ω Ω' Γ _ _ _ _ _ _ _ _ _ _ _ r C π σ a ρ cπ oπ h sy T U u
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have j := (algebraMap Ω Ω').injective
  have : CharZero Ω' := charZero_of_injective_algebraMap j
  have hk := isAlgebraic_int_of_algebraic_closure K (Ω := Ω)
  obtain ⟨Z, nb⟩ := exists_compatible_conjugation_action cπ oπ h sy u
  choose θ th using fun τ => (AbsoluteGenusZero.ex_holds Ω Ω' τ).1
  have ti : ∀ τ c, (θ τ).symm (algebraMap Ω Ω' c) = algebraMap Ω Ω' (τ.symm c) := fun τ c => (θ τ).symm_apply_eq.2 (by rw [th, τ.apply_symm_apply])
  choose A hA using fun i => (h i).1.1
  choose g x f f1 f2 using fun i => exists_unramified_basis_of_Hc p hk (h i).1
  have al := fun i => (h i).1.2.2.2.1
  have d : Algebra.trdeg Ω Ω' = 1 := (hs_tr (C 0)).symm.trans (h 0).1.2.1
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (d.trans_ne one_ne_zero)).1
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self Ω t) ht).2
  obtain ⟨S, tS, mS⟩ : ∃ S : Finset Ω', t ∈ S ∧ ∀ τ ∈ T, ∀ y, (y ∈ Z ∨ ∃ i, y ∈ A i) → (θ τ).symm y ∈ S := ⟨insert t (Finset.image₂ (fun τ => (θ τ).symm) T (Z ∪ Finset.univ.biUnion A)), by simp,
    fun τ m y o => Finset.mem_insert_of_mem (Finset.mem_image₂_of_mem m (by simpa using o))⟩
  obtain ⟨td, _⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (subset_adjoin Ω (S : Set Ω') tS) ht
  have : ∀ (τ : T) i, ∃ c : (Ω' ≃ₐ[adjoin Ω (S : Set Ω')] Ω') →ₜ* Ω' ≃ₐ[C i] Ω', ∀ s y, c s (θ τ y) = θ τ (s y) := fun τ i =>
    let c : (Ω' ≃ₐ[adjoin Ω (S : Set Ω')] Ω') →* Ω' ≃ₐ[C i] Ω' := .mk' (fun s => .ofRingEquiv (f := ((θ τ).symm.trans s.toRingEquiv).trans (θ τ)) fun y => (θ τ).eq_symm_apply.1 (s.commutes ⟨_, (adjoin_le_iff
      (T := ((adjoin Ω (S : Set Ω')).toSubfield.comap (θ τ).symm.toRingHom).toIntermediateField fun c => show (θ τ).symm _ ∈ adjoin Ω (S : Set Ω') from ti τ c ▸ IntermediateField.algebraMap_mem ..)).2
        (fun y m => subset_adjoin Ω (S : Set Ω') (mS τ τ.2 y (.inr ⟨i, m⟩))) ((hA i).ge y.2)⟩)) fun a _ => AlgEquiv.ext fun y => congrArg (θ τ ∘ a) ((θ τ).symm_apply_apply _).symm
    ⟨⟨c, MarkedExtensions₂.B.kf_cont c fun y => by convert stabilizer_isOpen_of_isIntegral (K := adjoin Ω (S : Set Ω')) ((θ τ).symm y) using 1; exact Set.ext fun _ => (θ τ).eq_symm_apply.symm⟩, fun s y => congrArg (θ τ ∘ s) ((θ τ).symm_apply_apply y)⟩
  choose c hc using this
  obtain ⟨_, zp, -⟩ := padicPowersInProPGroups_holds p
  let I := Σ (_ : T) (i : Fin (r + 1)), Fin (g i) ⊕ Fin (g i)
  have : Pf (I → Multiplicative ℤ_[p]) := {}
  let R : (Ω' ≃ₐ[adjoin Ω (S : Set Ω')] Ω') →ₜ* I → Multiplicative ℤ_[p] := ⟨.mk' (fun s i => f _ i.2.2 (c i.1 _ s)) fun _ _ => funext fun _ => by simp, continuous_pi fun i => (f ..).continuous.comp (c ..).continuous⟩
  have : IsAlgClosure (adjoin Ω (S : Set Ω')) Ω' := ⟨inferInstance, inferInstance⟩
  have : Algebra.IsAlgebraic ℚ Ω := ⟨fun c => (hk c).extendScalars (RingHom.injective_int _)⟩
  obtain ⟨c₀, H⟩ := p2_rc wk Ω Ω' _ _ S R ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Ω).trans (by simpa using Cardinal.aleph0_le_continuum)) rfl (fun m o s k => funext fun ⟨τ, i, l⟩ => by
    obtain ⟨W, b, v1, v2, v3⟩ := IR.SingleIrreducibleLayer.exists_place_inertia_of_point_inertia S tS ht m o s k
    have lt : ∀ y, W.valuation y < 1 → θ τ y = 0 ∨ (θ τ y)⁻¹ ∉ W.comap (θ τ).symm.toRingHom := fun y o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 o).imp (by simp [·]) (by simpa using ·)
    exact f1 i l (W.comap (θ τ).symm.toRingHom) _ ⟨fun e => ht (sub_eq_zero.1 ((map_eq_zero _).1 ((lt _ v2).resolve_right fun n => n (e.ge trivial))) ▸ isAlgebraic_algebraMap b), fun y o => (exists_algebraMap_eq_of_isAlgebraic₅ o).elim fun z e => e ▸ show (θ τ).symm _ ∈ W from ti τ z ▸ v1 _⟩
      ((θ τ).surjective.forall.2 fun y m => (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (by rw [hc, ← map_sub]; exact lt _ (v3 y (by simpa using m))))) p ∅ S td
    (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨algebraicIndependent_empty, .extendScalars (algebraMap ℚ _).injective⟩) ((finite_quotients_auxiliary_lemma_holds p _ (Pp_of_pow_prime_pow_mem_nhds fun y O o => Eventually.exists (f := atTop) (Tendsto.eventually_mem (tendsto_pi_nhds.2 fun i =>
      show Tendsto (fun n : ℕ => HSMul.hSMul (p ^ n) (y i).toAdd) atTop (𝓝 (0 : ℤ_[p])) by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt))).mul_const (y i).toAdd) o)) _).2 (isCompact_range R.continuous).isClosed).2
  refine ⟨c₀, fun V v cV => ?_⟩
  obtain ⟨l₀, l1, l2, l3⟩ := p2_l hk v
  obtain ⟨s, q, s1, ⟨q1, s5, s2⟩, s3⟩ := H l₀ V l1 cV l2 (by rw [adjoin_empty]; rintro _ ⟨a, rfl⟩; exact l3 a)
  choose γ e using fun s : Ω' ≃+* Ω' => exists_algebraMap_eq_ringHom_algebraMap hk (s : Ω' →+* Ω')
  replace e : ∀ s c, algebraMap Ω Ω' (γ s c) = s (algebraMap Ω Ω' c) := e
  let G : RingAut Ω := ⟨⟨γ s, γ s.symm, fun _ => j (by simp [e]), fun _ => j (by simp [e])⟩, fun _ _ => j (by simp [e]), fun _ _ => j (by simp [e])⟩
  have n : (cyclotomicCharacter Ω p G : ℤ_[p]) = q := PadicInt.ext_of_toZModPow.1 fun m => by
      obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ m)
      rw [map_natCast]
      exact ZMod.val_injective _ (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((cyclotomicCharacter.spec p G _ z.1).symm.trans ((j ((e s ζ).trans (s2 m ζ z.1))).trans (by rw [ZMod.val_natCast, ← pow_eq_pow_mod _ z.1]))))
  refine ⟨G, q, q1, fun y m => s5 y m _ (e s y), n, fun τ m => ?_⟩
  obtain ⟨b, b1, b2, b3⟩ := nb (((θ τ).symm.trans s).trans (θ τ)) fun y o => (θ τ).eq_symm_apply.1 (s1 _ (mS τ m y (.inl o)))
  refine ⟨b, b1, RingEquiv.ext fun y => j ((b2 y).symm.trans ((congrArg (θ τ ∘ s) (ti τ y)).trans ((congrArg (θ τ) (e s _).symm).trans (th ..)))), fun α o ι => ?_⟩
  obtain ⟨v, o⟩ := o.exists_hasEigenvector
  obtain ⟨i, w⟩ := Function.ne_iff.1 o.2
  obtain ⟨y, w⟩ := Function.ne_iff.1 (mt Subtype.ext w)
  have l := mem_hasTopPowerWeightCofinally_of_mem_span (v i).2
  have : IsAlgClosure (C i) Ω' := ⟨inferInstance, al i⟩
  let O := fixingSubgroup (Ω' ≃ₐ[C i] Ω') (S.image (θ τ) : Set Ω')
  have := O.quotient_finite_of_isOpen (by convert (S.image (θ τ)).finite_toSet.isOpen_biInter fun z _ => stabilizer_isOpen_of_isIntegral (K := C i) z using 1; exact Set.ext fun _ => (_root_.mem_fixingSubgroup_iff _).trans ⟨fun h => Set.mem_iInter₂.2 h, fun h => Set.mem_iInter₂.1 h⟩)
  obtain ⟨N, N0, -, z⟩ := Subgroup.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y.1
  let y' : Ω' ≃ₐ[adjoin Ω (S : Set Ω')] Ω' := .ofRingEquiv (f := ((θ τ).trans (y ^ N).1.toRingEquiv).trans (θ τ).symm) fun a => (θ τ).symm_apply_eq.2 ((adjoin_le_iff (T := (RingHom.eqLocusField ((θ τ).trans (y ^ N).1.toRingEquiv).toRingHom
    (θ τ).toRingHom).toIntermediateField fun c => show (y ^ N).1 (θ τ _) = θ τ _ from th τ c ▸ (y ^ N).1.commutes (algebraMap Ω (C i) _))).2 (fun a k => z ⟨_, Finset.mem_image_of_mem _ k⟩) a.2)
  obtain ⟨ψ, k⟩ := Module.Projective.exists_dual_ne_zero (PadicAlgCl p) (show (v i).1 (y ^ N) ≠ 0 from (map_pow (MonoidHom.mk' (fun u => ofAdd ((v i).1 u)) l.2.1) y N).trans_ne (mt (pow_eq_one_iff_left N0.ne').1 w))
  obtain ⟨L, E⟩ : ∃ L : (I → Multiplicative ℤ_[p]) →ₜ* Multiplicative (PadicAlgCl p), ∀ b, (L b).toAdd = ∑ n, algebraMap ℚ_[p] _ (b ⟨⟨τ, m⟩, i, n⟩).toAdd * ψ ((v i).1 (x i n)) :=
    ⟨⟨.mk' (fun b => ofAdd (∑ n, algebraMap ℚ_[p] _ (b ⟨⟨τ, m⟩, i, n⟩).toAdd * ψ ((v i).1 (x i n)))) fun _ _ => by simp [add_mul, Finset.sum_add_distrib], continuous_ofAdd.comp (continuous_finsetSum _ fun n _ =>
      ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp (continuous_subtype_val.comp (continuous_toAdd.comp (continuous_apply (⟨⟨τ, m⟩, i, n⟩ : I))))).mul continuous_const)⟩, fun _ => rfl⟩
  replace E : ∀ u, (L (R u)).toAdd = ψ ((v i).1 ⟨c ⟨τ, m⟩ i u, algEquiv_mem_geometric_group _⟩) := fun u => by
    rw [E, f2 i _ l ⟨_, _⟩, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm]; rfl
  refine s3 (L, α) (fun u u' k => show (L (R u)).toAdd = α * (L (R u')).toAdd from ?_) (R y') ⟨y', rfl⟩ (fun e => k ?_) ι
  · rw [E, E, ← b3 i v ⟨c ⟨τ, m⟩ i u, algEquiv_mem_geometric_group _⟩ ⟨c ⟨τ, m⟩ i u', algEquiv_mem_geometric_group _⟩ ((θ τ).surjective.forall.2 fun a => by simp [hc ⟨τ, m⟩, k]), o.apply_eq_smul, ← smul_eq_mul, ← map_smul, Algebra.smul_def α]; rfl
  rw [show y ^ N = ⟨c ⟨τ, m⟩ i y', algEquiv_mem_geometric_group _⟩ from Subtype.ext (AlgEquiv.ext ((θ τ).surjective.forall.2 fun a => ((hc ⟨τ, m⟩ i y' a).trans ((θ τ).apply_symm_apply _)).symm)), ← E]
  exact congrArg toAdd e
theorem p2_n {p q : ℕ} [Fact p.Prime] (R : ℂ_[p] → Prop) (q1 : 1 < q) {ι : PadicAlgCl p →+* ℂ} (b : ∀ α : PadicAlgCl p, R α → ‖ι α‖ ^ 2 * q ≤ 1) {β : PadicAlgCl p} (a0 : (β : ℂ_[p]) ≠ 0) (o' : R (q * β)⁻¹) : 1 ≤ ‖ι β‖ ^ 2 * q := by
  have := b (q * β)⁻¹ ((congrArg R ((map_inv₀ (algebraMap (PadicAlgCl p) ℂ_[p]) (q * β)).trans (by rw [map_mul, map_natCast]; rfl))).mpr o')
  have b0 : 0 < ‖ι β‖ := norm_pos_iff.2 ((map_ne_zero ι).2 (by rintro rfl; exact a0 (map_zero (algebraMap (PadicAlgCl p) ℂ_[p]))))
  have q0 : (0 : ℝ) < q := by positivity
  rw [map_inv₀, map_mul, map_natCast, norm_inv, norm_mul, Complex.norm_natCast, inv_pow, inv_mul_le_one₀ (by positivity)] at this
  exact le_of_mul_le_mul_left (by linarith) q0
theorem p2_of (wk : MarkedExtensions₂.WK) (wp : PairingAndCurveWeights) : P2 := by
  intro p _ K Ω Ω' Γ _ _ _ _ _ _ _ _ _ _ _ r C π σ a ρ cπ oπ h sy T U u
  obtain ⟨c, H⟩ := p2_1 wk p K Ω Ω' Γ r C π σ a ρ cπ oπ h sy T _ (inter_mem u (wp p K Ω Ω' Γ r C π σ a ρ cπ oπ h sy))
  refine ⟨c, fun A v m => ?_⟩
  obtain ⟨g, q, q1, f, n, H⟩ := H A v m
  refine ⟨g, q, q1, f, n, fun τ m => ?_⟩
  obtain ⟨e, ⟨u, w⟩, t, b⟩ := H τ m
  refine ⟨e, u, t, fun α o => ?_⟩
  obtain ⟨a0, ⟨β, rfl⟩, o'⟩ := (w q (((congrArg (fun s => zC p (cyclotomicCharacter Ω p s : ℤ_[p]ˣ)) t).trans (by simp [n])).symm)).2 α o
  exact ⟨β, rfl, fun ι => (b β o ι).antisymm (p2_n _ q1 (b · · ι) a0 o')⟩
end ProPGrothendieck.MonodromyTensorLemmas.E
