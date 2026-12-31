import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.Members
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Unit

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem exists_algEquiv_map_transcendental_eq [IsAlgClosed Ω] (d : Algebra.trdeg K Ω = 1) {t u : Ω} (ht : Transcendental K t) (hu : Transcendental K u) : ∃ θ : Ω ≃ₐ[K] Ω, θ t = u := by
  have A : ∀ {t : Ω}, Transcendental K t → IsAlgClosure (Algebra.adjoin K {t}) Ω := fun {t} ht => by
    have i : AlgebraicIndependent K ![t] := algebraicIndependent_unique_type_iff.2 ht
    have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [d])).isAlgebraic
    rw [show Set.range ![t] = {t} by simp] at b
    exact ⟨inferInstance, b⟩
  have := A ht
  have := A hu
  let e := algEquivOfTranscendental K t ht
  let f := algEquivOfTranscendental K u hu
  let g := IsAlgClosure.equivOfEquiv Ω Ω (e.symm.toRingEquiv.trans f.toRingEquiv)
  have h : ∀ q, g (aeval t q) = aeval u q := fun q => by
    rw [show aeval t q = algebraMap _ Ω (e q) by simp [e], show aeval u q = algebraMap _ Ω (f q) by simp [f], IsAlgClosure.equivOfEquiv_algebraMap]; simp
  exact ⟨{ g with commutes' := fun a => by simpa using h (C a) }, by simpa using h X⟩
variable {t : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω] {D : Set (ValuationSubring K⟮t⟯)} (tp : IsThreePointSet t D)
include tp
theorem exists_galois_hom_of_map_eq_one_sub (θ : Ω ≃ₐ[K] Ω) (e : θ t = 1 - t) : ∃ Γ : ProPGrothendieck.Ge K⟮t⟯ →* ProPGrothendieck.Ge K⟮t⟯, Continuous Γ ∧ (∀ u x, u.1 (θ x) = θ ((Γ u).1 x)) ∧ NuS _ D .univ ≤ (NuS _ D .univ).comap Γ := by
  have m := mem_adjoin_simple_self K t
  have l : ∀ y ∈ K⟮t⟯, θ y ∈ K⟮t⟯ := fun y o => (adjoin_simple_le_iff (K := K⟮t⟯.comap (θ : Ω →ₐ[K] Ω))).2 (show θ t ∈ K⟮t⟯ from e ▸ sub_mem (one_mem _) m) o
  choose F f1 f2 using exists_conj_algEquiv_of_mapsTo θ l
  let G : ProPGrothendieck.Ge K⟮t⟯ →* (Ω ≃ₐ[K⟮t⟯] Ω) := .mk' (fun u => F u.1) fun u v => AlgEquiv.ext fun x => θ.injective (by rw [AlgEquiv.mul_apply, f1, f1, f1]; rfl)
  let Γ := G.codRestrict _ fun u => f2 _ u.2
  have c : Continuous Γ := (FinitelyGeneratedFields.continuous_monoidHom_galois_of_eventually_fixes G fun x => ((continuous_subtype_val.tendsto' (1 : ProPGrothendieck.Ge K⟮t⟯) 1 rfl).eventually (FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq (E := K⟮t⟯) (θ x))).mono
    fun u e => θ.injective ((f1 ..).trans e)).subtype_mk _
  refine ⟨Γ, c, fun u x => (f1 ..).symm, fun n o => Subgroup.mem_sInf.2 fun U ⟨a, b, _, i⟩ => Subgroup.mem_sInf.1 o (U.comap Γ) ⟨a.comap _, b.preimage c, fun _ _ _ => trivial, fun V v w s j => ?_⟩⟩
  have y0 : t * (1 - t) ≠ 0 := mul_ne_zero (transcendental_inv_and_one_sub tp.1).1 (transcendental_inv_and_one_sub (transcendental_inv_and_one_sub tp.1).2.2).1
  have v' : IsPlaceTrivialOnConstants K (V.comap (θ : Ω →+* Ω)) := ⟨fun q => v.1 (eq_top_iff.2 (θ.surjective.forall.2 fun x _ => (q.ge trivial : x ∈ V.comap _))), fun x a => v.2 _ (a.algHom θ.toAlgHom)⟩
  refine i _ v' ((tp.2 _ v').2 ((valuation_eq_one_iff_mem_and_inv_mem₁₀ y0).2 ?_)) _ fun x o => (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (j _ o)).imp (fun q => θ.injective ?_) fun q r => q ?_)
  · have k := (valuation_eq_one_iff_mem_and_inv_mem₁₀ y0).1 ((tp.2 V v).1 w)
    have q : θ (t * (1 - t)) = t * (1 - t) := by rw [map_mul, map_sub, map_one, e, sub_sub_cancel, mul_comm]
    exact ⟨show θ _ ∈ V from q.symm ▸ k.1, show θ _ ∈ V by rw [map_inv₀, q]; exact k.2⟩
  · rw [map_sub, map_zero]
    exact (congrArg (· - θ x) (f1 ..)).trans q
  · have r' : θ (F s.1 x - x)⁻¹ ∈ V := r
    rwa [map_inv₀, map_sub, f1] at r'
theorem tripodGalois_6of {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) [CharZero K] [IsAlgClosed Ω] (gs : IsGaloisOverSubPadic p K) (mi : MissesAlgebraicNumber K) (θ : Ω ≃ₐ[K] Ω) (e : θ t = 1 - t) (al : ∀ x, IsAlgebraic K x → θ x = x) : M6' p := fun H => by
  obtain ⟨Γ, c, f, k⟩ := exists_galois_hom_of_map_eq_one_sub tp θ e
  obtain ⟨Δ, -, f', k'⟩ := exists_galois_hom_of_map_eq_one_sub tp θ.symm (θ.symm_apply_eq.2 (by rw [map_sub, map_one, e, sub_sub_cancel]))
  have : (NuS _ D .univ).Normal := ⟨fun n o g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem _ (Subgroup.mem_sInf.1 o U u) g⟩
  have : IsClosed (NuS _ D .univ : Set (ProPGrothendieck.Ge K⟮t⟯)) := by
    rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1
  have i1 : ∀ u, Δ (Γ u) = u := fun u => Subtype.ext (AlgEquiv.ext fun x => θ.symm.injective (by rw [← f', θ.eq_symm_apply, ← f, θ.apply_symm_apply]))
  have i2 : ∀ u, Γ (Δ u) = u := fun u => Subtype.ext (AlgEquiv.ext fun x => θ.injective (by rw [← f, ← θ.symm_apply_eq, ← f', θ.symm_apply_apply]))
  let z : MulAut (ProPGrothendieck.Ge K⟮t⟯ ⧸ NuS _ D .univ) := (QuotientGroup.map _ _ Γ k).toMulEquiv (QuotientGroup.map _ _ Δ k')
    (MonoidHom.ext (QuotientGroup.mk_surjective.forall.2 fun u => congrArg _ (i1 u))) (MonoidHom.ext (QuotientGroup.mk_surjective.forall.2 fun u => congrArg _ (i2 u)))
  have zc : Continuous z := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp c)
  obtain ⟨w, q⟩ := H p K Ω _ t _ D (QuotientGroup.mk' _) z rfl gs mi tp.1 rfl tp.2 QuotientGroup.continuous_mk QuotientGroup.mk_surjective (QuotientGroup.ker_mk' _) zc
    ((nf_head.2.2.2.1 p K Ω _ t _ D (QuotientGroup.mk' _) z p2 gs mi tp.1 rfl tp.2 QuotientGroup.continuous_mk QuotientGroup.mk_surjective (QuotientGroup.ker_mk' _) zc).2
      ⟨θ, al, .inr (.inl e), fun u v o => congrArg _ (Subtype.ext (AlgEquiv.ext fun x => θ.injective ((f u x).symm.trans (o x))))⟩)
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
  have h1 := (transcendental_inv_and_one_sub tp.1).2.2
  have m : 1 - t ∈ K⟮t⟯ := sub_mem (one_mem _) (mem_adjoin_simple_self K t)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 - t) (NeZero.pos p)
  obtain ⟨V, v, l⟩ := (exists_inertia_moving_root_of_coordinate p tp.1 rfl).1 0
  rw [map_zero, sub_zero] at l
  obtain ⟨u, i, n⟩ := ((exists_inertia_moving_root_of_coordinate p tp.1 rfl).2 (θ r) (by rw [← map_pow, hr, map_sub, map_one, e, sub_sub_cancel])).1 V v l
  have T := (exists_inertia_moving_root_of_coordinate p h1 (adjoin_inv_and_one_sub_eq rfl).2).2
  have a : u.1 (w⁻¹.1 r) = w⁻¹.1 r := (T _ (by rw [← map_pow, hr]; exact w⁻¹.1.commutes ⟨_, m⟩)).2 {W | ¬ ((⟨_, m⟩ : K⟮t⟯) ∈ W ∧ (⟨_, m⟩ : K⟮t⟯)⁻¹ ∈ W)}
    (fun W _ o => (valuation_eq_one_iff_mem_and_inv_mem₁₀ (transcendental_inv_and_one_sub h1).1).2 (not_not.1 o)) u (Subgroup.mem_sInf.2 fun U s => s.2.2.2 V v (not_not.2 ((valuation_eq_one_iff_mem_and_inv_mem₁₀ (transcendental_inv_and_one_sub h1).1).1 (V.valuation.map_one_sub_of_lt l))) u i)
  have b := (T r hr).2 D (fun W x o => (valuation_mul_one_sub_eq_one_iff.1 ((tp.2 W x).1 o)).2) _ (QuotientGroup.eq.1 (show ((w * u * w⁻¹ : ProPGrothendieck.Ge K⟮t⟯) : _ ⧸ NuS _ D .univ) = Γ u from DFunLike.congr_fun q (QuotientGroup.mk u)))
  refine n ((f u r).trans (congrArg θ (((w * u * w⁻¹).1.symm_apply_eq.1 b).trans ?_)))
  exact (congrArg w.1 a).trans (w.1.apply_symm_apply r)
end ProPGrothendieck.HyperbolicCurves
