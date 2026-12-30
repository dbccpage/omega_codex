import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Steps

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem eigen_of_ps (M : Matrix (Fin d) (Fin d) ℂ) {β : Multiset ℂ} (h : ∀ j, FunctorialLifts₂.ps (j + 1) β = (M ^ (j + 1)).trace) {c : ℂ} (hc : c ∈ β) (c0 : c ≠ 0) :
    ∃ w ≠ 0, M *ᵥ w = c • w := by
  have k : ∀ (j : ℕ) (p : ℂ[X]), (β.map fun z => z ^ (j + 1) * p.eval z).sum = (M ^ (j + 1) * aeval M p).trace := fun j p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, mul_add, Multiset.sum_map_add, hp, hq, map_add, trace_add]
    | monomial n a =>
      rw [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, ← pow_add, trace_smul, add_right_comm, ← h, FunctorialLifts₂.ps, smul_eq_mul, ← Multiset.sum_map_mul_left]
      exact congrArg _ (Multiset.map_congr rfl fun z _ => by rw [eval_monomial]; ring)
  have z := vandermonde_moment_uniqueness.1 ℂ β.toFinset id (fun z => β.count z * z * M.charpoly.eval z) (Set.injOn_id _) (fun j => by
    have := k j M.charpoly
    rw [aeval_self_charpoly, mul_zero, trace_zero, Finset.sum_multiset_map_count] at this
    rw [← this]
    exact Finset.sum_congr rfl fun z _ => by simp; ring) c (Multiset.mem_toFinset.2 hc)
  have e : M.charpoly.eval c = 0 := by simpa [c0, hc] using z
  rw [eval_charpoly] at e
  obtain ⟨w, w0, hw⟩ := exists_mulVec_eq_zero_iff.2 e
  refine ⟨w, w0, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at hw
  rw [← hw]
  ext i
  simp [mulVec_diagonal]

theorem eigen_inv {G : Type} [Group G] [Fintype G] (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (J : Subgroup G) (σ : G) (nor : ∀ τ ∈ J, σ⁻¹ * τ * σ ∈ J) {β : Multiset ℂ}
    (h : ∀ j, Fintype.card J * FunctorialLifts₂.ps (j + 1) β = ∑ τ : J, (ρ (τ * σ ^ (j + 1))).trace) {c : ℂ} (hc : c ∈ β) (c0 : c ≠ 0) :
    ∃ w ≠ 0, (∀ τ ∈ J, ρ τ *ᵥ w = w) ∧ ρ σ *ᵥ w = c • w := by
  have n : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨E, hE⟩ : ∃ E, E = (Fintype.card J : ℂ)⁻¹ • ∑ τ : J, ρ τ := ⟨_, rfl⟩
  have e1 : ∀ τ ∈ J, ρ τ * E = E := fun τ hτ => by
    rw [hE, mul_smul_comm, Finset.mul_sum]
    exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : J)) _ _ fun x => by simp)
  have e2 : ∀ τ ∈ J, ρ τ * (ρ σ * E) = ρ σ * E := fun τ hτ => by
    conv_rhs => rw [← e1 _ (nor τ hτ)]
    simp only [← mul_assoc, ← map_mul, mul_inv_cancel, one_mul]
  have e3 : E * (ρ σ * E) = ρ σ * E := by
    generalize ρ σ * E = X at e2
    rw [hE, smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun (τ : J) _ => e2 τ τ.2, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, Finset.card_univ, inv_smul_smul₀ n]
  have e4 : ∀ j, (ρ σ * E) ^ (j + 1) = ρ σ ^ (j + 1) * E := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, mul_assoc, e3, ← mul_assoc, ← pow_succ]
  obtain ⟨w, w0, hw⟩ := eigen_of_ps (ρ σ * E) (fun j => by
    rw [e4, trace_mul_comm, hE, smul_mul_assoc, Finset.sum_mul, trace_smul, trace_sum, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ n, h]
    simp) hc c0
  have fix : ∀ X, X * (ρ σ * E) = ρ σ * E → X *ᵥ w = w := fun X e => smul_right_injective _ c0 (by
    show c • (X *ᵥ w) = c • w
    rw [← mulVec_smul, ← hw, mulVec_mulVec, e])
  exact ⟨w, w0, fun τ hτ => fix _ (e2 τ hτ), by rw [← hw, ← mulVec_mulVec, fix E e3]⟩

theorem down (E : IntermediateField K (AlgebraicClosure K)) [NumberField E] [IsGalois K E] {𝔓 : Ideal (𝓞 (AlgebraicClosure K))} {Q : Pl E} (e : Q.asIdeal = 𝔓.under (𝓞 E))
    {n : ℕ} {σ : GaloisGroup K} (h : ∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ n ∈ 𝔓) : IsFr Q n (AlgEquiv.restrictNormalHom E σ) := fun x => by
  have cm : algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) (AlgEquiv.restrictNormalHom E σ • x) = σ • algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ E (x : E))
  rw [e, Ideal.under, Ideal.mem_comap, map_sub, map_pow, cm]
  exact h _

theorem factor' (r : GaloisGroup K →ₜ* GL (Fin d) ℂ) (fin : (Set.range r).Finite) (ζ : AlgebraicClosure K) : ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : NumberField E)
    (_ : IsGalois K E) (r₀ : Gal(E/K) →* UnitaryMatrixGroup₂ d) (P : GL (Fin d) ℂ), ζ ∈ E ∧ (∀ σ, (r₀ (AlgEquiv.restrictNormalHom E σ)).val = (P * r σ * P⁻¹).val) ∧
      ∀ᶠ v in cofinite, ∀ a, HasPolynomial r v (pol a) → Fits r₀ v a := by
  obtain ⟨P, hP⟩ := unitarization_by_averaging _ d r.toMonoidHom fin
  let u : GaloisGroup K →* unitaryGroup (Fin d) ℂ :=
    ((Units.coeHom _).comp ((MulAut.conj P).toMonoidHom.comp r.toMonoidHom)).codRestrict _ hP
  have uv : ∀ σ, (u σ).val = (P * r σ * P⁻¹).val := fun _ => rfl
  have o1 : r ⁻¹' (Set.range r \ {1})ᶜ ∈ 𝓝 (1 : GaloisGroup K) :=
    ((fin.subset Set.sdiff_subset).isClosed.isOpen_compl.preimage r.continuous).mem_nhds (by simp)
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K _ _).1
    (inter_mem o1 ((stabilizer_isOpen_of_isIntegral (K := K) ζ).mem_nhds (one_mem _)))
  have : NumberField E := NumberField.of_module_finite K E
  have : IsGalois K E := ⟨⟩
  let π : GaloisGroup K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have on : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective _
  have ker : π.ker ≤ u.ker := fun σ h => Subtype.ext (by
    rw [IntermediateField.restrictNormalHom_ker] at h
    rw [uv, show r σ = 1 by simpa using (hE h).1]
    simp)
  obtain ⟨r₀, h₀⟩ : ∃ r₀ : Gal(E/K) →* unitaryGroup (Fin d) ℂ, ∀ σ, r₀ (π σ) = u σ :=
    ⟨π.liftOfSurjective on ⟨u, ker⟩, fun σ => π.liftOfRightInverse_comp_apply _ _ ⟨u, ker⟩ σ⟩
  have F := s_fr K E
  refine ⟨E, inferInstance, inferInstance, r₀, P, ?_, fun σ => congrArg Subtype.val (h₀ σ), F.unr.mono fun v un a h Q hQ g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    exact fun σ h => (hE h).2
  · rw [un Q hQ g hg, map_one]
  · obtain ⟨𝔓, h1, h2⟩ := abs_over E (AlgebraicClosure K) Q
    have h3 : 𝔓.LiesOver v.asIdeal := ⟨by rw [← Ideal.under_under (B := 𝓞 E), ← h2.over, ← hQ]; rfl⟩
    obtain ⟨σ, hσ⟩ := (s_abs K v).2 𝔓 h1.isPrime h3
    rw [mul_inv_eq_one.1 (un Q hQ _ (F.div Q _ _ _ hg (down E h2.over hσ))), h₀, uv, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left, ← fac_pol]
    exact (h 𝔓 h1.isPrime h3 σ).2 hσ

theorem rootsArtin (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : RootsOfArtin K := fun d r a fin ha v c hc => by
  obtain ⟨⟨-, -, an, R, A, pa⟩, -⟩ := all_number_fields_of_transfers t
  have api := an.systems K
  obtain ⟨E, _, _, r₀, P, -, hr, fit⟩ := factor' r fin 0
  obtain ⟨Y, γ, T, hY, -, s, fa, -⟩ := pa.strongArtin K E d r₀
  have w := api.sat Y γ hY
  rw [← api.congr γ a ((hY.2.and (ha.and fit)).mono fun u k => (w.2 u _ k.1).symm.trans (w.2 u _ ((s u _).2 (k.2.2 _ k.2.1))))] at hc
  have c0 : c ≠ 0 := by
    obtain ⟨_, _, -, -, po⟩ := api.ex γ w.1 v
    rintro rfl
    simpa [hc] using po 0
  have F := s_fr K E
  have inv : OnInvariants r v c := fun 𝔓 _ hv σ hσ => by
    have e : (𝔓.under (𝓞 E)).under (𝓞 K) = v.asIdeal := by rw [Ideal.under_under, ← hv.over]
    let Q : Pl E := ⟨𝔓.under (𝓞 E), inferInstance, fun h0 => v.ne_bot (by rw [← e, h0, Ideal.under_bot])⟩
    have hQ : Q.under (𝓞 K) = v := HeightOneSpectrum.ext e
    have fr := down E (Q := Q) rfl hσ
    have n0 : 0 < Ideal.absNorm v.asIdeal := by have := cross_two v; omega
    have one : IsFr Q 1 (1 : Gal(E/K)) := fun x => by simp
    let J : Subgroup Gal(E/K) := ⟨⟨⟨{τ | IsFr Q 1 τ}, F.mul Q 1 1 _ _ one_pos⟩, one⟩, fun h => by simpa using F.div Q 1 _ _ one h⟩
    generalize hg : AlgEquiv.restrictNormalHom E σ = g at fr
    obtain ⟨x, x0, h1, h2⟩ := eigen_inv ((unitaryGroup (Fin d) ℂ).subtype.comp r₀) J g (fun τ hτ => by
      have p := F.pow Q _ g (orderOf g - 1) n0 fr
      rw [show g ^ (orderOf g - 1) = g⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])] at p
      have := F.div Q _ _ _ (F.mul Q _ 1 _ τ (pow_pos n0 _) p hτ) (by rwa [mul_one])
      rwa [inv_inv] at this) (β := lr γ v) (fun j => by
      have p := F.pow Q _ g (j + 1) n0 fr
      have := fa Q (j + 1) (Finset.univ.map ⟨fun τ : J => τ * g ^ (j + 1), fun _ _ h => Subtype.ext (mul_right_cancel h)⟩) j.succ_pos fun x => by
        rw [hQ, Finset.mem_map]
        exact ⟨fun ⟨τ, _, h⟩ => h ▸ one_mul (placeAbsNorm₂ v ^ (j + 1)) ▸ F.mul Q 1 _ _ _ one_pos τ.2 p, fun h => ⟨⟨_, F.div Q _ _ _ h p⟩, Finset.mem_univ _, inv_mul_cancel_right _ _⟩⟩
      rwa [hQ, Finset.card_map, Finset.sum_map] at this) hc c0
    have k : ∀ τ, (r τ).val *ᵥ (P⁻¹.val *ᵥ x) = P⁻¹.val *ᵥ ((r₀ (AlgEquiv.restrictNormalHom E τ)).val *ᵥ x) := fun τ => by
      rw [hr, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel_left]
    refine ⟨P⁻¹.val *ᵥ x, fun z => x0 ?_, fun τ hτ => ?_, ?_⟩
    · rw [← one_mulVec x, ← P.mul_inv, ← mulVec_mulVec, z, mulVec_zero]
    · rw [k]; exact congrArg _ (h1 _ (down E (Q := Q) rfl (by simpa using hτ)))
    · rw [k, hg, ← mulVec_smul]; exact congrArg _ h2
  refine ⟨?_, inv⟩
  obtain ⟨⟨𝔓, p, o⟩, ex⟩ := s_abs K v
  obtain ⟨σ, hσ⟩ := ex 𝔓 p o
  obtain ⟨x, x0, -, h⟩ := inv 𝔓 p o σ hσ
  obtain ⟨m, hm, e⟩ := ArtinRepresentations₂.exists_pow r.toMonoidHom fin
  have pw : ∀ j : ℕ, (r σ ^ j).val *ᵥ x = c ^ j • x := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Units.val_mul, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, smul_left_injective ℂ x0 ?_⟩
  show c ^ m • x = (1 : ℂ) • x
  rw [← pw, show r σ ^ m = 1 from e σ]
  simp

end GeneralLinearForms.MainTheorems₃.MaassForms₂
