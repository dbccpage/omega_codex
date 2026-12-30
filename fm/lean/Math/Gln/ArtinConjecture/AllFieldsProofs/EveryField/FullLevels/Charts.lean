import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EventuallyFullOrder
open ArtinSoluble ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}

private theorem chart_exists_inv {R : Type} [CommRing R] (𝒜 : Subalgebra R (Mat n R)) {a : Mat n R} (ha : a ∈ 𝒜)
    (hd : IsUnit a.det) : ∃ r ∈ 𝒜, a * r = 1 ∧ r * a = 1 := by
  have hc : IsUnit (a.charpoly.coeff 0) := by
    have h := hd
    rw [Matrix.det_eq_sign_charpoly_coeff] at h
    exact isUnit_of_mul_isUnit_right h
  obtain ⟨u, hu⟩ := hc
  let b := Polynomial.aeval a a.charpoly.divX
  have hb : b ∈ 𝒜 := (Algebra.adjoin_le (Set.singleton_subset_iff.2 ha))
    (Polynomial.aeval_mem_adjoin_singleton R a)
  have h0 : b * a + algebraMap R _ (u : R) = 0 := by
    have h := Matrix.aeval_self_charpoly a
    rw [← Polynomial.divX_mul_X_add a.charpoly] at h
    simpa [b, hu] using h
  have h1 : (-((↑u⁻¹ : R) • b)) * a = 1 := by
    rw [neg_mul, smul_mul_assoc, eq_neg_of_add_eq_zero_left h0, smul_neg, neg_neg, Algebra.smul_def, ← map_mul,
      Units.inv_mul, map_one]
  exact ⟨_, 𝒜.neg_mem (𝒜.smul_mem hb _), mul_eq_one_comm.1 h1, h1⟩

private theorem chart_isUnit_det {R : Type} [CommRing R] [IsLocalRing R] {a : Mat n R} (ha : IsResiduallyTrivial a) : IsUnit a.det := by
  have h : a.map (IsLocalRing.residue R) = 1 := by
    ext i k
    have h := (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 (ha i k))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
    rw [Matrix.map_apply, h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  refine isUnit_of_map_unit (IsLocalRing.residue R) _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h, Matrix.det_one]
  exact isUnit_one

private theorem chart_res1 {R : Type} [CommRing R] [IsLocalRing R] {𝔞 : Ideal R}
    (h𝔞 : 𝔞 ≤ IsLocalRing.maximalIdeal R) {M : Submodule R (Mat n R)} {e : Mat n R} (he : e ∈ 𝔞 • M) :
    IsResiduallyTrivial (1 + e) := by
  intro i k
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, add_sub_cancel_left]
  refine h𝔞 (Submodule.smul_induction_on he (fun r hr m _ => ?_) fun a b ha hb => ?_)
  · simpa [Matrix.smul_apply] using Ideal.mul_mem_right (m i k) 𝔞 hr
  · simpa [Matrix.add_apply] using 𝔞.add_mem ha hb

private theorem chart_smul_mul {R : Type} [CommRing R] {𝔡 : Ideal R} {M N P : Submodule R (Mat n R)}
    (h : ∀ a ∈ M, ∀ b ∈ N, a * b ∈ P) {a b : Mat n R} (ha : a ∈ 𝔡 • M) (hb : b ∈ N) : a * b ∈ 𝔡 • P := by
  refine Submodule.smul_induction_on ha (fun r hr m hm => ?_) fun u v hu hv => ?_
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (h m hm b hb)
  · rw [add_mul]
    exact add_mem hu hv

private theorem chart_mul_smul {R : Type} [CommRing R] {𝔡 : Ideal R} {M N P : Submodule R (Mat n R)}
    (h : ∀ b ∈ N, ∀ a ∈ M, b * a ∈ P) {a b : Mat n R} (ha : a ∈ 𝔡 • M) (hb : b ∈ N) : b * a ∈ 𝔡 • P := by
  refine Submodule.smul_induction_on ha (fun r hr m hm => ?_) fun u v hu hv => ?_
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (h b hb m hm)
  · rw [mul_add]
    exact add_mem hu hv

private theorem chart_cong_sub {R : Type} [CommRing R] {𝒜 : Subalgebra R (Mat n R)} {𝔡 : Ideal R} {a b : Mat n R}
    (h : Cong (𝔡 • 𝒜.toSubmodule) a b) (hb : b ∈ 𝒜) : a - b ∈ 𝔡 • 𝒜.toSubmodule := by
  obtain ⟨e, he, rfl⟩ := h
  rw [show (1 + e) * b - b = e * b by noncomm_ring]
  exact chart_smul_mul (N := 𝒜.toSubmodule) (fun u hu v hv => 𝒜.mul_mem hu hv) he hb

omit [Fact p.Prime] in
private theorem chart_isClosed {R : Type} [CommRing R] [CA.IsCNL R] (K : LimitField p) {x : 𝔾 p → Mat n R}
    (hx : IsCont R fun g : K.toSubgroup => x g) (I : Submodule R (Mat n R)) :
    IsClosed {g : 𝔾 p | g ∈ K ∧ x g - 1 ∈ I} := by
  have hs : IsClosed {g : K.toSubgroup | x g - 1 ∈ I} := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro t ht
    obtain ⟨N, -, -, hN⟩ := hx
    have hne : Submodule.Quotient.mk (p := I) (x t - 1) ≠ 0 := fun h => ht ((Submodule.Quotient.mk_eq_zero I).1 h)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Submodule.Quotient.mk (p := I) (x t - 1) ∉
        IsLocalRing.maximalIdeal R ^ m • (⊤ : Submodule R (Mat n R ⧸ I)) := by
      by_contra! h
      refine hne ?_
      rw [← Submodule.mem_bot R, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Mat n R ⧸ I)
        (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top]
      exact Submodule.mem_iInf _ |>.2 h
    refine (hN m t).mono fun t' h' hc => hm ?_
    have h : Submodule.Quotient.mk (p := I) (x t' - x t) ∈
        IsLocalRing.maximalIdeal R ^ m • (⊤ : Submodule R (Mat n R ⧸ I)) := by
      have h := Submodule.mem_map_of_mem (f := I.mkQ) h'
      rw [Submodule.map_smul'', IsLocalRing.ringJacobson_eq_maximalIdeal] at h
      exact Submodule.smul_mono le_rfl le_top h
    have e : Submodule.Quotient.mk (p := I) (x t - 1) = - Submodule.Quotient.mk (p := I) (x t' - x t) := by
      rw [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq,
        show x t - 1 - -(x t' - x t) = x t' - 1 by abel]
      exact hc
    rw [e]
    exact neg_mem h
  have he : {g : 𝔾 p | g ∈ K ∧ x g - 1 ∈ I} = Subtype.val '' {g : K.toSubgroup | x g - 1 ∈ I} := by
    ext g
    exact ⟨fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩, by rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩⟩
  rw [he]
  exact K.isClosed.isClosedMap_subtype_val _ hs

theorem chart_of_marking {R : Type} [CommRing R] [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (𝒜 : Subalgebra R (Mat n R))
    (𝔡 𝔞 : Ideal R) (h𝔡 : 𝔡 ≤ IsLocalRing.maximalIdeal R) (h𝔞 : 𝔞 ≤ IsLocalRing.maximalIdeal R) (x : 𝔾 p → Mat n R)
    (hcont : IsCont R fun g : D.k.toSubgroup => x g) (hres : ∀ g ∈ D.k, IsResiduallyTrivial (x g))
    (hmul : ∀ g ∈ D.k, ∀ h ∈ D.k, Cong (𝔡 • 𝒜.toSubmodule) (x (g * h)) (x g * x h)) (hΓ : ∀ g ∈ D.Γ, x g ∈ 𝒜)
    {w : Place p} (hw : w.IsMoving) (hwΓ : w.D ≤ D.Γ) (q : Marked p) (hq : q.w = w) (o : q.IsOver D.k)
    (h : ∃ e ∈ 𝔞 • (Algebra.adjoin R {x q.φ}).toSubmodule, Cong (𝔡 • 𝒜.toSubmodule) (x q.τ) (1 + e))
    (q' : Marked p) (hq' : q'.w = w) (o' : q'.IsOver D.k) :
    ∃ e ∈ 𝔞 • (Algebra.adjoin R {x q'.φ}).toSubmodule, Cong (𝔡 • 𝒜.toSubmodule) (x q'.τ) (1 + e) := by
  obtain ⟨e, he, he1⟩ := h
  subst hq
  have hJA : ∀ d ∈ 𝔡 • 𝒜.toSubmodule, d ∈ 𝒜 := fun d hd => Submodule.smul_le_right (I := 𝔡) hd
  have hJr : ∀ d ∈ 𝔡 • 𝒜.toSubmodule, ∀ a ∈ 𝒜, d * a ∈ 𝔡 • 𝒜.toSubmodule := fun d hd a ha =>
    chart_smul_mul (N := 𝒜.toSubmodule) (fun u hu v hv => 𝒜.mul_mem hu hv) hd ha
  have hJl : ∀ a ∈ 𝒜, ∀ d ∈ 𝔡 • 𝒜.toSubmodule, a * d ∈ 𝔡 • 𝒜.toSubmodule := fun a ha d hd =>
    chart_mul_smul (N := 𝒜.toSubmodule) (fun u hu v hv => 𝒜.mul_mem hu hv) hd ha
  have hφ : x q.φ ∈ 𝒜 := hΓ _ (hwΓ o.isFrob.mem_D)
  have hφ' : x q'.φ ∈ 𝒜 := hΓ _ (hwΓ (hq' ▸ o'.isFrob.mem_D))
  set A := Algebra.adjoin R {x q.φ} with hA
  have hAle : A ≤ 𝒜 := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
  let C : Subalgebra R (Mat n R) := (A.toSubmodule ⊔ 𝔡 • 𝒜.toSubmodule).toSubalgebra
    (Submodule.mem_sup_left A.one_mem) (fun u v hu hv => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hv
      refine Submodule.mem_sup.2 ⟨a * a', A.mul_mem ha ha', a * b' + b * (a' + b'), ?_, by noncomm_ring⟩
      exact add_mem (hJl a (hAle ha) b' hb') (hJr b hb _ (𝒜.add_mem (hAle ha') (hJA b' hb'))))
  have hCle : ∀ c ∈ C, c ∈ 𝒜 := fun c hc => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
    exact 𝒜.add_mem (hAle ha) (hJA b hb)
  set I := 𝔞 • A.toSubmodule ⊔ 𝔡 • 𝒜.toSubmodule with hI
  have hIC : ∀ u ∈ I, u ∈ C := fun u hu => (sup_le_sup_right (Submodule.smul_le_right (I := 𝔞) (N := A.toSubmodule)) (𝔡 • 𝒜.toSubmodule) : I ≤ _) hu
  have hIr : ∀ u ∈ I, ∀ c ∈ C, u * c ∈ I := fun u hu c hc => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hc
    refine Submodule.mem_sup.2 ⟨a * a', chart_smul_mul (N := A.toSubmodule) (fun s hs t ht => A.mul_mem hs ht) ha ha',
      a * b' + b * (a' + b'), ?_, by noncomm_ring⟩
    exact add_mem (hJl a (hAle (Submodule.smul_le_right (I := 𝔞) ha)) b' hb')
      (hJr b hb _ (𝒜.add_mem (hAle ha') (hJA b' hb')))
  have hIl : ∀ c ∈ C, ∀ u ∈ I, c * u ∈ I := fun c hc u hu => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hc
    refine Submodule.mem_sup.2 ⟨a' * a, chart_mul_smul (N := A.toSubmodule) (fun s hs t ht => A.mul_mem hs ht) ha ha',
      a' * b + b' * (a + b), ?_, by noncomm_ring⟩
    exact add_mem (hJl a' (hAle ha') b hb)
      (hJr b' hb' _ (𝒜.add_mem (hAle (Submodule.smul_le_right (I := 𝔞) ha)) (hJA b hb)))
  have hm : ∀ g ∈ D.k, ∀ g' ∈ D.k, x g ∈ 𝒜 → x g' ∈ 𝒜 → x (g * g') - x g * x g' ∈ 𝔡 • 𝒜.toSubmodule :=
    fun g hg g' hg' ha hb => chart_cong_sub (hmul g hg g' hg') (𝒜.mul_mem ha hb)
  have h1mem : x 1 ∈ 𝒜 := hΓ 1 (one_mem _)
  have h1 : x 1 - 1 ∈ 𝔡 • 𝒜.toSubmodule := by
    obtain ⟨r, hr, har, hra⟩ := chart_exists_inv 𝒜 h1mem (chart_isUnit_det (hres 1 (one_mem _)))
    have h := hJr _ (hm 1 (one_mem _) 1 (one_mem _) h1mem h1mem) r hr
    rw [one_mul, sub_mul, mul_assoc, har, mul_one] at h
    rw [← neg_sub]
    exact neg_mem h
  have hC1 : ∀ a, a - 1 ∈ I → a ∈ C := fun a ha => by
    have := C.add_mem (hIC _ ha) C.one_mem
    rwa [sub_add_cancel] at this
  let H : Subgroup (𝔾 p) :=
    { carrier := {g | g ∈ D.k ∧ x g - 1 ∈ I}
      one_mem' := ⟨one_mem _, Submodule.mem_sup_right h1⟩
      mul_mem' := fun {g g'} hg hg' => ⟨mul_mem hg.1 hg'.1, by
        have d := hm g hg.1 g' hg'.1 (hCle _ (hC1 _ hg.2)) (hCle _ (hC1 _ hg'.2))
        rw [show x (g * g') - 1 = (x (g * g') - x g * x g') + ((x g - 1) * x g' + (x g' - 1)) by noncomm_ring]
        exact add_mem (Submodule.mem_sup_right d) (add_mem (hIr _ hg.2 _ (hC1 _ hg'.2)) hg'.2)⟩
      inv_mem' := fun {g} hg => ⟨inv_mem hg.1, by
        obtain ⟨r, hr, har, hra⟩ := chart_exists_inv C (hC1 _ hg.2) (chart_isUnit_det (hres g hg.1))
        have hgi : x g⁻¹ ∈ 𝒜 := by
          obtain ⟨d, hd, h⟩ := hmul g hg.1 g⁻¹ (inv_mem hg.1)
          rw [mul_inv_cancel] at h
          have hu : IsUnit (1 + d).det := chart_isUnit_det (chart_res1 h𝔡 hd)
          obtain ⟨s, hs, -, hsd⟩ := chart_exists_inv 𝒜 (𝒜.add_mem 𝒜.one_mem (hJA d hd)) hu
          have e' : x g⁻¹ = r * (s * x 1) := by
            rw [h, ← mul_assoc s, hsd, one_mul, ← mul_assoc, hra, one_mul]
          exact e' ▸ 𝒜.mul_mem (hCle r hr) (𝒜.mul_mem hs h1mem)
        have d := hm g hg.1 g⁻¹ (inv_mem hg.1) (hCle _ (hC1 _ hg.2)) hgi
        rw [mul_inv_cancel] at d
        have d' := hJl r (hCle r hr) _ (sub_mem h1 d)
        rw [show x g⁻¹ - 1 = r * ((x 1 - 1) - (x 1 - x g * x g⁻¹)) - r * (x g - 1) by
          simp only [mul_sub, ← mul_assoc r (x g), hra, one_mul, mul_one]; abel]
        exact sub_mem (Submodule.mem_sup_right d') (hIl r hr _ hg.2)⟩ }
  have hτ : q.τ ∈ H := by
    refine ⟨o.isTau.1.2, ?_⟩
    have hea : e ∈ 𝒜 := hAle (Submodule.smul_le_right (I := 𝔞) he)
    have d := chart_cong_sub he1 (𝒜.add_mem 𝒜.one_mem hea)
    rw [show x q.τ - 1 = e + (x q.τ - (1 + e)) by abel]
    exact add_mem (Submodule.mem_sup_left he) (Submodule.mem_sup_right d)
  have hIH : q.w.I ⊓ D.k.toSubgroup ≤ H := o.isTau.I_le hw (chart_isClosed D.k hcont I) hτ
  have hτ' : x q'.τ - 1 ∈ I := (hIH (hq' ▸ o'.isTau.1)).2
  have hs : q.φ⁻¹ * q'.φ ∈ H := hIH ((o.isFrob.isFrob_iff).1 (hq' ▸ o'.isFrob))
  have hd : x q'.φ - x q.φ ∈ I := by
    have d := hm q.φ o.isFrob.mem _ hs.1 hφ (hCle _ (hC1 _ hs.2))
    rw [mul_inv_cancel_left] at d
    rw [show x q'.φ - x q.φ = (x q'.φ - x q.φ * x (q.φ⁻¹ * q'.φ)) + x q.φ * (x (q.φ⁻¹ * q'.φ) - 1) by
      noncomm_ring]
    exact add_mem (Submodule.mem_sup_right d)
      (hIl _ (Submodule.mem_sup_left (Algebra.self_mem_adjoin_singleton R _)) _ hs.2)
  set B := Algebra.adjoin R {x q'.φ} with hB
  have hBle : B ≤ 𝒜 := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ')
  have hAB : A.toSubmodule ≤ B.toSubmodule ⊔ 𝔡 • 𝒜.toSubmodule := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := 𝔞) (IsNoetherian.noetherian _) ?_ ?_
    · exact h𝔞.trans (IsLocalRing.maximalIdeal_le_jacobson _)
    intro a ha
    rw [Subalgebra.mem_toSubmodule, hA, Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨f, rfl⟩ := ha
    suffices h : Polynomial.aeval (x q'.φ) f - Polynomial.aeval (x q.φ) f ∈ I ∧ Polynomial.aeval (x q.φ) f ∈ C by
      have hmem : Polynomial.aeval (x q'.φ) f ∈ B.toSubmodule := Polynomial.aeval_mem_adjoin_singleton R _
      have h2 : Polynomial.aeval (x q'.φ) f - (Polynomial.aeval (x q'.φ) f - Polynomial.aeval (x q.φ) f) ∈
          B.toSubmodule ⊔ I := sub_mem (Submodule.mem_sup_left hmem) (Submodule.mem_sup_right h.1)
      rw [sub_sub_cancel] at h2
      rw [hI, sup_comm (𝔞 • A.toSubmodule), ← sup_assoc] at h2
      exact h2
    have hc : x q.φ ∈ C := Submodule.mem_sup_left (Algebra.self_mem_adjoin_singleton R _)
    have hc' : x q'.φ ∈ C := by
      have := C.add_mem (hIC _ hd) hc
      rwa [sub_add_cancel] at this
    induction f using Polynomial.induction_on with
    | C r => exact ⟨by simp, by simp⟩
    | add f g hf hg =>
      refine ⟨?_, by simpa using C.add_mem hf.2 hg.2⟩
      simpa [add_sub_add_comm] using add_mem hf.1 hg.1
    | monomial k r hk =>
      rw [pow_succ, ← mul_assoc, map_mul _ (Polynomial.C r * Polynomial.X ^ k) Polynomial.X,
        map_mul _ (Polynomial.C r * Polynomial.X ^ k) Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X]
      refine ⟨?_, C.mul_mem hk.2 hc⟩
      generalize Polynomial.aeval (x q'.φ) (Polynomial.C r * Polynomial.X ^ k) = u at hk ⊢
      generalize Polynomial.aeval (x q.φ) (Polynomial.C r * Polynomial.X ^ k) = v at hk ⊢
      rw [show u * x q'.φ - v * x q.φ = (u - v) * x q'.φ + v * (x q'.φ - x q.φ) by noncomm_ring]
      exact add_mem (hIr _ hk.1 _ hc') (hIl _ hk.2 _ hd)
  have hIB : I ≤ 𝔞 • B.toSubmodule ⊔ 𝔡 • 𝒜.toSubmodule := by
    refine sup_le ((Submodule.smul_mono le_rfl hAB).trans ?_) le_sup_right
    rw [Submodule.smul_sup]
    exact sup_le_sup_left Submodule.smul_le_right _
  obtain ⟨e', he', d, hd', hsum⟩ := Submodule.mem_sup.1 (hIB hτ')
  obtain ⟨r, hr, -, hre⟩ := chart_exists_inv 𝒜 (𝒜.add_mem 𝒜.one_mem (hBle (Submodule.smul_le_right (I := 𝔞) he')))
    (chart_isUnit_det (chart_res1 h𝔞 he'))
  refine ⟨e', he', d * r, hJr d hd' r hr, ?_⟩
  rw [add_mul, one_mul, mul_assoc, hre, mul_one, add_assoc, hsum]
  abel

end ArtinAllFieldsProofs.EventuallyFullOrder
