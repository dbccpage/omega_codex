import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Subgroup IntermediateField
open ProPGrothendieck.CurveTowers.R (PadicElementCondition)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem tk_of_tg (st : ST) {X : Fr p} {ζ : ℕ → Qb p} {N : Subfield X.T.KK} {Φ : RingAut X.T.KK} {c : MulAut X.P} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (ph : IsTameInertialTrivialOnProP X N Φ c)
    (U : OpenSubgroup X.P) {B : IntermediateField ℚ_[p] (Qb p)} {o J : ℕ} {b : Qb p} (h : lfH X N Φ c (ProPQuotientKernel p U.toSubgroup) B o J b)
    (O : OpenSubgroup X.P) (ψ : O.toSubgroup →* ℂ_[p]) (n : ℕ) (KO : ProPQuotientKernel p U.toSubgroup ≤ O) (lc : IsLocallyConstant ψ) (ci : ∀ y : O.toSubgroup, ∃ y' : O.toSubgroup, y'.1 = c y ∧ ψ y' = ψ y)
    (tg : HasTailsUnderMaps X Φ ψ n (InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B)) : ClassWithTowersOverLayerForm X N ψ n := by
  obtain ⟨d, m, pr, pw, tc⟩ := tg
  have kψ : ∀ x : O.toSubgroup, x.1 ∈ ProPQuotientKernel p U.toSubgroup → ψ x = 1 := fun x hx => lf_kp st U O KO ψ lc pw x hx
  have q0 : p ^ (m + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have mS : ∀ x, x ∈ ψ.ker.map O.toSubgroup.subtype ↔ ∃ hx : x ∈ O.toSubgroup, ψ ⟨x, hx⟩ = 1 :=
    fun x => ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩, fun ⟨hx, e⟩ => ⟨⟨x, hx⟩, e, rfl⟩⟩
  have clS : IsClosed ((ψ.ker.map O.toSubgroup.subtype : Subgroup X.P) : Set X.P) :=
    isClosed_of_isOpen _ (by rw [Subgroup.coe_map]; exact O.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (lc.isOpen_fiber 1))
  generalize ψ.ker.map O.toSubgroup.subtype = S₁ at mS clS tc
  have kerm : ∀ x : O.toSubgroup, ψ x = 1 → x.1 ∈ S₁ := fun x e => (mS _).2 ⟨x.2, e⟩
  have KS : ProPQuotientKernel p U.toSubgroup ≤ S₁ := fun x hx => kerm ⟨x, KO hx⟩ (kψ _ hx)
  have cOs : ∀ s ∈ O.toSubgroup, c s ∈ O.toSubgroup := fun s hs => by
    obtain ⟨y', e, -⟩ := ci ⟨s, hs⟩
    exact e ▸ y'.2
  have cS : ∀ s ∈ S₁, c s ∈ S₁ := fun s hs => by
    obtain ⟨hx, e⟩ := (mS s).1 hs
    obtain ⟨y', e1, e2⟩ := ci ⟨s, hx⟩
    exact e1 ▸ kerm y' (e2.trans e)
  have gal : ∀ S : Subgroup X.P, IsClosed (S : Set X.P) → ProPQuotientKernel p U.toSubgroup ≤ S → (∀ s ∈ S, c s ∈ S) → ∀ u, (∀ a ∈ lfF (X.T.af '' S ∪ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B ∪ {Φ}), X.T.af u a = a) → u ∈ S :=
    fun S a1 a2 a3 u hu => mem_of_fixes_common_fixed_elements_via_galois h S a1 a2 a3 u fun a b1 b2 b3 => hu a (by
      rintro γ ((⟨s, hs, rfl⟩ | hγ) | rfl)
      exacts [b1 s hs, b2 γ hγ, b3])
  have hz := (hζ (m + 1)).1.pow_eq_one
  have pz : IsPrimitiveRoot (algebraMap (Qb p) X.T.KK (ζ (m + 1))) (p ^ (m + 1)) := (hζ (m + 1)).1.map_of_injective (algebraMap (Qb p) X.T.KK).injective
  generalize hzz : algebraMap (Qb p) X.T.KK (ζ (m + 1)) = zz at pz
  have zP : ∀ u, X.T.af u zz = zz := fun u => hzz ▸ X.T.lin.1 u _
  have zZ : ∀ σ ∈ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B, σ zz = zz := fun σ hσ => hzz ▸ inertialCentralizingMap_fixes_pPowerRootOfUnity st h.md U hσ hz
  have zΦ : Φ zz = zz := hzz ▸ ph_fixes_root_of_unity st ph hz
  have τp : ∀ i : ℕ, X.T.af d.1 ^ i = X.T.af (d ^ i : O.toSubgroup).1 := fun i => by rw [← map_pow]; rfl
  obtain ⟨a, ha, y0⟩ := exists_resolvent_ne_zero (lfF (X.T.af '' S₁ ∪ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B ∪ {Φ})) (X.T.af d.1) q0 zz⁻¹ fun i hi j hj ne => by
    by_contra no
    push_neg at no
    have : ((d ^ i)⁻¹ * d ^ j : O.toSubgroup).1 ∈ S₁ := gal S₁ clS KS cS _ fun a ha => by
      rw [coe_mul, coe_inv, map_mul, map_inv, RingAut.mul_apply, ← τp, ← τp, ← no a ha]
      exact (X.T.af d.1 ^ i).symm_apply_apply a
    obtain ⟨_, e⟩ := (mS _).1 this
    have e' : ψ ((d ^ i)⁻¹ * d ^ j) = 1 := e
    exact ne (pr.pow_inj hi hj (by rw [← map_pow, ← map_pow, ← mul_one (ψ (d ^ i)), ← e', ← map_mul, mul_inv_cancel_left]))
  have aS : ∀ s ∈ S₁, X.T.af s a = a := fun s hs => ha _ (Or.inl (Or.inl ⟨s, hs, rfl⟩))
  have aZ : ∀ σ ∈ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B, σ a = a := fun σ hσ => ha _ (Or.inl (Or.inr hσ))
  have aΦ : Φ a = a := ha _ (Or.inr rfl)
  have τy := map_lagrangeResolvent_eq_mul (X.T.af d.1) (pz.ne_zero q0) pz.pow_eq_one (zP _) (a := a) (by rw [τp]; exact aS _ (kerm _ (by rw [map_pow, pr.pow_eq_one])))
  have fixy : ∀ θ : RingAut X.T.KK, θ zz = zz → (∀ i, θ ((X.T.af d.1 ^ i) a) = (X.T.af d.1 ^ i) a) →
      θ (∑ i ∈ Finset.range (p ^ (m + 1)), zz⁻¹ ^ i * (X.T.af d.1 ^ i) a) = ∑ i ∈ Finset.range (p ^ (m + 1)), zz⁻¹ ^ i * (X.T.af d.1 ^ i) a := fun θ e1 e2 => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, map_inv₀, e1, e2]
  generalize (∑ i ∈ Finset.range (p ^ (m + 1)), zz⁻¹ ^ i * (X.T.af d.1 ^ i) a) = y at y0 τy fixy
  have yS : ∀ s ∈ S₁, X.T.af s y = y := fun s hs => fixy _ (zP s) fun i => by
    obtain ⟨hx, e⟩ := (mS s).1 hs
    have k := kerm ((d ^ i)⁻¹ * ⟨s, hx⟩ * d ^ i) (by rw [map_mul, map_mul, e, mul_one, ← map_mul, inv_mul_cancel, map_one])
    rw [τp, ← RingAut.mul_apply, ← map_mul, show s * (d ^ i : O.toSubgroup).1 = (d ^ i : O.toSubgroup).1 * ((d ^ i)⁻¹ * ⟨s, hx⟩ * d ^ i : O.toSubgroup).1 by
      simp only [coe_mul, coe_inv]; group, map_mul, RingAut.mul_apply, aS _ k]
  have yZ : ∀ σ ∈ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B, σ y = y := fun σ hσ => fixy σ (zZ σ hσ) fun i => by
    obtain ⟨k, hk, e⟩ := hσ.2.2 (d ^ i : O.toSubgroup).1
    rw [τp, ← RingAut.mul_apply, e, RingAut.mul_apply, aZ σ hσ, map_mul, RingAut.mul_apply, aS k (KS hk)]
  have yΦ : Φ y = y := fixy Φ zΦ fun i => by
    obtain ⟨y', e1, e2⟩ := ci (d ^ i)
    have k := kerm ((d ^ i)⁻¹ * y') (by rw [map_mul, e2, ← map_mul, inv_mul_cancel, map_one])
    rw [τp, ← RingAut.mul_apply, h.ac.2.2.1, RingAut.mul_apply, aΦ, ← e1, show y'.1 = (d ^ i : O.toSubgroup).1 * ((d ^ i)⁻¹ * y' : O.toSubgroup).1 by
      simp only [coe_mul, coe_inv]; group, map_mul, RingAut.mul_apply, aS _ k]
  have τiy : ∀ i : ℕ, (X.T.af d.1 ^ i) y = zz ^ i * y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, map_mul, map_pow, zP, τy, pow_succ, mul_assoc]
  have uy : ∀ u : O.toSubgroup, ∃ i : ℕ, ψ d ^ i = ψ u ∧ X.T.af u.1 y = zz ^ i * y := fun u => by
    obtain ⟨i, -, e⟩ := pr.eq_pow_of_pow_eq_one (show ψ u ^ p ^ (m + 1) = 1 by rw [← MonoidHom.pow_apply, pw, MonoidHom.one_apply])
    have k : ψ ((d ^ i)⁻¹ * u) = 1 := mul_left_cancel₀ (show ψ (d ^ i) ≠ 0 by rw [map_pow]; exact pow_ne_zero _ (pr.ne_zero q0))
      (by rw [← map_mul, mul_inv_cancel_left, mul_one, map_pow, e])
    refine ⟨i, e, ?_⟩
    rw [show u.1 = (d ^ i : O.toSubgroup).1 * ((d ^ i)⁻¹ * u : O.toSubgroup).1 by simp only [coe_mul, coe_inv]; group, map_mul, RingAut.mul_apply, yS _ (kerm _ k), ← τp, τiy]
  have y5 : ∀ u : O.toSubgroup, ψ u = 1 ↔ X.T.af u y = y := fun u => by
    obtain ⟨i, e, e'⟩ := uy u
    rw [e', ← e, pr.pow_eq_one_iff_dvd, ← pz.pow_eq_one_iff_dvd]
    exact ⟨fun o => by rw [o, one_mul], fun o => mul_right_cancel₀ y0 (o.trans (one_mul y).symm)⟩
  have NM : ∀ x ∈ N, x ∈ lfF (X.T.af '' O.toSubgroup ∪ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B ∪ {Φ}) := by
    rintro x hx γ ((⟨s, -, rfl⟩ | hγ) | rfl)
    exacts [(tower_mem_fixedField_top_iff X.T _).1 (h.md.2.2.1 ▸ subset_adjoin _ _ hx) s, hγ.1 x hx, h.ac.1 x hx]
  have zM : zz ∈ lfF (X.T.af '' O.toSubgroup ∪ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B ∪ {Φ}) := by
    rintro γ ((⟨s, -, rfl⟩ | hγ) | rfl)
    exacts [zP s, zZ γ hγ, zΦ]
  have yM : y ^ p ^ (m + 1) ∈ lfF (X.T.af '' O.toSubgroup ∪ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B ∪ {Φ}) := by
    rintro γ ((⟨s, hs, rfl⟩ | hγ) | rfl)
    · obtain ⟨i, -, e⟩ := uy ⟨s, hs⟩
      rw [map_pow, e, mul_pow, ← pow_mul, mul_comm i, pow_mul, pz.pow_eq_one, one_pow, one_mul]
    · rw [map_pow, yZ γ hγ]
    · rw [map_pow, yΦ]
  obtain ⟨t, tM, tO⟩ := exists_finset_fixing_mem_openSubgroup₂ _ O (gal O.toSubgroup O.isClosed KO cOs)
  obtain ⟨SN, hSN⟩ := h.md.2.1
  have LM : Subfield.closure (((SN ∪ {zz, y ^ p ^ (m + 1)} ∪ t : Finset X.T.KK) : Set X.T.KK) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) X.T.KK (algebraMap _ _ c)) ≤
      lfF (X.T.af '' O.toSubgroup ∪ InertialCentralizingMaps X N (ProPQuotientKernel p U.toSubgroup) B ∪ {Φ}) := Subfield.closure_le.2 (by
    rintro x (hx | ⟨c, rfl⟩)
    · simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hx
      rcases hx with (hx | rfl | rfl) | hx
      exacts [NM x (hSN ▸ Subfield.subset_closure (Or.inl hx)), zM, yM, tM x hx]
    · exact NM _ (hSN ▸ Subfield.subset_closure (Or.inr ⟨c, rfl⟩)))
  have gL : ∀ x ∈ (SN ∪ {zz, y ^ p ^ (m + 1)} ∪ t : Finset X.T.KK), x ∈ Subfield.closure (((SN ∪ {zz, y ^ p ^ (m + 1)} ∪ t : Finset X.T.KK) : Set X.T.KK) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) X.T.KK (algebraMap _ _ c)) :=
    fun x hx => Subfield.subset_closure (Or.inl hx)
  have NL : N ≤ Subfield.closure (((SN ∪ {zz, y ^ p ^ (m + 1)} ∪ t : Finset X.T.KK) : Set X.T.KK) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) X.T.KK (algebraMap _ _ c)) :=
    hSN.le.trans (Subfield.closure_mono (Set.union_subset_union_left _ fun x hx => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hx))))
  generalize hL : Subfield.closure (((SN ∪ {zz, y ^ p ^ (m + 1)} ∪ t : Finset X.T.KK) : Set X.T.KK) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) X.T.KK (algebraMap _ _ c)) = L at LM gL NL
  have iffO : ∀ u, u ∈ O.toSubgroup ↔ ∀ a ∈ L, X.T.af u a = a := fun u =>
    ⟨fun hu a ha => LM ha _ (Or.inl (Or.inl ⟨u, hu, rfl⟩)), fun hu => tO u fun a ha => hu a (gL a (Finset.mem_union_right _ ha))⟩
  have eqC : adjoin (Qb p) (insert y (L : Set X.T.KK)) = fx (Qb p) X.T.af S₁ := le_antisymm
    (adjoin_le_iff.2 (by
      rintro x (rfl | hx)
      · exact (tower_mem_fixedField_iff X.T _ _).2 yS
      · exact (tower_mem_fixedField_iff X.T _ _).2 fun s hs => LM hx _ (Or.inl (Or.inl ⟨s, ((mS s).1 hs).1, rfl⟩))))
    (fixedField_le_of_fixingSubgroup_le _ S₁ (h.md.2.2.1 ▸ adjoin.mono _ _ _ fun x hx => Or.inr (NL hx)) fun u hu => by
      have uO := (iffO u).2 fun a ha => hu a (subset_adjoin _ _ (Or.inr ha))
      exact kerm ⟨u, uO⟩ ((y5 ⟨u, uO⟩).2 (hu y (subset_adjoin _ _ (Or.inl rfl)))))
  have zL : zz ∈ L := gL zz (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)))
  refine ⟨L, SN ∪ {zz, y ^ p ^ (m + 1)} ∪ t, y, ⟨zz, zL⟩, d, m, NL, hL.symm, iffO, y0, gL _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))),
    IsPrimitiveRoot.of_map_of_injective (f := L.subtype) pz L.subtype.injective, τy, pr, y5, ?_⟩
  rw [eqC]
  refine tc_mono ?_ tc
  rintro γ ⟨σ, hσ, j, rfl⟩ a ha
  rw [RingAut.mul_apply, ringAut_pow_apply_of_fixed (LM ha Φ (Or.inr rfl)) j, LM ha σ (Or.inl (Or.inr hσ))]
theorem lf_of (st : ST) (_ : H.InertiaFieldSmooth) : LF := by
  intro p _ X ζ N Φ c H hζ ph hH K hK tu
  subst hK
  have : H.toSubgroup.FiniteIndex := finiteIndex_of_finite_quotient
  have oC : IsOpen (H.toSubgroup.normalCore : Set X.P) := isOpen_of_isClosed_of_finiteIndex _ (H.toSubgroup.normalCore_isClosed H.isClosed)
  obtain ⟨B, o, J, b, fd, h⟩ := exists_finiteDimensional_lfH st ph H hH tu
  exact ⟨B, fd, h.nB, fun O ψ n KO lc ci tg => tk_of_tg st hζ ph ⟨_, oC⟩ h O ψ n KO lc ci tg⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
