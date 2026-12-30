import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem padicInt_eq_one_of_pow_prime_eq_one₃ (hp : p ≠ 2) (χ : ℤ_[p]) (h : χ ^ p = 1) : χ = 1 := by
  have hpp : p.Prime := Fact.out
  have h1 : PadicInt.toZMod (χ - 1) = 0 := by
    have := congrArg (PadicInt.toZMod (p := p)) h
    rw [map_pow, ZMod.pow_card, map_one] at this
    rw [map_sub, this, map_one, sub_self]
  have h2 : χ - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := h1
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
  obtain ⟨b, hb⟩ := h2
  have hχ : χ = 1 + p * b := by linear_combination hb
  by_contra hne
  have h3 := odd_sq_dvd_geom_sum₂_sub (R := ℤ_[p]) (1 : ℤ_[p]) b (hpp.odd_of_ne_two hp)
  simp only [one_pow, mul_one, ← hχ] at h3
  have h4 : ∑ i ∈ Finset.range p, χ ^ i = 0 := by
    have := geom_sum_mul χ p
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  rw [h4, zero_sub, dvd_neg, sq] at h3
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have h5 : (p : ℤ_[p]) ∣ 1 := (mul_dvd_mul_iff_left hp0).1 (by rwa [mul_one])
  exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one h5)

theorem root_main : PadicIntNoPPowerRootsOfUnity p := by
  intro hp χ n
  induction n generalizing χ with
  | zero => intro h; simpa using h
  | succ n ih => intro h; rw [pow_succ', pow_mul] at h; exact padicInt_eq_one_of_pow_prime_eq_one₃ p hp χ (ih _ h)

theorem procyclicInterSubgroup_holds : ProcyclicInterSubgroup := by
  intro F _ _ _ _ _ _ W _ hW c
  have : Finite (F ⧸ W) := W.quotient_finite_of_isOpen hW
  refine (cyc_pow_eq_cyc_inf hW (orderOf_pos _) ?_ fun m hm hlt hmW => ?_).symm
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_orderOf_eq_one (QuotientGroup.mk' W c)
  · refine pow_ne_one_of_lt_orderOf hm.ne' hlt ?_
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hmW

theorem procyclicCosetOrbitCount_holds : ProcyclicCosetOrbitCount := by
  intro F _ _ _ _ _ _ W hWn hW c ι _ q hs hi
  let K : Subgroup F := (Subgroup.zpowers (QuotientGroup.mk' W c)).comap (QuotientGroup.mk' W)
  have hWK : W ≤ K := fun w hw => by
    have h1 : QuotientGroup.mk' W w = 1 := (QuotientGroup.eq_one_iff w).2 hw
    rw [Subgroup.mem_comap, h1]
    exact one_mem _
  have hCK : Cyc c ≤ K := MalnormalProcyclic.cyc_le_of_isClosed₂
    (K.isClosed_of_isOpen (Subgroup.isOpen_mono hWK hW)) (Subgroup.mem_zpowers _)
  have hb : Function.Bijective fun j => Subgroup.quotientMapOfLE hCK (q j) := by
    constructor
    · intro j j' h
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (q j)
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (q j')
      simp only [← ha, ← hb, Subgroup.quotientMapOfLE_apply_mk] at h
      have h0 : a⁻¹ * b ∈ K := QuotientGroup.eq.1 h
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 h0)
      rw [← map_zpow] at hm
      have h1 : (c ^ m)⁻¹ * (a⁻¹ * b) ∈ W := QuotientGroup.eq.1 hm
      refine hi j j' (a * c ^ m * ((c ^ m)⁻¹ * (a⁻¹ * b)) * (a * c ^ m)⁻¹) (hWn.conj_mem _ h1 _) ?_
      rw [← ha, ← hb, MulAction.Quotient.smul_mk, smul_eq_mul]
      refine QuotientGroup.eq.2 ?_
      rw [show (a * c ^ m * ((c ^ m)⁻¹ * (a⁻¹ * b)) * (a * c ^ m)⁻¹ * a)⁻¹ * b = c ^ m by group]
      exact (Cyc c).zpow_mem (MalnormalProcyclic.mem_cyc_self₃ c) m
    · intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨j, w, hw, h⟩ := hs (x : F ⧸ Cyc c)
      refine ⟨j, ?_⟩
      have : q j = ((w⁻¹ * x : F) : F ⧸ Cyc c) := by
        rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, ← h, inv_smul_smul]
      simp only [this, Subgroup.quotientMapOfLE_apply_mk]
      refine QuotientGroup.eq.2 (hWK ?_)
      rw [show (w⁻¹ * x)⁻¹ * x = x⁻¹ * w * x⁻¹⁻¹ by group]
      exact hWn.conj_mem _ hw _
  have h1 : Fintype.card ι = K.index := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_of_bijective _ hb
  rw [h1, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective W), ← Nat.card_zpowers,
    Subgroup.index_mul_card]
  rfl

theorem exists_open_extension_of_character {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [TotallyDisconnectedSpace F] (N : Subgroup F) (h : F → ZMod p) (hh : isLocallyConstantHomZMod p N h) :
    ∃ (U : Subgroup F) (h' : F → ZMod p), IsOpen (U : Set F) ∧ N ≤ U ∧ isLocallyConstantHomZMod p U h' ∧
      ∀ x ∈ N, h' x = h x := by
  classical
  have h1 : h 1 = 0 := by
    have := hh.2 1 N.one_mem 1 N.one_mem
    rw [mul_one] at this
    linear_combination -this
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 (hh.1 {0})
  obtain ⟨M0, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (by
    have : (1 : N) ∈ Subtype.val ⁻¹' O := by rw [hON]; exact h1
    exact this)
  let M := M0.toSubgroup
  have hMn : M.Normal := M0.isNormal'
  have hz : ∀ x ∈ N, x ∈ M → h x = 0 := fun x hx hxM => by
    have : (⟨x, hx⟩ : N) ∈ Subtype.val ⁻¹' O := hM hxM
    rw [hON] at this
    exact this
  have hc : ∀ x ∈ N, ∀ y ∈ N, x⁻¹ * y ∈ M → h x = h y := fun x hx y hy hxy => by
    have hN := N.mul_mem (N.inv_mem hx) hy
    have := hh.2 x hx _ hN
    rw [mul_inv_cancel_left, hz _ hN hxy, add_zero] at this
    exact this.symm
  let h' : F → ZMod p := fun u => if e : ∃ x ∈ N, x⁻¹ * u ∈ M then h e.choose else 0
  have hv : ∀ u, ∀ x ∈ N, x⁻¹ * u ∈ M → h' u = h x := fun u x hx hxu => by
    have e : ∃ x ∈ N, x⁻¹ * u ∈ M := ⟨x, hx, hxu⟩
    simp only [h', dif_pos e]
    refine hc _ e.choose_spec.1 x hx ?_
    have := M.mul_mem e.choose_spec.2 (M.inv_mem hxu)
    rwa [show e.choose⁻¹ * u * (x⁻¹ * u)⁻¹ = e.choose⁻¹ * x by group] at this
  have hU : ∀ u ∈ N ⊔ M, ∃ x ∈ N, x⁻¹ * u ∈ M := fun u hu => by
    have hu' : u ∈ ((N ⊔ M : Subgroup F) : Set F) := hu
    rw [Subgroup.mul_normal] at hu'
    obtain ⟨x, hx, m, hm, rfl⟩ := hu'
    exact ⟨x, hx, by simpa using hm⟩
  refine ⟨N ⊔ M, h', Subgroup.isOpen_mono le_sup_right M0.isOpen', le_sup_left, ⟨?_, ?_⟩,
    fun x hx => hv x x hx (by simp)⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro u
    obtain ⟨x, hx, hxu⟩ := hU u u.2
    refine ⟨{w | x⁻¹ * (w : F) ∈ M}, M0.isOpen'.preimage (continuous_const.mul continuous_subtype_val),
      hxu, fun w hw => by rw [hv _ x hx hw, hv _ x hx hxu]⟩
  · intro u hu w hw
    obtain ⟨x, hx, hxu⟩ := hU u hu
    obtain ⟨y, hy, hyw⟩ := hU w hw
    rw [hv u x hx hxu, hv w y hy hyw, hv (u * w) (x * y) (N.mul_mem hx hy), hh.2 x hx y hy]
    rw [show (x * y)⁻¹ * (u * w) = y⁻¹ * (x⁻¹ * u) * y⁻¹⁻¹ * (y⁻¹ * w) by group]
    exact M.mul_mem (hMn.conj_mem _ hxu _) hyw

theorem modPHomLiftsToPadicInt_holds : ModPHomLiftsToPadicInt p := by
  intro F _ _ _ _ _ _ g a b hP hS N _ h hh
  obtain ⟨U, h', hU, hNU, hh', he⟩ := exists_open_extension_of_character p N h hh
  obtain ⟨g', a', b', hS'⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ U hU
  obtain ⟨l, hl, hlz⟩ := exists_padicHom_lift_of_homP p hS' hh'
  exact ⟨l, MalnormalProcyclic.isHom_mono_of_le p hNU hl, fun x hx => (hlz x (hNU hx)).trans (he x hx)⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel
