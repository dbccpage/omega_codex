import Gln.AnabelianGeometry.TeichmullerForms.Prym.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Characters
import Gln.AnabelianGeometry.TeichmullerForms.Prym.TorsionClasses
import Gln.AnabelianGeometry.TeichmullerForms.Prym.TorsionProducts
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.SmoothTorelli
open Rigidity Moduli Filter Function
open scoped Pointwise

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}}

theorem eigenspace_le_prymPart {k F G : Type} [Field k] [Field F] [Algebra k F] [Group G]
    [MulSemiringAction G F] [SMulCommClass G k F] {Λ H : Subgroup G} {ψ : H →* kˣ}
    (h : ∀ γ ∉ Λ, ∃ δ : H, δ.1 ∈ Submonoid.powers γ ∧ ψ δ ≠ 1) : eigenspace F ψ ≤ prymPart Λ k F := by
  refine fun u hu => (mem_prymPart Λ).2 fun γ hγ => ?_
  obtain ⟨δ, ⟨i, hi : γ ^ i = _⟩, hδ⟩ := h γ hγ
  have fixed : γ ∈ MulAction.stabilizer G (∑ j ∈ Finset.range (Nat.card G), γ ^ j • u) := by
    simpa [Finset.smul_sum, smul_smul, pow_succ', sub_eq_zero] using
      Finset.sum_range_sub (γ ^ · • u) (Nat.card G)
  refine eq_zero_of_mul_eq_self_left (b := algebraMap k F (ψ δ)) (by simpa) (.trans ?_ (pow_mem fixed i))
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, pow_mul_comm, mul_smul, hi, ← Subgroup.smul_def, mem_eigenspace.1 hu, smul_mul',
    smul_algebraMap]

theorem eventually_le_iSup_eigendifferentials (hg : 2 ≤ g) : ∀ᶠ n : ℕ in atTop,
    ∀ {H : Type} [Group H] [Finite H] (C : GaloisCurve ℂ g H) {r : ℕ} [NeZero (n * r)]
      {π : H →* Multiplicative (Fin (2 * g) → ZMod (n * r))}, Surjective π → ∀ χ : H →* ℂˣ, χ ^ r = 1 →
      ∀ {x : C.F}, Transcendental ℂ x → (∀ γ : H, γ • x = x) →
        sections (2 • canonicalDivisor ℂ x) ⊓ eigenspace C.F (1 : H →* ℂˣ) ≤
          ⨆ (ψ) (_ : ψ ^ n = χ), eigendifferentials x ψ * eigendifferentials x ψ⁻¹ := by
  refine (eventually_sections_le_iSup g hg).mono fun n hn H _ _ C r _ π hπ χ hχ x hx hH => ?_
  have free (w : Place ℂ C.F) : MulAction.stabilizer H w.ring = ⊥ := bot_unique (C.free w)
  have : FaithfulSMul H C.F := faithfulSMul_iff.2 fun γ hγ => C.free (Classical.arbitrary _) γ <|
    SetLike.ext fun f => by simp [ValuationSubring.mem_smul_pointwise_iff_exists, hγ]
  obtain ⟨B, _, _⟩ := exists_quotientCurve ℂ C.F H
  have hB : genus ℂ B = g := by
    obtain ⟨R, hR, h⟩ := riemannHurwitz ℂ B C.F
    obtain rfl : R = 0 := by ext w; simp [hR, ramificationIndex_eq_one_of_stabilizer B (free w)]
    rw [← IsGaloisGroup.card_eq_finrank H, map_zero] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H)) (by linarith [C.genus_eq])
  obtain ⟨x, rfl⟩ := Algebra.IsInvariant.isInvariant (A := B) x hH
  rw [transcendental_algebraMap_iff (algebraMap B C.F).injective] at hx
  obtain ⟨κ, injective, hκ⟩ := exists_kummerHom B free
  obtain ⟨u, hu, hu₀⟩ := exists_mem_eigenspace C.F χ
  rw [invariant_differentials_of_free free hx, Submodule.map_le_iff_le_comap]
  refine (hn B hB x hx _ (degree_kummerDivisor free hu)).trans (iSup₂_le fun D ⟨a, ha⟩ => ?_)
  have root : n • (D : Divisor ℂ B ⧸ principalDivisors ℂ B) = κ (.ofMul χ) := by
    rw [← QuotientAddGroup.mk_nsmul, ha, (hκ _ _).2 ⟨u, hu, hu₀, rfl⟩]
    exact QuotientAddGroup.mk_add_of_mem _ (principalDivisor_mem a)
  obtain ⟨ψ, -, f, hf, hf₀, rfl⟩ := TorsionClasses.exists_eigenfunction free hB hπ (D := D) <| by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, mul_nsmul, root, ← map_nsmul, ← ofMul_pow,
      hχ, ofMul_one, map_zero]
  rw [← (hκ _ _).2 ⟨f, hf, hf₀, rfl⟩, ← map_nsmul, ← ofMul_pow] at root
  refine Submodule.map_le_iff_le_comap.1 (le_iSup₂_of_le ψ (Additive.ofMul.injective (injective root)) ?_)
  rw [eigendifferentials_mul_inv hf hf₀ hx, kummerDivisor_inv free hf, sub_eq_add_neg]

theorem eventually_factors {Z : Type*} [Group Z] (H : OpenSubgroup P) {f : H.toSubgroup →* Z}
    (hf : IsLocallyConstant f) : ∀ᶠ N : OpenNormalSubgroup P in atBot,
      ∃ f' : H.toSubgroup.map (Deck.mk N) →* Z, f'.comp ((Deck.mk N).subgroupMap _) = f := by
  obtain ⟨N₀, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (H.isOpen.isOpenMap_subtype_val _ (hf.isOpen_fiber 1)) ⟨(1 : H.toSubgroup), map_one f, rfl⟩
  refine (eventually_le_atBot N₀).mono fun N hN =>
    ⟨MonoidHom.liftOfSurjective _ ((Deck.mk N).subgroupMap_surjective H.toSubgroup)
      ⟨f, fun γ hγ => ?_⟩, MonoidHom.liftOfRightInverse_comp ..⟩
  exact Subtype.val_injective.mem_set_image.1
    (h (hN ((QuotientGroup.eq_one_iff γ.1).1 (congrArg Subtype.val hγ))))

theorem eventually_quadratic_le (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (Λ : OpenNormalSubgroup P) :
    ∃ N₀ ≤ Λ, ∀ N ≤ N₀, ∀ (C : GaloisCurve ℂ g (Deck N)) (x : C.F), Transcendental ℂ x →
      (∀ γ : Deck N, γ • x = x) → ∀ q ∈ sections (2 • canonicalDivisor ℂ x), (∀ γ : Deck N, γ • q = q) →
        q ∈ (sections (canonicalDivisor ℂ x) ⊓ prymPart (Λ.toSubgroup.map (Deck.mk N)) ℂ C.F) ^ 2 := by
  obtain ⟨H, hH, -, h⟩ := exists_isRamifiedOutside hg hP Λ
  obtain ⟨χ, hχ, ramified⟩ : ∃ χ : H.toSubgroup →* Multiplicative (ZMod p), IsLocallyConstant χ ∧
      IsRamifiedOutside Λ.toSubgroup χ := by
    have := h 1
    rwa [pow_one] at this
  obtain ⟨z, hz⟩ := exists_ne (1 : Multiplicative (ZMod p))
  obtain ⟨ε, hε⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ hz
  have hg' : 2 ≤ H.index * (g - 1) + 1 :=
    Nat.succ_le_succ (Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (by omega))
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt).eventually
    (eventually_le_iSup_eigendifferentials hg')).exists
  obtain ⟨π, hπ, onto⟩ : ∃ π : H.toSubgroup →* Multiplicative (Fin _ → ZMod (p ^ j * p)),
      IsLocallyConstant π ∧ Surjective π :=
    (isProSurfaceGroup_openSubgroup (by omega) hP H.toOpenSubgroup).exists_homology (j + 1)
  obtain ⟨N₀, hN₀, factors⟩ := (atBot_basis' H).eventually_iff.1
    ((eventually_factors _ hχ).and (eventually_factors _ hπ))
  refine ⟨N₀, hN₀.trans hH, fun N hN C x hx hGx q hq hGq => ?_⟩
  obtain ⟨⟨χ, rfl⟩, π, rfl⟩ := factors hN
  have surjective : Surjective (Deck.mk N) := QuotientGroup.mk'_surjective _
  let H' := H.toSubgroup.map (Deck.mk N)
  let C' : GaloisCurve ℂ (H.index * (g - 1) + 1) H' :=
    { F := C.F
      free := fun v γ h => Subtype.ext (C.free v γ h)
      genus_eq := by
        rw [C.genus_eq, ← H'.card_mul_index,
          Subgroup.index_map_eq _ surjective ((QuotientGroup.ker_mk' _).trans_le (hN.trans hN₀))]
        simp [Nat.cast_sub (one_le_two.trans hg), mul_assoc] }
  have order : ε.comp χ ^ p = 1 := MonoidHom.ext fun γ => by
    have : χ γ ^ p = 1 := by ext; simp
    exact (map_pow ε _ p).symm.trans (this ▸ map_one ε)
  have prym (ψ : H' →* ℂˣ) (hψ : ψ ^ p ^ j = ε.comp χ) :
      ∀ γ ∉ Λ.toSubgroup.map (Deck.mk N), ∃ δ : H', δ.1 ∈ Submonoid.powers γ ∧ ψ δ ≠ 1 := by
    refine surjective.forall.2 fun γ hγ => ?_
    obtain ⟨i, hi, rfl⟩ := ramified γ (mt (Subgroup.mem_map_of_mem _) hγ) z
    exact ⟨(Deck.mk N).subgroupMap _ ⟨_, hi⟩, ⟨i, (map_pow ..).symm⟩, fun h => hε <|
      (DFunLike.congr_fun hψ _).symm.trans (by rw [MonoidHom.pow_apply, h, one_pow])⟩
  rw [MonoidHom.coe_comp] at onto
  rw [sq]
  refine ((hj C' onto.of_comp _ order hx (hGx ·)).trans (iSup₂_le fun ψ hψ => ?_))
    ⟨hq, mem_eigenspace.2 fun γ => (hGq γ).trans (by simp)⟩
  exact mul_le_mul' (inf_le_inf_left _ (eigenspace_le_prymPart (prym ψ hψ)))
    (inf_le_inf_left _ (eigenspace_le_prymPart (by simpa using prym ψ hψ)))

end MainClauses.AnabelianReciprocity.Forms.Prym.SmoothTorelli
