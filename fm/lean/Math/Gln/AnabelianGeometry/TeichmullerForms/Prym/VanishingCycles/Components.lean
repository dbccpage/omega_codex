import Gln.AnabelianGeometry.TeichmullerForms.Prym.Kummer
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Markings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.VanishingCycles
open Rigidity MulAction Function
open IsScalarTower (toAlgHom)
open scoped Pointwise

variable {k B F H : Type} [Field k] [Field F] [Algebra k F] [IsFunctionField k F] [Group H]
  [MulSemiringAction H F] [SMulCommClass H k F]

theorem stabilizer_ring (w : Place k F) : stabilizer H w.ring = stabilizer H w := by
  ext γ
  simp [Place.ext_iff, Place.ring_smul]

variable [IsAlgClosed k] [Field B] [Algebra k B] [IsFunctionField k B]

theorem genus_congr [CharZero k] (e : B ≃ₐ[k] F) : genus k F = genus k B := by
  algebraize [e.toAlgHom.toRingHom]
  obtain ⟨R, hR, h⟩ := riemannHurwitz k B F
  obtain rfl : R = 0 := by
    ext w
    simp [hR, Place.ramificationIndex_eq_one_of_surjective (φ := toAlgHom k B F) e.surjective]
  rw [Module.finrank_of_bijective_algebraMap (R := B) (S := F) e.bijective, map_zero] at h
  omega

variable (B) [Algebra B F] [IsScalarTower k B F] [IsGaloisGroup H B F]

omit [IsAlgClosed k] in
variable (H) in
theorem comap_eq_comap {v w : Place k F} : v.comap (toAlgHom k B F) = w.comap (toAlgHom k B F) ↔ v ∈ orbit H w :=
  ⟨fun h => (exists_smul_eq_of_comap_eq H h.symm).imp fun γ e => Place.ext ((w.ring_smul γ).trans e),
    fun ⟨γ, h⟩ => h ▸ w.comap_smul γ⟩

variable [CharZero k]

theorem riemannHurwitz_log {s : Finset (Place k F)} (hs : ∀ γ : H, ∀ w ∈ s, γ • w ∈ s)
    (free : ∀ w ∉ s, stabilizer H w = ⊥) : (2 * genus k F - 2 + s.card : ℤ) =
      Nat.card H * (2 * genus k B - 2 + (Place.comap (toAlgHom k B F) '' s).ncard) := by
  classical
  obtain ⟨R, hR, h⟩ := riemannHurwitz k B F
  have mem (w : Place k F) : w.comap (toAlgHom k B F) ∈ s.image (Place.comap (toAlgHom k B F)) ↔ w ∈ s := by
    refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 h
    obtain ⟨γ, rfl⟩ := (comap_eq_comap B H).1 e.symm
    exact hs γ v hv
  have : R + ∑ w ∈ s, .single w 1 =
      Divisor.pullback (toAlgHom k B F) (∑ v ∈ s.image (Place.comap (toAlgHom k B F)), .single v 1) := by
    ext w
    rw [Divisor.pullback_apply]
    by_cases hw : w ∈ s <;>
      simp [-Finset.mem_image, Finsupp.single_apply, mem, hw, hR, ramificationIndex_eq_card_stabilizer H,
        stabilizer_ring, free]
  replace := congrArg Finsupp.degree this
  rw [Divisor.degree_pullback] at this
  simp only [map_add, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_one] at this
  rw [← Finset.coe_image, Set.ncard_coe_finset, IsGaloisGroup.card_eq_finrank H B F]
  linarith

variable [Finite H] (A : Type) [CommGroup A]

variable (k F H) in
theorem exists_generators [RiemannExistence] : ∃ x : Fin (genus k B) ⊕ Fin (genus k B) → H, ∀ χ : H →* A,
    (∀ w : Place k F, stabilizer H w ≤ χ.ker) → (∀ i, χ (x i) = 1) → χ = 1 := by
  let N := Subgroup.normalClosure {γ : H | ∃ w : Place k F, γ ∈ stabilizer H w}
  have onto := QuotientGroup.mk'_surjective N
  obtain ⟨a, b, -, h⟩ := exists_generators_of_unramified k B F H _ onto fun w γ h =>
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨w, (stabilizer_ring w).le h⟩)
  obtain ⟨x, hx⟩ := onto.comp_left (Sum.elim a b)
  rw [← Set.Sum.elim_range, ← hx] at h
  refine ⟨x, fun χ h₁ h₂ => ?_⟩
  have : QuotientGroup.lift N χ (Subgroup.normalClosure_le_normal fun γ ⟨w, h⟩ => h₁ w h) = 1 :=
    MonoidHom.eq_of_eqOn_dense h (Set.forall_mem_range.2 h₂)
  exact MonoidHom.ext fun γ => DFunLike.congr_fun this (γ : H ⧸ N)

variable {A}

theorem card_stabilizer_dvd_ord [FaithfulSMul H F] {w : Place k F} [IsCyclic (stabilizer H w)] {χ : H →* kˣ} {f : F}
    (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0) (h : stabilizer H w ≤ χ.ker) :
    ↑(Nat.card (stabilizer H w)) ∣ w.ord f := by
  let _ := IsCyclic.commGroup (α := stabilizer H w)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := stabilizer H w)
  obtain ⟨t, ht⟩ := w.exists_ord_eq_one
  have fixed := (stabilizer_ring w).ge γ.2
  rw [← hγ, orderOf_dvd_iff_zpow_eq_one]
  by_contra ne
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ k ne
  obtain ⟨u, hu, hu₀⟩ := exists_mem_eigenspace F ψ
  refine hψ (Units.ext ?_)
  rw [map_zpow, Units.val_zpow_eq_zpow_val, character_eq_zpow_ord hu hu₀ (γ := γ) fixed ht, zpow_comm,
    Subgroup.smul_def, ← character_eq_zpow_ord hf h₀ fixed ht, χ.mem_ker.1 (h γ.2)]
  simp

omit [CharZero k] [Finite H] in
theorem ramificationIndex_dvd_ord {χ : H →* kˣ} {f : F} (hf : f ∈ eigenspace F χ) {w : Place k F}
    (h : ∀ v ∉ orbit H w, ↑(Nat.card (stabilizer H v)) ∣ v.ord f) :
    ↑(w.ramificationIndex (toAlgHom k B F)) ∣ w.ord f := by
  let φ := toAlgHom k B F
  let D := kummerDivisor k B f
  have bound {D : Divisor k F} (h : ∀ v, 0 ≤ D v) : D w ≤ D.degree := by
    rw [← Finsupp.degree_single w (D w), ← sub_nonneg, ← map_sub]
    refine Divisor.degree_nonneg fun v => ?_
    obtain rfl | e := eq_or_ne w v
    exacts [by simp, by simpa [e] using h v]
  have h₁ := @bound (.pullback φ D - principalDivisor k f) fun v => sub_nonneg.2 (kummerDivisor_mem_Ico B hf v).1
  have h₂ := @bound (principalDivisor k f - .pullback φ (D - .single (w.comap φ) 1)) fun v => by
    rw [Finsupp.sub_apply, Divisor.pullback_apply, Finsupp.sub_apply, principalDivisor_apply]
    by_cases e : v.comap φ = w.comap φ
    · rw [← e, Finsupp.single_eq_same]
      linarith [(kummerDivisor_mem_Ico B hf v).2]
    obtain ⟨n, hn⟩ := h v (mt (comap_eq_comap B H).2 e)
    rw [← stabilizer_ring, ← ramificationIndex_eq_card_stabilizer (F := B)] at hn
    rw [Finsupp.single_eq_of_ne e, sub_zero, sub_nonneg, hn]
    exact mul_le_mul_of_nonneg_left ((kummerDivisor_le_iff hf v).2 hn.le) (Nat.cast_nonneg _)
  simp only [φ, D, map_sub, Finsupp.sub_apply, Divisor.pullback_apply, principalDivisor_apply, Finsupp.single_eq_same,
    Divisor.degree_pullback, degree_principalDivisor, Finsupp.degree_single] at h₁ h₂
  obtain ⟨h₃, h₄⟩ := kummerDivisor_mem_Ico B hf w
  have pos : (0 : ℤ) ≤ Module.finrank B F := Nat.cast_nonneg _
  have : (kummerDivisor k B f).degree < 1 := lt_of_mul_lt_mul_left (by linarith) pos
  exact ⟨_, h₃.antisymm (by nlinarith)⟩

theorem stabilizer_le_ker [Finite A] [FaithfulSMul H F] [∀ w : Place k F, IsCyclic (stabilizer H w)] {χ : H →* A}
    {w : Place k F} (h : ∀ v ∉ orbit H w, stabilizer H v ≤ χ.ker) : stabilizer H w ≤ χ.ker := fun γ hγ => by
  by_contra ne
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A k (a := χ γ) ne
  obtain ⟨B, _, _⟩ := exists_quotientCurve k F H
  obtain ⟨f, hf, h₀⟩ := exists_mem_eigenspace F (ψ.comp χ)
  have dvd := ramificationIndex_dvd_ord B hf (w := w) fun v hv =>
    card_stabilizer_dvd_ord hf h₀ fun δ hδ => by simp [χ.mem_ker.1 (h v hv hδ)]
  rw [← stabilizer_ring] at hγ
  exact hψ (character_eq_one_of_dvd_ord hf h₀ hγ dvd :)

end MainClauses.AnabelianReciprocity.Forms.Prym.VanishingCycles
