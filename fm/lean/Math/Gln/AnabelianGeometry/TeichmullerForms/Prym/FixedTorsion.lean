import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic
import Gln.AnabelianGeometry.TeichmullerForms.Prym.ConstantExtension
import Gln.AnabelianGeometry.TeichmullerForms.Prym.OpenSubgroups
import Gln.AnabelianGeometry.TeichmullerForms.Prym.TorsionClasses

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Moduli
open scoped Pointwise

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}}

namespace FixedTorsion
variable {n : ℕ} [NeZero n]

theorem exists_eq_mul_pow {F ι : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]
    (card : Nat.card ι = n ^ (2 * genus ℂ F)) {b : ι → F} (hb₀ : ∀ i, b i ≠ 0)
    (hb : ∀ i (v : Place ℂ F), ↑n ∣ v.ord (b i)) (distinct : ∀ i j h, b i = b j * h ^ n → i = j) {f : F}
    (hf₀ : f ≠ 0) (hf : ∀ v : Place ℂ F, ↑n ∣ v.ord f) : ∃ i h, f = b i * h ^ n := by
  let root (u : F) (hu : ∀ v : Place ℂ F, ↑n ∣ v.ord u) :
      {c : Divisor ℂ F ⧸ principalDivisors ℂ F | n • c = 0} :=
    ⟨QuotientAddGroup.mk ((principalDivisor ℂ u).mapRange (· / (n : ℤ)) (Int.zero_ediv _)),
      (QuotientAddGroup.eq_zero_iff _).2 <| by
        convert principalDivisor_mem (k := ℂ) u
        exact Finsupp.ext fun v => Int.mul_ediv_cancel' (hu v)⟩
  have key {u} (hu) (hu₀ : u ≠ 0) {i} (h : root (b i) (hb i) = root u hu) : ∃ h, u = b i * h ^ n := by
    obtain ⟨t, ht₀, ht⟩ := QuotientAddGroup.eq.1 (congrArg Subtype.val h)
    have h₀ := mul_ne_zero (hb₀ i) (pow_ne_zero n ht₀)
    obtain ⟨c, hc⟩ := Submodule.mem_one.1 <| (sections_zero (k := ℂ)).le <|
      (mem_sections (f := u * (b i * t ^ n)⁻¹)).2 <| .inr fun v => by
        rw [v.ord_mul hu₀ (inv_ne_zero h₀), v.ord_inv, v.ord_mul (hb₀ i) (pow_ne_zero n ht₀), v.ord_pow,
          ← principalDivisor_apply t, ht]
        simp [mul_add, Int.mul_ediv_cancel' (hu v), Int.mul_ediv_cancel' (hb i v)]
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos n)
    exact ⟨algebraMap ℂ F c * t, by rw [mul_pow, mul_left_comm, ← map_pow, hc, inv_mul_cancel_right₀ h₀]⟩
  have injective : Function.Injective fun i => root (b i) (hb i) := fun i j h =>
    (key (hb i) (hb₀ i) h.symm).elim (distinct i j)
  have := Nat.finite_of_card_ne_zero ((TorsionClasses.card_torsion F n).trans_ne (NeZero.ne _))
  obtain ⟨i, hi⟩ := (injective.bijective_of_nat_card_le (by rw [TorsionClasses.card_torsion, card])).2 (root f hf)
  exact ⟨i, key hf hf₀ hi⟩

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (X : ProCurve K g P) {N : OpenNormalSubgroup P}

theorem smul_inclusion (b : (X.level N).F) : ∀ γ ∈ N, γ • X.inclusion N b = X.inclusion N b :=
  (X.mem_range_inclusion N).1 ⟨b, rfl⟩

theorem mem_eigenspace_one {u : X.E} :
    u ∈ eigenspace X.E (1 : N.toSubgroup →* Kˣ) ↔ ∃ b, X.inclusion N b = u := by
  rw [← AlgHom.mem_range, X.mem_range_inclusion, mem_eigenspace, Subtype.forall]
  exact forall₂_congr fun _ _ => by simp

theorem exists_corestriction {B : Type} [Field B] (φ : B →+* X.E) (h : ∀ b, ∀ γ ∈ N, γ • φ b = φ b) :
    ∃ ψ : B →+* (X.level N).F, ∀ b, X.inclusion N (ψ b) = φ b :=
  let e := AlgEquiv.ofInjectiveField (X.inclusion N)
  ⟨.comp e.symm.toRingHom (φ.codRestrict (X.inclusion N).range fun b => (X.mem_range_inclusion N).2 (h b)),
    fun _ => congrArg Subtype.val (e.apply_symm_apply _)⟩

variable (N) in
theorem exists_restriction (ε : X.E ≃+* X.E) (h : ∀ (γ : P) y, ε (γ • y) = γ • ε y) :
    ∃ e : (X.level N).F ≃+* (X.level N).F, ∀ b, X.inclusion N (e b) = ε (X.inclusion N b) := by
  obtain ⟨e, he⟩ := exists_corestriction X (N := N) (ε.toRingHom.comp (X.inclusion N).toRingHom)
    fun b γ hγ => (h ..).symm.trans (congrArg ε (smul_inclusion X b γ hγ))
  refine ⟨.ofBijective e ⟨e.injective, fun b => ?_⟩, he⟩
  obtain ⟨a, ha⟩ := (X.mem_range_inclusion N (y := ε.symm (X.inclusion N b))).2 fun γ hγ =>
    ε.injective (by simp [h, smul_inclusion X b γ hγ])
  exact ⟨a, (X.inclusion N).injective ((he a).trans (ε.eq_symm_apply.1 ha))⟩

omit [NeZero n] in
theorem exists_eigenfunction {χ : N.toSubgroup →* Kˣ} (hχ : IsLocallyConstant χ)
    (hn : ∀ γ, (χ γ : K) ^ n = 1) : ∃ u ∈ eigenspace X.E χ, u ≠ 0 ∧
      ∃ b, X.inclusion N b = u ^ n ∧ ∀ v : Place K (X.level N).F, ↑n ∣ v.ord b := by
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (N.isOpen.isOpenMap_subtype_val _ (hχ.isOpen_fiber 1)) ⟨(1 : N.toSubgroup), map_one χ, rfl⟩
  let H := N.toSubgroup.map (Deck.mk M)
  obtain ⟨χ', hχ'⟩ : ∃ χ' : H →* Kˣ, ∀ γ, χ' ((Deck.mk M).subgroupMap _ γ) = χ γ :=
    ⟨MonoidHom.liftOfSurjective _ ((Deck.mk M).subgroupMap_surjective _) ⟨χ, fun γ hγ =>
      Subtype.val_injective.mem_set_image.1 (hM ((QuotientGroup.eq_one_iff γ.1).1 (congrArg Subtype.val hγ)))⟩,
      fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩
  obtain ⟨j, hj⟩ : ∃ j : (X.level N).F →+* (X.level M).F, ∀ b, X.inclusion M (j b) = X.inclusion N b :=
    exists_corestriction X (X.inclusion N).toRingHom fun b γ hγ =>
      smul_inclusion X b γ (Subtype.coe_image_subset _ _ (hM hγ))
  have injective : Function.Injective (X.inclusion M) := (X.inclusion M).injective
  have free (w : Place K (X.level M).F) : MulAction.stabilizer H w.ring = ⊥ :=
    bot_unique fun γ h => Subtype.ext ((X.level M).free w γ h)
  have faithful : FaithfulSMul H (X.level M).F := faithfulSMul_iff.2 fun γ hγ =>
    (free (Classical.arbitrary _)).le <| SetLike.ext fun f =>
      (ValuationSubring.mem_smul_pointwise_iff_exists γ f _).trans (by simp [hγ])
  let _ := j.toAlgebra
  have : IsScalarTower K (X.level N).F (X.level M).F :=
    .of_algebraMap_eq fun c => injective (.trans (by simp) (hj _).symm)
  have : IsGaloisGroup H (X.level N).F (X.level M).F := by
    refine ⟨faithful, ⟨?_⟩, ⟨fun f hf => ?_⟩⟩
    · rintro ⟨_, γ, hγ, rfl⟩ b f
      refine (smul_mul' (Deck.mk M γ) (j b) f).trans (congrArg (· * _) (injective ?_))
      rw [X.inclusion_smul, hj, smul_inclusion X b γ hγ]
    · obtain ⟨b, hb⟩ := (X.mem_range_inclusion N).2 fun γ hγ =>
        (X.inclusion_smul M γ f).symm.trans (congrArg _ (hf ⟨_, γ, hγ, rfl⟩))
      exact ⟨b, injective ((hj b).trans hb)⟩
  obtain ⟨u, hu, hu₀⟩ := exists_mem_eigenspace (X.level M).F χ'
  replace hu (γ : N.toSubgroup) : γ • X.inclusion M u = algebraMap K _ (χ γ) * X.inclusion M u := by
    rw [← (X.inclusion M).commutes, ← map_mul, ← hχ', ← mem_eigenspace.1 hu]
    exact (X.inclusion_smul M γ u).symm
  obtain ⟨b, hb⟩ := (mem_eigenspace_one X (N := N) (u := X.inclusion M u ^ n)).1 <| mem_eigenspace.2 fun γ => by
    rw [smul_pow', hu, mul_pow, ← map_pow, hn]
    rfl
  refine ⟨_, mem_eigenspace.2 hu, (map_ne_zero _).2 hu₀, b, hb,
    (Place.comap_surjective (IsScalarTower.toAlgHom K _ (X.level M).F)).forall.2 fun w => ⟨w.ord u, ?_⟩⟩
  have : algebraMap _ _ b = u ^ n := injective ((hj b).trans (by rw [hb, map_pow]))
  rw [← w.ord_pow, ← this, w.ord_algebraMap_eq_mul, ramificationIndex_eq_one_of_stabilizer _ (free w),
    Nat.cast_one, one_mul]

omit [CharZero K] in
theorem character_eq_of_pow_eq {E H : Type} [Field E] [Algebra K E] [Group H] [MulSemiringAction H E]
    [SMulCommClass H K E] {χ ψ : H →* Kˣ} {u t : E} (hu : u ∈ eigenspace E χ) (ht : t ∈ eigenspace E ψ)
    (hu₀ : u ≠ 0) (h : t ^ n = u ^ n) : χ = ψ := by
  obtain ⟨c, hc⟩ := not_not.1 <| mt (transcendental_iff_notMem_range (k := K) (x := t / u)).2 <| not_not.2 <|
    IsAlgebraic.of_pow (NeZero.pos n) (by simpa [div_pow, h, hu₀] using isAlgebraic_one)
  refine eq_of_mem_eigenspace ?_ ht (ne_zero_pow (NeZero.ne n) (h ▸ pow_ne_zero n hu₀))
  simpa [Algebra.smul_def, hc, hu₀] using Submodule.smul_mem _ c hu

theorem exists_eq_eigenfunction_pow {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] [Algebra K ℂ]
    [Algebra K F] [Algebra (X.level N).F F] [IsScalarTower K ℂ F] [IsScalarTower K (X.level N).F F]
    (top : IntermediateField.adjoin ℂ (Set.range (algebraMap (X.level N).F F)) = ⊤) {g' : ℕ}
    (hg : genus ℂ F = g') {π : N.toSubgroup →* Multiplicative (Fin (2 * g') → ZMod n)} (hπ : IsLocallyConstant π)
    (onto : Function.Surjective π) {f : F} (hf₀ : f ≠ 0) (hf : ∀ v : Place ℂ F, ↑n ∣ v.ord f) :
    ∃ χ : N.toSubgroup →* Kˣ, (∀ γ, (χ γ : K) ^ n = 1) ∧ ∃ u ∈ eigenspace X.E χ, u ≠ 0 ∧
      ∃ b, X.inclusion N b = u ^ n ∧ ∃ h, f = algebraMap _ F b * h ^ n := by
  have pow (χ : _ →* Kˣ) (γ) : (χ.comp π γ : K) ^ n = 1 := by
    have : π γ ^ n = 1 := by ext; simp
    rw [← Units.val_pow_eq_pow_val, χ.comp_apply, ← map_pow, this, map_one, Units.val_one]
  choose u hu hu₀ b hb dvd using fun χ : _ →* Kˣ => exists_eigenfunction X (χ := χ.comp π) (hπ.comp χ) (pow χ)
  have hb₀ (χ) : b χ ≠ 0 := (map_ne_zero (X.inclusion N)).1 (hb χ ▸ pow_ne_zero n (hu₀ χ))
  refine (exists_eq_mul_pow ?_ (fun χ => (map_ne_zero _).2 (hb₀ χ))
    (fun χ => ConstantExtension.dvd_ord_algebraMap K (dvd χ)) (fun χ ψ h eq => ?_) hf₀ hf).elim
    fun χ h => ⟨_, pow χ, _, hu χ, hu₀ χ, _, hb χ, h⟩
  · rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    simp [hg]
  obtain ⟨h, rfl⟩ := ConstantExtension.exists_eq_of_isIntegral K top (f := h) <| .of_pow (NeZero.pos n) <| by
    simpa [eq, hb₀] using isIntegral_algebraMap (A := F) (x := b χ / b ψ)
  rw [← map_pow, ← map_mul, (RingHom.injective _).eq_iff] at eq
  refine (MonoidHom.cancel_right onto).1 <| (character_eq_of_pow_eq (n := n) (hu χ)
    (mul_mem_eigenspace (hu ψ) ((mem_eigenspace_one X).2 ⟨h, rfl⟩)) (hu₀ χ) ?_).trans (mul_one _)
  rw [← hb, eq, map_mul, hb, map_pow, mul_pow]

end FixedTorsion

open FixedTorsion in
theorem exists_equiv_fixing_torsion (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (X : ProCurve K g P) {N : OpenNormalSubgroup P}
    (η : K →+* ℂ) {C : GaloisCurve ℂ g (Deck N)} (hC : (X.level N).MapsTo η C)
    (σ : ℂ ≃+* ℂ) (σ₀ : K ≃+* K) (hσ : ∀ c, σ (η c) = η (σ₀ c))
    (hμ : ∀ (ζ : ℂ) (r : ℕ), ζ ^ p ^ r = 1 → σ ζ = ζ) (hX : X.Induces X (.refl P) σ₀) :
    ∃ ε : C.F ≃+* C.F, (∀ c, ε (algebraMap ℂ _ c) = algebraMap ℂ _ (σ c)) ∧
      (∀ (γ : Deck N) f, ε (γ • f) = γ • ε f) ∧
      ∀ (r : ℕ) (f : C.F), (∀ v : Place ℂ C.F, (p : ℤ) ^ r ∣ v.ord f) → ∃ h, ε f = f * h ^ p ^ r := by
  obtain ⟨⟨ι, hι, equivariant, top⟩, ε₀, hε₀, commutes⟩ := And.intro hC hX
  change ∀ (γ : P) y, ε₀ (γ • y) = γ • ε₀ y at commutes
  algebraize [η, ι, (algebraMap ℂ C.F).comp η]
  have : IsScalarTower K (X.level N).F C.F := .of_algebraMap_eq fun c => (hι c).symm
  have injective : Function.Injective (X.inclusion N) := (X.inclusion N).injective
  obtain ⟨e, he⟩ := exists_restriction X N ε₀ commutes
  obtain ⟨ε, hε, hεe : ∀ b, ε (ι b) = ι (e b)⟩ := ConstantExtension.exists_ringEquiv K (e := e) top hσ
    fun c => injective (by simp [he, hε₀])
  refine ⟨ε, hε, fun γ => ?_, fun r f hf => ?_⟩
  · let τ := MulSemiringAction.toRingHom _ C.F γ
    refine DFunLike.congr_fun (ConstantExtension.ringHom_ext (B := (X.level N).F) (φ := ε.toRingHom.comp τ)
      (ψ := τ.comp ε.toRingHom) top (by simp [τ, hε]) fun b => (?_ : ε (γ • ι b) = γ • ε (ι b)))
    obtain ⟨γ, rfl⟩ : ∃ δ, Deck.mk N δ = γ := QuotientGroup.mk'_surjective _ γ
    simp only [← equivariant, hεe]
    exact congrArg ι (injective (by simp only [he, X.inclusion_smul, commutes]))
  obtain rfl | hf₀ := eq_or_ne f 0
  · simp
  have hg' : genus ℂ C.F = N.index * (g - 1) + 1 := by
    zify [one_le_two.trans hg]
    exact eq_add_of_sub_eq C.genus_eq
  obtain ⟨π, hπ, onto⟩ := exists_homology_openSubgroup (by omega) hP N.toOpenSubgroup r
  obtain ⟨χ, hχ, u, hu, hu₀, b, hb, h, rfl : f = ι b * _⟩ :=
    exists_eq_eigenfunction_pow X top hg' hπ onto hf₀ (mod_cast hf)
  have fixed (γ) : σ₀ (χ γ) = χ γ := η.injective <| (hσ _).symm.trans <| hμ _ r (by rw [← map_pow, hχ, map_one])
  have : ε₀ u ∈ eigenspace X.E χ := mem_eigenspace.2 fun γ => by
    rw [← fixed, ← hε₀, ← map_mul, ← mem_eigenspace.1 hu]
    exact (commutes γ u).symm
  obtain ⟨a, ha⟩ := (mem_eigenspace_one X).1 (mul_inv_cancel χ ▸ mul_mem_eigenspace this (inv_mem_eigenspace hu))
  have : e b = b * a ^ p ^ r := injective (by simp [he, hb, ha, mul_pow, field])
  refine ⟨ι a * ε h / h, ?_⟩
  have h₀ := right_ne_zero_of_mul hf₀
  simp only [map_mul, map_pow, hεe, this, div_pow, mul_pow]
  field_simp

end MainClauses.AnabelianReciprocity.Forms.Prym
