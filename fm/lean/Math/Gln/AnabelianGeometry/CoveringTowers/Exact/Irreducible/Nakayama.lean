import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.DualLattice

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Module MonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {P D : Type} [Group P] [AddCommGroup D]

theorem exists_fixed_ne_zero (hP : IsPGroup p P) [Module (ZMod p) D] [Finite D] [Nontrivial D]
    (r : Representation (ZMod p) P D) : ∃ d ≠ 0, ∀ a, r a d = d := by
  let := MulAction.compHom D r
  obtain ⟨d, hd, h⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    (by rw [natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; exact dvd_pow_self _ finrank_pos.ne')
    (a := 0) fun a => map_zero (r a)
  exact ⟨d, h.symm, hd⟩

variable [Module ℤ_[p] D] [Module.Finite ℤ_[p] D]

theorem exists_functional_sub_mem (hP : IsPGroup p P) (r : Representation ℤ_[p] P D)
    {U U' : Submodule (ZMod p) (D →+ ZMod p)} (hU : ∀ a, ∀ ℓ ∈ U, ℓ.comp (r a).toAddMonoidHom ∈ U)
    (hU' : ∀ a, ∀ ℓ ∈ U', ℓ.comp (r a).toAddMonoidHom ∈ U') (h : ¬ U' ≤ U) :
    ∃ ℓ ∈ U', ℓ ∉ U ∧ ∀ a, ℓ.comp (r a).toAddMonoidHom - ℓ ∈ U := by
  have := finite_addMonoidHom p D
  let r' : Representation (ZMod p) P U' :=
    { toFun a := ⟨⟨fun ℓ => ⟨_, hU' a⁻¹ ℓ ℓ.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp }
  let N := U.comap U'.subtype
  have : Nontrivial (U' ⧸ N) := Submodule.Quotient.nontrivial_iff.2 (mt Submodule.comap_subtype_eq_top.1 h)
  have : Finite (U' ⧸ N) := .of_surjective _ N.mkQ_surjective
  obtain ⟨ℓ, h₀, h₁⟩ := exists_fixed_ne_zero hP (r'.quotient N fun a ℓ hℓ => hU a⁻¹ ℓ hℓ)
  obtain ⟨ℓ, rfl⟩ := N.mkQ_surjective ℓ
  refine ⟨ℓ, ℓ.2, fun h => h₀ ((Submodule.Quotient.mk_eq_zero N).2 h), fun a => ?_⟩
  rw [← inv_inv a]
  exact (Submodule.Quotient.eq N).1 (h₁ a⁻¹)

theorem exists_functional_ne_zero {N : Submodule ℤ_[p] D} (h : N ≠ ⊤) :
    ∃ ℓ : D →+ ZMod p, ℓ ≠ 0 ∧ ∀ d ∈ N, ℓ d = 0 := by
  obtain ⟨N', hN', hle⟩ := (eq_top_or_exists_le_coatom N).resolve_left h
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hN')
  obtain rfl := IsLocalRing.eq_maximalIdeal hI
  obtain ⟨f⟩ : Nonempty (D ⧸ N' ≃+ ZMod p) := ⟨e.toAddEquiv.trans PadicInt.residueField.toAddEquiv⟩
  refine ⟨f.toAddMonoidHom.comp N'.mkQ.toAddMonoidHom, fun h => hN'.1 (eq_top_iff.2 fun d _ => ?_),
    fun d hd => by simpa using hle hd⟩
  simpa using DFunLike.congr_fun h d

theorem eq_top_of_forall_functional (hP : IsPGroup p P) (r : Representation ℤ_[p] P D)
    {N : Submodule ℤ_[p] D} (hN : ∀ a, ∀ d ∈ N, r a d ∈ N)
    (h : ∀ ℓ : D →+ ZMod p, (∀ a d, ℓ (r a d) = ℓ d) → (∀ d ∈ N, ℓ d = 0) → ℓ = 0) : N = ⊤ := by
  by_contra hne
  obtain ⟨ℓ, h₀, hℓ⟩ := exists_functional_ne_zero hne
  let U : Submodule (ZMod p) (D →+ ZMod p) :=
    { carrier := {ℓ | ∀ d ∈ N, ℓ d = 0}
      zero_mem' _ _ := rfl
      add_mem' h h' d hd := by simp [h d hd, h' d hd]
      smul_mem' _ _ h d hd := by simp [h d hd] }
  obtain ⟨y, hy, h₀, h₁⟩ := exists_functional_sub_mem hP r (U := ⊥) (U' := U) (by simp)
    (fun a ℓ hℓ d hd => hℓ _ (hN a d hd)) fun h => h₀ (h hℓ)
  exact h₀ (h y (fun a => DFunLike.congr_fun (sub_eq_zero.1 (h₁ a))) hy)

def residualAugmentation : MonoidAlgebra ℤ_[p] P →+* ZMod p :=
  PadicInt.toZMod.comp (lift ℤ_[p] ℤ_[p] P 1).toRingHom

theorem residualAugmentation_of (a : P) : residualAugmentation (of ℤ_[p] P a) = 1 := by
  simp [residualAugmentation]

theorem residualAugmentation_smul (c : ℤ_[p]) (x : MonoidAlgebra ℤ_[p] P) :
    residualAugmentation (c • x) = c.toZMod * residualAugmentation x :=
  functional_smul residualAugmentation.toAddMonoidHom c x

variable [Finite P] {B : Subalgebra ℤ_[p] (MonoidAlgebra ℤ_[p] P)}

theorem exists_functional_mul_right (hP : IsPGroup p P) (hB : B ≠ ⊤) :
    ∃ ℓ : MonoidAlgebra ℤ_[p] P →+ ZMod p, ℓ ≠ 0 ∧ ℓ 1 = 0 ∧
      ∀ x, ∀ b ∈ B, ℓ (x * b) = residualAugmentation b * ℓ x := by
  have := finite_addMonoidHom p (MonoidAlgebra ℤ_[p] P)
  let r : Representation ℤ_[p] P (MonoidAlgebra ℤ_[p] P) :=
    { toFun a := .mulRight _ (of ℤ_[p] P a⁻¹)
      map_one' := by rw [inv_one, map_one]; exact LinearMap.ext mul_one
      map_mul' _ _ := by rw [mul_inv_rev, map_mul]; exact LinearMap.ext fun _ => (mul_assoc ..).symm }
  obtain ⟨U, ⟨hU, hUB⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule (ZMod p) (MonoidAlgebra ℤ_[p] P →+ ZMod p))).has_min
    {U | (∀ a, ∀ ℓ ∈ U, ℓ.comp (r a).toAddMonoidHom ∈ U) ∧ ∀ ℓ ∈ U, (∀ b ∈ B, ℓ b = 0) → ℓ = 0}
    ⟨⊥, by simp, by simp⟩
  obtain ⟨ℓ₀, h₀, hℓ₀⟩ := exists_functional_ne_zero (N := B.toSubmodule) (mt Algebra.toSubmodule_eq_top.1 hB)
  obtain ⟨y, -, hy, hfix⟩ := exists_functional_sub_mem hP r hU (U' := ⊤) (by simp)
    fun h => h₀ (hUB _ (h trivial) hℓ₀)
  have key : ∀ a, ∀ ℓ ∈ U ⊔ ZMod p ∙ y, ℓ.comp (r a).toAddMonoidHom - ℓ ∈ U := fun a ℓ hℓ => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hℓ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    convert add_mem (sub_mem (hU a u hu) hu) (U.smul_mem c (hfix a)) using 1
    exact AddMonoidHom.ext fun x => by simp; ring
  obtain ⟨ℓ, hℓ, hℓB, h₀⟩ : ∃ ℓ ∈ U ⊔ ZMod p ∙ y, (∀ b ∈ B, ℓ b = 0) ∧ ℓ ≠ 0 := by
    by_contra! h
    exact hmax _ ⟨fun a ℓ hℓ => (Submodule.sub_mem_iff_left _ hℓ).1 (Submodule.mem_sup_left (key a ℓ hℓ)), h⟩
      (Submodule.lt_sup_iff_notMem.2 hy)
  have hmem : ∀ b, ℓ.comp (.mulRight b) - residualAugmentation b • ℓ ∈ U := fun b => by
    induction b using MonoidAlgebra.induction_on with
    | of a => rw [residualAugmentation_of, one_smul, ← inv_inv a]; exact key a⁻¹ ℓ hℓ
    | add b b' h h' =>
      convert add_mem h h' using 1
      exact AddMonoidHom.ext fun x => by simp [mul_add]; ring
    | smul c b h =>
      convert U.smul_mem c.toZMod h using 1
      exact AddMonoidHom.ext fun x => by simp [functional_smul, residualAugmentation_smul]; ring
  exact ⟨ℓ, h₀, hℓB 1 B.one_mem, fun x b hb => DFunLike.congr_fun (sub_eq_zero.1 (hUB _ (hmem b)
    fun b' hb' => by simp [hℓB _ hb', hℓB _ (mul_mem hb' hb)])) x⟩

theorem exists_tangent (hP : IsPGroup p P) (hB : B ≠ ⊤) :
    ∃ δ : MonoidAlgebra ℤ_[p] P →+ ZMod p, (∃ a, δ (of ℤ_[p] P a) ≠ 0) ∧ (∀ b ∈ B, δ b = 0) ∧
      ∀ a x, δ (of ℤ_[p] P a * x) = δ x + δ (of ℤ_[p] P a) * residualAugmentation x := by
  obtain ⟨ℓ, h₀, h₁, hℓ⟩ := exists_functional_mul_right hP hB
  let ε : MonoidAlgebra ℤ_[p] P →+ ZMod p := residualAugmentation.toAddMonoidHom
  have hε : ∀ x, ε x = residualAugmentation x := fun _ => rfl
  let U : Submodule (ZMod p) (MonoidAlgebra ℤ_[p] P →+ ZMod p) :=
    { carrier := {ℓ | ∀ x, ∀ b ∈ B, ℓ (x * b) = residualAugmentation b * ℓ x}
      zero_mem' := by simp
      add_mem' h h' x b hb := by simp [h x b hb, h' x b hb, mul_add]
      smul_mem' _ _ h x b hb := by simp [h x b hb, mul_left_comm] }
  obtain ⟨r, hr⟩ : ∃ r : Representation ℤ_[p] P (MonoidAlgebra ℤ_[p] P), ∀ a x, r a x = of ℤ_[p] P a * x :=
    ⟨(Algebra.lmul ℤ_[p] _).toMonoidHom.comp (of ℤ_[p] P), fun _ _ => rfl⟩
  have hspan : ∀ y, y ∈ ZMod p ∙ ε ↔ ∀ x, y x = y 1 * residualAugmentation x := fun y =>
    Submodule.mem_span_singleton.trans ⟨by rintro ⟨c, rfl⟩; simp [hε],
      fun h => ⟨y 1, AddMonoidHom.ext fun x => (h x).symm⟩⟩
  obtain ⟨y, hyU, hy, hfix⟩ := exists_functional_sub_mem hP r (U := ZMod p ∙ ε) (U' := U)
    (fun a y hy => (hspan _).2 fun x => by
      change y (r a x) = y (r a 1) * _
      rw [(hspan y).1 hy (r a x), (hspan y).1 hy (r a 1), hr, hr, mul_one, map_mul, mul_assoc])
    (fun a y hy x b hb => by
      change y (r a _) = _ * y (r a x)
      rw [hr, hr, ← mul_assoc, hy _ b hb])
    fun h => h₀ (AddMonoidHom.ext fun x => by rw [(hspan ℓ).1 (h hℓ), h₁, zero_mul]; rfl)
  refine ⟨y - y 1 • ε, ?_, fun b hb => ?_, fun a x => ?_⟩
  · by_contra! h
    refine hy ((hspan y).2 fun x => sub_eq_zero.1 (?_ : (y - y 1 • ε) x = 0))
    induction x using MonoidAlgebra.induction_on with
    | of a => exact h a
    | add _ _ h h' => rw [map_add, h, h', add_zero]
    | smul _ _ h => rw [functional_smul, h, mul_zero]
  · simpa [hε, sub_eq_zero, mul_comm] using hyU 1 b hb
  · have h : y (r a x) - y x = (y (r a 1) - y 1) * _ := (hspan _).1 (hfix a) x
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hε, map_mul, residualAugmentation_of, hr,
      mul_one, smul_eq_mul] at h ⊢
    linear_combination h

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
