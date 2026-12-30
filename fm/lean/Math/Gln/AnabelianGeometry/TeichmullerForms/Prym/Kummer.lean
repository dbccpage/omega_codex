import Gln.AnabelianGeometry.TeichmullerForms.Prym.Multiplication
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Values

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Module MulAction WithZero
open IsScalarTower (toAlgHom)
open RiemannSurface (eval_algebraMap eval_mul)
open scoped Pointwise

variable {k B F H : Type*} [Field k] [Field B] [Field F] [Algebra k F] [Algebra B F] [Group H]
  [MulSemiringAction H F] [SMulCommClass H k F] {χ ψ : H →* kˣ} {f u t : F} {γ : H}

variable (F) in
def eigenspace (χ : H →* kˣ) : Submodule k F :=
  ⨅ γ : H, Module.End.eigenspace (DistribSMul.toLinearMap k F γ) (χ γ)

theorem mem_eigenspace : f ∈ eigenspace F χ ↔ ∀ γ : H, γ • f = algebraMap k F (χ γ) * f := by
  simp [eigenspace, Algebra.smul_def]

theorem mul_mem_eigenspace (hf : f ∈ eigenspace F χ) (hu : u ∈ eigenspace F ψ) :
    f * u ∈ eigenspace F (χ * ψ) := by
  simp_all [mem_eigenspace, mul_mul_mul_comm]

theorem inv_mem_eigenspace (hf : f ∈ eigenspace F χ) : f⁻¹ ∈ eigenspace F χ⁻¹ := by
  simp_all [mem_eigenspace, mul_comm]

theorem eq_of_mem_eigenspace (hχ : f ∈ eigenspace F χ) (hψ : f ∈ eigenspace F ψ) (h₀ : f ≠ 0) :
    χ = ψ := by
  ext γ
  simpa [h₀] using (mem_eigenspace.1 hχ γ).symm.trans (mem_eigenspace.1 hψ γ)

variable (F) in
theorem exists_mem_eigenspace [Finite H] [FaithfulSMul H F] (χ : H →* kˣ) :
    ∃ f ∈ eigenspace F χ, f ≠ 0 := by
  have := Fintype.ofFinite H
  obtain ⟨z, hz⟩ : ∃ z : F, ∑ γ : H, algebraMap k F (χ γ⁻¹) * γ • z ≠ 0 := by
    by_contra! h
    have hi := (linearIndependent_monoidHom F F).comp (MulDistribMulAction.toMonoidHom (M := H) F)
      fun _ _ h => eq_of_smul_eq_smul (DFunLike.congr_fun h)
    simpa using Fintype.linearIndependent_iff.1 hi (fun γ => algebraMap k F (χ γ⁻¹))
      (funext fun z => by simpa using h z) 1
  refine ⟨_, mem_eigenspace.2 fun γ => ?_, hz⟩
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (.mulLeft γ) _ _ fun δ => ?_
  rw [smul_mul', smul_algebraMap]
  simp [mul_smul, field]

variable (B) in
theorem mem_eigenspace_iff_exists [IsGaloisGroup H B F] (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0) :
    u ∈ eigenspace F χ ↔ ∃ a : B, f * algebraMap B F a = u := by
  refine ⟨fun hu => ?_, by rintro ⟨a, rfl⟩; simp_all [mem_eigenspace, mul_assoc]⟩
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := B) (G := H) (f⁻¹ * u) fun γ => by
    simpa using mem_eigenspace.1 (mul_mem_eigenspace (inv_mem_eigenspace hf) hu) γ
  exact ⟨a, by simp [ha, h₀]⟩

variable [IsFunctionField k F] {w : Place k F}

variable (k F H) in
theorem exists_quotientCurve [Finite H] [FaithfulSMul H F] :
    ∃ B : IntermediateField k F, IsFunctionField k B ∧ IsGaloisGroup H B F := by
  let B : IntermediateField k F := FixedPoints.intermediateField H
  have h : IsGaloisGroup H B F := IsGaloisGroup.fixedPoints H F
  have := IsGaloisGroup.finiteDimensional H B F
  exact ⟨B, .of_isAlgebraic k B F, h⟩

theorem smul_ord_of_mem_eigenspace (hf : f ∈ eigenspace F χ) (γ : H) (w : Place k F) :
    (γ • w).ord f = w.ord f := by
  rw [Place.smul_ord, mem_eigenspace.1 hf, Place.ord, Place.ord, map_mul,
    Valuation.IsTrivialOn.eq_one _ (Units.ne_zero _), one_mul]

theorem valuation_smul_of_mem_stabilizer (hγ : γ ∈ stabilizer H w.ring) (f : F) :
    w.valuation (γ • f) = w.valuation f := by
  have := w.smul_ord γ (γ • f)
  rw [Place.ext ((w.ring_smul γ).trans hγ), inv_smul_smul] at this
  by_cases hf : f = 0 <;> simp [Place.valuation_eq_exp, smul_eq_zero_iff_eq, hf, this]

variable (k F) in
def principalDivisors : AddSubgroup (Divisor k F) where
  carrier := {D | ∃ f : F, f ≠ 0 ∧ principalDivisor k f = D}
  zero_mem' := ⟨1, one_ne_zero, by ext; simp [Place.ord]⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨u, hu, rfl⟩
    exact ⟨f * u, mul_ne_zero hf hu, Finsupp.ext fun v => v.ord_mul hf hu⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f⁻¹, inv_ne_zero hf, Finsupp.ext fun v => v.ord_inv f⟩

theorem principalDivisor_mem (f : F) : principalDivisor k f ∈ principalDivisors k F := by
  obtain rfl | hf := eq_or_ne f 0
  exacts [⟨1, one_ne_zero, by ext; simp [Place.ord]⟩, ⟨f, hf, rfl⟩]

variable [IsAlgClosed k]

def eigendifferentials [CharZero k] (x : F) (χ : H →* kˣ) : Submodule k F :=
  sections (canonicalDivisor k x) ⊓ eigenspace F χ

theorem eval_smul_div (hγ : γ ∈ stabilizer H w.ring) (ht : w.ord t = 1) (hf : f ≠ 0) :
    w.eval (γ • f / f) = w.eval (γ • t / t) ^ w.ord f := by
  have hv := valuation_smul_of_mem_stabilizer hγ
  have hmem (u : F) : γ • u / u ∈ w.ring := by
    rw [← w.valuation_le_one_iff, map_div₀, hv]
    exact div_self_le_one _
  let c : F →*₀ k :=
    { toFun u := w.eval (γ • u / u)
      map_zero' := by simp
      map_one' := by simp
      map_mul' a b := by rw [smul_mul', mul_div_mul_comm, eval_mul (hmem a) (hmem b)] }
  have hc (u : F) (hu : w.valuation u = 1) : c u = 1 := by
    obtain ⟨a, ha, -⟩ := w.existsUnique_value (w.valuation_le_one_iff.1 hu.le)
    refine (w.eval_eq_iff (hmem u)).2 ?_
    rw [map_one, div_sub_one (by rintro rfl; simp at hu), map_div₀, hu, div_one]
    simpa [smul_sub] using w.valuation.map_sub_lt ((hv _).trans_lt ha) ha
  have := hc (f / t ^ w.ord f) <| by
    rw [map_div₀, map_zpow₀, w.valuation_eq_exp hf,
      w.valuation_eq_exp (w.ne_zero_of_ord_ne_zero (ne_zero_of_eq_one ht)), ht, ← exp_zsmul]
    simp
  rw [map_div₀, map_zpow₀] at this
  exact eq_of_div_eq_one this

theorem character_eq_zpow_ord (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0) (hγ : γ ∈ stabilizer H w.ring)
    (ht : w.ord t = 1) : χ γ = w.eval (γ • t / t) ^ w.ord f := by
  rw [← eval_smul_div hγ ht h₀, mem_eigenspace.1 hf, mul_div_cancel_right₀ _ h₀, eval_algebraMap]

variable [Algebra k B] [IsScalarTower k B F] [IsFunctionField k B] [IsGaloisGroup H B F]

omit [IsAlgClosed k] in
theorem ramificationIndex_smul (γ : H) (w : Place k F) :
    (γ • w).ramificationIndex (toAlgHom k B F) = w.ramificationIndex (toAlgHom k B F) := by
  simp [Place.ramificationIndex, Place.comap_smul, Place.smul_ord]

theorem character_eq_one_of_dvd_ord (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0)
    (hγ : γ ∈ stabilizer H w.ring) (h : ↑(w.ramificationIndex (toAlgHom k B F)) ∣ w.ord f) : χ γ = 1 := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨t, ht⟩ := w.exists_ord_eq_one
  obtain ⟨a, ha⟩ := (w.comap (toAlgHom k B F)).exists_ord_eq_one
  have := character_eq_zpow_ord (χ := 1) (f := algebraMap B F a) (by simp [mem_eigenspace])
    (by simpa using Place.ne_zero_of_ord_ne_zero _ (ne_zero_of_eq_one ha)) hγ ht
  rw [w.ord_algebraMap_eq_mul, ha, mul_one] at this
  rw [Units.ext_iff, character_eq_zpow_ord hf h₀ hγ ht, hn, zpow_mul, ← this]
  simp

omit [IsAlgClosed k] in
theorem sections_inf_eigenspace (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0) {G : Divisor k F} {D : Divisor k B}
    (h : ∀ w, G w + w.ord f - Divisor.pullback (toAlgHom k B F) D w ∈
      Set.Ico 0 (w.ramificationIndex (toAlgHom k B F) : ℤ)) :
    sections G ⊓ eigenspace F χ = (k ∙ f) * (sections D).map (toAlgHom k B F).toLinearMap := by
  have (a : B) : f * algebraMap B F a ∈ sections G ↔ a ∈ sections D := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    rw [mem_sections, mem_sections, (Place.comap_surjective (toAlgHom k B F)).forall]
    refine or_congr (by simp [h₀]) (forall_congr' fun w => ?_)
    obtain ⟨h₁, h₂⟩ := h w
    rw [Divisor.pullback_apply] at h₁ h₂
    rw [w.ord_mul h₀ (by simpa), w.ord_algebraMap_eq_mul]
    constructor <;> intro <;> nlinarith
  ext u
  simp only [Submodule.mem_inf, mem_eigenspace_iff_exists B hf h₀, Submodule.mem_span_singleton_mul]
  exact ⟨fun ⟨hu, a, ha⟩ => ⟨_, ⟨a, (this a).1 (ha ▸ hu), rfl⟩, ha⟩,
    by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨(this a).2 ha, a, rfl⟩⟩

omit [IsAlgClosed k] in
theorem sections_inf_eigenspace_one {G : Divisor k F} {D : Divisor k B}
    (h : ∀ w, G w - Divisor.pullback (toAlgHom k B F) D w ∈
      Set.Ico 0 (w.ramificationIndex (toAlgHom k B F) : ℤ)) :
    sections G ⊓ eigenspace F (1 : H →* kˣ) = (sections D).map (toAlgHom k B F).toLinearMap := by
  rw [sections_inf_eigenspace (D := D) (by simp [mem_eigenspace]) one_ne_zero
    (by simpa [Place.ord] using h), ← Submodule.one_eq_span, one_mul]

variable (k B) in
def kummerDivisor (f : F) : Divisor k B :=
  let s := Function.surjInv (Place.comap_surjective (toAlgHom k B F))
  .ofSupportFinite (fun v => ⌈((s v).ord f / (s v).ramificationIndex (toAlgHom k B F) : ℚ)⌉) <|
    ((Place.finite_ord_ne_zero k f).preimage (f := s) (Function.injective_surjInv _).injOn).subset
      fun v hv h => hv (by simp [h])

omit [IsAlgClosed k] in
theorem kummerDivisor_le_iff (hf : f ∈ eigenspace F χ) (w : Place k F) {n : ℤ} :
    kummerDivisor k B f (w.comap (toAlgHom k B F)) ≤ n ↔
      w.ord f ≤ w.ramificationIndex (toAlgHom k B F) * n := by
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_comap_eq H
    (Function.surjInv_eq (Place.comap_surjective (toAlgHom k B F)) (w.comap (toAlgHom k B F))).symm
  refine (Int.ceil_le (α := ℚ)).trans ?_
  rw [← Place.ext ((w.ring_smul γ).trans hγ), ramificationIndex_smul, smul_ord_of_mem_eigenspace hf,
    div_le_iff₀' (mod_cast w.ramificationIndex_pos _)]
  norm_cast

omit [IsAlgClosed k] in
variable (B) in
theorem kummerDivisor_mem_Ico (hf : f ∈ eigenspace F χ) (w : Place k F) :
    w.ramificationIndex (toAlgHom k B F) * kummerDivisor k B f (w.comap (toAlgHom k B F)) ∈
      Set.Ico (w.ord f) (w.ord f + w.ramificationIndex (toAlgHom k B F)) :=
  ⟨(kummerDivisor_le_iff hf w).1 le_rfl,
    by linarith [lt_imp_lt_of_le_imp_le (kummerDivisor_le_iff (B := B) hf w).2 (sub_one_lt _)]⟩

theorem eigendifferentials_eq [CharZero k] (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0) {x : B}
    (hx : Transcendental k x) : eigendifferentials (algebraMap B F x) χ =
      (k ∙ f) * (sections (canonicalDivisor k x + kummerDivisor k B f)).map (toAlgHom k B F).toLinearMap := by
  refine sections_inf_eigenspace hf h₀ fun w => ?_
  obtain ⟨h₁, h₂⟩ := kummerDivisor_mem_Ico B hf w
  have : canonicalDivisor k (algebraMap B F x) w + 1 = _ := canonicalDivisor_map (toAlgHom k B F) hx w
  rw [Divisor.pullback_apply, Finsupp.add_apply]
  constructor <;> linarith

theorem eigendifferentials_mul_inv [CharZero k] (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0) {x : B}
    (hx : Transcendental k x) :
    eigendifferentials (algebraMap B F x) χ * eigendifferentials (algebraMap B F x) χ⁻¹ =
      (sections (canonicalDivisor k x + kummerDivisor k B f) *
        sections (canonicalDivisor k x + kummerDivisor k B f⁻¹)).map (toAlgHom k B F).toLinearMap := by
  rw [eigendifferentials_eq hf h₀ hx, eigendifferentials_eq (inv_mem_eigenspace hf) (inv_ne_zero h₀) hx,
    mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton, mul_inv_cancel₀ h₀,
    ← Submodule.one_eq_span, one_mul, Submodule.map_mul]

omit [SMulCommClass H k F] in
variable (B) in
theorem ramificationIndex_eq_one_of_stabilizer (hw : stabilizer H w.ring = ⊥) :
    w.ramificationIndex (toAlgHom k B F) = 1 := by
  rw [ramificationIndex_eq_card_stabilizer H, hw, Subgroup.card_bot]

theorem kummerDivisor_apply_of_stabilizer (hf : f ∈ eigenspace F χ) (hw : stabilizer H w.ring = ⊥) :
    kummerDivisor k B f (w.comap (toAlgHom k B F)) = w.ord f :=
  eq_of_forall_ge_iff fun n => by
    simp [kummerDivisor_le_iff hf, ramificationIndex_eq_one_of_stabilizer B hw]

variable (free : ∀ w : Place k F, stabilizer H w.ring = ⊥)
include free

theorem kummerDivisor_eq_iff (hf : f ∈ eigenspace F χ) {D : Divisor k B} :
    kummerDivisor k B f = D ↔ ∀ w : Place k F, w.ord f = D (w.comap (toAlgHom k B F)) := by
  simp [Finsupp.ext_iff, (Place.comap_surjective (toAlgHom k B F)).forall,
    kummerDivisor_apply_of_stabilizer hf (free _)]

theorem degree_kummerDivisor (hf : f ∈ eigenspace F χ) : (kummerDivisor k B f).degree = 0 := by
  have := IsFunctionField.finiteDimensional k B F
  have h : Divisor.pullback (toAlgHom k B F) (kummerDivisor k B f) = principalDivisor k f := by
    ext w
    simp [kummerDivisor_apply_of_stabilizer hf (free w), ramificationIndex_eq_one_of_stabilizer B (free w)]
  simpa [Divisor.degree_pullback, (finrank_pos (R := B) (M := F)).ne'] using congrArg Finsupp.degree h

theorem kummerDivisor_mul (hf : f ∈ eigenspace F χ) (hu : u ∈ eigenspace F ψ) (hf₀ : f ≠ 0) (hu₀ : u ≠ 0) :
    kummerDivisor k B (f * u) = kummerDivisor k B f + kummerDivisor k B u := by
  simp [kummerDivisor_eq_iff free (mul_mem_eigenspace hf hu), Place.ord_mul _ hf₀ hu₀,
    kummerDivisor_apply_of_stabilizer hf (free _), kummerDivisor_apply_of_stabilizer hu (free _)]

theorem kummerDivisor_inv (hf : f ∈ eigenspace F χ) : kummerDivisor k B f⁻¹ = -kummerDivisor k B f := by
  simp [kummerDivisor_eq_iff free (inv_mem_eigenspace hf), kummerDivisor_apply_of_stabilizer hf (free _)]

theorem kummerDivisor_mul_algebraMap (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0) {a : B} (ha : a ≠ 0) :
    kummerDivisor k B (f * algebraMap B F a) = kummerDivisor k B f + principalDivisor k a := by
  have h : algebraMap B F a ∈ eigenspace F (1 : H →* kˣ) := by simp [mem_eigenspace]
  simp [kummerDivisor_mul free hf h h₀ (by simpa), kummerDivisor_eq_iff free h,
    Place.ord_algebraMap_eq_mul, ramificationIndex_eq_one_of_stabilizer B (free _)]

variable (B) in
theorem exists_kummerHom : ∃ κ : Additive (H →* kˣ) →+ Divisor k B ⧸ principalDivisors k B,
    Function.Injective κ ∧ ∀ (χ : H →* kˣ) (D : Divisor k B),
      κ (.ofMul χ) = D ↔ ∃ f ∈ eigenspace F χ, f ≠ 0 ∧ kummerDivisor k B f = D := by
  have := IsFunctionField.finiteDimensional k B F
  have := IsGaloisGroup.finite H B F
  have := ‹IsGaloisGroup H B F›.faithful
  choose f hf h₀ using exists_mem_eigenspace (k := k) (H := H) F
  have key (χ) (D : Divisor k B) : (kummerDivisor k B (f χ) : Divisor k B ⧸ principalDivisors k B) = D ↔
      ∃ u ∈ eigenspace F χ, u ≠ 0 ∧ kummerDivisor k B u = D := by
    simp only [QuotientAddGroup.eq, mem_eigenspace_iff_exists B (hf χ) (h₀ χ), exists_exists_eq_and,
      mul_ne_zero_iff_left (h₀ χ), map_ne_zero]
    exact exists_congr fun a => and_congr_right fun ha => by
      rw [kummerDivisor_mul_algebraMap free (hf χ) (h₀ χ) ha, eq_neg_add_iff_add_eq]
  refine ⟨.mk' (fun χ => kummerDivisor k B (f χ.toMul)) fun χ ψ => (key _ (_ + _)).2
    ⟨_, mul_mem_eigenspace (hf χ.toMul) (hf ψ.toMul), mul_ne_zero (h₀ _) (h₀ _),
      kummerDivisor_mul free (hf _) (hf _) (h₀ _) (h₀ _)⟩, (injective_iff_map_eq_zero _).2 fun χ h => ?_, key⟩
  obtain ⟨u, hu, hu₀, h⟩ := (key χ.toMul 0).1 h
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 <| (sections_zero (k := k)).le <|
    (mem_sections (f := u)).2 <| .inr fun w => by simp [(kummerDivisor_eq_iff free hu).1 h]
  exact eq_of_mem_eigenspace (ψ := 1) hu (by simp [mem_eigenspace]) hu₀

theorem invariant_differentials_of_free [CharZero k] {x : B} (hx : Transcendental k x) (m : ℕ) :
    sections (m • canonicalDivisor k (algebraMap B F x)) ⊓ eigenspace F (1 : H →* kˣ) =
      (sections (m • canonicalDivisor k x)).map (toAlgHom k B F).toLinearMap :=
  sections_inf_eigenspace_one fun w => by
    have := canonicalDivisor_map (toAlgHom k B F) hx w
    have he := ramificationIndex_eq_one_of_stabilizer B (free w)
    simp_all

end MainClauses.AnabelianReciprocity.Forms.Prym
