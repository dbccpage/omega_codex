import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
open NumberField Matrix Complex Representation
open scoped Quaternion
noncomputable section
namespace ArchimedeanWeilGroup.CoinducedWeilCharacter
open ArchimedeanLanglandsParameter (W)
open AutomorphicRepresentationsGL (weilInductionComplexReal restrictRealParameterToComplex)
open ArchimedeanWeilGroup.WeilGroupStructure

theorem cls_transport {Γ Γ' : Subgroup ℍˣ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (ρ : Representation ℂ Γ V) (ρ' : Representation ℂ Γ' V') (e : V' ≃ₗ[ℂ] V) (σ : Γ' → Γ) (hσ : ∀ x, (σ x).1 = x.1)
    (he : ∀ x f, e (ρ' x f) = ρ (σ x) (e f)) {c : ℍˣ → ℂ} (h : Cls ρ c) : Cls ρ' c := by
  obtain ⟨⟨ι, i1, b, l, u, hb⟩, ht⟩ := h
  refine ⟨⟨ι, i1, b.map e.symm, l, u, fun x z a hx => ?_⟩, fun x => ?_⟩
  · apply e.injective
    rw [he]
    simp only [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, map_smul]
    exact hb (σ x) z a (by rw [hσ, hx])
  · have : ρ (σ x) = e.conj (ρ' x) := by
      ext1 v
      obtain ⟨f, rfl⟩ := e.surjective v
      simp [LinearEquiv.conj_apply, he]
    rw [← hσ x, ← ht (σ x), this, LinearMap.trace_conj']

theorem conj_of {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ[ℂ] N)
    (A : M →ₗ[ℂ] M) (B : N →ₗ[ℂ] N) (h : ∀ f, e (A f) = B (e f)) : e.conj A = B := by
  apply LinearMap.ext
  intro v
  obtain ⟨f, rfl⟩ := e.surjective v
  simp [LinearEquiv.conj_apply, h]

def antiMap {M : Type} [AddCommGroup M] [Module ℂ M] (P Q : M →ₗ[ℂ] M) : (M × M) →ₗ[ℂ] (M × M) :=
  LinearMap.inl ℂ M M ∘ₗ (P ∘ₗ LinearMap.snd ℂ M M) + LinearMap.inr ℂ M M ∘ₗ (Q ∘ₗ LinearMap.fst ℂ M M)

theorem trace_anti {n : ℕ} (P Q : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : LinearMap.trace ℂ _ (antiMap P Q) = 0 := by
  have e1 : (P ∘ₗ LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)) ∘ₗ LinearMap.inl ℂ _ _ = 0 := by ext; simp
  have e2 : (Q ∘ₗ LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)) ∘ₗ LinearMap.inr ℂ _ _ = 0 := by ext; simp
  have t1 := LinearMap.trace_comp_comm' (R := ℂ) (P ∘ₗ LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)) (LinearMap.inl ℂ (Fin n → ℂ) (Fin n → ℂ))
  have t2 := LinearMap.trace_comp_comm' (R := ℂ) (Q ∘ₗ LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)) (LinearMap.inr ℂ (Fin n → ℂ) (Fin n → ℂ))
  rw [antiMap, map_add, t1, t2, e1, e2]
  simp

theorem complexChar_star_of_ne_zero (l : ℤ) (u : ℂ) {z : ℂ} (hz : z ≠ 0) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u (star z) = ArchimedeanLanglandsParameter.complexQuasiCharacter (-l) u z := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  unfold ArchimedeanLanglandsParameter.complexQuasiCharacter
  rw [norm_star, _root_.zpow_neg, ← _root_.inv_zpow]
  congr 2
  have : star z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
  field_simp
  linear_combination this

theorem complexTrace_star_eq_conj (φ : ComplexParameter₄) (w : ℂˣ) : trC φ (complexUnitToQuat (star w)) = trC (cjC φ) (complexUnitToQuat w) := by
  have e1 : (⟨(complexUnitToQuat (star w)).val.re, (complexUnitToQuat (star w)).val.imI⟩ : ℂ) = star (w : ℂ) := Complex.ext (by simp) (by simp)
  have e2 : (⟨(complexUnitToQuat w).val.re, (complexUnitToQuat w).val.imI⟩ : ℂ) = (w : ℂ) := Complex.ext (by simp) (by simp)
  unfold trC cjC
  rw [Multiset.map_map, e1, e2]
  congr 1
  exact Multiset.map_congr rfl fun a _ => complexChar_star_of_ne_zero a.1 a.2 w.ne_zero

section
variable {F K : Type} [Field F] [Field K] {τ : F →+* ℂ} {t : K →+* ℂ} (h : W t ≤ W τ) {n : ℕ}
  (ρ : Representation ℂ (W t) (Fin n → ℂ))

theorem coind_val (x y : W τ) (f : coindV (Subgroup.inclusion h) ρ) :
    (coind (Subgroup.inclusion h) ρ x f).1 y = f.1 (y * x) := rfl

theorem coind_eq (f : coindV (Subgroup.inclusion h) ρ) (g : W t) (y : W τ) :
    f.1 (Subgroup.inclusion h g * y) = ρ g (f.1 y) := f.2 g y

def evOne : coindV (Subgroup.inclusion h) ρ →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.proj (1 : W τ) ∘ₗ Submodule.subtype _


section one
variable (hs : ∀ x : W τ, x.1 ∈ W t)

def weilGroupTransfer (x : W τ) : W t := ⟨x.1, hs x⟩

theorem incl_sec (x : W τ) : Subgroup.inclusion h (weilGroupTransfer hs x) = x := Subtype.ext rfl

include hs in
theorem one_bij : Function.Bijective (evOne h ρ) := by
  constructor
  · intro f f' e
    refine Subtype.ext (funext fun y => ?_)
    have a := coind_eq h ρ f (weilGroupTransfer hs y) 1
    have b := coind_eq h ρ f' (weilGroupTransfer hs y) 1
    rw [mul_one, incl_sec] at a b
    rw [a, b]
    exact congrArg _ e
  · intro v
    refine ⟨⟨fun y => ρ (weilGroupTransfer hs y) v, fun g y => ?_⟩, ?_⟩
    · show ρ (weilGroupTransfer hs (Subgroup.inclusion h g * y)) v = ρ g (ρ (weilGroupTransfer hs y) v)
      rw [← Module.End.mul_apply, ← map_mul]
      rfl
    · show ρ (weilGroupTransfer hs 1) v = v
      have : weilGroupTransfer hs 1 = 1 := rfl
      simp [this]

include hs in
theorem cls_same {c : ℍˣ → ℂ} (hc : Cls ρ c) : Cls (coind (Subgroup.inclusion h) ρ) c := by
  refine cls_transport ρ _ (LinearEquiv.ofBijective (evOne h ρ) (one_bij h ρ hs)) (weilGroupTransfer hs) (fun _ => rfl) (fun x f => ?_) hc
  show f.1 (1 * x) = ρ (weilGroupTransfer hs x) (f.1 1)
  have := coind_eq h ρ f (weilGroupTransfer hs x) 1
  rw [mul_one, incl_sec] at this
  rw [one_mul]
  exact this
end one

section two
variable (hτ : IsRealEmbedding τ) (ht : ¬ IsRealEmbedding t)

include ht in
theorem mem_weilGroup_iff_inC (x : ℍˣ) : x ∈ W t ↔ InC x := by
  rw [mem_iff]; simp [ht]

theorem memJ' (x : W τ) (hc : ¬ InC x.1) : ∃ z : ℂˣ, x.1 = complexUnitToQuat z * quatJUnit :=
  exists_eq_mul_quatJUnit_of_inJ ((cases τ x).resolve_left hc)

theorem memJ (x : W τ) (hc : ¬ InC x.1) : x.1 * quatJUnit⁻¹ ∈ W t := by
  obtain ⟨z, e⟩ := memJ' x hc
  rw [e, mul_inv_cancel_right]
  exact complexUnitToQuat_mem_weilGroup t z

def weilGroupJ : W τ := ⟨quatJUnit, j_mem τ hτ⟩

open Classical in
def part (x : W τ) : W t :=
  if hc : InC x.1 then ⟨x.1, (mem_weilGroup_iff_inC ht _).2 hc⟩ else ⟨x.1 * quatJUnit⁻¹, memJ x hc⟩

theorem part_c {x : W τ} (hc : InC x.1) : (part ht x).1 = x.1 := by
  simp [part, hc]

theorem part_j {x : W τ} (hc : ¬ InC x.1) : (part ht x).1 = x.1 * quatJUnit⁻¹ := by
  simp [part, hc]

theorem inC_one : InC (1 : ℍˣ) := by constructor <;> simp

theorem not_inC_quatJUnit : ¬ InC quatJUnit := fun hc => by simpa [quatJUnit] using hc.1

theorem part_one : part ht (1 : W τ) = 1 := Subtype.ext (part_c ht inC_one)

theorem part_weilGroupJ : part ht (weilGroupJ hτ) = 1 :=
  Subtype.ext ((part_j ht (x := weilGroupJ hτ) not_inC_quatJUnit).trans (mul_inv_cancel _))

include ht in
theorem inC_inclusion_mul_iff (g : W t) (y : W τ) : InC (Subgroup.inclusion h g * y).1 ↔ InC y.1 := by
  rw [← mem_weilGroup_iff_inC ht, ← mem_weilGroup_iff_inC ht (y.1)]
  exact Subgroup.mul_mem_cancel_left _ g.2

theorem part_mul (g : W t) (y : W τ) : part ht (Subgroup.inclusion h g * y) = g * part ht y := by
  apply Subtype.ext
  show _ = g.1 * (part ht y).1
  by_cases hc : InC y.1
  · rw [part_c ht ((inC_inclusion_mul_iff h ht g y).2 hc), part_c ht hc]; rfl
  · rw [part_j ht (mt (inC_inclusion_mul_iff h ht g y).1 hc), part_j ht hc, ← mul_assoc]; rfl

theorem incl_part_c {y : W τ} (hc : InC y.1) : Subgroup.inclusion h (part ht y) = y :=
  Subtype.ext (part_c ht hc)

theorem incl_part_j {y : W τ} (hc : ¬ InC y.1) : Subgroup.inclusion h (part ht y) * weilGroupJ hτ = y := by
  apply Subtype.ext
  show (part ht y).1 * quatJUnit = y.1
  rw [part_j ht hc, inv_mul_cancel_right]

def evTwo : coindV (Subgroup.inclusion h) ρ →ₗ[ℂ] (Fin n → ℂ) × (Fin n → ℂ) :=
  (evOne h ρ).prod (LinearMap.proj (weilGroupJ hτ) ∘ₗ Submodule.subtype _)

theorem evTwo_apply (f : coindV (Subgroup.inclusion h) ρ) : evTwo h ρ hτ f = (f.1 1, f.1 (weilGroupJ hτ)) := rfl

open Classical in
theorem f_eq (f : coindV (Subgroup.inclusion h) ρ) (y : W τ) :
    f.1 y = ρ (part ht y) (if InC y.1 then f.1 1 else f.1 (weilGroupJ hτ)) := by
  by_cases hc : InC y.1
  · have := coind_eq h ρ f (part ht y) 1
    rw [mul_one, incl_part_c h ht hc] at this
    rw [if_pos hc, this]
  · have := coind_eq h ρ f (part ht y) (weilGroupJ hτ)
    rw [incl_part_j h hτ ht hc] at this
    rw [if_neg hc, this]

include hτ ht in
theorem two_bij : Function.Bijective (evTwo h ρ hτ) := by
  classical
  constructor
  · intro f f' e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [evTwo_apply] at e1 e2
    refine Subtype.ext (funext fun y => ?_)
    rw [f_eq h ρ hτ ht f, f_eq h ρ hτ ht f', e1, e2]
  · intro p
    refine ⟨⟨fun y => ρ (part ht y) (if InC y.1 then p.1 else p.2), fun g y => ?_⟩, ?_⟩
    · show ρ (part ht (Subgroup.inclusion h g * y)) (if InC (Subgroup.inclusion h g * y).1 then p.1 else p.2) = ρ g (ρ (part ht y) (if InC y.1 then p.1 else p.2))
      rw [part_mul, map_mul, if_congr (inC_inclusion_mul_iff h ht g y) rfl rfl]
      rfl
    · rw [evTwo_apply]
      refine Prod.ext ?_ ?_
      · show ρ (part ht 1) (if InC (1 : W τ).1 then p.1 else p.2) = p.1
        rw [part_one, if_pos (show InC (1 : W τ).1 from inC_one)]; simp
      · show ρ (part ht (weilGroupJ hτ)) (if InC (weilGroupJ hτ).1 then p.1 else p.2) = p.2
        rw [part_weilGroupJ, if_neg (show ¬ InC (weilGroupJ hτ).1 from not_inC_quatJUnit)]; simp

def eqTwo (hτ : IsRealEmbedding τ) (ht : ¬ IsRealEmbedding t) : coindV (Subgroup.inclusion h) ρ ≃ₗ[ℂ] (Fin n → ℂ) × (Fin n → ℂ) :=
  LinearEquiv.ofBijective (evTwo h ρ hτ) (two_bij h ρ hτ ht)

theorem eqTwo_apply (f : coindV (Subgroup.inclusion h) ρ) : eqTwo h ρ hτ ht f = (f.1 1, f.1 (weilGroupJ hτ)) := rfl

theorem inC_j_mul_iff_not_inC {x : W τ} : InC (weilGroupJ hτ * x).1 ↔ ¬ InC x.1 := by
  constructor
  · intro hj hc
    obtain ⟨z, e, -⟩ := exists_eq_complexUnitToQuat_of_inC hc
    have : (weilGroupJ hτ * x).1 = complexUnitToQuat (star z) * quatJUnit := by
      show quatJUnit * x.1 = _
      rw [e, j_mul]
    exact not_both hj (this ▸ inJ_complexUnitToQuat_mul_quatJUnit _)
  · intro hc
    obtain ⟨z, e⟩ := memJ' x hc
    have : (weilGroupJ hτ * x).1 = complexUnitToQuat (star z * (-1)) := by
      show quatJUnit * x.1 = _
      rw [e, ← mul_assoc, j_mul, mul_assoc, j_sq, map_mul]
    exact this ▸ inC_complexUnitToQuat _

theorem act_c {x : W τ} (hc : InC x.1) (f : coindV (Subgroup.inclusion h) ρ) :
    eqTwo h ρ hτ ht (coind (Subgroup.inclusion h) ρ x f) =
      LinearMap.prodMap (ρ (part ht x)) (ρ (part ht (weilGroupJ hτ * x))) (eqTwo h ρ hτ ht f) := by
  classical
  rw [eqTwo_apply, eqTwo_apply, coind_val, coind_val, one_mul, f_eq h ρ hτ ht f x, f_eq h ρ hτ ht f (weilGroupJ hτ * x),
    if_pos hc, if_neg (fun e => (inC_j_mul_iff_not_inC hτ).1 e hc)]
  rfl

theorem act_j {x : W τ} (hc : ¬ InC x.1) (f : coindV (Subgroup.inclusion h) ρ) :
    eqTwo h ρ hτ ht (coind (Subgroup.inclusion h) ρ x f) =
      antiMap (ρ (part ht x)) (ρ (part ht (weilGroupJ hτ * x))) (eqTwo h ρ hτ ht f) := by
  classical
  rw [eqTwo_apply, eqTwo_apply, coind_val, coind_val, one_mul, f_eq h ρ hτ ht f x, f_eq h ρ hτ ht f (weilGroupJ hτ * x),
    if_neg hc, if_pos ((inC_j_mul_iff_not_inC hτ).2 hc)]
  simp [antiMap]

theorem trace_c {x : W τ} (hc : InC x.1) : LinearMap.trace ℂ _ (coind (Subgroup.inclusion h) ρ x) =
    LinearMap.trace ℂ _ (ρ (part ht x)) + LinearMap.trace ℂ _ (ρ (part ht (weilGroupJ hτ * x))) := by
  rw [← LinearMap.trace_conj' _ (eqTwo h ρ hτ ht), conj_of _ _ _ (act_c h ρ hτ ht hc), LinearMap.trace_prodMap']

include hτ ht in
theorem trace_j {x : W τ} (hc : ¬ InC x.1) : LinearMap.trace ℂ _ (coind (Subgroup.inclusion h) ρ x) = 0 := by
  rw [← LinearMap.trace_conj' _ (eqTwo h ρ hτ ht), conj_of _ _ _ (act_j h ρ hτ ht hc), trace_anti]

theorem part_conj {x : W τ} {w : ℂˣ} (e : x.1 = complexUnitToQuat w) : (part ht (weilGroupJ hτ * x)).1 = complexUnitToQuat (star w) := by
  have hn : ¬ InC (weilGroupJ hτ * x).1 := fun hj => (inC_j_mul_iff_not_inC hτ).1 hj (e ▸ inC_complexUnitToQuat w)
  rw [part_j ht hn]
  show quatJUnit * x.1 * quatJUnit⁻¹ = _
  rw [e, j_mul, mul_inv_cancel_right]

include hτ ht in
theorem diag_two (hρ : Diag ρ) : Diag (coind (Subgroup.inclusion h) ρ) := by
  obtain ⟨ι, i1, b, l, u, hb⟩ := hρ
  refine ⟨ι ⊕ ι, inferInstance, (b.prod b).map (eqTwo h ρ hτ ht).symm, Sum.elim l (-l), Sum.elim u u, fun x z a hx => ?_⟩
  have hc : InC x.1 := (inC_iff_exists_eq_coe _).2 ⟨z, hx⟩
  obtain ⟨w, e, -⟩ := exists_eq_complexUnitToQuat_of_inC hc
  have hwz : (w : ℂ) = z := by
    have : (((w : ℂ)) : ℍ) = z := by rw [← hx, e]; rfl
    exact Complex.ext (by simpa using congrArg QuaternionAlgebra.re this) (by simpa using congrArg QuaternionAlgebra.imI this)
  have hz : z ≠ 0 := hwz ▸ w.ne_zero
  have h1 : (part ht x).1.val = z := by rw [part_c ht hc, hx]
  have h2 : (part ht (weilGroupJ hτ * x)).1.val = (star z : ℂ) := by
    rw [part_conj hτ ht e, complexUnitToQuat_val, ← hwz]; rfl
  apply (eqTwo h ρ hτ ht).injective
  rw [act_c h ρ hτ ht hc]
  simp only [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, map_smul]
  rcases a with a | a
  · simp [Module.Basis.prod_apply, hb _ z a h1]
  · simp only [Module.Basis.prod_apply]
    simp [hb _ (star z) a h2]
    exact congrArg (· • b a) (complexChar_star_of_ne_zero _ _ hz)

include hτ ht in
theorem cls_two (h5 : ArchimedeanWeilGroup.W5) (φ : ComplexParameter₄) (hc : Cls ρ (trC φ)) : Cls (coind (Subgroup.inclusion h) ρ) (trR (weilInductionComplexReal φ)) := by
  obtain ⟨-, -, -, -, -, a6, -, -, -, -, a11, -, -, a14, -⟩ := h5
  refine ⟨diag_two h ρ hτ ht hc.1, fun x => ?_⟩
  by_cases hx : InC x.1
  · obtain ⟨w, e, -⟩ := exists_eq_complexUnitToQuat_of_inC hx
    rw [trace_c h ρ hτ ht hx, hc.2, hc.2, part_c ht hx, part_conj hτ ht e, trR, if_pos hx, a11, a6, Pi.add_apply, e, complexTrace_star_eq_conj]
  · rw [trace_j h ρ hτ ht hx, a14 _ _ hx]

end two
end
end ArchimedeanWeilGroup.CoinducedWeilCharacter

theorem ArchimedeanWeilGroup.w4b (h5 : ArchimedeanWeilGroup.W5) : ArchimedeanWeilGroup.W4b := by
  intro F _ τ K _ t h n ρ
  refine ⟨fun c hc hr => CoinducedWeilCharacter.cls_same h ρ (fun x => ?_) hc, fun φ hτ ht hc => CoinducedWeilCharacter.cls_two h ρ hτ ht h5 φ hc⟩
  have hx := (WeilGroupStructure.mem_iff τ x.1).1 x.2
  rw [WeilGroupStructure.mem_iff]
  rcases hr with a | a
  · exact hx.elim .inl fun p => .inr ⟨a, p.2⟩
  · exact hx.elim .inl fun p => (a p.1).elim
end
