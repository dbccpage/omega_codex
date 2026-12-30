import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre

set_option autoImplicit false

open PadicHodge Filter Topology
open ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct

noncomputable section
namespace ArtinAllFieldsProofs.LatticeModification

variable {p : ℕ} [Fact p.Prime] (K : ArtinSoluble.L.PField p)

def F (κ : ℤ) : Submodule ℤ_[p] (K ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : K) (x : BdR p), x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p κ ∧ y = e ⊗ₜ x}

def IntegralPlusFiltrationSubmodule (κ : ℤ) : Submodule ℤ_[p] (K ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : K) (a : Ainf p), ‖(e : PadicAlgCl p)‖ ≤ 1 ∧ y = e ⊗ₜ ArtinSoluble.P.DeRhamPeriods₂.ai a} ⊔ F K κ

def BB : Submodule ℤ_[p] (K ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : K) (z : AmaxWithCoefficients p ℤ_[p]), ‖(e : PadicAlgCl p)‖ ≤ 1 ∧
    y = e ⊗ₜ W.dD p (Z.ιp (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) z))}

def BeTensorSubmodule : Submodule ℤ_[p] (K ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : K) (b : BdR p), b ∈ ArtinSoluble.P.DeRhamPeriods₂.be p ∧ y = e ⊗ₜ b}

structure Quad (s₁ : Γ p) : Prop where
  fd : FiniteDimensional ℚ_[p] K
  ne : ∃ z ∈ K, s₁ z ≠ z
  two : ∀ s : Γ p, s ∉ K.fixingSubgroup → ∀ z ∈ K, s z = s₁ z
  stab : ∀ s : Γ p, ∀ z ∈ K, s z ∈ K

theorem mem_fix {g : Γ p} : g ∈ K.fixingSubgroup ↔ ∀ z ∈ K, g z = z := IntermediateField.mem_fixingSubgroup_iff K g

def J : K ⊗[ℤ_[p]] BdR p →ₐ[ℤ_[p]] ArtinSoluble.P.BdRScalarExtension p :=
  Algebra.TensorProduct.map (K.val.restrictScalars ℤ_[p]) (AlgHom.id ℤ_[p] (BdR p))

@[simp] theorem J_tmul (e : K) (b : BdR p) : J K (e ⊗ₜ b) = (e : Qp p) ⊗ₜ b := rfl

theorem J_inj : Function.Injective (J K) := by
  obtain ⟨r, hr⟩ := K.val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have h : Function.LeftInverse (LinearMap.rTensor (BdR p) (r.restrictScalars ℤ_[p])) (J K) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have e : r (a : Qp p) = a := by simpa using LinearMap.congr_fun hr a
      exact (LinearMap.rTensor_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[ℤ_[p]] b) e)
    | add x y hx hy => simp only [map_add, hx, hy]
  exact h.injective

def co (s : Γ p) : K ⊗[ℤ_[p]] BdR p →+* BdR p := (cp s).comp (J K).toRingHom

theorem co_apply (s : Γ p) (x : K ⊗[ℤ_[p]] BdR p) : co K s x = cp s (J K x) := rfl
@[simp] theorem co_tmul (s : Γ p) (e : K) (b : BdR p) : co K s (e ⊗ₜ b) = al (e : Qp p) * σD s b := by
  rw [co_apply, J_tmul, component_tmul]

theorem σD_zero_one (x : BdR p) : σD (1 : Γ p) x = x := by simp

theorem co_mul {u : Γ p} (hu : u ∈ K.fixingSubgroup) (s : Γ p) (x : K ⊗[ℤ_[p]] BdR p) :
    co K (u * s) x = σD u (co K s x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [PadicHodge.W.sD_mul, (mem_fix K).1 hu _ a.2]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {K} {s₁ : Γ p}

theorem Quad.notMem (q : Quad K s₁) : s₁ ∉ K.fixingSubgroup := fun h =>
  let ⟨z, hz, e⟩ := q.ne; e ((mem_fix K).1 h z hz)

theorem Quad.inv_two (q : Quad K s₁) {s : Γ p} (hs : s ∉ K.fixingSubgroup) : s * s₁⁻¹ ∈ K.fixingSubgroup :=
  (mem_fix K).2 fun z hz => by
    rw [AlgEquiv.mul_apply, q.two s hs _ (q.stab _ z hz)]
    exact AlgEquiv.apply_symm_apply s₁ z

theorem Quad.conj_mem_fixingSubgroup_of_quadratic (q : Quad K s₁) (s : Γ p) {g : Γ p} (hg : g ∈ K.fixingSubgroup) : s * g * s⁻¹ ∈ K.fixingSubgroup :=
  (mem_fix K).2 fun z hz => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_fix K).1 hg _ (q.stab _ z hz)]
    exact AlgEquiv.apply_symm_apply s z

theorem Quad.all (q : Quad K s₁) {n : ℤ} {x : K ⊗[ℤ_[p]] BdR p} (h0 : co K 1 x ∈ Fil p n) (h1 : co K s₁ x ∈ Fil p n)
    (s : Γ p) : co K s x ∈ Fil p n := by
  by_cases hs : s ∈ K.fixingSubgroup
  · rw [← mul_one s, co_mul K hs]; exact fil_σ _ h0
  · rw [← inv_mul_cancel_right s s₁, co_mul K (q.inv_two hs)]; exact fil_σ _ h1

theorem Quad.ext (q : Quad K s₁) {x y : K ⊗[ℤ_[p]] BdR p} (h0 : co K 1 x = co K 1 y) (h1 : co K s₁ x = co K s₁ y) :
    x = y := J_inj K <| component_ext fun s => by
  change co K s x = co K s y
  by_cases hs : s ∈ K.fixingSubgroup
  · rw [← mul_one s, co_mul K hs, co_mul K hs, h0]
  · rw [← inv_mul_cancel_right s s₁, co_mul K (q.inv_two hs), co_mul K (q.inv_two hs), h1]

theorem tmul_mem_F {κ : ℤ} (e : K) {x : BdR p} (hx : x ∈ Fil p κ) : e ⊗ₜ[ℤ_[p]] x ∈ F K κ :=
  Submodule.subset_span ⟨e, x, hx, rfl⟩

theorem tmul_mem_integralPlusFiltrationSubmodule (κ : ℤ) {e : K} (he : ‖(e : PadicAlgCl p)‖ ≤ 1) (a : Ainf p) : e ⊗ₜ[ℤ_[p]] ai a ∈ IntegralPlusFiltrationSubmodule K κ :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨e, a, he, rfl⟩)

theorem co_F {κ : ℤ} {x : K ⊗[ℤ_[p]] BdR p} (h : x ∈ F K κ) (s : Γ p) : co K s x ∈ Fil p κ := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨e, b, hb, rfl⟩ := hy; rw [co_tmul]; exact fil_smul _ (fil_σ _ hb)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, map_mul, co_tmul, map_one, mul_one]
    exact fil_smul _ hx

theorem algebraic_mem_fil_zero (a : Qp p) : al a ∈ Fil p 0 := (leadingTerm_zero_al a).mem

theorem p_tmul (β : ℕ) (e : K) (x : BdR p) :
    (p : K ⊗[ℤ_[p]] BdR p) ^ β * e ⊗ₜ x = ((p : K) ^ β * e) ⊗ₜ x := by
  rw [← map_natCast (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[ℤ_[p]] BdR p), ← map_pow]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem p_tmul' (β : ℕ) (e : K) (x : BdR p) :
    (p : K ⊗[ℤ_[p]] BdR p) ^ β * e ⊗ₜ x = e ⊗ₜ ((p : BdR p) ^ β * x) := by
  rw [← map_natCast (Algebra.TensorProduct.includeRight : BdR p →ₐ[ℤ_[p]] K ⊗[ℤ_[p]] BdR p), ← map_pow]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem exists_ball (e : K) : ∃ β : ℕ, ∀ β', β ≤ β' → ‖(((p : K) ^ β' * e : K) : PadicAlgCl p)‖ ≤ 1 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ArtinSoluble.P.Log.norm_p_lt (p := p))).mul_const (e : Qp p)
  rw [zero_mul] at h
  obtain ⟨β, hβ⟩ := eventually_atTop.1 ((h.norm.eventually_le_const (u := (1 : ℝ)) (by rw [norm_zero]; exact one_pos)))
  exact ⟨β, fun b hb => by simpa using hβ b hb⟩

theorem Quad.split (q : Quad K s₁) : ∃ d z : K, ∀ a : BdR p,
    co K 1 ((d * z) ⊗ₜ a - d ⊗ₜ (al (z : Qp p) * a)) = 0 ∧
      co K s₁ ((d * z) ⊗ₜ a - d ⊗ₜ (al (z : Qp p) * a)) = σD s₁ a := by
  obtain ⟨z, hz, ne⟩ := q.ne
  refine ⟨⟨(z - s₁ z)⁻¹, inv_mem (sub_mem hz (q.stab _ z hz))⟩, ⟨z, hz⟩, fun a => ⟨?_, ?_⟩⟩
  · simp only [map_sub, co_tmul, MulMemClass.coe_mul, σD_one, map_mul]
    ring
  · simp only [map_sub, co_tmul, MulMemClass.coe_mul, map_mul, galois_al]
    rw [show al ((z - s₁ z)⁻¹) * al z * σD s₁ a - al ((z - s₁ z)⁻¹) * (al (s₁ z) * σD s₁ a)
      = al ((z - s₁ z)⁻¹ * (z - s₁ z)) * σD s₁ a by rw [map_mul, map_sub]; ring]
    rw [inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm ne)), map_one, one_mul]

theorem Quad.surj (q : Quad K s₁) {κ : ℤ} {a c : BdR p} (ha : a ∈ Fil p κ) (hc : c ∈ Fil p κ) :
    ∃ x ∈ F K κ, co K 1 x = a ∧ co K s₁ x = c := by
  obtain ⟨d, z, hd⟩ := q.split
  have m : ∀ b ∈ Fil p κ, (d * z) ⊗ₜ[ℤ_[p]] b - d ⊗ₜ[ℤ_[p]] (al (z : Qp p) * b) ∈ F K κ := fun b hb =>
    sub_mem (tmul_mem_F _ hb) (tmul_mem_F _ (fil_smul _ hb))
  refine ⟨(1 : K) ⊗ₜ a - ((d * z) ⊗ₜ a - d ⊗ₜ (al (z : Qp p) * a)) +
    ((d * z) ⊗ₜ σD s₁⁻¹ c - d ⊗ₜ (al (z : Qp p) * σD s₁⁻¹ c)),
    add_mem (sub_mem (tmul_mem_F _ ha) (m a ha)) (m _ (fil_σ _ hc)), ?_, ?_⟩
  · rw [map_add, map_sub, (hd a).1, (hd _).1]; simp
  · rw [map_add, map_sub, (hd a).2, (hd _).2]; simp [← PadicHodge.W.sD_mul]

theorem Quad.mem_F (q : Quad K s₁) {κ : ℤ} {x : K ⊗[ℤ_[p]] BdR p} (h0 : co K 1 x ∈ Fil p κ) (h1 : co K s₁ x ∈ Fil p κ) :
    x ∈ F K κ := by
  obtain ⟨y, hy, e0, e1⟩ := q.surj h0 h1
  exact q.ext e0 e1 ▸ hy

theorem J_mem (x : K ⊗[ℤ_[p]] BdR p) :
    J K x ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ K ∧ y = a ⊗ₜ b} := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a b => exact Submodule.subset_span ⟨a, b, a.2, rfl⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem exists_J {y : ArtinSoluble.P.BdRScalarExtension p}
    (h : y ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ K ∧ y = a ⊗ₜ b}) :
    ∃ x, J K x = y :=
  (Submodule.span_le (p := LinearMap.range (J K).toLinearMap)).2
    (fun _ hy => by obtain ⟨a, b, ha, rfl⟩ := hy; exact ⟨(⟨a, ha⟩ : K) ⊗ₜ b, rfl⟩) h

theorem map_mem_be_of_mem_beTensorSubmodule {x : K ⊗[ℤ_[p]] BdR p} (h : x ∈ BeTensorSubmodule K) : J K x ∈ ee p := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨e, b, hb, rfl⟩ := hy; exact tmul_mem_ee _ hb
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul, ← algebraMap_smul (Qp p) a]
    exact Subalgebra.smul_mem _ hx _

end ArtinAllFieldsProofs.LatticeModification
