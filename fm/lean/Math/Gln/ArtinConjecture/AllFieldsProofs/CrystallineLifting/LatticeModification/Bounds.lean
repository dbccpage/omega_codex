import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.Components
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.LeadingTerm

set_option autoImplicit false

open PadicHodge Filter Topology
open ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct

noncomputable section
namespace ArtinAllFieldsProofs.LatticeModification

variable {p : ℕ} [Fact p.Prime] {K : ArtinSoluble.L.PField p} {s₁ : Γ p}

theorem ai_mem (r : Ainf p) : ai r ∈ Fil p 0 := (Ld_zero_ai_theta r).mem

theorem p_mem : (p : BdR p) ∈ Fil p 0 := by
  simpa using algebraic_mem_fil_zero ((p : Qp p))

theorem p_pow_mem (γ : ℕ) : (p : BdR p) ^ γ ∈ Fil p 0 := by
  simpa using algebraic_mem_fil_zero ((p : Qp p) ^ γ)

theorem fil_zero_mul_mem {n : ℤ} {x y : BdR p} (hx : x ∈ Fil p 0) (hy : y ∈ Fil p n) : x * y ∈ Fil p n := by
  simpa using fil_mul hx hy

theorem p_pow_smul (β : ℕ) (x : K ⊗[ℤ_[p]] BdR p) :
    (p : K ⊗[ℤ_[p]] BdR p) ^ β * x = ((p : ℤ_[p]) ^ β) • x := by
  rw [Algebra.smul_def, map_pow, map_natCast]

theorem prime_pow_mul_mem_integralPlusFiltrationSubmodule {κ : ℤ} {x : K ⊗[ℤ_[p]] BdR p} (h : x ∈ IntegralPlusFiltrationSubmodule K κ) (β : ℕ) :
    (p : K ⊗[ℤ_[p]] BdR p) ^ β * x ∈ IntegralPlusFiltrationSubmodule K κ := by
  rw [p_pow_smul]; exact Submodule.smul_mem _ _ h

theorem prime_pow_mul_mem_integralPlusFiltrationSubmodule_of_le {κ : ℤ} {β β' : ℕ} {x : K ⊗[ℤ_[p]] BdR p} (h : (p : K ⊗[ℤ_[p]] BdR p) ^ β * x ∈ IntegralPlusFiltrationSubmodule K κ) (l : β ≤ β') :
    (p : K ⊗[ℤ_[p]] BdR p) ^ β' * x ∈ IntegralPlusFiltrationSubmodule K κ := by
  rw [show β' = (β' - β) + β by omega, pow_add, mul_assoc]; exact prime_pow_mul_mem_integralPlusFiltrationSubmodule h _

theorem exists_bounded_denominator {x : K ⊗[ℤ_[p]] BdR p} (h : x ∈ F K 0) (κ : ℕ) :
    ∃ β : ℕ, (p : K ⊗[ℤ_[p]] BdR p) ^ β * x ∈ IntegralPlusFiltrationSubmodule K κ := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, b, hb, rfl⟩ := hy
    obtain ⟨γ₁, h₁⟩ := exists_ball e
    obtain ⟨γ₂, r, h₂⟩ := bdd hb κ
    refine ⟨γ₁ + γ₂, ?_⟩
    rw [pow_add, mul_assoc, p_tmul', p_tmul, ← add_sub_cancel (ai r) ((p : BdR p) ^ γ₂ * b), TensorProduct.tmul_add]
    exact add_mem (tmul_mem_integralPlusFiltrationSubmodule _ (h₁ _ le_rfl) r) (Submodule.mem_sup_right (tmul_mem_F _ h₂))
  | zero => exact ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, by rw [mul_add]; exact add_mem (prime_pow_mul_mem_integralPlusFiltrationSubmodule_of_le ha (le_max_left _ _)) (prime_pow_mul_mem_integralPlusFiltrationSubmodule_of_le hb (le_max_right _ _))⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha⟩

theorem splitting_bounded_denominator (d z : K) (κ : ℕ) : ∃ γ : ℕ, ∀ a : Ainf p,
    (p : K ⊗[ℤ_[p]] BdR p) ^ γ * ((d * z) ⊗ₜ ai a - d ⊗ₜ (al (z : Qp p) * ai a)) ∈ IntegralPlusFiltrationSubmodule K κ := by
  obtain ⟨γ₁, h₁⟩ := exists_ball (d * z)
  obtain ⟨γ₂, h₂⟩ := exists_ball d
  obtain ⟨γ₃, r, h₃⟩ := bdd (algebraic_mem_fil_zero (z : Qp p)) κ
  refine ⟨γ₁ + γ₂ + γ₃, fun a => ?_⟩
  rw [mul_sub]
  refine sub_mem ?_ ?_
  · rw [p_tmul]; exact tmul_mem_integralPlusFiltrationSubmodule _ (h₁ _ (by omega)) a
  · rw [pow_add, mul_assoc, p_tmul', p_tmul,
      show (p : BdR p) ^ γ₃ * (al (z : Qp p) * ai a) = ai (r * a) + ((p : BdR p) ^ γ₃ * al (z : Qp p) - ai r) * ai a by
        rw [map_mul]; ring,
      TensorProduct.tmul_add]
    refine add_mem (tmul_mem_integralPlusFiltrationSubmodule _ (h₂ _ (by omega)) _) (Submodule.mem_sup_right (tmul_mem_F _ ?_))
    rw [mul_comm]; exact fil_zero_mul_mem (ai_mem a) h₃

def Near (γ : ℕ) (κ : ℤ) (x : BdR p) : Prop := ∃ r : Ainf p, (p : BdR p) ^ γ * x - ai r ∈ Fil p κ

theorem Near.zero {γ : ℕ} {κ : ℤ} : Near γ κ (0 : BdR p) := ⟨0, by simp⟩

theorem Near.add {γ : ℕ} {κ : ℤ} {x y : BdR p} : Near γ κ x → Near γ κ y → Near γ κ (x + y) := by
  rintro ⟨r, hr⟩ ⟨s, hs⟩
  exact ⟨r + s, by rw [map_add, mul_add, add_sub_add_comm]; exact add_mem hr hs⟩

theorem Near.smul {γ : ℕ} {κ : ℤ} {x : BdR p} (h : Near γ κ x) (c : ℤ_[p]) :
    Near γ κ (algebraMap ℤ_[p] (BdR p) c * x) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨c • r, ?_⟩
  rw [map_smul, Algebra.smul_def, mul_left_comm, ← mul_sub]
  rw [← al_algebraMap_padicInt]; exact fil_smul _ hr

theorem Near.mono {γ γ' : ℕ} {κ : ℤ} {x : BdR p} (h : Near γ κ x) (l : γ ≤ γ') : Near γ' κ x := by
  obtain ⟨r, hr⟩ := h
  refine ⟨(p : Ainf p) ^ (γ' - γ) * r, ?_⟩
  rw [show γ' = (γ' - γ) + γ by omega, Nat.add_sub_cancel, map_mul, map_pow, map_natCast, pow_add, mul_assoc, ← mul_sub]
  exact fil_zero_mul_mem (p_pow_mem _) hr

theorem Near.mul {γ δ : ℕ} {κ : ℕ} {x y : BdR p} : Near γ κ x → y ∈ Fil p 0 → Near δ κ y → Near (γ + δ) κ (x * y) := by
  rintro ⟨r, hr⟩ hy ⟨s, hs⟩
  refine ⟨r * s, ?_⟩
  rw [map_mul, show (p : BdR p) ^ (γ + δ) * (x * y) - ai r * ai s
    = ((p : BdR p) ^ δ * y) * ((p : BdR p) ^ γ * x - ai r) + ai r * ((p : BdR p) ^ δ * y - ai s) by ring]
  exact add_mem (fil_zero_mul_mem (fil_zero_mul_mem (p_pow_mem _) hy) hr) (fil_zero_mul_mem (ai_mem r) hs)

theorem exists_bounded_denominator_integers (hfd : FiniteDimensional ℚ_[p] K) (κ : ℕ) :
    ∃ γ : ℕ, ∀ e : K, ‖(e : PadicAlgCl p)‖ ≤ 1 → Near γ (κ : ℤ) (al (e : Qp p)) := by
  set V := Subalgebra.toSubmodule K.toSubalgebra
  have : FiniteDimensional ℚ_[p] V := hfd
  let b := Module.finBasis ℚ_[p] V
  let L := LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap)
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℚ_[p])) Padic.norm_p_lt_one).norm.mul_const ‖L‖
    |>.eventually_le_const (u := (1 : ℝ)) (by simp) |>.exists
  choose γ hγ using fun i => bdd (algebraic_mem_fil_zero ((b i : V) : Qp p)) κ
  let G := Finset.univ.sup γ
  refine ⟨N + G, fun e he => ?_⟩
  let v : V := ⟨e.1, e.2⟩
  have hc : ∀ i, ‖(p : ℚ_[p]) ^ N * L v i‖ ≤ 1 := fun i => by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (L v) i).trans (L.le_opNorm v)) (norm_nonneg _)).trans ?_
    refine le_trans ?_ hN
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) he
  let c : Fin _ → ℤ_[p] := fun i => ⟨_, hc i⟩
  have hs : (p : BdR p) ^ N * al (e : Qp p) = ∑ i, algebraMap ℤ_[p] (BdR p) (c i) * al ((b i : V) : Qp p) := by
    have h := congrArg (fun w : V => (w : Qp p)) (b.sum_equivFun v)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [show (e : Qp p) = ∑ i, L v i • ((b i : V) : Qp p) from h.symm, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← al_algebraMap_padicInt, ← map_mul, ← map_natCast (al (p := p)), ← map_pow, ← map_mul]
    congr 1
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), ← mul_assoc,
      ← map_natCast (algebraMap ℚ_[p] (Qp p)), ← map_pow, ← map_mul]
    rfl
  have key : ∀ i, Near G (κ : ℤ) (al ((b i : V) : Qp p)) := fun i =>
    Near.mono ⟨_, (hγ i).choose_spec⟩ (Finset.le_sup (Finset.mem_univ i))
  have : Near G (κ : ℤ) ((p : BdR p) ^ N * al (e : Qp p)) := by
    rw [hs]
    exact Finset.sum_induction _ (Near G (κ : ℤ)) (fun _ _ => Near.add) Near.zero fun i _ => (key i).smul _
  obtain ⟨r, hr⟩ := this
  exact ⟨r, by rw [pow_add, mul_comm ((p : BdR p) ^ N), mul_assoc]; exact hr⟩

theorem exists_bounded_denominator_component_one (hfd : FiniteDimensional ℚ_[p] K) (κ : ℕ) :
    ∃ γ : ℕ, ∀ y ∈ BB K, Near γ (κ : ℤ) (co K 1 y) := by
  obtain ⟨γ, hγ⟩ := exists_bounded_denominator_integers hfd κ
  refine ⟨γ + κ, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, z, he, rfl⟩ := hy
    rw [co_tmul, σD_one]
    exact (hγ e he).mul (mem_Bplus.1 ⟨_, rfl⟩) (exists_ainf_approx_amax κ z)
  | zero => rw [map_zero]; exact Near.zero
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply, co_tmul, map_one, mul_one]
    have := al_algebraMap_padicInt (p := p) c
    exact this.symm ▸ hx.smul c

end ArtinAllFieldsProofs.LatticeModification
