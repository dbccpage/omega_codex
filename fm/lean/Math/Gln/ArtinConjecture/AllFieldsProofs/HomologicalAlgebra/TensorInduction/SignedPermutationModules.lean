import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Defs
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.AcyclicModules.MackeyInduction

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.SignedResolutionBound

open CategoryTheory Limits TensorProduct Representation

variable {k Γ X A : Type} [CommRing k] [Group Γ] [AddCommGroup A] [Module k A]
  (π : Representation k Γ (X →₀ k))
  (p : Γ →* Equiv.Perm X)

def Signed : Prop :=
  ∀ (g : Γ) (x : X), π g (Finsupp.single x (1 : k)) = Finsupp.single (p g x) 1 ∨
    π g (Finsupp.single x 1) = -Finsupp.single (p g x) 1

def sg (g : Γ) (x : X) : k := π g (Finsupp.single x 1) (p g x)

variable {π p} (hπ : Signed π p)

include hπ

theorem pi_single (g : Γ) (x : X) :
    π g (Finsupp.single x (1 : k)) = Finsupp.single (p g x) (sg π p g x) := by
  rcases hπ g x with h | h <;> simp [sg, h]

theorem sign_mul_self_permutation (g : Γ) (x : X) : sg π p g x * sg π p g x = 1 := by
  rcases hπ g x with h | h <;> simp [sg, h]

theorem sign_mul_cocycle (g h : Γ) (x : X) : sg π p (g * h) x = sg π p g (p h x) * sg π p h x := by
  have e : Finsupp.single (p h x) (sg π p h x) =
      sg π p h x • Finsupp.single (p h x) (1 : k) := by simp
  conv_lhs => rw [sg, map_mul, Module.End.mul_apply, pi_single hπ h x, e, map_smul,
    pi_single hπ g, map_mul]
  simp [mul_comm]

omit hπ in
theorem sign_one_permutation (x : X) : sg π p 1 x = 1 := by simp [sg]

variable (ρ : Representation k Γ A)

def tw (x : X) : Representation k (ArtinAllFieldsProofs.Dim.stabOf p x) A where
  toFun s := sg π p s x • ρ s
  map_one' := by simp [sign_one_permutation]
  map_mul' s t := by
    have ht : p t x = x := t.2
    rw [Subgroup.coe_mul, sign_mul_cocycle hπ, ht, map_mul, smul_mul_smul_comm]

theorem act (g : Γ) (x : X) (a : A) :
    (π.tprod ρ) g (Finsupp.single x 1 ⊗ₜ a) =
      Finsupp.single (p g x) 1 ⊗ₜ (sg π p g x • ρ g a) := by
  rw [Representation.tprod_apply, TensorProduct.map_tmul, pi_single hπ, ← TensorProduct.smul_tmul]
  simp

def jx (x : X) (g : Γ) : A →ₗ[k] (X →₀ k) ⊗[k] A :=
  (π.tprod ρ) g⁻¹ ∘ₗ TensorProduct.mk k _ A (Finsupp.single x 1)

omit hπ in
theorem orbit_jx_apply (x : X) (g : Γ) (a : A) :
    jx (π := π) ρ x g a = (π.tprod ρ) g⁻¹ (Finsupp.single x 1 ⊗ₜ a) := rfl

theorem jx_stabilizer_compat (x : X) (s : ArtinAllFieldsProofs.Dim.stabOf p x) (h : Γ) (a : A) :
    jx (π := π) ρ x ((ArtinAllFieldsProofs.Dim.stabOf p x).subtype s * h) (tw hπ ρ x s a) =
      jx (π := π) ρ x h a := by
  have hs : p s x = x := s.2
  have : Finsupp.single x 1 ⊗ₜ[k] tw hπ ρ x s a = (π.tprod ρ) s (Finsupp.single x 1 ⊗ₜ a) := by
    rw [act hπ ρ, hs]
    rfl
  simp only [orbit_jx_apply, Subgroup.subtype_apply, this, mul_inv_rev, map_mul,
    Module.End.mul_apply, inv_self_apply]

abbrev Y (x : X) : Rep.{0} k Γ :=
  Rep.ind (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (Rep.of (tw hπ ρ x))

theorem inc_comm (x : X) (g : Γ) :
    ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift (B := (X →₀ k) ⊗[k] A) (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x)
        (jx (π := π) ρ x) (jx_stabilizer_compat hπ ρ x) ∘ₗ
        Representation.ind (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) g =
      (π.tprod ρ) g ∘ₗ ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift (B := (X →₀ k) ⊗[k] A)
        (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) (jx (π := π) ρ x) (jx_stabilizer_compat hπ ρ x) := by
  refine LinearMap.ext fun z => ?_
  induction z using ArtinAllFieldsLemmas.MackeyInductionAcyclic.indV_induction with
  | h0 => simp only [map_zero]
  | hadd v w hv hw => simp only [map_add, hv, hw]
  | hmk h a => ?_
  change ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift (B := (X →₀ k) ⊗[k] A) _ _ (jx (π := π) ρ x) (jx_stabilizer_compat hπ ρ x)
      (Representation.ind (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) g (IndV.mk _ _ h a)) =
    (π.tprod ρ) g (ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift (B := (X →₀ k) ⊗[k] A) _ _ (jx (π := π) ρ x) (jx_stabilizer_compat hπ ρ x)
      (IndV.mk _ _ h a))
  rw [ind_mk, ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift_mk, ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift_mk]
  simp only [orbit_jx_apply, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

def inc (x : X) : Y hπ ρ x ⟶ Rep.of (X := (X →₀ k) ⊗[k] A) (π.tprod ρ) :=
  Rep.ofHom ⟨ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift (B := (X →₀ k) ⊗[k] A) (ArtinAllFieldsProofs.Dim.stabOf p x).subtype
      (tw hπ ρ x) (jx (π := π) ρ x) (jx_stabilizer_compat hπ ρ x), inc_comm hπ ρ x⟩

theorem mk_stab (x : X) {g g' : Γ} (h : p g x = p g' x) (a : A) :
    sg π p g x • IndV.mk (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) g⁻¹ (ρ g⁻¹ a) =
      sg π p g' x • IndV.mk (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) g'⁻¹ (ρ g'⁻¹ a) := by
  have hs : g⁻¹ * g' ∈ ArtinAllFieldsProofs.Dim.stabOf p x := by
    change p (g⁻¹ * g') x = x
    rw [map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul]
    simp
  have hs' : p (g⁻¹ * g') x = x := hs
  have := ArtinAllFieldsLemmas.MackeyInductionAcyclic.mk_mul (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) ⟨_, hs⟩ g'⁻¹
    (ρ g'⁻¹ a)
  have hc : sg π p g' x = sg π p g x * sg π p (g⁻¹ * g') x := by
    conv_lhs => rw [show g' = g * (g⁻¹ * g') by simp, sign_mul_cocycle hπ, hs']
  have e : tw hπ ρ x ⟨_, hs⟩ (ρ g'⁻¹ a) = sg π p (g⁻¹ * g') x • ρ g⁻¹ a := by
    change sg π p (g⁻¹ * g') x • ρ (g⁻¹ * g') (ρ g'⁻¹ a) = _
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]
  rw [← this, e, Subgroup.subtype_apply, Subgroup.coe_mk, mul_inv_cancel_right, hc, map_smul,
    smul_smul, mul_assoc, sign_mul_self_permutation hπ, mul_one]

open Classical in
def pf (x y : X) : A →ₗ[k] IndV (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) :=
  if h : ∃ g, p g x = y then
    sg π p h.choose x • (IndV.mk (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) h.choose⁻¹ ∘ₗ ρ h.choose⁻¹)
  else 0

theorem orbitProjection_eq (x : X) {y : X} (g : Γ) (h : p g x = y) (a : A) :
    pf hπ ρ x y a =
      sg π p g x • IndV.mk (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) g⁻¹ (ρ g⁻¹ a) := by
  have he : ∃ g, p g x = y := ⟨g, h⟩
  rw [pf, dif_pos he]
  exact mk_stab hπ ρ x (he.choose_spec.trans h.symm) a

theorem orbitProjection_eq_zero (x y : X) (h : ¬ ∃ g, p g x = y) : pf hπ ρ x y = 0 := by
  rw [pf, dif_neg h]

def prL (x : X) :
    (X →₀ k) ⊗[k] A →ₗ[k] IndV (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) :=
  TensorProduct.lift (Finsupp.lift _ k X (pf hπ ρ x))

theorem prL_single (x y : X) (a : A) :
    prL hπ ρ x (Finsupp.single y 1 ⊗ₜ a) = pf hπ ρ x y a := by
  simp [prL]

theorem prL_comm (x : X) (u : Γ) :
    prL hπ ρ x ∘ₗ (π.tprod ρ) u =
      Representation.ind (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x) u ∘ₗ prL hπ ρ x := by
  refine TensorProduct.ext' fun v a => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [add_tmul, map_add, hv, hw]
  | single y r =>
    rw [show (Finsupp.single y r : X →₀ k) ⊗ₜ[k] a = Finsupp.single y 1 ⊗ₜ (r • a) by
      rw [← TensorProduct.smul_tmul]; simp]
    generalize r • a = b
    simp only [LinearMap.comp_apply, act hπ ρ, prL_single]
    by_cases h : ∃ g, p g x = y
    · obtain ⟨g, rfl⟩ := h
      rw [orbitProjection_eq hπ ρ x g rfl, orbitProjection_eq hπ ρ x (u * g) (by simp)]
      simp only [map_smul]
      rw [sign_mul_cocycle hπ]
      rw [ind_mk]
      simp only [mul_inv_rev, map_smul, smul_smul]
      rw [← Module.End.mul_apply, ← map_mul]
      congr 1
      · rw [mul_comm (sg π p u _), mul_assoc, sign_mul_self_permutation hπ, mul_one]
      · simp
    · rw [orbitProjection_eq_zero hπ ρ x _ h, orbitProjection_eq_zero hπ ρ x]
      · simp
      rintro ⟨g, hg⟩
      exact h ⟨u⁻¹ * g, by simp [hg]⟩

def pr (x : X) : Rep.of (X := (X →₀ k) ⊗[k] A) (π.tprod ρ) ⟶ Y hπ ρ x :=
  Rep.ofHom ⟨prL hπ ρ x, prL_comm hπ ρ x⟩

theorem incL_prL (x y : X) (a : A) [Decidable (∃ g, p g x = y)] :
    ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift (B := (X →₀ k) ⊗[k] A) (ArtinAllFieldsProofs.Dim.stabOf p x).subtype (tw hπ ρ x)
        (jx (π := π) ρ x) (jx_stabilizer_compat hπ ρ x) (prL hπ ρ x (Finsupp.single y 1 ⊗ₜ a)) =
      if ∃ g, p g x = y then Finsupp.single y 1 ⊗ₜ a else 0 := by
  rw [prL_single]
  split_ifs with h
  · obtain ⟨g, rfl⟩ := h
    rw [orbitProjection_eq hπ ρ x g rfl, map_smul, ArtinAllFieldsLemmas.MackeyInductionAcyclic.indLift_mk, orbit_jx_apply, inv_inv,
      act hπ ρ, ← TensorProduct.tmul_smul, smul_smul, sign_mul_self_permutation hπ, one_smul, self_inv_apply]
  · simp [orbitProjection_eq_zero hπ ρ x y h]

theorem pr_comp_inc_single_tmul (x y : X) (a : A) [Decidable (∃ g, p g x = y)] :
    (pr hπ ρ x ≫ inc hπ ρ x).hom (Finsupp.single y 1 ⊗ₜ a) =
      if ∃ g, p g x = y then Finsupp.single y 1 ⊗ₜ a else 0 := by
  rw [Rep.hom_comp]
  exact incL_prL hπ ρ x y a

theorem isZero_signed (n : ℕ)
    (h : ∀ x, IsZero (groupHomology (Rep.of (tw hπ ρ x)) n)) :
    IsZero (groupHomology (Rep.of (X := (X →₀ k) ⊗[k] A) (π.tprod ρ)) n) := by
  classical
  let s : Setoid X := ⟨fun a b => ∃ g, p g a = b, fun a => ⟨1, by simp⟩,
    fun {a b} ⟨g, hg⟩ => ⟨g⁻¹, by simp [← hg]⟩,
    fun {a b c} ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, by simp [hg, hg']⟩⟩
  refine ArtinAllFieldsLemmas.MackeyInductionAcyclic.isZero_of_decomp (fun q : Quotient s => Y hπ ρ q.out)
    (fun q => pr hπ ρ q.out) (fun q => inc hπ ρ q.out) (fun m => ?_) n
    fun q => (h q.out).of_iso (groupHomology.indIso _ _ n)
  induction m using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun t _ => Finset.sum_eq_zero fun q _ => map_zero _⟩
  | add v w hv hw =>
    obtain ⟨a, ha⟩ := hv
    obtain ⟨b, hb⟩ := hw
    refine ⟨a ∪ b, fun t ht => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [ha t (Finset.union_subset_left ht), hb t (Finset.union_subset_right ht)]
  | tmul v a =>
    induction v using Finsupp.induction_linear with
    | zero =>
      refine ⟨∅, fun t _ => ?_⟩
      rw [zero_tmul]
      exact Finset.sum_eq_zero fun q _ => map_zero _
    | add v w hv hw =>
      obtain ⟨b, hb⟩ := hv
      obtain ⟨c, hc⟩ := hw
      refine ⟨b ∪ c, fun t ht => ?_⟩
      simp only [add_tmul, map_add, Finset.sum_add_distrib]
      rw [hb t (Finset.union_subset_left ht), hc t (Finset.union_subset_right ht)]
    | single y r =>
      rw [show (Finsupp.single y r : X →₀ k) ⊗ₜ[k] a = Finsupp.single y 1 ⊗ₜ (r • a) by
        rw [← TensorProduct.smul_tmul]; simp]
      refine ⟨{Quotient.mk s y}, fun t ht => ?_⟩
      rw [Finset.sum_eq_single_of_mem (Quotient.mk s y) (ht (Finset.mem_singleton_self _))]
      · have e : ∃ g, p g (Quotient.mk s y).out = y :=
          Quotient.exact (Quotient.out_eq (Quotient.mk s y))
        rw [pr_comp_inc_single_tmul hπ ρ, if_pos e]
      · intro q _ hq
        rw [pr_comp_inc_single_tmul hπ ρ, if_neg]
        intro e
        exact hq ((Quotient.out_eq q).symm.trans (Quotient.sound (e : s.r _ y)))

end ArtinAllFieldsLemmas.SignedResolutionBound
