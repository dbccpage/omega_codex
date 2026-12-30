import Mathlib
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f6_61

section crit
variable {k Z V : Type} [Field k] [CommRing Z] [AddCommGroup V] [Module k V] (ρ : Z →+* Module.End k V) (χ : Z →+* k)

def EigenDifferenceSpan : Submodule k (Module.End k V) := Submodule.span k (Set.range fun z => ρ z - χ z • (1 : Module.End k V))

def GeneratedOperatorAlgebra₄ : Subalgebra k (Module.End k V) := Algebra.adjoin k (Set.range ρ)

theorem mul_comm_of_mem_operatorAlgebra {a b : Module.End k V} (ha : a ∈ GeneratedOperatorAlgebra₄ ρ) (hb : b ∈ GeneratedOperatorAlgebra₄ ρ) : a * b = b * a := by
  have h : ∀ z, ∀ x ∈ GeneratedOperatorAlgebra₄ ρ, Commute (ρ z) x := by
    intro z x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact (Commute.all z w).map ρ
    | algebraMap r => exact (Algebra.commutes r _).symm
    | add x y _ _ hx hy => exact hx.add_right hy
    | mul x y _ _ hx hy => exact hx.mul_right hy
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨w, rfl⟩ := hx; exact h w b hb
  | algebraMap r => exact Algebra.commutes r _
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

theorem sub_smul_one_mem_operatorAlgebra (z : Z) : ρ z - χ z • (1 : Module.End k V) ∈ GeneratedOperatorAlgebra₄ ρ :=
  sub_mem (Algebra.subset_adjoin ⟨z, rfl⟩) (Subalgebra.smul_mem _ (one_mem _) _)

theorem mul_mem_Ms_of_mem_Al {a s : Module.End k V} (ha : a ∈ GeneratedOperatorAlgebra₄ ρ) (hs : s ∈ EigenDifferenceSpan ρ χ) : a * s ∈ EigenDifferenceSpan ρ χ := by
  induction ha using Algebra.adjoin_induction generalizing s with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      have e : ρ w * (ρ z - χ z • 1) = (ρ (w * z) - χ (w * z) • 1) - χ z • (ρ w - χ w • 1) := by
        simp only [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul, map_mul, mul_comm (χ z) (χ w)]
        abel
      rw [e]
      exact sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | algebraMap r => rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hs
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem (hx hs) (hy hs)
  | mul x y _ _ hx hy => rw [mul_assoc]; exact hx (hy hs)

theorem crit [FiniteDimensional k V]
    (h : ∀ x : V, (∀ z, ∃ m : ℕ, ((ρ z - χ z • (1 : Module.End k V)) ^ m) x = 0) → x = 0) :
    (1 : Module.End k V) ∈ EigenDifferenceSpan ρ χ := by
  by_contra hn
  letI : CommRing (GeneratedOperatorAlgebra₄ ρ) :=
    { (inferInstance : Ring (GeneratedOperatorAlgebra₄ ρ)) with mul_comm := fun a b => Subtype.ext (mul_comm_of_mem_operatorAlgebra ρ a.2 b.2) }
  haveI : FiniteDimensional k (GeneratedOperatorAlgebra₄ ρ) := Module.Finite.of_injective (GeneratedOperatorAlgebra₄ ρ).val.toLinearMap Subtype.val_injective
  haveI : IsArtinianRing (GeneratedOperatorAlgebra₄ ρ) := IsArtinianRing.of_finite k (GeneratedOperatorAlgebra₄ ρ)
  let I : Ideal (GeneratedOperatorAlgebra₄ ρ) :=
    { carrier := {a | a.1 ∈ EigenDifferenceSpan ρ χ}
      add_mem' := fun ha hb => (EigenDifferenceSpan ρ χ).add_mem ha hb
      zero_mem' := (EigenDifferenceSpan ρ χ).zero_mem
      smul_mem' := fun c a ha => mul_mem_Ms_of_mem_Al ρ χ c.2 ha }
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes (R := GeneratedOperatorAlgebra₄ ρ) (M := GeneratedOperatorAlgebra₄ ρ)
    ⟨fun n => OrderDual.toDual (I ^ n), fun a b hab => Ideal.pow_le_pow_right hab⟩
  have hm' : I ^ m = I ^ (m + 1) := hm (m + 1) (by omega)
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I (I ^ m)
    (IsNoetherian.noetherian _) (by rw [smul_eq_mul, ← pow_succ']; exact hm'.le)
  have hr0 : r.1 = 0 := by
    refine LinearMap.ext fun v => h (r.1 v) fun z => ⟨m, ?_⟩
    have hz : (⟨_, sub_smul_one_mem_operatorAlgebra ρ χ z⟩ : GeneratedOperatorAlgebra₄ ρ) ∈ I := Submodule.subset_span ⟨z, rfl⟩
    have e := congrArg Subtype.val (hr _ (Ideal.pow_mem_pow hz m))
    simp only [smul_eq_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero] at e
    have e2 : ((ρ z - χ z • (1 : Module.End k V)) ^ m) * r.1 = 0 := by
      rw [mul_comm_of_mem_operatorAlgebra ρ (pow_mem (sub_smul_one_mem_operatorAlgebra ρ χ z) m) r.2]; exact e
    exact LinearMap.congr_fun e2 v
  have : r.1 - 1 ∈ EigenDifferenceSpan ρ χ := hr1
  rw [hr0, zero_sub, Submodule.neg_mem_iff] at this
  exact hn this

theorem crit_conv {u : Module.End k V} (hu : u ∈ EigenDifferenceSpan ρ χ) (hi : ∀ y, u y = 0 → y = 0) {x : V}
    (hx : ∀ z, ∃ m : ℕ, ((ρ z - χ z • (1 : Module.End k V)) ^ m) x = 0) : x = 0 := by
  letI : CommRing (GeneratedOperatorAlgebra₄ ρ) :=
    { (inferInstance : Ring (GeneratedOperatorAlgebra₄ ρ)) with mul_comm := fun a b => Subtype.ext (mul_comm_of_mem_operatorAlgebra ρ a.2 b.2) }
  let I : Ideal (GeneratedOperatorAlgebra₄ ρ) :=
    { carrier := {a | a.1 x = 0}
      add_mem' := fun {a b} ha hb => by
        show a.1 x + b.1 x = 0
        rw [show a.1 x = 0 from ha, show b.1 x = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c a ha => by
        show c.1 (a.1 x) = 0
        rw [show a.1 x = 0 from ha, map_zero] }
  have key : ∃ hA : u ∈ GeneratedOperatorAlgebra₄ ρ, (⟨u, hA⟩ : GeneratedOperatorAlgebra₄ ρ) ∈ I.radical := by
    clear hi
    induction hu using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨z, rfl⟩ := ha
      obtain ⟨m, hm⟩ := hx z
      exact ⟨sub_smul_one_mem_operatorAlgebra ρ χ z, m, hm⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨A, hA⟩ := ha; obtain ⟨A', hA'⟩ := hb
      exact ⟨add_mem A A', add_mem hA hA'⟩
    | smul r a _ ha =>
      obtain ⟨A, hA⟩ := ha
      refine ⟨Subalgebra.smul_mem _ A r, ?_⟩
      have : (⟨r • a, Subalgebra.smul_mem _ A r⟩ : GeneratedOperatorAlgebra₄ ρ) = algebraMap k (GeneratedOperatorAlgebra₄ ρ) r * ⟨a, A⟩ :=
        Subtype.ext (Algebra.smul_def r a)
      rw [this]
      exact Ideal.mul_mem_left _ _ hA
  obtain ⟨hA, m, hm⟩ := key
  have hm' : (u ^ m) x = 0 := hm
  clear hm hx I
  induction m generalizing x with
  | zero => exact hm'
  | succ m ih =>
    rw [pow_succ'] at hm'
    exact ih (hi _ hm')
end crit

theorem split {k : Type} [Field k] {n m l : ℕ} (D : Matrix (Fin n) (Fin n) k) (d : Matrix (Fin l) (Fin n) k)
    (e : Matrix (Fin n) (Fin m) k) (h : ∀ x, d *ᵥ x = 0 → D *ᵥ x ∈ LinearMap.range e.mulVecLin) :
    ∃ (a : Matrix (Fin m) (Fin n) k) (b : Matrix (Fin n) (Fin l) k), D = e * a + b * d := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective d.mulVecLin.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective e.mulVecLin.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  have hd : ∀ x, d *ᵥ (x - G (d *ᵥ x)) = 0 := by
    intro x
    have h1 : G (d *ᵥ x) = g (d.mulVecLin.rangeRestrict x) :=
      (LinearMap.congr_fun hG (d.mulVecLin.rangeRestrict x))
    have h2 : d *ᵥ g (d.mulVecLin.rangeRestrict x) = d *ᵥ x :=
      congrArg Subtype.val (LinearMap.congr_fun hg (d.mulVecLin.rangeRestrict x))
    rw [mulVec_sub, h1, h2, sub_self]
  let T : (Fin n → k) →ₗ[k] LinearMap.range e.mulVecLin :=
    (D.mulVecLin - (D.mulVecLin ∘ₗ G ∘ₗ d.mulVecLin)).codRestrict _ fun x => by
      have := h _ (hd x)
      rwa [mulVec_sub] at this
  refine ⟨LinearMap.toMatrix' (r ∘ₗ T), LinearMap.toMatrix' (D.mulVecLin ∘ₗ G), ?_⟩
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  have h3 : e *ᵥ r (T x) = D *ᵥ x - D *ᵥ G (d *ᵥ x) := congrArg Subtype.val (LinearMap.congr_fun hr (T x))
  simp only [LinearMap.comp_apply, mulVecLin_apply]
  rw [h3, sub_add_cancel]

theorem clear {B : Type} [CommRing B] (p : Ideal B) [p.IsPrime] {n m : ℕ} (M : Matrix (Fin n) (Fin m) p.ResidueField) :
    ∃ s : B, s ∉ p ∧ ∃ N : Matrix (Fin n) (Fin m) B,
      N.map (algebraMap B p.ResidueField) = algebraMap B p.ResidueField s • M := by
  have hf : ∀ a : p.ResidueField, ∃ b s : B, s ∉ p ∧
      algebraMap B p.ResidueField b = algebraMap B p.ResidueField s * a := by
    intro a
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B ⧸ p) a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hs : s ∉ p := fun h => nonZeroDivisors.ne_zero hy (Ideal.Quotient.eq_zero_iff_mem.2 h)
    refine ⟨b, s, hs, ?_⟩
    have e : ∀ c : B, algebraMap (B ⧸ p) p.ResidueField (Ideal.Quotient.mk p c) = algebraMap B p.ResidueField c :=
      fun c => (IsScalarTower.algebraMap_apply B (B ⧸ p) p.ResidueField c).symm
    rw [e, e, mul_div_cancel₀]
    exact mt Ideal.algebraMap_residueField_eq_zero.1 hs
  choose b s hs hb using fun x : Fin n × Fin m => hf (M x.1 x.2)
  refine ⟨∏ x, s x, fun h => ?_, Matrix.of fun i j => (∏ x ∈ Finset.univ.erase (i, j), s x) * b (i, j), ?_⟩
  · obtain ⟨x, _, hx⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
    exact hs x hx
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [map_mul, hb, ← mul_assoc, ← map_mul, mul_comm _ (s (i, j)), Finset.mul_prod_erase _ _ (Finset.mem_univ _)]

end ArtinGaloisProofs.f6_61
