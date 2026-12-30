import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralizerNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Pullback

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative AbsoluteGrothendieck.SecondMomentDistributions Module
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open LinearMap (funLeft ker range)
section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
theorem c2_rn (f : V →ₗ[K] V') (X : Submodule K V) [FiniteDimensional K X] : finrank K (X.map f) + finrank K ↥(X ⊓ ker f) = finrank K X := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict X), LinearMap.range_domRestrict, LinearMap.ker_domRestrict]
  congr 1
  rw [← (Submodule.comapSubtypeEquivOfLe (inf_le_left : X ⊓ ker f ≤ X)).finrank_eq, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
variable [FiniteDimensional K V] (D : End K V)
theorem c2_st (j : ℕ) : finrank K (range (D ^ j)) = finrank K (range (D ^ (j + 1))) + finrank K ↥(ker D ⊓ range (D ^ j)) := by
  have := c2_rn D (range (D ^ j))
  rw [← LinearMap.range_comp, inf_comm] at this
  rw [pow_succ']; exact this.symm
variable {D} {n : ℕ} (h : D ^ (n + 1) = 0)
include h
theorem c2_up : finrank K V ≤ finrank K (ker D) + n * finrank K ↥(ker D ⊓ range D) := by
  have a : ∀ i j, D ^ (i + (j + 1)) = 0 → finrank K (range (D ^ (j + 1))) ≤ i * finrank K ↥(ker D ⊓ range D) := fun i => by
    induction i with
    | zero => intro j e; rw [zero_add] at e; rw [e]; simp
    | succ i ih =>
      intro j e
      have u := ih (j + 1) (by rwa [show i + (j + 1 + 1) = i + 1 + (j + 1) by omega])
      have v : finrank K ↥(ker D ⊓ range (D ^ (j + 1))) ≤ finrank K ↥(ker D ⊓ range D) := Submodule.finrank_mono (inf_le_inf_left _ (by rw [pow_succ']; exact LinearMap.range_comp_le_range _ _))
      rw [c2_st D (j + 1), Nat.succ_mul]; omega
  have b := c2_st D 0
  have c := a n 0 h
  rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top, inf_top_eq, zero_add, pow_one] at b
  rw [zero_add, pow_one] at c
  omega
theorem c2_lo : (n + 1) * finrank K (range (D ^ n)) ≤ finrank K V := by
  have a : ∀ i j, i + j = n → (i + 1) * finrank K (range (D ^ n)) ≤ finrank K (range (D ^ j)) := fun i => by
    induction i with
    | zero => intro j e; obtain rfl : j = n := by omega
              simp
    | succ i ih =>
      intro j e
      have u := ih (j + 1) (by omega)
      have v : finrank K (range (D ^ n)) ≤ finrank K ↥(ker D ⊓ range (D ^ j)) := Submodule.finrank_mono (le_inf (by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', h]; rfl) (by rw [← e, add_comm, pow_add]; exact LinearMap.range_comp_le_range _ _))
      rw [c2_st D j, Nat.succ_mul]; omega
  have := a n 0 rfl
  rwa [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top] at this
end
section
variable (p : ℕ) [hp : Fact p.Prime]
theorem sub_one_pow_pred_eq_geom_sum {W : Type} [AddCommGroup W] [Module (ZMod p) W] (S : End (ZMod p) W) (e : S ^ p = 1) : (S - 1) ^ (p - 1 + 1) = 0 ∧ (S - 1) ^ (p - 1) = ∑ j ∈ Finset.range p, S ^ j := by
  open Polynomial in
  have a : (X - 1 : (ZMod p)[X]) ^ p = X ^ p - 1 := by rw [sub_pow_char, one_pow]
  have b : (X - 1 : (ZMod p)[X]) ^ (p - 1) = ∑ j ∈ Finset.range p, X ^ j := mul_left_cancel₀ (X_sub_C_ne_zero (1 : ZMod p)) (by
    rw [map_one, ← pow_succ', Nat.sub_add_cancel hp.1.pos, a, mul_geom_sum])
  refine ⟨?_, by simpa using congrArg (aeval S) b⟩
  rw [Nat.sub_add_cancel hp.1.pos]
  simpa [e] using congrArg (aeval S) a
variable (G : Type) {G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
def c2H : Submodule (ZMod p) (G → ZMod p) where
  carrier := {f | IsLocallyConstant f ∧ ∀ x y, f (x * y) = f x + f y}
  add_mem' a b := ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  zero_mem' := ⟨.const 0, by simp⟩
  smul_mem' c f a := ⟨a.1.comp (c • ·), fun x y => by simp [a.2, mul_add]⟩
variable {G}
def c2P (f : G' →* G) (c : Continuous f) : c2H p G →ₗ[ZMod p] c2H p G' := (funLeft _ _ f).restrict fun l m => ⟨m.1.comp_continuous c, fun x y => by simp [LinearMap.funLeft_apply, m.2]⟩
variable {p}
theorem c2_hom (f : c2H p G) : ∃ χ : G →* Multiplicative (ZMod p), Continuous χ ∧ ∀ g, (χ g).toAdd = f.1 g :=
  ⟨.mk' (fun g => ofAdd (f.1 g)) fun x y => congrArg ofAdd (f.2.2 x y), f.2.1.continuous, fun _ => rfl⟩
theorem toAdd_mem_characters {χ : G →* Multiplicative (ZMod p)} (c : Continuous χ) : (fun g => (χ g).toAdd) ∈ c2H p G := ⟨(IsLocallyConstant.iff_continuous _).2 c, fun x y => by simp⟩
theorem c2_one (f : c2H p G) : f.1 1 = 0 := by simpa using f.2.2 1 1
theorem c2_inv (f : c2H p G) (x : G) : f.1 x⁻¹ = -f.1 x := eq_neg_of_add_eq_zero_left (by rw [← f.2.2, inv_mul_cancel, c2_one])
theorem c2_pow (f : c2H p G) (x : G) (n : ℕ) : f.1 (x ^ n) = n * f.1 x := by
  induction n with
  | zero => simp [c2_one]
  | succ n i => rw [pow_succ, f.2.2, i]; push_cast; ring
theorem c2_den (f : c2H p G) {A : Set G} (d : Dense (Subgroup.closure A : Set G)) (e : ∀ x ∈ A, f.1 x = 0) : f = 0 := by
  refine Subtype.ext (funext fun g => ?_)
  refine closure_minimal (t := {g | f.1 g = 0}) (fun x m => ?_) (f.2.1.isClosed_fiber 0) (d g)
  induction m using closure_induction with
  | mem x m => exact e x m
  | one => exact c2_one f
  | mul x y _ _ a b => exact (f.2.2 x y).trans (by rw [a, b, add_zero])
  | inv x _ a => exact (c2_inv f x).trans (by rw [a, neg_zero])
theorem c2_rk {n : ℕ} {x : Fin n → G} (d : Dense (Subgroup.closure (Set.range x) : Set G)) (h : ∀ a : Fin n → ZMod p, ∃ d, Z1 ⊤ (1 : Representation ℤ G (ZMod p)) d ∧ d ∘ x = a) : FiniteDimensional (ZMod p) (c2H p G) ∧ finrank (ZMod p) (c2H p G) = n := by
  let E : c2H p G →ₗ[ZMod p] Fin n → ZMod p := (funLeft _ _ x).domRestrict _
  have e := LinearEquiv.ofBijective E ⟨(injective_iff_map_eq_zero E).2 fun f o => c2_den f d (by rintro _ ⟨i, rfl⟩; exact congrFun o i), fun a => by
    obtain ⟨d, z, rfl⟩ := h a
    exact ⟨⟨d, (by simpa using z1_top.1 z : IsLocallyConstant d ∧ ∀ g h, d (g * h) = d g + d h)⟩, rfl⟩⟩
  exact ⟨e.symm.finiteDimensional, by simpa using e.finrank_eq⟩
end
end ProPGrothendieck.SO.V
