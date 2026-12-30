import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.Degree
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CapSurjectivity
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
open ArtinGaloisProofs.CapProductCycle
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ComponentAveragedIntersection (r b : ℕ) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (u x : ℕ → X.H) : ℂ :=
  (AveragedIntersectionCount X r u (fun i : Fin b => smear X (x i, q)) : ℂ)

lemma SJ_congr_of_eq_on_initial (r b : ℕ) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {u u' x x' : ℕ → X.H} (hu : ∀ l < r, u l = u' l)
    (hx : ∀ l < b, x l = x' l) : ComponentAveragedIntersection X r b q u x = ComponentAveragedIntersection X r b q u' x' := by
  simp only [ComponentAveragedIntersection, hx _ (Fin.isLt _), AveragedIntersectionCount]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => Is_congr X r fun l _ => ?_)
  simp only [cat]
  split_ifs with h
  · exact hu l h
  all_goals rfl

lemma SJ_act_invariant (hS : X.Std) (g : GL (Fin N) K) (r b : ℕ) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (u x : ℕ → X.H)
    (hx : ∀ l < b, x l ∈ X.cone) :
    ComponentAveragedIntersection X r b (iK K N g • q) (fun i => X.act g (u i)) (fun i => X.act g (x i)) = ComponentAveragedIntersection X r b q u x := by
  simp only [ComponentAveragedIntersection]
  rw [← Jc_act_map_eq X g r b u (fun i : Fin b => smear X (x i, q)) fun i => smear_good X]
  refine congrArg (fun ν => ((AveragedIntersectionCount X r (fun i => X.act g (u i)) ν : ℝ) : ℂ)) (funext fun i => ?_)
  exact smear_act X hS g (z := (x i, q)) (hx _ i.isLt)

lemma SJ_zero_right_eq_zero (r : ℕ) (hr : r = Fintype.card X.ι + 1) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (u x : ℕ → X.H)
    (hu : ∀ l < r, u l ∈ X.cone) : ComponentAveragedIntersection X r 0 q u x = 0 := by
  rw [ComponentAveragedIntersection, Complex.ofReal_eq_zero]
  by_contra hne
  obtain ⟨t, s, y, ht, -, -, e⟩ := exists_sum_smul_eq_of_Jc_ne_zero X r 0 (by omega) u _ (fun i => i.elim0) ∅ (fun i => i.elim0) hne
  rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_range] at e
  have := congrFun (pointed X (fun i : Fin r => t i) (fun i => (ht _ i.isLt).le) _ (fun i _ => hu _ i.isLt) e)
    ⟨0, by omega⟩
  exact (ht 0 (by omega)).ne' this

lemma SJ_alternating_face_sum_eq (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (r b : ℕ) (u x : ℕ → X.H) (hrb : r + (b + 1) = Fintype.card X.ι + 2)
    (hu : ∀ l < r, u l ∈ X.cone) :
    ∑ l ∈ Finset.range r, (-1 : ℂ) ^ l * ComponentAveragedIntersection X (r - 1) (b + 1) q (fun k => u (sk l k)) x =
      ∑ j ∈ Finset.range (b + 1), (-1 : ℂ) ^ (r + j) * ComponentAveragedIntersection X r b q u fun k => x (sk j k) := by
  have h := sub_eq_zero.1 (Jc_boundary_eq_zero X r b hrb u hu (fun i : Fin (b + 1) => smear X (x i, q)) fun i => smear_good X)
  simp only [sk_val] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℝ) ^ (r + j) * AveragedIntersectionCount X r u fun k : Fin b => smear X (x (sk j k), q))] at h
  simp only [ComponentAveragedIntersection]
  exact_mod_cast h

def CarriesIntersectionCounts (C : Set X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (L : ℕ) (x : ℕ → X.H) : Prop :=
  ∀ r b : ℕ, r + b = Fintype.card X.ι + 1 → ∀ u w : ℕ → X.H, (∀ l < r, u l ∈ X.cone) →
    (∀ l < b, ∃ i < L, w l = x i) → ComponentAveragedIntersection X r b q u w ≠ 0 → Meets X C r u

lemma exists_compact_subset_cone_carr (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (L : ℕ) (x : ℕ → X.H) : ∃ C, IsCompact C ∧ C ⊆ X.cone ∧ CarriesIntersectionCounts X C q L x := by
  have hg : ∀ i : Fin L, ∃ C, IsCompact C ∧ C ⊆ X.cone ∧ ∀ᵐ y ∂smear X (x i, q), y ∈ C :=
    fun i => (smear_good X).cpt
  choose Ci h1 h2 h3 using hg
  refine ⟨⋃ b : Fin (Fintype.card X.ι + 2), mix X b (⋃ i, Ci i), isCompact_iUnion fun b => mix_compact X _ (isCompact_iUnion h1),
    Set.iUnion_subset fun b => mix_cone X _ (Set.iUnion_subset h2), fun r b hrb u w hu hw hne => ?_⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact absurd (SJ_zero_right_eq_zero X r (by omega) q u w hu) hne
  obtain ⟨t, ht, hs⟩ := meets_of_Jc_ne_zero X r b hb hrb u (fun i : Fin b => smear X (w i, q)) (fun i => smear_good X) (⋃ i, Ci i)
    (fun j => by
      obtain ⟨i, hi, e⟩ := hw j j.isLt
      rw [e]
      exact (h3 ⟨i, hi⟩).mono fun y hy => Set.mem_iUnion.2 ⟨_, hy⟩)
    (fun e => hne (by rw [ComponentAveragedIntersection, e, Complex.ofReal_zero]))
  exact ⟨t, ht, Set.mem_iUnion.2 ⟨⟨b, by omega⟩, hs⟩⟩

lemma ρ_mul (b : Bool) (g h : GL (Fin N) K) : X.ρ b (g * h) = X.ρ b g * X.ρ b h := by
  cases b
  · exact tensorRep_mul X g h
  · simp only [Setup.ρ, if_true]
    rw [_root_.mul_inv_rev, tensorRep_mul, Matrix.transpose_mul]

lemma mk_act (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) :
    (QuotientGroup.mk (iK K N g * a * u) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • QuotientGroup.mk a := by
  rw [QuotientGroup.mk_mul_of_mem _ hu]; rfl

def spreadCoefficient (r b : ℕ) (q₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (y x : ℕ → X.H) (g : GL (Fin N) K) : ℂ :=
  if iK K N g • q₀ = q then ComponentAveragedIntersection X r b q y (fun i => X.act g (x i)) else 0

lemma finite_support_wgt (hS : X.Std) (r b : ℕ) (hrb : r + b = Fintype.card X.ι + 1) (q₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (y x : ℕ → X.H)
    (hy : ∀ l < r, y l ∈ X.cone) (hx : ∀ l < b, x l ∈ X.cone) : (Function.support (spreadCoefficient X r b q₀ q y x)).Finite := by
  obtain ⟨C, hC, hC', hcar⟩ := exists_compact_subset_cone_carr X q₀ b x
  refine (meets_fin X hS hC hC' q₀ q y hy).subset fun g hg => ?_
  simp only [spreadCoefficient, Function.mem_support, ne_eq, ite_eq_right_iff, not_forall, exists_prop] at hg
  refine ⟨hg.1, hcar r b hrb _ x (fun l hl => ArtinGaloisProofs.z6quo.act_cone X _ (hy l hl)) (fun l hl => ⟨l, hl, rfl⟩) fun e => hg.2 ?_⟩
  rw [← SJ_act_invariant X hS g r b q₀ _ x hx, hg.1] at e
  rw [← e]
  exact SJ_congr_of_eq_on_initial X r b q (fun l _ => by rw [← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]) fun _ _ => rfl

def prj (r b : ℕ) (q₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (y x : ℕ → X.H) (v : X.δ → ℂ) : X.δ → ℂ :=
  fun ξ => ∑ᶠ g : GL (Fin N) K, spreadCoefficient X r b q₀ q y x g * (X.ρ true g *ᵥ v) ξ

def testElement (r b : ℕ) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (y : ℕ → X.H) (ξ : X.δ) (q₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (x : ℕ → X.H) : X.δ → ℂ :=
  fun η => ∑ᶠ g : GL (Fin N) K, spreadCoefficient X r b q₀ q y x g * (X.ρ false g⁻¹ *ᵥ Pi.single ξ 1) η

variable (hS : X.Std) (r b : ℕ) (hrb : r + b = Fintype.card X.ι + 1)
include hS hrb

lemma prj_eqv (g : GL (Fin N) K) (q₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (y x : ℕ → X.H) (v : X.δ → ℂ)
    (hy : ∀ l < r, y l ∈ X.cone) (hx : ∀ l < b, x l ∈ X.cone) :
    prj X r b q₀ (iK K N g • q) (fun i => X.act g (y i)) x v = X.ρ true g *ᵥ prj X r b q₀ q y x v := by
  funext ξ
  simp only [Matrix.mulVec, dotProduct, prj]
  rw [← finsum_lin _ _ _ fun η _ => (finite_support_wgt X hS r b hrb q₀ q y x hy hx).subset (Function.support_mul_subset_left _ _),
    ← finsum_comp_equiv (Equiv.mulLeft g)]
  refine finsum_congr fun h => ?_
  have hw : spreadCoefficient X r b q₀ (iK K N g • q) (fun i => X.act g (y i)) x (g * h) = spreadCoefficient X r b q₀ q y x h := by
    simp only [spreadCoefficient, map_mul, mul_smul, smul_left_cancel_iff, ArtinGaloisProofs.z6quo.act_mul]
    rw [SJ_act_invariant X hS g r b q y (fun i => X.act h (x i)) fun l hl => ArtinGaloisProofs.z6quo.act_cone X _ (hx l hl)]
  simp only [Equiv.coe_mulLeft, hw, ρ_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ζ _ => by ring

lemma tst_equivariant (g : GL (Fin N) K) (q₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (y x : ℕ → X.H) (ξ : X.δ)
    (hy : ∀ l < r, y l ∈ X.cone) (hx : ∀ l < b, x l ∈ X.cone) :
    testElement X r b q y ξ (iK K N g • q₀) (fun i => X.act g (x i)) = X.ρ false g *ᵥ testElement X r b q y ξ q₀ x := by
  funext η
  simp only [Matrix.mulVec, dotProduct, testElement]
  rw [← finsum_lin _ _ _ fun ζ _ => (finite_support_wgt X hS r b hrb q₀ q y x hy hx).subset (Function.support_mul_subset_left _ _),
    ← finsum_comp_equiv (Equiv.mulRight g⁻¹)]
  refine finsum_congr fun h => ?_
  have hw : spreadCoefficient X r b (iK K N g • q₀) q y (fun i => X.act g (x i)) (h * g⁻¹) = spreadCoefficient X r b q₀ q y x h := by
    simp only [spreadCoefficient, ← ArtinGaloisProofs.z6quo.act_mul, ← mul_smul, ← map_mul, inv_mul_cancel_right]
  simp only [Equiv.coe_mulRight, hw, _root_.mul_inv_rev, inv_inv, ρ_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ζ _ => by ring

lemma tst_dotProduct_eq_prj (q₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (y x : ℕ → X.H) (ξ : X.δ) (v : X.δ → ℂ)
    (hy : ∀ l < r, y l ∈ X.cone) (hx : ∀ l < b, x l ∈ X.cone) :
    testElement X r b q y ξ q₀ x ⬝ᵥ v = prj X r b q₀ q y x v ξ := by
  rw [dotProduct_comm]
  simp only [dotProduct, prj, testElement]
  rw [← finsum_lin _ _ _ fun ζ _ => (finite_support_wgt X hS r b hrb q₀ q y x hy hx).subset (Function.support_mul_subset_left _ _)]
  refine finsum_congr fun g => ?_
  have h := dot_rho X g v (X.ρ false g⁻¹ *ᵥ Pi.single ξ 1)
  have h1 : X.ρ false g * X.ρ false g⁻¹ = 1 := by
    rw [← ρ_mul, mul_inv_cancel]
    exact tensorRep_one X
  rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, dotProduct_single, mul_one, Bool.not_false] at h
  rw [h, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun η _ => by ring

end ArtinGaloisProofs.IntersectionSignPoincareDuality
