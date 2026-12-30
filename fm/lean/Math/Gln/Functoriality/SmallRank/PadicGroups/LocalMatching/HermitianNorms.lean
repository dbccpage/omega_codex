import Gln.Functoriality.SmallRank.NumberFields.Landherr.FiniteRingHilbert90
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.Main
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.NonSplitPlaces
section
open scoped WithZeroTopology Matrix
open WithZero DefiniteUnitaryGroup Matrix
namespace UnitaryBaseChange.LocalMatchingReduction₂
open UnitaryTraceComparison.Loc

theorem herm_cong' {k R : Type} [CommRing k] [StarRing k] [Ring R] [StarRing R] [Algebra k R] [StarModule k R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [ContinuousStar R] [ContinuousConstSMul k R]
    (O : Subring R) (hO : IsCompact (O : Set R)) (hs : ∀ x ∈ O, star x ∈ O) (c0 : k) (hcs : star c0 = c0)
    (hO' : ∀ x ∈ O, c0 • x ∈ O)
    (h0 : ∀ x : R, (∀ m : ℕ, ∃ y ∈ O, x = c0 ^ m • y) → x = 0) {β : R} (hβ : β ∈ O) (hβ' : β + star β = 1)
    (hc : ∀ x, x * star β = star β * x) {y : R} (hy : y ∈ O) (hy' : star y = y) :
    ∃ z ∈ O, star z + z + c0 • (star z * z) = y := by
  have hpow : ∀ m : ℕ, ∀ x ∈ O, c0 ^ m • x ∈ O := fun m => by
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih => intro x hx; rw [pow_succ', mul_smul]; exact hO' _ (ih x hx)
  let F : R → R := fun z => y - (star z + z + c0 • (star z * z))
  have hF : Continuous F := by fun_prop
  let Cs : ℕ → Set R := fun m => (O : Set R) ∩ F ⁻¹' ((fun y => c0 ^ m • y) '' (O : Set R))
  have hcl : ∀ m, IsClosed (Cs m) := fun m =>
    hO.isClosed.inter ((hO.image (continuous_const_smul _)).isClosed.preimage hF)
  have hne : ∀ m, (Cs m).Nonempty := fun m => by
    induction m with
    | zero => exact ⟨0, zero_mem O, y, hy, by simp [F]⟩
    | succ m ih =>
      obtain ⟨z, hz, e, he, h⟩ := ih
      have hz : z ∈ O := hz
      have he : e ∈ O := he
      have h1 : star (F z) = F z := by
        simp only [F, star_sub, star_add, star_smul, hcs, star_mul, star_star, hy', add_comm]
      have h2 : F z ∈ O := h ▸ hpow m e he
      refine ⟨z + β * F z, add_mem hz (mul_mem hβ h2),
        -(star β * e * z + star z * β * e + star β * e * (β * F z)), neg_mem (add_mem (add_mem
          (mul_mem (mul_mem (hs _ hβ) he) hz) (mul_mem (mul_mem (hs _ hz) hβ) he))
          (mul_mem (mul_mem (hs _ hβ) he) (mul_mem hβ h2))), ?_⟩
      have h3 : F (z + β * F z) = F z - (β + star β) * F z -
          c0 • (star β * F z * z + star z * β * F z + star β * F z * (β * F z)) := by
        have : star (z + β * F z) = star z + star β * F z := by rw [star_add, star_mul, h1, hc]
        change y - _ = y - _ - _ - _
        rw [this]; generalize F z = t; simp only [Algebra.smul_def]; noncomm_ring
      have h' : F z = c0 ^ m • e := h.symm
      rw [h3, hβ', one_mul, sub_self, zero_sub]
      generalize β * F z = t
      simp only [h', mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul, smul_neg, pow_succ']
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Cs
    (by
      rintro m z ⟨hz, e, he, h⟩
      exact ⟨hz, c0 • e, hO' _ he, by rw [← h]; simp only [smul_smul, pow_succ]⟩) hne
    (hO.of_isClosed_subset (hcl 0) Set.inter_subset_left) hcl
  rw [Set.mem_iInter] at hz
  exact ⟨z, (hz 0).1, (sub_eq_zero.1 (h0 (F z) fun m => let ⟨e, he, h⟩ := (hz m).2; ⟨e, he, h.symm⟩)).symm⟩

section
variable {k A ι : Type} [Field k] [Ring A] [Algebra k A] [Fintype ι] [DecidableEq ι] [Valued k ℤᵐ⁰]
  (ψ : A ≃ₐ[k] Matrix ι ι k) (O : Subring A) (hO : ∀ x, x ∈ O ↔ IsIntegralMatrix₆ Valued.v (ψ x))
  [StarRing k] [StarRing A] [StarModule k A] (c0 : k) (J : Subgroup Aˣ)
  (hJ : ∀ x, x ∈ J ↔ x.val ∈ O ∧ (x⁻¹).val ∈ O ∧ ∃ y ∈ O, x.val - 1 = algebraMap k A c0 * y)

include hO hJ in
theorem loc_herm' (hψ : Std ψ) (hv : ∀ x : k, Valued.v (star x) = Valued.v x) {β : k} (hβ : β + star β = 1)
    (hβ' : Valued.v β ≤ 1) (hN : ∀ u : k, star u = u → Valued.v u = 1 → ∃ t, star t * t = u)
    (hc : IsCompact {x : k | Valued.v x ≤ 1}) (hcs : Continuous (star : k → k)) [T2Space k] (hM : c0 ≠ 0)
    (hcv : Valued.v c0 ≤ 1) (hc0s : star c0 = c0)
    {h : Aˣ} (hh : h ∈ J) (hs : star h.val = h) : ∃ j ∈ J, h.val = star j.val * j := by
  obtain ⟨h1, h2, y, hy, e⟩ := (hJ h).1 hh
  have st : ∀ x ∈ O, star x ∈ O := fun x hx => (hO _).2 fun i j => by
    rw [hψ, conjTranspose_apply, hv]; exact (hO _).1 hx j i
  have sc : star (algebraMap k A c0) = algebraMap k A c0 := by rw [← algebraMap_star_comm, hc0s]
  have key : ∀ j ∈ O, (∃ y ∈ O, j - 1 = algebraMap k A c0 * y) → h.val = star j * j →
      ∃ j ∈ J, h.val = star j.val * j :=
    fun j hj hj' e => by
      have a : ((h⁻¹).val * star j) * j = 1 := by rw [mul_assoc, ← e, Units.inv_mul]
      have b : j * ((h⁻¹).val * star j) = 1 := ψ.injective (by
        rw [map_mul, map_one, mul_eq_one_comm, ← map_mul, a, map_one])
      exact ⟨⟨j, _, b, a⟩, (hJ _).2 ⟨hj, mul_mem h2 (st _ hj), hj'⟩, e⟩
  rcases hcv.eq_or_lt with hm | hm
  · obtain ⟨z, z1, z2, z3⟩ := herm_int hv hβ hβ' hN (h := ψ h) (g := ψ (h⁻¹).val) (by rw [← hψ, hs])
      ((hO _).1 h1) ((hO _).1 h2) (by rw [← map_mul]; simp)
    have a : ψ.symm (z⁻¹).val ∈ O := (hO _).2 (by rwa [ψ.apply_symm_apply])
    refine key _ a ⟨algebraMap k A c0⁻¹ * _, mul_mem (alg_mem ψ O hO (by simp [hm])) (sub_mem a (one_mem _)),
      ?_⟩ (ψ.injective ?_)
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hM, map_one, one_mul]
    · rw [map_mul, hψ, ψ.apply_symm_apply, ← mul_one (z⁻¹).valᴴ, ← z3]
      simp only [← mul_assoc, ← conjTranspose_mul, Units.mul_inv]
      simp [mul_assoc, -coe_units_inv]
  · have : ContinuousStar k := ⟨hcs⟩
    let O' := O.map ψ.toRingEquiv.toRingHom
    have hO' : ∀ x, x ∈ O' ↔ IsIntegralMatrix₆ Valued.v x := fun x =>
      ⟨by rintro ⟨y, hy, rfl⟩; exact (hO y).1 hy, fun h => ⟨ψ.symm x, (hO _).2 (by simpa using h), by simp⟩⟩
    have hy' : star y = y := by
      have := congrArg star e
      rw [star_sub, hs, star_one, e, star_mul, sc, ← Algebra.commutes] at this
      have := congrArg (algebraMap k A c0⁻¹ * ·) this
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hM, map_one, one_mul] at this
      exact this.symm
    obtain ⟨z, ⟨z, hz, rfl⟩, hz'⟩ := herm_cong' O' (by
        have := isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι => hc
        have e : (O' : Set (Matrix ι ι k)) = Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι =>
            {x : k | Valued.v x ≤ 1} :=
          Set.ext fun x => (hO' x).trans ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
        rw [e]; exact this)
      (fun x hx => (hO' _).2 fun i j => by rw [star_apply, hv]; exact (hO' _).1 hx j i) c0 hc0s
      (fun x hx => (hO' _).2 fun i j => by
        rw [Matrix.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' hcv ((hO' _).1 hx i j))
      (fun x hx => Matrix.ext fun i j => pow_zero' hm fun m => by
        obtain ⟨y, hy, rfl⟩ := hx m
        rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
        exact mul_le_of_le_one_right' ((hO' _).1 hy i j))
      (β := algebraMap k _ β) ⟨_, alg_mem ψ O hO hβ', ψ.commutes β⟩
      (by rw [← algebraMap_star_comm, ← map_add, hβ, map_one])
      (fun x => by rw [← algebraMap_star_comm, Algebra.commutes]) (y := ψ y) ⟨y, hy, rfl⟩
      (by rw [star_eq_conjTranspose, ← hψ, hy'])
    have hz'' : star z + z + algebraMap k A c0 * (star z * z) = y := ψ.injective (by
      rw [← hz', map_add, map_add, map_mul, ψ.commutes, ← Algebra.smul_def, map_mul, hψ]; rfl)
    refine key (1 + algebraMap k A c0 * z) (add_mem (one_mem _) (mul_mem (alg_mem ψ O hO hcv) hz))
      ⟨z, hz, by simp⟩ ?_
    rw [eq_add_of_sub_eq' e, ← hz'', star_add, star_one, star_mul, sc]
    simp only [mul_add, add_mul, one_mul, mul_one, ← mul_assoc, Algebra.commutes c0 (star z)]
    simp only [mul_assoc]; abel
end

end UnitaryBaseChange.LocalMatchingReduction₂
end
section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open UnitaryTraceComparison.Loc
variable {k A : Type} [Field k] [Ring A] [Algebra k A] [StarRing k] [StarRing A] [StarModule k A]

omit [StarRing k] [StarModule k A] in
theorem lp_of' (J : Subgroup Aˣ) (γ d0 : Aˣ) (h0a : d0.val ∈ Algebra.adjoin k {γ.val})
    (h0b : ∀ h : A, star γ.val * h * γ = h → star d0.val * h * γ = h * d0) (c : Aˣ → A)
    (c1 : ∀ g x : Aˣ, c (x⁻¹ * g * x) = (x⁻¹).val * c g * x) (c2 : c γ ∈ Algebra.adjoin k {γ.val})
    (c3 : ∀ h : A, star γ.val * h * γ = h → star (c γ) * h * γ = h * c γ)
    (c4 : ∀ g ∈ J, ∃ u ∈ J, u.val = c g) : ∃ d, LocalHermitianConditions k star J γ d := by
  by_cases H : ∃ x, x⁻¹ * γ * x ∈ J
  · obtain ⟨x, hx⟩ := H
    obtain ⟨u, -, hu⟩ := c4 _ hx
    have e : (x * u * x⁻¹).val = c γ := by
      rw [Units.val_mul, Units.val_mul, hu, c1]; simp [mul_assoc]
    refine ⟨x * u * x⁻¹, e ▸ c2, e ▸ c3, fun y hy => ?_⟩
    obtain ⟨u', h, hu'⟩ := c4 _ hy
    rwa [show y⁻¹ * (x * u * x⁻¹) * y = u' from Units.ext (by rw [hu', c1, ← e]; rfl)]
  · exact ⟨d0, h0a, h0b, fun x hx => (H ⟨x, hx⟩).elim⟩

theorem loc_lp' [FiniteDimensional k A] (O : Subring A) (c0 : k) (hc0 : c0 ≠ 0) (J : Subgroup Aˣ)
    (hJ : ∀ x, x ∈ J ↔ x.val ∈ O ∧ (x⁻¹).val ∈ O ∧ ∃ y ∈ O, x.val - 1 = algebraMap k A c0 * y)
    {T : Type} [Ring T] [Finite T] (r : O →+* T) [IsLocalHom r] (hC : algebraMap k A c0 ∈ O)
    (hM : algebraMap k A c0⁻¹ ∈ O ∨ r ⟨_, hC⟩ = 0)
    {b c β : k} (hb : algebraMap k A b ∈ O) (hb' : algebraMap k A (star b) ∈ O) (hc : algebraMap k A c ∈ O)
    (hc' : c * (star b - b) = 1) (hβ : algebraMap k A β ∈ O) (hβ' : β + star β = 1)
    (γ d0 : Aˣ) (h0a : d0.val ∈ Algebra.adjoin k {γ.val})
    (h0b : ∀ h : A, star γ.val * h * γ = h → star d0.val * h * γ = h * d0) : ∃ d, LocalHermitianConditions k star J γ d := by
  have hu : ∀ z : O, IsUnit (r z) → (∃ y ∈ O, z.val - 1 = algebraMap k A c0 * y) → ∃ u ∈ J, u.val = z :=
    fun z hz hy => by
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit r z hz
    exact ⟨Units.map O.subtype.toMonoidHom u, (hJ _).2 ⟨u.val.2, (u⁻¹).val.2, hy⟩, rfl⟩
  have ad := Algebra.self_mem_adjoin_singleton k γ.val
  rcases hM with hM | hM
  · obtain ⟨N, hN, hN'⟩ := idem_pow T
    refine lp_of' J γ d0 h0a h0b (fun g => cand (algebraMap k A b) (algebraMap k A (star b)) N g (g⁻¹).val)
      (fun g x => ?_) ?_ (hilbert90_element_intertwines b N γ) fun g hg => ?_
    · have := map_hilbert90_element (MulSemiringAction.toAlgHom k A (ConjAct.toConjAct x⁻¹)) (algebraMap k A b)
        (algebraMap k A (star b)) N g (g⁻¹).val
      rw [AlgHom.commutes, AlgHom.commutes] at this
      simpa [ConjAct.units_smul_def, mul_assoc] using this.symm
    · exact add_mem (add_mem (one_mem _) ad) (mul_mem (sub_mem (one_mem _) (pow_mem (mul_mem
        (add_mem (one_mem _) ad) (add_mem (one_mem _) (inv_mem_adj γ))) _))
        (add_mem (mul_mem (algebraMap_mem _ _) ad) (algebraMap_mem _ _)))
    · obtain ⟨g1, g2, -⟩ := (hJ g).1 hg
      obtain ⟨u, h, e⟩ := hu (cand ⟨_, hb⟩ ⟨_, hb'⟩ N ⟨_, g1⟩ ⟨_, g2⟩) (by
        rw [map_hilbert90_element]
        refine isUnit_hilbert90_element_of_commute (c := r ⟨_, hc⟩) hN ?_ ?_ (hN' _) ?_
        · rw [← map_mul, ← map_one r]; congr 1; exact Subtype.ext g.mul_inv
        · rw [← map_sub, ← map_mul, ← map_one r]; congr 1
          exact Subtype.ext (by simpa using congrArg (algebraMap k A) hc')
        · rw [← Set.image_pair, ← Set.image_insert_eq, ← Set.image_insert_eq, ← Set.image_insert_eq]
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [← map_mul, ← map_mul]; congr 1
          refine Subtype.ext ?_
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
            first | exact Algebra.commutes _ _ | exact (Algebra.commutes _ _).symm | simp)
        (by
          generalize cand (R := O) _ _ _ _ _ = z
          refine ⟨_, mul_mem hM (sub_mem z.2 (one_mem _)), ?_⟩
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul])
      exact ⟨u, h, e.trans (map_hilbert90_element O.subtype ..)⟩
  · refine lp_of' J γ d0 h0a h0b (fun g => algebraMap k A β * g + algebraMap k A (star β))
      (fun g x => ?_) (add_mem (mul_mem (algebraMap_mem _ _) ad) (algebraMap_mem _ _)) (Q_lin β _) fun g hg => ?_
    · simp [Algebra.algebraMap_eq_smul_one, mul_add, add_mul]
    · obtain ⟨-, -, y, hy, e⟩ := (hJ g).1 hg
      obtain ⟨u, h, e'⟩ := hu (1 + ⟨_, hC⟩ * (⟨_, hβ⟩ * ⟨y, hy⟩)) (by rw [map_add, map_one, map_mul, hM, zero_mul, add_zero]; exact isUnit_one)
        ⟨_, mul_mem hβ hy, by simp⟩
      refine ⟨u, h, e'.trans ?_⟩
      change 1 + algebraMap k A c0 * (algebraMap k A β * y) = _
      rw [← mul_assoc, ← Algebra.commutes β, mul_assoc, ← e, eq_sub_of_add_eq' hβ', map_sub, map_one]
      noncomm_ring

end UnitaryBaseChange.LocalMatchingReduction₂
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
structure IndexInvolution (ι : Type) where
  σ : ι → ι
  inv : ∀ a, σ (σ a) = a
def PermutedInvolutionMatrix {ι : Type} (_s : IndexInvolution ι) (k : Type) : Type := Matrix ι ι k
section mi
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι) {k : Type} [CommRing k] [StarRing k]
def InvolutionPermutationMatrix (s : IndexInvolution ι) (k : Type) [Zero k] [One k] : Matrix ι ι k := Matrix.of fun a b => if b = s.σ a then 1 else 0
theorem involutionPermutationMatrix_mul_self : InvolutionPermutationMatrix s k * InvolutionPermutationMatrix s k = 1 := by
  ext a c
  simp only [InvolutionPermutationMatrix, mul_apply, of_apply, mul_ite, mul_one, mul_zero, one_apply]
  rw [Finset.sum_eq_single (s.σ a)]
  · simp only; split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; apply h2; rw [h1, s.inv]) |
      (exfalso; apply h1; rw [h2, s.inv])
  · intro b _ hb; rw [if_neg hb]; split_ifs <;> rfl
  · simp
theorem involutionPermutationMatrix_conjTranspose : (InvolutionPermutationMatrix s k)ᴴ = InvolutionPermutationMatrix s k := by
  ext a b
  simp only [InvolutionPermutationMatrix, conjTranspose_apply, of_apply]
  by_cases h : b = s.σ a
  · rw [if_pos h, if_pos (by rw [h, s.inv]), star_one]
  · rw [if_neg h, if_neg (fun e => h (by rw [e, s.inv])), star_zero]
instance : Ring (PermutedInvolutionMatrix s k) := inferInstanceAs (Ring (Matrix ι ι k))
instance {R : Type} [CommRing R] [Algebra R k] : Algebra R (PermutedInvolutionMatrix s k) := inferInstanceAs (Algebra R (Matrix ι ι k))
instance [TopologicalSpace k] : TopologicalSpace (PermutedInvolutionMatrix s k) := inferInstanceAs (TopologicalSpace (Matrix ι ι k))
variable {s}
abbrev PermutedInvolutionMatrix.m (x : PermutedInvolutionMatrix s k) : Matrix ι ι k := x
instance : StarRing (PermutedInvolutionMatrix s k) where
  star x := InvolutionPermutationMatrix s k * x.mᴴ * InvolutionPermutationMatrix s k
  star_involutive x := by
    show InvolutionPermutationMatrix s k * (InvolutionPermutationMatrix s k * x.mᴴ * InvolutionPermutationMatrix s k)ᴴ * InvolutionPermutationMatrix s k = x.m
    simp only [Matrix.conjTranspose_mul, involutionPermutationMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, involutionPermutationMatrix_mul_self,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc, involutionPermutationMatrix_mul_self, Matrix.one_mul]
  star_mul x y := by
    show InvolutionPermutationMatrix s k * (x.m * y.m)ᴴ * InvolutionPermutationMatrix s k = InvolutionPermutationMatrix s k * y.mᴴ * InvolutionPermutationMatrix s k * (InvolutionPermutationMatrix s k * x.mᴴ * InvolutionPermutationMatrix s k)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (InvolutionPermutationMatrix s k) (InvolutionPermutationMatrix s k), involutionPermutationMatrix_mul_self, Matrix.one_mul]
  star_add x y := by
    show InvolutionPermutationMatrix s k * (x.m + y.m)ᴴ * InvolutionPermutationMatrix s k = InvolutionPermutationMatrix s k * x.mᴴ * InvolutionPermutationMatrix s k + InvolutionPermutationMatrix s k * y.mᴴ * InvolutionPermutationMatrix s k
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
theorem PermutedInvolutionMatrix.star_def (x : PermutedInvolutionMatrix s k) : star x = InvolutionPermutationMatrix s k * x.mᴴ * InvolutionPermutationMatrix s k := rfl
end mi
section lev
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι) {k : Type} [NormedField k] [StarRing k]
def NormCongruenceLevel (e : ι → ι → ℕ) (ϖ : k) : Subgroup (PermutedInvolutionMatrix s k)ˣ := Subgroup.closure {g | (∀ a b, ‖g.val.m a b‖ ≤ 1) ∧
  (∀ a b, ‖(g⁻¹).val.m a b‖ ≤ 1) ∧ ∀ a b, ‖(g.val.m - 1) a b‖ ≤ ‖ϖ‖ ^ e a b}
def T1 (k : Type) [NormedField k] [StarRing k] (ϖ : k) (j : ℕ) : Prop := ∀ γ : (PermutedInvolutionMatrix s k)ˣ,
  γ.val.m.charpoly.Separable → (∃ h : (PermutedInvolutionMatrix s k)ˣ, star h = h ∧ star γ * h * γ = h) →
  ∃ d, MatchingRealisedBy (NormCongruenceLevel s (fun _ _ => j) ϖ) (fun g => if g ∈ NormCongruenceLevel s (fun _ _ => j) ϖ ⊓ UnitarySubgroupOfUnits _ then 1 else 0)
    (fun x => if x ∈ NormCongruenceLevel s (fun _ _ => j) ϖ then 1 else 0) γ d ∧ (j = 0 → γ ∈ NormCongruenceLevel s (fun _ _ => j) ϖ → d ∈ NormCongruenceLevel s (fun _ _ => j) ϖ)
end lev
end UnitaryBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [NormedField k] [IsUltrametricDist k]

theorem mle {X Y : Matrix ι ι k} {r : ℝ} (hr : 0 ≤ r) (hX : ∀ a b, ‖X a b‖ ≤ r) (hY : ∀ a b, ‖Y a b‖ ≤ 1)
    (a c : ι) : ‖(X * Y) a c‖ ≤ r := by
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun b _ => by
    rw [norm_mul]; exact (mul_le_mul (hX a b) (hY b c) (norm_nonneg _) hr).trans_eq (mul_one r)

theorem norm_mul_apply_le_of_integral {X Y : Matrix ι ι k} {r : ℝ} (hr : 0 ≤ r) (hX : ∀ a b, ‖X a b‖ ≤ 1) (hY : ∀ a b, ‖Y a b‖ ≤ r)
    (a c : ι) : ‖(X * Y) a c‖ ≤ r := by
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun b _ => by
    rw [norm_mul]; exact (mul_le_mul (hX a b) (hY b c) (norm_nonneg _) zero_le_one).trans_eq (one_mul r)

variable (s : IndexInvolution ι) [StarRing k]

def JLs (j : ℕ) (ϖ : k) : Subgroup (PermutedInvolutionMatrix s k)ˣ where
  carrier := {g | (∀ a b, ‖g.val.m a b‖ ≤ 1) ∧ (∀ a b, ‖(g⁻¹).val.m a b‖ ≤ 1) ∧
    ∀ a b, ‖(g.val.m - 1) a b‖ ≤ ‖ϖ‖ ^ j}
  one_mem' := ⟨fun a b => by
      simp only [Units.val_one]; show ‖(1 : Matrix ι ι k) a b‖ ≤ 1
      rw [one_apply]; split_ifs <;> simp,
    fun a b => by
      simp only [inv_one, Units.val_one]; show ‖(1 : Matrix ι ι k) a b‖ ≤ 1
      rw [one_apply]; split_ifs <;> simp,
    fun a b => by simp only [Units.val_one]; show ‖((1 : Matrix ι ι k) - 1) a b‖ ≤ _; simp⟩
  mul_mem' {g g'} hg hg' := by
    have hr : (0 : ℝ) ≤ ‖ϖ‖ ^ j := pow_nonneg (norm_nonneg _) _
    refine ⟨mle zero_le_one hg.1 hg'.1, ?_, fun a c => ?_⟩
    · rw [_root_.mul_inv_rev]; exact mle zero_le_one hg'.2.1 hg.2.1
    · have e : (g * g').val.m - 1 = (g.val.m - 1) * g'.val.m + (g'.val.m - 1) := by
        show g.val.m * g'.val.m - 1 = _; noncomm_ring
      rw [e, Matrix.add_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mle hr hg.2.2 hg'.1 a c) (hg'.2.2 a c))
  inv_mem' {g} hg := by
    have hr : (0 : ℝ) ≤ ‖ϖ‖ ^ j := pow_nonneg (norm_nonneg _) _
    refine ⟨hg.2.1, by simpa using hg.1, fun a c => ?_⟩
    have e : (g⁻¹).val.m - 1 = -((g.val.m - 1) * (g⁻¹).val.m) := by
      have : g.val.m * (g⁻¹).val.m = 1 := g.mul_inv
      rw [sub_mul, this]; simp
    rw [e, Matrix.neg_apply, norm_neg]; exact mle hr hg.2.2 hg.2.1 a c

theorem JL_const_eq_JLs (j : ℕ) (ϖ : k) : NormCongruenceLevel s (fun _ _ => j) ϖ = JLs s j ϖ :=
  le_antisymm (Subgroup.closure_le _ |>.2 fun _ h => h) Subgroup.subset_closure

theorem mem_normCongruenceLevel_const_iff {j : ℕ} {ϖ : k} {g : (PermutedInvolutionMatrix s k)ˣ} : g ∈ NormCongruenceLevel s (fun _ _ => j) ϖ ↔
    (∀ a b, ‖g.val.m a b‖ ≤ 1) ∧ (∀ a b, ‖(g⁻¹).val.m a b‖ ≤ 1) ∧ ∀ a b, ‖(g.val.m - 1) a b‖ ≤ ‖ϖ‖ ^ j := by
  rw [JL_const_eq_JLs s j ϖ]; rfl

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
variable {R : Type} [Ring R] [StarRing R]
theorem conj_mem_doubleCosetSet₂ {G : Type} [Group G] {U : Subgroup G} {s x u : G} (hx : x ∈ DoubleCosetSet₃ U s) (hu : u ∈ U) :
    u * x * u⁻¹ ∈ DoubleCosetSet₃ U s := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨u * a, mul_mem hu ha, b * u⁻¹, mul_mem hb (inv_mem hu), by group⟩
theorem mul_mul_mem_doubleCoset {G : Type} [Group G] {U : Subgroup G} {s x u v : G} (hx : x ∈ DoubleCosetSet₃ U s) (hu : u ∈ U) (hv : v ∈ U) :
    u * x * v ∈ DoubleCosetSet₃ U s := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨u * a, mul_mem hu ha, b * v, mul_mem hb hv, by group⟩
theorem Phi_ind (J : Subgroup Rˣ) (s' h g : Rˣ) :
    Phi J (fun x => if x ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits R) s' then 1 else 0) h g =
      if ∃ j ∈ J, h = star j * j ∧ j * g * j⁻¹ ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits R) s' then 1 else 0 := by
  unfold Phi
  by_cases e : ∃ j ∈ J, h = star j * j
  · rw [dif_pos e]
    obtain ⟨h1, h2⟩ := e.choose_spec
    by_cases H : ∃ j ∈ J, h = star j * j ∧ j * g * j⁻¹ ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits R) s'
    · rw [if_pos H]
      obtain ⟨j, hj, ej, hd⟩ := H
      have hu : e.choose * j⁻¹ ∈ J ⊓ UnitarySubgroupOfUnits R := by
        refine Subgroup.mem_inf.2 ⟨mul_mem h1 (inv_mem hj), ?_⟩
        show star (e.choose * j⁻¹) * (e.choose * j⁻¹) = 1
        rw [star_mul, star_inv, mul_assoc, ← mul_assoc (star e.choose), ← h2, ej]; group
      have := conj_mem_doubleCosetSet₂ hd hu
      have e' : e.choose * g * e.choose⁻¹ = e.choose * j⁻¹ * (j * g * j⁻¹) * (e.choose * j⁻¹)⁻¹ := by group
      dsimp only; rw [if_pos (e' ▸ this)]
    · dsimp only; rw [if_neg H, if_neg (fun h' => H ⟨_, h1, h2, h'⟩)]
  · rw [dif_neg e, if_neg (fun ⟨j, hj, ej, _⟩ => e ⟨j, hj, ej⟩)]
theorem matchingRealisedBy_indicator (J : Subgroup Rˣ) (s' t γ d : Rˣ) (hc : Commute d γ)
    (h1 : ∀ h : Rˣ, star h = h → star γ * h * γ = h → star (h * d) * γ = h * d)
    (h2 : ∀ h : Rˣ, star h = h → star γ * h * γ = h → ∀ x : Rˣ, (star x * (h * d) * x ∈ DoubleCosetSet₃ J t ↔
      ∃ j ∈ J, star x * h * x = star j * j ∧ j * (x⁻¹ * γ * x) * j⁻¹ ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits R) s')) :
    MatchingRealisedBy J (fun x => if x ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits R) s' then 1 else 0) (fun x => if x ∈ DoubleCosetSet₃ J t then 1 else 0) γ d := by
  refine ⟨hc, fun h hh hγ => ⟨h1 h hh hγ, fun x => ?_⟩⟩
  rw [Phi_ind]
  by_cases H : star x * (h * d) * x ∈ DoubleCosetSet₃ J t
  · dsimp only; rw [if_pos H, if_pos ((h2 h hh hγ x).1 H)]
  · dsimp only; rw [if_neg H, if_neg (fun h' => H ((h2 h hh hγ x).2 h'))]
theorem matchingRealisedBy_conj {J : Subgroup Rˣ} {f φ : Rˣ → ℂ} {γ d : Rˣ} (H : MatchingRealisedBy J f φ γ d) (y : Rˣ) :
    MatchingRealisedBy J f φ (y⁻¹ * γ * y) (y⁻¹ * d * y) := by
  obtain ⟨hc, H⟩ := H
  refine ⟨?_, fun h hh hγ => ?_⟩
  · show y⁻¹ * d * y * (y⁻¹ * γ * y) = y⁻¹ * γ * y * (y⁻¹ * d * y)
    have : d * γ = γ * d := hc
    calc y⁻¹ * d * y * (y⁻¹ * γ * y) = y⁻¹ * (d * γ) * y := by group
      _ = y⁻¹ * (γ * d) * y := by rw [this]
      _ = _ := by group
  · set h' := star y⁻¹ * h * y⁻¹
    have hh' : star h' = h' := by simp only [h', star_mul, star_star, hh, mul_assoc]
    have hγ' : star γ * h' * γ = h' := by
      calc star γ * h' * γ = star y⁻¹ * (star (y⁻¹ * γ * y) * h * (y⁻¹ * γ * y)) * y⁻¹ := by
            simp only [h', star_mul, star_inv]; group
        _ = h' := by rw [hγ]
    obtain ⟨e1, e2⟩ := H h' hh' hγ'
    have eh : h = star y * h' * y := by simp only [h', star_inv]; group
    refine ⟨?_, fun x => ?_⟩
    · have : star (h * (y⁻¹ * d * y)) * (y⁻¹ * γ * y) = star y * (star (h' * d) * γ) * y := by
        rw [eh]; simp only [star_mul, star_inv, star_star]; group
      rw [this, e1, eh]; group
    · have a1 : star x * (h * (y⁻¹ * d * y)) * x = star (y * x) * (h' * d) * (y * x) := by
        rw [eh]; simp only [star_mul]; group
      have a2 : star x * h * x = star (y * x) * h' * (y * x) := by rw [eh]; simp only [star_mul]; group
      have a3 : x⁻¹ * (y⁻¹ * γ * y) * x = (y * x)⁻¹ * γ * (y * x) := by group
      rw [a1, a2, a3]; exact e2 (y * x)
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
namespace UnitaryBaseChange.LocalMatchingReduction₂
def s0 (n : ℕ) : IndexInvolution (UnitaryLift.OddUnitaryIndex n) := ⟨Sum.map Sum.swap id, by rintro ((i | i) | i) <;> rfl⟩
end UnitaryBaseChange.LocalMatchingReduction₂
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open scoped Classical
variable {A : Type} [Ring A] [StarRing A]

theorem nrm_eq {γ d h x : Aˣ} (e : star (h * d) * γ = h * d) :
    (star (star x * (h * d) * x))⁻¹ * (star x * (h * d) * x) = x⁻¹ * γ * x := by
  have e' : star (h * d) = h * d * γ⁻¹ := eq_mul_inv_iff_mul_eq.2 e
  simp only [star_mul, star_star, e']
  group

theorem conj_mem_unitarySubgroupOfUnits {γ h j : Aˣ} (e : star γ * h * γ = h) (hj : h = star j * j) :
    j * γ * j⁻¹ ∈ UnitarySubgroupOfUnits A := by
  show star (j * γ * j⁻¹) * (j * γ * j⁻¹) = 1
  simp only [star_mul, star_inv]
  calc _ = (star j)⁻¹ * (star γ * (star j * j) * γ) * j⁻¹ := by group
    _ = 1 := by rw [← hj, e, hj]; group

theorem t1_of (J : Subgroup Aˣ) (hJs : ∀ j ∈ J, star j ∈ J)
    (hH : ∀ h ∈ J, star h = h → ∃ j ∈ J, h = star j * j) {γ d : Aˣ} (c1 : Commute d γ)
    (c2 : ∀ h : Aˣ, star h = h → star γ * h * γ = h → star d * h * γ = h * d)
    (c3 : ∀ x, x⁻¹ * γ * x ∈ J → x⁻¹ * d * x ∈ J) :
    MatchingRealisedBy J (fun g => if g ∈ J ⊓ UnitarySubgroupOfUnits A then 1 else 0) (fun x => if x ∈ J then 1 else 0) γ d := by
  refine ⟨c1, fun h hs hg => ?_⟩
  have p1 : star (h * d) * γ = h * d := by rw [star_mul, hs]; exact c2 h hs hg
  refine ⟨p1, fun x => ?_⟩
  have ey : star x * (h * d) * x = (star x * h * x) * (x⁻¹ * d * x) := by group
  have hg' : star (x⁻¹ * γ * x) * (star x * h * x) * (x⁻¹ * γ * x) = star x * h * x := by
    simp only [star_mul, star_inv]
    calc _ = star x * (star γ * h * γ) * x := by group
      _ = _ := by rw [hg]
  have hs' : star (star x * h * x) = star x * h * x := by simp [star_mul, hs, mul_assoc]
  unfold Phi; beta_reduce
  by_cases hy : star x * (h * d) * x ∈ J
  · have hγ : x⁻¹ * γ * x ∈ J := by
      rw [← nrm_eq p1]; exact J.mul_mem (J.inv_mem (hJs _ hy)) hy
    have hd := c3 x hγ
    have hh : star x * h * x ∈ J := by
      have := J.mul_mem hy (J.inv_mem hd); rwa [ey, mul_inv_cancel_right] at this
    have ex : ∃ j ∈ J, star x * h * x = star j * j := hH _ hh hs'
    rw [if_pos hy, dif_pos ex]
    obtain ⟨h1, h2⟩ := ex.choose_spec
    rw [if_pos ⟨J.mul_mem (J.mul_mem h1 hγ) (J.inv_mem h1), conj_mem_unitarySubgroupOfUnits hg' h2⟩]
  · rw [if_neg hy]
    split_ifs with ex h3
    · exfalso; apply hy
      obtain ⟨h1, h2⟩ := ex.choose_spec
      have hγ : x⁻¹ * γ * x ∈ J := by
        have := J.mul_mem (J.mul_mem (J.inv_mem h1) h3.1) h1
        rwa [show ex.choose⁻¹ * (ex.choose * (x⁻¹ * γ * x) * ex.choose⁻¹) * ex.choose = x⁻¹ * γ * x by group]
          at this
      rw [ey, h2]; exact J.mul_mem (J.mul_mem (hJs _ h1) h1) (c3 x hγ)
    · rfl
    · rfl

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open scoped Classical

section dc
variable {G : Type} [Group G]
theorem conj_mem_doubleCosetSet_iff {K : Subgroup G} {s u g : G} (hu : u ∈ K) : u * g * u⁻¹ ∈ DoubleCosetSet₃ K s ↔ g ∈ DoubleCosetSet₃ K s := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨u⁻¹ * a, K.mul_mem (K.inv_mem hu) ha, b * u, K.mul_mem hb hu, by
      rw [show g = u⁻¹ * (u * g * u⁻¹) * u by group, e]; group⟩
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨u * a, K.mul_mem hu ha, b * u⁻¹, K.mul_mem hb (K.inv_mem hu), by rw [e]; group⟩

theorem mem_doubleCosetSet_one_iff (K : Subgroup G) (g : G) : g ∈ DoubleCosetSet₃ K 1 ↔ g ∈ K := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; simpa using K.mul_mem ha hb
  · intro h; exact ⟨g, h, 1, K.one_mem, by simp⟩

theorem map_mem_doubleCosetSet_iff {H : Type} [Group H] (φ : G ≃* H) (K : Subgroup H) (s g : G) :
    φ g ∈ DoubleCosetSet₃ K (φ s) ↔ g ∈ DoubleCosetSet₃ (K.comap φ.toMonoidHom) s := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨φ.symm a, by simpa using ha, φ.symm b, by simpa using hb, φ.injective ?_⟩
    simp [e]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨φ a, ha, φ b, hb, by simp⟩
end dc

variable {A : Type} [Ring A] [StarRing A]

theorem lev_indicator_doubleCosetSet (J : Subgroup Aˣ) (hJ : ∀ j ∈ J, star j ∈ J) (s : Aˣ) :
    Lev J (fun g => if g ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits A) s then 1 else 0) :=
  ⟨hJ, fun u hu hu' g _ => by simp only [conj_mem_doubleCosetSet_iff (K := J ⊓ UnitarySubgroupOfUnits A) (s := s) (g := g) ⟨hu, hu'⟩]⟩

theorem star_mem_closure {S : Set Aˣ} (hS : ∀ g ∈ S, star g ∈ S) {g : Aˣ} (h : g ∈ Subgroup.closure S) :
    star g ∈ Subgroup.closure S := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (hS x hx)
  | one => simp
  | mul x y _ _ hx hy => rw [star_mul]; exact Subgroup.mul_mem _ hy hx
  | inv x _ hx => rw [star_inv]; exact Subgroup.inv_mem _ hx

variable {B : Type} [Ring B] [StarRing B]

theorem phi_eq (φ : Aˣ ≃* Bˣ) (hφ : ∀ x, φ (star x) = star (φ x)) (J : Subgroup Bˣ) (f : Bˣ → ℂ)
    (hf : ∀ u ∈ J, star u * u = 1 → ∀ g, star g * g = 1 → f (u * g * u⁻¹) = f g) {h g : Aˣ}
    (hg : star g * h * g = h) :
    Phi J f (φ h) (φ g) = Phi (J.comap φ.toMonoidHom) (fun x => f (φ x)) h g := by
  unfold Phi
  have ex : (∃ j ∈ J, φ h = star j * j) ↔ ∃ j ∈ J.comap φ.toMonoidHom, h = star j * j := by
    constructor
    · rintro ⟨j, hj, e⟩
      exact ⟨φ.symm j, by simpa using hj, φ.injective (by simp [map_mul, hφ, e])⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨φ j, hj, by rw [map_mul, hφ]⟩
  by_cases H : ∃ j ∈ J, φ h = star j * j
  · have H' := ex.1 H
    rw [dif_pos H, dif_pos H']
    obtain ⟨h1, e1⟩ := H.choose_spec
    obtain ⟨h2, e2⟩ := H'.choose_spec
    set j₁ := H.choose
    set j₂ := φ H'.choose
    have e2' : φ h = star j₂ * j₂ := by rw [e2, map_mul, hφ]
    have hg' : star (φ g) * φ h * φ g = φ h := by rw [← hφ, ← map_mul, ← map_mul, hg]
    have hu : star (j₁ * j₂⁻¹) * (j₁ * j₂⁻¹) = 1 := by
      simp only [star_mul, star_inv]
      calc _ = (star j₂)⁻¹ * (star j₁ * j₁) * j₂⁻¹ := by group
        _ = 1 := by rw [← e1, e2']; group
    have := hf (j₁ * j₂⁻¹) (J.mul_mem h1 (J.inv_mem h2)) hu (j₂ * φ g * j₂⁻¹) (conj_mem_unitarySubgroupOfUnits hg' e2')
    simp only [map_mul, map_inv]
    rw [← this]; congr 1; group
  · rw [dif_neg H, dif_neg (mt ex.2 H)]

theorem matchingRealisedBy_comap (φ : Aˣ ≃* Bˣ) (hφ : ∀ x, φ (star x) = star (φ x)) (J : Subgroup Bˣ) (f F : Bˣ → ℂ)
    (hf : ∀ u ∈ J, star u * u = 1 → ∀ g, star g * g = 1 → f (u * g * u⁻¹) = f g) {γ d : Aˣ}
    (H : MatchingRealisedBy J f F (φ γ) (φ d)) :
    MatchingRealisedBy (J.comap φ.toMonoidHom) (fun x => f (φ x)) (fun x => F (φ x)) γ d := by
  obtain ⟨c, H⟩ := H
  refine ⟨φ.injective (by simpa [map_mul] using c.eq), fun h hs hg => ?_⟩
  have hs' : star (φ h) = φ h := by rw [← hφ, hs]
  have hg' : star (φ γ) * φ h * φ γ = φ h := by rw [← hφ, ← map_mul, ← map_mul, hg]
  obtain ⟨e, H⟩ := H (φ h) hs' hg'
  refine ⟨φ.injective (by rw [map_mul, hφ, map_mul]; exact e), fun x => ?_⟩
  have := H (φ x)
  simp only [← hφ, ← map_mul, ← map_inv] at this
  show F (φ (star x * (h * d) * x)) = _
  rw [this, phi_eq φ hφ J f hf]
  simp only [star_mul, star_inv]
  calc _ = star x * (star γ * h * γ) * x := by group
    _ = _ := by rw [hg]

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : IndexInvolution ι}

section gen
variable {k : Type} [Field k] [StarRing k]

instance starModule_involutionMatrix : StarModule k (PermutedInvolutionMatrix s k) where
  star_smul r x := by
    show InvolutionPermutationMatrix s k * (r • x.m)ᴴ * InvolutionPermutationMatrix s k = star r • (InvolutionPermutationMatrix s k * x.mᴴ * InvolutionPermutationMatrix s k)
    rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem involutionPermutationMatrix_conj_apply (M : Matrix ι ι k) (a b : ι) : (InvolutionPermutationMatrix s k * M * InvolutionPermutationMatrix s k) a b = M (s.σ a) (s.σ b) := by
  simp only [mul_apply, InvolutionPermutationMatrix, of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (s.σ b)]
  · simp [s.inv]
  · intro c _ hc; rw [if_neg]; intro h; exact hc (by rw [h, s.inv])
  · simp

theorem star_entry (x : PermutedInvolutionMatrix s k) (a b : ι) : (star x).m a b = star (x.m (s.σ b) (s.σ a)) := by
  show (InvolutionPermutationMatrix s k * x.mᴴ * InvolutionPermutationMatrix s k) a b = _
  rw [involutionPermutationMatrix_conj_apply, conjTranspose_apply]

theorem star_sub_one (x : PermutedInvolutionMatrix s k) : (star x).m - 1 = star (x - 1) := by
  rw [star_sub, star_one]; rfl

theorem fallback [CharZero k] {δ : k} (hδ : δ ≠ 0) (hδs : star δ = -δ) (γ : PermutedInvolutionMatrix s k) :
    ∃ t : ℕ, IsUnit (algebraMap k (PermutedInvolutionMatrix s k) ((t : k) - δ) * γ + algebraMap k (PermutedInvolutionMatrix s k) (star ((t : k) - δ))) := by
  classical
  have hb : ∀ t : ℕ, (t : k) - δ ≠ 0 := fun t h => by
    have h1 : δ = t := (sub_eq_zero.1 h).symm
    have h2 := hδs; rw [h1, star_natCast, ← h1] at h2
    exact hδ (by linear_combination h2 / 2)
  have hst : ∀ t : ℕ, star ((t : k) - δ) = t + δ := fun t => by rw [star_sub, star_natCast, hδs, sub_neg_eq_add]
  let μ : ℕ → k := fun t => -((t : k) + δ) / ((t : k) - δ)
  have hμ : Function.Injective μ := fun t t' e => by
    simp only [μ, neg_div, neg_inj] at e
    rw [div_eq_div_iff (hb t) (hb t')] at e
    have : (2 * δ) * ((t' : k) - t) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hδ)
    · exact_mod_cast (sub_eq_zero.1 h).symm
  by_contra! H
  have hz : ∀ t : ℕ, γ.m.charpoly.eval (μ t) = 0 := fun t => by
    have e : algebraMap k (PermutedInvolutionMatrix s k) ((t : k) - δ) * γ + algebraMap k (PermutedInvolutionMatrix s k) (star ((t : k) - δ)) =
        (-((t : k) - δ)) • (scalar ι (μ t) - γ.m) := by
      rw [hst, smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      show ((t : k) - δ) • γ.m + ((t : k) + δ) • (1 : Matrix ι ι k) = _
      rw [scalar_apply, ← smul_one_eq_diagonal, smul_smul]
      simp only [μ]; rw [show -((t : k) - δ) * (-((t : k) + δ) / ((t : k) - δ)) = (t : k) + δ by
        field_simp [hb t]]
      module
    have h2 : ¬ IsUnit ((-((t : k) - δ)) • (scalar ι (μ t) - γ.m) : Matrix ι ι k) := by rw [← e]; exact H t
    rw [isUnit_iff_isUnit_det, det_smul, IsUnit.mul_iff, not_and_or] at h2
    rcases h2 with h | h
    · exact absurd (isUnit_iff_ne_zero.2 (pow_ne_zero _ (neg_ne_zero.2 (hb t)))) h
    · rw [eval_charpoly]; exact not_not.1 (mt isUnit_iff_ne_zero.2 h)
  have h0 := (charpoly_monic γ.m).ne_zero
  have := card_le_degree_of_subset_roots (p := γ.m.charpoly) (Z := (Finset.range (Fintype.card ι + 1)).image μ)
    (fun r hr => by
      have hr' : r ∈ (Finset.range (Fintype.card ι + 1)).image μ := hr
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hr'
      exact (mem_roots h0).2 (hz t))
  rw [Finset.card_image_of_injective _ hμ, Finset.card_range, charpoly_natDegree_eq_dim] at this
  omega

end gen

section norm
variable {k : Type} [NormedField k] [IsUltrametricDist k] [StarRing k]

theorem star_mem_normCongruenceLevel_const (hst : ∀ x : k, ‖star x‖ = ‖x‖) {j : ℕ} {ϖ : k} {g : (PermutedInvolutionMatrix s k)ˣ}
    (h : g ∈ NormCongruenceLevel s (fun _ _ => j) ϖ) : star g ∈ NormCongruenceLevel s (fun _ _ => j) ϖ := by
  rw [mem_normCongruenceLevel_const_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [Units.coe_star, star_entry, hst]; exact h1 _ _
  · rw [← star_inv, Units.coe_star, star_entry, hst]; exact h2 _ _
  · rw [Units.coe_star, star_sub_one]
    show ‖(star ((g : PermutedInvolutionMatrix s k) - 1)).m a b‖ ≤ _
    rw [star_entry, hst]; exact h3 _ _

end norm
end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped WithZeroTopology Matrix
open WithZero DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι) {k : Type} [Field k] [Valued k ℤᵐ⁰]

def Om : Subring (PermutedInvolutionMatrix s k) where
  carrier := {x | IsIntegralMatrix₆ Valued.v x.m}
  mul_mem' ha hb := IsIntegralMatrix₆.mul ha hb
  one_mem' i j := by
    show Valued.v ((1 : Matrix ι ι k) i j) ≤ 1
    rw [one_apply]; split_ifs <;> simp
  add_mem' ha hb i j := (Valuation.map_add _ _ _).trans (max_le (ha i j) (hb i j))
  zero_mem' i j := by show Valued.v ((0 : Matrix ι ι k) i j) ≤ 1; simp
  neg_mem' ha i j := by
    show Valued.v (-(_ : Matrix ι ι k) i j) ≤ 1
    rw [Valuation.map_neg]; exact ha i j

theorem mem_integralMatrixSubring_iff {x : PermutedInvolutionMatrix s k} : x ∈ Om s ↔ IsIntegralMatrix₆ Valued.v x.m := Iff.rfl

def permutedInvolutionMatrixAlgEquiv : PermutedInvolutionMatrix s k ≃ₐ[k] Matrix ι ι k where
  toFun x := x.m
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem ex_red' : ∃ r : Om s →+* Matrix ι ι (IsLocalRing.ResidueField (Valued.v : Valuation k ℤᵐ⁰).valuationSubring),
    IsLocalHom r ∧ ∀ (c : k) (hc : algebraMap k (PermutedInvolutionMatrix s k) c ∈ Om s), Valued.v c < 1 → r ⟨_, hc⟩ = 0 := by
  obtain ⟨e, he⟩ := UnitaryTraceComparison.Loc.ex_equiv (permutedInvolutionMatrixAlgEquiv s (k := k)) (Om s) fun _ => Iff.rfl
  let V := (Valued.v : Valuation k ℤᵐ⁰).valuationSubring
  refine ⟨(IsLocalRing.residue V).mapMatrix.comp e.toRingHom, ⟨fun x hx => ?_⟩, fun c hc h => ?_⟩
  · have : IsUnit ((IsLocalRing.residue V).mapMatrix (e x)) := hx
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff, ← isUnit_iff_isUnit_det] at this
    simpa using this.map e.symm
  · ext i j
    have hij := congrFun (congrFun (he ⟨_, hc⟩) i) j
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, Matrix.zero_apply]
    rw [res_zero]
    rw [Matrix.map_apply] at hij
    rw [hij]
    show Valued.v ((algebraMap k (Matrix ι ι k) c) i j) < 1
    rw [algebraMap_matrix_apply]; split_ifs
    · exact h
    · simp

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem q_pos : 0 < qv v := residueCard_pos₃ v
theorem qv_inv_le_one₂ : (qv v)⁻¹ ≤ 1 := (inv_residueCard_lt_one₂ v).le
theorem intM_Cj_of_norm_le {w : ι → ℤ} (hw : ∀ x, w x = 0 ∨ w x = 1) {g : Matrix ι ι (Fv F v)} (hg : IsIntegralMatrix₃ v g)
    (hl : ∀ x y, w x < w y → ‖g x y‖ ≤ (qv v)⁻¹) : IsIntegralMatrix₃ v (Cj w g) := fun x y => by
  simp only [Cj, of_apply, norm_mul, norm_unif_zpow]
  have hq := q_pos (v := v)
  rcases hw x with hx | hx <;> rcases hw y with hy | hy <;> rw [hx, hy]
  · simpa using hg x y
  · have := hl x y (by omega)
    simp only [zero_sub, neg_neg, zpow_one]
    calc qv v * ‖g x y‖ ≤ qv v * (qv v)⁻¹ := mul_le_mul_of_nonneg_left this hq.le
      _ = 1 := mul_inv_cancel₀ hq.ne'
  · simp only [sub_zero, _root_.zpow_neg, zpow_one]
    exact (mul_le_of_le_one_right (by positivity) (hg x y)).trans qv_inv_le_one₂
  · simpa using hg x y
theorem norm_le_of_intM_Cj {w : ι → ℤ} {g : Matrix ι ι (Fv F v)} (h : IsIntegralMatrix₃ v (Cj w g)) (x y) (e : w x + 1 ≤ w y) :
    ‖g x y‖ ≤ (qv v)⁻¹ := by
  have := h x y
  simp only [Cj, of_apply, norm_mul, norm_unif_zpow] at this
  have hq := q_pos (v := v)
  have h1 : qv v ≤ qv v ^ (-(w x - w y)) := by
    calc qv v = qv v ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ _ := zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega)
  have h2 : qv v * ‖g x y‖ ≤ 1 := (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans this
  calc ‖g x y‖ = (qv v)⁻¹ * (qv v * ‖g x y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
    _ ≤ (qv v)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hq).le
    _ = _ := mul_one _
variable (v) in
def OrderedIwahoriSubgroup (o : ι → ℤ) : Subgroup (GL ι (Fv F v)) where
  carrier := {g | g ∈ IntegralGLSubgroup v ι ∧ ∀ a b, o b < o a → ‖g.val a b‖ ≤ (qv v)⁻¹}
  one_mem' := ⟨one_mem _, fun a b h => by
    rw [Units.val_one, one_apply_ne (by rintro rfl; exact lt_irrefl _ h), norm_zero]; exact (inv_residueCard_pos₂ v).le⟩
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, fun a b e => by
    rw [Units.val_mul, mul_apply]
    refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun c _ => ?_
    rw [norm_mul]
    rcases lt_or_ge (o c) (o a) with h1 | h1
    · exact (mul_le_mul (hg.2 a c h1) ((mem_integralGLSubgroup.1 hh.1).1 c b) (norm_nonneg _) (inv_residueCard_pos₂ v).le).trans_eq (mul_one _)
    · exact (mul_le_mul ((mem_integralGLSubgroup.1 hg.1).1 a c) (hh.2 c b (by omega)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, fun a b e => by
    let w : ι → ℤ := fun x => if o x < o a then 1 else 0
    have hw : ∀ x, w x = 0 ∨ w x = 1 := fun x => by by_cases h : o x < o a <;> simp [w, h]
    have hI : IsIntegralMatrix₃ v (Cj w g.val) := intM_Cj_of_norm_le hw (mem_integralGLSubgroup.1 hg.1).1 fun x y h => hg.2 x y (by
      by_contra h'; simp only [w] at h; split_ifs at h <;> omega)
    have hK : tG v w * g * (tG v w)⁻¹ ∈ IntegralGLSubgroup v ι := mem_integralGL_iff_norm_det.2 ⟨by rw [uniformizerTorus_conj_val]; exact hI, by
      rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]; exact (mem_integralGL_iff_norm_det.1 hg.1).2⟩
    have hK' := (mem_integralGLSubgroup.1 hK).2
    rw [show (tG v w * g * (tG v w)⁻¹)⁻¹ = tG v w * g⁻¹ * (tG v w)⁻¹ by group, uniformizerTorus_conj_val] at hK'
    exact norm_le_of_intM_Cj hK' a b (by simp [w, e])⟩
theorem mem_orderedIwahoriSubgroup_iff {o : ι → ℤ} {g : GL ι (Fv F v)} : g ∈ OrderedIwahoriSubgroup v o ↔ g ∈ IntegralGLSubgroup v ι ∧ ∀ a b, o b < o a → ‖g.val a b‖ ≤ (qv v)⁻¹ :=
  Iff.rfl
theorem levM_neg (μ : ι → ℤ) (g : Matrix ι ι (Fv F v)) : leviPartMatrix (-μ) g = leviPartMatrix μ g := by
  ext a b; simp [leviPartMatrix]
theorem fac_core {J : Subgroup (GL ι (Fv F v))} (hJ : J ≤ IntegralGLSubgroup v ι) {μ : ι → ℤ}
    (hP : ∀ g ∈ J, ∀ a b, μ a < μ b → ‖g.val a b‖ ≤ (qv v)⁻¹) {j : GL ι (Fv F v)} (hj : j ∈ J) {r : ℝ}
    (hr : 0 ≤ r) (hjr : ∀ a c, μ c < μ a → ‖j.val a c‖ ≤ r) :
    ∃ u ∈ unipotentRadicalGL μ (Fv F v), (∀ a b, ‖(u.val - 1) a b‖ ≤ r) ∧ u * j ∈ weightParabolicGL v (-μ) := by
  have H : ∀ a, ∃ x : ι → Fv F v, (∀ b, μ a ≤ μ b → x b = 0) ∧ (∀ b, ‖x b‖ ≤ r) ∧
      ∀ b, μ b < μ a → (x ᵥ* j.val) b = -j.val a b := fun a => by
    let S := {b // μ b < μ a}
    let D : Matrix S S (Fv F v) := j.val.submatrix Subtype.val Subtype.val
    let D' : Matrix S S (Fv F v) := (j⁻¹).val.submatrix Subtype.val Subtype.val
    have hc : Cong v 1 (D' * D) := fun b c => by
      have h1 : (j⁻¹ * j).val b.1 c.1 = (1 : GL ι (Fv F v)).val b.1 c.1 := by rw [inv_mul_cancel]
      rw [Units.val_one, Units.val_mul, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun e => μ e < μ a)] at h1
      have e1 : (1 : Matrix S S (Fv F v)) b c = (1 : Matrix ι ι (Fv F v)) b.1 c.1 := by
        simp only [one_apply, Subtype.val_inj]
      have e : (D' * D - 1) b c = -∑ e : {e // ¬ μ e < μ a}, (j⁻¹).val b.1 e.1 * j.val e.1 c.1 := by
        rw [Matrix.sub_apply, mul_apply, e1]; simp only [D, D', submatrix_apply]
        linear_combination h1
      rw [e, norm_neg, pow_one]
      refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun e _ => ?_
      rw [norm_mul]
      have hb := b.2; have he := e.2
      exact (mul_le_mul (hP _ (inv_mem hj) b.1 e.1 (by omega)) ((mem_integralGLSubgroup.1 (hJ hj)).1 _ _)
        (norm_nonneg _) (inv_residueCard_pos₂ v).le).trans_eq (mul_one _)
    obtain ⟨k, hk, ek⟩ := Cong.exists_gl one_pos hc
    let z : S → Fv F v := fun b => -j.val a b.1
    let y : S → Fv F v := z ᵥ* ((k⁻¹).val * D')
    have hy : y ᵥ* D = z := by
      simp only [y]
      rw [vecMul_vecMul, Matrix.mul_assoc, ← ek, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
    have hM : IsIntegralMatrix₃ v ((k⁻¹).val * D') :=
      ((inv_mem hk).1.integralMatrix_of_congruent).mul fun b c => (mem_integralGLSubgroup.1 (hJ hj)).2 b.1 c.1
    refine ⟨fun b => if h : μ b < μ a then y ⟨b, h⟩ else 0, fun b e => dif_neg (by omega), fun b => ?_,
      fun b hb => ?_⟩
    · dsimp only; split_ifs with h
      · refine norm_sum_le_of_le_local _ _ hr fun c _ => ?_
        rw [norm_mul, norm_neg]
        exact (mul_le_mul (hjr a c.1 c.2) (hM c ⟨b, h⟩) (norm_nonneg _) hr).trans_eq (mul_one _)
      · simpa using hr
    · have := congrFun hy ⟨b, hb⟩
      simp only [z] at this
      rw [← this]
      simp only [vecMul, dotProduct, submatrix_apply, D]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun b => μ b < μ a), Finset.sum_eq_zero
        (s := (Finset.univ : Finset {b // ¬ μ b < μ a})) fun c _ => by rw [dif_neg c.2, zero_mul], add_zero]
      exact Finset.sum_congr rfl fun c _ => by rw [dif_pos c.2]
  choose x h0 h1 h2 using H
  have hR : Rad μ (1 + of x) := fun a b e => by simp [h0 a b e]
  obtain ⟨u, eu⟩ : IsUnit (1 + of x) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hR.det]; exact isUnit_one)
  refine ⟨u, mem_unipotentRadicalGL.2 (eu ▸ hR), fun a b => by simpa [eu] using h1 a b, fun a b e => ?_⟩
  have := h2 a b (by simpa using e)
  simp only [Units.val_mul, eu, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  exact add_eq_zero_iff_eq_neg'.2 this
theorem fac {J : Subgroup (GL ι (Fv F v))} (hJ : J ≤ IntegralGLSubgroup v ι) {μ : ι → ℤ}
    (hP : ∀ g ∈ J, ∀ a b, μ a < μ b → ‖g.val a b‖ ≤ (qv v)⁻¹) {r : ℝ} (hr : 0 ≤ r)
    (hjr : ∀ j ∈ J, ∀ a c, μ c < μ a → ‖j.val a c‖ ≤ r)
    (hU : ∀ u ∈ unipotentRadicalGL μ (Fv F v), (∀ a b, ‖(u.val - 1) a b‖ ≤ r) → u ∈ J)
    (hL : ∀ p ∈ J, ∀ l : GL ι (Fv F v), l.val = leviPartMatrix μ p.val → (l⁻¹).val = leviPartMatrix μ (p⁻¹).val → l ∈ J)
    {j : GL ι (Fv F v)} (hj : j ∈ J) :
    ∃ n ∈ J ⊓ unipotentRadicalGL μ (Fv F v), ∃ m ∈ J ⊓ weightLeviGL v μ, ∃ n' ∈ J ⊓ unipotentRadicalGL (-μ) (Fv F v), j = n * m * n' := by
  obtain ⟨u, hu, hur, hp⟩ := fac_core hJ hP hj hr (hjr j hj)
  have huJ := hU u hu hur
  have hpJ : u * j ∈ J := mul_mem huJ hj
  obtain ⟨l, hl, el, el', hpl⟩ := exists_lev hp
  rw [levM_neg] at el el'
  have hlJ := hL _ hpJ l el el'
  refine ⟨u⁻¹, Subgroup.mem_inf.2 ⟨inv_mem huJ, inv_mem hu⟩, l, Subgroup.mem_inf.2 ⟨hlJ, by rwa [weightLeviGL_neg] at hl⟩,
    l⁻¹ * (u * j), Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hlJ) hpJ, ?_⟩, by group⟩
  have := par_norm (inv_mem hl.1) hpl
  have e : l⁻¹ * (u * j) = l⁻¹ * (u * j * l⁻¹) * l⁻¹⁻¹ := by group
  rw [e]; exact this
theorem norm_levM_le (μ : ι → ℤ) (g : Matrix ι ι (Fv F v)) (a b) : ‖leviPartMatrix μ g a b‖ ≤ ‖g a b‖ := by
  simp only [leviPartMatrix, of_apply]; split_ifs <;> simp
theorem fac_K {m : ℕ} (hm : 0 < m) (μ : ι → ℤ) {j : GL ι (Fv F v)} (hj : j ∈ PrincipalCongruenceSubgroupGL v ι m) :
    ∃ n ∈ PrincipalCongruenceSubgroupGL v ι m ⊓ unipotentRadicalGL μ (Fv F v), ∃ l ∈ PrincipalCongruenceSubgroupGL v ι m ⊓ weightLeviGL v μ,
      ∃ n' ∈ PrincipalCongruenceSubgroupGL v ι m ⊓ unipotentRadicalGL (-μ) (Fv F v), j = n * l * n' := by
  have hoff : ∀ g ∈ PrincipalCongruenceSubgroupGL v ι m, ∀ a b, a ≠ b → ‖g.val a b‖ ≤ (qv v)⁻¹ ^ m := fun g hg a b e => by
    simpa [Matrix.sub_apply, one_apply_ne e] using hg.1 a b
  refine fac (principalCongruenceSubgroupGL_le₄ m) (fun g hg a b e => (hoff g hg a b (by rintro rfl; omega)).trans
    (pow_le_of_le_one (inv_residueCard_pos₂ v).le qv_inv_le_one₂ hm.ne')) (pow_nonneg (inv_residueCard_pos₂ v).le m)
    (fun g hg a c e => hoff g hg a c (by rintro rfl; omega)) (fun u _ hu => (mem_principalCongruenceSubgroupGL_pos hm).2 hu)
    (fun p hp l el _ => (mem_principalCongruenceSubgroupGL_pos hm).2 (el ▸ leviPartMatrix_congruence hp.1)) hj
variable (v) in
theorem orderedIwahoriSubgroup_factorisation {o μ : ι → ℤ} (hμ : ∀ a b, o a ≤ o b → μ b ≤ μ a) {j : GL ι (Fv F v)} (hj : j ∈ OrderedIwahoriSubgroup v o) :
    ∃ n ∈ OrderedIwahoriSubgroup v o ⊓ unipotentRadicalGL μ (Fv F v), ∃ l ∈ OrderedIwahoriSubgroup v o ⊓ weightLeviGL v μ,
      ∃ n' ∈ OrderedIwahoriSubgroup v o ⊓ unipotentRadicalGL (-μ) (Fv F v), j = n * l * n' := by
  refine fac (J := OrderedIwahoriSubgroup v o) (fun g hg => hg.1) (fun g hg a b e => hg.2 a b (by by_contra h; have := hμ a b (by omega); omega))
    zero_le_one (fun g hg a c _ => (mem_integralGLSubgroup.1 hg.1).1 a c) (fun u hu hur => ⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩,
      fun a b e => ?_⟩) (fun p hp l el el' => ⟨mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩, fun a b e => ?_⟩) hj
  · have : u.val a b = (u.val - 1) a b + (1 : Matrix ι ι (Fv F v)) a b := by simp
    rw [this]; exact norm_add_le_of_le_local (hur a b) (IsIntegralMatrix₃.one a b)
  · rw [(mem_unipotentRadicalGL.1 hu).det, norm_one]
  · rw [(mem_unipotentRadicalGL.1 hu) a b (hμ b a e.le), one_apply_ne (by rintro rfl; omega), norm_zero]
    exact (inv_residueCard_pos₂ v).le
  · rw [el]; exact (norm_levM_le μ _ a b).trans ((mem_integralGLSubgroup.1 hp.1).1 a b)
  · rw [el']; exact (norm_levM_le μ _ a b).trans ((mem_integralGLSubgroup.1 hp.1).2 a b)
  · rw [el]; exact (norm_levM_le μ _ a b).trans (hp.2 a b e)
theorem fac_op {J : Subgroup (GL ι (Fv F v))} {μ : ι → ℤ}
    (H : ∀ j ∈ J, ∃ n ∈ J ⊓ unipotentRadicalGL μ (Fv F v), ∃ m ∈ J ⊓ weightLeviGL v μ, ∃ n' ∈ J ⊓ unipotentRadicalGL (-μ) (Fv F v), j = n * m * n')
    {j : GL ι (Fv F v)} (hj : j ∈ J) :
    ∃ n' ∈ J ⊓ unipotentRadicalGL (-μ) (Fv F v), ∃ m ∈ J ⊓ weightLeviGL v μ, ∃ n ∈ J ⊓ unipotentRadicalGL μ (Fv F v), j = n' * m * n := by
  obtain ⟨n, hn, m, hm, n', hn', e⟩ := H _ (inv_mem hj)
  exact ⟨n'⁻¹, inv_mem hn', m⁻¹, inv_mem hm, n⁻¹, inv_mem hn, by rw [← inv_inv j, e]; group⟩
theorem fac_uniq {μ : ι → ℤ} {n n₁ m m₁ n' n₁' : GL ι (Fv F v)} (hn : n ∈ unipotentRadicalGL μ (Fv F v))
    (hn₁ : n₁ ∈ unipotentRadicalGL μ (Fv F v)) (hm : m ∈ weightLeviGL v μ) (hm₁ : m₁ ∈ weightLeviGL v μ) (hn' : n' ∈ unipotentRadicalGL (-μ) (Fv F v))
    (hn₁' : n₁' ∈ unipotentRadicalGL (-μ) (Fv F v)) (e : n * m * n' = n₁ * m₁ * n₁') : n = n₁ ∧ m = m₁ ∧ n' = n₁' := by
  have h1 : n₁⁻¹ * n = m₁ * (n₁' * n'⁻¹) * m⁻¹ := by
    calc n₁⁻¹ * n = n₁⁻¹ * (n * m * n') * n'⁻¹ * m⁻¹ := by group
      _ = _ := by rw [e]; group
  have h2 : n₁⁻¹ * n = 1 := rad_opp (mul_mem (inv_mem hn₁) hn) (by
    rw [h1]; refine mul_mem (mul_mem ?_ (rad_le_par (mul_mem hn₁' (inv_mem hn')))) (inv_mem ?_)
    · rw [← weightLeviGL_neg] at hm₁; exact hm₁.1
    · rw [← weightLeviGL_neg] at hm; exact hm.1)
  have en : n₁ = n := inv_mul_eq_one.1 h2
  rw [en] at e
  have h3 : n₁' * n'⁻¹ = m₁⁻¹ * m := by
    have e3 : m * n' = m₁ * n₁' := by rw [mul_assoc, mul_assoc] at e; exact mul_left_cancel e
    calc n₁' * n'⁻¹ = m₁⁻¹ * (m₁ * n₁') * n'⁻¹ := by rw [inv_mul_cancel_left]
      _ = m₁⁻¹ * m := by rw [← e3, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  have h4 : n₁' * n'⁻¹ = 1 := rad_opp (mul_mem hn₁' (inv_mem hn')) (by
    rw [neg_neg, h3]; exact mul_mem (inv_mem hm₁.1) hm.1)
  have e' : n₁' = n' := mul_inv_eq_one.1 h4
  rw [e'] at e
  refine ⟨en.symm, ?_, e'.symm⟩
  rw [mul_assoc, mul_assoc] at e
  exact mul_right_cancel (mul_left_cancel e)
def dgI (τ : ι → (Fv F v)ˣ) : GL ι (Fv F v) :=
  ⟨diagonal fun a => (τ a).val, diagonal fun a => (τ a)⁻¹.val, by simp, by simp⟩
theorem dgI_conj_apply (τ : ι → (Fv F v)ˣ) (g : GL ι (Fv F v)) (a b) :
    (dgI τ * g * (dgI τ)⁻¹).val a b = (τ a).val * g.val a b * (τ b)⁻¹.val := by
  simp [dgI, Units.val_mul, diagonal_mul, mul_diagonal, Units.inv_mk]
theorem norm_dgI_conj_sub_one (τ : ι → (Fv F v)ˣ) (g : GL ι (Fv F v)) (a b) :
    ‖((dgI τ * g * (dgI τ)⁻¹).val - 1) a b‖ = ‖(τ a).val‖ * ‖(g.val - 1) a b‖ * ‖(τ b)⁻¹.val‖ := by
  rw [Matrix.sub_apply, Matrix.sub_apply, dgI_conj_apply]
  by_cases h : a = b
  · subst h
    have e1 : (τ a).val * g.val a a * (τ a)⁻¹.val = g.val a a := by
      rw [mul_comm (τ a).val, mul_assoc, Units.mul_inv, mul_one]
    have e2 : ‖(τ a).val‖ * ‖(τ a)⁻¹.val‖ = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]
    rw [e1, one_apply_eq]
    calc ‖g.val a a - 1‖ = ‖g.val a a - 1‖ * (‖(τ a).val‖ * ‖(τ a)⁻¹.val‖) := by rw [e2, mul_one]
      _ = _ := by ring
  · rw [one_apply_ne h, sub_zero, sub_zero, norm_mul, norm_mul]
theorem conj_rad {μ : ι → ℤ} (τ : ι → (Fv F v)ˣ) {n : GL ι (Fv F v)} (hn : n ∈ unipotentRadicalGL μ (Fv F v)) :
    dgI τ * n * (dgI τ)⁻¹ ∈ unipotentRadicalGL μ (Fv F v) := mem_unipotentRadicalGL.2 fun a b e => by
  rw [dgI_conj_apply, (mem_unipotentRadicalGL.1 hn) a b e]
  by_cases h : a = b
  · subst h; rw [one_apply_eq, mul_one, Units.mul_inv]
  · rw [one_apply_ne h, mul_zero, zero_mul]
theorem conj_small {μ : ι → ℤ} (τ : ι → (Fv F v)ˣ) (hτ : ∀ a b, μ b < μ a → ‖(τ a).val‖ ≤ ‖(τ b).val‖)
    {n : GL ι (Fv F v)} (hn : n ∈ unipotentRadicalGL μ (Fv F v)) (a b) :
    ‖((dgI τ * n * (dgI τ)⁻¹).val - 1) a b‖ ≤ ‖(n.val - 1) a b‖ := by
  rw [norm_dgI_conj_sub_one]
  rcases lt_or_ge (μ b) (μ a) with e | e
  · have h1 : ‖(τ a).val‖ * ‖(τ b)⁻¹.val‖ ≤ 1 := by
      calc ‖(τ a).val‖ * ‖(τ b)⁻¹.val‖ ≤ ‖(τ b).val‖ * ‖(τ b)⁻¹.val‖ :=
            mul_le_mul_of_nonneg_right (hτ a b e) (norm_nonneg _)
        _ = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]
    calc _ = ‖(τ a).val‖ * ‖(τ b)⁻¹.val‖ * ‖(n.val - 1) a b‖ := by ring
      _ ≤ 1 * ‖(n.val - 1) a b‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := one_mul _
  · rw [Matrix.sub_apply, (mem_unipotentRadicalGL.1 hn) a b e, sub_self, norm_zero, mul_zero, zero_mul]
theorem conj_K {m : ℕ} (hm : 0 < m) {μ : ι → ℤ} (τ : ι → (Fv F v)ˣ)
    (hτ : ∀ a b, μ b < μ a → ‖(τ a).val‖ ≤ ‖(τ b).val‖) {n : GL ι (Fv F v)}
    (hn : n ∈ PrincipalCongruenceSubgroupGL v ι m ⊓ unipotentRadicalGL μ (Fv F v)) : dgI τ * n * (dgI τ)⁻¹ ∈ PrincipalCongruenceSubgroupGL v ι m ⊓ unipotentRadicalGL μ (Fv F v) :=
  Subgroup.mem_inf.2 ⟨(mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => (conj_small τ hτ (Subgroup.mem_inf.1 hn).2 a b).trans
    ((Subgroup.mem_inf.1 hn).1.1 a b), conj_rad τ (Subgroup.mem_inf.1 hn).2⟩
theorem dgI_conj_mem_orderedIwahori_inf_radGL {o μ : ι → ℤ} (τ : ι → (Fv F v)ˣ)
    (hτ : ∀ a b, μ b < μ a → ‖(τ a).val‖ ≤ ‖(τ b).val‖) {n : GL ι (Fv F v)}
    (hn : n ∈ OrderedIwahoriSubgroup v o ⊓ unipotentRadicalGL μ (Fv F v)) : dgI τ * n * (dgI τ)⁻¹ ∈ OrderedIwahoriSubgroup v o ⊓ unipotentRadicalGL μ (Fv F v) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hn
  have hs := conj_small τ hτ h2
  have hI : IsIntegralMatrix₃ v n.val := (mem_integralGLSubgroup.1 h1.1).1
  have hs1 : ∀ a b, ‖(n.val - 1) a b‖ ≤ 1 := fun a b => by
    rw [Matrix.sub_apply]; exact norm_sub_le_of_le_local (hI a b) (IsIntegralMatrix₃.one a b)
  refine Subgroup.mem_inf.2 ⟨⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩, fun a b e => ?_⟩, conj_rad τ h2⟩
  · have : (dgI τ * n * (dgI τ)⁻¹).val a b = ((dgI τ * n * (dgI τ)⁻¹).val - 1) a b +
      (1 : Matrix ι ι (Fv F v)) a b := by simp
    rw [this]; exact norm_add_le_of_le_local ((hs a b).trans (hs1 a b)) (IsIntegralMatrix₃.one a b)
  · rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]; exact (mem_integralGL_iff_norm_det.1 h1.1).2
  · have hab : a ≠ b := by rintro rfl; omega
    have := hs a b
    rw [Matrix.sub_apply, Matrix.sub_apply, one_apply_ne hab, sub_zero, sub_zero] at this
    exact this.trans (h1.2 a b e)
theorem dgI_comm_of_mem_levGL {μ : ι → ℤ} (τ : ι → (Fv F v)ˣ) (hτ : ∀ a b, μ a = μ b → τ a = τ b) {m : GL ι (Fv F v)}
    (hm : m ∈ weightLeviGL v μ) : dgI τ * m = m * dgI τ := Units.ext (by
  refine Matrix.ext fun a b => ?_
  simp only [dgI, Units.val_mul, diagonal_mul, mul_diagonal]
  by_cases e : μ a = μ b
  · rw [hτ a b e, mul_comm]
  · simp [mem_weightLeviGL.1 hm a b e])
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι)
def tg : (PermutedInvolutionMatrix s (Fv F v))ˣ ≃* GL ι (Fv F v) := MulEquiv.refl _
variable {s}
theorem toGeneralLinear_val₂ (g : (PermutedInvolutionMatrix s (Fv F v))ˣ) : (tg s g).val = g.val.m := rfl
theorem val_inv_tg (g : (PermutedInvolutionMatrix s (Fv F v))ˣ) : ((tg s g)⁻¹).val = (g⁻¹).val.m := rfl
theorem mem_JL_iff_mem_principalCongruence [StarRing (Fv F v)] {j : ℕ} {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} :
    g ∈ NormCongruenceLevel s (fun _ _ => j) (unif v).val ↔ tg s g ∈ PrincipalCongruenceSubgroupGL v ι j := by
  rw [UnitaryBaseChange.LocalMatchingReduction₂.mem_normCongruenceLevel_const_iff, norm_unif, mem_principalCongruenceSubgroupGL_iff]
  refine ⟨fun h => ⟨mem_integralGLSubgroup.2 ⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨(mem_integralGLSubgroup.1 h.1).1, (mem_integralGLSubgroup.1 h.1).2, h.2⟩⟩
theorem mem_JL_iff_mem_iwahori [StarRing (Fv F v)] {o : ι → ℤ} {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} :
    g ∈ NormCongruenceLevel s (fun a b => if o b < o a then 1 else 0) (unif v).val ↔ tg s g ∈ OrderedIwahoriSubgroup v o := by
  have e : {g : (PermutedInvolutionMatrix s (Fv F v))ˣ | (∀ a b, ‖g.val.m a b‖ ≤ 1) ∧ (∀ a b, ‖(g⁻¹).val.m a b‖ ≤ 1) ∧
      ∀ a b, ‖(g.val.m - 1) a b‖ ≤ ‖(unif v).val‖ ^ (if o b < o a then 1 else 0)} =
      ((OrderedIwahoriSubgroup v o).comap (tg s).toMonoidHom : Set _) := by
    ext g
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, mem_orderedIwahoriSubgroup_iff, mem_integralGLSubgroup,
      norm_unif]
    refine ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun a b e => ?_⟩, fun h => ⟨h.1.1, h.1.2, fun a b => ?_⟩⟩
    · have := h.2.2 a b
      rwa [if_pos e, pow_one, Matrix.sub_apply, one_apply_ne (by rintro rfl; omega), sub_zero] at this
    · split_ifs with e
      · rw [pow_one, Matrix.sub_apply, one_apply_ne (by rintro rfl; omega), sub_zero]; exact h.2 a b e
      · rw [pow_zero, Matrix.sub_apply]; exact norm_sub_le_of_le_local (h.1.1 a b) (IsIntegralMatrix₃.one a b)
  unfold NormCongruenceLevel; rw [e, Subgroup.closure_eq]; rfl
section st
variable [StarRing (Fv F v)]
theorem star_val (g : (PermutedInvolutionMatrix s (Fv F v))ˣ) (a b : ι) : (star g).val.m a b = star (g.val.m (s.σ b) (s.σ a)) := by
  have hb : ∀ j, (b = s.σ j ↔ s.σ b = j) := fun j => ⟨fun h => by rw [h, s.inv], fun h => by rw [← h, s.inv]⟩
  rw [Units.coe_star, PermutedInvolutionMatrix.star_def]; simp [InvolutionPermutationMatrix, mul_apply, conjTranspose_apply, hb]
theorem star_sub_val (g : (PermutedInvolutionMatrix s (Fv F v))ˣ) (a b : ι) :
    ((star g).val.m - 1) a b = star ((g.val.m - 1) (s.σ b) (s.σ a)) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, star_val, star_sub]
  congr 1
  by_cases h : a = b
  · subst h; simp
  · rw [one_apply_ne h, one_apply_ne (fun e => h (by rw [← s.inv a, ← e, s.inv])), star_zero]
variable {ν : ι → ℤ}
theorem star_rad (hν : ∀ a, ν (s.σ a) = -ν a) {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : tg s g ∈ unipotentRadicalGL ν (Fv F v)) :
    tg s (star g) ∈ unipotentRadicalGL ν (Fv F v) := mem_unipotentRadicalGL.2 fun a b e => by
  show (star g).val.m a b = (1 : Matrix ι ι (Fv F v)) a b
  rw [← sub_eq_zero, ← Matrix.sub_apply, star_sub_val]
  have h2 : (g.val.m - 1) (s.σ b) (s.σ a) = 0 := by
    rw [Matrix.sub_apply]; exact sub_eq_zero.2 ((mem_unipotentRadicalGL.1 h) _ _ (by rw [hν, hν]; omega))
  rw [h2, star_zero]
theorem star_lev (hν : ∀ a, ν (s.σ a) = -ν a) {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : tg s g ∈ weightLeviGL v ν) :
    tg s (star g) ∈ weightLeviGL v ν := mem_weightLeviGL.2 fun a b e => by
  show (star g).val.m a b = 0
  rw [star_val, show g.val.m (s.σ b) (s.σ a) = 0 from mem_weightLeviGL.1 h _ _ (by rw [hν, hν]; omega), star_zero]
theorem star_integralGLSubgroup (hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖) {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : tg s g ∈ IntegralGLSubgroup v ι) :
    tg s (star g) ∈ IntegralGLSubgroup v ι := by
  rw [mem_integralGLSubgroup] at h ⊢
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [toGeneralLinear_val₂, star_val, hst]; exact h.1 _ _
  · show ‖(star g)⁻¹.val.m a b‖ ≤ 1
    rw [← star_inv, star_val, hst]; exact h.2 _ _
theorem star_K (hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖) {m : ℕ} {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : tg s g ∈ PrincipalCongruenceSubgroupGL v ι m) :
    tg s (star g) ∈ PrincipalCongruenceSubgroupGL v ι m := by
  rw [mem_principalCongruenceSubgroupGL_iff] at h ⊢
  exact ⟨star_integralGLSubgroup hst h.1, fun a b => by rw [toGeneralLinear_val₂, star_sub_val, hst]; exact h.2 _ _⟩
theorem star_mem_orderedIwahoriSubgroup (hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖) {o : ι → ℤ} (ho : ∀ a b, o b < o a → o (s.σ a) < o (s.σ b))
    {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : tg s g ∈ OrderedIwahoriSubgroup v o) : tg s (star g) ∈ OrderedIwahoriSubgroup v o :=
  ⟨star_integralGLSubgroup hst h.1, fun a b e => by rw [toGeneralLinear_val₂, star_val, hst]; exact h.2 _ _ (ho a b e)⟩
theorem unitary_iwahori_factorisation {J : Subgroup (GL ι (Fv F v))} (hν : ∀ a, ν (s.σ a) = -ν a)
    (H : ∀ j ∈ J, ∃ n ∈ J ⊓ unipotentRadicalGL ν (Fv F v), ∃ m ∈ J ⊓ weightLeviGL v ν, ∃ n' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v), j = n * m * n') {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (hg : tg s g ∈ J)
    (hu : star g * g = 1) : ∃ n m n' : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s n ∈ J ⊓ unipotentRadicalGL ν (Fv F v) ∧ star n * n = 1 ∧
      tg s m ∈ J ⊓ weightLeviGL v ν ∧ star m * m = 1 ∧ tg s n' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v) ∧ star n' * n' = 1 ∧
      g = n * m * n' := by
  obtain ⟨n, hn, m, hm, n', hn', e⟩ := H _ hg
  let N := (tg s).symm n; let M := (tg s).symm m; let N' := (tg s).symm n'
  have hν' : ∀ a, (-ν) (s.σ a) = -(-ν) a := fun a => by simp [hν]
  have eg : g = N * M * N' := e
  have e2 : g = (star N)⁻¹ * (star M)⁻¹ * (star N')⁻¹ := by
    rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, ← star_mul, ← star_mul, ← eg]
    exact eq_inv_of_mul_eq_one_right hu
  obtain ⟨u1, u2, u3⟩ := fac_uniq (Subgroup.mem_inf.1 hn).2 (inv_mem (star_rad hν (Subgroup.mem_inf.1 hn).2))
    (Subgroup.mem_inf.1 hm).2 (inv_mem (star_lev hν (Subgroup.mem_inf.1 hm).2)) (Subgroup.mem_inf.1 hn').2
    (inv_mem (star_rad hν' (Subgroup.mem_inf.1 hn').2)) (e.symm.trans (congrArg (tg s) e2))
  have v1 : N = (star N)⁻¹ := u1
  have v2 : M = (star M)⁻¹ := u2
  have v3 : N' = (star N')⁻¹ := u3
  refine ⟨N, M, N', hn, ?_, hm, ?_, hn', ?_, eg⟩
  · nth_rewrite 2 [v1]; exact mul_inv_cancel _
  · nth_rewrite 2 [v2]; exact mul_inv_cancel _
  · nth_rewrite 2 [v3]; exact mul_inv_cancel _
end st
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix NumberField
open UnitaryLift (OddUnitaryIndex ixE)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def InvolutionPermutationUnit {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι) (k : Type) [Field k] [StarRing k] : (PermutedInvolutionMatrix s k)ˣ :=
  ⟨InvolutionPermutationMatrix s k, InvolutionPermutationMatrix s k, involutionPermutationMatrix_mul_self s, involutionPermutationMatrix_mul_self s⟩

theorem JL_ne_JL_zero {w : AdelicSymplecticBasics.Pl E} [StarRing (AdelicSymplecticBasics.Fv E w)] (n : ℕ) (hn : 1 ≤ n) (e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ)
    (he : (∃ j, 1 ≤ j ∧ e = fun _ _ => j) ∨ e = fun a b => if ixE n b < ixE n a then 1 else 0) :
    NormCongruenceLevel (s0 n) e (SymplecticTransfer.unif w).val ≠ NormCongruenceLevel (s0 n) (fun _ _ => 0) (SymplecticTransfer.unif w).val := by
  intro h
  have q1 := SymplecticTransfer.one_lt_residueCard₇ w
  have hq : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ q1
  have ent : ∀ a b : OddUnitaryIndex n, (InvolutionPermutationUnit (s0 n) (AdelicSymplecticBasics.Fv E w)).val.m a b = if b = (s0 n).σ a then 1 else 0 :=
    fun _ _ => rfl
  have hP : InvolutionPermutationUnit (s0 n) (AdelicSymplecticBasics.Fv E w) ∈ NormCongruenceLevel (s0 n) (fun _ _ => 0) (SymplecticTransfer.unif w).val := by
    rw [mem_normCongruenceLevel_const_iff]
    have b1 : ∀ a b : OddUnitaryIndex n, ‖(InvolutionPermutationUnit (s0 n) (AdelicSymplecticBasics.Fv E w)).val.m a b‖ ≤ 1 := fun a b => by
      rw [ent]; split_ifs <;> simp
    refine ⟨b1, b1, fun a b => ?_⟩
    rw [pow_zero, Matrix.sub_apply]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b1 a b) ?_)
    rw [norm_neg, one_apply]; split_ifs <;> simp
  have hP' := h ▸ hP
  have a0 : (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ := rfl
  rcases he with ⟨j, hj, rfl⟩ | rfl
  · rw [mem_normCongruenceLevel_const_iff] at hP'
    have := hP'.2.2 (.inl (.inl ⟨0, hn⟩)) (.inl (.inl ⟨0, hn⟩))
    rw [Matrix.sub_apply, ent, one_apply_eq, if_neg (by simp [s0]), zero_sub, norm_neg, norm_one,
      SymplecticTransfer.norm_unif] at this
    exact absurd this (not_le.2 (pow_lt_one₀ (by positivity) hq (by omega)))
  · have he' : (fun a b : OddUnitaryIndex n => if ixE n b < ixE n a then 1 else 0) =
        fun a b => if ((ixE n b : ℕ) : ℤ) < ((ixE n a : ℕ) : ℤ) then 1 else 0 := by
      funext a b; simp only [Fin.lt_def, Nat.cast_lt]
    rw [he', UnitaryBaseChange.LocalDoubleCosetMatching.mem_JL_iff_mem_iwahori] at hP'
    have := hP'.2 (.inl (.inr ⟨0, hn⟩)) (.inl (.inl ⟨0, hn⟩)) (by simp [UnitaryLift.ixE]; omega)
    rw [UnitaryBaseChange.LocalDoubleCosetMatching.toGeneralLinear_val₂, ent, if_pos (by rfl), norm_one] at this
    exact absurd this (not_le.2 hq)

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped NumberField Matrix
open NumberField Matrix
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem SG_eq_involutionPermutationMatrix (n : ℕ) (A : Type) [CommRing A] : OddFormMatrix n A = InvolutionPermutationMatrix (s0 n) A := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [OddFormMatrix, UnitaryLift.EvenFormMatrix, InvolutionPermutationMatrix, s0, fromBlocks, one_apply, eq_comm]

theorem involutionPermutationMatrix_mul_mul_apply {ι : Type} [Fintype ι] [DecidableEq ι] {s : IndexInvolution ι} {A : Type} [CommRing A]
    (M : Matrix ι ι A) (a b : ι) : (InvolutionPermutationMatrix s A * M * InvolutionPermutationMatrix s A) a b = M (s.σ a) (s.σ b) := by
  simp only [mul_apply, InvolutionPermutationMatrix, of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (s.σ b)]
  · simp [s.inv]
  · intro c _ hc; rw [if_neg]; intro h; exact hc (by rw [h, s.inv])
  · simp

theorem hw0 (hv : ¬ Split v) : cP (UnitaryLift.chosenPlaceAbove₂ v).1 = (UnitaryLift.chosenPlaceAbove₂ v).1 := by
  by_contra h
  exact hv fun u hu => h (by rw [← UnitaryLift.placeOver_eq_of_not_split hv (UnitaryLift.chosenPlaceAbove₂ v) u]; exact hu)

def ev (hv : ¬ Split v) : SemilocalCompletion v ≃+* DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1 := UnitaryLift.avE hv (UnitaryLift.chosenPlaceAbove₂ v)

theorem ev_star (hv : ¬ Split v) (x : SemilocalCompletion v) :
    ev hv (star x) = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) (hw0 hv) (ev hv x) := by
  show evO (UnitaryLift.chosenPlaceAbove₂ v) (star x) = _
  rw [UnitaryLift.evalAt_star_eq_completionConjInv]
  have key : ∀ (u : Ov v) (_ : u = UnitaryLift.chosenPlaceAbove₂ v) (h : cP u.1 = (UnitaryLift.chosenPlaceAbove₂ v).1),
      UnitaryLift.cL h (evO u x) = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) (hw0 hv) (evO (UnitaryLift.chosenPlaceAbove₂ v) x) := by
    rintro u rfl h; rfl
  exact key _ (UnitaryLift.placeOver_eq_of_not_split hv _ _) _

theorem norm_ev (hv : ¬ Split v) (x : SemilocalCompletion v) : ‖ev hv x‖ = ‖x‖ := (UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (UnitaryLift.chosenPlaceAbove₂ v) x).symm

def Φm (hv : ¬ Split v) : MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v) ≃+* PermutedInvolutionMatrix (s0 n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1) where
  toFun x := x.m.map (ev hv)
  invFun y := y.m.map (ev hv).symm
  left_inv x := Matrix.ext fun a b => (ev hv).symm_apply_apply (x a b)
  right_inv y := Matrix.ext fun a b => (ev hv).apply_symm_apply (y a b)
  map_mul' x y := Matrix.map_mul
  map_add' x y := Matrix.map_add _ (map_add _) _ _

theorem Φm_apply (hv : ¬ Split v) (x : MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v)) (a b : OddUnitaryIndex n) : (Φm hv x).m a b = ev hv (x.m a b) := rfl

theorem Φm_star (hv : ¬ Split v) (x : MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v)) :
    let _ := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv); Φm hv (star x) = star (Φm hv x) := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  refine Matrix.ext fun a b => ?_
  show ev hv ((OddFormMatrix n (SemilocalCompletion v) * x.mᴴ * OddFormMatrix n (SemilocalCompletion v) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b) =
    (InvolutionPermutationMatrix (s0 n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1) * (Φm hv x).mᴴ * InvolutionPermutationMatrix (s0 n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1) :
      Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1)) a b
  rw [SG_eq_involutionPermutationMatrix, involutionPermutationMatrix_mul_mul_apply, involutionPermutationMatrix_mul_mul_apply, conjTranspose_apply, conjTranspose_apply, ev_star]; rfl

def Φu (hv : ¬ Split v) : LocalInvolutionMatrixUnits n v ≃* (PermutedInvolutionMatrix (s0 n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1))ˣ := Units.mapEquiv (Φm hv).toMulEquiv

theorem Φu_val (hv : ¬ Split v) (g : LocalInvolutionMatrixUnits n v) : (Φu hv g).val = Φm hv g.val := rfl

theorem Φu_star (hv : ¬ Split v) (g : LocalInvolutionMatrixUnits n v) :
    let _ := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv); Φu hv (star g) = star (Φu hv g) := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  exact Units.ext (Φm_star hv g.val)

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped NumberField Matrix Topology
open NumberField Matrix
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

abbrev ϖw (v : V E) : DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1 := (SymplecticTransfer.unif (UnitaryLift.chosenPlaceAbove₂ v).1).val

theorem norm_ϖw (v : V E) : ‖ϖw v‖ = (UnitaryLift.residueCardAbove v)⁻¹ := SymplecticTransfer.norm_unif _

theorem JK_eq_comap_JL_of_not_split (hv : ¬ Split v) [StarRing (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1)] (e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ) :
    EntrywiseCongruenceSubgroup n v e = (NormCongruenceLevel (s0 n) e (ϖw v)).comap (Φu hv).toMonoidHom := by
  have hS : ∀ g : LocalInvolutionMatrixUnits n v, (g ∈ UnitaryLift.SemilocalIntegralGL (OddUnitaryIndex n) v ∧ ∀ a b, ‖(g.val.m - 1) a b‖ ≤ (UnitaryLift.residueCardAbove v)⁻¹ ^ e a b) ↔
      ((∀ a b, ‖(Φu hv g).val.m a b‖ ≤ 1) ∧ (∀ a b, ‖((Φu hv g)⁻¹).val.m a b‖ ≤ 1) ∧
        ∀ a b, ‖((Φu hv g).val.m - 1) a b‖ ≤ ‖ϖw v‖ ^ e a b) := fun g => by
    have hK : g ∈ UnitaryLift.SemilocalIntegralGL (OddUnitaryIndex n) v ↔ (∀ i j, ‖g.val.m i j‖ ≤ 1) ∧ ∀ i j, ‖(g⁻¹).val.m i j‖ ≤ 1 := UnitaryLift.mem_KA'
    rw [hK, norm_ϖw, ← map_inv]
    have h1 : ∀ x : LocalInvolutionMatrixUnits n v, ∀ a b, ‖(Φu hv x).val.m a b‖ = ‖x.val.m a b‖ := fun x a b => norm_ev hv _
    have h2 : ∀ a b, ‖((Φu hv g).val.m - 1) a b‖ = ‖(g.val.m - 1) a b‖ := fun a b => by
      have : (Φu hv g).val.m - 1 = (Φm hv (g.val - 1)).m := by
        rw [map_sub, map_one]; rfl
      rw [this, Φm_apply]; exact norm_ev hv _
    simp only [h1, h2, and_assoc]
  refine le_antisymm (Subgroup.closure_le _ |>.2 fun g hg => Subgroup.subset_closure ((hS g).1 hg)) ?_
  intro g hg
  have : ∀ y ∈ NormCongruenceLevel (s0 n) e (ϖw v), (Φu hv).symm y ∈ EntrywiseCongruenceSubgroup n v e := fun y hy => by
    induction hy using Subgroup.closure_induction with
    | mem x hx => exact Subgroup.subset_closure ((hS _).2 (by simpa using hx))
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx => rw [map_inv]; exact Subgroup.inv_mem _ hx
  simpa using this _ hg

theorem ev_cont (hv : ¬ Split v) : Continuous (ev hv) := continuous_apply _

theorem Φu_cont (hv : ¬ Split v) : Continuous (Φu (n := n) hv) := by
  have h0 : Continuous fun x : LocalInvolutionMatrixUnits n v => x.val.m := Units.continuous_val
  have h1 : Continuous fun x : LocalInvolutionMatrixUnits n v => (x⁻¹).val.m := Units.continuous_coe_inv
  refine Units.continuous_iff.2 ⟨h0.matrix_map (ev_cont hv), (h1.matrix_map (ev_cont hv)).congr fun x => ?_⟩
  rw [← map_inv]; rfl

theorem Φu_symm_cont (hv : ¬ Split v) : Continuous (Φu (n := n) hv).symm := by
  have h0 : Continuous fun x : (PermutedInvolutionMatrix (s0 n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1))ˣ => x.val.m := Units.continuous_val
  have h1 : Continuous fun x : (PermutedInvolutionMatrix (s0 n) (DefiniteUnitaryGroup.Ew E (UnitaryLift.chosenPlaceAbove₂ v).1))ˣ => (x⁻¹).val.m := Units.continuous_coe_inv
  refine Units.continuous_iff.2 ⟨h0.matrix_map (UnitaryLift.continuous_nonsplitEquiv_symm hv _),
    (h1.matrix_map (UnitaryLift.continuous_nonsplitEquiv_symm hv _)).congr fun x => ?_⟩
  rw [← map_inv]; rfl

instance continuousMul_involutionMatrix {ι : Type} [Fintype ι] [DecidableEq ι] {s : IndexInvolution ι} {k : Type} [NormedField k] :
    ContinuousMul (PermutedInvolutionMatrix s k) := inferInstanceAs (ContinuousMul (Matrix ι ι k))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι) {k : Type} [NormedField k] [IsUltrametricDist k]
  [StarRing k]

theorem isOpen_normCongruenceLevel (e : ι → ι → ℕ) {ϖ : k} (hϖ : ϖ ≠ 0) : IsOpen (NormCongruenceLevel s e ϖ : Set (PermutedInvolutionMatrix s k)ˣ) := by
  have o : ∀ f : (PermutedInvolutionMatrix s k)ˣ → k, Continuous f → ∀ r : ℝ, r ≠ 0 → IsOpen {g | ‖f g‖ ≤ r} := fun f hf r hr => by
    convert (IsUltrametricDist.isOpen_closedBall (0 : k) hr).preimage hf using 1
    ext g; simp
  have h0 : Continuous fun g : (PermutedInvolutionMatrix s k)ˣ => g.val.m := Units.continuous_val
  have h1 : Continuous fun g : (PermutedInvolutionMatrix s k)ˣ => (g⁻¹).val.m := Units.continuous_coe_inv
  have hc : ∀ a b, Continuous fun g : (PermutedInvolutionMatrix s k)ˣ => g.val.m a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp h0)
  have hc' : ∀ a b, Continuous fun g : (PermutedInvolutionMatrix s k)ˣ => (g⁻¹).val.m a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp h1)
  have hc'' : ∀ a b, Continuous fun g : (PermutedInvolutionMatrix s k)ˣ => (g.val.m - 1) a b := fun a b =>
    (hc a b).sub continuous_const
  have hS : IsOpen {g : (PermutedInvolutionMatrix s k)ˣ | (∀ a b, ‖g.val.m a b‖ ≤ 1) ∧ (∀ a b, ‖(g⁻¹).val.m a b‖ ≤ 1) ∧
      ∀ a b, ‖(g.val.m - 1) a b‖ ≤ ‖ϖ‖ ^ e a b} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => o _ (hc a b) 1 one_ne_zero).inter
      ((isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => o _ (hc' a b) 1 one_ne_zero).inter
      (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
        o _ (hc'' a b) (‖ϖ‖ ^ e a b) (pow_ne_zero _ (norm_ne_zero_iff.2 hϖ))))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_nhds_iff.2 ⟨_, Subgroup.subset_closure, hS, ?_⟩)
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · show ‖(1 : Matrix ι ι k) a b‖ ≤ 1
    rw [one_apply]; split_ifs <;> simp
  · show ‖(1 : Matrix ι ι k) a b‖ ≤ 1
    rw [one_apply]; split_ifs <;> simp
  · show ‖((1 : Matrix ι ι k) - 1) a b‖ ≤ _
    simp
end

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped NumberField Matrix Topology
open NumberField Matrix
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι) {w : AdelicSymplecticBasics.Pl E}

def θu (k : Type) [Field k] : (PermutedInvolutionMatrix s k)ˣ ≃* GL ι k := Units.mapEquiv (permutedInvolutionMatrixAlgEquiv s (k := k)).toRingEquiv.toMulEquiv

theorem θu_symm_cont : Continuous (θu s (AdelicSymplecticBasics.Fv E w)).symm := by
  have h0 : Continuous fun x : GL ι (AdelicSymplecticBasics.Fv E w) => x.val := Units.continuous_val
  have h1 : Continuous fun x : GL ι (AdelicSymplecticBasics.Fv E w) => (x⁻¹).val := Units.continuous_coe_inv
  exact Units.continuous_iff.2 ⟨h0, h1⟩

theorem isCompact_JL [StarRing (AdelicSymplecticBasics.Fv E w)] (e : ι → ι → ℕ) {ϖ : AdelicSymplecticBasics.Fv E w} (hϖ : ϖ ≠ 0) :
    IsCompact (NormCongruenceLevel s e ϖ : Set (PermutedInvolutionMatrix s (AdelicSymplecticBasics.Fv E w))ˣ) := by
  have hK : IsCompact ((θu s _).symm '' (SymplecticTransfer.IntegralGLSubgroup w ι : Set (GL ι (AdelicSymplecticBasics.Fv E w)))) :=
    SymplecticTransfer.integralGLSubgroup_compact.image (θu_symm_cont s)
  refine hK.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_normCongruenceLevel s e hϖ)) fun g hg => ?_
  refine ⟨θu s _ g, ?_, by simp⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨hx.1, hx.2.1⟩
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem hx
end

variable {n : ℕ} {v : V E}

theorem isOpen_JK_of_not_split (hv : ¬ Split v) (e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ) : IsOpen (EntrywiseCongruenceSubgroup n v e : Set (LocalInvolutionMatrixUnits n v)) := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  rw [JK_eq_comap_JL_of_not_split hv e]
  exact (isOpen_normCongruenceLevel (s0 n) e (SymplecticTransfer.unif (UnitaryLift.chosenPlaceAbove₂ v).1).ne_zero).preimage (Φu_cont hv)

theorem isCompact_JK_of_not_split (hv : ¬ Split v) (e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ) : IsCompact (EntrywiseCongruenceSubgroup n v e : Set (LocalInvolutionMatrixUnits n v)) := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) (hw0 hv)
  rw [JK_eq_comap_JL_of_not_split hv e]
  convert (isCompact_JL (s0 n) e (SymplecticTransfer.unif (UnitaryLift.chosenPlaceAbove₂ v).1).ne_zero).image (Φu_symm_cont hv) using 1
  ext g; simp only [Subgroup.coe_comap, Set.mem_preimage, Set.mem_image, SetLike.mem_coe, MulEquiv.coe_toMonoidHom]
  exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped NumberField WithZeroTopology Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι)

theorem cj_star_eq_conjTranspose {k : Type} [Field k] [StarRing k] {y : (Matrix ι ι k)ˣ} (hy : y.1ᴴ * InvolutionPermutationMatrix s k * y = 1) (x : PermutedInvolutionMatrix s k) :
    cj y (permutedInvolutionMatrixAlgEquiv s (star x)) = (cj y (permutedInvolutionMatrixAlgEquiv s x))ᴴ := by
  have a : (y⁻¹).1 * InvolutionPermutationMatrix s k = y.1ᴴ := by
    calc _ = (y.1ᴴ * InvolutionPermutationMatrix s k * y) * (y⁻¹).1 * InvolutionPermutationMatrix s k := by rw [hy, one_mul]
      _ = y.1ᴴ * (InvolutionPermutationMatrix s k * InvolutionPermutationMatrix s k) := by simp [Matrix.mul_assoc, -coe_units_inv]
      _ = _ := by rw [involutionPermutationMatrix_mul_self, Matrix.mul_one]
  have b : InvolutionPermutationMatrix s k * y = (y⁻¹).1ᴴ := by
    calc _ = ((y * y⁻¹).1)ᴴ * (InvolutionPermutationMatrix s k * y) := by simp
      _ = (y⁻¹).1ᴴ * (y.1ᴴ * InvolutionPermutationMatrix s k * y) := by
        rw [Units.val_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hy, Matrix.mul_one]
  rw [conjByUnit_apply, conjByUnit_apply]
  show (y⁻¹).1 * (InvolutionPermutationMatrix s k * x.mᴴ * InvolutionPermutationMatrix s k) * y = _
  rw [conjTranspose_mul, conjTranspose_mul, ← b, ← a]
  simp only [Matrix.mul_assoc]; rfl

theorem intM_involutionPermutationMatrix {k : Type} [Field k] [Valued k ℤᵐ⁰] : IsIntegralMatrix₆ Valued.v (InvolutionPermutationMatrix s k) := fun i j => by
  simp only [InvolutionPermutationMatrix, of_apply]; split_ifs <;> simp

theorem alg_mul_m {k : Type} [Field k] (c : k) (y : PermutedInvolutionMatrix s k) (a b : ι) :
    (algebraMap k (PermutedInvolutionMatrix s k) c * y).m a b = c * y.m a b := by
  rw [← Algebra.smul_def]; rfl

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E}

theorem nv_le {x y : Ew E w} : ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp only [hy, norm_zero, map_zero]
    exact ⟨fun h => absurd (norm_le_zero_iff.1 h) hx, fun h => absurd (le_zero_iff.1 h) (by simpa using hx)⟩
  have ex : ∀ z : Ew E w, z ≠ 0 → ‖z‖ = SymplecticTransfer.qv w ^ log (Valued.v z) := fun z hz =>
    SymplecticTransfer.norm_of_val w (exp_log (by simpa using hz)).symm
  rw [ex x hx, ex y hy, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w), ← exp_le_exp,
    exp_log (by simpa using hx), exp_log (by simpa using hy)]

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open scoped NumberField WithZeroTopology Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : IndexInvolution ι)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E}

instance finiteDimensional_involutionMatrix {k : Type} [Field k] : FiniteDimensional k (PermutedInvolutionMatrix s k) := inferInstanceAs (Module.Finite k (Matrix ι ι k))

theorem memJ_iff [StarRing (Ew E w)] {ϖ p : Ew E w} (hϖ : ‖ϖ‖ = (SymplecticTransfer.qv w)⁻¹) (hp : Valued.v p = exp (-1 : ℤ))
    (j : ℕ) (x : (PermutedInvolutionMatrix s (Ew E w))ˣ) : x ∈ NormCongruenceLevel s (fun _ _ => j) ϖ ↔
      x.val ∈ Om s ∧ (x⁻¹).val ∈ Om s ∧ ∃ y ∈ Om s, x.val - 1 = algebraMap _ (PermutedInvolutionMatrix s _) (p ^ j) * y := by
  have hn : ‖ϖ‖ ^ j = ‖p ^ j‖ := by rw [norm_pow, hϖ, SymplecticTransfer.norm_of_val w hp, _root_.zpow_neg_one]
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (by rintro rfl; rw [map_zero] at hp; exact exp_ne_zero hp.symm)
  have i1 : ∀ z : Ew E w, ‖z‖ ≤ 1 ↔ Valued.v z ≤ 1 := fun z => by simpa using (nv_le (x := z) (y := 1))
  rw [mem_normCongruenceLevel_const_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a b => (i1 _).1 (h1 a b), fun a b => (i1 _).1 (h2 a b),
      algebraMap _ _ (p ^ j)⁻¹ * (x.val - 1), fun a b => ?_, ?_⟩
    · show Valued.v ((algebraMap _ (PermutedInvolutionMatrix s _) (p ^ j)⁻¹ * (x.val - 1)).m a b) ≤ 1
      rw [alg_mul_m, map_mul]
      have h := (nv_le).1 ((h3 a b).trans_eq hn)
      calc _ ≤ Valued.v (p ^ j)⁻¹ * Valued.v (p ^ j) := mul_le_mul' le_rfl h
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hp0, map_one]
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hp0, map_one, one_mul]
  · rintro ⟨h1, h2, y, hy, e⟩
    refine ⟨fun a b => (i1 _).2 (h1 a b), fun a b => (i1 _).2 (h2 a b), fun a b => ?_⟩
    have : (x.val.m - 1) a b = p ^ j * y.m a b := by rw [← alg_mul_m, ← e]; rfl
    rw [this, norm_mul, ← hn]; exact mul_le_of_le_one_right (by positivity) ((i1 _).2 (hy a b))

theorem t1W (hw : conjPlace E w = w) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1) {ϖ : Ew E w}
    (hϖ : ‖ϖ‖ = (SymplecticTransfer.qv w)⁻¹) (j : ℕ) : letI := placeCompletionStarRing (UnitaryLift.cA E) hw; T1 s (Ew E w) ϖ j := by
  letI := placeCompletionStarRing (UnitaryLift.cA E) hw
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj (UnitaryLift.cA E) hw
  have hf : Finite (IsLocalRing.ResidueField (Valued.v : Valuation (Ew E w) _).valuationSubring) :=
    Nat.finite_of_card_ne_zero ((card_res w).trans_ne (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))
  obtain ⟨b₀, hb₀⟩ := hu
  set b := algebraMap E (Ew E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (cw (UnitaryLift.cA E) hw _ - _) = 1
    rw [cw_algebraMap_eq_algebraMap_star, ← map_sub, v_alg, hb₀]
  obtain ⟨p, hps, hp⟩ := LandherrOddDegree.fixed_unif hv (w.valuedAdicCompletion_surjective E) hb hb'
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hcs : Continuous (star : Ew E w → Ew E w) := continuous_localConj (UnitaryLift.cA E) hw
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) hcs hb hb'
  have hδ : star b - b ≠ 0 := by rintro h; simp [h] at hb'
  have hδs : star (star b - b) = -(star b - b) := by simp
  have hst : ∀ x : Ew E w, ‖star x‖ = ‖x‖ := fun x => le_antisymm (nv_le.2 (hv x).le) (nv_le.2 (hv x).ge)
  have hc0 : p ^ j ≠ 0 := pow_ne_zero _ (by rintro rfl; rw [map_zero] at hp; exact exp_ne_zero hp.symm)
  have e1 : exp (-1 : ℤ) < (1 : ℤᵐ⁰) := by rw [← exp_zero, exp_lt_exp]; norm_num
  have hcv : Valued.v (p ^ j) ≤ 1 := by
    rw [map_pow, hp]; exact pow_le_one₀ zero_le e1.le
  have hc0s : star (p ^ j) = p ^ j := by rw [star_pow, hps]
  have hJ := memJ_iff s hϖ hp j
  have hJs : ∀ g ∈ NormCongruenceLevel s (fun _ _ => j) ϖ, star g ∈ NormCongruenceLevel s (fun _ _ => j) ϖ := fun g h => star_mem_normCongruenceLevel_const hst h
  obtain ⟨y₀, y1, y2, y3⟩ := herm_int hv hβ hβ' hN (h := InvolutionPermutationMatrix s (Ew E w)) (g := InvolutionPermutationMatrix s _) (involutionPermutationMatrix_conjTranspose s) (intM_involutionPermutationMatrix s)
    (intM_involutionPermutationMatrix s) (involutionPermutationMatrix_mul_self s)
  let ψ := (permutedInvolutionMatrixAlgEquiv s).trans (cj y₀)
  have hψ : Std ψ := fun x => cj_star_eq_conjTranspose s y3 x
  have hO : ∀ x, x ∈ Om s ↔ IsIntegralMatrix₆ Valued.v (ψ x) := fun x => (isIntegralMatrix_conjByUnit_iff y1 y2 _).symm
  have hH : ∀ h ∈ NormCongruenceLevel s (fun _ _ => j) ϖ, star h = h → ∃ g ∈ NormCongruenceLevel s (fun _ _ => j) ϖ, h = star g * g :=
    fun h hh hs => by
    obtain ⟨g, hg, e⟩ := loc_herm' ψ (Om s) hO (p ^ j) _ hJ hψ hv hβ hβ' hN (int_cpt w) hcs hc0 hcv hc0s hh
      (by rw [← Units.coe_star, hs])
    exact ⟨g, hg, Units.ext (by rw [Units.val_mul, Units.coe_star]; exact e)⟩
  intro γ _ _
  obtain ⟨t, ht⟩ := fallback hδ hδs (γ : PermutedInvolutionMatrix s (Ew E w))
  obtain ⟨r, hr, hr0⟩ := ex_red' s (k := Ew E w)
  have hC : algebraMap _ (PermutedInvolutionMatrix s (Ew E w)) (p ^ j) ∈ Om s := UnitaryTraceComparison.Loc.alg_mem ψ _ hO hcv
  have hM : algebraMap _ (PermutedInvolutionMatrix s (Ew E w)) (p ^ j)⁻¹ ∈ Om s ∨ r ⟨_, hC⟩ = 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · left; simpa using (Om s).one_mem
    · right; refine hr0 _ hC ?_
      rw [map_pow, hp]; exact pow_lt_one₀ zero_le e1 hj.ne'
  obtain ⟨d, hd1, hd2, hd3⟩ := loc_lp' (Om s) (p ^ j) hc0 _ hJ r hC hM (UnitaryTraceComparison.Loc.alg_mem ψ _ hO hb)
    (UnitaryTraceComparison.Loc.alg_mem ψ _ hO ((hv b).trans_le hb)) (UnitaryTraceComparison.Loc.alg_mem ψ _ hO (a := (star b - b)⁻¹) (by simp [hb']))
    (inv_mul_cancel₀ hδ) (UnitaryTraceComparison.Loc.alg_mem ψ _ hO hβ') hβ γ ht.unit
    (add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.self_mem_adjoin_singleton _ _))
      (Subalgebra.algebraMap_mem _ _)) (UnitaryTraceComparison.Loc.Q_lin _ _)
  refine ⟨d, t1_of _ hJs hH (Units.ext (by rw [Units.val_mul, Units.val_mul]; exact (Algebra.commute_of_mem_adjoin_singleton_of_commute hd1 rfl).eq.symm))
    (fun h _ hg => Units.ext (by
      have := hd2 h.val (by rw [← Units.coe_star, ← Units.val_mul, ← Units.val_mul, hg])
      rwa [Units.val_mul, Units.val_mul, Units.coe_star])) hd3, fun _ hγ => ?_⟩
  simpa using hd3 1 (by simpa using hγ)

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
