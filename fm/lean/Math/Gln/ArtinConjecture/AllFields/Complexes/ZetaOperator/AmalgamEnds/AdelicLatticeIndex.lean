import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.WildLattice
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Edge
open Matrix Ch ArtinAllFields.Cx Lc AffTr
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈)
open Kron (IsTest)
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (S : Set (Pl K)) (A B : GA K n)

def latOf : AddSubgroup (Fin n → Af K) := .ofSub {w | ∀ j, idem Sᶜ * (A⁻¹.val *ᵥ w) j ∈ integralFiniteAdeles₈ K} ⟨0, by simp⟩ fun x a y b j => by
  simpa only [← sub_eq_add_neg, mulVec_sub, Pi.sub_apply, mul_sub] using sub_mem (a j) (b j)

variable {S A B}

theorem mem_latOf {w} : w ∈ latOf S A ↔ ∀ j, idem Sᶜ * (A⁻¹.val *ᵥ w) j ∈ integralFiniteAdeles₈ K := .rfl

theorem idem_mem_latOf {w} : idem Sᶜ • w ∈ latOf S A ↔ w ∈ latOf S A := by
  simp only [mem_latOf, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, idem_sq]

theorem isOpen_latOf : IsOpen (latOf S A : Set (Fin n → Af K)) := by
  show IsOpen {w | ∀ j, idem Sᶜ * (A⁻¹.val *ᵥ w) j ∈ integralFiniteAdeles₈ K}
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage (by fun_prop)

variable (S A) in
theorem bounded_latOf : ∃ C, IsCompact C ∧ ∀ w ∈ latOf S A, idem Sᶜ • w ∈ C :=
  ⟨_, (ArtinSoluble.Z.K.Ad.isCompact_pi (n := Fin n) (k := K)).image (f := (A.val *ᵥ ·)) (by fun_prop), fun w h =>
    ⟨idem Sᶜ • A⁻¹.val *ᵥ w, h, by simp only [mulVec_smul, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩⟩

theorem latOf_le (h : ∀ i j, idem Sᶜ * (B⁻¹ * A).val i j ∈ integralFiniteAdeles₈ K) : latOf S A ≤ latOf S B := fun w m i => by
  rw [← mul_inv_cancel_right B⁻¹ A, Units.val_mul, ← mulVec_mulVec, mulVec, dotProduct, Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  have := mul_mem (h i j) (m j)
  rwa [mul_mul_mul_comm, idem_sq] at this

theorem index_latOf (R : Type) [CommRing R] [Algebra ℤ_[p] R] (lev : IsLev p S) (le : latOf S A ≤ latOf S B)
    (tc : NumberField.IsTotallyComplex K := by totally_complex) :
    ((latOf S A).relIndex (latOf S B) : R) = eps p .univ R (part Sᶜ (B.det / A.det)) := by
  suffices k : ((latOf S A).relIndex (latOf S B) : ℤ_[p]) = eps p .univ ℤ_[p] (part Sᶜ (B.det / A.det)) by
    rw [← map_natCast (algebraMap ℤ_[p] R), k]; rfl
  let Q := LinearMap.eqLocus (idem Sᶜ • LinearMap.id : (Fin n → Af K) →ₗ[Af K] _) LinearMap.id
  have fx (x : Q) : idem Sᶜ • x.1 = x := x.2
  have me (x) : idem Sᶜ • x ∈ Q := by simp [Q, smul_smul, idem_sq]
  obtain ⟨e, ad, -, ori⟩ := exists_adic (p := p) (g := 0) (fun _ => Sᶜ) Q (fun _ => funext_iff) <| .symm <| Finset.sum_eq_zero fun _ _ =>
    finsum_mem_of_eqOn_zero fun v m => by simp [locDeg, valuation_tame fun k => m (lev.wild k)]
  have := ad.group
  let f (M : GA K n) (x : Q) : Q := ⟨M.val *ᵥ x, by rw [← fx x, mulVec_smul]; exact me _⟩
  have co (M) : Continuous (f M) := by fun_prop
  let h : Q ≃+ Q := ⟨⟨f (B / A), f (B / A)⁻¹, fun x => by simp only [f, mulVec_mulVec, Units.inv_mul, one_mulVec],
    fun x => by simp only [f, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩, fun x y => Subtype.ext (mulVec_add (B / A).val x.1 y.1)⟩
  have pa (x) : (part Sᶜ (B / A)).val *ᵥ x = x + idem Sᶜ • ((B / A).val *ᵥ x - x) := by
    simp only [val_part', add_mulVec, smul_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨M, L, -, t, eq⟩ := ori (part Sᶜ (B / A)) h (fun x => by rw [pa, add_sub_cancel_left]; exact me _) fun x => by
    rw [pa, smul_sub, ← mulVec_smul, fx, add_sub_cancel]; rfl
  have tm {L : AddSubgroup Q} (t : IsTest .univ (L : Set Q)) : IsTest .univ (L.map (h : Q →+ Q) : Set Q) :=
    t.image ⟨h.toEquiv, co _, co _⟩ (Set.mapsTo_univ _ _)
  let l (A : GA K n) : AddSubgroup Q := (latOf S A).comap Q.subtype.toAddMonoidHom
  have ta : IsTest .univ (l A : Set Q) := by
    have o : IsOpen (l A : Set Q) := isOpen_latOf.preimage continuous_subtype_val
    have c : IsClosed (Q : Set (Fin n → Af K)) := isClosed_eq (continuous_const_smul (idem Sᶜ)) continuous_id
    obtain ⟨C, k, m⟩ := bounded_latOf S A
    exact ⟨(c.isClosedEmbedding_subtypeVal.isCompact_preimage k).of_isClosed_subset ((l A).isClosed_of_isOpen o) fun x hx =>
      show x.1 ∈ C from fx x ▸ m _ hx, o, Set.subset_univ _⟩
  have ab : (l A).map (h : Q →+ Q) = l B := by
    ext x
    refine (AddSubgroup.mem_map_equiv (f := h) (K := l A) (x := x)).trans (show (B / A)⁻¹.val *ᵥ x ∈ latOf S A ↔ x.1 ∈ latOf S B from ?_)
    rw [mem_latOf, mulVec_mulVec, ← Units.val_mul, inv_div, div_eq_mul_inv, inv_mul_cancel_left]; rfl
  have ix : (latOf S A).relIndex (latOf S B) = (l A).relIndex (l B) := by
    let r : (Fin n → Af K) →+ Q := .mk' (fun x => ⟨_, me x⟩) fun _ _ => Subtype.ext (smul_add _ _ _)
    have k (A) : latOf S A = (l A).comap r := AddSubgroup.ext fun _ => idem_mem_latOf.symm
    rw [k A, k B, AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective (f := r) fun x => ⟨x, Subtype.ext (fx x)⟩]
  have ra : ratio p (l A) (l B) = ratio p L (L.map (h : Q →+ Q)) := by
    have : ratio p (L.map (h : Q →+ Q)) ((l A).map (h : Q →+ Q)) = ratio p L (l A) := by
      simp only [ratio, AddSubgroup.relIndex_map_map_of_injective (f := (h : Q →+ Q)) _ _ h.injective]
    rw [← ab, ← ratio_mul ta (tm t) (tm ta), this, mul_comm, ratio_mul t ta (tm t)]
  rw [det_isEmpty, mul_one, det_part, MonoidHom.map_div _ B A, map_inv] at eq
  generalize eps p .univ ℤ_[p] (part Sᶜ (B.det / A.det)) = u at eq ⊢
  rw [ratio, ratio, AddSubgroup.relIndex_eq_one.2 (show l A ≤ l B from AddSubgroup.comap_mono le), ← eq, ← ix,
    div_mul_cancel_right₀ (Nat.cast_ne_zero.2 (relIndex_ne t.2 (tm t).1)), Nat.cast_one, div_one] at ra
  refine PadicInt.ext ?_
  rw [PadicInt.coe_natCast, ra]
  exact inv_eq_of_mul_eq_one_right (by rw [← PadicInt.coe_mul, Units.inv_mul]; rfl)

theorem finite_latOf (lev : IsLev p S) (le : latOf S A ≤ latOf S B) (tc : NumberField.IsTotallyComplex K := by totally_complex) :
    Finite (latOf S B ⧸ (latOf S A).addSubgroupOf (latOf S B)) :=
  Nat.finite_of_card_ne_zero (Nat.cast_ne_zero.1 ((index_latOf ℤ_[p] lev le).trans_ne (Units.ne_zero _)))

end ArtinAllFields.Zeta.Edge
