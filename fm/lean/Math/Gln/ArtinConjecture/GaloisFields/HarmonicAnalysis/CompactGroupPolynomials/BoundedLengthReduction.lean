import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.ProductSpan
set_option autoImplicit false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Base} (W : TowerWithFamilies B)

def BoundedLengthMultiIndices (Vs : Finset B.V) (l : ℝ) (d : Vs → ℕ) (j : ∀ v : Vs, Fin (d v) → ℕ) : Finset (∀ v : Vs, Fin (d v)) :=
  Finset.univ.filter fun a => ((∏ v, B.q v.1 ^ j v (a v) : ℕ) : ℝ) ≤ l

lemma len_eq (μ : B.P →₀ ℕ) : len μ = ∏ p ∈ μ.support, nm p ^ μ p := rfl

lemma primePowerNorm_le_length (hq : ∀ v, 2 ≤ B.q v) (μ : B.P →₀ ℕ) (p : B.P) (hp : p ∈ μ.support) : nm p ≤ len μ := by
  have h1 : ∀ p, 1 ≤ nm p := fun p => Nat.one_le_pow _ _ (by have := hq (pl p); omega)
  rw [len_eq]
  calc nm p ≤ nm p ^ μ p := Nat.le_self_pow (Finsupp.mem_support_iff.1 hp) _
    _ ≤ _ := Finset.single_le_prod' (fun p _ => Nat.one_le_pow _ _ (h1 p)) hp

lemma len_fiber (Vs : Finset B.V) (μ : B.P →₀ ℕ) (hs : ∀ p ∈ μ.support, pl p ∈ Vs) :
    len μ = ∏ v : Vs, B.q v.1 ^ (∑ p ∈ μ.support.filter (fun p => pl p = v.1), μ p * deg p) := by
  rw [len_eq, Finset.prod_coe_sort Vs (fun w => B.q w ^ (∑ p ∈ μ.support.filter (fun p => pl p = w), μ p * deg p))]
  rw [← Finset.prod_fiberwise_of_maps_to (g := pl) hs]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2.symm]
  simp only [nm, pl] at *
  rw [← pow_mul, mul_comm]

theorem exists_span_productBasis_of_boundedLength (i : W.Fam) (l : ℝ) (L : ℕ) (Vs : Finset B.V) (hq : ∀ v, 2 ≤ B.q v)
    (hVs : ∀ p : B.P, (nm p : ℝ) ≤ l → pl p ∈ Vs) (hL : l ≤ L)
    (d : Vs → ℕ) (e : ∀ v : Vs, Fin (d v) → grp W.n (B.split v.1) → ℂ) (j : ∀ v : Vs, Fin (d v) → ℕ)
    (hspan : ∀ v : Vs, ∀ k ≤ L, ArtinGalois.BalanceStatements.Deg W.n (B.split v.1) k = Submodule.span ℂ (e v '' {a | j v a ≤ k}))
    (f : W.K → ℂ) (hf : f ∈ W.LenK i l) :
    ∃ F ∈ Submodule.span ℂ (Set.range fun a : BoundedLengthMultiIndices Vs l d j => ProductBasisFunction e a.1), ∀ g, f g = F (fun v : Vs => g v.1) := by
  let R : ((∀ v : Vs, grp W.n (B.split v.1)) → ℂ) →ₗ[ℂ] (W.K → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun g : W.K => fun v : Vs => g v.1)
  suffices hsub : W.LenK i l ≤ (Submodule.span ℂ (Set.range fun a : BoundedLengthMultiIndices Vs l d j => ProductBasisFunction e a.1)).map R by
    obtain ⟨F, hF, rfl⟩ := hsub hf
    exact ⟨F, hF, fun g => rfl⟩
  unfold TowerWithFamilies.LenK
  rw [Submodule.span_le]
  rintro f ⟨μ, -, hlen, rfl⟩
  have hs : ∀ p ∈ μ.support, pl p ∈ Vs := fun p hp =>
    hVs p ((Nat.cast_le.2 (primePowerNorm_le_length hq μ p hp)).trans hlen)
  set k : Vs → ℕ := fun v => ∑ p ∈ μ.support.filter (fun p => pl p = v.1), μ p * deg p with hk
  have hlenk : len μ = ∏ v : Vs, B.q v.1 ^ k v := len_fiber Vs μ hs
  have hkL : ∀ v, k v ≤ L := fun v => by
    have h1 : B.q v.1 ^ k v ≤ len μ := by
      rw [hlenk]
      exact Finset.single_le_prod' (f := fun w : Vs => B.q w.1 ^ k w)
        (fun w _ => Nat.one_le_pow _ _ (Nat.lt_of_lt_of_le two_pos (hq w.1))) (Finset.mem_univ v)
    have h2 : k v ≤ B.q v.1 ^ k v :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (hq v.1) _)
    have h3 : (k v : ℝ) ≤ L := (Nat.cast_le.2 (h2.trans h1)).trans (hlen.trans hL)
    exact_mod_cast h3
  let H : ∀ v : Vs, grp W.n (B.split v.1) → ℂ := fun v z =>
    ∏ p ∈ μ.support.filter (fun p => pl p = v.1), (if h : pl p = v.1 then xl W i p (h ▸ z) else 1) ^ μ p
  have hH : ∀ v, H v ∈ Submodule.span ℂ (e v '' {a | j v a ≤ k v}) := fun v => by
    rw [← hspan v (k v) (hkL v), Deg_eq]
    have : H v = ∏ p ∈ μ.support.filter (fun p => pl p = v.1),
        (fun z : grp W.n (B.split v.1) => if h : pl p = v.1 then xl W i p (h ▸ z) else 1) ^ μ p := by
      funext z; simp [H, Finset.prod_apply]
    rw [this]
    refine prod_mem_polynomialSpace _ (fun p => μ p * deg p) _ fun p hp => ?_
    have hpv : pl p = v.1 := (Finset.mem_filter.1 hp).2
    have e1 : (fun z : grp W.n (B.split v.1) => if h : pl p = v.1 then xl W i p (h ▸ z) else 1) =
        fun z => xl W i p (hpv ▸ z) := by
      funext z; simp [hpv]
    rw [e1]
    exact pow_mem_polynomialSpace (cast_mem_polynomialSpace hpv (xl_mem_PS W i p)) (μ p)
  have hA : ∀ a : ∀ v : Vs, Fin (d v), (∀ v, a v ∈ {b | j v b ≤ k v}) → a ∈ BoundedLengthMultiIndices Vs l d j := fun a ha => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have : (∏ v, B.q v.1 ^ j v (a v)) ≤ len μ := by
      rw [hlenk]
      exact Finset.prod_le_prod' fun v _ => Nat.pow_le_pow_right (by have := hq v.1; omega) (ha v)
    exact (Nat.cast_le.2 this).trans hlen
  refine ⟨fun y => ∏ v, H v (y v), prod_span e _ H hH _ hA, ?_⟩
  funext g
  show ∏ v : Vs, H v (g v.1) = mono (fun p => W.x i p g) μ
  have e2 : ∀ v : Vs, H v (g v.1) = ∏ p ∈ μ.support.filter (fun p => pl p = v.1), W.x i p g ^ μ p := fun v => by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpv : pl p = v.1 := (Finset.mem_filter.1 hp).2
    rw [dif_pos hpv, cast_eval hpv g, ← coordinate_eq_localCoordinate]
  simp only [e2]
  rw [Finset.prod_coe_sort Vs (fun w => ∏ p ∈ μ.support.filter (fun p => pl p = w), W.x i p g ^ μ p),
    Finset.prod_fiberwise_of_maps_to (g := pl) hs]
  rfl

end ArtinGaloisProofs.CompactGroupHaarGrading
