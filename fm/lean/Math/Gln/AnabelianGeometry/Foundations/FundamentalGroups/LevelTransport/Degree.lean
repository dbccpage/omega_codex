import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Uniqueness

noncomputable section

namespace PadicSections
namespace G
namespace ConstantDegreeTransfer

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] {M : IntermediateField E (HE.Cl E)}
  {K' : Type} [Field K'] {φ : HE.Cl K' ≃+* HE.Cl E} {Φ : HE.GK K' ≃* M.fixingSubgroup}

omit [Fact p.Prime] in
theorem kSet_iff (c : HE.Cl K') : c ∈ HE.kSet (K := K') p ↔ φ c ∈ HE.kSet (K := E) p := by
  constructor
  · rintro ⟨n, hn, h⟩; exact ⟨n, hn, by rw [← map_pow, h]⟩
  · rintro ⟨n, hn, h⟩; exact ⟨n, hn, φ.injective (by rw [map_pow, h])⟩

theorem degIs_iff (hcomp : ∀ (σ : HE.GK K') (x : HE.Cl K'), φ (σ x) = (Φ σ : HE.GK E) (φ x))
    (g : HE.GK K') (e : ProfiniteInteger) : ActsOnConstantsWithDegree p g e ↔ HE.CDegIs p (Φ g : HE.GK E) e := by
  constructor
  · intro h n c hc hcn
    have hc' : φ.symm c ∈ HE.kSet (K := K') p := (kSet_iff (φ := φ) _).2 (by simpa using hc)
    have hcn' : (φ.symm c) ^ (p ^ (n : ℕ)) = φ.symm c := by rw [← map_pow, hcn]
    have := h n _ hc' hcn'
    have h2 := hcomp g (φ.symm c)
    rw [this, map_pow, RingEquiv.apply_symm_apply] at h2
    exact h2.symm
  · intro h n c hc hcn
    apply φ.injective
    rw [hcomp, map_pow]
    exact h n (φ c) ((kSet_iff (φ := φ) c).1 hc) (by rw [← map_pow, hcn])

theorem triv_iff (hcomp : ∀ (σ : HE.GK K') (x : HE.Cl K'), φ (σ x) = (Φ σ : HE.GK E) (φ x))
    (g : HE.GK K') : (∀ c ∈ HE.kSet (K := K') p, g c = c) ↔
      ∀ c ∈ HE.kSet (K := E) p, (Φ g : HE.GK E) c = c := by
  constructor
  · intro h c hc
    have hc' : φ.symm c ∈ HE.kSet (K := K') p := (kSet_iff (φ := φ) _).2 (by simpa using hc)
    have h2 := hcomp g (φ.symm c)
    rw [h _ hc', RingEquiv.apply_symm_apply] at h2
    exact h2.symm
  · intro h c hc
    apply φ.injective
    rw [hcomp]; exact h _ ((kSet_iff (φ := φ) c).1 hc)

theorem zero_val (n : ℕ+) : (ProfiniteInteger.zero.1 n).val = 0 := by
  simp [ProfiniteInteger.zero, ProfiniteInteger.ofNat]

theorem constDegree_zero_iff {F : Type} [Field F] [CharP F p] (x : HE.GK F) (a : ProfiniteInteger)
    (hx : HE.CDegIs p x a) : (∀ c ∈ HE.kSet (K := F) p, x c = c) ↔ a = ProfiniteInteger.zero := by
  constructor
  · intro h
    have h0 : HE.CDegIs p x ProfiniteInteger.zero := by
      intro n c hc _
      rw [zero_val, pow_zero, pow_one]; exact h c hc
    exact constantDegreeUnique_holds p F x a ProfiniteInteger.zero hx h0
  · rintro rfl c ⟨n, hn, hcn⟩
    have := hx (⟨n, hn⟩ : ℕ+) c ⟨n, hn, hcn⟩ hcn
    rw [this, zero_val (⟨n, hn⟩ : ℕ+), pow_zero, pow_one]

end ConstantDegreeTransfer

open ConstantDegreeTransfer in
theorem geometricKernelTransport_holds : GeometricKernelTransport := by
  intro p _ E _ _ M K' _ φ Φ hcomp MD th hd' hdd hz g
  rw [triv_iff hcomp g, constDegree_zero_iff _ _ (hdd (th (Φ g))), constDegree_zero_iff _ _ (hd' (Φ g))]
  exact (hz (Φ g)).symm

open ConstantDegreeTransfer in
theorem constantDegreeTransport_holds : ConstantDegreeTransport := by
  intro p _ E _ _ M K' _ φ Φ hcomp MD th a hd' hdd hm g e he
  have h1 : e = MD.deg (th (Φ g)) := constantDegreeUnique_holds p _ _ e _ he (hdd _)
  rw [degIs_iff hcomp, h1, ← hm]
  exact hd' (Φ g)

open ConstantDegreeTransfer in
theorem degreeCongruenceTransport_holds : DegreeCongruenceTransport := by
  intro p l _ E _ _ M K' _ φ Φ hcomp MD th ab hab hd' hdd h6 g e e' he he' b hb n hn
  have h1 : e = MD.deg (th (Φ g)) := constantDegreeUnique_holds p _ _ e _ he (hdd _)
  have h2 : e' = MD.deg' (Φ g) :=
    constantDegreeUnique_holds p _ _ e' _ ((degIs_iff hcomp g e').1 he') (hd' _)
  have h3 : n = ab b := PNat.coe_inj.1 (hn.trans (hab b hb).symm)
  rw [h1, h2, h3]
  exact h6 b (Φ g)

end G
end PadicSections
