import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
namespace ArtinSoluble.MatRep.Spread
open Matrix Lines
variable {p : ℕ} [Fact p.Prime] {ι ν A R k : Type} [Fintype ν] [DecidableEq ν]
  [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Field k] [Algebra A k] [Algebra R k] [IsScalarTower A R k]
  {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {S : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → R}

theorem exists_minor {J : Type} (v : Matrix J ν k) (h : ∀ x, v *ᵥ x = 0 → x = 0) :
    ∃ e : ν → J, (v.submatrix e id).det ≠ 0 := by
  have hs : ⊤ ≤ Submodule.span k (Set.range v.row) := by
    by_contra hn
    obtain ⟨f, h0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_of_le_not_ge le_top hn)
    obtain ⟨x, rfl⟩ := (dotProductEquiv k ν).surjective f
    exact h0 (by rw [h x (funext fun j => (dotProduct_comm _ _).trans (hf (Submodule.subset_span ⟨j, rfl⟩))), map_zero])
  let b := Module.Basis.ofSpan hs
  let σ := (Pi.basisFun k ν).indexEquiv b
  choose e he using fun i => Module.Basis.ofSpan_subset hs ⟨σ i, rfl⟩
  refine ⟨e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
  rw [show (v.submatrix e id).row = b ∘ σ from funext he]
  exact b.linearIndependent.comp _ σ.injective

theorem spread (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hρ : ρ.IsRep A S)
    (hℓ : ∀ i, ℓ i ᵥ* ρ (inK K (Q i).φ) = ℓ i) (h0 : ∀ x, (∀ g, ρ.base k g *ᵥ x = x) → x = 0)
    (hk : (ρ.base k).Detects A S Q fun i => algebraMap R k ∘ ℓ i) :
    ∃ r : R, algebraMap R k r ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'],
      IsUnit (algebraMap R R' r) → (ρ.base R').Detects A S Q fun i => algebraMap R R' ∘ ℓ i := by
  obtain ⟨m, n, D, u, -, P, -⟩ := hρ.exists_presents_Z1 hK hS
  let B : Matrix (K.toSubgroup × ν) ν R := .of fun t => (ρ t.1 - 1) t.2
  have hB : ∀ (R' : Type) [CommRing R'] [Algebra R R'] x t,
      (B.map (algebraMap R R') *ᵥ x) t = (ρ.base R' t.1 *ᵥ x - x) t.2 := fun R' _ _ x t => by
    simp [B, mulVec, dotProduct, sub_mul, Matrix.one_apply]
  obtain ⟨e, he⟩ := exists_minor (B.map (algebraMap R k)) fun x hx =>
    h0 x fun g => sub_eq_zero.1 (funext fun i => (hB k x (g, i)).symm.trans (congrFun hx _))
  let C : Matrix (Fin m ⊕ ι ⊕ ν) (Fin n) R :=
    fromRows D (fromRows (.of fun i => ℓ i ᵥ* u (inK K (Q i).φ)) (.of fun j => u (e j).1 (e j).2))
  have hC : ∀ (R' : Type) [CommRing R'] [Algebra R R'] x i, (C.map (algebraMap R R') *ᵥ x) (.inr (.inl i)) =
      (algebraMap R R' ∘ ℓ i) ⬝ᵥ (u (inK K (Q i).φ)).map (algebraMap R R') *ᵥ x := fun R' _ _ x i => by
    rw [dotProduct_mulVec]
    exact congrArg (· ⬝ᵥ x) (funext fun j => RingHom.map_vecMul (algebraMap R R') (u (inK K.toSubgroup (Q i).φ)) (ℓ i) j)
  obtain ⟨f, hf⟩ := exists_minor (C.map (algebraMap R k)) fun x hx => by
    have Pk := P.base_cocycle k k
    have hD : mvec (D.map (algebraMap R k)) x = 0 := funext fun i => congrFun hx (.inl i)
    obtain ⟨v, hv⟩ := hk _ (Pk.mapsTo hD) fun i => (hC k x i).symm.trans (congrFun hx _)
    obtain rfl : v = 0 := eq_zero_of_mulVec_eq_zero he (funext fun j =>
      (hB k v (e j)).trans ((congrFun (hv _) _).symm.trans (congrFun hx (.inr (.inr j)))))
    exact Pk.injOn hD (by simp) (funext fun g => by simpa using hv g)
  refine ⟨(B.submatrix e id).det * (C.submatrix f id).det, ?_, fun R' _ _ _ _ hu h hh hf0 => ?_⟩
  · rw [map_mul, RingHom.map_det, RingHom.map_det]; exact mul_ne_zero he hf
  simp only [map_mul, IsUnit.mul_iff, RingHom.map_det, ← isUnit_iff_isUnit_det] at hu
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.2 hu.1 fun j => h (e j).1 (e j).2
  obtain ⟨x, hD, hx⟩ := (P.base_cocycle R' R').surjOn (Submodule.sub_mem _ hh ((hρ.base R').cobd v))
  have hx : ∀ g, (u g).map (algebraMap R R') *ᵥ x = h g - (ρ.base R' g *ᵥ v - v) := congrFun hx
  have : ∀ t, (C.map (algebraMap R R') *ᵥ x) t = 0 := by
    rintro (i | i | j)
    · exact congrFun hD i
    · rw [hC, hx, dotProduct_sub, hf0 i, dotProduct_sub, dotProduct_mulVec,
        show (algebraMap R R' ∘ ℓ i) ᵥ* ρ.base R' (inK K (Q i).φ) = algebraMap R R' ∘ ℓ i from
          funext fun j => by rw [MatRep.map_apply, ← RingHom.map_vecMul, hℓ]; rfl]
      simp
    · exact (congrFun (hx (e j).1) (e j).2).trans (sub_eq_zero.2 ((congrFun hv j).symm.trans (hB R' v (e j))))
  obtain rfl : x = 0 := mulVec_injective_of_isUnit hu.2 (by rw [mulVec_zero]; exact funext fun t => this (f t))
  exact ⟨v, fun g => sub_eq_zero.1 ((hx g).symm.trans (mulVec_zero _))⟩

end ArtinSoluble.MatRep.Spread
