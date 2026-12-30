import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.FaithfulOnResidues

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial GrdNineDGlue LayerReductionTrivialInertia

theorem grdOneT1Phi_fixes {p l n : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) {k₁ L A : Type}
    [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {S : Fin n → HPlace k₁ L} (hff : IsFunField k₁ L) (hAalg : Algebra.IsAlgebraic L A)
    {O : ValuationSubring k₁} (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (hW : TowerValuationLiesOver O W)
    (hffb : letI := (constantResidueToBaseResidue hW).toAlgebra
      IsFunField (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)))
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (hN : grdOneLayer N)
    (hv : ∀ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N → W.valuation (σ a - a) < 1) :
    ∀ x ∈ N, σ x = x := by
  classical
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  obtain ⟨hNfd, hNgal⟩ := hN
  have : Normal L N := IsGalois.to_normal
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hxN, hx⟩ := hcon
  let σN := σ.restrictNormal N
  have hσNx : σN ⟨x, hxN⟩ ≠ ⟨x, hxN⟩ := fun h => hx (by
    have := congrArg Subtype.val h
    rwa [AlgEquiv.restrictNormal_apply] at this)
  obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_tower k₁ L A l (Set.range S) {x}
  have hσm : (σN ^ (l ^ b)) ⟨x, hxN⟩ = ⟨x, hxN⟩ := by
    apply Subtype.ext
    have e : σN ^ (l ^ b) = AlgEquiv.restrictNormalHom N (σ ^ (l ^ b)) := by
      rw [map_pow]; rfl
    rw [e, AlgEquiv.restrictNormalHom_apply]
    exact hb _ x (Finset.mem_singleton_self x)
  have hpl' : ¬ p ∣ l ^ b := fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h))
  have hl0 : ((l ^ b : ℕ) : k₁) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k₁ p]; exact hpl'
  have : NeZero ((l ^ b : ℕ) : k₁) := ⟨hl0⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k₁ (l ^ b)
  have hζL : IsPrimitiveRoot (algebraMap k₁ L ζ₀) (l ^ b) :=
    hζ₀.map_of_injective (algebraMap k₁ L).injective
  have hmL : ((l ^ b : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k₁ L)]; exact (_root_.map_ne_zero _).2 hl0
  obtain ⟨ζ, y, hy0, hζ1, hζm, hσy⟩ :=
    grdOneK1Eig_holds L N (l ^ b) _ hζL hmL σN ⟨x, hxN⟩ hσm hσNx
  have hσy' : σ (y : twT k₁ L A l (Set.range S)) =
      algebraMap L (twT k₁ L A l (Set.range S)) ζ * y := by
    have := congrArg Subtype.val hσy
    rw [AlgEquiv.restrictNormal_apply] at this
    rw [this]; rfl
  have hy0' : (y : twT k₁ L A l (Set.range S)) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hζa : IsAlgebraic k₁ ζ :=
    ⟨X ^ (l ^ b) - C 1, X_pow_sub_C_ne_zero (pow_pos hl.pos b) 1, by simp [hζm]⟩
  obtain ⟨c, hc⟩ := hff.2.2 ζ hζa
  have hcm : c ^ (l ^ b) = 1 := (algebraMap k₁ L).injective (by rw [map_pow, hc, hζm, map_one])
  have hc1 : c ≠ 1 := fun h => hζ1 (by rw [← hc, h, map_one])
  have hroot := grdOneK1Root_holds k₁ p hp inferInstance O (l ^ b) c hcm hc1 hpl'
  letI : Algebra k₁ (twT k₁ L A l (Set.range S)) :=
    ((algebraMap L (twT k₁ L A l (Set.range S))).comp (algebraMap k₁ L)).toAlgebra
  have : IsScalarTower k₁ L (twT k₁ L A l (Set.range S)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hWc : W.comap (algebraMap k₁ (twT k₁ L A l (Set.range S))) = O := by
    ext c
    exact hW c
  have hmemW : ∀ c ∈ O, algebraMap k₁ (twT k₁ L A l (Set.range S)) c ∈ W := fun c hc => (hW c).2 hc
  obtain ⟨tb, htb, -⟩ := hffb.2.1
  obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective tb
  set z : twT k₁ L A l (Set.range S) := algebraMap L _ (t : L) with hzdef
  have hzW : z ∈ W := t.2
  have hzc : ∀ c ∈ O, W.valuation (z - algebraMap k₁ (twT k₁ L A l (Set.range S)) c) = 1 := by
    intro c hcO
    have hle := (W.valuation_le_one_iff _).2 (sub_mem hzW (hmemW c hcO))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      apply htb
      have hres : IsLocalRing.residue (towerRingComapBase W) t = constantResidueToBaseResidue hW (IsLocalRing.residue O ⟨c, hcO⟩) := by
        unfold constantResidueToBaseResidue grdOneResHom
        rw [IsLocalRing.ResidueField.map_residue, eq_comm, ← sub_eq_zero, ← map_sub,
          IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
        apply lt_comap
        show W.valuation (algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c - (t : L))) < 1
        rw [map_sub]
        show W.valuation (algebraMap k₁ (twT k₁ L A l (Set.range S)) c - z) < 1
        rw [Valuation.map_sub_swap]
        exact hlt
      rw [hres]
      exact isAlgebraic_algebraMap _
    · exact heq
  have hztr := not_alg O W hWc hzW hzc
  have halgT : Algebra.IsAlgebraic L (twT k₁ L A l (Set.range S)) :=
    ⟨fun t => IntermediateField.isAlgebraic_iff.2 (hAalg.isAlgebraic _)⟩
  obtain ⟨Q, hQ, hQy⟩ := grdOneK1Dep_holds k₁ L _ hff halgT z (y : twT k₁ L A l (Set.range S)) hztr
  obtain ⟨a, hav⟩ := grdOneK1Val_holds k₁ _ inferInstance O W z (y : twT k₁ L A l (Set.range S)) hWc hzW hzc hy0' Q hQ hQy
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hav
    exact hy0' ((Valuation.zero_iff _).1 hav)
  set u := (y : twT k₁ L A l (Set.range S)) * algebraMap k₁ (twT k₁ L A l (Set.range S)) a⁻¹ with hu
  have hu1 : W.valuation u = 1 := by
    rw [hu, map_mul, hav, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have huW : u ∈ W := (W.valuation_le_one_iff u).1 hu1.le
  have huN : u ∈ N := mul_mem y.2 (N.algebraMap_mem _)
  have hσu : σ u - u = algebraMap k₁ (twT k₁ L A l (Set.range S)) (c - 1) * u := by
    have h1 : σ (algebraMap k₁ (twT k₁ L A l (Set.range S)) a⁻¹) =
        algebraMap k₁ (twT k₁ L A l (Set.range S)) a⁻¹ := σ.commutes (algebraMap k₁ L a⁻¹)
    have h2 : algebraMap L (twT k₁ L A l (Set.range S)) ζ =
        algebraMap k₁ (twT k₁ L A l (Set.range S)) c := by rw [← hc]; rfl
    rw [hu, map_mul, h1, hσy', h2, map_sub, map_one]
    ring
  have hlt := hv ⟨u, huW⟩ huN
  change W.valuation (σ u - u) < 1 at hlt
  rw [hσu, map_mul, hu1, mul_one] at hlt
  have hcO : c - 1 ∈ O := (O.valuation_le_one_iff _).1 hroot.le
  have hc0 : c - 1 ≠ 0 := sub_ne_zero.2 hc1
  have hciO : (c - 1)⁻¹ ∈ O :=
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hroot, inv_one])
  have hv1 := val_one (hmemW _ hcO) (by rw [← map_inv₀]; exact hmemW _ hciO)
    ((_root_.map_ne_zero _).2 hc0)
  rw [hv1] at hlt
  exact lt_irrefl _ hlt

end G
end PadicSections
