import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.Iterate
noncomputable section
open Classical
namespace PadicSections.G.LtL_TR_B
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A
open WeierstrassCurve.Affine

theorem _root_.PadicSections.G.LocalCurveModels.TR_of (hFi : FibreEqSumConjugates) (hIz : PointMapFibreStatement) (hE2 : E2) : SupersingularPointTraceStatement := by
  intro l K F L _ _ _ _ _ _ a ε e u hl hch hF hL hS
  haveI := hch
  have ha : IsLegendreParameter a := hS.1
  obtain ⟨N, iN, iAN, n, r, j, σ, hN, hσ, hperm, hfix, exists_place_above₆⟩ := hFi K F L e hF hL
  haveI : ExpChar K l := ExpChar.prime hl
  have hq : ringExpChar K = l := ringExpChar.eq K l
  obtain ⟨s, hs⟩ : ∃ s : PtL a N, s = ∑ i, mp a (σ i) u := ⟨_, rfl⟩
  have hsfix : ∀ g : N ≃ₐ[K] N, (∀ z, g (j z) = j z) → mp a g.toAlgHom s = s := by
    intro g hg
    obtain ⟨π, hπ⟩ := hperm g hg
    have hmpadd : ∀ v w : PtL a N, mp a g.toAlgHom (v + w) = mp a g.toAlgHom v + mp a g.toAlgHom w :=
      fun v w => ((hIz K N a hN ha v).2.2 N g.toAlgHom).1 w
    let mg : PtL a N →+ PtL a N := AddMonoidHom.mk' (mp a g.toAlgHom) hmpadd
    have h1 : mp a g.toAlgHom s = ∑ i, mp a g.toAlgHom (mp a (σ i) u) := by
      rw [hs]; exact map_sum mg _ _
    have h2 : ∀ i, mp a g.toAlgHom (mp a (σ i) u) = mp a (σ (π i)) u := by
      intro i
      rw [mp_comp, show g.toAlgHom.comp (σ i) = σ (π i) from AlgHom.ext fun z => by simpa using hπ i z]
    rw [h1, hs]
    simp_rw [h2]
    exact Equiv.sum_comp π (fun i => mp a (σ i) u)
  obtain ⟨w, hw⟩ : ∃ w : PtL a F, mp a j w = (((ε : ℤ) * l) ^ (2 * r)) • s := by
    rcases co_cases s with h0 | ⟨X, Y, hXY⟩
    · exact ⟨0, by rw [mp_zero, h0, smul_zero]⟩
    · have hgX : ∀ g : N ≃ₐ[K] N, (∀ y, g (j y) = j y) → g X = X ∧ g Y = Y := by
        intro g hg
        have := co_mp a g.toAlgHom hXY
        rw [hsfix g hg] at this
        obtain ⟨h1, h2⟩ := co_eq hXY this
        exact ⟨by simpa using h1.symm, by simpa using h2.symm⟩
      obtain ⟨x0, hx0⟩ := (AlgHom.mem_range j).1 (hfix X (fun g hg => (hgX g hg).1))
      obtain ⟨y0, hy0⟩ := (AlgHom.mem_range j).1 (hfix Y (fun g hg => (hgX g hg).2))
      rw [hq] at hx0 hy0
      have hco := supersingular_coords_zsmul_pow_eq_frobenius_iterate hS (2 * r) s X Y hXY
      have hpow : ∀ Z : N, Z ^ (l ^ 2) ^ (2 * r) = (Z ^ l ^ r) ^ (l ^ (3 * r)) := by
        intro Z; rw [← pow_mul Z (l ^ r) (l ^ (3 * r))]; congr 1; ring
      rw [hpow X, hpow Y, ← hx0, ← hy0, ← map_pow, ← map_pow] at hco
      obtain ⟨hns', hco2⟩ := hco
      have hns := legendre_nonsingular_of_algHom a j hns'
      exact ⟨Point.some _ _ hns, co_uniq (co_mp a j ⟨hns, rfl⟩) ⟨hns', hco2⟩⟩
  refine ⟨2 * r, w, ?_⟩
  intro V D hD
  letI : Algebra F N := j.toRingHom.toAlgebra
  haveI : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
  obtain ⟨U, hU⟩ := PadicSections.G.exists_place_comap_eq₅ (K := K) (F := F) (F' := N) V
  have hUj : U.1.comap j.toRingHom = V.1 := hU
  have hQne : ∀ i, U.1.comap (σ i).toRingHom ≠ ⊤ := by
    intro i htop
    apply V.2.2
    rw [← hUj]
    refine eq_top_iff.2 fun z _ => ?_
    have h1 : j z = σ i (e z) := by rw [← hσ i]; rfl
    have h2 : e z ∈ U.1.comap (σ i).toRingHom := by rw [htop]; trivial
    rw [ValuationSubring.mem_comap] at h2 ⊢
    simpa [h1] using h2
  let Q : Fin n → HPlace K L := fun i =>
    ⟨U.1.comap (σ i).toRingHom, fun c => by rw [ValuationSubring.mem_comap]; simpa using U.2.1 c, hQne i⟩
  have hDe : D = ∑ i, Finsupp.single (Q i) 1 := exists_place_above₆ U V D Q hUj hD (fun i => rfl)
  obtain ⟨f, hf⟩ := exists_addMonoidHom_valueAtPlace hE2 a hN ha U
  have hmk : (QuotientAddGroup.mk (∑ i, Finsupp.single (Q i) (1 : ℤ) : HDiv K L) : Pic K L) =
      ∑ i, (QuotientAddGroup.mk (Finsupp.single (Q i) (1 : ℤ)) : Pic K L) :=
    map_sum (QuotientAddGroup.mk' (Prin K L)) _ _
  have hpu : pu a u (QuotientAddGroup.mk D) = vp a s U := by
    calc pu a u (QuotientAddGroup.mk D) = ∑ i, vp a (mp a (σ i) u) U := by
          rw [hDe, hmk, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(hE2 K L a hL ha u).1 (Q i), ((hIz K L a hL ha u).2.2 N (σ i)).2 (Q i) U rfl]
      _ = vp a s U := by rw [← hf, hs, map_sum]; simp only [hf]
  have hε : ((ε : ℤ) * l) ^ (2 * r) = ((l ^ (2 * r) : ℕ) : ℤ) := by
    have he2 : (ε : ℤ) ^ 2 = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    rw [mul_pow, pow_mul (ε : ℤ), he2, one_pow, one_mul]; push_cast; rfl
  rw [← ((hIz K F a hF ha w).2.2 N j).2 V U hUj, hw, ← hf, map_zsmul, hf, ← hpu, hε, natCast_zsmul]

end PadicSections.G.LtL_TR_B
