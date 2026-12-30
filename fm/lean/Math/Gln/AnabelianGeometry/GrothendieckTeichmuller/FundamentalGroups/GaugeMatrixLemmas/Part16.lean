import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem tr_mv (B : Fam) {J : Type} (c q y : G (M J)) :
    tr B (mv B c q q) (mv B c q q) y = q * tr B c c (q⁻¹ * y * q) * q⁻¹ := by
  simp only [tr, mv, map_mul, map_inv]; group
theorem tr_mem {m B} (s : Sys m B) {J : Type} [Finite J] {a : M J} {c y : G (M J)} (hc : c ∈ ProfiniteFundamentalGroup a)
    (hy : y ∈ ProfiniteFundamentalGroup a) : tr B c c y ∈ ProfiniteFundamentalGroup a :=
  mul_mem (mul_mem hc (mem_Pi.2 ((s.bij J a a).mapsTo (mem_Pi.1 hy)))) (inv_mem hc)

theorem gaugeMatrix_fifth_lemma (l : BaseFacts) (hRK : ForgetTransportLiftCompatibility) (hJ0 : J0) (hK4 : K4) (hCO : UniformizationAuxStatement) (_hK0 : K0) : T2 := by
  rintro m B f K _ x c ⟨h1, h2, h3, h4⟩
  refine ⟨fun x' e p hp => ?_, fun K' _ j c' hc' o => ?_, fun x' a D => ?_⟩
  · have hq : f.w p ∈ P (f.Wm K x) (f.Wm K x') := P.map _ hp
    have q1 := (hJ0 f.toEl K K x x' x x' rfl rfl p hp).2 (h1.trans e.symm)
    have my : ∀ y ∈ ProfiniteFundamentalGroup (f.Wm K x'), (f.w p)⁻¹ * y * f.w p ∈ ProfiniteFundamentalGroup (f.Wm K x) := fun y hy =>
      mem_Pi.2 (P.mul (P.mul (P.inv hq) (mem_Pi.1 hy)) hq)
    refine ⟨e, mem_Pi.2 (P.mul (P.mul hq (mem_Pi.1 h2)) (P.inv ((f.sys.bij _ _ _).mapsTo hq))),
      fun y hy => ?_, fun i y hy => ?_⟩
    · rw [tr_mv, map_mul, map_mul, h3 _ (my y hy)]
      simp [q1]
    · have r := (hRK f.toEl K x i).2.2.2 x' p hp
      rw [tr_mv, r _ (tr_mem f.sys h2 (my y hy)), h4 i _ (my y hy), ← r _ (my y hy)]
      congr 2; group
  · have e := forget_valueMap_subtuple f.toEl j x (sx j x) ⟨rfl, rfl⟩
    have up : ∀ y ∈ ProfiniteFundamentalGroup (f.Wm K' (sx j x)), ∃ g ∈ ProfiniteFundamentalGroup (f.Wm K x), profinitePathMap (fg (sb j)) g = y :=
      fun y hy => by
        obtain ⟨g, hg, r⟩ := l.b.up _ _ (sb j) _ _ (e ▸ mem_Pi.1 hy)
        exact ⟨g, mem_Pi.2 hg, r⟩
    have t : ∀ g, profinitePathMap (fg .inl) (profinitePathMap (fg (sb j)) g) = profinitePathMap (fg .inl) g := fun g => by
      rw [← profinitePathMap_comp, ← fg_trans]; rfl
    refine ⟨h1, hc', fun y hy => ?_, fun i y hy => ?_⟩ <;> obtain ⟨g, hg, rfl⟩ := up y hy
    · rw [← o g hg, t, t, h3 g hg]
    · have r := (hRK f.toEl K x (j i)).2.2.1 K' j (sx j x) i ⟨rfl, rfl⟩
      rw [← o g hg, r _ (tr_mem f.sys h2 hg), r g hg, h4 _ g hg]
  · have e : f.Wm K x = f.Wm K x' := (f.cov.fib K x x').2 ⟨_, _, _, D⟩
    refine ⟨by simpa using D.2.1.symm.trans h1, e ▸ h2, e ▸ h3, fun i y hy => ?_⟩
    rw [← e] at hy
    have r1 := (hK4 f.toEl K x i y hy).2.2.1 x' _ D
    have r2 := (hK4 f.toEl K x i _ (tr_mem f.sys h2 hy)).2.2.1 x' _ D
    have r3 := h4 i y hy
    have c1 : oo 1 (zv fun _ => a i) * aff f.g0 0 = aff f.g0 0 * oo 1 (zv fun _ => a i) := by
      have : (2 • zv fun _ => a i) = (2 * a i : ProfiniteIntegerRing₂) • ![1, 1] := by
        ext1 k; fin_cases k <;> simp [zv]
      simp only [oo, hCO.1, this, Matrix.smul_vecMul, f.hg.2.2]
      simp
    have c2 : oo 1 (-zv fun _ => a i) * oo 1 (zv fun _ => a i) = 1 := by
      rw [← hCO.2.1]; simp [oo, hCO.1]
    generalize oo 1 (zv fun _ => a i) = T at *
    generalize oo 1 (-zv fun _ => a i) = S at *
    calc _ = S * (T * aff f.g0 0) * f.om x' i (tr B c c y) := by rw [← mul_assoc, c2, one_mul]
      _ = S * (f.om x i y * (aff f.g0 0 * T)) := by
        rw [c1, mul_assoc, mul_assoc, r2, ← mul_assoc (aff _ _), r3, mul_assoc]
      _ = _ := by rw [← c1, ← mul_assoc (f.om x i y), ← r1, mul_assoc, ← mul_assoc, c2, one_mul]

end PadicSections.GrothendieckTeichmullerTheory.R
