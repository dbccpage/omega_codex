import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part16
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part10

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem tr_mul (B : Fam) {J : Type} (p c y : G (M J)) :
    tr B (p * c) (p * c) y = p * tr B c c y * p⁻¹ := by simp only [tr]; group

theorem gaugeMatrix_fourth_lemma (l : BaseFacts) (hT2 : T2) (hRK : ForgetTransportLiftCompatibility) (hB0 : B0) : T1 := by
  intro m B f K _ x i hx c hc o
  let j : Unit ↪ K := ⟨fun _ => i, fun _ _ _ => rfl⟩
  have e := forget_valueMap_subtuple f.toEl j x (sx j x) ⟨rfl, rfl⟩
  obtain ⟨c1, h1, o1⟩ := ((l.pu m B f.sys _ _ (sb j) _ _ (f.Wm K x) (f.Wm K x)).1 c
    (mem_Pi.1 hc)).exists
  rw [e, ← mem_Pi] at h1
  have := (f.cov.cov Unit).2.2
  have E := (hT2 m B f Unit f.xs f.ct f.ht.1).1 (sx j x) hx _
    (cls_mem (PathConnectedSpace.somePath _ _))
  generalize mv B f.ct _ _ = d at E
  obtain ⟨-, h2, o2, h4⟩ := E
  obtain ⟨p, rfl⟩ : ∃ p, c1 = p * d := ⟨c1 * d⁻¹, by group⟩
  have hp : p ∈ ProfiniteFundamentalGroup (f.Wm _ (sx j x)) := (mul_mem_cancel_right h2).1 h1
  have t : ∀ g, profinitePathMap (fg .inl) (profinitePathMap (fg (sb j)) g) = profinitePathMap (fg .inl) g := fun g => by
    rw [← profinitePathMap_comp, ← fg_trans]; rfl
  have mj : ∀ y ∈ ProfiniteFundamentalGroup (f.Wm K x), profinitePathMap (fg (sb j)) y ∈ ProfiniteFundamentalGroup (f.Wm _ (sx j x)) := fun y hy =>
    e ▸ mem_Pi.2 (P.map _ (mem_Pi.1 hy))
  have p1 : profinitePathMap (fg .inl) p = 1 := l.b.ce _ _ _ (mem_Pi.2 (P.map _ (mem_Pi.1 hp))) fun g0 n0 => by
    obtain ⟨g1, n1, rfl⟩ := l.b.up _ _ .inl _ _ (mem_Pi.1 n0)
    obtain ⟨g, hg, rfl⟩ := (hB0 m B f.sys _ _ d h2).1.surjOn (mem_Pi.2 n1)
    obtain ⟨y, hy, rfl⟩ := l.b.up _ _ (sb j) _ _ (e ▸ mem_Pi.1 hg)
    apply mul_inv_eq_iff_eq_mul.1
    rw [← map_inv, ← map_mul, ← map_mul, ← tr_mul, ← o1 y (mem_Pi.2 hy), t, o y (mem_Pi.2 hy),
      o2 _ hg, t]
  obtain ⟨s, r, hr⟩ := (Set.ext_iff.1 (hRK f.toEl Unit (sx j x) ()).2.1 _).1 ⟨p⁻¹, ⟨inv_mem hp,
    fg_fac .inl _ (by
      rintro ⟨k | k, hk⟩
      exacts [⟨k, rfl⟩, (hk rfl).elim]) (by rw [map_inv, p1, inv_one])⟩, rfl⟩
  refine ⟨s, r, fun y hy => ?_⟩
  have k := (hRK f.toEl K x i).2.2.1 Unit j (sx j x) () ⟨rfl, rfl⟩
  have mu := (f.omega_compatibility Unit (sx j x) ()).2
  have m1 := tr_mem f.sys h2 (mj y hy)
  show _ * f.om x (j ()) _ = f.om x (j ()) y * _
  rw [← k _ (tr_mem f.sys hc hy), ← k y hy, o1 y hy, oo, ← hr, mul_assoc,
    ← mu _ (inv_mem hp) _ (tr_mem f.sys h1 (mj y hy)), tr_mul, mul_assoc p, inv_mul_cancel_left,
    mu _ m1 _ (inv_mem hp), ← mul_assoc, h4 () _ (mj y hy), mul_assoc]

end PadicSections.GrothendieckTeichmullerTheory.R
