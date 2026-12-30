import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part06
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
private theorem kill (l : BaseFacts) {I : Type} [Finite I] {a : M I} {u : I} {p : Option I} (hp : p ≠ some u)
    {t c} (ht : IsClusterTwist (cuspCondition₂ u p) a t) (hc : c ∈ PointPushingSubgroup u a) (cm : Commute c t) (w : G (M I) →ₜ* ProfiniteInt₃)
    (w1 : w t = zi 1) (w0 : w c = 1) : c = 1 := by
  have h := ((l.p3.cu I a u p hp).1 t ht).2.2.1 1 one_pos c hc (by
    rw [pow_one, cm.eq, mul_inv_cancel_right]; exact MeridianAsymptotics.sub_cl rfl)
  have z := l.p1.zp (G (M I)) ProfiniteInt₃ t
  have h' : c ∈ Set.range (zp t) := by rw [z.2.2.2.2.2.2.2.1]; exact h
  obtain ⟨m, rfl⟩ := h'
  rw [(z.2.2.1 w m).1, w1, l.p1.zh.2.2.1] at w0
  have := z.2.1 1 1
  rw [w0]; simpa using this
private theorem cj {Q : Type} [Group Q] {x y : Q} (h : Commute x y) (k : Q) :
    Commute (k * x * k⁻¹) (k * y * k⁻¹) := by
  have := h.map (MulAut.conj k); simpa using this
private theorem wcj (l : BaseFacts) {Q : Type} [Group Q] [TopologicalSpace Q] (w : Q →ₜ* ProfiniteInt₃) (k x : Q) :
    w (k * x * k⁻¹) = w x := by
  rw [map_mul, map_mul, map_inv, l.p1.zh.1 (w k), mul_inv_cancel_right]
theorem u4_of_pm_t4_tu_hs (pm : AssemblyPremises) (h4 : T4) (htu : TubeProperty) (hs : HS) : U4 := by
  intro K _ ι d f h1 h2 h3 h5 h6 D y a ty
  have l := pm.lib
  have t4 := h4 K ι d f h1 h2 h3 h5 h6 D y a ty
  have tu := htu K ι d f h1 h2 h3 h5 h6 D y a ty
  have S := (hs K ι d f h1 h2 h3 h5 h6 D y a ty).2
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := D.mem
  refine t4.mono fun θ hθ => hθ.mono fun ρ H c n hcu => ?_
  obtain ⟨τ, x, T, g4, e4, un, cn⟩ := H c n hcu
  refine ⟨?_, ⟨τ, x, T, g4, e4⟩, ?_⟩
  · obtain ⟨p, q, ⟨γ, δ, hγ, π, hπ, -, rfl⟩, -, rfl⟩ := hcu
    refine ⟨_, MeridianAsymptotics.pi_mv' (MeridianAsymptotics.clc_mem_profiniteFundamentalGroup δ (Subtype.ext ?_) (Subtype.ext ?_)) hπ, rfl⟩
    · rw [(hγ 0).1, (hγ 0).2]; simp [MeridianAsymptotics.circle_param_zero₂]
    · rw [(hγ 0).1, (hγ 1).2]; simp [MeridianAsymptotics.circle_param_zero₂, MeridianAsymptotics.circle_param_one₂]
  rintro z ν ⟨τ', x', T', g', e'⟩
  obtain ⟨k, hk, rfl⟩ := tu none none _ _ _ ⟨m0, by simpa using m1, 0, 1, zero_ne_one,
    by simpa using m4, by simpa using m5⟩ g'.tu g4.tu
  obtain ⟨-, k1, k2, -⟩ := S k hk
  obtain ⟨rfl, rfl⟩ := un (k.2.2 * x' * k.2.2⁻¹) (k.2.1 * T' * k.2.1⁻¹) ⟨g4.tu,
    ⟨MeridianAsymptotics.isT_mv g'.hx.1 (mem_Pi.1 k2), cj g'.hx.2 _⟩, MeridianAsymptotics.isT_mv g'.hT.1 (mem_Pi.1 k1), fun b hb cb => by
      have := cj (g'.hT.2 _ (MeridianAsymptotics.pi_mv' hb (mem_Pi.1 k1)) (by
        have := cj cb k.2.1⁻¹
        simpa [mul_assoc] using this)) k.2.1
      simpa [mul_assoc] using this⟩
  obtain ⟨h, hh, p1, p2, p3⟩ := cn (k.2.1 * ν * k.2.1⁻¹)
    (fun i hi => MeridianAsymptotics.isT_mv (e'.hn.1 i hi) (mem_Pi.1 k1)) (cj e'.hn.2 _)
  have p3' : (h * k).2.1 * ν * (h * k).2.1⁻¹ = n.2.1 := by rw [← p3]; simp [mul_assoc]
  refine ⟨h * k, mul_mem hh hk, ?_, p3'⟩
  obtain ⟨zH, z1, z2, z3, z4⟩ := e'.hc
  obtain ⟨cH, c1, c2, c3, c4⟩ := e4.hc
  rw [← mul_inv_eq_one]
  have dH : h * k * z * (h * k)⁻¹ * c⁻¹ ∈ a.H :=
    mul_mem (mul_mem (mul_mem (mul_mem hh hk) zH) (inv_mem (mul_mem hh hk))) (inv_mem cH)
  obtain ⟨-, -, -, s1, s2, s3⟩ := S _ dH
  have d1 : (h * k * z * (h * k)⁻¹ * c⁻¹).1 = 1 := by simp [p1, c1, z1, mul_assoc]
  have d2 : (h * k * z * (h * k)⁻¹ * c⁻¹).2.1 = 1 := by
    have ne : (⟨X ^ d + 1, m3⟩ : D.Gr) ≠ ⟨X ^ d, m2⟩ := by simp
    obtain ⟨⟨w, hw⟩, W⟩ := l.p3.wd.2 (Option D.Gr) none (some ⟨_, m2⟩) (some ⟨_, m3⟩) (some ⟨_, m2⟩)
      (by simp) (by simp)
    have tn := e4.hn.1 ⟨_, m2⟩ rfl
    refine kill l (u := none) (p := some (some (⟨_, m2⟩ : D.Gr))) (by simp) tn (s1 d1)
      (Commute.mul_left (p3' ▸ cj z2 (h * k).2.1) c2.inv_left) w ?_ ?_
    · rw [(W w hw).2 _ _ _ tn]; simp [cnt]
    · change w ((h * k).2.1 * z.2.1 * (h * k).2.1⁻¹ * c.2.1⁻¹) = 1
      rw [map_mul, wcj l, map_inv, z4 _ _ rfl rfl w hw, c4 _ _ rfl rfl w hw, mul_inv_cancel]
  have d3 : (h * k * z * (h * k)⁻¹ * c⁻¹).2.2 = 1 := by
    let k0 : Bool ↪ D.S := ⟨fun b => cond b ⟨_, (D.sl _ m4).1⟩ ⟨_, (D.sl _ m5).1⟩, by
      rintro (_ | _) (_ | _) <;> simp⟩
    let kk : Bool ↪ D.Pl := ⟨fun b => cond b ⟨_, m4⟩ ⟨_, m5⟩, by
      rintro (_ | _) (_ | _) <;> simp⟩
    have e := s3 Bool k0 kk 0 m0 (by rintro (_ | _) <;> rw [mul_zero] <;> rfl)
    rw [d1, map_one] at e
    obtain ⟨⟨w, hw⟩, W⟩ := l.p3.wd.2 (Option Bool) (some true) (some false) none (some true)
      (by simp) (by simp)
    refine kill l (u := none) (p := none) (by simp) g4.hx.1 (s2 d1 d2)
      (Commute.mul_left ?_ c3.inv_left) (w.comp (profinitePathMap (fg kk.optionMap))) ?_ ?_
    · have := cj (cj z3 k.2.2) h.2.2
      rw [p2.eq, mul_inv_cancel_right] at this
      simpa [mul_assoc] using this
    · change w (profinitePathMap _ _) = _
      rw [(W w hw).2 _ _ _ (MeridianAsymptotics.isT_fg g4.hx.1 _)]; simp [cnt]
    · change w (profinitePathMap _ _) = _
      rw [e, map_one]
  exact Prod.ext d1 (Prod.ext d2 d3)
end PadicSections.GrothendieckTeichmullerTheory.Y
end
