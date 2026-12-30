import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part06
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
private theorem lp3 (p1 : P1.All) {A B C : Type} (g : G (M A) × G (M B) × G (M C)) (m : ProfiniteInt₃) :
    lp g m = (lp g.1 m, lp g.2.1 m, lp g.2.2 m) := by
  have h1 := ((p1.zp _ _ g).2.2.1 (ContinuousMonoidHom.fst _ _) m).2
  have h2 := ((p1.zp _ _ g).2.2.1
    ((ContinuousMonoidHom.fst _ _).comp (ContinuousMonoidHom.snd _ _)) m).2
  have h3 := ((p1.zp _ _ g).2.2.1
    ((ContinuousMonoidHom.snd _ _).comp (ContinuousMonoidHom.snd _ _)) m).2
  exact Prod.ext h1 (Prod.ext h2 h3)
private theorem kill (lb : BaseFacts) {I : Type} [Finite I] {a : M (Option I)} {i : I} {t c : G (M (Option I))}
    (k : Fin 3 ↪ Option I) (k0 : k 0 = none) (k1 : k 1 = some i) (ht : IsClusterTwist {none, some i} a t)
    (hc : c ∈ ForgetKernel .some a) (cm : c * t = t * c) (hk : profinitePathMap (fg k) c = 1) : c = 1 := by
  obtain ⟨n, rfl⟩ := (lb.b.cx I i a t ht).2.1 c hc.1 cm hc.2
  obtain ⟨⟨w, hw⟩, h⟩ := lb.p3.wd.2 (Fin 3) 0 1 2 1 (by decide) (by decide)
  have e := (h w hw).2 _ _ _ (MeridianAsymptotics.isT_fg ht k)
  rw [← k0, ← k1] at e
  have e : w (profinitePathMap (fg k) t) = zi 1 := by simpa [cnt] using e
  have := congrArg w hk
  rw [((lb.p1.zp _ _ t).2.2.1 (profinitePathMap (fg k)) n).1, ((lb.p1.zp _ _ _).2.2.1 w n).1, e,
    lb.p1.zh.2.2.1, map_one] at this
  rw [this, zp, map_one]
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K} (a : SurfaceSideData D ι y)
private theorem mPq (g : D.GG) : g ∈ a.AuxiliaryProductSubgroup ↔ g.1 = 1 ∧ g.2.1 = 1 ∧ g.2.2 ∈ ForgetKernel .some (a.f2 a.b) := by
  simp only [SurfaceSideData.AuxiliaryProductSubgroup, Subgroup.mem_prod, Subgroup.mem_bot, ForgetKernel]
private theorem rT {θ ρ rt w u c r t} (T : a.Top θ ρ rt w u c r t) (i) :
    IsClusterTwist {none, some D.j0} (a.f2 a.b) (r i).2.2 := by
  obtain ⟨p, hp, e⟩ := (T.ro i).1.2
  rw [e]
  exact MeridianAsymptotics.isT_mv (T.tw _) (mem_Pi.1 ((mPq a _).1 hp).2.2.1)
private theorem tP {θ ρ rt w u c r t} (T : a.Top θ ρ rt w u c r t) (i) : t i ∈ ProfiniteFundamentalGroup a.b := by
  obtain ⟨γ, δ, h, π, hπ, e, -⟩ := (T.ro i).2.1
  rw [e]
  refine MeridianAsymptotics.pi_mv' (MeridianAsymptotics.clc_mem_profiniteFundamentalGroup γ rfl (Subtype.ext ?_)) hπ
  rw [(h 1).1, (h 0).1]; simp [MeridianAsymptotics.circle_param_zero₂, MeridianAsymptotics.circle_param_one₂]
end
theorem c5b_of_pm_eh_hs_a4 (pm : AssemblyPremises) (heh : AssemblyAuxiliaryFirst) (hs : HS) (ha4 : ProfiniteLoopLemmas.A4) : C5b := by
  intro m B K L _ _ _ s D y a a' hy θ ρ rt w u c r t rt' w' u' c' r' t' T T' i i' h hh h1 h2
  have _ := ha4
  have p1 := pm.lib.p1
  obtain ⟨hm, -, -, R⟩ := heh m B K L s D y a a' hy
  have xk := (pm.xk m B K L s D y a a' hy).1
  have int : IsIntegral K s.α := by
    by_contra n
    have := s.hd.2.2
    rw [minpoly.eq_zero n] at this
    simp at this
  obtain ⟨cH, hH⟩ := hs K s.σ s.d _ s.hd.1 (minpoly.monic int) (minpoly.irreducible int) s.hd.2.2 s.spl
    D y a' hy
  have xH : a.Φ (t i) ∈ a.H := ⟨_, tP a T i, rfl⟩
  have xH' : a'.Φ (t' i') ∈ a'.H := ⟨_, tP a' T' i', rfl⟩
  have xP : (a.Φ (t i)).2.2 ∈ ProfiniteFundamentalGroup (a.f2 a.b) := MeridianAsymptotics.pi_map a.f2 (tP a T i)
  obtain ⟨-, -, c0, c1, c2, c3⟩ := T.ro i
  obtain ⟨-, -, d0, d1, d2, d3⟩ := T'.ro i'
  have rt1 := rT a T i
  have rt2 := rT a' T' i'
  generalize a.Φ (t i) = x at *
  generalize a'.Φ (t' i') = x' at *
  have eH : ee s.E x ∈ (a'.H : Set D.GG) := xk ▸ ⟨x, xH, rfl⟩
  have gH : h * ee s.E x * h⁻¹ * (lp x' m)⁻¹ ∈ a'.H :=
    mul_mem (mul_mem (mul_mem hh eH) (inv_mem hh)) (inv_mem ((lp_mem_iff_of_isClosed p1 hm _ cH _).2 xH'))
  have l1 : lp (1 : G (M (Option D.S))) m = 1 := by
    simpa using (lp_mem_iff_of_isClosed p1 hm (⊥ : Subgroup (G (M (Option D.S)))) (by simp) 1).2 (by simp)
  rw [lp3 p1] at gH h1 ⊢
  have g1 : h.1 * s.E _ x.1 * h.1⁻¹ = lp x'.1 m := by simp [c1, d1, l1]
  have g2 : h.2.1 * s.E _ x.2.1 * h.2.1⁻¹ = lp x'.2.1 m := by rw [c2, d2]; exact h2
  have g3 : h.2.2 * s.E _ x.2.2 * h.2.2⁻¹ * (lp x'.2.2 m)⁻¹ ∈ PointPushingSubgroup none (a'.f2 a'.b) :=
    (hH _ gH).2.2.2.2.1 (mul_inv_eq_one.2 g1) (mul_inv_eq_one.2 g2)
  have e3 : h.2.2 * s.E _ (r i).2.2 * h.2.2⁻¹ = lp (r' i').2.2 m := congrArg (·.2.2) h1
  refine Prod.ext g1 (Prod.ext g2 (mul_inv_eq_one.1 ?_))
  change h.2.2 * s.E _ x.2.2 * h.2.2⁻¹ * (lp x'.2.2 m)⁻¹ = 1
  have ne : D.j0 ≠ D.j1 := fun e => by
    have := D.hj.2.2
    rw [← e] at this
    simpa using congrArg Prod.snd this
  let k : Fin 3 ↪ Option D.Pl := ⟨![none, some D.j0, some D.j1], by
    intro p q; fin_cases p <;> fin_cases q <;> simp [ne, ne.symm]⟩
  rw [← MeridianAsymptotics.kr_some_eq_pu_none pm.lib] at g3
  refine kill pm.lib k rfl rfl rt2 g3 ?_ ?_
  · have a1 : x.2.2 * (r i).2.2 = (r i).2.2 * x.2.2 := congrArg (·.2.2) c0.eq
    have a2 : x'.2.2 * (r' i').2.2 = (r' i').2.2 * x'.2.2 := congrArg (·.2.2) d0.eq
    have b2 : Commute (lp x'.2.2 m) (r' i').2.2 := (lp_mul_comm_iff p1 hm _ _).2 a2
    have b1 : Commute (r' i').2.2 (h.2.2 * s.E _ x.2.2 * h.2.2⁻¹) := (lp_mul_comm_iff p1 hm _ _).1 (by
      have := congrArg (s.E _) a1
      rw [map_mul, map_mul] at this
      rw [← e3]
      calc _ = h.2.2 * (s.E _ (r i).2.2 * s.E _ x.2.2) * h.2.2⁻¹ := by group
        _ = _ := by rw [← this]; group)
    exact (b1.symm.mul_left b2.inv_left).eq
  · have q1 : profinitePathMap (fg k) (s.E _ x.2.2) = profinitePathMap (fg k) (s.E _ (r i).2.2) := by
      rw [R.forgetAux _ k _ xP, R.forgetAux _ k _ (MeridianAsymptotics.isT_mem rt1), c3 k rfl rfl rfl]
    have q2 : profinitePathMap (fg k) (lp x'.2.2 m) = profinitePathMap (fg k) (lp (r' i').2.2 m) := by
      rw [((p1.zp _ _ _).2.2.1 (profinitePathMap (fg k)) m).2, ((p1.zp _ _ _).2.2.1 (profinitePathMap (fg k)) m).2,
        d3 k rfl rfl rfl]
    rw [map_mul, map_inv, q2, ← e3, map_mul, map_mul, map_mul, map_mul, q1, mul_inv_cancel]
end PadicSections.GrothendieckTeichmullerTheory.Y
end
