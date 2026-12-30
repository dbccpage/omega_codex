import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part03
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
private theorem cm {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (p1 : P1.All) {m : ProfiniteInt₃}
    (hm : P1.IsTwoMulAddOneUnit m) (f : P →ₜ* P) {p q p' q' : P} (hp : f p = lp p' m) (hq : f q = lp q' m)
    (h : Commute p q) : Commute p' q' := by
  have k := congrArg f h.eq
  rw [map_mul, map_mul, hp, hq] at k
  exact ((lp_mul_comm_iff p1 hm _ _).1 ((lp_mul_comm_iff p1 hm _ _).1 k).symm).symm
private theorem lq3 (p1 : P1.All) {A B C : Type} (E : Fam) {g h : G (M A) × G (M B) × G (M C)} {m : ProfiniteInt₃}
    (e : ee E h = lp g m) : E _ h.1 = lp g.1 m ∧ E _ h.2.1 = lp g.2.1 m ∧ E _ h.2.2 = lp g.2.2 m := by
  have h1 := ((p1.zp _ _ g).2.2.1 (ContinuousMonoidHom.fst _ _) m).2
  have h2 := ((p1.zp _ _ g).2.2.1
    ((ContinuousMonoidHom.fst _ _).comp (ContinuousMonoidHom.snd _ _)) m).2
  have h3 := ((p1.zp _ _ g).2.2.1
    ((ContinuousMonoidHom.snd _ _).comp (ContinuousMonoidHom.snd _ _)) m).2
  rw [← e] at h1 h2 h3
  exact ⟨h1, h2, h3⟩
theorem kf_of_pm_eh_km_me1 (pm : AssemblyPremises) (heh : AssemblyAuxiliaryFirst) (hkm : AssemblyAuxiliarySecond) (hme : MeridianConjugacyClass) : AssemblyAuxStatementA := by
  intro m B K L _ _ _ s D y a a' hy
  have p1 := pm.lib.p1
  obtain ⟨hm, R0, R1, R2⟩ := heh m B K L s D y a a' hy
  have xk := (pm.xk m B K L s D y a a' hy).1
  have km := hkm m B K L s D y a a' hy
  have hi : IsIntegral K s.α := by
    by_contra h
    have := s.hd.2.2
    rw [minpoly.eq_zero h] at this
    simp at this
  have me := fun ι b => hme K ι s.d _ s.hd.1 (minpoly.monic hi) (minpoly.irreducible hi) s.hd.2.2
    s.spl D y b hy
  obtain ⟨ε, hε⟩ : ∃ ε : D.GG →ₜ* D.GG, ee s.E = ε :=
    ⟨(s.E _).prodMap ((s.E _).prodMap (s.E _)), rfl⟩
  have eH : ∀ x ∈ a.H, ee s.E x ∈ a'.H := fun x hx => by
    have : ee s.E x ∈ (a'.H : Set D.GG) := xk ▸ ⟨x, hx, rfl⟩
    exact this
  have cH : IsClosed (a'.H : Set D.GG) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image a'.Φ.continuous).isClosed
  have rH : ∀ z z', ee s.E z = lp z' m → z ∈ a.H → z' ∈ a'.H := fun z z' e hz =>
    (lp_mem_iff_of_isClosed p1 hm _ cH _).1 (e ▸ eH z hz)
  have mH : ∀ z ∈ a.H, z.2.1 ∈ ProfiniteFundamentalGroup (a.f1 a.b) := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_Pi.2 (P.map a.f1 (mem_Pi.1 hp))
  have w1 : ∀ g k z z', ee s.E z = lp z' m → z ∈ a.H → W1 D g z.2.1 k → W1 D g z'.2.1 k := by
    intro g k z z' e hz h i j hi hj w hw
    rw [← h i j hi hj w hw]
    refine R1.wd _ _ _ _ w (by simp) ?_ hw _ (mH z hz) _ (lq3 p1 _ e).2.1
    intro k
    obtain rfl := Option.some.inj k
    simp [hi] at hj
  have tu : ∀ (g : Option K[X]) x k z z', g.getD 0 ∈ D.Gr → ee s.E z = lp z' m →
      MemTubeWithWinding a g x k z → MemTubeWithWinding a' g x k z' := by
    rintro g x k z z' hg e ⟨hz, ⟨u, hu, cu⟩, t0, hw⟩
    obtain ⟨v, v', hv, hv', ev⟩ := km g hg
    obtain ⟨h, hh, rfl⟩ := (((me _ a g hg).2 v hv).2.2.1 u).1 hu
    refine ⟨rH _ _ e hz, ⟨_, (((me _ a' g hg).2 v' hv').2.2.1 _).2 ⟨_, eH h hh, rfl⟩, ?_⟩,
      R0.tw _ _ _ t0 (lq3 p1 _ e).1, w1 _ _ _ _ e hz hw⟩
    rw [hε] at e ev ⊢
    refine cm p1 hm ε ?_ e cu
    rw [lp_conj_eq p1, map_mul, map_mul, map_inv, ev]
  intro c n c' n' ec en
  have t1 : T1 a (X ^ s.d) n → T1 a' (X ^ s.d) n' := fun h i hi => R1.tw _ _ _ (h i hi) en
  obtain ⟨c1, c2, c3⟩ := lq3 p1 _ ec
  refine ⟨fun x hx h => ⟨tu _ _ _ _ _ hx.1 ec h.1, t1 h.2.1, cm p1 hm _ en c2 h.2.2⟩, ?_⟩
  rintro ⟨τ, x, T, g4, h4⟩
  obtain ⟨τ', eτ⟩ := (p1.uni _ m hm).1.2 (ee s.E τ)
  obtain ⟨x', ex⟩ := (p1.uni _ m hm).1.2 (s.E _ x)
  obtain ⟨T', eT⟩ := (p1.uni _ m hm).1.2 (s.E _ T)
  replace eτ : _ = lp τ' m := eτ.symm
  replace ex : _ = lp x' m := ex.symm
  replace eT : _ = lp T' m := eT.symm
  obtain ⟨e1, e2, e3⟩ := lq3 p1 _ eτ
  obtain ⟨k1, k2, k3, k4, k5⟩ := h4.hc
  refine ⟨τ', x', T', ⟨tu none _ _ _ _ D.mem.1 eτ g4.tu,
    ⟨R2.tw _ _ _ g4.hx.1 ex, cm p1 hm _ ex e3 g4.hx.2⟩, R1.tw _ _ _ g4.hT.1 eT, ?_⟩,
    ⟨t1 h4.hn.1, cm p1 hm _ en eT h4.hn.2⟩, rH _ _ ec k1, ?_, cm p1 hm _ c2 en k3,
    cm p1 hm _ c3 ex k4, w1 _ _ _ _ ec k1 k5⟩
  · intro q hq cq
    obtain ⟨p, hp, rfl⟩ := R1.bij.surjOn hq
    have hτ := mH τ g4.tu.1
    have h1 : Commute p τ.2.1 := R1.bij.injOn (mul_mem hp hτ) (mul_mem hτ hp) (by
      rw [map_mul, map_mul, e2]
      exact ((lp_mul_comm_iff p1 hm _ _).2 cq.eq.symm).symm)
    have k := congrArg (s.E _) (g4.hT.2 p hp h1).eq
    rw [map_mul, map_mul, eT] at k
    exact ((lp_mul_comm_iff p1 hm _ _).1 k.symm).symm
  · refine (p1.uni _ m hm).1.1 ?_
    change lp _ m = lp _ m
    rw [← c1, ← e1, k2]
end PadicSections.GrothendieckTeichmullerTheory.Y
end
