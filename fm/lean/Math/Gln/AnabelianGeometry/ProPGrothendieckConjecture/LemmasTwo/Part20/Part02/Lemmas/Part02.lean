import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise

theorem cl_of (w : cl_w) : LevelsConjugatesClasses := by
  intro p _ Y k G _ _ _ K' Ω E _ _ _ _ _ _ _ _ X ι α _ _ hα _ F W h A cu
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cu
  obtain ⟨wa, wc, wd⟩ := w p F Y.odd W Y.Q h A Y.pro ⟨c1, c2, c3, c4⟩
  refine ⟨fun O U l u => ?_, fun q => ?_, wc, wd⟩
  · obtain ⟨a1, a2, a3, a4⟩ := wa O U l u
    refine ⟨a1, a2, a3, a4, fun y hy => ?_, fun N hN => ?_⟩
    · rw [c5 y hy.2, l.2]
      constructor
      · rintro ⟨V, c, s, m, e, rfl⟩
        exact ⟨V, c, s, (u s).2 ⟨m, hy.1⟩, e, rfl⟩
      · rintro ⟨V, c, s, m, e, r⟩
        exact ⟨V, c, s, ((u s).1 m).1, e, r⟩
    · obtain ⟨M, hM, kM⟩ := cl_e1 X.j X.inj α hα O
      obtain ⟨S, fS, hS⟩ := c6 (N ∩ M) (Filter.inter_mem hN hM)
      refine ⟨S, fS, fun g hg => ?_⟩
      obtain ⟨e, he, nm, pe, eq⟩ := hS g hg
      refine ⟨e, he.1, ⟨fun s => ?_, fun V => by rw [l.2]; exact nm.2 V⟩, pe, fun s m => eq s ((u s).1 m).1⟩
      rw [u, u, nm.1 s]
      refine and_congr_right fun m => ?_
      rw [eq s m]
      simpa using kM e he.2 (h s)
  · refine ⟨c1, fun s m => ⟨?_, fun t n => ?_⟩, ?_, fun U => ?_, ?_, fun N hN => ?_⟩
    · rw [← (c2 s m).1]
      exact (MulAut.conj q).map_eq_one_iff
    · show MulAut.conj q (h (s * t)) = MulAut.conj q (h s) * MulAut.conj q (h t)
      rw [(c2 s m).2 t n, map_mul]
    · rw [Set.image_comp, c3]
      rfl
    · obtain ⟨H, a, b⟩ := c4 (U.comap (MulAut.conj q).toMonoidHom (IsTopologicalGroup.continuous_conj q))
      exact ⟨H, a, b⟩
    · rintro _ ⟨y, hy, rfl⟩
      constructor
      · rintro ⟨i, g, m⟩
        have e1 : g * q * y * (g * q)⁻¹ = g * (q * y * q⁻¹) * g⁻¹ := by group
        obtain ⟨V, c, s, ms, e, r⟩ := (c5 y hy).1 ⟨i, g * q, e1 ▸ m⟩
        exact ⟨V, c, s, ms, e, congrArg (MulAut.conj q) r⟩
      · rintro ⟨V, c, s, ms, e, r⟩
        obtain ⟨i, g, m⟩ := (c5 y hy).2 ⟨V, c, s, ms, e, (MulAut.conj q).injective r⟩
        have e1 : g * q⁻¹ * (q * y * q⁻¹) * (g * q⁻¹)⁻¹ = g * y * g⁻¹ := by group
        exact ⟨i, g * q⁻¹, e1.symm ▸ m⟩
    · have hN' : (fun e => X.j q * e * (X.j q)⁻¹) ⁻¹' N ∈ 𝓝 (1 : E) :=
        (IsTopologicalGroup.continuous_conj (X.j q)).continuousAt.preimage_mem_nhds (by simpa using hN)
      obtain ⟨S, fS, hS⟩ := c6 _ hN'
      refine ⟨S, fS, fun g hg => ?_⟩
      obtain ⟨e, he, nm, pe, eq⟩ := hS g hg
      refine ⟨X.j q * e * (X.j q)⁻¹, he, nm, fun y => ?_, fun s m => ?_⟩
      · have hq : X.π (X.j q) = 1 := (X.ex _).2 ⟨q, rfl⟩
        have h2 : X.π (X.j q * e * (X.j q)⁻¹) = X.π e := by rw [map_mul, map_mul, map_inv, hq]; simp
        exact (congrArg (fun z => ι (z y)) h2).trans (pe y)
      · show MulAut.conj q (h (g * s * g⁻¹)) = 1 * α (X.j q * e * (X.j q)⁻¹) (MulAut.conj q (h s)) * 1⁻¹
        rw [eq s m]
        simp only [one_mul, inv_one, mul_one, MulAut.conj_apply]
        exact (cl_e2 X.j.toMonoidHom X.inj α hα q e (h s)).symm
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
