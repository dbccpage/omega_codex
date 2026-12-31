import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.FundamentalCycleDegree
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.ThomCocycle
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F

theorem low (p N : ℕ) [Fact p.Prime] [NeZero N] (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] : Low p N K := by
  intro Δ nt n lt z h cl
  obtain ⟨b, hb, -⟩ := PoincareDuality₃.exists_ideal K N
  obtain ⟨θ, t⟩ := OrientedSphereDiagram.exists_thom (W := Ch.PD.HermitianFamily K N) (k := ZMod p)
  refine hb.cone.bounds Δ nt _ _ θ ⟨fun s => not_imp_comm.1 (t.len s), fun s => not_imp_comm.1 fun o => t.supp s fun y m e => o (by rwa [Set.mem_singleton_iff.1 e] at m),
    congrFun t.closed, fun β k => t.ne β fun s m => by_contra fun e => m 0 (k s e) rfl⟩ 1 Ch.PD.HermitianFamily.one_mem_pos n z h cl (finsum_eq_zero_of_forall_eq_zero fun s => ?_)
  by_cases e : s.length = n + 1
  · rw [t.len _ (by rw [Ch.PD.HermitianFamily.finrank_eq, List.length_cons, List.length_map, e]; exact Nat.succ_injective.ne lt.ne), zero_smul]
  · rw [h.eq_zero e, smul_zero]

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F
