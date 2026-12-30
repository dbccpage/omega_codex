import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.TameQuotientDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.BaseWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem proP_of_tendsto_pow_prime_pow {p : ℕ} [Fact p.Prime] {A : Type} [Group A] [TopologicalSpace A] [MeasureValuedCocycles.Pf A] (h : ∀ u : A, Filter.Tendsto (fun n : ℕ => u ^ p ^ n) .atTop (nhds 1)) : ProP p A := fun N o _ =>
  have := N.quotient_finite_of_isOpen o
  IsPGroup.iff_card.1 fun z => z.inductionOn' fun z => ((h z).eventually_mem (o.mem_nhds N.one_mem)).exists.imp fun _ => (QuotientGroup.eq_one_iff _).2
theorem auxiliary_reduction_of (dt : IR.SingleIrreducibleLayer.LargeEigenvaluesLargeMultiplier) : OuterOpenSubgroupProP := by
  intro p _ Y E _ _ _ _ κ c
  obtain ⟨A, B, _, _, _, _, _, _, K, J, ν, η, U, i, l, kj, -, cK, -, kν, -, -, o, u1, u2, ct⟩ := IR.SingleIrreducibleLayer.exists_aut_outer_multiplier_open_proP (Y := Y) dt
  choose k hk using fun e => l (κ e) (c.comp (.prodMk_right e))
  let φ : E →* A := .mk' k fun a b => i (by simp [hk])
  have cφ : Continuous φ := ct E k fun x => by simp only [hk]; exact c.comp (.prodMk_left x)
  have cU := U.isClosed_of_isOpen o
  have := V.profinite_t2Space (B := A)
  have := V.profinite_t2Space (B := B)
  have := V.profinite_of_isClosed₃ cU
  have := V.profinite_of_isClosed₃ (U := U.map ν.toMonoidHom) (cU.isCompact.image ν.continuous).isClosed
  refine ⟨⟨U.comap φ, o.preimage cφ⟩, U.map ν.toMonoidHom, _, _, this, (ν.toMonoidHom.subgroupMap U).comp (φ.subgroupComap U), proP_of_tendsto_pow_prime_pow ?_, ((ν.continuous.comp cφ).comp continuous_subtype_val).subtype_mk _,
    fun e ⟨q, h⟩ => u1 (k e) fun m _ y => by simp [hk, ← h], fun e => Subtype.ext_iff.trans ((SetLike.ext_iff.1 kν (k e)).trans (exists_congr fun q => by rw [← i.eq_iff, kj, hk])), fun t m => ?_⟩
  · rintro ⟨_, u, m, rfl⟩
    exact tendsto_subtype_rng.2 (show Filter.Tendsto (fun n : ℕ => ν u ^ p ^ n) _ (nhds 1) by simpa [Function.comp_def] using (ν.continuous.tendsto 1).comp (u2 u m))
  obtain ⟨-, ε, a, b, -⟩ := exists_padicPower (proP_of_tendsto_pow_prime_pow fun u : U => tendsto_subtype_rng.2 (u2 u u.2)) ⟨k t, m⟩ 1
  exact ⟨(K.comp U.subtype).comp ε, cK.comp ((continuous_subtype_val.comp a).prodMap continuous_id), (congrArg (K ·.1) b).trans (hk t)⟩
end ProPGrothendieck.SO.SurfaceGraphMultiplier
