import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.PrincipalIdealLattices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineFunctions.PrincipalIdealRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

theorem nn_charZero {p : ℕ} [Fact p.Prime] {CC : Type} [Field CC] (io : ℂ_[p] →+* CC) : CharZero CC :=
  (RingHom.charZero_iff io.injective).1 inferInstance

variable (p : ℕ) [Fact p.Prime]

theorem nn_free : LatticeBasisModWZero p := by
  intro M CC _ _ _ _ io β w L r hLf _ hT hG a N hN
  obtain ⟨hadd, hsm, hW, hin⟩ := hN
  have := nn_charZero io
  have hr0 : ∀ i, 0 < r i := fun i => (hG i).1
  have hlin := fun i => (hT.2.2 i).2.1
  let O : Subring (PS 0 CC) := holomorphicSubringOfExpAdd β r (fun i => (hr0 i).le) expSeries_mul_expSeries (tangentForm_add M hT)
  have hpid : IsPrincipalIdealRing O :=
    LineFunctions.n2_pid io β r ⟨hT.1, fun i => ⟨(hT.2.2 i).1, hlin i⟩⟩ hG O fun _ => Iff.rfl
  have hOk : leafCompatibility L := hLf ▸ leafCompatibility_leafModule M hT
  have hrk : Module.finrank (LeafSeriesFractionField 0 CC) L.W1 = M.n + 1 := hLf ▸ finrank_leafModule_W1 M hT
  have hd : ∀ i, L.d i ∈ O := fun i => hLf ▸ leafRestriction_zA_mem_Hl hT.1 hlin hr0 _
  have hρ : ∀ k i, L.ρ k i ∈ O := fun k i => hLf ▸ leafRestriction_zA_mem_Hl hT.1 hlin hr0 _
  let j : O →+* LeafSeriesFractionField 0 CC := (ik : PS 0 CC →+* LeafSeriesFractionField 0 CC).comp O.subtype
  have hj : Function.Injective j := toFraction_injective₂.comp Subtype.val_injective
  obtain ⟨r0, hr0'⟩ := hOk.d_ne
  have ht : sK 0 CC ^ a ≠ 0 := pow_ne_zero _ fractionCoord_ne_zero
  have h0 : (0 : Fin M.R → LeafSeriesFractionField 0 CC) ∈ N := by
    have e : (fun _ : Fin M.R => (ik (0 : PS 0 CC) : LeafSeriesFractionField 0 CC)) = 0 := funext fun _ => map_zero _
    have := hin (fun _ => 0) (fun _ => O.zero_mem) (by rw [e]; exact L.W1.zero_mem)
    rwa [e, smul_zero] at this
  obtain ⟨m, x, hx, hli, hsp⟩ := nn_basis j hj (fun i => ⟨L.d i, hd i⟩) r0 (fun h => hr0' (congrArg Subtype.val h))
    (sK 0 CC ^ a) ht N h0 hadd (fun g ψ hψ => hsm g g.2 ψ hψ) fun ψ hψ i => by
      obtain ⟨g, hg, e⟩ := (hW ψ hψ).2 i
      exact ⟨⟨g, hg⟩, e⟩
  change LinearIndependent (LeafSeriesFractionField 0 CC) (Fin.cons L.dK x : Fin (m + 1) → Fin M.R → LeafSeriesFractionField 0 CC) at hli
  have hm : m = M.n := by
    refine nn_count j hj M.rk (fun k i => ⟨L.ρ k i, hρ k i⟩) L.W1 (mem_W1 L) hrk _ (fun k => ?_) hli
      fun z hz => ?_
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact dK_mem_W1 hOk
      · exact (hW _ (hx k)).1
    · obtain ⟨y, hy⟩ := hsp _ (hin (fun i => z i) (fun i => (z i).2) hz)
      rw [← Submodule.smul_mem_iff _ ht]
      have h1 := Submodule.span_mono (R := LeafSeriesFractionField 0 CC) (Set.singleton_subset_iff.2
        (Set.mem_range_self (f := (Fin.cons L.dK x : Fin (m + 1) → Fin M.R → LeafSeriesFractionField 0 CC)) 0)) hy
      have h2 : ∑ k, j (y k) • x k ∈ Submodule.span (LeafSeriesFractionField 0 CC)
          (Set.range (Fin.cons L.dK x : Fin (m + 1) → Fin M.R → LeafSeriesFractionField 0 CC)) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.succ, rfl⟩)
      have h3 := Submodule.add_mem _ h1 h2
      rw [sub_add_cancel] at h3
      exact h3
  subst hm
  refine ⟨x, hx, hli, fun ψ hψ => ?_⟩
  obtain ⟨y, hy⟩ := hsp ψ hψ
  exact ⟨fun k => y k, fun k => (y k).2, hy⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
