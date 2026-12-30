import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ZpExtensions
open ComplementsTheory
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A WeilGroupLocal.R Topology in
theorem ArtinSoluble.CFT0.exists_hilbert (k : Fld) [NumberField k] : ∃ N : Subgroup G, IsOpen (N : Set G) ∧
    ∀ (Z : Type) [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (θ : Gal k →* Z), Continuous θ →
      (∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → ∀ g : Gal k, g.1 ∈ Ine P → θ g = 1) → ∀ g : Gal k, g.1 ∈ N → θ g = 1 := by
  let Q : Subgroup (IdeleGroup₂ k) := (powMonoidHom 2).range.comap (MonoidHom.fst _ _)
  have hQ : IsOpen (Q : Set (IdeleGroup₂ k)) := by
    have : ∀ᶠ a : IdeleGroup₂ k in 𝓝 1, ∀ w, 0 < (a.1.1 w).1 := Filter.eventually_all.2 fun w =>
      (isOpen_lt continuous_const (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.fst))).mem_nhds
        (zero_lt_one' ℝ)
    refine Q.isOpen_of_mem_nhds (g := 1) (this.mono fun a h => ?_)
    choose z hz using fun w => IsAlgClosed.exists_pow_nat_eq (a.1.2 w).1 two_pos
    exact ⟨(fun w => .mk0 _ (Real.sqrt_pos.2 (h w)).ne', fun w => .mk0 (z w) fun e => (a.1.2 w).ne_zero (by simp [← hz, e])),
      Prod.ext (funext fun w => Units.ext (Real.sq_sqrt (h w).le)) (funext fun w => Units.ext (hz w))⟩
  let H := (principalIdele₃ k).range ⊔ UnitIdelesOutside ∅ ⊓ Q
  have hH : IsOpen (H : Set (IdeleGroup₂ k)) := Subgroup.isOpen_mono le_sup_right ((isOpen_unitIdelesOutside ∅).inter hQ)
  have := IdelicClassFields.B.fin_idx hH le_sup_left
  obtain ⟨χ, N, hN, e1, -, e2, -⟩ := exists_gal (k := k) (A := IdeleGroup₂ k ⧸ H) (hecke' IdelicClassFields.classFieldTheoryStatements_holds WeilGroupLocal.weil) (QuotientGroup.mk' H)
    (by rwa [QuotientGroup.ker_mk']) fun u => (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨u, rfl⟩)
  refine ⟨_, isOpen_Gal N, fun Z _ _ _ _ θ h u g hg => ?_⟩
  obtain ⟨F, hF, -, e⟩ := hecke_lift h
  have c : Continuous (WeilGroupLocal.hecke k θ) := (hF.comp (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k).1).inv.congr fun a => (e a).symm
  have le : H ≤ (WeilGroupLocal.hecke k θ).ker := by
    refine sup_le ?_ fun a ⟨ha, x, (hx : x ^ 2 = a.1)⟩ => mem_of_loc (isClosed_eq c continuous_const) ?_ fun v => ?_
    · rintro _ ⟨x, rfl⟩; simp [e, (IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1]
    · have := hecke_sq IdelicClassFields.classFieldTheoryStatements_holds.gr k h x
      rwa [← map_pow, Prod.pow_mk, hx, one_pow] at this
    obtain ⟨P, hP, ho⟩ := exists_over k v
    obtain ⟨g, hg, e⟩ := inertiaReciprocity_surjective₂ v P hP ho ⟨evI v a, mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 ha v id)⟩
    have := hecke_inertiaReciprocity₂ h v P hP ho g hg
    rwa [e, u P hP g hg] at this
  obtain ⟨a, ha⟩ := GaloisLiftingCohomology.GaloisCohomology.IdelicGaloisModules.phi_onto g
  have : WeilGroupLocal.hecke k θ a = 1 := le ((QuotientGroup.eq_one_iff _).1 ((e2 a g ha).trans (by rw [e1 g hg, inv_one])))
  simpa [hecke_spec h a g ha] using this

namespace ArtinSoluble.PoitouTate₃

theorem hilbert_finite {L : Subgroup GQ} (hL : IsOpen (L : Set GQ)) : ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧
    ∀ W : Subgroup GQ, IsOpen (W : Set GQ) → W ≤ L → (∀ a ∈ L, ∀ b ∈ L, a * b * a⁻¹ * b⁻¹ ∈ W) →
      (∀ w : QPlace, w.I ⊓ L ≤ W) → N ≤ W := by
  obtain ⟨N, hN, h⟩ : ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧
      ∀ (Z : Type) [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (θ : L →* Z), Continuous θ →
        (∀ (w : QPlace) (g : L), g.1 ∈ w.I → θ g = 1) → ∀ g : L, g.1 ∈ N → θ g = 1 := by
    obtain ⟨M, _, rfl⟩ := GQ.exists_field hL
    have := FrobeniusInertiaGalois₂.nf M
    obtain ⟨N, hN, h⟩ := CFT0.exists_hilbert M
    exact ⟨N, hN, fun Z _ _ _ _ θ c u => h Z θ c fun P hP => u ⟨P, hP⟩⟩
  refine ⟨N ⊓ L, hN.inter hL, fun W hW _ ab u g hg => ?_⟩
  have : (W.subgroupOf L).Normal := ⟨fun n hn a => by
    have := W.mul_mem (ab a a.2 n n.2) (Subgroup.mem_subgroupOf.1 hn)
    rwa [inv_mul_cancel_right] at this⟩
  let _ : CommGroup (L ⧸ W.subgroupOf L) := CommGroup.mk fun a b => a.induction_on fun a => b.induction_on fun b =>
    commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff (a * b * a⁻¹ * b⁻¹)).2 (ab a a.2 b b.2))
  have := QuotientGroup.discreteTopology (N := W.subgroupOf L) (hW.preimage continuous_subtype_val)
  exact (QuotientGroup.eq_one_iff (N := W.subgroupOf L) ⟨g, hg.2⟩).1 (@h (L ⧸ W.subgroupOf L) _ _
    (QuotientGroup.instIsTopologicalGroup _) _ (QuotientGroup.mk' _) continuous_quot_mk
    (fun w x hx => (QuotientGroup.eq_one_iff _).2 (u w ⟨hx, x.2⟩)) ⟨g, hg.2⟩ hg.1)

end ArtinSoluble.PoitouTate₃
