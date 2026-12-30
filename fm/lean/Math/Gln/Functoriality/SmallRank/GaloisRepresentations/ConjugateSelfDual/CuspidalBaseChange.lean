import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.SupercuspidalComponents
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.SupercuspidalBaseChange
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem card_le_bind {α β : Type*} (s : Multiset α) (f : α → Multiset β) (h : ∀ a ∈ s, f a ≠ 0) :
    Multiset.card s ≤ Multiset.card (s.bind f) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.card_add, Multiset.card_cons]
    have h1 : 1 ≤ Multiset.card (f a) :=
      Nat.one_le_iff_ne_zero.2 (by rw [Ne, Multiset.card_eq_zero]; exact h a (Multiset.mem_cons_self a s))
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    omega

variable {k k' : Fld} [NumberField k] [NumberField k'] {N : ℕ}

theorem unit_one {π : Cusp k (Fin N)} (hN : 0 < N) (u : π.Unitary) : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π hN} :=
  fun p hp => by rw [Multiset.mem_singleton.1 hp]; exact u

theorem isobaricSupport_singleton₃ (π : Cusp k (Fin N)) (hN : 0 < N) (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.isobaricSupport {AutomorphicTensorProduct.cf π hN} v = supp (AutomorphicTensorProduct.localComponentClass π v) := by
  simp [AutomorphicTensorProduct.isobaricSupport]

theorem rank_one (π : Cusp k (Fin N)) (hN : 0 < N) : AutomorphicTensorProduct.rank {AutomorphicTensorProduct.cf π hN} = N := by
  simp [AutomorphicTensorProduct.rank]

theorem card_isobaricSupport_eq_one_of_split (F : AutomorphicTensorProduct.Fl) [IsCMField k] [IsCMField k'] {d : ℕ} {t σ η} (c : CycExt k k' d t σ η) (hd : d.Prime)
    {π : Cusp k (Fin N)} (hN : 0 < N) {s : AutomorphicTensorProduct.Pl k} (cs : Cu (AutomorphicTensorProduct.localComponentClass π s)) (w : AutomorphicTensorProduct.Pl k') (hw : AutomorphicTensorProduct.und c.le w = s)
    (hs : AutomorphicTensorProduct.SplitIn c.le s) (A' : AutomorphicTensorProduct.Isob k') (e : BaseChangeAndInduction.IsExactAtSplitPlaces c.le {AutomorphicTensorProduct.cf π hN} A') :
    Multiset.card (AutomorphicTensorProduct.isobaricSupport A' w) = 1 := by
  obtain ⟨-, -, -, -, -, hq, -⟩ := F.places k k' d t σ η c hd s
  obtain ⟨-, ex⟩ := (hq w hw).2.2.2 hs
  obtain ⟨g, hg⟩ := ex
  rw [e s w g hg, isobaricSupport_singleton₃, cs.supp]
  simp

theorem exists_cuspidal_baseChange (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) [IsCMField k] [IsCMField k'] {d : ℕ} {t σ η} (c : CycExt k k' d t σ η)
    (hd : d.Prime) (hu : AutomorphicTensorProduct.IsUnramifiedCMField k) (hu' : AutomorphicTensorProduct.IsUnramifiedCMField k') {π : Cusp k (Fin N)} (hN : 0 < N) (un : π.Unitary)
    {s : AutomorphicTensorProduct.Pl k} (cs : Cu (AutomorphicTensorProduct.localComponentClass π s)) (hs : AutomorphicTensorProduct.SplitIn c.le s) :
    ∃ π' : Cusp k' (Fin N), π'.Unitary ∧ AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN} ∧
      BaseChangeAndInduction.IsExactAtSplitPlaces c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN} := by
  obtain ⟨A', uA, wA, eA⟩ := I.bc k k' d t σ η c hd hu hu' {AutomorphicTensorProduct.cf π hN} (unit_one hN un)
  obtain ⟨w, hw⟩ := AutomorphicTensorProduct.exists_placeUnder_eq c.le s
  have h1 := card_isobaricSupport_eq_one_of_split F c hd hN cs w hw hs A' eA
  have hr : AutomorphicTensorProduct.rank A' = N := by
    rw [((I.wops k k' c.le {AutomorphicTensorProduct.cf π hN} 0 A' 0).2 wA).2.1, rank_one]
  have hc : Multiset.card A' ≤ 1 := by
    rw [← h1]
    exact card_le_bind A' (fun b : AutomorphicTensorProduct.CF k' => supp (AutomorphicTensorProduct.localComponentClass b.f w)) fun b _ => supp_ne I.glob b.f w b.2
  have hc1 : Multiset.card A' = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h
    · rw [Multiset.card_eq_zero.1 h] at hr; simp [AutomorphicTensorProduct.rank] at hr; omega
    · exact h
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 hc1
  have hb : b.rk = N := by simpa [AutomorphicTensorProduct.rank] using hr
  obtain ⟨⟨n, f⟩, hn⟩ := b
  change n = N at hb
  subst hb
  exact ⟨f, uA _ (Multiset.mem_singleton_self _), wA, eA⟩

end UnitarySimilitudeShimura.SupercuspidalBaseChange
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.SupercuspidalBaseChange
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

variable {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {N : ℕ}
  {d : ℕ} {t : _} {σ : _} {η : _} (c : CycExt k k' d t σ η)
  {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)}

theorem natCast_mem_under_asIdeal {l : ℕ} {w : AutomorphicTensorProduct.Pl k'} (h : (l : 𝓞 k') ∈ w.asIdeal) : (l : 𝓞 k) ∈ (AutomorphicTensorProduct.und c.le w).asIdeal := by
  rw [AutomorphicTensorProduct.mem_below, map_natCast]; exact h

theorem sph_of (I : AutomorphicTensorProduct.In) (hd : d.Prime) (hu : AutomorphicTensorProduct.IsUnramifiedCMField k) (hu' : AutomorphicTensorProduct.IsUnramifiedCMField k') (hN : 0 < N) (un : π.Unitary)
    (un' : π'.Unitary) (wb : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) (w : AutomorphicTensorProduct.Pl k')
    (h : AutomorphicTensorProduct.Split (AutomorphicTensorProduct.und c.le w) ∨ (π.loc (AutomorphicTensorProduct.und c.le w)).Sph) : AutomorphicTensorProduct.Split w ∨ (π'.loc w).Sph := by
  rcases h with h | h
  · exact Or.inl (AutomorphicTensorProduct.split_of_split_placeBelow c.le w h)
  · right
    have := ((((I.locS k k' d t σ η c hd hu hu' _ _ (unit_one hN un) (unit_one hN un')).2 wb).2 w).1
      (fun p hp => by rw [Multiset.mem_singleton.1 hp]; exact h)).1
    exact this _ (Multiset.mem_singleton_self _)

theorem scAt_of (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (hd : d.Prime) (hN : 0 < N) {l : ℕ}
    (eb : BaseChangeAndInduction.IsExactAtSplitPlaces c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) (w : AutomorphicTensorProduct.Pl k') (h : ScAt π l (AutomorphicTensorProduct.und c.le w))
    (hs : AutomorphicTensorProduct.SplitIn c.le (AutomorphicTensorProduct.und c.le w)) : ScAt π' l w := by
  refine ⟨AutomorphicTensorProduct.split_of_split_placeBelow c.le w h.1, supercuspidal_of_cuspidal_class I.glob hN (cuspidal_class_of_card_supp_eq_one I.glob hN ?_), fun hl => h.2.2 (natCast_mem_under_asIdeal c hl)⟩
  rw [← isobaricSupport_singleton₃ π' hN w]
  exact card_isobaricSupport_eq_one_of_split F c hd hN (cuspidal_class_of_supercuspidal h.2.1) w rfl hs _ eb

theorem wt_of (I : AutomorphicTensorProduct.In) (hd : d.Prime) (hN : 0 < N) (un : π.Unitary) (un' : π'.Unitary)
    (wb : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) {a : (k →+* ℂ) → Fin N → ℤ} (h : π.Wt a) :
    π'.Wt fun φ => a (φ.comp (incl c.le)) := by
  intro φ
  refine ⟨(h _).1, ?_⟩
  have e := I.arch.2 k k' d t σ η c hd inferInstance _ _ (unit_one hN un) (unit_one hN un') wb φ
  simp only [BaseChangeAndInduction.pE, Multiset.singleton_bind] at e
  rw [(I.arch.1 k' N π' π' hN un' un').2.2 φ, e, ← (I.arch.1 k N π π hN un un).2.2, (h _).2]

theorem conjugateSelfDual_of_weakBaseChange (I : AutomorphicTensorProduct.In) (hN : 0 < N) (un' : π'.Unitary)
    (wb : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN})
    (h : π.cj (IsCMField.complexConj k).toRingEquiv = π.dual) :
    π'.cj (IsCMField.complexConj k').toRingEquiv = π'.dual := by
  have W := (I.wops k k' c.le {AutomorphicTensorProduct.cf π hN} 0 {AutomorphicTensorProduct.cf π' hN} 0).2 wb
  have h1 := W.2.2.2.2.1 (IsCMField.complexConj k).toRingEquiv (IsCMField.complexConj k').toRingEquiv
    (fun a => by simpa using AutomorphicTensorProduct.conj_incl c.le a)
  have h2 := W.2.2.1
  have ec : BaseChangeAndInduction.cjI (IsCMField.complexConj k).toRingEquiv {AutomorphicTensorProduct.cf π hN} = AutomorphicTensorProduct.dualI {AutomorphicTensorProduct.cf π hN} := by
    simp [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.dualI, h]
  rw [ec] at h1
  have E := I.smo k' _ _ (fun p hp => by
      simp only [BaseChangeAndInduction.cjI, Multiset.map_singleton, Multiset.mem_singleton] at hp
      rw [hp]; exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary un' _)
    (fun p hp => by
      simp only [AutomorphicTensorProduct.dualI, Multiset.map_singleton, Multiset.mem_singleton] at hp
      rw [hp]; exact un'.dual)
    ((h1.and h2).mono fun w e => e.1.trans e.2.symm)
  simp only [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton, Multiset.singleton_inj] at E
  have E2 := congrArg Subtype.val E
  simp only [AutomorphicTensorProduct.cf] at E2
  exact eq_of_heq (Sigma.mk.inj_iff.1 E2).2

end UnitarySimilitudeShimura.SupercuspidalBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement SupercuspidalBaseChange

theorem baseChangePreservesAdmissible_holds (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) : BaseChangePreservesAdmissible := by
  intro k E₀ _ _ N π l h
  have hN : 0 < N := lt_trans one_pos h.one
  have un : π.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC h.ra
  refine ⟨un, ?_, ?_⟩
  · obtain ⟨s0, -⟩ := h.sc
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ev⟩ := I.glob k N π s0 hN
    exact (Filter.eventually_cofinite.1 ev).subset fun s hs => not_sph I.glob h.one (cuspidal_class_of_supercuspidal hs.2.1)
  · intro k' E₁ _ _ d t σ η c hd hb hu' ⟨s, hs, hsp⟩
    obtain ⟨π', un', wb, eb⟩ := exists_cuspidal_baseChange I F c hd h.unr hu' hN un (cuspidal_class_of_supercuspidal hs.2.1) hsp
    have wt0 : π.Wt 0 → π'.Wt 0 := fun hw => wt_of c I hd hN un un' wb hw
    have sc' := scAt_of c I F hd hN (l := l) eb
    obtain ⟨w, hw⟩ := AutomorphicTensorProduct.exists_placeUnder_eq c.le s
    obtain ⟨a, ha⟩ := h.ra.1
    refine ⟨π', ⟨hb, hu', h.odd, h.one, ⟨⟨_, wt_of c I hd hN un un' wb ha⟩, conjugateSelfDual_of_weakBaseChange c I hN un' wb h.ra.2⟩,
      fun w => sph_of c I hd h.unr hu' hN un un' wb w (h.sph _), ⟨w, sc' w (hw ▸ hs) (hw ▸ hsp)⟩,
      h.wt.imp wt0 fun hl w hw => AutomorphicTensorProduct.split_of_split_placeBelow c.le w (hl _ (natCast_mem_under_asIdeal c hw))⟩, wt0, wb, sc'⟩

end UnitarySimilitudeShimura
end
end
