import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.RegularPoints
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Path
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GaloisLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open RankInduction₂ IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔶 𝔷 𝔰 𝔭 I I' : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K}
attribute [instance] Path.ring Path.dom Path.normal Path.ring' Path.dom'

theorem nice_under (h : RankInduction₂.Nice I 𝔷 𝔶) (q : 𝔭.IsPrime) (ge : I' ≤ 𝔭) (le : 𝔭 ≤ 𝔷) : RankInduction₂.Nice I' 𝔭 𝔶 :=
  ⟨q, ge, le.trans h.le, fun v _ _ ne => (h.avoids v ne).imp fun _ => mt (@le _)⟩

theorem at_sheet (U : IsUnobstructed₃ 𝔶 S) : Cond.At {} 𝔶 := ⟨⟨nofun, nofun⟩, Ideal.span_le.2 fun _ h => U.ge <| FlaggedLoci.mem_core <| by
  cases h <;> try contradiction
  case cut a => obtain ⟨_, m, -⟩ := a; exact False.elim m
  exacts [.w, .tri _ _ _ _ ‹_›, .chr .., .tors _ _ _ ‹_›]⟩

theorem all_level (l : S ≤ T) : 𝔠.all O n T ≤ 𝔠.all O n S := sup_le_sup_right (sols_anti l) _

theorem all_fibre (h : 𝔠.all O n S ≤ 𝔷) (e : 𝔰.comap (toLoc O D.K n) = 𝔷.comap (toLoc O D.K n)) (s : sols O n T ≤ 𝔰) : 𝔠.all O n T ≤ 𝔰 := by
  rw [Cond.all, sup_le_iff, ← map_toLoc, ← Cond.map_ideal, Ideal.map_le_iff_le_comap] at h ⊢
  exact ⟨s, e ▸ h.2⟩

theorem sheet_le (U : IsUnobstructed₃ 𝔶 S) (N : RankInduction₂.Nice (Cond.locus {} 𝔶 S) 𝔷 𝔶) (q : 𝔭.IsPrime) (ge : Cond.all O n {} S ≤ 𝔭) (le : 𝔭 ≤ 𝔷) : Cond.locus {} 𝔶 S ≤ 𝔭 :=
  (U.sat_eq (at_sheet U) N).ge.trans (EF.sat_le q ge le)

theorem w_hecke (h : 𝔠.all O n S ≤ 𝔭) : (uT O D.K n).w ∈ RankInduction₂.hecke 𝔭 := by
  rw [RankInduction₂.hecke, Ideal.mem_comap, show data O D.K n (uT O D.K n).w = (uS O D.K n).w from congrArg (·.w) (map_data (O := O) (F := D.K) (n := n))]
  exact h (Ideal.mem_sup_right (Ideal.subset_span .w))

theorem char_hecke (q : 𝔭.IsPrime) (h : (p : 𝒰 O D.K n) ∉ 𝔭) (m : ℕ) (k : (m : 𝕋 O D.K n) ∈ RankInduction₂.hecke 𝔭) : m = 0 := by
  have : (m : O) ∈ 𝔭.under O := by simpa [RankInduction₂.hecke] using k
  by_cases z : 𝔭.under O = ⊥
  · simpa [z] using this
  · exact (h (by simpa using (eq_maximalIdeal (IsPrime.to_maximal_ideal z)).ge (IsScal.p_mem (O := O)))).elim

theorem ChainAt.weak (h : ChainAt S S.IsLink 𝔰) : ChainAt S (WeakLink S) 𝔰 :=
  ⟨h.prime, h.sol, h.w, h.t, h.chr, h.chain.imp fun _ x => ⟨x.1, x.2.1, fun i k => (x.2.2 i k).imp_left fun l e =>
    ⟨(l e).zeta_mem, (l e).zeta'_mem, fun a b m => (l e).smooth a b 0 1 (by simpa only [zero_mul, add_zero] using m)⟩⟩⟩

theorem chain_of_seed (h : Purity₃.Seed b 𝔶 S 𝔰) : ChainAt S S.IsLink 𝔰 := by
  have m {r} (e) : r ∈ 𝔰 := h.ge (Ideal.mem_sup_right (Ideal.subset_span e))
  obtain ⟨x, a, s, c, -⟩ := (h.seed 0 0).seed
  refine ⟨h.prime, le_sup_left.trans h.ge, m .w, (h.seed 0 0).t, fun _ _ _ => m (.chr ..), x, a, s.eis_le, fun i k => ⟨fun e => ?_, fun l z => ?_⟩⟩ <;>
    obtain ⟨j, -, link, un⟩ := s.seed k (by omega)
  · rwa [un i (by omega) (c i k e)]
  · obtain ⟨i', e⟩ : ∃ i' : Fin (n + 1), i'.1 + 1 = k := ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩
    have := (un i (by omega) z).trans (un i' (by omega) (c _ _ e)).symm
    omega

theorem eventually_high_isLevel_isDeep_unob (y : IsBase A 𝔶) : ∀ᶠ S in high A, (D.IsLevel A.set S ∧ S.IsDeep) ∧ IsUnobstructed₃ 𝔶 S := high_le (far_isLevel.and y.eventually_isUnobstructed)

theorem diag_seed (y : IsBase A 𝔶) (σ : CharacterOrdering D n) (a : (σ.blk b).At 𝔶) : ∀ᶠ S in high A, ∃ 𝔰, RankInduction₂.Nice ((σ.blk b).diag.locus 𝔶 S) 𝔰 𝔶 ∧ ChainAt S S.IsLink 𝔰 := by
  obtain ⟨S, ⟨lv, -⟩, U⟩ := (eventually_high_isLevel_isDeep_unob y).exists
  obtain ⟨wt, e⟩ : ∃ wt, σ.blk b = { wt } := ⟨_, rfl⟩
  rw [e] at a ⊢
  let 𝔡 : Cond D.K := .diag { wt, zero := .univ, modp := True }
  have a₀ : 𝔡.At 𝔶 := ⟨⟨a.gap, nofun⟩, Ideal.span_le.2 fun _ h => by
    cases h <;> try contradiction
    case wt x y => exact a.le (Ideal.subset_span (.wt _ _ _ _ x y))
    all_goals refine U.ge (FlaggedLoci.mem_core ?_)
    exacts [.w, .tri _ _ _ _ ‹_›, .chr .., .tors _ _ _ ‹_›, .zero _ ‹_›, .cut _ _ _ _ ‹_›, .modp _ ‹_› ‹_›]⟩
  have le (𝔠 : Cond D.K) (w : ∀ v i h, 𝔠.wt v i = some h → wt v i = some h) (t : ∀ v, v ∉ 𝔠.tie) : 𝔠.all O n S ≤ 𝔡.locus 𝔶 S :=
    (U.nice a₀).ge.trans' (sup_le_sup_left (Ideal.span_mono fun _ h => by
      cases h
      exacts [.w, .tri _ _ _ _ ‹_›, .chr .., .tors _ _ _ ‹_›, .wt _ _ _ _ (w _ _ _ ‹_›) ‹_›, .zero _ trivial, .cut _ _ _ _ (‹Across _ _ _›.imp fun _ h => ⟨trivial, h.2⟩),
        (t _ ‹_›).elim, (t _ ‹_›).elim, .modp _ trivial ‹_›]) _)
  have N := U.nice a₀
  have l := le (.diag { wt }) (fun _ _ _ => id) nofun
  filter_upwards [exists_seed y lv (nice_under N N.prime (le _ nofun nofun) le_rfl), eventually_high_isLevel_isDeep_unob y] with T ⟨𝔰, l', e, c⟩ ⟨_, U'⟩
  exact ⟨𝔰, nice_under N c.prime ((U'.locus_le_diag (𝔠 := .diag { wt }) ⟨⟨a.gap, nofun⟩, le_sup_right.trans (l.trans N.le)⟩).trans
    (EF.sat_le c.prime (all_fibre l e c.sol) (l'.trans N.le))) l', c⟩

theorem coll_path (y : IsBase A 𝔶) (σ : CharacterOrdering D n) {v} {j : Fin n} (h : (σ.blk b).IsStep v j) : ∃ (I 𝔷 S : _) (γ : Path I 𝔷 𝔶 S), 𝔷 ≤ 𝔶 ∧ ∀ᶠ T in high A,
    S ≤ T ∧ (σ.blk b).coll v j 𝔶 T ≤ I ∧ ChainAt T (WeakLink T) 𝔷 ∧ ∃ 𝔰 ≤ γ.x.1.comap γ.π', Cond.all O n {} T ≤ 𝔰 ∧ ChainAt T T.IsLink 𝔰 := by
  obtain ⟨S₀, ⟨lv, -⟩, U⟩ := (eventually_high_isLevel_isDeep_unob y).exists
  obtain ⟨𝔷₀, _, ge, le, cr, path⟩ := exists_path σ h U
  obtain ⟨𝔷, l, e, good⟩ := exists_good y lv ge le cr
  obtain ⟨S, c, ⟨lv, -⟩, U⟩ := (good.and (eventually_high_isLevel_isDeep_unob y)).exists
  obtain ⟨γ⟩ := path S U 𝔷 (l.trans le) c.prime c.sol e
  refine ⟨_, _, _, γ, l.trans le, ?_⟩
  filter_upwards [good, high_le (far_ge lv), exists_seed y lv γ.seed] with T c l ⟨𝔰, l', e, c'⟩
  exact ⟨l, Ideal.span_mono fun r ⟨u, n, m⟩ => ⟨u, n, sup_le_sup_right (all_level l) _ m⟩, c, 𝔰, l', all_fibre ((Purity₃.sheet_le_all _).trans γ.seed.ge) e c'.sol, c'⟩

end ArtinAllFields.EF.Sh.AutomorphicLocus
