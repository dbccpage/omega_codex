import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.ClassUpToUnit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical Topology
def DescentWithChain : Prop := ForAllSurfaceAutomorphismSubgroups fun p _ Q _ _ _ P => ∀ S : Set (Subgroup Q × Q × ℕ), S.Nonempty → (∀ U t a, (U, t, a) ∈ S → IsOpen (U : Set Q) ∧ t ∈ U ∧ (∃ l : Q → ℤ_[p], IsZeroExtendedHom U l ∧ l t ≠ 0) ∧ HomologyLineHasFiniteOrbit p P U t ∧
  ∀ f : Q → ZMod p, IsZeroExtendedHom U f → f ≠ 0 → f t = 0 → ∃ (U' : _) (t' : _) (a' : _) (c : ℤ_[p]), (U', t', a') ∈ S ∧ (∀ y, y ∈ U' ↔ y ∈ U ∧ f y = 0) ∧ c ≠ 0 ∧ a' + c.valuation ≤ a ∧ ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → l t' = c * l t) → ∃ x, HoldsForPowersOnAllLayers p P x ∧
    ∀ O, IsOpenCharacteristicSubgroup O → ∃ U t a, (U, t, a) ∈ S ∧ x ∈ dsK p U t ∧ ∀ q ∈ U, ∃ j : ℤ, (x ^ j)⁻¹ * q ∈ O
def LevelFamilyChain : Prop := ForAllSurfaceAutomorphismSubgroups fun p _ Q _ _ _ P => ∀ (U₀ : Subgroup Q) (J L : ∀ U : Subgroup Q, Set (Set (Pt p U))), IsOpenCharacteristicSubgroup U₀ → (∀ U ≤ U₀, IsOpen (U : Set Q) → (J U).Finite ∧ (∀ S ∈ J U, IsPrimeDivisorOfDisc S ∧ ∀ k : U →* U, ⇑k ∈ rs P U → (·.comp k) '' S ∈ J U) ∧
  L U ⊆ J U ∧ J2 U J ∧ J4 U L ∧ J5 U L) → (∃ S ∈ L U₀, 1 ∈ S) → ∃ x, HoldsForPowersOnAllLayers p P x ∧ ∀ O, IsOpenCharacteristicSubgroup O → ∃ U ≤ U₀, ∃ t : U, IsOpen (U : Set Q) ∧ characterWall t 1 ∈ L U ∧ x ∈ dsK p U t ∧
    (∀ q ∈ U, ∃ j : ℤ, (x ^ j)⁻¹ * q ∈ O) ∧ ∀ y, (∀ ψ ∈ characterWall (p := p) t 1, ψ y = 1) → ∃ c, ∀ b : Q → ℤ_[p], IsZeroExtendedHom U b → b y = c * b t
theorem descentWithChain_holds : DescentWithChain := by
  intro p hp Q _ _ _ _ _ _ g a b G p2 pp sf cG hG P _ cP S ne hS
  obtain ⟨⟨U₀, t₀, a₀⟩, m₀, mn⟩ := (measure fun s : Subgroup Q × Q × ℕ => s.2.2).wf.has_min S ne
  let T := {s : Subgroup Q × Q // (s.1, s.2, a₀) ∈ S}
  have st : ∀ (O : Subgroup Q) (s : T), ∃ s' : T, dsK p s'.1.1 s'.1.2 ⊆ dsK p s.1.1 s.1.2 ∧
      (IsOpenCharacteristicSubgroup O → ∀ y ∈ dsK p s'.1.1 s'.1.2, (∀ q ∈ s'.1.1, ∃ j : ℤ, (y ^ j)⁻¹ * q ∈ O) ∧ ∀ n : ℕ, y ^ n ∈ O → HomologyLineHasFiniteOrbit p P O (y ^ n)) := by
    intro O s
    by_cases cr : IsOpenCharacteristicSubgroup O
    swap
    · exact ⟨s, subset_rfl, fun h => absurd h cr⟩
    have := normal_of_cr₂ cr
    obtain ⟨n, hn⟩ := pp O cr.1 this
    have : O.FiniteIndex := ⟨hn ▸ pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨⟨⟨U, t⟩, m⟩, k, mi⟩ := (InvImage.wf (fun s : T => s.1.1.map (QuotientGroup.mk' O)) wellFounded_lt).has_min
      {s' : T | dsK p s'.1.1 s'.1.2 ⊆ dsK p s.1.1 s.1.2} ⟨s, fun _ h => h⟩
    obtain ⟨o, tU, -, fo, nx⟩ := hS U t a₀ m
    obtain ⟨h, x, χ, uv⟩ := IR.universalStatement_holds p Q g a b G p2 pp sf cG hG U o
    refine ⟨⟨(U, t), m⟩, k, fun _ y hy => (fun g => ⟨g, fun n => fo_pow_of_cyclic_quotient cP o cr hy fo g⟩) (exists_zpow_inv_mul_mem_of_characters o uv.2.1 cr.1 hn tU hy fun f f1 f2 f3 => by_contra fun f0 => ?_)⟩
    obtain ⟨U', t', a', c, m', e, c0, v, r⟩ := nx f f1 f0 f3
    have a1 : ¬ a' < a₀ := mn _ m'
    obtain rfl : a' = a₀ := by omega
    have c1 : ‖c‖ = 1 := by rw [PadicInt.norm_eq_zpow_neg_valuation c0, show c.valuation = 0 by omega]; simp
    obtain ⟨o', tU', -⟩ := hS U' t' _ m'
    have le : U' ≤ U := fun z h => ((e z).1 h).1
    refine mi ⟨(U', t'), m'⟩ ((classUpToUnit_subset_of_le o' le tU' c1 r).trans k) (lt_of_le_not_ge (Subgroup.map_mono le) fun ge => f0 (funext fun z => ?_))
    by_cases zU : z ∈ U
    · obtain ⟨w, w1, w2⟩ := ge ⟨z, zU, rfl⟩
      have := f1.2.2 w (le w1) _ (mul_mem (inv_mem (le w1)) zU)
      rwa [mul_inv_cancel_left, ((e w).1 w1).2, f2 _ (QuotientGroup.eq.1 w2), add_zero] at this
    · exact f1.2.1 z zU
  choose F h1 h2 using st
  obtain ⟨O, hO⟩ := (classUpToUnit_cnt pp sf).exists_eq_range ⟨⊤, isOpen_univ, fun _ _ _ _ => trivial⟩
  let s : ℕ → T := fun n => Nat.rec ⟨(U₀, t₀), m₀⟩ (fun n z => F (O n) z) n
  have cl := fun n => isClosed_classUpToUnit (p := p) (hS _ _ _ (s n).2).1 (s n).1.2
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => dsK p (s n).1.1 (s n).1.2) (fun n => h1 (O n) (s n))
    (fun n => ⟨_, 1, norm_one, (hS _ _ _ (s n).2).2.1, fun _ _ => (one_mul _).symm⟩) (cl 0).isCompact cl
  refine ⟨x, ⟨?_, fun N n cr m => ?_⟩, fun N cr => ?_⟩
  · rintro rfl
    obtain ⟨u, u1, -, u2⟩ := Set.mem_iInter.1 hx 0
    obtain ⟨l, l1, l2⟩ := (hS _ _ _ (s 0).2).2.2.1
    have := u2 l l1
    rw [show l 1 = 0 by simpa using additive_on_subgroup_map_pow₄ l1 (one_mem _) 0] at this
    exact mul_ne_zero (norm_pos_iff.1 (by rw [u1]; exact one_pos)) l2 this.symm
  · obtain ⟨j, rfl⟩ := hO.le cr
    exact (h2 (O j) (s j) cr x (Set.mem_iInter.1 hx (j + 1))).2 n m
  obtain ⟨j, rfl⟩ := hO.le cr
  exact ⟨_, _, _, (s (j + 1)).2, Set.mem_iInter.1 hx (j + 1), (h2 (O j) (s j) cr x (Set.mem_iInter.1 hx (j + 1))).1⟩
end ProPGrothendieck.VirtuallySolubleAction
