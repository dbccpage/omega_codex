import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem nf_add {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k}
    {d : Derivation k E E} {r : F → E} (na : IsNonarchimedean v) (re : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) {a b c : F} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (vb : v b ≤ 1) (vc : v c ≤ 1) (h : v (a - b - c) < 1) : r a = r b + r c := by
  have hδ : a - b - c ∈ L := L.sub_mem (L.sub_mem ha hb) hc
  have hs : b + c ∈ L := L.add_mem hb hc
  have vs : v (b + c) ≤ 1 := (na b c).trans (max_le vb vc)
  have e : r a = r ((a - b - c) + (b + c)) := congrArg r (by ring)
  rw [e, (re.1 _ hδ _ hs h.le vs).1, ((re.1 _ hδ _ hs h.le vs).2.2.1).2 h, zero_add, (re.1 _ hb _ hc vb vc).1]
theorem nf_of (_ : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (_ : LayersOverTameLayer) (_ : InertiaProPTameLayersGood) (_ : ClassesAndPairing) (ml : FormsModP) (v1 : V1) (v2 : V2) (v3 : V3) (v4 : V4) : NextLayerLatticeEmbeds := by
  intro p _ X ζ U hζ hU k _ ρ hρ nt
  filter_upwards [v1 p X ζ U hζ hU k ρ hρ nt, v2 p X ζ U hζ hU k ρ hρ nt, v3 p X ζ U hζ hU k ρ hρ nt, eventually_gt_atTop p] with l a1 a2 a3 lp pl K N₁ Λ₀ V h kk la eV
  subst eV
  obtain ⟨oV, ri, -⟩ := ly p X U.toOpenSubgroup l _ pl.ne_zero rfl
  have nV : (Lw U.toSubgroup l).Normal := normal_levelKernel
  let V' : OpenNormalSubgroup X.P := ⟨⟨Lw U.toSubgroup l, oV⟩, nV⟩
  have hV' : ¬ p ∣ V'.toSubgroup.index := by
    show ¬ p ∣ (Lw U.toSubgroup l).index
    rw [← Subgroup.relIndex_mul_index h]
    intro dv
    rcases (Nat.Prime.dvd_mul Fact.out).1 dv with dv | dv
    · rw [ri] at dv
      exact lp.ne ((Nat.prime_dvd_prime_iff_eq Fact.out pl).1 ((Fact.out : p.Prime).dvd_of_dvd_pow dv))
    · exact hU dv
  have up := (a1 pl {H | NoNewExactForm X U.toSubgroup (Lw U.toSubgroup l) l H} fun H h => h.1).1
  obtain ⟨Λ, la', rs, ex⟩ := v4 p X ζ V' hζ hV' K N₁ U h Λ₀ _ kk la up (a2 pl)
  refine ⟨Λ, la', ?_, rs⟩
  intro Y d r Kd re kn
  have m := fun E hE => ml p X ζ V' hζ hV' k ρ hρ (Lw U.toSubgroup l) le_rfl E hE
  have hΛ : ∀ E ∈ Λ, E ∈ HomClassModule p := fun E hE => la'.1.1 hE
  have ad : ∀ E ∈ HomClassModule p, ∀ E' ∈ HomClassModule p, ∀ ξ ξ' ξ'', IsFormOfClassModP X ζ _ E ξ → IsFormOfClassModP X ζ _ E' ξ' → IsFormOfClassModP X ζ _ (E - E') ξ'' → r ξ = r ξ' + r ξ'' := fun E hE E' hE' ξ ξ' ξ'' a b c =>
    nf_add X.gd.1 re ((m E hE).2 ξ a).1 ((m E' hE').2 ξ' b).1 ((m _ (Submodule.sub_mem _ hE hE')).2 ξ'' c).1 ((m E' hE').2 ξ' b).2.1 ((m _ (Submodule.sub_mem _ hE hE')).2 ξ'' c).2.1 (((m E hE).2 ξ a).2.2.2.1 E' ξ' ξ'' b c)
  have sm : ∀ E ∈ HomClassModule p, ∀ ξ, IsFormOfClassModP X ζ _ E ξ → (∀ d, d.1 ∈ X.TowerInertiaSet X.v → (p : ℤ_[p]) ∣ E d) → r ξ = 0 := fun E hE ξ a b =>
    ((re.1 _ ((m E hE).2 ξ a).1 _ ((m E hE).2 ξ a).1 ((m E hE).2 ξ a).2.1 ((m E hE).2 ξ a).2.1).2.2.1).2 (((m E hE).2 ξ a).2.2.1 b)
  obtain ⟨ξ0, h0⟩ := (m 0 (Submodule.zero_mem _)).1
  have r0 : r ξ0 = 0 := sm 0 (Submodule.zero_mem _) ξ0 h0 fun d _ => dvd_zero _
  let M : AddSubgroup Y.F :=
    { carrier := r '' LatticeFormSet X ζ _ Λ
      zero_mem' := ⟨ξ0, ⟨0, Λ.zero_mem, h0⟩, r0⟩
      add_mem' := by
        rintro _ _ ⟨ξ, ⟨E, hE, le⟩, rfl⟩ ⟨ξ', ⟨E', hE', le'⟩, rfl⟩
        obtain ⟨ξs, hs⟩ := (m (E + E') (hΛ _ (Λ.add_mem hE hE'))).1
        exact ⟨ξs, ⟨_, Λ.add_mem hE hE', hs⟩, (ad _ (hΛ _ (Λ.add_mem hE hE')) E' (hΛ _ hE') ξs ξ' ξ hs le' (by rwa [add_sub_cancel_right])).trans (add_comm _ _)⟩
      neg_mem' := by
        rintro _ ⟨ξ, ⟨E, hE, le⟩, rfl⟩
        obtain ⟨ξn, hn⟩ := (m (-E) (hΛ _ (Λ.neg_mem hE))).1
        refine ⟨ξn, ⟨_, Λ.neg_mem hE, hn⟩, ?_⟩
        have := ad 0 (Submodule.zero_mem _) E (hΛ _ hE) ξ0 ξ ξn h0 le (by rwa [zero_sub])
        rw [r0] at this
        exact (neg_eq_of_add_eq_zero_right this.symm).symm }
  refine ⟨M, rfl, ?_, ?_⟩
  · rintro _ ⟨ξ, ⟨E, hE, le⟩, rfl⟩
    exact ((m E (hΛ _ hE)).2 ξ le).2.2.2.2.2.2 Y d r Kd re kn
  · have sub : Submodule.span k (r '' LatticeFormSet X ζ _ (ClassSubmoduleOfSubgroups X U.toSubgroup (Lw U.toSubgroup l) l {H | NoNewExactForm X U.toSubgroup (Lw U.toSubgroup l) l H})) ≤ Submodule.span k (M : Set Y.F) := Submodule.span_mono (by
      rintro _ ⟨ξ, ⟨E, hE, le⟩, rfl⟩
      obtain ⟨E', hE', eq⟩ := ex E hE
      obtain ⟨ξ', h'⟩ := (m E' (hΛ _ hE')).1
      obtain ⟨ξ'', h''⟩ := (m (E - E') (Submodule.sub_mem _ (up.1 hE) (hΛ _ hE'))).1
      refine ⟨ξ', ⟨E', hE', h'⟩, ?_⟩
      rw [ad E (up.1 hE) E' (hΛ _ hE') ξ ξ' ξ'' le h' h'', sm _ (Submodule.sub_mem _ (up.1 hE) (hΛ _ hE')) ξ'' h'' fun d hd => by rw [Pi.sub_apply, eq d hd, sub_self]; exact dvd_zero _, add_zero])
    exact fun P Q => let ⟨⟨f, a, b⟩, ⟨f', a', b'⟩⟩ := a3 pl Y d r Kd re kn P Q; ⟨⟨f, sub a, b⟩, ⟨f', sub a', b'⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
