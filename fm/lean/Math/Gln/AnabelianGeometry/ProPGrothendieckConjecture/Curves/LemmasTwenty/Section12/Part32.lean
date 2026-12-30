import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Polynomial
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_mem_normalizer_pow_mem_of_lt₃ {p : ℕ} [hp : Fact p.Prime] (Y : ProPGrothendieck.CurveTowers.T.L.Su p) (O O' : Subgroup Y.Q) (h' : IsOpen (O' : Set Y.Q)) (hl : O' < O) :
    ∃ d ∈ O, d ∉ O' ∧ d ∈ Subgroup.normalizer (O' : Set Y.Q) ∧ d ^ p ∈ O' := by
  classical
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h' O'.one_mem
  obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
  have hq : ∀ d : Y.Q, d ^ p ^ e ∈ N.toSubgroup := fun d => he ▸ Subgroup.pow_index_mem N.toSubgroup d
  have : Finite (Y.Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  let π := QuotientGroup.mk' N.toSubgroup
  have hP : IsPGroup p (Y.Q ⧸ N.toSubgroup) := fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨e, (QuotientGroup.eq_one_iff (g ^ p ^ e)).2 (hq g)⟩
  have hk : π.ker ≤ O' := by rw [QuotientGroup.ker_mk']; exact hN
  have m : ∀ d, π d ∈ O'.map π ↔ d ∈ O' := fun d => by
    rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self hk]
  have := (hP.to_subgroup (O.map π)).isNilpotent
  have h1 : (O'.map π).subgroupOf (O.map π) < ⊤ := lt_top_iff_ne_top.2 fun h => hl.not_ge fun d hd =>
    (m d).1 (Subgroup.subgroupOf_eq_top.1 h ⟨d, hd, rfl⟩)
  obtain ⟨⟨_, u, uO, rfl⟩, hu, hu'⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent _ h1)
  have un : u ∈ Subgroup.normalizer (O' : Set Y.Q) := Subgroup.mem_normalizer_iff.2 fun a => by
    by_cases ha : a ∈ O
    · have := Subgroup.mem_normalizer_iff.1 hu ⟨π a, a, ha, rfl⟩
      rw [← m, ← m, map_mul, map_mul, map_inv]
      exact this
    · exact iff_of_false (fun h => ha (hl.le h)) fun h => ha (by
        simpa [mul_assoc] using O.mul_mem (O.mul_mem (O.inv_mem uO) (hl.le h)) uO)
  have h2 : ∃ k, u ^ p ^ k ∈ O' := ⟨e, hN (hq u)⟩
  have h3 : Nat.find h2 ≠ 0 := fun h => hu' ((m u).2 (by simpa [h] using Nat.find_spec h2))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
  have h5 := Nat.find_spec h2
  rw [hk, Nat.pow_succ, pow_mul] at h5
  exact ⟨_, O.pow_mem uO _, Nat.find_min h2 (m := k) (by omega), pow_mem un _, h5⟩

theorem allLocalLayersSmooth_holds : ProPGrothendieck.CurveTowers.T.L.AllLocalLayersSmooth := by
  have s0 := s0_holds
  have nd := kummerNormalForm_of s0
  have st := st_of s0
  have et := et_of s0
  intro p hp Y T v D x _ O hv hc hx _ hi _ _
  refine ⟨section12_lemma6 T D fun a ha => (hx.2.2.2.2 a ha).1, ?_⟩
  have step : ∀ (V : Subgroup Y.Q) d s, IsOpen (V : Set Y.Q) → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V → IsSmoothWithCoordinate v D (fx _ T.af (Subgroup.zpowers d ⊔ V)) s →
      ∃ s, IsSmoothWithCoordinate v D (fx _ T.af V) s := by
    intro V d s hV h hn hd hs
    obtain ⟨ζ, hζ, y, hy, y0, e⟩ := kummer_section12_lemma15 T hV hn hd h
    have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
      rw [section12_lemma19 T, section12_lemma19 T]
      refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
      exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
    obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd hv hc s ζ hs hζ (y ^ p)
      ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
    have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
    have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
    have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
    have e4 := section12_lemma2 T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
    let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
    rcases hη with rfl | ⟨h1, h2, h3⟩
    · exact ⟨s, e4 ▸ et p T.KK v D _ Y.odd hv hc s ζ G (y / g) σ hs hζ hG vG e2 e3 (hi d)⟩
    · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
      obtain ⟨a1, -⟩ := st p T.KK v D _ Y.odd hv hc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
        ⟨hζ, h1, h2, ((s0 p T.KK v D _ Y.odd hv hc s hs).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
      exact ⟨_, a1⟩
  have main : ∀ n, ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → V.index = n → ∃ s, IsSmoothWithCoordinate v D (fx _ T.af V) s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hV hn
      rcases (le_top : V ≤ ⊤).eq_or_lt with rfl | hl
      · exact ⟨x, hx⟩
      obtain ⟨d, -, dV, dn, dp⟩ := ProPGrothendieck.CurveTowers.T.L.exists_mem_normalizer_pow_mem_of_lt₃ Y ⊤ V hV hl
      have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
      have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
      obtain ⟨s', i1⟩ := ih _ (hn ▸ Subgroup.index_strictAnti l) _ (Subgroup.isOpen_mono l.le hV) rfl
      exact step V d s' hV dV dn dp i1
  exact main _ O O.isOpen rfl
end ProPGrothendieck.CurveTowers.T.L
