import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part54

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.MotivicMarkedExtensions.T1.B
open AbsoluteGrothendieck.L0 (Qb)
theorem smooth_map_algHom {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Algebra (Qb p) F] [Field E] [Algebra (Qb p) E] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {v' : AbsoluteValue E ℝ} {D' : Derivation (Qb p) E E}
    {L : IntermediateField (Qb p) E} {ι : E →ₐ[Qb p] F} {t : E} (n : NormalizedValueCondition p v) (hv : ∀ a, v' a = v (ι a)) (hD : ∀ a, ι (D' a) = D (ι a)) (h : IsSmoothWithCoordinate v' D' L t) : IsSmoothWithCoordinate v D (L.map ι) (ι t) := by
  classical
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨⟨⟨t, h1, rfl⟩, hv t ▸ h2, ?_⟩, fun A => ?_, fun a m o => ?_, hD t ▸ (map_ne_zero ι).2 h6, ?_⟩
  · rintro _ ⟨b, m, rfl⟩
    simpa [hv] using h3 b m
  · choose f f1 f2 using fun a : L.map ι => a.2
    obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := h4 (A.image fun a => ⟨f a, f1 a⟩)
    refine ⟨N.map ι.toRingHom, ϖ, fun _ ⟨a, m, e⟩ => ⟨a, n1 m, e⟩, fun a m => ⟨f a, n2 _ (Finset.mem_image_of_mem _ m), f2 a⟩, ⟨_, n3, ι.commutes ϖ⟩, ?_⟩
    rintro _ ⟨a, m, rfl⟩
    refine ⟨fun o => ((n4 a m).1 ((map_ne_zero ι).1 o)).imp fun _ e => (hv a).symm.trans e, fun o => ?_⟩
    obtain ⟨b, hb⟩ := (n4 a m).2 ((hv a).trans_le o)
    exact ⟨fun i => ⟨ι (b i), b i, (b i).2, rfl⟩, by simpa [hv] using hb⟩
  · obtain ⟨_, ⟨b, -, rfl⟩, k⟩ := o 0
    replace k : v (a - ι b) < 1 := by simpa using k
    obtain ⟨c, hc⟩ := h5 b (by rw [hv, ← sub_sub_cancel a (ι b)]; exact (val_sub_le_max n _ _).trans (max_le m k.le)) fun j => by
      obtain ⟨_, ⟨d, u, rfl⟩, l⟩ := o j
      refine ⟨d, u, ?_⟩
      rw [hv, map_sub, map_pow, ← sub_sub_sub_cancel_left _ _ a]
      exact (val_sub_le_max n _ _).trans_lt (max_lt l k)
    rw [hv, map_sub, ι.commutes] at hc
    exact ⟨c, sub_add_sub_cancel a (ι b) _ ▸ (n.1 _ _).trans_lt (max_lt k hc)⟩
  · rintro _ ⟨a, m, rfl⟩
    refine ⟨⟨_, (h7 a m).1, hD a⟩, ?_⟩
    have := (h7 a m).2
    rwa [hv, hv, hv, hD, hD] at this
theorem second_aux_statement_of_inertiaFieldSmooth (s2 : S2) (s3 : S3) (sm : H.InertiaFieldSmooth) (st : T1.B.ST) : SU := by
  intro p hp X w y U O g nU kO le
  obtain ⟨I, hI, -, pr, -⟩ := sm p X w y g
  obtain ⟨s, hs⟩ := s2 p X w y g
  let V : OpenSubgroup X.P := ⟨I ⊔ U.toSubgroup, Subgroup.isOpen_mono le_sup_right U.isOpen⟩
  have sV := s3 p X w ⊤ V.toSubgroup s g.1 V.isClosed le_top (fun d m => Subgroup.mem_sup_left (hI.ge m.1)) hs
  obtain ⟨⟨b⟩, kn, -⟩ := st p X V
  rw [kn U (le_sup_right : U.toSubgroup ≤ I ⊔ U.toSubgroup) ⟨U.isOpen.preimage continuous_subtype_val, nU.subgroupOf _, (pr (U.comap I.subtype continuous_subtype_val)).imp fun _ => (Subgroup.relIndex_sup_right I U.toSubgroup).trans⟩] at kO
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := b.ok
  have rg : ∀ z, z ∈ fx (Qb p) X.T.af (ProPQuotientKernel p V.toSubgroup) ↔ ∃ a, b.ι a = z := fun z => by rw [← c4]; rfl
  choose f hf using fun a => (rg (X.D (b.ι a))).1 ((tower_mem_fixedField_iff X.T _ _).2 fun d o => by rw [← derivation_action_comm₂, (tower_mem_fixedField_iff X.T _ _).1 ((rg _).2 ⟨a, rfl⟩) d o])
  have i : Function.Injective b.ι := b.ι.injective
  let D' : Derivation (Qb p) b.T.KK b.T.KK := .mk' ⟨⟨f, fun x y => i (by simp [hf])⟩, fun x y => i (by simp [hf])⟩ fun x y => i (by simp [hf])
  have mp : ∀ A : Subgroup X.P, ProPQuotientKernel p V.toSubgroup ≤ A → A ≤ V.toSubgroup → (fx (Qb p) b.T.af ((A.subgroupOf V.toSubgroup).map b.r)).map b.ι = fx _ X.T.af A := fun A k l => SetLike.ext fun z => ⟨by
    rintro ⟨a, m, rfl⟩
    exact (tower_mem_fixedField_iff X.T _ _).2 fun d o => (c5 ⟨d, l o⟩ a).symm.trans (congrArg b.ι ((tower_mem_fixedField_iff b.T _ _).1 m _ ⟨⟨d, l o⟩, o, rfl⟩)), fun m => by
    obtain ⟨a, rfl⟩ := (rg z).1 ((tower_mem_fixedField_iff X.T _ _).2 fun d o => (tower_mem_fixedField_iff X.T _ _).1 m d (k o))
    refine ⟨a, (tower_mem_fixedField_iff b.T _ _).2 ?_, rfl⟩
    rintro _ ⟨d, o, rfl⟩
    exact i ((c5 d a).trans ((tower_mem_fixedField_iff X.T _ _).1 m _ o))⟩
  have lV : O.toSubgroup ≤ V.toSubgroup := le_trans le le_sup_right
  rw [← mp _ (kO.trans lV) le_rfl] at sV
  obtain ⟨t, -, rfl⟩ := sV.1.1
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  obtain ⟨_, -, k⟩ := W.exists_uniform_different_bound b.T D' (Subgroup.map_mono (Subgroup.comap_mono lV)) (A.P.isOpen_map_of_ker_le c1 c2 (O.comap V.toSubgroup.subtype continuous_subtype_val) fun d o => kO (c3.le ⟨d, o, rfl⟩))
  obtain ⟨t', h, -⟩ := k (w.comp b.ι.toRingHom.injective) t (fun x y => show w (b.ι _) ≤ _ by rw [map_add]; exact g.1.1 _ _) (fun c => show w (b.ι _) = _ by rw [b.ι.commutes, g.1.2]) (T.B.Sm_of_Sm_map (fun _ => rfl) hf sV)
  exact ⟨b.ι t', mp _ kO lV ▸ smooth_map_algHom g.1 (fun _ => rfl) hf h⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
