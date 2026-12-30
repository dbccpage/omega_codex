import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Malnormal
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Tree

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Filter Topology

namespace Tree
variable {G : Type} [Group G] [TopologicalSpace G] (Γ : Cut G)

abbrev Point : Type := Σ v, G ⧸ Γ.group v

def point (v : Γ.Vertex) (g : G) : Point Γ := ⟨v, g⟩

theorem continuous_point (v : Γ.Vertex) : Continuous (point Γ v) :=
  continuous_sigmaMk.comp QuotientGroup.continuous_mk

variable {Γ} {v w : Γ.Vertex} {x g h : G} {f f' : Γ.Edge × Bool ⊕ Γ.Leg}

theorem point_eq_point : point Γ v g = point Γ w h ↔ v = w ∧ g⁻¹ * h ∈ Γ.group v := by
  obtain rfl | H := eq_or_ne v w
  · simp [point, QuotientGroup.eq]
  · simp [point, H]

theorem smul_point : x • point Γ v g = point Γ v (x * g) := rfl

theorem smul_point_eq (H : g⁻¹ * x * g ∈ Γ.group v) : x • point Γ v g = point Γ v g :=
  (point_eq_point.2 ⟨rfl, by rwa [← mul_assoc]⟩ : _ = point Γ v (x * g)).symm

variable [IsTopologicalGroup G]

variable (Γ x) in
def fixedEdges : Set (Point Γ × Point Γ) :=
  ⋃ (e) (s), (fun g => (point Γ (Γ.vertex (.inl (e, s))) g,
    point Γ (Γ.vertex (.inl (e, !s))) (g * cross Γ e s))) ''
      {g | g⁻¹ * x * g ∈ procyclicClosure (Γ.loop (.inl (e, s)))}

variable {P P' P'' : Point Γ}

theorem mem_fixedEdges : (P, P') ∈ fixedEdges Γ x ↔
    ∃ e s g, g⁻¹ * x * g ∈ procyclicClosure (Γ.loop (.inl (e, s))) ∧ point Γ (Γ.vertex (.inl (e, s))) g = P ∧
      point Γ (Γ.vertex (.inl (e, !s))) (g * cross Γ e s) = P' := by
  simp only [fixedEdges, Set.mem_iUnion, Set.mem_image, Prod.mk.injEq]
  rfl

theorem fixedEdges_symm (H : (P, P') ∈ fixedEdges Γ x) : (P', P) ∈ fixedEdges Γ x := by
  obtain ⟨e, s, g, hg, rfl, rfl⟩ := mem_fixedEdges.1 H
  exact mem_fixedEdges.2 ⟨e, !s, _, (conj_cross_mem Γ).2 hg, rfl, by simp [cross_not]⟩

variable [CompactSpace G]

theorem isCompact_fixedEdges : IsCompact (fixedEdges Γ x) :=
  isCompact_iUnion fun _ => isCompact_iUnion fun _ =>
    ((isClosed_procyclicClosure _).preimage (by fun_prop : Continuous fun g => g⁻¹ * x * g)).isCompact.image
      ((continuous_point Γ _).prodMk ((continuous_point Γ _).comp (by fun_prop)))

variable [TotallyDisconnectedSpace G]

theorem exists_clopen {Z Z' : Set (Point Γ)} (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (hd : ∀ P ∈ Z, P ∉ Z') (hx : ∀ P ∈ Z, x • P = P) :
    ∃ B, IsClopen B ∧ Z ⊆ B ∧ (∀ P ∈ Z', P ∉ B) ∧ ∀ P, x • P ∈ B ↔ P ∈ B := by
  obtain ⟨N, hN⟩ := exists_openNormal (eventually_all.2 fun v => eventually_mul_notMem
    (hZ'.preimage (continuous_point Γ v)) (hZ.preimage (continuous_point Γ v)) continuous_id
    fun _ h h' => hd _ h' h)
  have isOpen (B : Set (Point Γ)) (hB : ∀ n ∈ N.toSubgroup, ∀ P ∈ B, n • P ∈ B) : IsOpen B :=
    isOpen_sigma_iff.2 fun v => (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1 <|
      isOpen_iff_forall_mem_open.2 fun g hg => ⟨(· * g⁻¹) ⁻¹' N.toSubgroup,
        fun h hh => show point Γ v h ∈ B by simpa [smul_point] using hB _ hh (point Γ v g) hg,
        N.isOpen.preimage (by fun_prop), by simp⟩
  refine ⟨{P | ∃ n ∈ N.toSubgroup, n • P ∈ Z}, ⟨⟨isOpen _ ?_⟩, isOpen _ ?_⟩,
    fun P hP => ⟨1, one_mem _, by rwa [one_smul]⟩, ?_, fun P => ⟨?_, ?_⟩⟩
  · exact fun n hn P hP ⟨m, hm, H⟩ => hP ⟨m * n, mul_mem hm hn, by rwa [mul_smul]⟩
  · exact fun n hn P ⟨m, hm, H⟩ => ⟨m * n⁻¹, mul_mem hm (inv_mem hn), by simpa [mul_smul] using H⟩
  · rintro ⟨v, ⟨g⟩⟩ hP ⟨n, hn, H : point Γ v (n * g) ∈ Z⟩
    exact hN _ (N.isNormal'.conj_mem' n hn g) v g hP (by simpa [mul_assoc] using H)
  · exact fun ⟨n, hn, H⟩ => ⟨_, N.isNormal'.conj_mem' n hn x, by
      rwa [mul_smul, mul_smul, inv_smul_eq_iff.2 (hx _ H).symm]⟩
  · exact fun ⟨n, hn, H⟩ => ⟨_, N.isNormal'.conj_mem n hn x, by
      rwa [mul_smul, mul_smul, inv_smul_smul, hx _ H]⟩

variable [T2Space G]

theorem flag_unique (hx : x ≠ 1) (hg : g⁻¹ * x * g ∈ procyclicClosure (Γ.loop f))
    (hh : h⁻¹ * x * h ∈ procyclicClosure (Γ.loop f')) (H : point Γ (Γ.vertex f) g = point Γ (Γ.vertex f') h) :
    f = f' ∧ g⁻¹ * h ∈ procyclicClosure (Γ.loop f) := by
  obtain ⟨hv, hD⟩ := point_eq_point.1 H
  obtain ⟨_, _, a, b, c, flag, hgn, hp, hc⟩ := Γ.piece (Γ.vertex f)
  have := isCompact_iff_compactSpace.1 (Γ.isClosed (Γ.vertex f)).isCompact
  choose d hd hc using hc
  obtain ⟨i, hi⟩ := flag.surjective ⟨f, rfl⟩
  obtain ⟨j, hj⟩ := flag.surjective ⟨f', hv.symm⟩
  have ei : Γ.loop f = _ := (congrArg (Γ.loop ·.1) hi).symm.trans (hc i)
  have ej : Γ.loop f' = _ := (congrArg (Γ.loop ·.1) hj).symm.trans (hc j)
  rw [ei, mem_procyclicClosure_conj] at hg ⊢
  rw [ej, mem_procyclicClosure_conj] at hh
  obtain ⟨rfl, H⟩ := MalnormalCuspGroups.eq_and_mem hp hgn (i := i) (j := j)
    (x := ⟨_, procyclicClosure_le (Γ.isClosed _) (c i).2 hg⟩)
    (d := ⟨_, mul_mem (mul_mem (inv_mem (hd i)) hD) (hd j)⟩)
    (by simpa [mul_eq_one_iff_eq_inv] using hx) (coe_mem_procyclicClosure.1 hg)
    (coe_mem_procyclicClosure.1 (by simpa [mul_assoc] using hh))
  exact ⟨congrArg Subtype.val (hi.symm.trans hj), coe_mem_procyclicClosure.2 H⟩

theorem flag_of_fixedEdges (hx : x ≠ 1) (hg : g⁻¹ * x * g ∈ procyclicClosure (Γ.loop f))
    (H : (point Γ (Γ.vertex f) g, P) ∈ fixedEdges Γ x) :
    ∃ e s, f = .inl (e, s) ∧ point Γ (Γ.vertex (.inl (e, !s))) (g * cross Γ e s) = P := by
  obtain ⟨e, s, h, hh, hP, rfl⟩ := mem_fixedEdges.1 H
  obtain ⟨rfl, hgh⟩ := flag_unique hx hg hh hP.symm
  refine ⟨e, s, rfl, point_eq_point.2 ⟨rfl, procyclicClosure_le_group Γ _ ?_⟩⟩
  simpa [mul_assoc] using
    (conj_cross_mem Γ (e := e) (s := s) (g := 1) (x := g⁻¹ * h)).2 (by simpa using hgh)

theorem fixedEdges_unique (hx : x ≠ 1) (H : (P, P') ∈ fixedEdges Γ x)
    (H' : (P, P'') ∈ fixedEdges Γ x) : P' = P'' := by
  obtain ⟨e, s, g, hg, rfl, rfl⟩ := mem_fixedEdges.1 H
  obtain ⟨_, _, ⟨⟩, H⟩ := flag_of_fixedEdges hx hg H'
  exact H

theorem adjacent {p : ℕ} (hp : p.Prime) (hxp : IsProP p x) (hx : x ≠ 1)
    (hg : g⁻¹ * x * g ∈ Γ.group v) (hh : h⁻¹ * x * h ∈ Γ.group w)
    (hne : point Γ v g ≠ point Γ w h) : (point Γ v g, point Γ w h) ∈ fixedEdges Γ x := by
  classical
  have := Γ.isClosed
  have := Fact.mk hp
  by_contra hR
  have hc := isCompact_fixedEdges (Γ := Γ) (x := x)
  obtain ⟨B, hB, hin, hout, -⟩ := exists_clopen (x := 1) (Z := {point Γ v g})
    (Z' := {point Γ w h} ∪ (·, point Γ w h) ⁻¹' fixedEdges Γ x) isClosed_singleton
    (isClosed_singleton.union (hc.isClosed.preimage (by fun_prop)))
    (by rintro _ rfl; exact not_or.2 ⟨hne, hR⟩) fun _ _ => one_smul _ _
  have hS := (hB.preimage continuous_fst).union (hB.preimage (continuous_snd (X := Point Γ)))
  obtain ⟨C, hC, hin', hout', hinv⟩ := exists_clopen (x := x)
    (((hc.inter_right hS.isClosed).image continuous_fst).insert (point Γ v g)).isClosed
    (((hc.inter_right hS.compl.isClosed).image continuous_fst).insert (point Γ w h)).isClosed
    (by
      rintro _ (rfl | ⟨⟨P, P'⟩, ⟨H, hP⟩, rfl⟩) (e | ⟨⟨P₁, P''⟩, ⟨H', hP'⟩, e⟩)
      · exact hne e
      · exact hP' (.inl (hin e))
      · obtain rfl : P = _ := e
        exact hP.elim (hout _ (.inl rfl)) (hout _ (.inr (fixedEdges_symm H)))
      · obtain rfl : P₁ = P := e
        exact hP' (fixedEdges_unique hx H H' ▸ hP))
    (by
      rintro _ (rfl | ⟨⟨P, P'⟩, ⟨H, -⟩, rfl⟩)
      · exact smul_point_eq hg
      obtain ⟨e, s, k, hk, rfl, -⟩ := mem_fixedEdges.1 H
      exact smul_point_eq (procyclicClosure_le_group Γ _ hk))
  have sort {P P'} (H : (P, P') ∈ fixedEdges Γ x) : P ∈ C ↔ P ∈ B ∨ P' ∈ B :=
    ⟨fun hP => by_contra fun hn => hout' P (.inr ⟨_, ⟨H, hn⟩, rfl⟩) hP,
      fun hP => hin' (.inr ⟨_, ⟨H, hP⟩, rfl⟩)⟩
  obtain ⟨a, ha⟩ := fixed_connected Γ hp hxp (fun v g => if point Γ v g ∈ C then 1 else 0)
    (fun v => (LocallyConstant.charFn (ZMod p) hC).2.comp_continuous (continuous_point Γ v))
    (fun v g d hd => by
      rw [(point_eq_point.2 ⟨rfl, by simpa using hd⟩ : point Γ v g = point Γ v (g * d))])
    (fun v g => by simp only [← smul_point, hinv])
    fun e k hk => by
      have H := mem_fixedEdges.2 ⟨e, true, k, hk, rfl, rfl⟩
      exact if_congr ((sort (fixedEdges_symm H)).trans (or_comm.trans (sort H).symm)) rfl rfl
  simpa [hin' (.inl rfl), hout' _ (.inl rfl)] using (ha v g hg).trans (ha w h hh).symm

theorem flag_cases (hx : x ≠ 1) (hv : x ∈ Γ.group v) (hg : g⁻¹ * x * g ∈ procyclicClosure (Γ.loop f)) :
    point Γ v 1 = point Γ (Γ.vertex f) g ∨
      ∃ e s, f = .inl (e, s) ∧ point Γ (Γ.vertex (.inl (e, !s))) (g * cross Γ e s) = point Γ v 1 := by
  obtain ⟨p, hp, y, hy, y1, hyp⟩ := exists_proP_of_ne_one hx
  have hg := mem_procyclicClosure_conj.1 (procyclicClosure_mono (mem_procyclicClosure_conj.2 hg) hy)
  exact or_iff_not_imp_left.2 fun hne => flag_of_fixedEdges y1 hg <| adjacent hp hyp y1
    (procyclicClosure_le_group Γ f hg) (by simpa using procyclicClosure_le (Γ.isClosed v) hv hy) (Ne.symm hne)

theorem eq_of_forall_mem (H : ∀ x ∈ Γ.group v, g⁻¹ * x * g ∈ Γ.group w) :
    point Γ v 1 = point Γ w g := by
  by_contra hne
  obtain ⟨_, _, a, b, c, flag, hgn, hp, hc⟩ := Γ.piece v
  have := isCompact_iff_compactSpace.1 (Γ.isClosed v).isCompact
  obtain ⟨y, y1, hyp, hy⟩ := MalnormalCuspGroups.exists_not_cuspidal hp hgn
  obtain ⟨e, s, k, hk, H, -⟩ := mem_fixedEdges.1 (adjacent Nat.prime_three (isProP_coe.2 hyp)
    (by simpa using y1) (by simp) (H y y.2) hne)
  obtain ⟨hv, hkD⟩ := point_eq_point.1 H.symm
  obtain ⟨i, hi⟩ := flag.surjective ⟨_, hv.symm⟩
  obtain ⟨d, hd, ed⟩ := hc i
  rw [hi] at ed
  rw [ed, mem_procyclicClosure_conj] at hk
  exact hy i ⟨_, mul_mem hkD hd⟩ (coe_mem_procyclicClosure.1 (by simpa [mul_assoc] using hk))

end Tree

open Cuts.Tree in
theorem rigidity : Rigidity := by
  intro G _ _ _ _ _ _ Γ
  refine ⟨fun v w d H => ?_, fun v f d x hv hx hd => ?_, fun f f' d x hf hx hd => ?_, fun f p hp => ?_⟩
  · simpa using point_eq_point.1 (eq_of_forall_mem (v := v) (w := w) (g := d⁻¹) (by simpa using H))
  · obtain H | ⟨e, s, rfl, H⟩ := flag_cases hx hv (mem_procyclicClosure_conj.1 hd)
    · obtain ⟨hv, hd⟩ := point_eq_point.1 H
      exact ⟨f, hv.symm, d, by simpa using hd, rfl⟩
    · obtain ⟨hv, hd⟩ := point_eq_point.1 H.symm
      exact ⟨_, hv.symm, d * cross Γ e s, by simpa using hd,
        Subgroup.ext fun y => by rw [mem_procyclicClosure_conj, mem_procyclicClosure_conj, conj_cross_mem]⟩
  · rw [mem_procyclicClosure_conj] at hd
    have hf' : 1⁻¹ * x * 1 ∈ procyclicClosure (Γ.loop f) := by simpa using hf
    obtain H | ⟨e, s, rfl, H⟩ := flag_cases hx (procyclicClosure_le_group Γ f hf) hd
    · obtain ⟨rfl, hmem⟩ := flag_unique hx hf' hd H
      simpa using hmem
    · obtain ⟨rfl, -⟩ := flag_unique hx hf' ((conj_cross_mem Γ).2 hd) H.symm
      simp
  · obtain ⟨_, _, a, b, c, flag, hgn, hP, hc⟩ := Γ.piece (Γ.vertex f)
    have := isCompact_iff_compactSpace.1 (Γ.isClosed (Γ.vertex f)).isCompact
    obtain ⟨i, hi⟩ := flag.surjective ⟨f, rfl⟩
    obtain ⟨d, -, ed⟩ := hc i
    obtain ⟨y, hy, y1, hyp⟩ := MalnormalCuspGroups.exists_proP_cusp hP hgn i hp
    rw [hi] at ed
    exact ⟨d * y * d⁻¹, ed ▸ conj_mem_procyclicClosure (coe_mem_procyclicClosure.2 hy) d, by simpa using y1,
      (isProP_coe.2 hyp).conj d⟩

section extensions
variable {K : Type} [Field K] {X : Extension K} {y z : X.Δ}

theorem not_cuspidal_of_mem_edgeElements {Γ : Cut X.Δ} (hΓ : X.IsCut Γ) (hy : y ∈ Γ.edgeElements)
    (y1 : y ≠ 1) : (y : X.E) ∉ X.cuspidal := by
  rintro ⟨I, hI, h⟩
  obtain ⟨j, d', rfl⟩ := (Set.ext_iff.1 hΓ I).1 hI
  obtain ⟨e, d, hy⟩ := hy
  rw [coe_mem_procyclicClosure, mem_procyclicClosure_conj] at h
  simpa using ((rigidity _ Γ).malnormal _ (.inr j) (d⁻¹ * d') _ (mem_procyclicClosure_conj.1 hy)
    (by simpa [mul_eq_one_iff_eq_inv] using y1)
    (mem_procyclicClosure_conj.2 (by simpa [mul_assoc] using h))).1

theorem cuspidal_of_commute (hX : X.IsHyperbolic) (h : Commute y z) (z1 : z ≠ 1)
    (hz : (z : X.E) ∈ X.cuspidal) : (y : X.E) ∈ X.cuspidal := by
  obtain ⟨_, _, hgn, a, b, c, hp, hc⟩ := hX.type
  obtain ⟨I, hI, hz⟩ := hz
  refine ⟨I, hI, ?_⟩
  obtain ⟨i, d, rfl⟩ := (Set.ext_iff.1 hc I).1 hI
  have hz := mem_procyclicClosure_conj.1 (coe_mem_procyclicClosure.1 hz)
  refine coe_mem_procyclicClosure.2 (mem_procyclicClosure_conj.2
    (MalnormalCuspGroups.eq_and_mem hp hgn (j := i) (by simpa [mul_eq_one_iff_eq_inv] using z1) hz ?_).2)
  simpa [mul_assoc, h.symm.left_comm] using hz

theorem isPeriodic_of_mem_procyclicClosure (hX : X.IsHyperbolic) (h : X.IsPeriodic y) (hz : z ∈ procyclicClosure y)
    (z1 : z ≠ 1) : X.IsPeriodic z :=
  isPeriodic_of_mem h (e := 1) (by simpa using hz) z1 fun hc => h.not_cuspidal
    (cuspidal_of_commute hX (commute_of_mem_procyclicClosure (mem_procyclicClosure_self y) hz) z1 hc)

end extensions

theorem periodicOfKept : PeriodicOfKept := by
  intro K _ _ X Γ hΓ y hy y1
  refine isPeriodic_of_forall_mem Γ.loop y1 (not_cuspidal_of_mem_edgeElements hΓ.isCut hy y1)
    fun e => ?_
  obtain ⟨i, d, hy⟩ := hy
  obtain ⟨f, d', H⟩ := hΓ.kept e (.inl (i, false))
  exact ⟨f, MulAut.conjNormal e d * d'⁻¹, mem_procyclicClosure_conj.2
    (by simpa [mul_assoc] using (H _).2.1 (mem_procyclicClosure_conj.1 hy))⟩

theorem primaryPeriodic : PrimaryPeriodic := by
  intro K _ _ X hX ⟨y, hy⟩
  obtain ⟨p, hp, z, hz, z1, hzp⟩ := exists_proP_of_ne_one hy.ne_one
  exact ⟨p, hp, z, hzp, isPeriodic_of_mem_procyclicClosure hX hy hz z1⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
