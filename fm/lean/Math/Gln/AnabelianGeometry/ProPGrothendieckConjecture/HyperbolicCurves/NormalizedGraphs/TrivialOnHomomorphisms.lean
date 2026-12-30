import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.ConditionalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.PointsAndLines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.FourIndependentForms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q]
theorem curveMapAuxCondition_transfer {A A₁ : Cu X Q} (tg : A.IsProPGroupOfCurve₂) (na : A₁.CurveMapAuxCondition) : A.CurveMapAuxCondition := by
  obtain ⟨M, C, k, g, j, i⟩ := tg
  have su : ∀ q, ∃ s ∈ A.J, A.π s = q := fun q => by
    obtain ⟨u, rfl⟩ := g.2.2.1 q
    have m : (u.1.restrictScalars (Qb p)).restrictScalars ℚ_[p] ∈ A.J := j ▸ mem_Fx_iff_forall_apply_eq.2 fun z hz => u.1.commutes ⟨z, hz⟩
    obtain ⟨v, v1, v2⟩ := i _ m
    exact ⟨_, m, v2.symm.trans (congrArg k (Subtype.ext (AlgEquiv.ext fun z => (v1 z).symm)))⟩
  obtain ⟨s₁, -, s₂, -, ne⟩ := na
  obtain ⟨u, hu, e⟩ := su (A₁.π s₁)
  obtain ⟨v, hv, f⟩ := su (A₁.π s₂)
  exact ⟨u, hu, v, hv, by rw [e, f]; exact ne⟩
theorem n0k_cs (hp : p ≠ 2) {A : Cu X Q} {O : Subgroup Q} {u : X.Ω} (h : A.IsUnitFunction O u) : ∃ V, A.IsCuspPlace V := by
  obtain ⟨V, v, m, e⟩ := (((ev_holds₂ p X hp).2 u h.1).2.1 0).1
  refine ⟨V, (h.2.2 V v).resolve_right fun o => ?_⟩
  have := valuation_sub_placeValue_lt_one v m
  rw [show X.ev V u = 0 from e, map_zero, sub_zero, o] at this
  exact this.false
def trivialOnHomsSubgroup₂ {O : Subgroup Q} (ch : SubgroupLayerCondition O) (N : Subgroup (MulAut Q)) (c : ∀ n ∈ N, Continuous n) : Subgroup (MulAut Q) where
  carrier := {n | IsTrivialOnHoms p O n ∧ n ∈ N}
  one_mem' := ⟨⟨c _ N.one_mem, fun _ _ _ _ => rfl⟩, N.one_mem⟩
  mul_mem' := fun {a b} ha hb => ⟨⟨c _ (mul_mem ha.2 hb.2), fun l z u hu => (ha.1.2 l z _ ((ch b hb.1.1 u).2 hu)).trans (hb.1.2 l z u hu)⟩, mul_mem ha.2 hb.2⟩
  inv_mem' := fun {a} ha => ⟨⟨c _ (inv_mem ha.2), fun l z u hu => by
    rw [← ha.1.2 l z _ ((ch _ (c _ (inv_mem ha.2)) u).2 hu)]; simp⟩, inv_mem ha.2⟩
theorem normalizes_trivialOnHomsSubgroup {A : Cu X Q} {O : Subgroup Q} (ch : SubgroupLayerCondition O) {N : Subgroup (MulAut Q)} (c : ∀ n ∈ N, Continuous n) (h : A.AutomorphismSubgroupCondition₂ O N) : A.AutomorphismSubgroupCondition₂ O (trivialOnHomsSubgroup₂ (p := p) ch N c) := by
  obtain ⟨S, f, h⟩ := h
  refine ⟨S, f, fun s hs κ g n hn => ?_⟩
  obtain ⟨q, hq, m⟩ := h s hs κ g n hn.2
  refine ⟨q, hq, ⟨c _ m, fun l z u hu => ?_⟩, m⟩
  have a : κ⁻¹ u ∈ O := (ch κ g.1 _).1 (by simpa using hu)
  have b : κ (n (κ⁻¹ u)) ∈ O := (ch κ g.1 _).2 ((ch n hn.1.1 _).2 a)
  have e := hn.1.2 (l ∘ κ) (continuousHom_comp_of_map_mul z g.1.continuousOn (fun _ _ _ _ => map_mul κ _ _) fun u => (ch κ g.1 u).2) _ a
  have k := fun a ha b hb => (z.2.2.2 a ha b hb).2
  have e1 := k _ (mul_mem (mul_mem hq b) (inv_mem hq)) _ hq
  rw [inv_mul_cancel_right, k _ hq _ b] at e1
  show l (q * κ (n (κ⁻¹ u)) * q⁻¹) = l u
  simp only [Function.comp, MulAut.apply_inv_self, Pi.one_apply] at e e1
  linear_combination e - e1
end
theorem n0_of (n0k : N0k) (lu : FormZerosStatement) : N0 := by
  intro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ tg tg₀ cm cφ na ⟨u, un⟩
  obtain ⟨N, h⟩ := lu p X hp Q A tg (curveMapAuxCondition_transfer tg na) (n0k_cs hp un)
  exact n0k p X hp Q A P A₀ A₁ φ tg tg₀ cm cφ na ⟨n0k_cs hp un, N, fun O le r x ch r1 fr => h O le r x ch r1 fr ⟨u, un⟩⟩
theorem n0a_of (n0k : N0k) (lk : DeepLayersSatisfyLayerCondition) : N0a := by
  intro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ tg tg₀ cm cφ na cs
  exact n0k p X hp Q A P A₀ A₁ φ tg tg₀ cm cφ na ⟨cs, lk p X hp Q A tg (curveMapAuxCondition_transfer tg na) cs⟩
theorem n0k_of (hQ : CharactersCocyclesFromValues ∧ FreeLineConnected ∧ RestrictionCompositionFormRules ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (mk : MarkingStatement) (cw : KernelDimension) (dp : PointwiseDichotomy) (nzp : NZ') (n5 : N5) (ng : BadLayerStatement) (ti : MapOfEqualKernels) (aup : AU') : N0k := by
  obtain ⟨-, cn, -, rp, ga⟩ := hQ
  intro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ tg tg₀ cm cφ na₁ ⟨cs, K, ky⟩ N pa inf
  have na := curveMapAuxCondition_transfer tg na₁
  have ct : ∀ n ∈ N.map (MonoidHom.snd (MulAut P) (MulAut Q)), Continuous n := by
    rintro _ ⟨n, hn, rfl⟩
    exact (pa.2.1 n hn).2.1
  have nm : ∀ O : Subgroup Q, IsOpen (O : Set Q) → A.AutomorphismSubgroupCondition₂ O (N.map (MonoidHom.snd _ _)) := fun O o => by
    obtain ⟨M, C, k, g, -⟩ := id tg₀
    obtain ⟨_, _, -⟩ := rp p X hp M C P k g
    obtain ⟨S, f, h⟩ := pa.2.2 ⟨O, o⟩
    obtain ⟨S', f', h'⟩ := ((ga p X hp P A₀ tg₀).2.2.1 ⊤).1
    refine ⟨S ∪ S', f.union f', fun s hs κ g => ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨κ₀, g₀, -⟩ := h' s (Fx_le_Fx_of_subset Set.subset_union_right hs)
    obtain ⟨q, hq, m⟩ := h s (Fx_le_Fx_of_subset Set.subset_union_left hs) κ₀ κ g₀ g n hn
    exact ⟨q, hq, _, m, rfl⟩
  by_cases H : ∀ U : OpenSubgroup Q, ∃ O ≤ U.toSubgroup, ∃ (r : ℕ) (x : Fin (r + 1) → Q), SubgroupLayerCondition O ∧ 1 ≤ r ∧ Fr p O x ∧ ∀ n ∈ N.map (MonoidHom.snd _ _), IsTrivialOnHoms p O n → ActsByScalars p O n
  · obtain ⟨L, ng⟩ := ng p X hp Q A tg na cs
    refine (aup p X hp Q A tg na cs _ (fun n hn => ⟨ct n hn, fun A' c => ti p X hp Q A Q A A' n.toMonoidHom tg tg c (ct n hn) ?_ cs fun U => ?_⟩) inf).elim
    · obtain ⟨s, hs, s', hs', ne⟩ := na
      refine ⟨s, c.2.2.1 ▸ hs, s', c.2.2.1 ▸ hs', fun e => ne (n.injective ?_)⟩
      rw [c.2.2.2] at e
      rw [map_mul, map_mul]
      exact e
    · obtain ⟨O, le, r, x, ch, r1, fr, h⟩ := H (U ⊓ K ⊓ L)
      exact ⟨O, fun u hu => (le hu).1.1, r, x, ch, r1, fr, ng O (fun u hu => (le hu).2) r x ch r1 fr (ky O (fun u hu => (le hu).1.2) r x ch r1 fr) _ ct (nm O fr.1) h n hn A' c⟩
  obtain ⟨U₀, H⟩ := not_forall.1 H
  obtain ⟨L₁, mk⟩ := mk p X hp Q A tg na cs
  obtain ⟨L₂, dp⟩ := dp p X hp Q A tg na cs
  obtain ⟨L₃, nzp⟩ := nzp p X hp Q A P A₀ A₁ φ tg tg₀ cm cφ na₁
  refine ti p X hp Q A P A₀ A₁ φ tg tg₀ cm cφ na₁ cs fun U => ?_
  obtain ⟨O, le, ch⟩ := ((ga p X hp Q A tg).2.2.1 (U ⊓ U₀ ⊓ K ⊓ L₁ ⊓ L₂ ⊓ L₃)).2.1
  obtain ⟨r, x, r1, fr⟩ := ((ga p X hp Q A tg).2.2.2 na cs).2 O
  refine ⟨O, fun u hu => (le hu).1.1.1.1.1, r, x, ch, r1, fr, ?_⟩
  obtain ⟨g, n, a, b, y, g3, gn, -, mc⟩ := mk O (fun u hu => (le hu).1.1.2) r x ch r1 fr
  obtain ⟨δ, d1, d2, d3⟩ := holdsOffThinTorsionSet_and cn hp r1 fr ((dp O (fun u hu => (le hu).1.2) r x ch r1 fr (ky O (fun u hu => (le hu).1.1.1.2) r x ch r1 fr) (trivialOnHomsSubgroup₂ (p := p) ch _ ct) (fun n h => h.1)
    (normalizes_trivialOnHomsSubgroup ch ct (nm _ fr.1))).resolve_left fun h => H ⟨O, fun u hu => (le hu).1.1.1.1.2, r, x, ch, r1, fr, fun n a b => h n ⟨b, a⟩⟩) (nzp O (fun u hu => (le hu).2) r x fr)
  refine ⟨δ, d1, d2, fun ζ ⟨m, tr⟩ d => ?_⟩
  obtain ⟨sn, nz⟩ := d3 ζ ⟨m, tr⟩ d
  have p0 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have : NeZero (p ^ m) := ⟨p0.ne'⟩
  have pr := (X.ep m).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
  have ex : ∀ k, ∃ e, e < p ^ m ∧ ζ.1 (y k) * (X.ζ m : ℂ_[p]) ^ e = 1 := fun k => by
    have o := tr _ (mem_of_isSurfaceMarking mc.1 k)
    obtain ⟨e, e1, e2⟩ := pr.eq_pow_of_pow_eq_one (ξ := (ζ.1 (y k))⁻¹) (by rw [inv_pow, o, inv_one])
    refine ⟨e, e1, (congrArg _ e2).trans (mul_inv_cancel₀ fun q => ?_)⟩
    rw [q, zero_pow p0.ne'] at o
    exact zero_ne_one o
  choose e he using ex
  have x0 : x 0 ∈ O.toSubgroup := by obtain ⟨-, -, z, e, -⟩ := fr; rw [e]; exact (z 0).2
  have c := cw p X hp Q A O r x r1 fr g n a b y ζ m e tg ⟨fun u hu q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 hu⟩ mc ⟨m, tr⟩ ⟨_, x0, sn.1⟩ he
  have c' : ∑ k, e k ≤ p ^ m * (n + 1) := (Finset.sum_le_card_nsmul _ _ _ fun k _ => (he k).1.le).trans (by simp [mul_comm])
  have c2 : Module.finrank ℂ_[p] (A.Fi O x ζ.1) ≤ g + (n + 1) := Nat.le_of_mul_le_mul_left (by rw [c, mul_add]; omega) p0
  have c3 : g ≤ Module.finrank ℂ_[p] (A.Fi O x ζ.1) := Nat.le_of_mul_le_mul_left (by rw [c]; omega) p0
  refine n5 p X hp Q A P A₀ A₁ φ tg tg₀ cm cφ na₁ N O r x ζ pa ch fr ⟨m, tr⟩ ?_ nz (by omega) fun t => ?_
  · convert sn using 1
    exact Set.ext fun n => and_congr_right fun _ => ⟨fun ⟨m, h⟩ => ⟨_, h, rfl⟩, fun ⟨m, h, e⟩ => ⟨m.1, e ▸ h⟩⟩
  · rw [t, finrank_top, Module.finrank_fin_fun] at c2
    omega
end ProPGrothendieck.HyperbolicCurves
