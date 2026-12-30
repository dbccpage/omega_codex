import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.WeakLinks.Part02
noncomputable section
section
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
section
variable (Pa) (δ : S.Tor (n + 1) →ₜ* Γ) (e : ℕ → Bool) (z : List (S.LevelClassGroup → Iwasawa O Γ))
structure IsWeakAdapted [IsLocalRing R] (x : Pt O Γ R) : Prop where
  par : IsPar δ
  seed : S.IsWeakSeedPoint (x.pull δ).centre
  ad : Pa.IsAdapted δ x.centre x.centre z

variable (S n) in
structure InductionInvariantAtWeakSeed : Prop where
  imp : Pa.Imports
  large : S.Polar
  out : ∀ {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {δ : S.Tor (n + 1) →ₜ* Γ}, IsPar δ → ∃ M, Gens Pa δ e M ∧
    ∀ {R : Type} [CommRing R] [IsCNL R] [FFinite p R] {x : Pt O Γ R} {z}, IsStalk p x (residue R) → IsWeakAdapted Pa δ z x → Pol δ z → ∃ 𝔞 v,
      OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 1)) ∧ OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) 𝔞 v ∧
      IsCyc S (x.pull δ) 𝔞 ∧ ∀ f a, (f, a) ∈ M → v f - x a ∈ 𝔞 ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map (x.pull δ)

end
variable {δ : S.Tor (n + 1) →ₜ* Γ} {e : ℕ → Bool} {z z' : List (S.LevelClassGroup → Iwasawa O Γ)} {x : Pt O Γ R}
theorem isWeakAdapted_map_iff [IsLocalRing R] [IsLocalRing R'] (g : R →+* R') [IsLocalHom g] : IsWeakAdapted Pa δ z (x.map g) ↔ IsWeakAdapted Pa δ z x := by
  constructor <;> exact fun ⟨a, b, c⟩ => ⟨a, by simpa only [Pt.map_pull, Pt.centre_map] using b, by simpa only [Pt.centre_map] using c⟩

theorem isWeakAdapted_of_isWeakSeedWord [IsLocalRing R] (h : Pa.IsWeakSeedWord δ x.centre z) : IsWeakAdapted Pa δ z x :=
  ⟨h.par, h.seed, h.letter, h.unit, fun i => (h.polar i).imp fun _ k => ⟨k.1, k.2.1, fun j hj => Ideal.map_le_iff_le_comap.2 h.seed.eis_le (k.2.2 j hj)⟩⟩

theorem IsWeakAdapted.push [IsLocalRing R] {z} (h : IsWeakAdapted Pa (.id _) z (x.pull δ)) (par : IsPar δ) : IsWeakAdapted Pa δ (z.map (push O δ ∘ ·)) x :=
  ⟨par, by simpa only [Pt.pull_id] using h.seed, h.ad.map δ le_rfl le_rfl⟩

theorem isWeakSeedWord_weakSeedWord (H : Pa.Imports) (hS : S.Polar) {𝔰 : Ideal (S.𝔸 O (n + 1))} (h : S.IsWeakSeedPoint 𝔰) : Pa.IsWeakSeedWord (.id _) 𝔰 (Pa.weakSeedWord 𝔰) :=
  have := h.prime
  Classical.epsilon_spec (H.exists_weakSeedWord hS.1 hS.2 par_id (by rwa [comap_id]))

theorem IsWeakAdapted.exists_pol [IsLocalRing R] (h : IsWeakAdapted Pa δ z x) (H : Pa.Imports) (hS : S.Ample) :
    ∃ z', IsWeakAdapted Pa δ z' x ∧ Pol δ z' ∧ ∀ e, OperatorCalculus.Null ((residue R).comp x) (Pa.on δ e z' - Pa.on δ e z : End _) := by
  obtain ⟨z', a, b, c⟩ := Sd.exists_pol H hS h.ad (map_natCast (Iwasawa.push O δ) p ▸ h.seed.eis_le p_mem_eis) le_rfl
  exact ⟨z', ⟨h.1, h.2, a⟩, b, fun e i => ((c e i).le fun _ m => (residue_eq_zero_iff _).2 m).rankAt⟩

theorem Gens.exists_unit_of_weakAdapted [IsLocalRing R] {M} (g : Gens Pa δ e M) (h : IsWeakAdapted Pa δ z x) : ∃ a, (Pa.on δ e z, a) ∈ M ∧ IsUnit (x a) := by
  obtain ⟨c, k⟩ := g S le_rfl
  refine ⟨_, pair_prod z fun l hl => k l (h.ad.letter l hl), ?_⟩
  rw [map_list_prod, List.map_map]
  refine List.prod_isUnit (List.forall_mem_map.2 fun l hl => ?_)
  rw [Function.comp_apply, Algebra.smul_def, map_mul]
  exact ((c.isUnit.map _).map _).mul (not_not.1 (h.ad.unit l hl))

theorem isCohenMacaulay_stalk_of_weakSeed [IsCNL R] [FFinite p R] (st : IsStalk p x (residue R)) (h : S.IsWeakSeedPoint (x.pull δ).centre) : IsCM R :=
  (LocalRingTheory.Tower.flat_cm (ι := .id R) (i := .id Γ) ⟨isPatch st.etale, isPatch st.etale, fun _ => rfl, map_natCast (x.pull δ) p ▸ h.eis_le p_mem_eis⟩
    (.id Γ) fun _ => rfl).2

theorem hat_eq_of_forall_artinian_local [IsCNL R] {D : Ends E O} {y : Pt O (S.Tor N) R} (s : S.IsWeakSeedPoint y.centre) {J : Ideal R}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q], D.T e (y.map q) = J.map q) : D.weakLinkIdeal e y = J := by
  have on (K : Ideal R) [IsArtinianRing (R ⧸ K)] [IsLocalRing (R ⧸ K)] : D.OnWeakSeed e (y.map (Ideal.Quotient.mk K)) ↔ J ≤ K := by
    have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := K))
    refine Iff.trans ⟨(·.2), (⟨AdicCompletionLimits.nil_weakMap s _, ·⟩)⟩ ?_
    rw [h, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  refine le_antisymm (fun a ha => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_) (le_sInf fun K ⟨_, _, k⟩ => (on K).1 k)
  have := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top q)
  have l := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := RingHom.ker q))
  have : IsArtinianRing (R ⧸ RingHom.ker q) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 <| (isNilpotent_of_le_maximalIdeal (map_maximalIdeal_le q)).imp fun k e => by
    rwa [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker,
      Ideal.mk_ker, ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
  exact Ideal.mem_sInf.1 ha (I := RingHom.ker q) ⟨this, l, (on _).2 le⟩

namespace InductionInvariantAtWeakSeed
variable (I : InductionInvariantAtWeakSeed S n Pa e)
include I
theorem exists_defines [IsCNL R] (h : IsWeakAdapted Pa δ z x) : ∃ 𝔞 v, OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) 𝔞 v ∧ 𝔞 ≠ ⊤ ∧
    (x.Flat → OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 1)) ∧ (IsCM R → IsCyc S (x.pull δ) 𝔞)) := by
  obtain ⟨B, _, _, _, u, g, st, _, fl, rfl⟩ := exists_stalk p x
  have hu := (isWeakAdapted_map_iff (x := u) g).1 h
  obtain ⟨z', a, pol, c⟩ := hu.exists_pol I.imp I.large.1
  obtain ⟨M, -, k⟩ := I.out h.par
  obtain ⟨𝔞, v, o, d, cy, -⟩ := k st a pol
  obtain ⟨o, v, d, -⟩ := o.congr d (c e)
  have ne : 𝔞.map g ≠ ⊤ := ((Ideal.map_mono (le_maximalIdeal cy.ne)).trans_lt (map_maximalIdeal_lt_top g)).ne
  have := isCohenMacaulay_stalk_of_weakSeed st hu.seed
  have := (NearWeakSeed.of_complete hu.seed).pComplete
  refine ⟨_, _, d.map g (n := 1) ((pow_one _).trans_le (map_maximalIdeal_le g)), ne, fun f => ⟨?_, fun _ => cy.map (fl f) ne⟩⟩
  obtain ⟨L, hL⟩ := OperatorCalculus.Lift.exists_of_iso (.refl ((Pa.ch δ).Y (S.ends e _)))
  have := o.baseChange L (x' := g.comp u) rfl (fl f) (by rw [maximalIdeal_comap]; exact o.cuts.riesz)
  rwa [hL] at this

theorem art [IsLocalRing R] [IsArtinianRing R] (h : IsWeakAdapted Pa δ z x) :
    OperatorCalculus.Cuts x (Pa.on δ e z) (topDeg F (n + 1)) ∧ OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) ≠ ⊤ := by
  have := isCompleteNoetherianLocal_mk R
  obtain ⟨𝔞, v, d, ne, -⟩ := I.exists_defines h
  obtain ⟨a, b, -⟩ := cuts_ideal_val_comp_of_isArtinianRing d (.id R)
  exact ⟨a, (b.trans (Ideal.map_id _)).trans_ne ne⟩

theorem cuts {𝔰} (h : Pa.IsWeakSeedWord δ 𝔰 z) (nil : IsNilpotent ((S.eis O _).map (x.pull δ))) (un : ∀ a ∉ 𝔰, IsUnit (x a)) :
    OperatorCalculus.Cuts x (Pa.on δ e z) (topDeg F (n + 1)) := by
  have := h.prime
  let 𝔦 := (S.eis O _).map (push O δ)
  obtain ⟨L, _, _, _, u, g, c, rfl⟩ : ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L) (_ : IsNoetherianRing L) (u : Pt O Γ L) (g : L →+* R),
      u.centre = 𝔰 ∧ g.comp u = x := ⟨Localization.AtPrime 𝔰, _, inferInstance, inferInstance, algebraMap _ _, _,
    IsLocalization.AtPrime.under_maximalIdeal _ 𝔰, IsLocalization.lift_comp (M := 𝔰.primeCompl) fun a => un a a.2⟩
  obtain ⟨C, _, _, _, q, _, -, k⟩ := AdicCompletionLimits.exists_quot (J := 𝔦.map u) (Ideal.map_le_iff_le_comap.2 ((Ideal.map_le_iff_le_comap.2 h.seed.eis_le).trans c.ge))
  subst c
  refine (OperatorCalculus.Cuts.of_residue (x := u.map q) (I.art ((isWeakAdapted_map_iff (residue C)).2 ((isWeakAdapted_map_iff q).2 (isWeakAdapted_of_isWeakSeedWord h)))).1
    (I.imp.riesz h.full h.par h.toIsAdapted le_rfl e (fun a ha => ⟨1, (pow_one _).trans (k.ge (Ideal.mem_map_of_mem u ha))⟩)
      fun a ha => (not_not.1 ha).map q)).of_ker (fun a ha => nil.imp fun m e => e.le (Ideal.pow_mem_pow ?_ m)) fun a ha => (ha.of_map q).map g
  rw [← AdicCompletionLimits.map_pull, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem g (k.le ha)

theorem eig_of_le (par : IsPar δ) : ∃ M, Gens Pa δ e M ∧ ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] {x : Pt O Γ R} {z},
    IsWeakAdapted Pa δ z x → (∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker (x.pull δ)) →
    (∀ z', IsWeakAdapted Pa δ z' x → OperatorCalculus.ideal x (Pa.on δ e z') (topDeg F (n + 1)) ≤ OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1))) →
    ∀ f a, (f, a) ∈ M → OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) f (x a) := by
  obtain ⟨M, G, k⟩ := I.out par
  refine ⟨M, G, fun {R _ _ _ x z} h iu le f a hf => ?_⟩
  obtain ⟨z', h', pol, -⟩ := h.exists_pol I.imp I.large.1
  obtain ⟨c, hc, un⟩ := G.exists_unit_of_weakAdapted h
  refine val_transfer (I.art h).1 (le z' h') (fun f a hf => ?_) hc un hf
  have := isCompleteNoetherianLocal_mk R
  obtain ⟨B, _, _, _, u, g, st, _, -, rfl⟩ := exists_stalk p x
  obtain ⟨𝔞, v, -, d, -, m⟩ := k st ((isWeakAdapted_map_iff (x := u) g).1 h') pol
  obtain ⟨-, i, w⟩ := cuts_ideal_val_comp_of_isArtinianRing d g
  have := Ideal.mem_map_of_mem g (m f a hf)
  rw [Ideal.map_sup, Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker (g.comp (Pt.pull u δ))).2 (iSup_le iu), sup_bot_eq, ← i, map_sub] at this
  exact (w f).iff.2 this

section
variable [IsLocalRing R] (h : IsWeakAdapted Pa δ z x) (c : OperatorCalculus.Cuts x (Pa.on δ e z) (topDeg F (n + 1)))
include h c
theorem ne_top : OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) ≠ ⊤ := fun t =>
  (I.art ((isWeakAdapted_map_iff (residue R)).2 h)).2 ((c.ideal_map _).trans (by rw [t, Ideal.map_top]))

theorem unit (h' : IsWeakAdapted Pa δ z' x) (m : ℕ) : ∃ r, IsUnit r ∧ OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) (Pa.on δ e z' ^ m) r := by
  obtain ⟨M, G, k⟩ := I.eig_of_le h.par
  obtain ⟨a, ha, u⟩ := G.exists_unit_of_weakAdapted ((isWeakAdapted_map_iff (residue R)).2 h')
  exact exists_unit c (I.ne_top h c) (k ((isWeakAdapted_map_iff (residue R)).2 h) (fun i a ha => (residue_eq_zero_iff _).2 (h.seed.eis_le (IU_le_eis_ideal i ha)))
    (fun _ k => ((Ideal.eq_bot_or_top _).resolve_right (I.art k).2).trans_le bot_le) _ _ (pair_pow ha m)) (by rw [map_pow]; exact (u.pow m).ne_zero)

theorem ideal_congr (h' : IsWeakAdapted Pa δ z' x) (c' : OperatorCalculus.Cuts x (Pa.on δ e z') (topDeg F (n + 1))) :
    OperatorCalculus.ideal x (Pa.on δ e z') (topDeg F (n + 1)) = OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) := by
  obtain ⟨m, s⟩ := c'.riesz (topDeg F (n + 1))
  obtain ⟨r, u, v⟩ := I.unit h c h' m
  exact c.ideal_eq (a := 𝟙 _) (b := 𝟙 _) c' s v u (I.ne_top h c)

omit h c in
theorem cuts_seed {y : Pt O (S.Tor (n + 1)) R} (nil : S.NilpotentAtWeakSeed y) : OperatorCalculus.Cuts y (Pa.on (.id _) e (Pa.weakSeedWord y.centre)) (topDeg F (n + 1)) :=
  I.cuts (isWeakSeedWord_weakSeedWord I.imp I.large nil.seed) (nil.nil.imp fun k h => by
    rwa [Pt.pull_id, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]) fun _ => not_not.1

theorem ideal_eq (nil : S.NilpotentAtWeakSeed (x.pull δ)) : OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) = Pa.toWeakEnds.T e (x.pull δ) := by
  have w := isWeakSeedWord_weakSeedWord I.imp I.large nil.seed
  obtain ⟨L, k, -⟩ := exists_lift I.imp I.large.1 (.id _) e δ δ rfl
  have c₀ := I.cuts_seed nil
  have c' := L.cuts (x := x) c₀
  have i := OperatorCalculus.Cuts.ideal_lift (x := x) L c₀
  rw [k _ w.letter] at c' i
  exact (I.ideal_congr h c ((isWeakAdapted_of_isWeakSeedWord w).push h.par) c').symm.trans i

end
theorem eig (par : IsPar δ) : ∃ M, Gens Pa δ e M ∧ ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] {x : Pt O Γ R} {z},
    IsWeakAdapted Pa δ z x → (∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker (x.pull δ)) → ∀ f a, (f, a) ∈ M → OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) f (x a) := by
  obtain ⟨M, G, k⟩ := I.eig_of_le par
  exact ⟨M, G, fun h iu => k h iu fun _ h' => (I.ideal_congr h (I.art h).1 h' (I.art h').1).le⟩

theorem eigenvalue_sub_mem_of_completeNoetherianLocal (par : IsPar δ) : ∃ M, Gens Pa δ e M ∧ ∀ {R : Type} [CommRing R] [IsCNL R] {x : Pt O Γ R} {z 𝔞 v}, IsWeakAdapted Pa δ z x →
    OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) 𝔞 v → ∀ f a, (f, a) ∈ M → v f - x a ∈ 𝔞 ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map (x.pull δ) := by
  obtain ⟨M, G, k⟩ := I.eig par
  refine ⟨M, G, fun h d f a hf => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_⟩
  rw [sup_le_iff, Ideal.map_le_iff_le_comap, iSup_le_iff] at le
  obtain ⟨-, i, w⟩ := cuts_ideal_val_comp_of_isArtinianRing d q
  rw [map_sub, sub_eq_zero]
  exact val_unique (w f) (k ((isWeakAdapted_map_iff q).2 h) le.2 f a hf) (i.trans ((Ideal.map_eq_bot_iff_le_ker _).2 le.1))

variable [IsCNL R]
theorem hat_eq (h : IsWeakAdapted Pa δ z x) {𝔞 v} (d : OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) 𝔞 v) : Pa.toWeakEnds.weakLinkIdeal e (x.pull δ) = 𝔞 :=
  Sd.hat_eq_of_forall_artinian_local h.seed fun _ _ _ _ q _ => have k := (isWeakAdapted_map_iff q).2 h; (I.ideal_eq k (I.art k).1 (AdicCompletionLimits.nilpotentAtWeakSeed_of_isArtinian k.seed)).symm.trans (cuts_ideal_val_comp_of_isArtinianRing d q).2.1

theorem defines (h : IsWeakAdapted Pa δ z x) : ∃ v, OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) (Pa.toWeakEnds.weakLinkIdeal e (x.pull δ)) v := by
  obtain ⟨𝔞, v, d, -⟩ := I.exists_defines h
  exact ⟨v, by rwa [I.hat_eq h d]⟩

theorem oneModule (h : IsWeakAdapted Pa δ z x) (fl : x.Flat) : OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 1)) := by
  obtain ⟨_, _, -, -, k⟩ := I.exists_defines h
  exact (k fl).1

variable {y : Pt O (S.Tor (n + 1)) R} (s : S.IsWeakSeedPoint y.centre)
include s
theorem isCyc [IsCM R] (fl : y.Flat) : IsCyc S y (Pa.toWeakEnds.weakLinkIdeal e y) := by
  have h := isWeakAdapted_of_isWeakSeedWord (isWeakSeedWord_weakSeedWord I.imp I.large s)
  obtain ⟨𝔞, v, d, -, k⟩ := I.exists_defines h
  simpa only [← I.hat_eq h d, Pt.pull_id] using (k fl).2 ‹_›

theorem hat_map [IsCNL R'] (g : R →+* R') [IsLocalHom g] : Pa.toWeakEnds.weakLinkIdeal e (y.map g) = (Pa.toWeakEnds.weakLinkIdeal e y).map g := by
  have h := isWeakAdapted_of_isWeakSeedWord (isWeakSeedWord_weakSeedWord I.imp I.large s)
  obtain ⟨v, d⟩ := I.defines h
  simpa only [Pt.pull_id] using I.hat_eq ((isWeakAdapted_map_iff g).2 h) (d.map g (n := 1) ((pow_one _).trans_le (map_maximalIdeal_le g)))

end InductionInvariantAtWeakSeed
end ArtinAllFields.CyclicPatchedModules.Sd
end

section
namespace ArtinAllFields.Sheet
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev Sheet
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
theorem exists_isT_of_isWeakSeedPoint (hU : S.HasSplitArtinAndInjectiveUnits) {𝔰 : Ideal (S.𝔸 O N)} (h : S.IsWeakSeedPoint 𝔰) (j) : ∃ a ∈ S.U₀, S.IsChartUnit 𝔰 j a := by
  obtain ⟨η, hη, k⟩ : ∃ η ∈ S.homs ℤ_[p], ∀ i < j, S.zeta ∈ S.ratios 𝔰 i j → S.zetaMul η ∉ S.ratios 𝔰 i j := by
    by_cases hj : 0 < j.1
    · obtain ⟨i, -, l, u⟩ := h.seed j hj
      obtain ⟨η, hη, η', hη', m⟩ := l.exists_minor
      by_cases e : S.zetaMul η ∈ S.ratios 𝔰 i j
      · exact ⟨η', hη', fun k a b => u k a b ▸ fun e' => m (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ e) (Ideal.mul_mem_right _ _ e'))⟩
      · exact ⟨η, hη, fun k a b => u k a b ▸ e⟩
    · exact ⟨0, zero_mem _, fun i hi => by omega⟩
  obtain ⟨a, ha, e⟩ := BaseChange₃.kummerClass_surjective_of_hypU hU (η := PadicInt.toZMod ∘ η) ⟨fun g g' => by simp only [Function.comp_apply, hη.1, map_add],
    fun g hg => by simp only [Function.comp_apply, hη.2 g hg, map_zero]⟩
  refine ⟨a, ⟨ha, fun g hg => ?_⟩, ha, fun i hi hz m => k i hi hz ?_⟩
  · obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
    rw [e, Function.comp_apply, hf, (f.isOfFinOrder hg).eq_one']; exact map_zero _
  · rw [e] at m
    refine (Submodule.sub_mem_iff_right _ m).1 (Ideal.mem_of_dvd _ (der_toZMod _ hη) ?_)
    rw [Ideal.mem_comap, map_natCast]; exact h.eis_le p_mem_eis

end ArtinAllFields.Sheet
end

section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
open Sheet (IsDer rat)
variable [IsCNL R] [IsCNL R'] [PComplete p R] {δ : S.Tor (n + 2) →ₜ* Γ} {y : Pt O Γ R} {y₀ : Pt O (S.Tor (n + 1)) R'} {ι : R' →+* R} {W : Ideal R}
theorem exists_regular_of_weakSeed [FFinite p R] [FFinite p R'] (o : IsOverStalk δ y y₀ ι) (seed : S.IsWeakSeedPoint (y.pull δ).centre)
    (hW : W = (maximalIdeal R').map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ) ⊔ (tors O Γ).map y) {μ} (red : Reduces (y.pull δ) W μ) :
    S.int μ 1 ∈ maximalIdeal R ∧ S.int μ F.dε ∈ maximalIdeal R ∧ (∃ a ∈ S.U, IsUnit (S.der μ (S.kummerClass a))) ∧
      Reg W (S.int μ 1) ∧ Reg (W ⊔ Ideal.span {S.int μ 1}) (S.int μ F.dε) := by
  have := regular_fibre o hW
  have le : W ≤ maximalIdeal R := le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 inferInstance)
  have hp : (p : R) ∈ maximalIdeal R := map_natCast (y.pull δ) p ▸ seed.eis_le p_mem_eis
  have hU := Fld.Lev.Ample.hypU o.full
  obtain ⟨i, hi, link, uq⟩ := seed.seed (Fin.last _) n.succ_pos
  obtain ⟨c, hc⟩ : ∃ c : (Iwasawa R S.LevelClassGroup)ˣ, ∀ {K}, W ≤ K → μ - c * (rat (y.pull δ) i (Fin.last _)).taylor S.zeta ∈ K.map (algebraMap R _) := by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
    obtain ⟨c, e⟩ := red
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc] at e
    have u : IsUnit (∏ j ∈ Finset.univ.erase i, (rat (y.pull δ) j.castSucc (Fin.last _)).taylor S.zeta) := IsUnit.prod_iff.2 fun j hj => by
      rw [Iwasawa.isUnit_iff, Pt.aug_taylor]
      exact not_not.1 fun m => Finset.ne_of_mem_erase hj (Fin.castSucc_injective _ (uq _ j.castSucc_lt_last m))
    exact ⟨(c.isUnit.mul u).unit, fun l => Ideal.map_mono l e⟩
  rw [int_one]
  obtain ⟨m, m'⟩ := (Sheet.pair_mem_iff (hc le)).2 ⟨link.zeta_mem, link.zeta'_mem⟩
  refine ⟨m, m', ?_, ?_⟩
  · obtain ⟨a, -, ha, t⟩ := Sheet.exists_isT_of_isWeakSeedPoint hU seed (Fin.last _)
    refine ⟨a, ha, not_not.1 fun k => t i hi link.zeta_mem (Sheet.mem_ratios.2 ?_)⟩
    have e := Sheet.der_congr (hc le) hp link.zeta_mem (BaseChange₃.isKummer_kummerClass_of_hypU hU ha).1
    rwa [Ideal.Quotient.eq_zero_iff_mem.2 ((mem_maximalIdeal _).2 k), eq_comm, ((c.isUnit.map _).map _).mul_right_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at e
  obtain ⟨η, hη, η', hη', mi⟩ := link.exists_minor
  obtain ⟨D, h, k, e₁, e₂⟩ := exists_der o hp le hW hη hi
  obtain ⟨D', h', k', e₃, e₄⟩ := exists_der o hp le hW hη' hi
  obtain ⟨a, b⟩ := (Sheet.pair_mem_iff (hc (le_sup_of_le_left le_sup_left))).1
    ⟨Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩
  refine reg_of_minor h h' k k' m m' a b ?_
  rw [Sheet.mem_ratios, ← residue_eq_zero_iff] at mi
  simpa only [e₁, e₂, e₃, e₄, map_sub, map_mul] using mi

end ArtinAllFields.CyclicPatchedModules.Sd
end
