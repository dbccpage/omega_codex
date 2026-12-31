import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.WeakLinks.Part03
noncomputable section
section
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable {e : ℕ → Bool} {z : List (S.LevelClassGroup → Iwasawa O Γ)} {x : Pt O Γ R}
theorem IsWeakAdapted.down [IsLocalRing R] {δ : S.Tor (n + 2) →ₜ* Γ} (h : IsWeakAdapted Pa δ z x) : IsWeakAdapted Pa (δ.comp (S.trunc _)) (Pa.down δ (n + 1) z) x :=
  ⟨h.par.trunc, by rw [← Pt.pull_pull]; exact h.seed.trunc, h.ad.down⟩

theorem InductionInvariantAtWeakSeed.reduces (I : InductionInvariantAtWeakSeed S n Pa e) [IsCNL R] [PComplete p R] {δ : S.Tor (n + 2) →ₜ* Γ} (h : IsWeakAdapted Pa δ z x) {𝔯₀ v μ}
    (d : OperatorCalculus.Defines x (maximalIdeal R) (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯₀ v)
    (hμ : ∀ f, S.IsFn f → v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f)) - S.int μ f ∈ 𝔯₀) :
    Reduces (x.pull δ) (𝔯₀ ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map (x.pull (δ.comp (S.trunc _)))) μ := by
  obtain ⟨M, G, m⟩ := I.eigenvalue_sub_mem_of_completeNoetherianLocal h.par.trunc
  obtain ⟨c, k⟩ := G S le_rfl
  refine Sd.reduces I.imp I.large.1 c fun f hf => ?_
  simpa only [sub_sub_sub_cancel_left] using
    sub_mem (m h.down d _ _ (k _ (isLetter_divBy (δ.comp (S.glob (Fin.last _))) hf))) (Ideal.mem_sup_left (hμ f hf))

theorem rank_one_ideal_eq_of_weakSeed (H : Pa.Imports) (hS : S.Ample) (e) {δ : S.Tor (0 + 1) →ₜ* Γ} (par : IsPar δ) : ∃ M, Gens Pa δ e M ∧
    (∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → (End.of ((Pa.ch δ).hecke _ (F.prime w) 1), -of O (δ (S.glob 0 (S.toCl φ)))) ∈ M) ∧
    ∀ {R : Type} [CommRing R] [IsCNL R] {x : Pt O Γ R} {z}, IsWeakAdapted Pa δ z x → (Pol δ z → x.Flat → OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (0 + 1))) ∧
      ∀ {𝔞 v}, OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (0 + 1)) 𝔞 v →
        𝔞 = (S.GlobalCharacterIdeal O 0).map (x.pull δ) ∧ ∀ f a, (f, a) ∈ M → v f - x a ∈ (S.GlobalCharacterIdeal O 0).map (x.pull δ) := by
  obtain ⟨P, ι, π, ff, line, bd, hι, hZ, hT, pol⟩ := (H.ample hS Γ).one δ par e
  have G : Gens Pa δ e (eigs ((S.GlobalCharacterIdeal O 0).map (push O δ)) π) := fun T le => (hZ T le).imp fun c h l hl => by
    rw [tail_zero, PolarWords.tail_top, mul_one]; exact vanishesMod_of_null (h l hl)
  rw [topDeg_one]
  refine ⟨_, G, fun w hw φ hφ i => (vanishesMod_of_null (hT w hw φ hφ) i).of_eq (by simp), fun {R _ _ x z} h => ⟨?_, fun {𝔞 v} d => ?_⟩⟩
  · rintro ⟨l, hl, k⟩ fl
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hl
    obtain ⟨c, hc⟩ := G S le_rfl
    obtain ⟨a, ha⟩ : ∃ a, (Pa.on δ e t, a) ∈ eigs _ π := ⟨_, pair_prod t fun l hl => hc l (h.ad.letter l (by simp [hl]))⟩
    have le : Ideal.span {(p : Iwasawa O Γ)} ⊔ (S.GlobalCharacterIdeal O 0).map (push O δ) ≤ x.centre :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast (push O δ) p ▸ h.seed.eis_le p_mem_eis))
        (Ideal.map_le_iff_le_comap.2 ((IU_le_eis_ideal 0).trans h.seed.eis_le))
    have m := vanishesMod_of_null (pol l ⟨k.1, fun j hj => Ideal.mem_sup_left (k.2 j hj)⟩)
    rw [on_append, on_cons]
    exact oneModule_word ff line bd fl le_sup_right (fun _ k => (residue_eq_zero_iff _).2 (le k)) _ m ha
  have key (f a) (hf : (f, a) ∈ eigs ((S.GlobalCharacterIdeal O 0).map (push O δ)) π) (r) (hr : v f - r ∈ 𝔞) : r - x a ∈ (S.GlobalCharacterIdeal O 0).map (x.pull δ) :=
    AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => by
      obtain ⟨c, hc, u⟩ := G.exists_unit_of_weakAdapted h
      obtain ⟨-, i, k⟩ := cuts_ideal_val_comp_of_isArtinianRing d q
      rw [map_sub, sub_eq_zero]; rw [Ideal.map_le_iff_le_comap] at le
      exact val_eigs (x := q.comp x) ff line bd ((basic H hS δ e).nonpos _ (by simp)) hι (Ideal.map_le_iff_le_comap.2 le) hc (u.map q) hf
        ((k f).iff.2 (by rw [i, ← map_sub]; exact Ideal.mem_map_of_mem q hr))
  refine ⟨le_antisymm (fun r hr => ?_) ?_, fun f a hf => key f a hf _ (by simp)⟩
  · simpa using sub_mem (key 1 1 (one_mem _) (v 1) (by simp)) (key 1 1 (one_mem _) (v 1 - r) (by simpa))
  · rw [point_map_parameterIdeal_eq_span, Ideal.span_le, Set.range_subset_iff]; intro a
    rw [Pt.chr_pull, emb_one]; exact central_character_sub_one_mem H hS d a a.2

theorem InductionInvariantAtWeakSeed.step (I : InductionInvariantAtWeakSeed S n Pa e) {δ : S.Tor (n + 2) →ₜ* Γ} (par : IsPar δ) :
    ∃ B : Submonoid (End ((Pa.ch δ).Y (S.ends e _)) × End ((Pa.ch (δ.comp (S.trunc _))).Y (S.ends e _))),
    (∀ T (h : S ≤ T), ∃ c : Oˣ, ∀ l, IsLetter l → (End.of ((Pa.ch δ).Z _ T l), algebraMap O (Iwasawa O Γ) c •
      End.of ((Pa.ch (δ.comp (S.trunc _))).Z (S.ends e _) T (conv (shift ((δ.comp (S.glob (Fin.last _))).comp (lower h)) (Pa.katz T)) l))) ∈ B) ∧
    (∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → ∀ i, (End.of ((Pa.ch δ).hecke _ (F.prime w) (i + 1)),
      End.of ((Pa.ch (δ.comp (S.trunc _))).hecke (S.ends e _) (F.prime w) (i + 1)) -
        of O (δ (S.glob (Fin.last _) (S.toCl φ))) • End.of ((Pa.ch (δ.comp (S.trunc _))).hecke (S.ends e _) (F.prime w) i)) ∈ B) ∧
    ∀ {R : Type} [CommRing R] [IsCNL R] [FFinite p R] {x : Pt O Γ R} {z 𝔯₀ v}, IsStalk p x (residue R) → IsWeakAdapted Pa δ z x → Pol δ z →
      OperatorCalculus.Defines x (maximalIdeal R) (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯₀ v → ∃ 𝔞 v',
      OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 2)) ∧ OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 2)) 𝔞 v' ∧ IsCyc S (x.pull δ) 𝔞 ∧
      IsRankStep S (fun a => (x.chr (δ (S.emb (Fin.last _) a)) : R)) (e (n + 1))
        (fun f => v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f))) 𝔯₀ 𝔞 ∧
      𝔯₀ ≤ 𝔞 ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (x.pull δ) ∧ ∀ f g, (f, g) ∈ B → v' f - v g ∈ 𝔞 ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (x.pull δ) := by
  have hS := I.large.1
  obtain ⟨r, b, Φ, hb, sp, laws, ⟨Z, bound, hZ, pol⟩, bz, bh⟩ := (I.imp.ample hS Γ).framed δ par e
  obtain ⟨B, hB⟩ := exists_bdry laws
  refine ⟨B, fun T h => (bz T h).imp fun c k l hl => (hB _ _).2 (k l hl), fun w hw φ hφ i => (hB _ _).2 (bh w hw φ hφ i), ?_⟩
  rintro R _ _ _ x z 𝔯₀ v st h ⟨l, hl, kl⟩ d
  have := (NearWeakSeed.of_complete h.seed).pComplete
  obtain ⟨w, wz, wp, wX, wE⟩ := exists_word laws (fun l hl => hZ l (h.ad.letter l hl)) hl fun m hm =>
    pol l l m ⟨kl.1, fun j hj => Ideal.mem_sup_left (kl.2 j hj)⟩ ⟨kl.1, fun j hj => Ideal.mem_sup_left (kl.2 j hj)⟩ fun l hl => h.ad.letter l (hm hl)
  replace wX : End.of w.onX = Pa.on δ e z ^ 2 := wX
  replace wE : End.of w.onE = Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z) ^ 2 := by
    rw [wE, Patched.on, Chains.word, Patched.down, tail_last, List.map_map]; rfl
  obtain ⟨R₀, _, _, _, y₀, ι, st₀, loc, -, cm⟩ := exists_stalk p (x.pull (δ.comp (S.trunc _)))
  have o : IsOverStalk δ x y₀ ι := ⟨hS, par, st, st₀, loc, cm.symm, (IU_le_eis_ideal _).trans h.seed.eis_le⟩
  have s₀ : S.IsWeakSeedPoint (Pt.centre y₀) := by simpa only [← o.comm, Pt.centre_map] using h.down.seed
  have := isCohenMacaulay_stalk_of_weakSeed (δ := .id _) st₀ (by rwa [Pt.pull_id])
  have cy := I.isCyc s₀ st₀.flat
  obtain rfl : (Pa.toWeakEnds.weakLinkIdeal e y₀).map ι = 𝔯₀ := by rw [← I.hat_map s₀, o.comm, I.hat_eq h.down d]
  obtain ⟨μ, hμ⟩ := exists_meas I.imp hS d (δ.comp (S.glob (Fin.last _)))
  obtain ⟨m, m', un, reg, reg'⟩ := exists_regular_of_weakSeed o h.seed rfl ((I.reduces h d hμ).mono (le_sup_of_le_left (le_sup_of_le_left (by
    rw [cm, ← Ideal.map_map, ← Ideal.map_sup]
    exact Ideal.map_mono (sup_le (le_maximalIdeal cy.ne) (Ideal.map_le_iff_le_comap.2 (le_sup_right.trans s₀.eis_le)))))))
  have rank_one_ideal_eq_of_weakSeed := I.oneModule (z := Pa.down δ (n + 1) z ++ Pa.down δ (n + 1) z)
    ⟨h.down.1, h.down.2, adapted_pad h.down.3 (List.subset_append_left _ _) fun l k => .inl (by simpa using k)⟩ st.flat
  rw [on_append, ← pow_two, ← wE] at rank_one_ideal_eq_of_weakSeed
  obtain ⟨𝔞, v', one', d', rg, bd⟩ := o.rung (e := e (n + 1)) (v := v) cy laws sp wz wp st.etale hb (fun a => by rw [map_sub, map_one]; rfl) rank_one_ideal_eq_of_weakSeed
    (by rwa [wE, defines_pow two_ne_zero]) (fun s => Ideal.mem_sup_left (hμ _ (isFn_end _)))
    (fun a => Ideal.mem_sup_left (hμ _ (isFn_kum_of_ample hS (basis_mem hb a)))) rfl m m' un reg reg'
  rw [wX, show topDeg F (n + 1) - F.d * (n + 1 : ℕ) = topDeg F (n + 2) by
    rw [topDeg, topDeg, Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]; push_cast; ring] at one' d'
  refine ⟨𝔞, v', oneModule_of_pow two_ne_zero one', (defines_pow two_ne_zero).1 d', o.isCyc cy rg (central_character_sub_one_mem I.imp hS d'),
    isRankStep_congr hS rg fun f hf => Ideal.mem_sup_left (sub_mem_comm_iff.1 (hμ f hf)), ?_, fun f g k => ?_⟩
  · simp only [point_map_parameterIdeal_eq_span, Pt.chr_pull, rankStep_sup_span_eq rg]; exact le_sup_of_le_left le_sup_left
  · obtain ⟨f, k', rfl, rfl⟩ := (hB _ _).1 k
    exact bd f k'

theorem invWk (H : Pa.Imports) (hS : S.Polar) (e) : ∀ n, InductionInvariantAtWeakSeed S n Pa e
  | 0 => ⟨H, hS, fun par => by
    obtain ⟨M, G, -, k⟩ := rank_one_ideal_eq_of_weakSeed H hS.1 e par
    refine ⟨M, G, fun st h pol => ?_⟩
    have o := (k h).1 pol st.flat
    obtain ⟨𝔞, v, d⟩ := OperatorCalculus.exists_defines (J := maximalIdeal _) o.cuts
    obtain ⟨rfl, m⟩ := (k h).2 d
    have := isCohenMacaulay_stalk_of_weakSeed st h.seed
    have := (NearWeakSeed.of_complete h.seed).pComplete
    exact ⟨_, v, o, d, isCyc_one hS.1 ((flat_par par).comp st.flat) ((IU_le_eis_ideal 0).trans h.seed.eis_le), fun f a k => Ideal.mem_sup_left (m f a k)⟩⟩
  | n + 1 => ⟨H, hS, fun {Γ _ _ _ δ} par => by
    have I := invWk H hS e n
    obtain ⟨B, bz, -, k⟩ := I.step par
    obtain ⟨M, G, m⟩ := I.eigenvalue_sub_mem_of_completeNoetherianLocal par.trunc
    obtain ⟨M', hM⟩ := exists_comp B M
    refine ⟨M', fun T le => ?_, fun {R _ _ _ x z} st h pol => ?_⟩
    · obtain ⟨c, a⟩ := bz T le
      obtain ⟨c', b⟩ := G T le
      refine ⟨c' * c, fun l hl => (hM _ _).2 ⟨_, a l hl, ?_⟩⟩
      have cv := hl.conv (shift ((δ.comp (S.glob (Fin.last _))).comp (lower le)) (Pa.katz T))
      have := b _ (cv.smul (algebraMap O _ c))
      rwa [Z_smul H hS.1 _ le cv, cv.integ_smul, hl.integ_conv, ← tail_zero, ← Algebra.smul_def, smul_smul] at this
    obtain ⟨v, d⟩ := I.defines h.down
    obtain ⟨𝔞, v', o, d', cy, -, le, bd⟩ := k st h pol d
    refine ⟨𝔞, v', o, d', cy, fun f a hf => ?_⟩
    obtain ⟨g, a₁, a₂⟩ := (hM _ _).1 hf
    have l (i) := sup_le_sup_left (Ideal.map_mono (f := x.pull δ) (le_iSup (S.GlobalCharacterIdeal O) i)) 𝔞
    rw [← sub_add_sub_cancel _ (v g)]
    refine add_mem (l _ (bd f g a₁)) (sup_le (le.trans (l _)) ?_ (m h.down d g a a₂))
    rw [Ideal.map_iSup, ← Pt.pull_pull]
    exact iSup_le fun i => (Sheet.map_globalCharacterIdeal_trunc _ i).trans_le (le_sup_right.trans (l _))⟩

end ArtinAllFields.CyclicPatchedModules.Sd
end

section
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable {e : ℕ → Bool} {z : List (S.LevelClassGroup → Iwasawa O Γ)} {x : Pt O Γ R}
theorem natDegree_hecke_le_weakEnds [IsLocalRing R] (y : Pt O (S.Tor N) R) (v) : (Pa.toWeakEnds.hecke y v).natDegree ≤ N :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ h => (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.1 h)

variable (H : Pa.Imports) (hS : S.Polar)
include H hS
section
variable {δ : S.Tor (n + 1) →ₜ* Γ}
theorem val_hecke_coeff_weakEnds [IsLocalRing R] (h : IsWeakAdapted Pa δ z x) (c : OperatorCalculus.Cuts x (Pa.on δ (fun _ => true) z) (topDeg F (n + 1))) (nil : S.NilpotentAtWeakSeed (x.pull δ))
    {w} (hw : w ∉ S) (i) : OperatorCalculus.Val x (Pa.on δ (fun _ => true) z) (topDeg F (n + 1)) (End.of ((Pa.ch δ).hecke _ (F.prime w) i))
      ((Pa.toWeakEnds.hecke (x.pull δ) (F.prime w)).coeff i) := by
  have I := invWk H hS (fun _ => true) n
  have s := isWeakSeedWord_weakSeedWord H hS nil.seed
  have c₀ := I.cuts_seed nil
  have v : OperatorCalculus.Val (x.pull δ) (Pa.on (.id _) (fun _ => true) (Pa.weakSeedWord (x.pull δ).centre)) (topDeg F (n + 1))
      ((Pa.ch (.id (S.Tor _))).hecke _ (F.prime w) i) ((Pa.toWeakEnds.hecke (x.pull δ) (F.prime w)).coeff i) := by
    simp only [Patched.toWeakEnds, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs
    · exact Classical.epsilon_spec (c₀.exists_val _)
    · rw [((basic H hS.1 _ _).degree w hw).2 i (by omega)]; exact val_zero
  obtain ⟨L, k, -, t⟩ := exists_lift H hS.1 (.id _) (fun _ => true) δ δ rfl
  have c' := L.cuts (x := x) c₀
  replace v := (OperatorCalculus.Cuts.val_lift (x := x) L c₀).2 v
  rw [k _ s.letter] at c' v
  rw [t w hw] at v
  have h' := (isWeakAdapted_of_isWeakSeedWord s).push h.par
  obtain ⟨m, sp⟩ := c'.riesz (topDeg F (n + 1))
  obtain ⟨u, un, hu⟩ := I.unit h c h' m
  obtain ⟨r, hr⟩ := c.exists_val (End.of ((Pa.ch δ).hecke _ (F.prime w) i))
  refine hr.iff.2 ((Ideal.unit_mul_mem_iff_mem _ un).1 (c.compare (a := 𝟙 _) (b := 𝟙 _) sp hu ?_ ?_ ?_ hr v))
  exacts [.inl (null_self ((Pa.ch δ).hecke _ (F.prime w) i)), hecke_comm H hS h.ad.1 hw i, hecke_comm H hS h'.ad.1 hw i]

variable [IsLocalRing R] [IsArtinianRing R]
theorem ideal_eq_of_isWeakAdapted_artinian (h : IsWeakAdapted Pa δ z x) (e) : OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) = Pa.toWeakEnds.T e (x.pull δ) :=
  (invWk H hS e n).ideal_eq h ((invWk H hS e n).art h).1 (AdicCompletionLimits.nilpotentAtWeakSeed_of_isArtinian h.seed)

theorem val_hecke_coeff_artinian (h : IsWeakAdapted Pa δ z x) {w} (hw : w ∉ S) (i) : OperatorCalculus.Val x (Pa.on δ (fun _ => true) z) (topDeg F (n + 1))
    (End.of ((Pa.ch δ).hecke _ (F.prime w) i)) ((Pa.toWeakEnds.hecke (x.pull δ) (F.prime w)).coeff i) :=
  val_hecke_coeff_weakEnds H hS h ((invWk H hS _ n).art h).1 (AdicCompletionLimits.nilpotentAtWeakSeed_of_isArtinian h.seed) hw i

theorem hecke_coeff_zero_of_onWeakSeed {y : Pt O (S.Tor (n + 1)) R} (on : Pa.toWeakEnds.OnWeakSeed (fun _ => true) y) {w} (hw : w ∉ S) : (Pa.toWeakEnds.hecke y (F.prime w)).coeff 0 = 1 := by
  have h := isWeakAdapted_of_isWeakSeedWord (isWeakSeedWord_weakSeedWord H hS on.1.1)
  have v := val_hecke_coeff_artinian H hS h hw 0
  rw [((basic H hS.1 _ _).degree w hw).1, Pt.pull_id] at v
  exact val_unique v OperatorCalculus.val_one (by rw [ideal_eq_of_isWeakAdapted_artinian H hS h, Pt.pull_id, on.2])

end
variable {δ : S.Tor (n + 2) →ₜ* Γ}
theorem rank_succ_step_of_weakSeed [IsCNL R] [IsCM R] (h : IsWeakAdapted Pa δ z x) (pol : Pol δ z) (fl : x.Flat) {𝔯₀ v}
    (df : OperatorCalculus.Defines x (maximalIdeal R) (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯₀ v) :
    IsRankStep S (fun a => (x.chr (δ (S.emb (Fin.last _) a)) : R)) (e (n + 1))
      (fun f => v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f))) 𝔯₀ (Pa.toWeakEnds.weakLinkIdeal e (x.pull δ)) := by
  obtain ⟨B, _, _, _, u, g, st, _, f, rfl⟩ := exists_stalk p x
  have hu := (isWeakAdapted_map_iff (x := u) g).1 h
  obtain ⟨v₀, d⟩ := (invWk H hS e n).defines hu.down
  obtain ⟨_, -, -, k⟩ := (invWk H hS e n).step h.par
  obtain ⟨𝔞, v', -, d', -, rg, -⟩ := k st hu pol d
  have le := (pow_one _).trans_le (map_maximalIdeal_le g)
  obtain ⟨rfl, c⟩ := (d.map g le).unique (maximalIdeal_le_jacobson _) df
  rw [(invWk H hS e _).hat_eq h (d'.map g le)]
  have mp {δ : S.H → B} {b m 𝔯} : IsRankStep S δ b m 𝔯 𝔞 → IsRankStep S (g ∘ δ) b (g ∘ m) (𝔯.map g) (𝔞.map g) := by
    rintro ⟨σ, o, a, b, c⟩
    refine ⟨σ, o, ?_⟩
    simpa only [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Function.comp_def, map_sub, map_one, map_add, apply_ite g, map_mul, map_natCast,
      map_zero, Set.image_pair] using And.intro ((isSimple_map (f fl)).2 a) (And.intro ((reg_map (f fl)).2 b) ((isStep_map (f fl)).2 c))
  exact isRankStep_congr hS.1 (mp rg) fun _ _ => Ideal.mem_sup_left (c _)

end ArtinAllFields.CyclicPatchedModules.Sd
end

section
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable {e : ℕ → Bool} {𝔰 : Ideal (S.𝔸 O (n + 1))} {z : List (S.LevelClassGroup → S.𝔸 O (n + 1))} {x : Pt O Γ R} {δ : S.Tor (n + 1) →ₜ* Γ}
  {Γ' : Type} [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ']
theorem isWeakSeedWord_map {𝔰 z} (h : Pa.IsWeakSeedWord δ 𝔰 z) (φ : Γ →ₜ* Γ') {δ'} (eq : δ' = φ.comp δ) (par : IsPar δ') {𝔱 : Ideal (Iwasawa O Γ')} (pr : 𝔱.IsPrime)
    (seed : S.IsWeakSeedPoint (𝔱.comap (push O δ'))) (le : 𝔱.comap (push O φ) ≤ 𝔰) : Pa.IsWeakSeedWord δ' 𝔱 (pw φ z) := by
  subst eq
  refine ⟨h.toIsAdapted.map φ (Ideal.map_le_iff_le_comap.2 fun a m => ?_) le, h.full, par, pr, seed⟩
  rw [Ideal.mem_comap, Ideal.mem_comap, push_push]; exact Ideal.mem_map_of_mem _ m

theorem isWeakSeedWord_push [IsLocalRing R] (h : Pa.IsWeakSeedWord (.id _) 𝔰 z) (par : IsPar δ) (seed : S.IsWeakSeedPoint (x.pull δ).centre) (le : (x.pull δ).centre ≤ 𝔰) :
    Pa.IsWeakSeedWord δ x.centre (pw δ z) := isWeakSeedWord_map h δ rfl par inferInstance seed le

end ArtinAllFields.CyclicPatchedModules.Sd
end

section
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}
namespace Patched.Imports
variable (H : Pa.Imports) (hS : S.Polar) (e : ℕ → Bool) {z : List (S.LevelClassGroup → Iwasawa O Γ)} {x : Pt O Γ R}
include H hS
section
variable {δ : S.Tor (n + 1) →ₜ* Γ}
theorem val_eisenstein_weakSeed (par : IsPar δ) {T : F.Lev} (le : S ≤ T) : ∃ c : Oˣ, ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O Γ R) z,
    S.IsWeakSeedPoint (x.pull δ).centre → Pa.IsAdapted δ x.centre x.centre z → (∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker (x.pull δ)) →
    ∀ f : List (T.LevelClassGroup → Iwasawa O Γ), (∀ l ∈ f, IsLetter l) →
      OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) (Pa.on δ e f) (f.map fun l => x ((c : O) • integ (Pa.tail δ le 0) l)).prod := by
  obtain ⟨M, G, m⟩ := (Sd.invWk H hS e n).eig par
  obtain ⟨c, k⟩ := G T le
  refine ⟨c, fun x z s a iu f hf => ?_⟩
  have := m ⟨par, s, a⟩ iu _ _ (Sd.pair_prod f fun l h => k l (hf l h))
  rwa [map_list_prod, List.map_map] at this

theorem exists_defines_of_weakSeed [IsCNL R] (par : IsPar δ) (seed : S.IsWeakSeedPoint (x.pull δ).centre) (h : Pa.IsAdapted δ x.centre x.centre z) :
    ∃ v, OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) (Pa.toWeakEnds.weakLinkIdeal e (x.pull δ)) v :=
  (Sd.invWk H hS e n).defines ⟨par, seed, h⟩

theorem oneModule_of_weakSeed [IsCNL R] (par : IsPar δ) (seed : S.IsWeakSeedPoint (x.pull δ).centre) (h : Pa.IsAdapted δ x.centre x.centre z) (fl : x.Flat) :
    OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 1)) := (Sd.invWk H hS e n).oneModule ⟨par, seed, h⟩ fl

theorem isCyc_of_weakSeed [IsCNL R] [IsCM R] {x : Pt O (S.Tor (n + 1)) R} (seed : S.IsWeakSeedPoint x.centre) (fl : x.Flat) : IsCyc S x (Pa.toWeakEnds.weakLinkIdeal e x) :=
  (Sd.invWk H hS e n).isCyc seed fl

end
end Patched.Imports
end ArtinAllFields.CyclicPatchedModules
end

section
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable {e : ℕ → Bool} {𝔰 : Ideal (S.𝔸 O (n + 1))} {z : List (S.LevelClassGroup → S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰}
variable (H : Pa.Imports) (hS : S.Large)
include H hS
theorem hecke_rank_one_weakEnds [IsLocalRing R] [IsArtinianRing R] {x : Pt O (S.Tor (0 + 1)) R} (s : S.IsWeakSeedPoint x.centre) :
    (∀ e, Pa.toWeakEnds.T e x = (S.GlobalCharacterIdeal O 0).map x) ∧ (Pa.toWeakEnds.OnWeakSeed (fun _ => true) x → ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ →
      Pa.toWeakEnds.hecke x (F.prime w) = 1 - Polynomial.C (x.chr (S.glob 0 (S.toCl φ)) : R) * Polynomial.X) := by
  have := isCompleteNoetherianLocal_mk R
  have h := isWeakAdapted_of_isWeakSeedWord (isWeakSeedWord_weakSeedWord H hS.polar s)
  have i (e) := (ideal_eq_of_isWeakAdapted_artinian H hS.polar h e).trans (congrArg _ (Pt.pull_id x))
  have t (e) : Pa.toWeakEnds.T e x = (S.GlobalCharacterIdeal O 0).map x := by
    obtain ⟨M, -, -, k⟩ := rank_one_ideal_eq_of_weakSeed H hS.1.ample e (par_id (S := S))
    obtain ⟨v, d⟩ := (invWk H hS.polar e 0).defines h
    exact (i e).symm.trans ((cuts_ideal_val_comp_of_isArtinianRing d (.id R)).2.1.trans (by rw [Ideal.map_id, ((k h).2 d).1, Pt.pull_id]))
  refine ⟨t, fun on w hw φ hφ => Polynomial.ext fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  rcases j with _ | _ | j
  · simp [hecke_coeff_zero_of_onWeakSeed H hS on hw]
  · obtain ⟨M, -, m, k⟩ := rank_one_ideal_eq_of_weakSeed H hS.1.ample (fun _ => true) (par_id (S := S))
    obtain ⟨v, d⟩ := (invWk H hS.polar (fun _ => true) 0).defines h
    have := ((k h).2 d).2 _ _ (m w hw φ hφ)
    rw [Pt.pull_id, ← t fun _ => true, on.2, Ideal.mem_bot, sub_eq_zero, map_neg, ← zero_sub] at this
    have q := val_unique (val_hecke_coeff_artinian H hS.polar h hw 1) ((cuts_ideal_val_comp_of_isArtinianRing d (.id R)).2.2 _) ((i _).trans on.2)
    rw [Pt.pull_id] at q
    exact q.trans this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_hecke_le_weakEnds _ _).trans_lt (by omega))]; simp

end ArtinAllFields.CyclicPatchedModules.Sd
end

section
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable (H : Pa.Imports) (hS : S.Polar) [IsCNL R]
include H hS
theorem exists_bdry_pow_mul_hat_le_weak (e e') {x : Pt O (S.Tor (n + 1)) R} (s : S.IsWeakSeedPoint x.centre) :
    ∃ k : ℕ, (S.bdry O _).map x ^ k * Pa.toWeakEnds.weakLinkIdeal e x ≤ Pa.toWeakEnds.weakLinkIdeal e' x := by
  have h := isWeakAdapted_of_isWeakSeedWord (isWeakSeedWord_weakSeedWord H hS s)
  obtain ⟨v, d⟩ := (invWk H hS e n).defines h
  obtain ⟨v', d'⟩ := (invWk H hS e' n).defines h
  rw [Pt.pull_id] at d d'
  refine (Ideal.exists_pow_le_of_le_radical_of_fg (I := (S.bdry O _).map x) (J := (Pa.toWeakEnds.weakLinkIdeal e' x).colon (Pa.toWeakEnds.weakLinkIdeal e x))
    (Ideal.map_le_iff_le_comap.2 fun b hb => ?_) (IsNoetherian.noetherian _)).imp fun k l => Ideal.mul_le.2 fun a ha => Submodule.mem_colon.1 (l ha)
  obtain ⟨k, f, g, fg, -, cm⟩ := H.equiv_off (δ := .id _) hS.1 (isSupport_ends e') (isSupport_ends e) fun I a c => bdry_le a c hb
  refine ⟨k, Submodule.mem_colon.2 fun r hr => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_⟩
  obtain ⟨c, i, -⟩ := cuts_ideal_val_comp_of_isArtinianRing d q
  obtain ⟨c', i', -⟩ := cuts_ideal_val_comp_of_isArtinianRing d' q
  obtain ⟨M, m⟩ := exists_inters (q.comp x) f
  have := mul_mem_ideal c' c fg ((m _ _).1 (pair_prod _ fun l hl => (m _ _).2 ((cm (.zeta S le_rfl l (h.ad.1 l hl))).1.null _)))
    (i.ge (Ideal.mem_map_of_mem q hr))
  rwa [i', (Ideal.map_eq_bot_iff_le_ker _).2 le, push_id, RingHom.comp_apply, map_pow, ← map_mul] at this

theorem ends_inductionStepAtWeakSeed (e : ℕ → Bool) [FFinite p R] {x : Pt O (S.Tor (n + 2)) R} (s : S.IsWeakSeedPoint x.centre) (st : IsStalk p x (residue R)) :
    ∃ μ, ∀ e', (∀ j < n + 1, e' j = e j) → Pa.toWeakEnds.InductionStepAtWeakSeed e' x μ := by
  obtain ⟨z, h, pol, -⟩ := (isWeakAdapted_of_isWeakSeedWord (isWeakSeedWord_weakSeedWord H hS s)).exists_pol H hS.1
  rw [← Pt.pull_id x]
  generalize ContinuousMonoidHom.id (S.Tor (n + 1 + 1)) = δ at h pol ⊢
  have := (NearWeakSeed.of_complete s).pComplete
  have := isCohenMacaulay_stalk_of_weakSeed st h.seed
  obtain ⟨μ, 𝔯, red, k⟩ : ∃ μ 𝔯, Reduces (x.pull δ) ((⨆ i, S.GlobalCharacterIdeal O i).map (x.pull (δ.comp (S.trunc _)))) μ ∧ ∀ 𝒮, 𝒮 = S.ends e (n + 1) →
      ∃ v, OperatorCalculus.Defines x (maximalIdeal R) ((Pa.ch (δ.comp (S.trunc _))).word 𝒮 (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯 v ∧
        ∀ f, S.IsFn f → v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f)) - S.int μ f ∈ 𝔯 := by
    obtain ⟨v, d⟩ := (invWk H hS e n).defines h.down
    obtain ⟨μ, m⟩ := exists_meas H hS.1 d (δ.comp (S.glob (Fin.last _)))
    obtain ⟨c, r⟩ := (invWk H hS e n).reduces h d m
    rw [Ideal.map_sup, Submodule.mem_sup] at r
    obtain ⟨a, ha, b, hb, r⟩ := r
    refine ⟨μ - a, Pa.toWeakEnds.weakLinkIdeal e (x.pull (δ.comp (S.trunc _))), ⟨c, by rwa [sub_right_comm, ← r, add_sub_cancel_left]⟩, ?_⟩
    rintro _ rfl
    exact ⟨v, d, fun f hf => Ideal.Quotient.eq.1 ((Ideal.Quotient.eq.2 (m f hf)).trans (Sheet.int_congr (by rwa [sub_sub_cancel]) hf))⟩
  refine ⟨μ, fun e' he => ?_⟩
  obtain ⟨v, d, m⟩ := k (S.ends e' _) (ends_congr fun j _ => he j)
  have I := invWk H hS e' n
  have rg := isRankStep_congr (m' := S.int μ) hS.1 (rank_succ_step_of_weakSeed H hS h pol st.flat d) fun f hf => Ideal.mem_sup_left (m f hf)
  rw [← I.hat_eq h.down d] at rg
  obtain ⟨R₀, _, _, _, y₀, ι, st₀, loc, -, cm⟩ := exists_stalk p (x.pull (δ.comp (S.trunc _)))
  have o : IsOverStalk δ x y₀ ι := ⟨hS.1, h.par, st, st₀, loc, cm.symm, (IU_le_eis_ideal _).trans h.seed.eis_le⟩
  have s₀ : S.IsWeakSeedPoint (Pt.centre y₀) := by simpa only [← o.comm, Pt.centre_map] using h.down.seed
  have := isCohenMacaulay_stalk_of_weakSeed (δ := .id _) st₀ (by rwa [Pt.pull_id])
  obtain ⟨_, d'⟩ := (invWk H hS e' _).defines h
  obtain ⟨c₁, c₂, c₃⟩ := o.circ (e := e' (n + 1)) (μ := μ) (I.isCyc s₀ st₀.flat) (by rwa [← I.hat_map s₀, o.comm]) (central_character_sub_one_mem H hS.1 d')
    (J := Pa.toWeakEnds.weakHatIdealZero e' (x.pull δ)) rfl
  refine ⟨?_, red.mono ?_, by simpa only [point_map_parameterIdeal_eq_span, Pt.chr_pull, Pt.pull_pull, int_one, endLValue] using rankStep_sup_span_eq rg, ?_, c₁, c₂⟩
  · obtain ⟨σ, -, sp, -, k⟩ := rg
    obtain ⟨a, -, un⟩ := sp.unit
    simp only [point_map_parameterIdeal_eq_span, Pt.chr_pull]
    exact ⟨_, Ideal.subset_span ⟨a, rfl⟩, (le_sup_right.trans le_sup_left).trans ((k.quot a un).ge.trans (sup_le_sup_right le_sup_left _))⟩
  · rw [Ideal.map_iSup, ← Pt.pull_pull]
    exact iSup_le fun i => (Sheet.map_globalCharacterIdeal_trunc _ i).trans_le (Ideal.map_mono (IU_le_eis_ideal _))
  obtain ⟨t, q, γ, an, -, eq⟩ : ∃ t, Pa.toWeakEnds.weakHatIdealZero e' (x.pull δ) ⊔ Ideal.span {t} = Pa.toWeakEnds.weakHatIdealZero e' (x.pull δ) ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (x.pull δ) ∧
      let J := Pa.toWeakEnds.weakHatIdealZero e' (x.pull δ); ∃ γ, Ann J t γ ∧ Ann J γ t ∧ J ⊔ Ideal.span {t, γ} = J ⊔ Ideal.span {t, S.int μ F.dε} := by
    have cut := rankStep_sup_span_eq rg
    obtain ⟨σ, -, sp, -, k⟩ := rg
    obtain ⟨a, -, un⟩ := sp.unit
    refine ⟨_, ?_, c₃ a a.2 un _ rfl⟩
    rw [Ends.weakHatIdealZero, sup_right_comm, k.quot a un, ← cut, sup_right_comm]; simp only [point_map_parameterIdeal_eq_span, Pt.chr_pull]
  have (J K : Ideal R) (q : J ⊔ Ideal.span {t} = J ⊔ K) (an : Ann J t γ) : J.colon K = J ⊔ Ideal.span {γ} := Ideal.ext fun r => by
    have l : J ≤ Submodule.comap (LinearMap.mulLeft R r) J := fun _ => J.mul_mem_left r
    have := congr($q ≤ Submodule.comap (LinearMap.mulLeft R r) J).to_iff
    simp only [sup_le_iff, l, true_and, Ideal.span_singleton_le_iff_mem] at this
    rw [← an, mul_comm, Submodule.mem_colon]; exact this.symm
  rw [this _ _ q an, sup_right_comm]
  simpa only [Ideal.span_insert, ← sup_assoc, q] using eq

end ArtinAllFields.CyclicPatchedModules.Sd
end
