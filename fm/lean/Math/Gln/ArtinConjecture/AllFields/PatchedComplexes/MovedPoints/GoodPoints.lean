import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Taylor
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n k : ℕ} {O Γ Γ' R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommRing R] [CommRing R']
  {Pa : Patched E O} [IsLocalRing R] [IsLocalRing R'] {e e' : ℕ → Bool} {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))} {δ : S.Tor N →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R}
  {𝔟 : Ideal (Iwasawa O Γ)} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {l : S.LevelClassGroup → Iwasawa O Γ}

scoped instance instIsCNLResidueField : IsCNL (ResidueField R) := {}

theorem val_field {A K K' : Type} [CommRing A] [Field K] [Field K'] {x : A →+* K} {Y : OperatorCalculus.Cx A} {z f : End Y} {j r} (c : OperatorCalculus.Cuts x z j) (g : K →+* K') :
    OperatorCalculus.Val (g.comp x) z j f (g r) ↔ OperatorCalculus.Val x z j f r := by
  obtain ⟨s, h⟩ := c.exists_val f
  rw [h.iff, (c.val_map g h).iff, c.ideal_map, ← map_sub]
  obtain e | e := (OperatorCalculus.ideal x z j).eq_bot_or_top <;> simp [e, Ideal.map_top, -map_sub]

theorem IsUltraMove.res {δ : S.Tor (k + 1) →ₜ* Γ} (u : IsUltraMove Pa z δ y) (g : R →+* R') [IsLocalHom g] {r s} (h : ResidueField.map g r = s) :
    Pa.LowVal z e δ ((residue R').comp (g.comp y)) l s ↔ Pa.LowVal z e δ ((residue R).comp y) l r := by
  rw [lowVal_iff, lowVal_iff, ← h]
  exact val_field ((u.map (residue R)).cuts e).1 (ResidueField.map g)

variable (Pa) in
def Word (z : List (S.LevelClassGroup → S.𝔸 O (k + 1))) (e : ℕ → Bool) (δ : S.Tor N →ₜ* Γ) (y : (ℕ → Iwasawa O Γ) →+* R) (𝔟 : Ideal (Iwasawa O Γ))
    (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) : Prop :=
  ∃ ls, IsSandwichWordSequence Pa 𝔟 δ (k + 1) (pz (δ.comp (EisensteinContinuation₃.head S _ N)) z) ls w ∧ ∀ l ∈ ls, IsLetter l ∧ ¬ Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S _ N)) ((residue R).comp y) l 0

theorem Word.mono (h : Word Pa z e δ y ⊥ w) : Word Pa z e δ y 𝔟 w := h.imp fun _ h => ⟨h.1.mono, h.2⟩

theorem Word.ls (h : Word Pa z e δ y 𝔟 w) (m) : AllLetters (w m) := h.elim fun _ h => h.1.1 m

theorem trunc_head {δ : S.Tor (N + 1) →ₜ* Γ} (le : k ≤ N) : (δ.comp (S.trunc N)).comp (EisensteinContinuation₃.head S k N) = δ.comp (EisensteinContinuation₃.head S k _) := by
  rw [trunc_eq, head_head le]

theorem Word.down {δ : S.Tor (N + 1) →ₜ* Γ} (h : Word Pa z e δ y 𝔟 w) (le : k + 1 ≤ N) : Word Pa z e (δ.comp (S.trunc N)) y 𝔟 fun m => Pa.down δ N (w m) := by
  rw [Word, trunc_head le]; exact h.imp fun _ h => ⟨h.1.down le, h.2⟩

theorem Word.push {y : (ℕ → Iwasawa O Γ') →+* R} {φ : Γ →ₜ* Γ'} (h : Word Pa z e δ (movedPointPullback y φ) ⊥ w) (u : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) (movedPointPullback y φ)) :
    Word Pa z e (φ.comp δ) y ⊥ fun m => pz φ (w m) := by
  obtain ⟨ls, a, b⟩ := h
  have := a.map φ
  rw [pz_pz_eq_pz_comp] at this
  exact ⟨_, this, List.forall_mem_map.2 fun l h => ⟨PolarWords.letter_push φ (b l h).1, (IsUltraMove.push (y := (residue R).comp y) (φ := φ) (u.map (residue R)) (b l h).1).not.2 (b l h).2⟩⟩

theorem word_map (u : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) y) (g : R →+* R') [IsLocalHom g] : Word Pa z e δ (g.comp y) 𝔟 w ↔ Word Pa z e δ y 𝔟 w := by
  simp only [Word, u.res g (map_zero _)]

theorem eis_le : (eisFrom S N O k).map (push O δ) ≤ 𝔟 ↔ (p : Iwasawa O Γ) ∈ 𝔟 ∧ ∀ i : Fin N, k ≤ i.1 → ∀ a ∈ S.U, of O (δ (S.emb i a)) - 1 ∈ 𝔟 :=
  (eisFrom_le (x := (push O δ).toRingHom)).trans (by simp [Pt.coe_chr])

theorem eis_head (le : n ≤ N) (h : (eisFrom S N O k).map (push O δ) ≤ 𝔟) : (eisFrom S n O k).map (push O (δ.comp (EisensteinContinuation₃.head S n N))) ≤ 𝔟 := by
  rw [eis_le] at h ⊢
  exact ⟨h.1, fun i hi a ha => by have := h.2 (i.castLE le) hi a ha; rwa [← head_emb] at this⟩

theorem global_iff {I : Ideal (S.𝔸 O N)} : I ≤ ((base y).pull δ).centre ↔ I.map (push O δ) ≤ (base y).centre := Iff.symm Ideal.map_le_iff_le_comap

theorem isMoveWord_iff : Pa.IsMoveWord z e δ y w ↔ Word Pa z e δ y ((eisFrom S N O (k + 1)).map (push O δ)) w := by
  have := sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 (eis_le.1 (le_refl ((eisFrom S N O (k + 1)).map (push O δ)))).1)
  exact ⟨fun ⟨a, b, ls, c, d⟩ => ⟨ls, ⟨a, by rwa [this], d⟩, c⟩, fun ⟨ls, ⟨a, b, d⟩, c⟩ => ⟨a, by rwa [this] at b, ls, c, d⟩⟩

theorem lowVal_ends {δ : S.Tor (k + 1) →ₜ* Γ} {R : Type} [CommRing R] (h : S.ends e' (k + 1) = S.ends e _) : Pa.LowVal (R := R) z e' δ = Pa.LowVal z e δ := by
  unfold Patched.LowVal Patched.on; rw [h]

section
variable (H : Pa.Imports) (h : Pa.IsGoodPt z e δ y)
include h

theorem good_p : (p : R) ∈ maximalIdeal R := map_natCast (base y) p ▸ Ideal.mem_comap.1 (eis_le.1 (global_iff.1 h.global)).1

theorem good_ends (he : S.ends e' (k + 1) = S.ends e _) : Pa.IsGoodPt z e' δ y :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, by rw [lowVal_ends he]; exact h.7, by simpa only [Patched.IsThetaZetaMeasure, lowVal_ends he] using h.8⟩

theorem good_head (lo : k + 1 ≤ n) (hi : n ≤ N) : Pa.IsGoodPt z e (δ.comp (EisensteinContinuation₃.head S n N)) y := by
  obtain ⟨ρ, hρ⟩ := h.par
  refine ⟨h.1, ⟨(EisensteinContinuation₃.head S N n).comp ρ, fun t => funext fun i => ?_⟩, h.3, lo, by rw [head_head lo]; exact h.5,
    global_iff.2 (eis_head hi (global_iff.1 h.6)), by rw [head_head lo]; exact h.7, fun i le => ?_⟩
  · change EisensteinContinuation₃.head S N n (ρ (δ (EisensteinContinuation₃.head S n N t))) i = _
    simp [hρ, head_apply, i.2.trans_le hi]
  · obtain ⟨c, μ, a, b⟩ := h.8 (i.castLE hi) le
    refine ⟨c, μ, fun f hf => ?_, b⟩
    have := link_head (Pa := Pa) (δ := δ) (k := k + 1) (f := f) hi i
    rw [link] at this
    rw [head_head lo, this]; exact a f hf

include H
theorem isUltraMove_of_isGoodPt : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) y := ⟨H, h.large, h.ultra⟩

theorem good_on : lowestRankIdeal Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) e ((residue R).comp y) = ⊥ :=
  (Ideal.eq_bot_or_top _).resolve_right fun k => h.on (((isUltraMove_of_isGoodPt H h).map _).zero.2 (k ▸ trivial))

theorem isFibreTaylorCondition_of_isGoodPt [CharP (ResidueField R) p] {i : Fin N} (le : k + 1 ≤ i.1) {μ} (hμ : Pa.IsThetaZetaMeasure z e δ ((residue R).comp y) i μ) : IsFibreTaylorCondition S μ := by
  obtain ⟨_, ν, a, b⟩ := h.8 i le
  rwa [show μ = ν from int_ext fun U c => by
    simpa only [good_on H h, Ideal.mem_bot, sub_eq_zero] using (low_sub (hμ _ (isFn_ind U c))).1 (a _ (isFn_ind U c))]

theorem good_bad {i : Fin N} (le : k + 1 ≤ i.1) : ∃ D : S.homs ℤ_[p] →+ ResidueField R, (∃ η, D η ≠ 0) ∧ ∀ η, D η ≠ 0 →
    ¬ Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S _ N)) ((residue R).comp y) (link Pa δ (k + 1) i fun g => ((PadicInt.toZMod ∘ η.1) g).val) 0 := by
  have := charP (good_p h)
  obtain ⟨_, μ, a, b⟩ := h.8 i le
  refine ⟨.mk' (S.int μ ·.1) fun x y => moment_add_right μ (isFn_of_mem x.2).continuous (isFn_of_mem y.2).continuous, b.3.elim fun η h => ⟨⟨η, h.1⟩, h.2⟩, fun η n v => n ?_⟩
  have := (low_sub (a _ (isFn_val (bar_mem η.2)))).1 v
  rw [good_on H h, sub_zero] at this
  exact (der_bar η.2 μ).symm.trans this

theorem exists_classes {y' : _ →+* R'} (h' : Pa.IsGoodPt z e' δ y') (i : Fin N) : ∃ η ∈ S.homs (ZMod p), k + 1 ≤ i.1 →
    ¬ Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S _ N)) ((residue R).comp y) (link Pa δ (k + 1) i fun g => (η g).val) 0 ∧
    ¬ Pa.LowVal z e' (δ.comp (EisensteinContinuation₃.head S _ N)) ((residue R').comp y') (link Pa δ (k + 1) i fun g => (η g).val) 0 := by
  by_cases le : k + 1 ≤ i.1
  swap
  · exact ⟨0, zero_mem _, (absurd · le)⟩
  obtain ⟨D, ⟨a, ha⟩, d⟩ := good_bad H h le
  obtain ⟨D', ⟨b, hb⟩, d'⟩ := good_bad H h' le
  obtain ⟨c, c1, c2⟩ : ∃ c, D c ≠ 0 ∧ D' c ≠ 0 := by
    by_contra! n
    have := n (a + b)
    rw [map_add, map_add, n a ha, not_not.1 (mt (n b) hb), add_zero, zero_add] at this
    exact hb (this ha)
  exact ⟨_, bar_mem c.2, fun _ => ⟨d c c1, d' c c2⟩⟩

theorem exists_exact : ∃ w, Word Pa z e δ y ⊥ w := by
  choose η a b using exists_classes H h h
  obtain ⟨ls, w, c, d⟩ := exists_isSandwichWordSequence H h.1.toFull h.1.l2 δ (k + 1) (ls_pz_of_ls (δ.comp (EisensteinContinuation₃.head S _ N)) (isUltraMove_of_isGoodPt H h).ls) a
  refine ⟨w, ls, c, fun l hl => ?_⟩
  obtain ⟨i, le, rfl⟩ := d l hl
  exact ⟨isLetter_link (isFn_val (a i)), (b i le).1⟩

theorem exists_two {y' : _ →+* R'} (h' : Pa.IsGoodPt z e' δ y') {φ : S.Tor N →ₜ* Γ} (s : Same ((eisFrom S N O (k + 1)).map (push O δ)) (k + 1) φ δ)
    (hz : pz (φ.comp (EisensteinContinuation₃.head S _ N)) z = pz (δ.comp (EisensteinContinuation₃.head S _ N)) z) :
    ∃ w, Pa.IsMoveWord z e δ y w ∧ Pa.IsMoveWord z e' δ y' w ∧ ∀ m, ∀ l ∈ w m, ∀ g, l g ∈ (push O φ).range := by
  choose η a b using exists_classes H h h'
  obtain ⟨ls, w, c, d⟩ := exists_isSandwichWordSequence H h.1.toFull h.1.l2 (.id _) (k + 1) (ls_pz_of_ls (EisensteinContinuation₃.head S _ N) (isUltraMove_of_isGoodPt H h).ls) a
  have m := (c.map φ).change bot_le s (c.map φ).1 fun _ => cg_refl _
  rw [pz_pz_eq_pz_comp, hz] at m
  have key {R : Type} [CommRing R] [IsLocalRing R] {y : _ →+* R} {e} (h : Pa.IsGoodPt z e δ y) (b : ∀ i : Fin N, k + 1 ≤ i.1 →
      ¬ Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S _ N)) ((residue R).comp y) (link Pa δ (k + 1) i fun g => (η i g).val) 0) :
      Pa.IsMoveWord z e δ y fun m => pz φ (w m) := by
    refine isMoveWord_iff.2 ⟨_, m, List.forall_mem_map.2 fun l hl => ?_⟩
    obtain ⟨i, le, rfl⟩ := d l hl
    have f := isFn_val (a i)
    rw [push_link φ f]
    exact ⟨isLetter_link f, fun v => b i le <| lowVal_iff.2 <| ((isUltraMove_of_isGoodPt H h).map (residue R)).isLimitValue_congr
      (fun x hx => (residue_eq_zero_iff _).2 (global_iff.1 h.6 hx)) (fun _ => List.forall_mem_singleton.2 (isLetter_link f))
      (fun _ => List.forall_mem_singleton.2 (isLetter_link f)) (fun _ => .cons (s.link le f) .nil) (lowVal_iff.1 v)⟩
  exact ⟨_, key h fun i h => (b i h).1, key h' fun i h => (b i h).2, fun m => List.forall_mem_map.2 fun l _ g => ⟨l g, rfl⟩⟩

theorem good_pull : Pa.IsGoodPt z e (.id _) (movedPointPullback y δ) := by
  have u := isUltraMove_comp_iff.1 ((isUltraMove_of_isGoodPt H h).map (residue R))
  refine ⟨h.1, ⟨.id _, fun _ => rfl⟩, h.3, h.4, (isUltraMove_comp_iff.1 (isUltraMove_of_isGoodPt H h)).3, by rw [Pt.pull_id]; exact h.6, fun v => ?_, fun i le => ?_⟩
  · have := u.zero.1 v
    rw [← u.lowestRankIdeal_comp_eq_pullback, good_on H h] at this
    exact one_ne_zero (Ideal.mem_bot.1 this)
  · obtain ⟨c, μ, a, b⟩ := h.8 i le
    exact ⟨c, μ, fun f hf => (u.push (isLetter_link hf)).1 (by rw [push_link δ hf]; exact a f hf), b⟩
end

theorem good_map (u : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) y) (g : R →+* R') [IsLocalHom g] : Pa.IsGoodPt z e δ (g.comp y) ↔ Pa.IsGoodPt z e δ y := by
  have c : ((base (g.comp y)).pull δ).centre = ((base y).pull δ).centre := congrArg (Ideal.comap ((base y).pull δ)) (maximalIdeal_comap g)
  have u' := u.map (residue R)
  refine ⟨fun h => ⟨h.1, h.2, h.3, h.4, u.3, h.6.trans c.le, (u.res g (map_one _)).not.1 h.7, fun i le => ?_⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, (u.map g).3, h.6.trans c.ge, (u.res g (map_one _)).not.2 h.7, fun i le => ?_⟩⟩
  all_goals have := charP (good_p h)
  · have := ((ResidueField.map g).charP_iff_charP p).2 this
    obtain ⟨μ, a⟩ := u'.exists_measure_of_isUltraMove e i
    exact ⟨inferInstance, μ, a, (isFibreTaylorCondition_mapCoeff_iff _ _).1 (isFibreTaylorCondition_of_isGoodPt u.1 h le (u'.isL_mapCoeff a (ResidueField.map g)))⟩
  · have := ((ResidueField.map g).charP_iff_charP p).1 this
    obtain ⟨_, μ, a, b⟩ := h.8 i le
    exact ⟨inferInstance, _, u'.isL_mapCoeff a (ResidueField.map g), (isFibreTaylorCondition_mapCoeff_iff _ _).2 b⟩

structure Free (k : ℕ) (δ : S.Tor N →ₜ* Γ) (y : (ℕ → Iwasawa O Γ) →+* R) (𝔟 : Ideal (Iwasawa O Γ)) : Prop where
  eis : (eisFrom S N O k).map (push O δ) ≤ 𝔟
  le : 𝔟 ≤ (base y).centre
  free : ∀ i, ∃ π : Γ →ₜ* S.LevelClassGroup, (∀ t, π (δ t) = S.art (t i)) ∧ 𝔟 ≤ Ideal.span {(p : Iwasawa O Γ)} ⊔ augIdeal O {g | π g = 1 ∧ of O g - 1 ∈ (base y).centre}

theorem Free.trunc {δ : S.Tor (N + 1) →ₜ* Γ} (h : Free k δ y 𝔟) : Free k (δ.comp (S.trunc N)) y 𝔟 :=
  ⟨trunc_eq (S := S) ▸ eis_head N.le_succ h.1, h.2, fun i => (h.3 i.castSucc).imp fun _ h => ⟨fun t => (h.1 (S.trunc N t)).trans (by
    rw [Fld.Lev.Sd.trunc_apply, Fin.snoc_castSucc]), h.2⟩⟩

theorem Free.map_le (h : Free k δ y 𝔟) : 𝔟.map (base y) ≤ maximalIdeal R := Ideal.map_le_iff_le_comap.2 h.2

theorem good_free (h : Pa.IsGoodPt z e δ y) : Free (k + 1) δ y ((eisFrom S N O (k + 1)).map (push O δ)) := by
  obtain ⟨ρ, hρ⟩ := h.par
  refine ⟨le_rfl, global_iff.1 h.6, fun i => ?_⟩
  have t (t) : S.art (ρ (δ t) i) = S.art (t i) := by rw [hρ]
  refine ⟨(S.art.comp (⟨Pi.evalMonoidHom (fun _ => S.H) i, continuous_apply i⟩ : S.Tor N →ₜ* S.H)).comp ρ, t, eis_le.2 ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self _),
    fun j le a ha => Ideal.mem_sup_right (Ideal.subset_span ⟨_, ⟨(t _).trans ?_, (eis_le.1 (global_iff.1 h.6)).2 j le a ha⟩, rfl⟩)⟩⟩
  rw [Fld.Lev.Sd.emb_apply]
  split_ifs
  exacts [(mem_U S).1 ha, map_one _]

end ArtinAllFields.CyclicPatchedModules.MovedPoints
