import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Rank
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.UnitBases
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable {e : ℕ → Bool} {z : List (S.LevelClassGroup → Iwasawa O Γ)} {x : Pt O Γ R}

def sandwichWord {α : Type} (a : ℕ) (z w : List α) : List α := (List.replicate a z).flatten ++ w ++ (List.replicate a z).flatten

theorem map_sand_eq_sand_map {α β : Type} (a) (z w : List α) (f : α → β) : (sandwichWord a z w).map f = sandwichWord a (z.map f) (w.map f) := by simp [sandwichWord]

theorem subset_sand {α : Type} (a) (z w : List α) : w ⊆ sandwichWord a z w := by simp [sandwichWord]

theorem on_sand_eq_pow_mul_mul_pow {δ : S.Tor (n + 1) →ₜ* Γ} (a) (w) : Pa.on δ e (sandwichWord a z w) = Pa.on δ e z ^ a * Pa.on δ e w * Pa.on δ e z ^ a := by
  simp only [sandwichWord, Patched.on, Chains.word, List.map_append, List.prod_append, List.map_flatten, List.map_replicate, List.prod_flatten, List.prod_replicate]

theorem val_zero {A : Type} [CommRing A] {x : A →+* R} {Y : Cx A} {w : End Y} {j} : OperatorCalculus.Val x w j 0 0 := OperatorCalculus.mem_ideal.1 (zero_mem _)

theorem val_sub {A : Type} [CommRing A] {x : A →+* R} {Y : Cx A} {w f g : End Y} {j r s} (h : OperatorCalculus.Val x w j f r) (k : OperatorCalculus.Val x w j g s) :
    OperatorCalculus.Val x w j (f - g) (r - s) := by
  simpa only [neg_one_smul, map_neg, map_one, neg_one_mul, sub_eq_add_neg] using h.add (k.smul (-1))

theorem nil_iff {y : Pt O Γ R} {I : Ideal (Iwasawa O Γ)} : IsNilpotent (I.map y) ↔ ∃ k : ℕ, I ^ k ≤ RingHom.ker y :=
  exists_congr fun k => by rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]

theorem hecke_le [IsLocalRing R] (y : Pt O (S.Tor N) R) (v) : (Pa.toEnds.hecke y v).natDegree ≤ N :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ h => (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.1 h)

variable (H : Pa.Imports) (hS : S.Polar)
include H hS

section
variable {δ : S.Tor (n + 1) →ₜ* Γ}

theorem exists_isSeedWord_sand (par : IsPar δ) {𝔰 : Ideal (Iwasawa O Γ)} [pr : 𝔰.IsPrime] (seed : S.IsSeedPt (𝔰.comap (push O δ)))
    (h : ∀ l ∈ z, IsLetter l ∧ integ (Pa.tail δ le_rfl 0) l ∉ 𝔰) : ∃ w, ∀ a, Pa.IsSeedWord δ 𝔰 (sandwichWord a z w) ∧ Pol δ (sandwichWord a z w) := by
  obtain ⟨w, k⟩ := H.exists_seedWord hS.1 hS.2 par seed
  obtain ⟨w, k, pol, -⟩ := exists_pol H hS.1 k.toIsAdapted (map_natCast (push O δ) p ▸ Ideal.mem_map_of_mem _ p_mem_eis)
    (Ideal.map_le_iff_le_comap.2 seed.eis_le)
  refine ⟨w, fun a => ⟨⟨adapted_pad k (subset_sand ..) fun l m => ?_, hS.1, par, pr, seed⟩, pol.imp fun _ m => ⟨subset_sand _ _ _ m.1, m.2⟩⟩⟩
  simp only [sandwichWord, List.mem_append, List.mem_flatten, List.mem_replicate] at m
  rcases m with (⟨_, ⟨-, rfl⟩, m⟩ | m) | ⟨_, ⟨-, rfl⟩, m⟩
  exacts [.inr (h l m), .inl m, .inr (h l m)]

omit H hS in
theorem exists_inters {A : Type} [CommRing A] (x : A →+* R) {Y Y' : Cx A} (f : Y ⟶ Y') :
    ∃ M : Submonoid (End Y × End Y'), ∀ a b, (a, b) ∈ M ↔ OperatorCalculus.Null x (a ≫ f - f ≫ b) := by
  have (a a' : Y ⟶ Y) (b b' : Y' ⟶ Y') (h : OperatorCalculus.Null x (a ≫ f - f ≫ b)) (k : OperatorCalculus.Null x (a' ≫ f - f ≫ b')) :
      OperatorCalculus.Null x ((a' ≫ a) ≫ f - f ≫ b' ≫ b) := fun i => OperatorCalculus.RieszCalculus.of_eq (((h i).precomp a').add ((k i).postcomp b)) (by simp)
  exact ⟨⟨⟨{m | OperatorCalculus.Null x (m.1 ≫ f - f ≫ m.2)}, this _ _ _ _⟩, null_self f⟩, fun _ _ => .rfl⟩

theorem hecke_comm (h : ∀ l ∈ z, IsLetter l) {w} (hw : w ∉ S) (i) :
    OperatorCalculus.Null x (End.of ((Pa.ch δ).hecke _ (F.prime w) i) * Pa.on δ e z - Pa.on δ e z * End.of ((Pa.ch δ).hecke _ (F.prime w) i) : End _) := by
  obtain ⟨M, k⟩ := exists_inters x ((Pa.ch δ).hecke (S.ends e _) (F.prime w) i)
  exact (k (Pa.on δ e z) (Pa.on δ e z)).1 (pair_prod z fun l hl => (k _ _).2 (inter_op ((basic H hS.1 δ e).comm w hw i (.zeta S le_rfl l (h l hl)))))

theorem val_hecke [IsLocalRing R] (h : IsAdaptedInitialPoint Pa δ z x) (c : OperatorCalculus.Cuts x (Pa.on δ (fun _ => true) z) (topDeg F (n + 1))) (nil : S.Nil (x.pull δ))
    {w} (hw : w ∉ S) (i) : OperatorCalculus.Val x (Pa.on δ (fun _ => true) z) (topDeg F (n + 1)) (End.of ((Pa.ch δ).hecke _ (F.prime w) i))
      ((Pa.toEnds.hecke (x.pull δ) (F.prime w)).coeff i) := by
  have I := inv H hS (fun _ => true) n
  have s := seedWord_spec H hS nil.seed
  have c₀ := I.cuts_seed nil
  have v : OperatorCalculus.Val (x.pull δ) (Pa.on (.id _) (fun _ => true) (Pa.seedWord (x.pull δ).centre)) (topDeg F (n + 1))
      ((Pa.ch (.id (S.Tor _))).hecke _ (F.prime w) i) ((Pa.toEnds.hecke (x.pull δ) (F.prime w)).coeff i) := by
    simp only [Patched.toEnds, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs
    · exact Classical.epsilon_spec (c₀.exists_val _)
    · rw [((basic H hS.1 _ _).degree w hw).2 i (by omega)]; exact val_zero
  obtain ⟨L, k, -, t⟩ := exists_lift H hS.1 (.id _) (fun _ => true) δ δ rfl
  have c' := L.cuts (x := x) c₀
  replace v := (OperatorCalculus.Cuts.val_lift (x := x) L c₀).2 v
  rw [k _ s.letter] at c' v
  rw [t w hw] at v
  have h' := (ad_of_word s).push h.par
  obtain ⟨m, sp⟩ := c'.riesz (topDeg F (n + 1))
  obtain ⟨u, un, hu⟩ := I.unit h c h' m
  obtain ⟨r, hr⟩ := c.exists_val (End.of ((Pa.ch δ).hecke _ (F.prime w) i))
  refine hr.iff.2 ((Ideal.unit_mul_mem_iff_mem _ un).1 (c.compare (a := 𝟙 _) (b := 𝟙 _) sp hu ?_ ?_ ?_ hr v))
  exacts [.inl (null_self ((Pa.ch δ).hecke _ (F.prime w) i)), hecke_comm H hS h.ad.1 hw i, hecke_comm H hS h'.ad.1 hw i]

variable [IsLocalRing R] [IsArtinianRing R]

theorem ideal_on_topDeg_eq_T_pull (h : IsAdaptedInitialPoint Pa δ z x) (e) : OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) = Pa.toEnds.T e (x.pull δ) :=
  (inv H hS e n).ideal_eq h ((inv H hS e n).art h).1 (AdicCompletionLimits.nil_of_isArtinianRing h.seed)

theorem val_hecke_topDeg_eq_coeff (h : IsAdaptedInitialPoint Pa δ z x) {w} (hw : w ∉ S) (i) : OperatorCalculus.Val x (Pa.on δ (fun _ => true) z) (topDeg F (n + 1))
    (End.of ((Pa.ch δ).hecke _ (F.prime w) i)) ((Pa.toEnds.hecke (x.pull δ) (F.prime w)).coeff i) :=
  val_hecke H hS h ((inv H hS _ n).art h).1 (AdicCompletionLimits.nil_of_isArtinianRing h.seed) hw i

theorem hecke_zero {y : Pt O (S.Tor (n + 1)) R} (on : Pa.toEnds.IsPointOfLocus (fun _ => true) y) {w} (hw : w ∉ S) : (Pa.toEnds.hecke y (F.prime w)).coeff 0 = 1 := by
  have h := ad_of_word (seedWord_spec H hS on.1.1)
  have v := val_hecke_topDeg_eq_coeff H hS h hw 0
  rw [((basic H hS.1 _ _).degree w hw).1, Pt.pull_id] at v
  exact val_unique v OperatorCalculus.val_one (by rw [ideal_on_topDeg_eq_T_pull H hS h, Pt.pull_id, on.2])
end

variable {δ : S.Tor (n + 2) →ₜ* Γ}

theorem rung [IsCNL R] [IsCM R] (h : IsAdaptedInitialPoint Pa δ z x) (pol : Pol δ z) (fl : x.Flat) {𝔯₀ v}
    (df : OperatorCalculus.Defines x (maximalIdeal R) (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯₀ v) :
    IsRankStep S (fun a => (x.chr (δ (S.emb (Fin.last _) a)) : R)) (e (n + 1))
      (fun f => v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f))) 𝔯₀ (Pa.toEnds.hat e (x.pull δ)) := by
  obtain ⟨B, _, _, _, u, g, st, _, f, rfl⟩ := exists_stalk p x
  have hu := (ad_map (x := u) g).1 h
  obtain ⟨v₀, d⟩ := (inv H hS e n).defines hu.down
  obtain ⟨_, -, -, k⟩ := (inv H hS e n).step h.par
  obtain ⟨𝔞, v', -, d', -, rg, -⟩ := k st hu pol d
  have le := (pow_one _).trans_le (map_maximalIdeal_le g)
  obtain ⟨rfl, c⟩ := (d.map g le).unique (maximalIdeal_le_jacobson _) df
  rw [(inv H hS e _).hat_eq h (d'.map g le)]
  have mp {δ : S.H → B} {b m 𝔯} : IsRankStep S δ b m 𝔯 𝔞 → IsRankStep S (g ∘ δ) b (g ∘ m) (𝔯.map g) (𝔞.map g) := by
    rintro ⟨σ, o, a, b, c⟩
    refine ⟨σ, o, ?_⟩
    simpa only [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Function.comp_def, map_sub, map_one, map_add, apply_ite g, map_mul, map_natCast,
      map_zero, Set.image_pair] using And.intro ((isSimple_map (f fl)).2 a) (And.intro ((reg_map (f fl)).2 b) ((isStep_map (f fl)).2 c))
  exact isRankStep_congr hS.1 (mp rg) fun _ _ => Ideal.mem_sup_left (c _)

theorem bdry (e) (par : IsPar δ) :
    ∃ B : Submonoid (End ((Pa.ch δ).Y (S.ends e _)) × End ((Pa.ch (δ.comp (S.trunc _))).Y (S.ends e _))),
    (∀ T (h : S ≤ T), ∃ c : Oˣ, ∀ l, IsLetter l → (End.of ((Pa.ch δ).Z _ T l), algebraMap O (Iwasawa O Γ) c •
      End.of ((Pa.ch (δ.comp (S.trunc _))).Z (S.ends e _) T (conv (shift ((δ.comp (S.glob (Fin.last _))).comp (lower h)) (Pa.katz T)) l))) ∈ B) ∧
    (∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → ∀ i, (End.of ((Pa.ch δ).hecke _ (F.prime w) (i + 1)),
      End.of ((Pa.ch (δ.comp (S.trunc _))).hecke (S.ends e _) (F.prime w) (i + 1)) -
        of O (δ (S.glob (Fin.last _) (S.toCl φ))) • End.of ((Pa.ch (δ.comp (S.trunc _))).hecke (S.ends e _) (F.prime w) i)) ∈ B) ∧
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] {x : Pt O Γ R} {z}, IsAdaptedInitialPoint Pa δ z x → S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker (x.pull δ) →
      ∀ {f g r}, (f, g) ∈ B → OperatorCalculus.Val x (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) g r →
        OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 2)) f r := by
  have I := inv H hS e
  obtain ⟨B, bz, bh, k⟩ := (I n).step par
  refine ⟨B, bz, bh, fun {R _ _ _ x z} h iu f f' r hf hr => ?_⟩
  obtain ⟨w, hw⟩ := exists_isSeedWord_sand H hS par (𝔰 := x.centre) h.seed fun l m => ⟨h.ad.1 l m, h.ad.2 l m⟩
  obtain ⟨a, sa⟩ := ((I _).art h).1.riesz (topDeg F (n + 2))
  obtain ⟨b, sb⟩ := ((I _).art h.down).1.riesz (topDeg F (n + 1))
  obtain ⟨s, hs⟩ := ((I _).art h).1.exists_val f
  have v₁ := val_sandwich (sa.mono (le_max_left a b)) (Pa.on δ e w) hs
  have v₂ := val_sandwich (sb.mono (le_max_right a b)) (Pa.on _ e (Pa.down δ (n + 1) w)) hr
  rw [← on_sand_eq_pow_mul_mul_pow] at v₁ v₂
  rw [Patched.down, Patched.down, ← map_sand_eq_sand_map] at v₂
  obtain ⟨h', pol⟩ := (hw (max a b)).imp_left ad_of_word
  rw [hs.iff, ideal_on_topDeg_eq_T_pull H hS h, ← ideal_on_topDeg_eq_T_pull H hS h', ← v₁.iff]
  have := isCompleteNoetherianLocal_mk R
  obtain ⟨B, _, _, _, u, g, st, _, -, rfl⟩ := exists_stalk p x
  have hu := (ad_map (x := u) g).1 h'
  obtain ⟨v, d⟩ := (I n).defines hu.down
  obtain ⟨𝔞, v', -, d', -, -, le, bd⟩ := k st hu pol d
  obtain ⟨-, i, t⟩ := cuts_ideal_val_comp_of_isArtinianRing d g
  obtain ⟨-, i', t'⟩ := cuts_ideal_val_comp_of_isArtinianRing d' g
  have := add_mem (Ideal.mem_map_of_mem g (bd f f' hf)) (Ideal.map_mono le (i.le ((t f').iff.1 v₂)))
  rw [Ideal.map_sup, Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker (g.comp (Pt.pull u δ))).2 iu, sup_bot_eq, ← i', map_sub, sub_add_sub_cancel] at this
  exact (t' f).iff.2 this

theorem exists_above (par : IsPar δ) {𝔰 : Ideal (Iwasawa O Γ)} [𝔰.IsPrime] (seed : S.IsSeedPt (𝔰.comap (push O δ))) {𝔟}
    (h : Pa.IsAdapted (δ.comp (S.trunc _)) 𝔟 𝔰 z) (a : ℕ) : ∃ z' w, Pa.IsSeedWord δ 𝔰 z' ∧ Pol δ z' ∧ Pa.down δ (n + 1) z' = sandwichWord a z w := by
  choose! up lt eq using fun l => H.exists_up hS.1 hS.2 (δ.comp (S.glob (Fin.last _))) (l := l)
  obtain ⟨w, k⟩ := exists_isSeedWord_sand H hS (z := z.map up) par seed (List.forall_mem_map.2 fun l m => ⟨lt l (h.1 l m), by
    rw [tail_zero, PolarWords.comp_lower, ← (lt l (h.1 l m)).integ_conv, eq l (h.1 l m)]; exact h.2 l m⟩)
  refine ⟨_, Pa.down δ (n + 1) w, (k a).1, (k a).2, (map_sand_eq_sand_map ..).trans (congrArg (sandwichWord a · _) ?_)⟩
  rw [tail_last, List.map_map]
  exact (List.map_congr_left fun l m => eq l (h.1 l m)).trans z.map_id

theorem rankStep_at_artinian_point [IsLocalRing R] [IsArtinianRing R] (par : IsPar δ) (seed : S.IsSeedPt (x.pull δ).centre) {δ'} (hδ : δ' = δ.comp (S.trunc _))
    (h : IsAdaptedInitialPoint Pa δ' z x) {m : _ → R}
    (hm : ∀ f, S.IsFn f → OperatorCalculus.Val x (Pa.on δ' e z) (topDeg F (n + 1)) ((Pa.ch δ').Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f)) (m f))
    {J} (hJ : J = (S.GlobalCharacterIdeal O (Fin.last _)).map (x.pull δ)) :
    Pa.toEnds.T e (x.pull δ) ⊔ J = Pa.toEnds.T e (x.pull δ') ⊔ J ⊔ Ideal.span {m 1 + if e (n + 1) then F.q * m F.dε else 0} ∧
    (Pa.toEnds.T e (x.pull δ) = ⊥ → ∃ t ∈ J, (tors O _ ≤ RingHom.ker (x.pull δ) → t * m F.dε ∈ J ^ 2) ∧ ∃ d, ∀ a ∈ S.U, ∃ γ,
      (x.chr (δ (S.emb (Fin.last _) a)) : R) - 1 = t * γ ∧ m (fun g => (S.kummerClass a g).val) - d * γ ∈ Ideal.span {(p : R)} ⊔ J) := by
  subst hδ
  have I := inv H hS e
  have := isCompleteNoetherianLocal_mk R
  obtain ⟨a, sa⟩ := ((I _).art h).1.riesz (topDeg F (n + 1))
  obtain ⟨z', w, h', pol, dn⟩ := exists_above H hS par (𝔰 := x.centre) seed h.ad a
  replace h' := ad_of_word h'
  obtain ⟨B, _, _, _, u, g, st, _, -, rfl⟩ := exists_stalk p x
  have hu := (ad_map (x := u) g).1 h'
  have := isCohenMacaulay_of_isStalk st hu.seed
  obtain ⟨m₀, 𝔯, 𝔞, rg, e₁, e₂, c⟩ : ∃ m₀ 𝔯 𝔞, IsRankStep S (fun a => (Pt.chr u (δ (S.emb (Fin.last _) a)) : B)) (e (n + 1)) m₀ 𝔯 𝔞 ∧
      Pa.toEnds.T e (Pt.pull (g.comp u) δ) = 𝔞.map g ∧ Pa.toEnds.T e (Pt.pull (g.comp u) (δ.comp (S.trunc _))) = 𝔯.map g ∧
      ∀ f, S.IsFn f → g (m₀ f) - m f ∈ 𝔯.map g := by
    obtain ⟨v, d⟩ := (I n).defines hu.down
    obtain ⟨-, i, t⟩ := cuts_ideal_val_comp_of_isArtinianRing d g
    exact ⟨_, _, _, rung H hS hu pol st.flat d, (I _).T_map hu.seed g, (I _).T_map hu.down.seed g,
      fun f hf => i.le ((t _).iff.1 (by rw [dn, on_sand_eq_pow_mul_mul_pow]; exact val_sandwich sa _ (hm f hf)))⟩
  replace hJ : (Ideal.span (Set.range fun a : S.U => (Pt.chr u (δ (S.emb (Fin.last _) a)) : B) - 1)).map g = J := by
    simp only [← Pt.chr_pull u δ, ← point_map_parameterIdeal_eq_span]; rw [Ideal.map_map, hJ]; rfl
  have cut := congrArg (Ideal.map g) (rankStep_sup_span_eq rg)
  simp only [Ideal.map_sup, hJ] at cut
  rw [e₁, e₂]
  refine ⟨cut.trans ?_, fun on => ?_⟩
  · have k (f hf) := Ideal.Quotient.eq.2 (Ideal.mem_sup_left (T := J) (c f hf))
    simp only [Ideal.map_span, sup_span_eq (_ ⊔ J), Set.image_singleton]
    cases e (n + 1) <;> simp [k _ isFn_one, k _ isFn_dε]
  rw [on, bot_sup_eq] at cut
  have c (f hf) := cut.ge (Ideal.mem_sup_left (Ideal.mem_sup_left (c f hf)))
  obtain ⟨σ, o, s, -, k⟩ := rg
  obtain ⟨a, -, un⟩ := s.unit
  have ex (b : S.U) : ∃ γ, (Pt.chr u (δ (S.emb (Fin.last _) b)) : B) - 1 - ((Pt.chr u (δ (S.emb (Fin.last _) a)) : B) - 1) * γ ∈ 𝔞 ∧
      g (Pt.chr u (δ (S.emb (Fin.last _) b))) - 1 = g ((Pt.chr u (δ (S.emb (Fin.last _) a)) : B) - 1) * g γ := by
    obtain ⟨γ, w, hw, q⟩ := mem_sup_span.1 ((k.quot a un).ge (Ideal.mem_sup_left (k.u_mem b)))
    rw [eq_sub_of_add_eq' q, mul_comm] at hw
    exact ⟨γ, hw, by simpa only [map_sub, map_one, map_mul, Ideal.mem_bot, sub_eq_zero] using on.le (Ideal.mem_map_of_mem g hw)⟩
  have tJ := hJ.le (Ideal.mem_map_of_mem g (Ideal.subset_span ⟨a, rfl⟩))
  refine ⟨_, tJ, fun tor => ?_, g (m₀ fun g => (S.kummerClass a g).val), fun b hb => ?_⟩
  · obtain ⟨γ, hγ, q⟩ := ex σ
    have one := (Pt.augIdeal_le_ker _).1 tor (S.emb (Fin.last _) σ)
      (((S.emb (Fin.last (n + 1))).toMonoidHom.comp S.U.subtype).isOfFinOrder (LocalRingTheory.finOrder o))
    rw [Pt.chr_pull] at one
    replace one : g (Pt.chr u (δ (S.emb (Fin.last _) σ))) = 1 := congrArg Units.val one
    have l := Ideal.mem_map_of_mem g ((k.gamma a γ un hγ).ge (Ideal.mem_sup_right (Ideal.subset_span (.inr rfl))))
    simp only [Ideal.span_insert, ← sup_assoc, Ideal.map_sup, hJ, ← cut] at l
    rw [Ideal.map_span, Set.image_singleton, mem_sup_span] at l
    obtain ⟨r, w, hw, l⟩ := l
    rw [pow_two]
    convert Ideal.mul_mem_mul tJ (sub_mem hw (c _ isFn_dε)) using 1
    rw [← l]; linear_combination r * one - r * q
  · obtain ⟨γ, hγ, q⟩ := ex ⟨b, hb⟩
    have l := Ideal.mem_map_of_mem g (k.law a ⟨b, hb⟩ γ (Ideal.mem_sup_left hγ))
    rw [Ideal.span_insert, sup_left_comm] at l
    simp only [Ideal.map_sup, hJ, ← cut] at l
    rw [Ideal.map_span, Set.image_singleton, map_natCast, map_sub, map_mul] at l
    refine ⟨g γ, q, ?_⟩
    convert sub_mem l (Ideal.mem_sup_right (c _ (isFn_kum_of_ample hS.1 hb))) using 1; ring

theorem on_trunc [IsLocalRing R] [IsArtinianRing R] {y : Pt O (S.Tor (n + 2)) R} (on : Pa.toEnds.IsPointOfLocus e y) (iu : S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker y) :
    Pa.toEnds.IsPointOfLocus e (y.pull (S.trunc _)) := by
  have h := ad_of_word (seedWord_spec H hS on.1.1)
  choose v hv using ((inv H hS e n).art h.down).1.exists_val
  have k := (rankStep_at_artinian_point H hS par_id h.seed rfl h.down (fun _ _ => hv _) rfl).1
  rw [Pt.pull_id, on.2, (Ideal.map_eq_bot_iff_le_ker _).2 iu, sup_bot_eq, sup_bot_eq] at k
  exact ⟨AdicCompletionLimits.nil_of_isArtinianRing on.1.1.trunc, (sup_eq_bot_iff.1 k.symm).1⟩

end ArtinAllFields.CyclicPatchedModules.Sd
