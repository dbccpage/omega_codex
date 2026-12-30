import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.InitialPoint
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences.Lw
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev MovedPoints
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {k N : ℕ} {O Γ A R K : Type} [CommRing O] [IsCoef p O] [CommGroup Γ]
  [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing A] [CommRing R] [Field K] {Pa : Patched E O} {e : ℕ → Bool} {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))}

theorem val_ultra [IsNoetherianRing A] {P : Ideal A} [P.IsPrime] {y : (ℕ → A) →+* R} (u : IsUltra P y) (ker : ∀ a ∈ P, y (fun _ => a) = 0) {Y : OperatorCalculus.Cx A} {z : End Y} {j}
    (c : OperatorCalculus.Cuts ((residue _).comp (algebraMap A (Localization.AtPrime P))) z j) {f : ℕ → End Y} {v : ℕ → A}
    (h : ∀ m, OperatorCalculus.Val ((residue _).comp (algebraMap A (Localization.AtPrime P))) z j (f m) (residue _ (algebraMap A _ (v m)))) : OperatorCalculus.Val y (OperatorCalculus.pows z) j (OperatorCalculus.seq f) (y v) := by
  obtain ⟨_, g, rfl⟩ := u
  have su : Function.Surjective ((residue (Localization.AtPrime P)).compLeft ℕ) := residue_surjective.comp_left
  obtain ⟨G, hG⟩ : ∃ G : _ →+* R, G.comp ((residue (Localization.AtPrime P)).compLeft ℕ) = g.comp UltraRing.mk := by
    refine ⟨_, RingHom.liftOfSurjective_comp _ su ⟨g.comp UltraRing.mk, fun x z => ?_⟩⟩
    obtain ⟨r, t, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian P)
    have mx : maximalIdeal (Localization.AtPrime P) = .span (.range (algebraMap A _ ∘ t)) := by
      rw [Set.range_comp, ← Ideal.map_span, Ideal.span, e, Localization.AtPrime.map_eq_maximalIdeal]
    choose c hc using fun m => Ideal.mem_span_range_iff_exists_fun.1 (mx.le ((residue_eq_zero_iff (x m)).1 (congrFun z m)))
    rw [show x = ∑ i, (c · i) * fun _ => algebraMap A _ (t i) from funext fun m => by simp [← hc]]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (ker _ (e.le (Submodule.subset_span ⟨i, rfl⟩)))
  refine ArtinAllFieldsProofs.ColonsAlongFlatMaps.val_pows (fun n => ?_) ?_
  · rw [← map_one (g.comp (OperatorCalculus.ultra (algebraMap A _))), ← sub_eq_zero, ← map_sub]
    exact ((OperatorCalculus.isMove_ultra _).map g).zero _ fun _ => (Filter.eventually_ge_atTop n).mono fun m l => by simp [l]
  rw [OperatorCalculus.ultra, ← RingHom.comp_assoc, ← hG]
  exact OperatorCalculus.RieszCalculus.val_seq (y := G) c h

theorem val_closed (H : Pa.Imports) (hS : S.Large) {δ : S.Tor (k + 1) →ₜ* Γ} (par : IsPar δ) {P} {y : (ℕ → Iwasawa O Γ) →+* R} (u : IsUltra P y)
    (ker : ∀ a ∈ P, base y a = 0) (hz : Pa.IsSeedWord (.id _) (P.comap (push O δ)) z) : ∃ c : Oˣ, ∀ l : ℕ → S.LevelClassGroup → _, (∀ m, IsLetter (l m)) →
      IsLimitValue Pa z δ e y (fun m => [l m]) (y fun m => (c : O) • integ (Pa.tail δ le_rfl 0) (l m)) := by
  have pr := u.1
  let x : Pt O Γ _ := (residue _).comp (algebraMap _ (Localization.AtPrime P))
  have x0 (a) : x a = 0 ↔ a ∈ P := (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _)
  have cen : x.centre = P := Ideal.ext fun a => (not_iff_comm.1 isUnit_iff_ne_zero.symm).trans (x0 a)
  have sd := hz.seed
  rw [ArtinAllFieldsProofs.ColonsAlongFlatMaps.comap_push_id₂] at sd
  have ad {𝔟} (le : (S.eis O _).map (push O δ) ≤ 𝔟) : Pa.IsAdapted δ 𝔟 P (pz δ z) := hz.toIsAdapted.map δ
    (Ideal.map_le_iff_le_comap.2 fun a ha => by rw [Ideal.mem_comap, Ideal.mem_comap, Iwasawa.push_id]; exact le (Ideal.mem_map_of_mem _ ha)) le_rfl
  refine (H.val_eis hS.polar e par (le_refl S)).imp fun c h l hl => ?_
  rw [IsLimitValue, onSeq_rep]
  refine val_ultra u ker (H.cuts (x := x) hS.polar e ⟨ad le_rfl, hz.full, par, pr, sd⟩ ⟨1, ?_⟩ fun a n => isUnit_iff_ne_zero.2 (mt (x0 a).1 n)) fun m => ?_
  · rw [pow_one, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
    exact fun a ha => (x0 _).2 (sd.eis_le ha)
  have := h x (pz δ z) (by rw [Pt.centre_pull, cen]; exact sd) (by rw [cen]; exact ad (Ideal.map_le_of_le_comap sd.eis_le))
    (fun i a ha => (x0 _).2 (sd.eis_le (IU_le_eis_ideal i ha))) [l m] (List.forall_mem_singleton.2 (hl m))
  rwa [List.map_singleton, List.prod_singleton] at this

variable {δ : S.Tor N →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)}

theorem word_map (H : Pa.Imports) [IsLocalRing R] (g : R →+* K) (h : Pa.IsGoodPt z e δ y) (h' : Pa.IsGoodPt z e δ (g.comp y)) (hw : Pa.IsMoveWord z e δ y w) :
    Pa.IsMoveWord z e δ (g.comp y) w := by
  have u : IsUltraMove Pa z _ y := ⟨H, h.large, h.ultra⟩
  refine ⟨hw.1, hw.2, hw.3.imp fun ls s => ⟨fun l m => ⟨(s.1 l m).1, fun v => (s.1 l m).2 ?_⟩, s.2⟩⟩
  obtain ⟨r, hr⟩ := u.exists_val e l
  have : residue R r = 0 := (residue_eq_zero_iff r).2 fun un => h'.on (((u.map g).map (residue K)).zero.2
    ((Ideal.eq_top_iff_one _).1 (Ideal.eq_top_of_isUnit_mem _ ((low_sub ((u.map g).val_map (residue K) (u.val_map g hr))).1 v)
      (by rw [sub_zero]; exact (un.map g).map _))))
  exact this ▸ u.val_map (residue R) hr

theorem val_of_defines [IsLocalRing R] [IsNoetherianRing R] {x : A →+* R} {Y : OperatorCalculus.Cx A} {z : End Y} {j I v} (c : OperatorCalculus.Cuts x z j)
    (d : OperatorCalculus.Defines x (maximalIdeal R) z j I v) (f) : OperatorCalculus.Val x z j f (v f) := by
  choose u h using c.exists_val
  exact (h f).iff.2 ((OperatorCalculus.Defines.unique (maximalIdeal_le_jacobson _) (c.defines h _) d).2 f)

theorem val_along (H : Pa.Imports) [IsLocalRing R] [IsNoetherianRing R] [FFinite p R] [FFinite p K] (g : R →+* K) (h : Pa.IsGoodPt z e δ y)
    (h' : Pa.IsGoodPt z e δ (g.comp y)) (hw : Pa.IsMoveWord z e δ y w) {I val} (df : OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) (topDeg F N) I val) :
    ∃ c : Oˣ, ∀ (l : ℕ → S.LevelClassGroup → _) r, (∀ m, IsLetter (l m)) → IsLimitValue Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) e y (fun m => [conv (Pa.tail δ le_rfl (k + 1)) (l m)]) r →
      g (val (Pa.onSeq δ e fun m => [l m])) = g (y (fun _ => algebraMap O _ c) * r) := by
  have u : IsUltraMove Pa z _ y := ⟨H, h.large, h.ultra⟩
  have hw' := word_map H g h h' hw
  obtain ⟨𝔰, hz, ul⟩ := h.ultra
  have nil {B : Type} [CommRing B] (q : R →+* B) (ker : ∀ a, g a = 0 → q a = 0) : IsNilpotent ((eisFrom S N O (k + 1)).map ((base (q.comp y)).pull δ)) := ⟨1, by
    rw [pow_one, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
    exact fun a m => ker _ (by_contra fun n => h'.global m (isUnit_iff_ne_zero.2 n))⟩
  have V (f) : OperatorCalculus.Val (g.comp y) (Pa.onSeq δ e w) (topDeg F N) f (g (val f)) := by
    obtain ⟨B, _, _, q, i, su, inj, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (q : R →+* B) (i : B →+* K),
      Function.Surjective q ∧ Function.Injective i ∧ i.comp q = g := ⟨g.range, _, inferInstance, _, g.range.subtype, g.rangeRestrict_surjective, Subtype.val_injective, rfl⟩
    have := IsLocalRing.of_surjective' q su
    have := IsLocalHom.of_surjective q su
    have := isNoetherianRing_of_surjective _ _ q su
    have : FFinite p B := .of_surjective q su
    have m := H.isGoodPt_map (e := e) q h.large h.pos hz ul
    have c := ((m.1.2 h).cuts H ((m.2 w).2 hw) (nil q ((injective_iff_map_eq_zero i).1 inj <| q ·))).1
    exact c.val_map i (val_of_defines c (df.map q (n := 1) ((pow_one _).trans_le (map_maximalIdeal_le q))) f)
  obtain ⟨C, ne⟩ := h'.cuts H hw' (nil g fun _ => id)
  refine (h'.val H hw').imp fun c hc l r hl v => (residue K).injective (sub_eq_zero.1 ?_)
  replace v := (u.map g).isLimitValue_map (residue K) (u.isLimitValue_map g v)
  rw [IsLimitValue, onSeq_rep] at v
  have := (C.val_map (residue K) (V _)).iff.1 (hc (fun m => [l m]) _ (fun m => List.forall_mem_singleton.2 (hl m)) v)
  rw [C.ideal_map, (Ideal.eq_bot_or_top _).resolve_right ne] at this
  simpa using this

theorem exists_lin {δ} (u : IsUltraMove Pa z δ y) : ∃ (d r : _) (φ : (ℕ → S.LevelClassGroup → Iwasawa O Γ) → _), r * y d = 1 ∧ (∀ l, IsLimitValue Pa z δ e y (fun m => [l m]) (r * y (φ l))) ∧
    ∀ (c : ℕ → Iwasawa O Γ) (l l' : ℕ → S.LevelClassGroup → Iwasawa O Γ), (∀ m, IsLetter (l m)) → (∀ m, IsLetter (l' m)) → φ (fun m => c m • l m + l' m) = c * φ l + φ l' := by
  have key {A : Type} [CommRing A] {y : (ℕ → A) →+* R} {Y : OperatorCalculus.Cx A} {z : End (OperatorCalculus.pi fun _ : ℕ => Y)} {j} (h : OperatorCalculus.Cuts y z j) :
      ∃ (d r : _) (φ : (ℕ → (Y ⟶ Y)) → ℕ → A), r * y d = 1 ∧ (∀ f, OperatorCalculus.Val y z j (OperatorCalculus.seq f) (r * y (φ f))) ∧
        ∀ (c : ℕ → A) (f g : ℕ → (Y ⟶ Y)), φ (fun m => c m • f m + g m) = c * φ f + φ g := by
    obtain ⟨d, r, t, φ, un, v⟩ := h.exists_coeff
    exact ⟨d, r, fun f => φ (((OperatorCalculus.seq f).f j).hom t), un, fun _ => v _, fun c f g => by rw [← smul_eq_mul, ← φ.map_smul, ← φ.map_add]; rfl⟩
  obtain ⟨d, r, φ, un, v, lin⟩ := key (u.cuts e).1
  refine ⟨d, r, fun l => φ fun m => Pa.on δ e [l m], un, fun _ => v _, fun c l l' h h' => .trans (congrArg φ (funext fun m => ?_)) (lin ..)⟩
  simp only [on_one]
  exact (basic e u.1 u.2 δ).linear S le_rfl _ _ _ (h m) (h' m)

end ArtinAllFields.CyclicPatchedModules.MeasureSequences.Lw
