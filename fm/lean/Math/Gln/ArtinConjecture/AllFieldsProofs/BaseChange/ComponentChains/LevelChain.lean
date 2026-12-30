import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Main
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Main
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ComponentChains.Height
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ComponentChains.FrobeniusGenerator
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ComponentChains.ClosedFibreComponents
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ComponentChains.IndependentClasses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GoodComponentLevelChain
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃ IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem zetaMul_one (S : F.Lev) : S.zetaMul 1 = S.zeta := by
  have : CA.IsCNL ℤ_[p] := {}
  rw [Lev.zetaMul, Lev.int_one]
  have h : (aug (Iwasawa ℤ_[p] S.LevelClassGroup) S.LevelClassGroup).toRingHom.comp ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor) = RingHom.id _ := by
    refine ringHom_ext' (maximalIdeal (Iwasawa ℤ_[p] S.LevelClassGroup)) ?_ (fun g => ?_) (fun a => ?_) fun g => ?_
    · exact PComplete.mem_maximalIdeal p _
    · rw [maximalIdeal_eq, mem_adicIdeal]
      simp [Pt.taylor, Pt.pull, Pt.germ, Pt.univ]
    · simp [Pt.taylor, Pt.pull, Pt.germ, Pt.univ, IsScalarTower.algebraMap_apply ℤ_[p] (Iwasawa ℤ_[p] S.LevelClassGroup) (Iwasawa (Iwasawa ℤ_[p] S.LevelClassGroup) S.LevelClassGroup)]
    · simp [Pt.taylor, Pt.pull, Pt.germ, Pt.univ]
  exact RingHom.congr_fun h S.zeta

theorem bar_mem_homs {S : F.Lev} {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) : bar η ∈ S.homs (ZMod p) :=
  ⟨fun a b => by simp only [bar, h.1 a b, map_add], fun g hg => by simp only [bar, h.2 g hg, map_zero]⟩

theorem σ_mem (S : F.Lev) : F.σ ∈ S.homs (ZMod p) := by
  obtain ⟨c, hc, -, hσ, -⟩ := F.exists_cyc
  exact funext hσ ▸ bar_mem_homs (hc S)

theorem two_lt_height {S : F.Lev} {𝔭 : Ideal S.Λ} [𝔭.IsPrime] (hp : (p : S.Λ) ∈ 𝔭) {η : Fin 2 → F.G → ℤ_[p]} {g : Fin 2 → F.G}
    (hη : ∀ i, η i ∈ S.homs ℤ_[p]) (hd : (Matrix.of fun i j => η i (g j)).det ≠ 0) (hg : ∀ i, of ℤ_[p] (S.toCl (g i)) - 1 ∈ 𝔭) :
    2 < 𝔭.height := by
  choose f hf using fun i => S.mem_homs_iff.1 (hη i)
  exact_mod_cast lt_height_of_det hp (g := fun j => S.toCl (g j)) (f := f) (by simpa only [hf] using hd) hg

theorem plain_of_height {T : F.Lev} (hT : T.Full) {𝔭 : Ideal T.Λ} [𝔭.IsPrime] (hp : (p : T.Λ) ∈ 𝔭) (h : 𝔭.height ≤ 2) : IsPlain T 𝔭 := by
  refine ⟨inferInstance, hp, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨g, η, hη, hd, hg⟩ := exists_kills hT
  choose f hf using fun i => T.mem_homs_iff.1 (hη i)
  exact (lt_height_of_det hp (g := fun j => T.toCl (g j)) (f := f) (by simpa only [hf] using hd) fun i => hc _ (hg i)).not_ge
    (h.trans (by norm_num))

variable {A : Type} [CommRing A] [CA.IsCNL A] [PComplete p A]

theorem p_mem_comap {T : F.Lev} {𝔓 : Ideal (Iwasawa A T.LevelClassGroup)} (h : fib T A ≤ 𝔓) : (p : T.Λ) ∈ 𝔓.comap (coef T A) := by
  rw [Ideal.mem_comap, map_natCast, ← map_natCast (algebraMap A (Iwasawa A T.LevelClassGroup))]
  exact h (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p A)))

theorem comp_height {T : F.Lev} {υ : Iwasawa A T.LevelClassGroup} {𝔓 : Ideal (Iwasawa A T.LevelClassGroup)} (h : IsComp T υ 𝔓) :
    (𝔓.comap (coef T A)).height ≤ 2 := by
  have := height_comap_coef_le (r := 1) (f := fun _ : Fin 1 => coef T A T.zeta) (padicIntHom p A) (P := 𝔓) (by rw [Set.range_const]; exact h.minimal)
  exact_mod_cast this

variable {S : F.Lev} {𝓝 : Set (Ideal S.Λ)} {ψ : F.G → ℤ_[p]} {υ θ Θ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup} {m m' : ℕ}

structure Inv (S : F.Lev) (𝓝 : Set (Ideal S.Λ)) (υ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup) (T : F.Lev) (𝔓 : Ideal (Iwasawa A T.LevelClassGroup)) (U : F.Lev)
    (𝔮 : Ideal (Iwasawa A U.LevelClassGroup)) : Prop where
  le : T ≤ U
  adm : Adm S 𝓝 U
  spares : Spares T U (𝔓.comap (coef T A))
  comp : IsComp U (υ U) 𝔮

theorem lower_toCl {U W : F.Lev} (a : U ≤ W) (g : F.G) : Lev.lower a (W.toCl g) = U.toCl g := by
  have := Cl.map_cl (K := F.G) (L := F.G) le_rfl a g.2
  rwa [cl_coe, cl_coe] at this

omit [PComplete p A] in
theorem map_fib_le {U V : F.Lev} (le : U ≤ V) : (fib V A).map (push A (Lev.lower le)).toRingHom ≤ fib U A := by
  rw [fib, Ideal.map_sup]
  refine sup_le_sup ?_ ?_
  · rw [Ideal.map_map]
    exact le_of_eq (congrArg (fun f => Ideal.map f (maximalIdeal A)) (push A (Lev.lower le)).comp_algebraMap)
  · rw [Ideal.map_le_iff_le_comap, tors, augIdeal_le]
    intro g hg
    simpa [Ideal.mem_comap, tors] using of_sub_one_mem_augIdeal (A := A) (show Lev.lower le g ∈ (CommGroup.torsion U.LevelClassGroup : Set U.LevelClassGroup) from
      MonoidHom.isOfFinOrder (Lev.lower le).toMonoidHom hg)

omit [CA.IsCNL A] in
theorem coef_down {U V : F.Lev} (le : U ≤ V) (x : V.Λ) : coef U A (down le x) = push A (Lev.lower le) (coef V A x) :=
  (push_mapCoeff ..).symm

theorem dvd_step (hF : IsFrame S 𝓝 ψ υ) (hθ : IsSystem S 𝓝 υ m θ)
    (low : ∀ (m : ℕ) (θ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup), IsSystem S 𝓝 υ m θ → ∀ T V : F.Lev, Adm S 𝓝 T → Adm S 𝓝 V → ∀ le : T ≤ V,
      ∀ 𝔓 : Ideal (Iwasawa A T.LevelClassGroup), 𝔓.IsPrime → fib T A ≤ 𝔓 → Spares T V (𝔓.comap (coef T A)) →
        ∃ e ∉ 𝔓, push A (Lev.lower le) (θ V) = e * θ T)
    (hΘ : IsSystem S 𝓝 υ m' Θ) {T : F.Lev} (hT : Adm S 𝓝 T) (hL : T.L2) {𝔓 : Ideal (Iwasawa A T.LevelClassGroup)} (h𝔓 : IsComp T (υ T) 𝔓)
    {U : F.Lev} {𝔮 : Ideal (Iwasawa A U.LevelClassGroup)} (i : Inv S 𝓝 υ T 𝔓 U 𝔮) {P} (hP : HoldsAtLargerLevel U P)
    (H : ∀ (V : F.Lev) (le : U ≤ V), Spares U V (𝔮.comap (coef U A)) → P V le → ∀ 𝔮', Inv S 𝓝 υ T 𝔓 V 𝔮' →
      𝔮'.comap (coef V A) ≤ (𝔮.comap (coef U A)).comap (down le) → DvdAt V 𝔮' (θ V) (Θ V)) :
    DvdAt U 𝔮 (θ U) (Θ U) := by
  have : 𝔓.IsPrime := h𝔓.minimal.1.1
  have : 𝔮.IsPrime := i.comp.minimal.1.1
  have fT : fib T A ≤ 𝔓 := le_sup_left.trans h𝔓.minimal.1.2
  have fU : fib U A ≤ 𝔮 := le_sup_left.trans i.comp.minimal.1.2
  have plT : IsPlain T (𝔓.comap (coef T A)) :=
    plain_of_height (full_mono hF.large.toFull hT.1) (p_mem_comap fT) (comp_height h𝔓)
  have plU : IsPlain U (𝔮.comap (coef U A)) :=
    plain_of_height (full_mono hF.large.toFull i.adm.1) (p_mem_comap fU) (comp_height i.comp)
  have h1 : ∀ᶠ w in fresh F, ∀ 𝔫 ∈ 𝓝, ¬ S.Collides 𝔫 w := (Filter.eventually_all_finite hF.finite).2 fun 𝔫 h𝔫 => (hF.plain 𝔫 h𝔫).fresh
  obtain ⟨V, le, a, hV⟩ := hP _ ((fresh_deep.and (h1.and (plU.fresh.and plT.fresh))) : ∀ᶠ w in fresh F, _)
  have hadm : Adm S 𝓝 V := ⟨⟨i.adm.1.le.trans le, fun w hw hS => (em (w ∈ U)).elim (fun h' => i.adm.1.deep w h' hS) fun h' => (a w hw h').1.1⟩,
    fun 𝔫 h𝔫 w hw hS => (em (w ∈ U)).elim (fun h' => i.adm.2 𝔫 h𝔫 w h' hS) fun h' => (a w hw h').2.1 𝔫 h𝔫⟩
  have spU : Spares U V (𝔮.comap (coef U A)) := fun w hw h' => (a w hw h').2.2.1
  have spT : Spares T V (𝔓.comap (coef T A)) := fun w hw hT' =>
    (em (w ∈ U)).elim (fun h' => i.spares w h' hT') fun h' => (a w hw h').2.2.2
  have hP' : fib V A ≤ 𝔮.comap (push A (Lev.lower le)).toRingHom :=
    Ideal.map_le_iff_le_comap.1 ((map_fib_le le).trans fU)
  have hυ : υ V ∉ 𝔮.comap (push A (Lev.lower le)).toRingHom := fun h => by
    obtain ⟨u, hu⟩ := hF.lower U V le i.adm hadm
    exact i.comp.notMem (hu ▸ Ideal.mul_mem_right _ _ h)
  have hz : coef V A V.zeta ∉ fib V A := notMem_fib_coef (padicIntHom p A)
    (zeta_notMem ⟨full_mono hF.large.toFull hT.1, hL⟩ (i.le.trans le) fun w hw hT' => by
      obtain ⟨g, hg, hn⟩ := not_forall₂.1 (spT w hw hT')
      refine ⟨g, hg, fun hfin => hn ?_⟩
      rw [Ideal.mem_comap, map_sub, map_one, mapCoeff_of]
      exact fT (Ideal.mem_sup_right (of_sub_one_mem_augIdeal hfin)))
  obtain ⟨u, hu⟩ := hθ.reduce V hadm
  have moved := memAt_move (p := p) (Θ := Θ V) hθ.pos ⟨u, hu⟩ hP' hυ hz fun Q hQ hmin => by
    have := hmin.1.1
    refine H V le spU hV Q ⟨i.le.trans le, hadm, spT, hmin, fun h => hυ (hQ h)⟩ fun x hx => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, coef_down]
    exact hQ hx
  obtain ⟨t, ht, hmem⟩ := moved
  obtain ⟨e, he, hθe⟩ := low m θ hθ U V i.adm hadm le 𝔮 inferInstance fU spU
  obtain ⟨e', he', hΘe⟩ := low m' Θ hΘ U V i.adm hadm le 𝔮 inferInstance fU spU
  refine ⟨push A (Lev.lower le) t * e', fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim ht he', ?_⟩
  have := Ideal.mem_map_of_mem (push A (Lev.lower le)).toRingHom hmem
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hΘe, ← mul_assoc] at this
  refine (show _ ≤ tors A U.LevelClassGroup ⊔ Ideal.span {θ U} from ?_) this
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  refine sup_le (Ideal.map_le_iff_le_comap.2 (augIdeal_le.2 fun g hg => Ideal.mem_sup_left ?_))
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_sup_right ?_))
  · simpa [tors] using of_sub_one_mem_augIdeal (A := A) (show Lev.lower le g ∈ (CommGroup.torsion U.LevelClassGroup : Set U.LevelClassGroup) from
      MonoidHom.isOfFinOrder (Lev.lower le).toMonoidHom hg)
  · rw [RingHom.coe_coe, hθe]
    exact Ideal.mul_mem_left _ e (Ideal.mem_span_singleton_self _)

theorem zetaMul_notMem_comap_coef {W V : F.Lev} {𝔭 : Ideal W.Λ} {f : Fin 2 → F.G → ℤ_[p]} (le : W ≤ V) {𝔮 : Ideal (Iwasawa A V.LevelClassGroup)}
    (hc : IsComp V (υ V) 𝔮) (hle : 𝔮.comap (coef V A) ≤ 𝔭.comap (down le)) (h0 : f 0 = 1)
    (P : ∀ 𝔯 ≤ 𝔭.comap (down le), 𝔯.IsPrime → (p : V.Λ) ∈ 𝔯 → (∀ i, V.zetaMul (f i) ∈ 𝔯) → Fintype.card (Fin 2) < 𝔯.height) :
    V.zetaMul (f 1) ∉ 𝔮.comap (coef V A) := fun hm => by
  have := hc.minimal.1.1
  have h2 := P _ hle inferInstance (p_mem_comap (le_sup_left.trans hc.minimal.1.2)) (Fin.forall_fin_two.2 ⟨by
    rw [h0, zetaMul_one]; exact hc.minimal.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), hm⟩)
  rw [Fintype.card_fin] at h2
  exact h2.not_ge (by exact_mod_cast comp_height hc)

theorem dvdAt_of_good (hF : IsFrame S 𝓝 ψ υ) (hθ : IsSystem S 𝓝 υ m θ) (hΘ : IsSystem S 𝓝 υ m' Θ)
    (low : ∀ (m : ℕ) (θ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup), IsSystem S 𝓝 υ m θ → ∀ T V : F.Lev, Adm S 𝓝 T → Adm S 𝓝 V → ∀ le : T ≤ V,
      ∀ 𝔓 : Ideal (Iwasawa A T.LevelClassGroup), 𝔓.IsPrime → fib T A ≤ 𝔓 → Spares T V (𝔓.comap (coef T A)) →
        ∃ e ∉ 𝔓, push A (Lev.lower le) (θ V) = e * θ T)
    (h : ∀ T, Adm S 𝓝 T → ∀ 𝔓, IsGood T ψ (υ T) 𝔓 → DvdAt T 𝔓 (θ T) (Θ T)) {T : F.Lev} (hT : Adm S 𝓝 T) (hL : T.L2)
    {𝔓 : Ideal (Iwasawa A T.LevelClassGroup)} (h𝔓 : IsComp T (υ T) 𝔓)
    (hsh : ∀ w ∈ S, T.Collides (𝔓.comap (coef T A)) w → w ∈ pPlaces p ∨ w.IsDeep F.G) : DvdAt T 𝔓 (θ T) (Θ T) := by
  have step := @dvd_step p _ E F A _ _ _ S 𝓝 ψ υ θ Θ m m' hF hθ low hΘ T hT hL 𝔓 h𝔓
  refine step ⟨le_rfl, hT, fun w hw hw' => absurd hw hw', h𝔓⟩ (ZetaIdealMembership.exists_level_homs_eq_smul_of_van T) fun U₁ l₁ sp₁ P₁ q₁ i₁ le₁ => ?_
  have := h𝔓.minimal.1.1
  have := i₁.comp.minimal.1.1
  have free₁ : U₁.IsZero (q₁.comap (coef U₁ A)) := by
    refine ⟨inferInstance, p_mem_comap (le_sup_left.trans i₁.comp.minimal.1.2), fun w hw hc => ?_,
      i₁.comp.minimal.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))⟩
    have hc' : T.Collides (𝔓.comap (coef T A)) w := (collides_down l₁).1 fun g hg => le₁ (hc g hg)
    have hwT : w ∈ T := by_contra fun hn => sp₁ w hw hn hc'
    have hwd : w ∈ pPlaces p ∨ w.IsDeep F.G :=
      (em (w ∈ S)).elim (fun hS => hsh w hS hc') fun hS => .inr (hT.1.deep w hwT hS)
    obtain ⟨η, g, hη, hd, hk⟩ := exists_two_homs U₁ (V := U₁.set \ T.set)
      (fun a ha v hv => ⟨(U₁.smul_mem_iff ha).2 hv.1, mt (T.smul_mem_iff ha).1 hv.2⟩)
      (fun v hv => ⟨hv.1, i₁.adm.1.deep v hv.1 fun hS => hv.2 (hT.1.le hS)⟩) P₁.2 hw (fun hv => hv.2 hwT) hwd
    exact (two_lt_height (p_mem_comap (le_sup_left.trans i₁.comp.minimal.1.2)) hη hd (hk _ hc)).not_ge (comp_height i₁.comp)
  have full : ∀ {U : F.Lev}, Adm S 𝓝 U → U.Full := fun hU => full_mono hF.large.toFull hU.1
  have free : ∀ {U V : F.Lev} (le : U ≤ V) (𝔭 : Ideal U.Λ) {𝔮 : Ideal (Iwasawa A V.LevelClassGroup)}, U.IsZero 𝔭 → Spares U V 𝔭 →
      IsComp V (υ V) 𝔮 → 𝔮.comap (coef V A) ≤ 𝔭.comap (down le) → V.IsZero (𝔮.comap (coef V A)) := fun {U V} le 𝔭 𝔮 h0 hs hc hle => by
    have := hc.minimal.1.1
    refine ⟨inferInstance, p_mem_comap (le_sup_left.trans hc.minimal.1.2), fun w hw hcol => ?_,
      hc.minimal.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))⟩
    have hc' : U.Collides 𝔭 w := (collides_down le).1 fun g hg => hle (hcol g hg)
    exact (em (w ∈ U)).elim (fun h' => h0.free w h' hc') fun h' => hs w hw h' hc'
  refine step i₁ (exists_level_zetaMul_notMem (full i₁.adm) free₁) fun U₂ l₂ sp₂ P₂ q₂ i₂ le₂ => ?_
  have z₂ := free l₂ _ free₁ sp₂ i₂.comp le₂
  obtain ⟨η, hη, hη0⟩ := P₂ _ le₂ z₂ ((comp_height i₂.comp).trans (by norm_num))
  have s₂ : IsSimple U₂ (q₂.comap (coef U₂ A)) :=
    isSimple_of_dzeta z₂ (bar_mem_homs hη) fun h' => hη0 ((dzeta_bar_mem z₂.p_mem hη).1 h')
  have jσ : IsJet U₂ (Matrix.vecCons 1 ![F.dε]) := isJet_classes (fun i => .inr (by fin_cases i; rfl))
    (linearIndependent_unique_iff.2 (F.σ_ne_zero))
  refine step i₂ (exists_level_card_lt_height (full i₂.adm) s₂ jσ) fun U₃ l₃ sp₃ P₃ q₃ i₃ le₃ => ?_
  have z₃ := free l₃ _ z₂ sp₃ i₃.comp le₃
  have ne₃ : U₃.zeta' ∉ q₃.comap (coef U₃ A) :=
    zetaMul_notMem_comap_coef (f := Matrix.vecCons 1 ![F.dε]) l₃ i₃.comp le₃ (Matrix.cons_val_zero _ _) (P₃ U₃ le_rfl sp₃)
  have s₃ : IsSimple U₃ (q₃.comap (coef U₃ A)) :=
    isSimple_of_dzeta z₃ (σ_mem U₃) fun h' => ne₃ ((dzeta_σ_mem z₃.p_mem).1 h')
  have hψ : ψ ∈ U₃.homs ℤ_[p] := S.homs_mono i₃.adm.1.le hF.hom
  have jψ : IsJet U₃ (Matrix.vecCons 1 ![ψ]) := isJet_classes (fun i => .inl (by fin_cases i; exact hψ))
    (linearIndependent_unique_iff.2 (let ⟨g, _, hg⟩ := hF.moves; fun e => hg (congrFun e g)))
  refine step i₃ (exists_level_card_lt_height (full i₃.adm) s₃ jψ) fun U₄ l₄ sp₄ P₄ q₄ i₄ le₄ => ?_
  have z₄ := free l₄ _ z₃ sp₄ i₄.comp le₄
  have tr₄ : U₄.zetaMul ψ ∉ q₄.comap (coef U₄ A) :=
    zetaMul_notMem_comap_coef (f := Matrix.vecCons 1 ![ψ]) l₄ i₄.comp le₄ (Matrix.cons_val_zero _ _) (P₄ U₄ le_rfl sp₄)
  refine h U₄ i₄.adm q₄ ⟨i₄.comp, z₄, fun h' => ?_, tr₄⟩
  have := le₄ ((dzeta_σ_mem z₄.p_mem).2 h')
  exact ne₃ ((dzeta_σ_mem z₃.p_mem).1 ((dzeta_mem_down z₃ l₄ sp₄ (σ_mem U₃)).1 this))

end ArtinAllFieldsProofs.GoodComponentLevelChain
