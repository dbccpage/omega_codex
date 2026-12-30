import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.MeasureTwists.LargeLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LargeLevelJetDerivation
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev} {W : Type} [CommRing W] [IsCoef p W]

theorem homs_mono {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (le : S ≤ T) : η ∈ T.homs ℤ_[p] := by
  refine ⟨h.1, fun g hg => ?_⟩
  obtain ⟨c, hc⟩ := (Lev.isFn_of_mem h).mono le
  have h0 : η 1 = 0 := by simpa using h.1 1 1
  rw [← h0, hc]
  exact congrArg c (((QuotientGroup.eq_one_iff g).2 hg).trans (map_one T.toCl).symm)

theorem comap_coef_push (le : T ≤ V) (𝔓 : Ideal (Iwasawa W T.LevelClassGroup)) :
    (𝔓.comap (push W (Lev.lower le))).comap (coef V W) = (𝔓.comap (coef T W)).comap (down le) := by
  ext x
  simp only [Ideal.mem_comap]
  show push W (Lev.lower le) (mapCoeff V.LevelClassGroup (padicIntHom p W) x) ∈ 𝔓 ↔ mapCoeff T.LevelClassGroup (padicIntHom p W) (push ℤ_[p] (Lev.lower le) x) ∈ 𝔓
  rw [push_mapCoeff]

theorem push_tors (le : T ≤ V) : tors W V.LevelClassGroup ≤ (tors W T.LevelClassGroup).comap (push W (Lev.lower le)) :=
  augIdeal_le.2 fun a ha => by
    rw [Ideal.mem_comap, map_sub, map_one, push_of]
    exact tors_gen ((Lev.lower le).toMonoidHom.isOfFinOrder ha)

theorem fib_le_comap (le : T ≤ V) {𝔓 : Ideal (Iwasawa W T.LevelClassGroup)} (h : fib T W ≤ 𝔓) :
    fib V W ≤ 𝔓.comap (push W (Lev.lower le)) := by
  refine sup_le ?_ ((push_tors le).trans (Ideal.comap_mono (le_sup_right.trans h)))
  rw [IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_comap, map_natCast]
  exact h natCast_mem_fib

theorem diff_eq (θ : Iwasawa W T.LevelClassGroup) (e : Iwasawa W T.LevelClassGroup) :
    diff T (e * θ) = diff T e * θ + (e + (F.q : Iwasawa W T.LevelClassGroup) * diff T e) * diff T θ ∧
      diffInv T (e * θ) = diffInv T e * θ + (e - (F.q : Iwasawa W T.LevelClassGroup) * diffInv T e) * diffInv T θ := by
  constructor
  · rw [diff, ← D, D_comb _ _ Lev.isFn_dε _ dε_comb, map_natCast]; simp only [diff, D]; ring
  · rw [diffInv, ← D, D_comb _ _ level_isFn_dinv _ dinv_mul, map_neg, map_natCast]; simp only [diffInv, D]; ring

theorem push_diff (le : T ≤ V) (x : Iwasawa W V.LevelClassGroup) :
    push W (Lev.lower le) (diff V x) = diff T (push W (Lev.lower le) x) ∧
      push W (Lev.lower le) (diffInv V x) = diffInv T (push W (Lev.lower le) x) :=
  ⟨push_D Lev.isFn_dε le x, push_D level_isFn_dinv le x⟩

theorem linkAt_down {le : T ≤ V} {𝔓 : Ideal (Iwasawa W T.LevelClassGroup)} [hP : 𝔓.IsPrime] (hf : fib T W ≤ 𝔓)
    {θ Θ : Iwasawa W V.LevelClassGroup} {θ' Θ' : Iwasawa W T.LevelClassGroup} (hθ : ∃ e ∉ 𝔓, push W (Lev.lower le) θ = e * θ')
    (hΘ : ∃ e ∉ 𝔓, push W (Lev.lower le) Θ = e * Θ') (h : LinkAt V (𝔓.comap (push W (Lev.lower le))) θ Θ) :
    ∀ f ∈ ({Θ', diff T Θ'} : Set _), MemAt 𝔓 (tors W T.LevelClassGroup ⊔ Ideal.span {θ', diff T θ'}) f := by
  obtain ⟨e, he, eθ⟩ := hθ
  obtain ⟨c, hc, eΘ⟩ := hΘ
  let φ := push W (Lev.lower le)
  let I := tors W T.LevelClassGroup ⊔ Ideal.span {θ', diff T θ'}
  have le' : tors W V.LevelClassGroup ⊔ Ideal.span {θ, diff V θ} ≤ I.comap φ := by
    refine sup_le ((push_tors le).trans (Ideal.comap_mono le_sup_left)) (Ideal.span_le.2 ?_)
    rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
    · rw [show φ x = e * θ' from eθ]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span (Or.inl rfl)))
    · rw [show φ (diff V θ) = diff T (φ θ) from (push_diff le θ).1, show φ θ = e * θ' from eθ, (diff_eq θ' e).1]
      exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span (Or.inl rfl))))
        (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span (Or.inr rfl))))
  obtain ⟨s₁, hs₁, e₁⟩ := h Θ (Or.inl rfl)
  obtain ⟨s₂, hs₂, e₂⟩ := h (diff V Θ) (Or.inr rfl)
  replace e₁ : φ s₁ * (c * Θ') ∈ I := by
    have := le' e₁
    rwa [Ideal.mem_comap, map_mul, show φ Θ = c * Θ' from eΘ] at this
  replace e₂ : φ s₂ * (diff T c * Θ' + (c + (F.q : Iwasawa W T.LevelClassGroup) * diff T c) * diff T Θ') ∈ I := by
    have := le' e₂
    rwa [Ideal.mem_comap, map_mul, show φ (diff V Θ) = diff T (φ Θ) from (push_diff le Θ).1, show φ Θ = c * Θ' from eΘ,
      (diff_eq Θ' c).1] at this
  rintro f (rfl | rfl)
  · exact ⟨φ s₁ * c, hP.mul_notMem hs₁ hc, by rwa [mul_assoc]⟩
  · refine ⟨φ s₁ * c * φ s₂ * (c + (F.q : Iwasawa W T.LevelClassGroup) * diff T c), hP.mul_notMem (hP.mul_notMem (hP.mul_notMem hs₁ hc) hs₂) fun k => hc ?_, ?_⟩
    · simpa using sub_mem k (𝔓.mul_mem_right (diff T c) (hf q_mem_fib))
    · convert sub_mem (I.mul_mem_left (φ s₁ * c) e₂) (I.mul_mem_left (φ s₂ * diff T c) e₁) using 1
      ring

def BigUp (T : F.Lev) (𝔭 : Ideal T.Λ) (k : ℕ) (f : Fin k → F.G → ℤ_[p]) (V : F.Lev) (_ : T ≤ V) : Prop :=
  ∀ U (hU : T ≤ U), V ≤ U → Spares T U 𝔭 → Big U (𝔭.comap (down hU)) k f

theorem spares_up {𝔭 : Ideal S.Λ} (le : S ≤ T) (le' : T ≤ V) (h : Spares S V 𝔭) : Spares T V (𝔭.comap (down le)) :=
  fun w hw hn k => h w hw (fun h' => hn (le h')) ((collides_down le).1 k)

theorem memAt_link {𝓝 : Set (Ideal S.Λ)} {ψ : F.G → ℤ_[p]} {υ θ Θ : ∀ T : F.Lev, Iwasawa W T.LevelClassGroup} {m : ℕ}
    (hF : IsFrame S 𝓝 ψ υ) (hθ : IsSystem S 𝓝 υ 1 θ) (hΘ : IsSystem S 𝓝 υ m Θ) (h : HasLinks S 𝓝 ψ υ θ Θ)
    (hh : ∀ U : F.Lev, ClosedFibreHeightBound U W)
    (hlow : ∀ (T V : F.Lev) (n : ℕ) (θ : ∀ T : F.Lev, Iwasawa W T.LevelClassGroup), IsSystem S 𝓝 υ n θ → Adm S 𝓝 T → Adm S 𝓝 V → ∀ (le : T ≤ V)
      (𝔓 : Ideal (Iwasawa W T.LevelClassGroup)), 𝔓.IsPrime → fib T W ≤ 𝔓 → Spares T V (𝔓.comap (coef T W)) →
      ∃ e ∉ 𝔓, push W (Lev.lower le) (θ V) = e * θ T)
    (hyp441 : ∀ (T : F.Lev), Adm S 𝓝 T → ∀ {𝔭 : Ideal T.Λ}, IsPlain T 𝔭 → ∀ {P}, HoldsAtLargerLevel T P →
      ∃ V, ∃ le : T ≤ V, Adm S 𝓝 V ∧ Spares T V 𝔭 ∧ P V le)
    (hT : Adm S 𝓝 T) {𝔓 : Ideal (Iwasawa W T.LevelClassGroup)} [h𝔓 : 𝔓.IsPrime] (hυ : υ T ∉ 𝔓) (hs : IsSimple T (𝔓.comap (coef T W)))
    (h' : coef T W T.zeta' ∈ 𝔓) : MemAt 𝔓 (tors W T.LevelClassGroup ⊔ Ideal.span {θ T, diff T (θ T) * diffInv T (θ T)}) (Θ T) := by
  by_cases ht : tors W T.LevelClassGroup ≤ 𝔓
  swap
  · obtain ⟨s, hs, hs'⟩ := SetLike.not_le_iff_exists.1 ht
    exact ⟨s, hs', Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hs)⟩
  have hf : fib T W ≤ 𝔓 := by
    refine sup_le ?_ ht
    rw [IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
    simpa using hs.p_mem
  set 𝔭 := 𝔓.comap (coef T W) with h𝔭
  have hS := full_mono hF.large.toFull hT.1
  have hplain : IsPlain T 𝔭 := isPlain_of_isZero hS hs.toIsZero
  have hψ : ψ ∈ T.homs ℤ_[p] := homs_mono hF.hom hT.1.le
  have hlink0 : HoldsAtLargerLevel T fun V le => V.IsLink (𝔭.comap (down le)) := exists_level_isLink hS hs h'
  have h𝒬 : {w | ¬ T.Collides 𝔭 w ∧ w.IsDeep F.G} ∈ fresh F := (hplain.fresh.and (fresh_deep.mono fun _ h => h.1))
  have step : ∀ {k : ℕ} {f : Fin k → F.G → ℤ_[p]} {A : ∀ V : F.Lev, T ≤ V → Prop},
      (∀ V, T ≤ V → IsJet V f) → HoldsAtLargerLevel T A → (∀ V U (hV : T ≤ V) (hVU : V ≤ U), Spares T U 𝔭 → A V hV → A U (hV.trans hVU)) →
      HoldsAtLargerLevel T fun V le => (Spares T V 𝔭 → A V le) ∧ BigUp T 𝔭 k f V le := by
    intro k f A hj hA mono
    refine hA.bind h𝒬 fun V hV new hAV => ?_
    have sp : Spares T V 𝔭 := fun w hw hn => (new w hw hn).1
    have deep : T.DeepLE V := ⟨hV, fun w hw hn => (new w hw hn).2⟩
    intro 𝒬 hQ
    obtain ⟨U, hU, newU, norms_le_uniformBound⟩ := exists_level_card_lt_height (full_mono hS deep) (hs.up hV sp) (hj V hV) 𝒬 hQ
    refine ⟨U, hU, newU, fun spU => mono V U hV hU spU hAV, fun X hX leX spX 𝔮 hle hq hp hz => ?_⟩
    have := norms_le_uniformBound X leX (spares_up hV (hU.trans leX) spX) 𝔮 (by rw [Ideal.comap_comap, down_down]; exact hle) hq hp hz
    simpa using this
  have jmono : ∀ V : F.Lev, T ≤ V → IsJet V ![1, F.dε, ψ] := fun V le => by
    refine isJet_classes (η := ![F.dε, ψ]) (Fin.forall_fin_two.2 ⟨Or.inr rfl, Or.inl (homs_mono hψ le)⟩) ?_
    obtain ⟨g, hg, hg'⟩ := hF.moves
    have hg0 : bar F.dε g = 0 := by
      have e := F.ε_eq g
      rw [hg, Units.val_one, left_eq_add] at e
      simp [bar, (mul_eq_zero.1 e).resolve_left F.cast_q_ne_zero]
    rw [linearIndependent_fin2]
    refine ⟨fun e => hg' ?_, fun a e => F.σ_ne_zero ?_⟩
    · simpa using congrFun e g
    · have ha : a = 0 := by
        have := congrFun e g
        simp [hg0, hg'] at this
        exact this
      exact (show bar F.dε = 0 by simpa [ha] using e.symm)
  have jone : ∀ V : F.Lev, T ≤ V → IsJet V ![1, F.dε] := fun V _ =>
    isJet_classes (η := ![F.dε]) (fun i => Or.inr (by simp)) (linearIndependent_unique_iff.2 F.σ_ne_zero)
  have up : ∀ V U (hV : T ≤ V) (hVU : V ≤ U), Spares T U 𝔭 → V.IsLink (𝔭.comap (down hV)) →
      U.IsLink (𝔭.comap (down (hV.trans hVU))) := fun V U hV hVU sp hl => by
    have := isLink_up hl hVU (spares_up hV hVU sp)
    rwa [Ideal.comap_comap, down_down] at this
  have L1 := step jone hlink0 up
  have L2 := step (f := ![1, F.dε, ψ]) jmono L1 fun V U hV hVU sp hl =>
    ⟨fun _ => up V U hV hVU sp (hl.1 fun w hw hn => sp w (hVU hw) hn), fun X hX le => hl.2 X hX (hVU.trans le)⟩
  have L3 := step (f := ![1, F.dε, F.dε * F.dε]) (fun V _ => isJet_second V) L2 fun V U hV hVU sp hl =>
    ⟨fun _ => ⟨fun _ => up V U hV hVU sp ((hl.1 fun w hw hn => sp w (hVU hw) hn).1 fun w hw hn => sp w (hVU hw) hn),
      fun X hX le => (hl.1 fun w hw hn => sp w (hVU hw) hn).2 X hX (hVU.trans le)⟩, fun X hX le => hl.2 X hX (hVU.trans le)⟩
  obtain ⟨V, le, hV, sp, hA, hb3'⟩ := hyp441 T hT hplain L3
  obtain ⟨hB, hb3⟩ := hA sp
  obtain ⟨hC, hb2⟩ := hB sp
  have hlink := hC sp
  clear L1 L2 L3 step hA hB hC
  set 𝔓' := 𝔓.comap (push W (Lev.lower le)) with h𝔓'
  have e𝔭 : 𝔓'.comap (coef V W) = 𝔭.comap (down le) := comap_coef_push le 𝔓
  have hυ' : υ V ∉ 𝔓' := fun k => hυ (Ideal.mem_of_dvd _ (hF.lower T V le hT hV).dvd k)
  have hf' : fib V W ≤ 𝔓' := fib_le_comap le hf
  obtain ⟨u, hu⟩ := hθ.reduce V hV
  rw [pow_one] at hu
  have atV : MemAt 𝔓' (tors W V.LevelClassGroup ⊔ Ideal.span {θ V, diff V (θ V) * diffInv V (θ V)}) (Θ V) := by
    refine memAt_level (ψ := ψ) (hh V) hu hf' hυ' (e𝔭 ▸ hlink) (e𝔭 ▸ hb2 V le le_rfl sp) (e𝔭 ▸ hb3 V le le_rfl sp)
      (e𝔭 ▸ hb3' V le le_rfl sp) fun P hP leP fP hlP hψP => ?_
    obtain ⟨U, leU, hU, spU, hlinkU⟩ := h V hV P hP (fun k => hυ' (leP k)) hlP hψP
    exact linkAt_down fP (hlow V U 1 θ hθ hV hU leU P hP fP spU) (hlow V U m Θ hΘ hV hU leU P hP fP spU) hlinkU
  obtain ⟨e, he, eθ⟩ := hlow T V 1 θ hθ hT hV le 𝔓 h𝔓 hf sp
  obtain ⟨c, hc, eΘ⟩ := hlow T V m Θ hΘ hT hV le 𝔓 h𝔓 hf sp
  obtain ⟨s, hs', k⟩ := atV
  let φ := push W (Lev.lower le)
  refine ⟨φ s * c, h𝔓.mul_notMem hs' hc, ?_⟩
  have le' : tors W V.LevelClassGroup ⊔ Ideal.span {θ V, diff V (θ V) * diffInv V (θ V)} ≤
      (tors W T.LevelClassGroup ⊔ Ideal.span {θ T, diff T (θ T) * diffInv T (θ T)}).comap φ := by
    refine sup_le ((push_tors le).trans (Ideal.comap_mono le_sup_left)) (Ideal.span_le.2 ?_)
    rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
    · rw [show φ (θ V) = e * θ T from eθ]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span (Or.inl rfl)))
    · rw [map_mul, show φ (diff V (θ V)) = diff T (φ (θ V)) from (push_diff le _).1,
        show φ (diffInv V (θ V)) = diffInv T (φ (θ V)) from (push_diff le _).2, show φ (θ V) = e * θ T from eθ,
        (diff_eq _ e).1, (diff_eq _ e).2]
      refine Ideal.mem_sup_right (Ideal.mem_span_pair.2 ⟨diff T e * (diffInv T e * θ T + (e - (F.q : Iwasawa W T.LevelClassGroup) * diffInv T e) * diffInv T (θ T)) +
        diffInv T e * ((e + (F.q : Iwasawa W T.LevelClassGroup) * diff T e) * diff T (θ T)),
        (e + (F.q : Iwasawa W T.LevelClassGroup) * diff T e) * (e - (F.q : Iwasawa W T.LevelClassGroup) * diffInv T e), ?_⟩)
      ring
  have := le' k
  rwa [Ideal.mem_comap, map_mul, show φ (Θ V) = c * Θ T from eΘ, ← mul_assoc] at this

end ArtinAllFieldsProofs.LargeLevelJetDerivation
