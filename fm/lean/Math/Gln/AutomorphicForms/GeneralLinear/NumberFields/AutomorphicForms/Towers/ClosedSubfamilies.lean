import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open Filter AutomorphicGLn.Statement

namespace GeneralLinearForms.Link.R

theorem sequenceTheoremsPassToClosedSubfamily_holds : SequenceTheoremsPassToClosedSubfamily := by
  rintro k _ _ F E hE ⟨P⟩
  have sm (K Y) (σ : (sub F fun σ => E (F.α σ)).Form) (h : σ ∈ (sub F fun σ => E (F.α σ)).small K Y) : σ.1 ∈ F.small K Y := h
  have rg (σ : (sub F fun σ => E (F.α σ)).Form) (h : (sub F fun σ => E (F.α σ)).IsRegular σ) : F.IsRegular σ.1 := ⟨h.1, h.2, h.3, h.4⟩
  refine ⟨{
    rank_pos σ := P.rank_pos σ.1
    card_α σ := P.card_α σ.1
    card_arch σ := P.card_arch σ.1
    cond_ne σ := P.cond_ne σ.1
    ramified σ := P.ramified σ.1
    unitary σ := P.unitary σ.1
    dual σ := let ⟨τ, a, b, c⟩ := P.dual σ.1; ⟨⟨τ, (congrArg E (funext b)).mpr ((hE _ σ.2).1)⟩, a, b, c⟩
    twist σ t := let ⟨τ, a, b, c⟩ := P.twist σ.1 t; ⟨⟨τ, (congrArg E (funext b)).mpr ((hE _ σ.2).2 t)⟩, a, b, c⟩
    θ σ := P.θ σ.1
    bound σ := P.bound σ.1
    θ_le σ := P.θ_le σ.1
    tempered σ h := P.tempered σ.1 (rg σ h)
    regular σ h := P.regular σ.1 (rg σ h)
    L σ τ := P.L σ.1 τ.1
    rankinSelberg σ τ a b := (P.rankinSelberg σ.1 τ.1 a b).imp fun _ h =>
      ⟨h.card, h.unramified, h.bound, h.summable, h.eq, fun s e => h.analytic s (e.imp_left fun e e' => e (Subtype.ext e')),
        fun e => h.pole (congrArg Subtype.val e), h.equation⟩
    convexity m r := (P.convexity m r).imp fun c h σ τ a b i j s hs => ?_
    count K := (P.count K).imp fun c h => h.mono fun Y h => ?_
    zeroFree K := (P.zeroFree K).imp fun c h => h.mono fun Y h σ a τ b s i j e =>
      h σ.1 (sm K Y σ a) τ.1 (sm K Y τ b) s i j (e.imp_left fun e e' => e (Subtype.ext e')) }⟩
  · have := h σ.1 τ.1 a b i j s hs
    by_cases e : σ = τ
    · rw [ite_eq_left (congrArg Subtype.val e)] at this
      rw [ite_eq_left e]; exact this
    · rw [ite_eq_right fun e' => e (Subtype.ext e')] at this
      rw [ite_eq_right e]; exact this
  · exact ⟨h.1.of_injOn (sm K Y) Subtype.val_injective.injOn,
      le_trans (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn _ (sm K Y) Subtype.val_injective.injOn h.1)) h.2⟩

end GeneralLinearForms.Link.R
