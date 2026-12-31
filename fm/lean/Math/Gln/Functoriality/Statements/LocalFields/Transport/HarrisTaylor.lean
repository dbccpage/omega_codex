import Gln.Functoriality.Statements.LocalFields.Transport.HarrisTaylorDefs
import Gln.Functoriality.Statements.LocalFields.Transport.PushPull
open Matrix MeasureTheory
noncomputable section
namespace LocalFieldTransport
namespace HarrisTaylorLocalField
open LocalFieldIsoFamily
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF}

theorem pull_ht (t : ∀ x, Σ k, Tr k x) (W : WeilDeligneTransport₂) (b2 : PHa) (b3 : PHp) {a' : LocalLanglandsLocalField.ArtinMapFamily₂} {ε' : LocalLanglandsLocalField.EpsilonSystem}
    {r' : LocalLanglandsLocalField.Rec} (h : LocalLanglandsLocalField.IsHarrisTaylorLocalCorrespondence a' ε' r') : LocalCorrespondence.IsHarrisTaylorCorrespondence (pullArtin t a') (pullEpsilon t ε') (pullR t W r') := by
  have h' := (LocalLanglandsLocalField.ht_iff _ _ _).1 h
  exact (LocalCorrespondence.ht_iff _ _ _).2 fun x =>
    ⟨(b2 _ x (t x).2 a' _ r' _ (artinCompatible_pullArtin a' _ rfl) (reciprocityCompatible_pull W r' _ rfl)).1 (h' _).1,
      (b3 _ x (t x).2 ε' _ r' _ (epsilonCompatible_pullEpsilon ε' _ rfl) (reciprocityCompatible_pull W r' _ rfl)).1 (h' _).2⟩

theorem uniq (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (b1 : TFa) (T : Tr k x) {a' : LocalLanglandsLocalField.ArtinMapFamily₂} {a : LocalCorrespondence.ArtinMapFamily}
    {ε' : LocalLanglandsLocalField.EpsilonSystem} {ε : LocalCorrespondence.EpsilonFactorFunction} {r' : LocalLanglandsLocalField.Rec} {r : LocalCorrespondence.Rec} (hA : T.ArtinCompatible a' a) (hE : T.EpsilonCompatible ε' ε)
    (hR : T.ReciprocityCompatible r' r) (hU : LocalCorrespondence.Unique a ε r) (D' : LocalLanglandsLocalField.MeasureData k) (r'' : ∀ n, LocalLanglandsLocalField.Irr k n → LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n)
    (c1 : ∀ (σ : LocalLanglandsLocalField.Irr k 1) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r'' 1 σ).ρ w).det = ω (a' k w))
    (c2 : ∀ n m (π : LocalLanglandsLocalField.Irr k n) (π' : LocalLanglandsLocalField.Irr k m) (U : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k (n * m)) Φ,
      (r'' n π).IsTensorProduct₂ (r'' m π') U → LocalLanglandsLocalField.LF.deg Φ = -1 →
      ∃ Pd, LocalLanglandsLocalField.FacAll D' π π' (U.InverseLFactor Φ) Pd (U.weilDeligneEpsilon ε' Φ D'.ψ))
    (n : ℕ) (σ : LocalLanglandsLocalField.Irr k n) : (r'' n σ).Iso (r' k n σ) := by
  have hs : ∀ n (σ : LocalCorrespondence.Irr x n), ∃ V, T.wd V = r'' n (T.irr σ) := fun n σ => (W.bij k x T n).2 _
  choose r₁ hr using hs
  obtain ⟨D, e, -⟩ := (h1 k x T).2 D'
  have key := hU x D r₁ (fun σ ω hω w => ?_) (fun n m π π' U Φ hT hΦ => ?_)
  · obtain ⟨σ₀, rfl⟩ := (I.bij k x T n).2 σ
    rw [hR n σ₀, ← hr n σ₀]
    exact (W.iso k x T n _ _).2 (key n σ₀)
  · obtain ⟨w, rfl⟩ := T.θ.surjective w
    have e1 := c1 (T.irr σ) (ω.comp T.un) ((I.cc k x T 1 σ ω).2 hω) w
    rw [← hr 1 σ] at e1
    have e' : ((r₁ 1 σ).ρ (T.θ w)).det = ((ω (T.un (a' k w)) : ℂˣ) : ℂ) := e1
    rw [hA w] at e'
    exact e'
  · obtain ⟨Φ, rfl⟩ := T.θ.surjective Φ
    obtain ⟨Pd, this⟩ := c2 n m (T.irr π) (T.irr π') (T.wd U) Φ
      (by rw [← hr n π, ← hr m π']; exact (W.ten k x T _ _ _ _ _ _).2 hT)
      (by rw [← T.deg]; exact hΦ)
    rw [W.linv k x T _ U Φ, e, W.eps k x T ε' ε _ U Φ D.ψ hE] at this
    exact ⟨Pd, (b1 k x T D' D e n m π π' _ _ _).1 this⟩

end HarrisTaylorLocalField

open LocalFieldIsoFamily HarrisTaylorLocalField in
theorem htK (h : LocalCorrespondence.HarrisTaylorCorrespondence) (E : TEx) (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h3 : ExtensionTransport) (a1 : ArtinMapTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI)
    (a4 : PLa) (a5 : PLb) (b1 : TFa) (b2 : PHa) (b3 : PHp) : LocalLanglandsLocalField.HarrisTaylorLocalFields := by
  refine ⟨fun k D' n m π π' => ?_, fun a' ε' ha he => ⟨?_, fun r => ⟨fun hr k D' r'' c1 c2 => ?_, ⟨fun hr => ?_, fun hr => ?_⟩⟩⟩⟩
  · obtain ⟨x, ⟨T⟩⟩ := E.1 k
    obtain ⟨D, e, -⟩ := (h1 k x T).2 D'
    obtain ⟨σ, rfl⟩ := (I.bij k x T n).2 π
    obtain ⟨τ, rfl⟩ := (I.bij k x T m).2 π'
    obtain ⟨f, hf, hu⟩ := h.1 x D n m σ τ
    exact ⟨f, (b1 k x T D' D e n m σ τ _ _ _).2 hf, fun g hg => hu g ((b1 k x T D' D e n m σ τ _ _ _).1 hg)⟩
  · choose X hS using E.1
    let S : ∀ k, Tr k (X k) := fun k => (hS k).some
    have hk : ∀ k, ∃ r₁ : LocalLanglandsLocalField.Rec, LocalLanglandsLocalField.HarrisTaylorAtField a' r₁ k ∧ LocalLanglandsLocalField.HtP ε' r₁ k := by
      intro k
      obtain ⟨t, ht⟩ := family E (S k)
      obtain ⟨r, hr⟩ := (h.2 _ _ (isArtinMap_pull t a1 ha) (pull_eps t h3 a2 a3 he)).1
      have hr' := (LocalCorrespondence.ht_iff _ _ _).1 hr (X k)
      exact ⟨pushReciprocity S I r, (b2 k _ (S k) a' _ _ r (artinCompatible_pullArtin a' _ ht) (reciprocityCompatible_pushReciprocity S I r k)).2 hr'.1,
        (b3 k _ (S k) ε' _ _ r (epsilonCompatible_pullEpsilon ε' _ ht) (reciprocityCompatible_pushReciprocity S I r k)).2 hr'.2⟩
    choose r₁ hr₁ using hk
    exact ⟨fun k => r₁ k k, (LocalLanglandsLocalField.ht_iff _ _ _).2 fun k => hr₁ k⟩
  · obtain ⟨x, ⟨T⟩⟩ := E.1 k
    obtain ⟨t, ht⟩ := family E T
    have hU := ((h.2 _ _ (isArtinMap_pull t a1 ha) (pull_eps t h3 a2 a3 he)).2 (pullR t W r)).1
      (pull_ht t W b2 b3 hr)
    exact uniq W I h1 b1 T (artinCompatible_pullArtin a' T ht) (epsilonCompatible_pullEpsilon ε' T ht) (reciprocityCompatible_pull W r T ht) hU D' r'' c1 c2
  · refine (LocalLanglandsLocalField.isLLC_iff _ _ _).2 fun k => ?_
    obtain ⟨x, ⟨T⟩⟩ := E.1 k
    obtain ⟨t, ht⟩ := family E T
    have hL := ((h.2 _ _ (isArtinMap_pull t a1 ha) (pull_eps t h3 a2 a3 he)).2 (pullR t W r)).2.1
      (pull_ht t W b2 b3 hr)
    have hL' := (LocalCorrespondence.isLLC_iff _ _ _).1 hL x
    exact ⟨(a4 k x T a' _ r _ (artinCompatible_pullArtin a' T ht) (reciprocityCompatible_pull W r T ht)).2 hL'.1,
      (a5 k x T ε' _ r _ (epsilonCompatible_pullEpsilon ε' T ht) (reciprocityCompatible_pull W r T ht)).2 hL'.2⟩
  · refine (LocalLanglandsLocalField.ht_iff _ _ _).2 fun k => ?_
    obtain ⟨x, ⟨T⟩⟩ := E.1 k
    obtain ⟨t, ht⟩ := family E T
    have hH := ((h.2 _ _ (isArtinMap_pull t a1 ha) (pull_eps t h3 a2 a3 he)).2 (pullR t W r)).2.2
      (isLocalLanglandsCorrespondence_pull t W a4 a5 hr)
    have hH' := (LocalCorrespondence.ht_iff _ _ _).1 hH x
    exact ⟨(b2 k x T a' _ r _ (artinCompatible_pullArtin a' T ht) (reciprocityCompatible_pull W r T ht)).2 hH'.1,
      (b3 k x T ε' _ r _ (epsilonCompatible_pullEpsilon ε' T ht) (reciprocityCompatible_pull W r T ht)).2 hH'.2⟩
end LocalFieldTransport
end
