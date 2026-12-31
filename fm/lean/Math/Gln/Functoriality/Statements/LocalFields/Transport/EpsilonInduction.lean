import Gln.Functoriality.Statements.LocalFields.Transport.Defs
open Matrix MeasureTheory
noncomputable section
namespace LocalFieldTransport
namespace EpsilonInductionTransport
variable {k k' : LocalLanglandsLocalField.LF} {x y : LocalCorrespondence.LF} {n : ℕ}

theorem key (W : WeilDeligneTransport₂) (T : Tr k x) {ε' : LocalLanglandsLocalField.EpsilonSystem} {ε : LocalCorrespondence.EpsilonFactorFunction} (hE : T.EpsilonCompatible ε' ε)
    (ψ : AddChar x.K Circle) (V : LocalCorrespondence.WD x n) : ε' k (T.ps ψ) (T.wd V).tr = ε x ψ V.tr := by
  rw [W.tr k x T n V]; exact hE ψ V.tr

theorem keyF (W : WeilDeligneTransport₂) (T : Tr k x) {ε' : LocalLanglandsLocalField.EpsilonSystem} {ε : LocalCorrespondence.EpsilonFactorFunction} (hE : T.EpsilonCompatible ε' ε)
    (D' : LocalLanglandsLocalField.MeasureData k) (D : LocalCorrespondence.Ms x) (hD : D'.ψ = T.ps D.ψ) (V : LocalCorrespondence.WD x n) :
    (fun s => ε' k D'.ψ ((T.wd V).tr * LocalLanglandsLocalField.LF.weilNormComplexPow s)) = fun s => ε x D.ψ (V.tr * LocalCorrespondence.LF.nrm s) := by
  funext s
  have h : (T.wd V).tr * LocalLanglandsLocalField.LF.weilNormComplexPow s = fun w => (V.tr * LocalCorrespondence.LF.nrm s : x.W → ℂ) (T.θ w) := by
    funext w
    rw [Pi.mul_apply, Pi.mul_apply, W.tr k x T n V, T.nrm]
  rw [hD, h]; exact hE D.ψ _

theorem one_at (W : WeilDeligneTransport₂) (h2 : LocalFactorTransport₂) (T : Tr k x) {ε' : LocalLanglandsLocalField.EpsilonSystem} {ε : LocalCorrespondence.EpsilonFactorFunction} (hE : T.EpsilonCompatible ε' ε)
    (D' : LocalLanglandsLocalField.MeasureData k) (D : LocalCorrespondence.Ms x) (hD : D'.ψ = T.ps D.ψ) (σ τ : LocalCorrespondence.Irr x 1) (V V' : LocalCorrespondence.WD x 1) (Φ : k.W) :
    LocalLanglandsLocalField.HasLAndEpsilonFactors D' (T.irr σ) (T.irr τ) ((T.wd V).InverseLFactor Φ) ((T.wd V').InverseLFactor Φ)
      (fun s => ε' k D'.ψ ((T.wd V).tr * LocalLanglandsLocalField.LF.weilNormComplexPow s)) ↔
    LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ (V.WeilDeligneLFactorInv (T.θ Φ)) (V'.WeilDeligneLFactorInv (T.θ Φ)) fun s => ε x D.ψ (V.tr * LocalCorrespondence.LF.nrm s) := by
  rw [W.linv k x T 1 V Φ, W.linv k x T 1 V' Φ, keyF W T hE D' D hD V]
  exact h2 k x T D' D hD 1 1 σ τ _ _ _

theorem det_at (T : Tr k x) {a' : LocalLanglandsLocalField.ArtinMapFamily₂} {a : LocalCorrespondence.ArtinMapFamily} (hA : T.ArtinCompatible a' a) (V : LocalCorrespondence.WD x 1)
    (χ : x.Kˣ →* ℂˣ) :
    (∀ w, ((T.wd V).ρ w).det = ((χ.comp T.un) (a' k w) : ℂˣ)) ↔ ∀ w, (V.ρ w).det = (χ (a x w) : ℂˣ) := by
  constructor
  · intro h w
    obtain ⟨w', rfl⟩ := T.θ.surjective w
    rw [← hA w']; exact h w'
  · intro h w
    have := h (T.θ w)
    rw [← hA w] at this; exact this

theorem psi_tr (T : Tr k x) (T' : Tr k' y) {e' : LocalLanglandsLocalField.Ext k k'} {e : LocalCorrespondence.Ext x y}
    (htr : ∀ a, T.c (e'.tr a) = e.tr (T'.c a)) {D' : LocalLanglandsLocalField.MeasureData k} {D : LocalCorrespondence.Ms x} {E' : LocalLanglandsLocalField.MeasureData k'} {E : LocalCorrespondence.Ms y}
    (hD : D'.ψ = T.ps D.ψ) (hE : E'.ψ = T'.ps E.ψ) :
    (∀ b, E'.ψ b = D'.ψ (e'.tr b)) ↔ ∀ b, E.ψ b = D.ψ (e.tr b) := by
  rw [hD, hE]
  constructor
  · intro h b
    obtain ⟨b', rfl⟩ := T'.c.surjective b
    rw [← htr]; exact h b'
  · intro h b
    show E.ψ (T'.c b) = D.ψ (T.c (e'.tr b))
    rw [htr]; exact h _

theorem psi_f (T : Tr k x) (T' : Tr k' y) {e' : LocalLanglandsLocalField.Ext k k'} {e : LocalCorrespondence.Ext x y} (hX : T.ExtensionCompatible T' e' e)
    {D' : LocalLanglandsLocalField.MeasureData k} {D : LocalCorrespondence.Ms x} {E' : LocalLanglandsLocalField.MeasureData k'} {E : LocalCorrespondence.Ms y}
    (hD : D'.ψ = T.ps D.ψ) (hE : E'.ψ = T'.ps E.ψ) (h : ∀ b, D'.ψ b = E'.ψ (e'.f b)) :
    ∀ b, D.ψ b = E.ψ (e.f b) := by
  rw [hD, hE] at h
  intro b
  obtain ⟨b', rfl⟩ := T.c.surjective b
  rw [← hX.1]; exact h b'

end EpsilonInductionTransport
open EpsilonInductionTransport

theorem pe (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h2 : LocalFactorTransport₂) : EpsilonFactorTransport₂ := by
  intro k x T a' a ε' ε hA hE
  have sw := fun n => (W.bij k x T n).2
  have si := fun n => (I.bij k x T n).2
  constructor
  · rintro ⟨c1, c2, c3⟩
    refine ⟨fun D n V => ?_, fun D n m l V V' U hU => ?_, fun D σ τ χ V V' Φ hσ hτ hd hV hΦ => ?_⟩
    · obtain ⟨D', hD⟩ := (h1 k x T).1 D
      have := c1 D' n (T.wd V)
      rwa [hD, key W T hE] at this
    · obtain ⟨D', hD⟩ := (h1 k x T).1 D
      have := c2 D' n m l (T.wd V) (T.wd V') (T.wd U) (by
        rw [W.tr k x T, W.tr k x T, W.tr k x T]
        funext w; exact congrFun hU (T.θ w))
      rwa [hD, key W T hE, key W T hE, key W T hE] at this
    · obtain ⟨D', hD⟩ := (h1 k x T).1 D
      have hτ' : (T.irr τ).IsCentralCharacter₂ 1 := by
        have := (I.cc k x T 1 τ 1).2 hτ
        rwa [MonoidHom.one_comp] at this
      have := c3 D' (T.irr σ) (T.irr τ) (χ.comp T.un) (T.wd V) (T.wd V') (T.θ.symm Φ)
        ((I.cc k x T 1 σ χ).2 hσ) hτ' ((det_at T hA V χ).2 hd) ((W.dual k x T 1 V V').2 hV)
        (by rw [← T.deg, T.θ.apply_symm_apply]; exact hΦ)
      have := (one_at W h2 T hE D' D hD σ τ V V' (T.θ.symm Φ)).1 this
      rwa [T.θ.apply_symm_apply] at this
  · rintro ⟨c1, c2, c3⟩
    refine ⟨fun D' n V' => ?_, fun D' n m l V V' U hU => ?_, fun D' σ' τ' χ' V V' Φ hσ hτ hd hV hΦ => ?_⟩
    · obtain ⟨D, hD, -⟩ := (h1 k x T).2 D'
      obtain ⟨V, rfl⟩ := sw n V'
      rw [hD, key W T hE]; exact c1 D n V
    · obtain ⟨D, hD, -⟩ := (h1 k x T).2 D'
      obtain ⟨V, rfl⟩ := sw n V
      obtain ⟨V', rfl⟩ := sw m V'
      obtain ⟨U, rfl⟩ := sw l U
      rw [hD, key W T hE, key W T hE, key W T hE]
      refine c2 D n m l V V' U ?_
      funext w
      obtain ⟨w', rfl⟩ := T.θ.surjective w
      have := congrFun hU w'
      rw [W.tr k x T, W.tr k x T, W.tr k x T] at this
      exact this
    · obtain ⟨D, hD, -⟩ := (h1 k x T).2 D'
      obtain ⟨σ, rfl⟩ := si 1 σ'
      obtain ⟨τ, rfl⟩ := si 1 τ'
      obtain ⟨χ, rfl⟩ := (I.un k x T).2.1.2 χ'
      obtain ⟨V, rfl⟩ := sw 1 V
      obtain ⟨V', rfl⟩ := sw 1 V'
      refine (one_at W h2 T hE D' D hD σ τ V V' Φ).2 (c3 D σ τ χ V V' (T.θ Φ) ((I.cc k x T 1 σ χ).1 hσ) ?_
        ((det_at T hA V χ).1 hd) ((W.dual k x T 1 V V').1 hV) (by rw [T.deg]; exact hΦ))
      refine (I.cc k x T 1 τ 1).1 ?_
      rwa [MonoidHom.one_comp]

theorem pi (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h3 : ExtensionTransport) : PI := by
  intro k k' x y T T' ε' ε e' e hE hE' hX
  obtain ⟨-, -, h⟩ := h3 k k' x y T T'
  obtain ⟨-, htr, -, -, -, hind⟩ := h e' e hX
  constructor
  · intro c D E m n V V' U U' hψ hV hV'
    obtain ⟨D', hD⟩ := (h1 k x T).1 D
    obtain ⟨E', hE2⟩ := (h1 k' y T').1 E
    have := c D' E' m n (T'.wd V) (T'.wd V') (T.wd U) (T.wd U') ((psi_tr T T' htr hD hE2).2 hψ)
      ((hind m n V U).2 hV) ((hind m n V' U').2 hV')
    rwa [hD, hE2, key W T hE, key W T hE, key W T' hE', key W T' hE'] at this
  · intro c D' E' m n V V' U U' hψ hV hV'
    obtain ⟨D, hD, -⟩ := (h1 k x T).2 D'
    obtain ⟨E, hE2, -⟩ := (h1 k' y T').2 E'
    obtain ⟨V, rfl⟩ := (W.bij k' y T' m).2 V
    obtain ⟨V', rfl⟩ := (W.bij k' y T' m).2 V'
    obtain ⟨U, rfl⟩ := (W.bij k x T n).2 U
    obtain ⟨U', rfl⟩ := (W.bij k x T n).2 U'
    rw [hD, hE2, key W T hE, key W T hE, key W T' hE', key W T' hE']
    exact c D E m n V V' U U' ((psi_tr T T' htr hD hE2).1 hψ) ((hind m n V U).1 hV) ((hind m n V' U').1 hV')

theorem pn (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h3 : ExtensionTransport) : NaturalityTransport := by
  intro k k' x y T T' a' a ε' ε r' r e' e hA hE hR hA' hE' hR' hX c
  obtain ⟨-, -, h⟩ := h3 k k' x y T T'
  obtain ⟨hdeg, -, hnm, him, hres, -⟩ := h e' e hX
  refine ⟨fun w' w hw => ?_, fun hd => ⟨fun D' E' n V U hψ hV => ?_, fun n σ' τ' j hj => ?_⟩⟩
  · apply T.c.injective
    have h0 := c.1 (T'.θ w') (T.θ w) ((him w' w).1 hw)
    rw [hnm]
    rw [← hA w, ← hA' w'] at h0
    exact h0
  · obtain ⟨D, hD, -⟩ := (h1 k x T).2 D'
    obtain ⟨E, hE2, -⟩ := (h1 k' y T').2 E'
    obtain ⟨V, rfl⟩ := (W.bij k x T n).2 V
    obtain ⟨U, rfl⟩ := (W.bij k' y T' n).2 U
    rw [hD, hE2, key W T hE, key W T' hE']
    exact (c.2 (hdeg ▸ hd)).1 D E n V U (psi_f T T' hX hD hE2 hψ) ((hres n V U).1 hV)
  · obtain ⟨σ, rfl⟩ := (I.bij k x T n).2 σ'
    obtain ⟨τ, rfl⟩ := (I.bij k' y T' n).2 τ'
    rw [hR, hR']
    refine (hres n _ _).2 ((c.2 (hdeg ▸ hd)).2 n σ τ j fun g b => ?_)
    have h0 : j (σ.π (T.gm n (T.mg n g)) b) = τ.π (T'.gm n (GeneralLinearGroup.map e'.f (T.mg n g))) (j b) :=
      hj (T.mg n g) b
    have e2 : T'.gm n (GeneralLinearGroup.map e'.f (T.mg n g)) = GeneralLinearGroup.map e.f g := by
      refine Units.ext (Matrix.ext fun i l => ?_)
      show T'.c (e'.f (T.c.symm (g.val i l))) = e.f (g.val i l)
      rw [hX.1, T.c.apply_symm_apply]
    rw [T.glMap_glInverse, e2] at h0
    exact h0

end LocalFieldTransport
end
