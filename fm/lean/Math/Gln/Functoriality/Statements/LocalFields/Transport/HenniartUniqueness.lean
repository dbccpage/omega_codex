import Gln.Functoriality.Statements.LocalFields.Transport.Defs
open Matrix MeasureTheory
noncomputable section
namespace LocalFieldTransport
namespace CorrespondenceClausesTransport
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF}

theorem fam (I : IrreducibleTransport₂) (T : Tr k x) {j : ℕ} (d : Fin j → ℕ) (P : (∀ i, LocalLanglandsLocalField.Irr k (d i)) → Prop) :
    (∀ σ, P σ) ↔ ∀ σ : ∀ i, LocalCorrespondence.Irr x (d i), P (fun i => T.irr (σ i)) := by
  refine ⟨fun h σ => h _, fun h σ => ?_⟩
  choose σ₀ hσ using fun i => (I.bij k x T (d i)).2 (σ i)
  have e : (fun i => T.irr (σ₀ i)) = σ := funext hσ
  exact e ▸ h σ₀

section A
variable (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (T : Tr k x) {a' : LocalLanglandsLocalField.ArtinMapFamily₂} {a : LocalCorrespondence.ArtinMapFamily} {r' : LocalLanglandsLocalField.Rec} {r : LocalCorrespondence.Rec}
include W I

theorem inj (hR : T.ReciprocityCompatible r' r) : (∀ n (σ τ : LocalLanglandsLocalField.Irr k n), σ.Iso τ ↔ (r' k n σ).Iso (r' k n τ)) ↔
    ∀ n (σ τ : LocalCorrespondence.Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ) := by
  refine forall_congr' fun n => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun σ => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun τ => ?_
  rw [hR n σ, hR n τ, I.iso, W.iso]

theorem surj (hR : T.ReciprocityCompatible r' r) : (∀ n (V : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n), ∃ σ, (r' k n σ).Iso V) ↔
    ∀ n (V : LocalCorrespondence.WD x n), ∃ σ, (r x n σ).Iso V := by
  refine forall_congr' fun n => ?_
  rw [(W.bij k x T n).2.forall]
  refine forall_congr' fun V => ?_
  rw [(I.bij k x T n).2.exists]
  refine exists_congr fun σ => ?_
  rw [hR n σ, W.iso]

omit W in
theorem cc (hA : T.ArtinCompatible a' a) (hR : T.ReciprocityCompatible r' r) :
    (∀ n (σ : LocalLanglandsLocalField.Irr k n) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r' k n σ).ρ w).det = ω (a' k w)) ↔
    ∀ n (σ : LocalCorrespondence.Irr x n) ω, σ.IsCentralCharacter ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w) := by
  refine forall_congr' fun n => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun σ => ?_
  rw [(I.un k x T).2.1.2.forall]
  refine forall_congr' fun ω => ?_
  refine imp_congr (I.cc k x T n σ ω) ?_
  rw [T.θ.surjective.forall]
  refine forall_congr' fun w => ?_
  rw [hR n σ]
  change ((r x n σ).ρ (T.θ w)).det = ((ω (T.un (a' k w)) : ℂˣ) : ℂ) ↔ _
  rw [hA w]

omit W in
theorem tw (hA : T.ArtinCompatible a' a) (hR : T.ReciprocityCompatible r' r) :
    (∀ n (σ τ : LocalLanglandsLocalField.Irr k n) (χ : k.Kˣ →* ℂˣ), Continuous χ → σ.IsTwistByCharacter χ τ →
      ∃ X : GL (Fin n) ℂ, (r' k n τ).N * X.val = X.val * (r' k n σ).N ∧
        ∀ w, (r' k n τ).ρ w * X.val = (χ (a' k w) : ℂ) • (X.val * (r' k n σ).ρ w)) ↔
    ∀ n (σ τ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsDetCharacterTwist χ τ →
      ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
        ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w) := by
  refine forall_congr' fun n => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun σ => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun τ => ?_
  rw [(I.un k x T).2.1.2.forall]
  refine forall_congr' fun χ => ?_
  refine imp_congr ((I.un k x T).2.2 χ) (imp_congr (I.tw k x T n σ τ χ) ?_)
  refine exists_congr fun X => ?_
  rw [hR n σ, hR n τ]
  refine and_congr Iff.rfl ?_
  rw [T.θ.surjective.forall]
  refine forall_congr' fun w => ?_
  change (r x n τ).ρ (T.θ w) * X.val = ((χ (T.un (a' k w)) : ℂˣ) : ℂ) • (X.val * (r x n σ).ρ (T.θ w)) ↔ _
  rw [hA w]

theorem dual (hR : T.ReciprocityCompatible r' r) : (∀ n (σ τ : LocalLanglandsLocalField.Irr k n), σ.IsDual τ → (r' k n σ).IsDual (r' k n τ)) ↔
    ∀ n (σ τ : LocalCorrespondence.Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ) := by
  refine forall_congr' fun n => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun σ => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun τ => ?_
  rw [hR n σ, hR n τ, I.dual, W.dual]

theorem sc (hR : T.ReciprocityCompatible r' r) : (∀ n (σ : LocalLanglandsLocalField.Irr k n), 0 < n → (σ.IsSupercuspidalRep₂ ↔ (r' k n σ).Irr)) ↔
    ∀ n (σ : LocalCorrespondence.Irr x n), 0 < n → (σ.SC ↔ (r x n σ).Irr) := by
  refine forall_congr' fun n => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun σ => ?_
  rw [hR n σ, I.sc, W.irr]

end A

section B
variable (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (T : Tr k x) {ε' : LocalLanglandsLocalField.EpsilonSystem} {ε : LocalCorrespondence.EpsilonFactorFunction} {r' : LocalLanglandsLocalField.Rec} {r : LocalCorrespondence.Rec}
include W I

theorem pair (h2 : LocalFactorTransport₂) (hE : T.EpsilonCompatible ε' ε) (hR : T.ReciprocityCompatible r' r) (D' : LocalLanglandsLocalField.MeasureData k) (D : LocalCorrespondence.Ms x) (e : D'.ψ = T.ps D.ψ) :
    (∀ n m (σ : LocalLanglandsLocalField.Irr k n) (τ : LocalLanglandsLocalField.Irr k m) (U U' : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k (n * m)) Φ, 0 < m → σ.Generic → τ.Generic →
      (r' k n σ).IsTensorProduct₂ (r' k m τ) U → U.IsDual U' → LocalLanglandsLocalField.LF.deg Φ = -1 →
      LocalLanglandsLocalField.HasLAndEpsilonFactors D' σ τ (U.InverseLFactor Φ) (U'.InverseLFactor Φ) (U.weilDeligneEpsilon ε' Φ D'.ψ)) ↔
    ∀ n m (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (U U' : LocalCorrespondence.WD x (n * m)) Φ, 0 < m → σ.Generic → τ.Generic →
      (r x n σ).IsTensorProductWD (r x m τ) U → U.IsDual U' → LocalCorrespondence.LF.deg Φ = -1 →
      LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ) := by
  refine forall_congr' fun n => forall_congr' fun m => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun σ => ?_
  rw [(I.bij k x T m).2.forall]
  refine forall_congr' fun τ => ?_
  rw [(W.bij k x T (n * m)).2.forall]
  refine forall_congr' fun U => ?_
  rw [(W.bij k x T (n * m)).2.forall]
  refine forall_congr' fun U' => ?_
  rw [T.θ.surjective.forall]
  refine forall_congr' fun Φ => ?_
  refine imp_congr_right fun _ => imp_congr (I.gen k x T n σ) (imp_congr (I.gen k x T m τ)
    (imp_congr ?_ (imp_congr (W.dual k x T _ U U') (imp_congr ?_ ?_))))
  · rw [hR n σ, hR m τ]
    exact W.ten k x T _ _ _ _ _ _
  · rw [T.deg]
  · rw [W.linv k x T _ U Φ, W.linv k x T _ U' Φ, e, W.eps k x T ε' ε _ U Φ D.ψ hE]
    exact h2 k x T D' D e n m σ τ _ _ _

theorem seg (h4 : QuotientTransport) (hR : T.ReciprocityCompatible r' r) :
    (∀ m n j (σ : LocalLanglandsLocalField.Irr k m) (τ : LocalLanglandsLocalField.Irr k n), 0 < m → σ.IsSupercuspidalRep₂ →
      LocalLanglandsLocalField.IsQuotientOfInduced₂ (fun _ : Fin (j + 1) => σ) (fun i => i - j / 2) τ → (r' k m σ).IsTensorSpecial j (r' k n τ)) ↔
    ∀ m n j (σ : LocalCorrespondence.Irr x m) (τ : LocalCorrespondence.Irr x n), 0 < m → σ.SC →
      LocalCorrespondence.IsQuotientOfInduced (fun _ : Fin (j + 1) => σ) (fun i => i - j / 2) τ → (r x m σ).IsSpecialTwist j (r x n τ) := by
  refine forall_congr' fun m => forall_congr' fun n => forall_congr' fun j => ?_
  rw [(I.bij k x T m).2.forall]
  refine forall_congr' fun σ => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun τ => ?_
  refine imp_congr_right fun _ => imp_congr (I.sc k x T m σ)
    (imp_congr (h4 k x T n (j + 1) (fun _ => m) (fun _ => σ) _ τ) ?_)
  rw [hR m σ, hR n τ]
  exact W.sp k x T j m n _ _

theorem lang (h4 : QuotientTransport) (hR : T.ReciprocityCompatible r' r) :
    (∀ n j (d : Fin j → ℕ) (σ : ∀ i, LocalLanglandsLocalField.Irr k (d i)) (t : Fin j → ℝ) (τ : LocalLanglandsLocalField.Irr k n), Antitone t →
      (∀ i, (r' k _ (σ i)).IsEssSquareIntegrableParameter (t i)) → LocalLanglandsLocalField.IsQuotientOfInduced₂ σ 0 τ → LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsSum (fun i => r' k _ (σ i)) 0 (r' k n τ)) ↔
    ∀ n j (d : Fin j → ℕ) (σ : ∀ i, LocalCorrespondence.Irr x (d i)) (t : Fin j → ℝ) (τ : LocalCorrespondence.Irr x n), Antitone t →
      (∀ i, (r x _ (σ i)).IsEssentiallyDiscreteParameter (t i)) → LocalCorrespondence.IsQuotientOfInduced σ 0 τ → LocalCorrespondence.WD.IsSum (fun i => r x _ (σ i)) 0 (r x n τ) := by
  refine forall_congr' fun n => forall_congr' fun j => forall_congr' fun d => ?_
  refine (fam I T d _).trans ?_
  refine forall_congr' fun σ => forall_congr' fun t => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun τ => ?_
  refine imp_congr_right fun _ => imp_congr (forall_congr' fun i => ?_)
    (imp_congr (h4 k x T n j d σ 0 τ) ?_)
  · rw [hR _ (σ i)]
    exact W.ess k x T _ _ _
  · have e : (fun i => r' k _ (T.irr (σ i))) = fun i => T.wd (r x _ (σ i)) := funext fun i => hR _ _
    rw [hR n τ, e]
    exact W.sum k x T (Fin j) d _ 0 n _

end B
end CorrespondenceClausesTransport
open CorrespondenceClausesTransport

theorem auxCondition (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) : PLa := by
  intro k x T a' a r' r hA hR
  exact and_congr (inj W I T hR) (and_congr (surj W I T hR) (and_congr (cc I T hA hR)
    (and_congr (tw I T hA hR) (and_congr (dual W I T hR) (sc W I T hR)))))

theorem plb (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h2 : LocalFactorTransport₂) (h4 : QuotientTransport) : PLb := by
  intro k x T ε' ε r' r hE hR
  refine and_congr ⟨fun h D => ?_, fun h D' => ?_⟩ (and_congr (seg W I T h4 hR) (lang W I T h4 hR))
  · obtain ⟨D', e⟩ := (h1 k x T).1 D
    exact (pair W I T h2 hE hR D' D e).1 (h D')
  · obtain ⟨D, e, -⟩ := (h1 k x T).2 D'
    exact (pair W I T h2 hE hR D' D e).2 (h D)

theorem ph (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h2 : LocalFactorTransport₂) : HenniartUniquenessTransport := by
  intro k x T a' a ε' ε r' r hA hE hR h r'' c1 c2 c3
  have hs : ∀ n (σ : LocalCorrespondence.Irr x n), ∃ V, T.wd V = r'' n (T.irr σ) := fun n σ => (W.bij k x T n).2 _
  choose r₁ hr using hs
  have key := h r₁ (fun n σ hn hσ => ?_) (fun σ ω hω w => ?_) (fun D n m σ τ U U' Φ hm hn hσ hτ hT hD hΦ => ?_)
  · intro n σ hn hσ
    obtain ⟨σ₀, rfl⟩ := (I.bij k x T n).2 σ
    have e := key n σ₀ hn ((I.sc k x T n σ₀).1 hσ)
    rw [hR n σ₀, ← hr n σ₀]
    exact (W.iso k x T n _ _).2 e
  · exact (W.irr k x T n _).1 (hr n σ ▸ c1 n (T.irr σ) hn ((I.sc k x T n σ).2 hσ))
  · obtain ⟨w, rfl⟩ := T.θ.surjective w
    have e := c2 (T.irr σ) (ω.comp T.un) ((I.cc k x T 1 σ ω).2 hω) w
    rw [← hr 1 σ] at e
    have e' : ((r₁ 1 σ).ρ (T.θ w)).det = ((ω (T.un (a' k w)) : ℂˣ) : ℂ) := e
    rw [hA w] at e'
    exact e'
  · obtain ⟨D', e⟩ := (h1 k x T).1 D
    obtain ⟨Φ, rfl⟩ := T.θ.surjective Φ
    have := c3 D' n m (T.irr σ) (T.irr τ) (T.wd U) (T.wd U') Φ hm hn ((I.sc k x T n σ).2 hσ) ((I.sc k x T m τ).2 hτ)
      (by rw [← hr n σ, ← hr m τ]; exact (W.ten k x T _ _ _ _ _ _).2 hT) ((W.dual k x T _ U U').2 hD)
      (by rw [← T.deg]; exact hΦ)
    rw [W.linv k x T _ U Φ, W.linv k x T _ U' Φ, e, W.eps k x T ε' ε _ U Φ D.ψ hE] at this
    exact (h2 k x T D' D e n m σ τ _ _ _).1 this

end LocalFieldTransport
end
