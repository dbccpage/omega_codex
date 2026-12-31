import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.LocalRings
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Vector
namespace ArtinAllFields.EisensteinContinuation₃.Eis.Germ.Wild
open Matrix IsLocalRing TrivSqZeroExt
variable {Λ D U B X A : Type} [CommRing Λ] [CommRing D] [CommRing B] [CommRing X] [CommRing A] [IsDomain A]
  [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [IsLocalRing Λ]
  [IsNoetherianRing X] [IsLocalRing X] {r h : ℕ} {S : Eis Λ U} {𝔶 : Ideal Λ} {ψ : Λ →+* D}
  {s : B →+* B} {y : Fin h → B} {I : Ideal B} {C C' : Matrix (Fin 2) (Fin 2) B} {a₁ : U}

section blowup
variable [Algebra B X] {G : S.Germ 0 𝔶 ψ (algebraMap B X)} (W : G.Wild s y I C C' a₁)
  (𝔳 : Ideal (Algebra.adjoin B (Set.range G.γ))) [𝔳.IsPrime]
  (mem : ideal (vecCons (G.u a₁) y) ≤ 𝔳.under B) (char : (S.p : B) ∉ 𝔳.under B)
include W mem char

theorem coordAt : CoordAt 𝔳 (algebraMap B _ ∘ vecCons (G.u a₁) y) := by
  obtain ⟨_, n, c, -⟩ := FlagBlowupChart.exists_chart W 𝔳 mem char (Localization.AtPrime 𝔳)
  exact ⟨‹_›, c.main.1⟩

theorem ratio {b : B} (hb : b ∈ I) (inv : s b = b) (x : Algebra.adjoin B (Set.range G.γ))
    (hx : algebraMap B X b = G.t * x) : ∃ c ∉ 𝔳.under B, ∃ c' : B,
    MemAt 𝔳 (ideal (algebraMap B _ ∘ vecCons (G.u a₁) y)) (c • x - algebraMap B _ c') := by
  obtain ⟨_, n, c, h, -⟩ := FlagBlowupChart.exists_chart W 𝔳 mem char (Localization.AtPrime 𝔳)
  exact c.ratio_at 𝔳 (Subtype.ext (hx.trans congr($(W.t_eq) * x.1))) (h b hb inv)

theorem good : ∃ 𝔤, S.Good 𝔤 ∧
    ∀ b, MemAt 𝔳 (ideal (algebraMap B _ ∘ y)) (algebraMap B _ b) → G.π b ∈ 𝔤 := by
  obtain ⟨_, n, c, -, good⟩ := FlagBlowupChart.exists_chart W 𝔳 mem char (Localization.AtPrime 𝔳)
  obtain ⟨𝔤, prime, le, hp, hr⟩ := c.good
  exact ⟨_, good 𝔤 prime (le_sup_right.trans le) hp hr, fun b hb =>
    Ideal.mem_map_of_mem _ (le (Ideal.mem_sup_left ((FlagBlowupChart.memAt_iff 𝔳 _ _).1 hb)))⟩

end blowup

variable {φ : B →+* X}

theorem monogenic {G : S.Germ r 𝔶 ψ φ} (W : G.Wild s y I C C' a₁) :
    ∃ T : B, ∀ b, ∃ P : Polynomial B, P.map s = P ∧ φ b = φ (P.eval T) :=
  let ⟨T, _, _, lin⟩ := Surf.exists_linear W
  ⟨T, fun b => let ⟨a, c, ha, hc, e⟩ := lin b; ⟨.C a + .C c * .X, by simp [ha, hc], by simp [e]⟩⟩

theorem early {G : S.Germ r 𝔶 ψ φ} (W : G.Wild s y I C C' a₁) (Ω : B →+* DualNumber A)
    (ker : RingHom.ker φ ≤ RingHom.ker Ω) (coll : ∀ i, (Ω (y i)).fst = 0)
    (inv : ∀ b, s b = b → (Ω b).snd = 0) (𝔞₁ 𝔞₀ : Ideal A) [𝔞₁.IsPrime] [𝔞₀.IsPrime] (le : 𝔞₁ ≤ 𝔞₀)
    (hw : ∀ j, (Ω (G.w j)).fst ∈ 𝔞₁) (ht₁ : (Ω (G.u a₁)).fst ∉ 𝔞₁) (ht₀ : (Ω (G.u a₁)).fst ∈ 𝔞₀)
    (char : (S.p : A) ∉ 𝔞₀) (dvd : ∀ a, (Ω (G.u a)).fst ∈ Ideal.span {(Ω (G.u a₁)).fst} ⊔ 𝔞₁) :
    ∃ 𝔓, G.IsSurface y a₁ 𝔓 ∧ (∀ b ∈ 𝔓, (Ω b).fst = 0) ∧
      ∀ F, Kills φ s 𝔓 F → ∀ j (m : ℕ) f, φ F = φ (G.w j ^ m * f) → (Ω f).snd = 0 :=
  Surf.early W Ω ker coll inv 𝔞₁ 𝔞₀ le hw ht₁ ht₀ char dvd fun W 𝔳 _ m c => ⟨W.coordAt 𝔳 m c, W.good 𝔳 m c⟩

theorem last [Algebra B X] {G : S.Germ 0 𝔶 ψ (algebraMap B X)} (W : G.Wild s y I C C' a₁)
    (Ω : Algebra.adjoin B (Set.range G.γ) →+* DualNumber A)
    (coll : ∀ i, (Ω (algebraMap B _ (vecCons (G.u a₁) y i))).fst = 0)
    (inv : ∀ b, s b = b → (Ω (algebraMap B _ b)).snd = 0) (char : (S.p : A) ≠ 0) :
    ∃ 𝔓, G.IsSurface y a₁ 𝔓 ∧ (∀ b ∈ 𝔓, (Ω (algebraMap B _ b)).fst = 0) ∧
      ∀ F, Kills (algebraMap B X) s 𝔓 F → ∀ (m : ℕ) (f : Algebra.adjoin B (Set.range G.γ)),
        algebraMap B X F = G.t ^ m * f → (Ω f).snd = 0 :=
  Surf.last W Ω coll inv char fun 𝔳 _ m c => ⟨W.coordAt 𝔳 m c, W.good 𝔳 m c, fun _ => W.ratio 𝔳 m c⟩

end ArtinAllFields.EisensteinContinuation₃.Eis.Germ.Wild
