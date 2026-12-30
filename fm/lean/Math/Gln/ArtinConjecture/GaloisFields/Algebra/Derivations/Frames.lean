import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.AlgebraicTower
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.FrameExistenceUniqueness
open ArtinGalois.ReciprocityTheoremAssembly

theorem frame_nonempty (hE : CompleteLocalExcellence) (hB : HatBasic) (hF : HatFinite) {p : ℕ} [Fact p.Prime] {O : Type}
    [CommRing O] [IsO p O] {m : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin m) O) T]
    (𝔓 : Ideal T) [𝔓.IsPrime] (hT : Cover O m T) : Nonempty (Frame O m 𝔓) := by
  obtain ⟨σ, hσ, -, hσi, hσf, hdQ, hdP, htQ⟩ := sigma_facts hE hB hF 𝔓 hT
  let 𝕂 := AlgebraicClosure (FractionRing (Hat 𝔓))
  let e : Hat 𝔓 →+* 𝕂 := algebraMap (Hat 𝔓) 𝕂
  have he : Function.Injective e := by
    have : e = (algebraMap (FractionRing (Hat 𝔓)) 𝕂).comp (algebraMap (Hat 𝔓) (FractionRing (Hat 𝔓))) :=
      IsScalarTower.algebraMap_eq _ _ _
    rw [this]
    exact (algebraMap (FractionRing (Hat 𝔓)) 𝕂).injective.comp
      (IsFractionRing.injective (Hat 𝔓) (FractionRing (Hat 𝔓)))
  let φ := e.comp σ
  have hφ : Function.Injective φ := he.comp hσi
  have : CharZero 𝕂 := charZero_frame (p := p) (toHat (und 𝔓 O m)) htQ φ hφ
  have halg : ∀ x : 𝕂, IsAlgebraic φ.range x := by
    intro x
    have h1 : IsAlgebraic (FractionRing (Hat 𝔓)) x := Algebra.IsAlgebraic.isAlgebraic x
    have h2 : IsAlgebraic (Hat 𝔓) x := (IsFractionRing.isAlgebraic_iff (Hat 𝔓) (FractionRing (Hat 𝔓)) 𝕂).2 h1
    have h3 : ∃ q : Polynomial (Hat 𝔓), q ≠ 0 ∧ q.eval₂ e x = 0 := by
      obtain ⟨q, hq, hqx⟩ := h2
      exact ⟨q, hq, by rw [Polynomial.aeval_def] at hqx; exact hqx⟩
    exact (alg_range φ hφ x).2 (alg_tower σ hσf e x h3)
  choose δ hδa hδm hδs _hδu using fun i : Fin m => hatDer hB hF (und 𝔓 O m)
    (fun s => CompatibilityTheory.MvPowerSeries.pderiv O i s) (fun x y => map_add _ x y) (pderiv_mul i)
  choose D hD using fun i : Fin m => ext_deriv φ hφ halg
    (dh φ (fun a => φ (δ i a)) (fun x y => by rw [hδa, map_add])
      (fun x y => by rw [hδm, map_add, map_mul, map_mul])) (fun a => fst_dh_apply _ _ _ _ a)
  refine ⟨{ σ := σ, hσ := hσ, 𝕂 := 𝕂, e := e, inj := he, alg := halg, D := D, pres := ?_, ext := ?_ }⟩
  · rintro i _ ⟨a, rfl⟩
    exact ⟨δ i a, by rw [hD i a, snd_dh_apply]⟩
  · intro i s
    have := hD i (toHat _ s)
    rw [snd_dh_apply, hδs] at this
    exact this

theorem frame_unique (hE : CompleteLocalExcellence) (hB : HatBasic) (hF : HatFinite) {p : ℕ} [Fact p.Prime] {O : Type}
    [CommRing O] [IsO p O] {m : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin m) O) T]
    (𝔓 : Ideal T) [𝔓.IsPrime] (hT : Cover O m T) (Φ Ψ : Frame O m 𝔓) (j : Φ.𝕂 →+* Ψ.𝕂)
    (hj : j.comp Φ.e = Ψ.e) (i : Fin m) (x : Φ.𝕂) : j (Φ.D i x) = Ψ.D i (j x) := by
  obtain ⟨σ, -, hσu, hσi, -, hdQ, -, htQ⟩ := sigma_facts hE hB hF 𝔓 hT
  have eΦ : Φ.σ = σ := hσu _ Φ.hσ
  have eΨ : Ψ.σ = σ := hσu _ Ψ.hσ
  obtain ⟨δ, -, -, hδs, hδu⟩ := hatDer hB hF (und 𝔓 O m)
    (fun s => CompatibilityTheory.MvPowerSeries.pderiv O i s) (fun x y => map_add _ x y) (pderiv_mul i)
  have key : ∀ Θ : Frame O m 𝔓, Θ.σ = σ → ∀ a, Θ.D i (Θ.e (Θ.σ a)) = Θ.e (Θ.σ (δ a)) := by
    intro Θ eΘ
    have hφ : Function.Injective (Θ.e.comp Θ.σ) := Θ.inj.comp (eΘ ▸ hσi)
    obtain ⟨δ', h1, h2, h3⟩ := restrict (Θ.e.comp Θ.σ) hφ (Θ.D i) (Θ.pres i)
    have : δ' = δ := hδu δ' h2 h3 fun s => hφ (by rw [h1]; exact Θ.ext i s)
    intro a
    have := h1 a
    rw [‹δ' = δ›] at this
    exact this.symm
  have hφ : Function.Injective (Φ.e.comp Φ.σ) := Φ.inj.comp (eΦ ▸ hσi)
  have : CharZero Φ.𝕂 := charZero_frame (p := p) (toHat (und 𝔓 O m)) htQ _ hφ
  let L1 : Φ.𝕂 →+* DualNumber Ψ.𝕂 := dh j (fun x => j (Φ.D i x))
    (fun x y => by rw [Derivation.map_add, map_add])
    (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring)
  let L2 : Φ.𝕂 →+* DualNumber Ψ.𝕂 := dh j (fun x => Ψ.D i (j x))
    (fun x y => by rw [map_add, Derivation.map_add])
    (fun x y => by rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
  have hje : ∀ z, j (Φ.e z) = Ψ.e z := fun z => congrArg (fun f : Hat 𝔓 →+* Ψ.𝕂 => f z) hj
  have e := uniq_hom (Φ.e.comp Φ.σ) hφ Φ.alg L1 L2 (fun a => by
      ext
      · simp [L1, L2]
      · simp only [L1, L2, snd_dh_apply, RingHom.comp_apply]
        rw [key Φ eΦ a, hje, hje, eΦ]
        have kΨ := key Ψ eΨ a
        rw [eΨ] at kΨ
        exact kΨ.symm) (fun x => by simp [L1, L2])
  have := congrArg (fun L : Φ.𝕂 →+* DualNumber Ψ.𝕂 => (L x).snd) e
  simpa [L1, L2] using this

end ArtinGaloisProofs.FrameExistenceUniqueness

theorem ArtinGalois.ReciprocityTheoremAssembly.frameEx_holds : ArtinGalois.ReciprocityTheoremAssembly.FrameEx := by
  intro hE hB hF p _ O _ _ m T _ _ 𝔓 _ hT _
  exact ⟨ArtinGaloisProofs.FrameExistenceUniqueness.cnl_of_cover hB hF p O m T hT, ArtinGaloisProofs.FrameExistenceUniqueness.frame_nonempty hE hB hF 𝔓 hT,
    fun Φ Ψ j hj i x => ArtinGaloisProofs.FrameExistenceUniqueness.frame_unique hE hB hF 𝔓 hT Φ Ψ j hj i x⟩
