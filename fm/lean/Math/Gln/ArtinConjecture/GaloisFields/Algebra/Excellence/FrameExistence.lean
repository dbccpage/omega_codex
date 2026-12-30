import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.Frames
import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.DivisibleVectors
set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing Filter
noncomputable section
namespace ArtinGaloisProofs.CompleteFrameUniqueness
open ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.FrameExistenceUniqueness

theorem sigma_factsC (hE : CompletedLocalRingNormal) (hB : HatBasic) (hF : HatFinite) {p : ℕ} [Fact p.Prime] {O : Type}
    [CommRing O] [IsO p O] {m : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin m) O) T]
    (𝔓 : Ideal T) [𝔓.IsPrime] (hT : Cover O m T) (hp : (p : T) ∈ 𝔓) :
    ∃ σ : Hat (und 𝔓 O m) →+* Hat 𝔓, IsHatMap (algebraMap _ T) (und 𝔓 O m) 𝔓 σ ∧
      (∀ σ', IsHatMap (algebraMap _ T) (und 𝔓 O m) 𝔓 σ' → σ' = σ) ∧ Function.Injective σ ∧ σ.Finite ∧
      IsDomain (Hat (und 𝔓 O m)) ∧ IsDomain (Hat 𝔓) ∧ Function.Injective (toHat (und 𝔓 O m)) := by
  obtain ⟨hdP, -⟩ := hE p O m T 𝔓 hT hp
  obtain ⟨hdom, hic, -, hfin, hinj⟩ := hT
  have hN : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing (MvPowerSeries (Fin m) O) T
  obtain ⟨σ, hσ, hσu⟩ := (hB T 𝔓).2.2.2.2.2 (MvPowerSeries (Fin m) O) (algebraMap _ T)
  have : IsIntegrallyClosed (MvPowerSeries (Fin m) O) := ArtinSoluble.CA.isIntegrallyClosed_mvPowerSeries _
  have hS : Cover O m (MvPowerSeries (Fin m) O) :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun _ _ h => h⟩
  obtain ⟨hdQ, -⟩ := hE p O m (MvPowerSeries (Fin m) O) (und 𝔓 O m) hS
    (by rw [Ideal.mem_comap, map_natCast]; exact hp)
  have h := (hF (MvPowerSeries (Fin m) O) T (und 𝔓 O m)).1 𝔓 σ hσ
  exact ⟨σ, hσ, hσu, h.2.2.1 inferInstance inferInstance hdom hinj hdQ, h.1, hdQ, hdP,
    (hB (MvPowerSeries (Fin m) O) (und 𝔓 O m)).2.1 inferInstance⟩

theorem frame_nonemptyC (hE : CompletedLocalRingNormal) (hB : HatBasic) (hF : HatFinite) {p : ℕ} [Fact p.Prime] {O : Type}
    [CommRing O] [IsO p O] {m : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin m) O) T]
    (𝔓 : Ideal T) [𝔓.IsPrime] (hT : Cover O m T) (hp : (p : T) ∈ 𝔓) : Nonempty (Frame O m 𝔓) := by
  obtain ⟨σ, hσ, -, hσi, hσf, hdQ, hdP, htQ⟩ := sigma_factsC hE hB hF 𝔓 hT hp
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

theorem frame_uniqueC (hE : CompletedLocalRingNormal) (hB : HatBasic) (hF : HatFinite) {p : ℕ} [Fact p.Prime] {O : Type}
    [CommRing O] [IsO p O] {m : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin m) O) T]
    (𝔓 : Ideal T) [𝔓.IsPrime] (hT : Cover O m T) (hp : (p : T) ∈ 𝔓) (Φ Ψ : Frame O m 𝔓) (j : Φ.𝕂 →+* Ψ.𝕂)
    (hj : j.comp Φ.e = Ψ.e) (i : Fin m) (x : Φ.𝕂) : j (Φ.D i x) = Ψ.D i (j x) := by
  obtain ⟨σ, -, hσu, hσi, -, hdQ, -, htQ⟩ := sigma_factsC hE hB hF 𝔓 hT hp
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

end ArtinGaloisProofs.CompleteFrameUniqueness

theorem ArtinGalois.ReciprocityTheoremAssembly.frameExC_holds : ArtinGalois.ReciprocityTheoremAssembly.FrameExC := by
  intro hE hB hF p _ O _ _ m T _ _ 𝔓 _ hT hp
  exact ⟨ArtinGaloisProofs.FrameExistenceUniqueness.cnl_of_cover hB hF p O m T hT, ArtinGaloisProofs.CompleteFrameUniqueness.frame_nonemptyC hE hB hF 𝔓 hT hp,
    fun Φ Ψ j hj i x => ArtinGaloisProofs.CompleteFrameUniqueness.frame_uniqueC hE hB hF 𝔓 hT hp Φ Ψ j hj i x⟩

namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGaloisProofs.DerivationAdicApproximation

theorem r15_2aC_holds : NormalCoverEtaleStep := by
  intro _ hB _ p _ O _ _ m T _ _ 𝔓 _ hC hp Φ h hh hEt N x d hx hd a hyp
  obtain ⟨hdom, -, hloc, hfin, -⟩ := hC
  haveI := hdom
  haveI := hloc
  haveI := hfin
  haveI := hEt
  haveI : IsNoetherianRing T := IsNoetherianRing.of_finite (MvPowerSeries (Fin m) O) T
  obtain ⟨⟨-, hl', hcpl⟩, hinj, hunit, -⟩ := hB T 𝔓
  haveI := hl'
  haveI := hcpl
  have heT : Function.Injective Φ.eT := Φ.inj.comp (hinj hdom)
  have hne : ∀ t : T, t ≠ 0 → Φ.eT t ≠ 0 := fun t ht h0 => ht (heT (by rw [h0, map_zero]))
  have hD : ∀ i s, Φ.D i (Φ.eT (algebraMap _ T s)) = Φ.eT (algebraMap _ T (CompatibilityTheory.MvPowerSeries.pderiv O i s)) := fun i s => by
    have hs : ∀ s, Φ.eT (algebraMap _ T s) = Φ.e (Φ.σ (toHat _ s)) := fun s => by
      rw [Φ.hσ.2]; rfl
    rw [hs, hs]; exact Φ.ext i s
  choose k hk using fun i =>
    exists_pow_mul_mem h Φ.eT (hne h hh) (CompatibilityTheory.MvPowerSeries.pderiv O i) (Φ.D i) (hD i)
  let K := Finset.univ.sup k
  have hK : ∀ i t, ∃ b, Φ.eT b = Φ.eT h ^ K * Φ.D i (Φ.eT t) := fun i t => by
    obtain ⟨b, hb⟩ := hk i t
    refine ⟨h ^ (K - k i) * b, ?_⟩
    rw [map_mul, map_pow, hb, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
  choose δ hδ using hK
  obtain ⟨a₀, ha₀⟩ := exists_cluster (p := p) (O := O) (m := m) a
  refine ⟨a₀, by simpa only [Cluster, IsLocalRing.ringJacobson_eq_maximalIdeal] using ha₀, fun i => ?_⟩
  let mn : (Fin N → T) → Fin (N + 1) → T := fun b l =>
    (-1) ^ (l : ℕ) * (Matrix.of fun r c => δ (i (l.succAbove c)) (b r)).det
  let α : Fin (N + 1) → Φ.𝕂 := fun l => Φ.D (i l) (Φ.e x)
  have hw : ∀ b : Fin N → T, (Φ.eT h ^ K) ^ N * Φ.wedge (Fin.cons (Φ.e x) fun r => Φ.eT (b r)) i
      = ∑ l, α l * Φ.eT (mn b l) := fun b => by
    rw [Frame.wedge, Matrix.det_succ_row_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : Φ.eT.mapMatrix (Matrix.of fun r c => δ (i (l.succAbove c)) (b r))
        = (Φ.eT h ^ K) • Matrix.submatrix (Matrix.of fun r s =>
          Φ.D (i s) ((Fin.cons (Φ.e x) fun r => Φ.eT (b r) : Fin (N + 1) → Φ.𝕂) r)) Fin.succ l.succAbove := by
      ext r c; simp [hδ]
    simp only [mn, α, map_mul, map_pow, map_neg, map_one, RingHom.map_det, this, Matrix.det_smul, Fintype.card_fin,
      Matrix.of_apply, Fin.cons_zero]
    ring
  set C := Φ.eT d * (Φ.e x)⁻¹ with hCdef
  have hc0 : C ≠ 0 := mul_ne_zero (hne d hd) (inv_ne_zero (hx.map Φ.e).ne_zero)
  have hE : ∀ n : ℕ, ∃ z, C * ∑ l, α l * Φ.eT (mn a₀ l) = (p : Φ.𝕂) ^ n * Φ.e z := by
    intro n
    refine mem_of_close (divSub (toHat 𝔓) Φ.e ((p : Φ.𝕂) ^ n) C α) (mn a₀) fun l => ?_
    obtain ⟨j, hj, hjn⟩ := frequently_atTop.1 (ha₀ (l + 1)) n
    refine ⟨mn (a j), ?_, fun q => ?_⟩
    · obtain ⟨z, hz⟩ := hyp j i
      refine ⟨toHat 𝔓 (h ^ (K * N)) * ((p : Hat 𝔓) ^ (j - n) * z), ?_⟩
      show C * ∑ l, α l * Φ.eT (mn (a j) l) = _
      rw [← hw, mul_left_comm, hz, show j = n + (j - n) by omega, pow_add, Nat.add_sub_cancel_left]
      simp only [map_mul, map_pow, map_natCast, Frame.eT, RingHom.comp_apply, pow_mul]
      ring
    · rw [← mul_sub]
      refine Ideal.mul_mem_left _ _ (det_sub_mem _ _ _ fun r c => ?_)
      simp only [Matrix.of_apply]
      have := der_pow_mem Φ.eT heT _ (Φ.D _) (δ (i (q.succAbove c))) (hδ _) (maximalIdeal T) l _
        (neg_mem (hjn r))
      rw [neg_sub] at this
      convert this using 1
      exact heT (by simp only [map_sub, hδ, mul_sub])
  choose z hz using hE
  have hp' : (p : Hat 𝔓) ∈ maximalIdeal (Hat 𝔓) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← map_natCast (toHat 𝔓), hunit]
    exact not_not.2 hp
  have hz0 : z 0 = 0 := IsHausdorff.haus' (I := maximalIdeal (Hat 𝔓)) _ fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have : z 0 = (p : Hat 𝔓) ^ n * z n := Φ.inj (by
      rw [map_mul, map_pow, map_natCast, ← hz n, hz 0, pow_zero, one_mul])
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp' n)
  have := hz 0
  rw [← hw, hz0, map_zero, mul_zero] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hc0
  · exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ (hne h hh)))

end ArtinGalois.ReciprocityTheoremAssembly
