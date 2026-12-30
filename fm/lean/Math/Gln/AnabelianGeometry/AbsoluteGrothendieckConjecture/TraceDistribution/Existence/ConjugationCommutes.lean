import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.Restriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.GroupEigenspaces

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem mem_normalizer_of_normal₂ (N : Subgroup F) (hN : N.Normal) (d : F) :
    d ∈ Subgroup.normalizer (N : Set F) :=
  Subgroup.mem_normalizer_iff.2 fun x =>
    ⟨fun hx => hN.conj_mem x hx d, fun hx => by simpa [mul_assoc] using hN.conj_mem _ hx d⁻¹⟩

def padicHomsRestrict {N N' : Subgroup F} (h : N' ≤ N) : ContinuousPadicHoms p N →ₗ[ℚ_[p]] ContinuousPadicHoms p N' where
  toFun lam := ⟨fun x => (lam : N → ℚ_[p]) (Subgroup.inclusion h x),
    (continuousPadicHoms_continuous p N lam).comp
      (show Continuous (Subgroup.inclusion h) from continuous_induced_rng.2 continuous_subtype_val),
    fun x y => by
      show (lam : N → ℚ_[p]) (Subgroup.inclusion h (x * y)) = _
      rw [map_mul]
      exact continuousPadicHoms_map_mul p N lam _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem padicHomsRestrict_apply {N N' : Subgroup F} (h : N' ≤ N) (lam : ContinuousPadicHoms p N) (x : N') :
    ((padicHomsRestrict p h lam : ContinuousPadicHoms p N') : N' → ℚ_[p]) x =
      (lam : N → ℚ_[p]) (Subgroup.inclusion h x) := rfl

end Group

theorem weightCommutesConjAndRestrict_of_restrict (hD1 : D1_Cut p) (hC1 : C1_Cut p) (hres : restrictInjectiveOntoInvariants p) : weightCommutesConjAndRestrict p := by
  intro F _ _ _ _ _ _ φ E hCA N N' h hN hN' hnorm j W W' D D' hK hK' hT hD hD'
  obtain ⟨D0, -, hu0⟩ := hD1 F φ E hCA N' hN' j W' hK'
  have hu' : ∀ D'', IsWeightEndomorphism p φ E N' j D'' → D'' = D' := fun D'' h'' =>
    (hu0 D'' h'').trans (hu0 D' hD').symm
  obtain ⟨D1, -, hu1⟩ := hD1 F φ E hCA N hN j W hK
  have hu : ∀ D'', IsWeightEndomorphism p φ E N j D'' → D'' = D := fun D'' h'' =>
    (hu1 D'' h'').trans (hu1 D hD).symm
  have part1 : ∀ (n : F) (c : Module.End ℚ_[p] (ContinuousPadicHoms p N')), IsConjugationEndomorphism p N' n c → D' * c = c * D' :=
    fun n c hc => (commute_weight_conjugation p φ E N' j D' hT hD' hu' n (mem_normalizer_of_normal₂ N' hnorm n) c hc).eq
  refine ⟨part1, ?_⟩
  have hinj : ∀ a b : ContinuousPadicHoms p N, padicHomsRestrict p h a = padicHomsRestrict p h b → a = b := by
    intro a b hab
    have h0 := (hres F N N' h hN hN' hnorm).1 (a - b) (fun x => by
      have := congrArg (fun μ : ContinuousPadicHoms p N' => (μ : N' → ℚ_[p]) x) hab
      simp only [padicHomsRestrict_apply] at this
      simp [this])
    exact sub_eq_zero.1 h0
  have hinvR : ∀ lam : ContinuousPadicHoms p N, ∀ n ∈ N, ∀ x y : N', (y : F) = n * x * n⁻¹ →
      ((D' (padicHomsRestrict p h lam) : ContinuousPadicHoms p N') : N' → ℚ_[p]) y =
        ((D' (padicHomsRestrict p h lam) : ContinuousPadicHoms p N') : N' → ℚ_[p]) x := by
    intro lam n hn x y hxy
    obtain ⟨c, hc, -⟩ := hC1 F N' hN' n (mem_normalizer_of_normal₂ N' hnorm n)
    have hcR : c (padicHomsRestrict p h lam) = padicHomsRestrict p h lam := by
      apply Subtype.ext
      funext z
      rw [hc (padicHomsRestrict p h lam) z ⟨n * z * n⁻¹, hnorm.conj_mem _ z.2 n⟩ rfl]
      simp only [padicHomsRestrict_apply]
      rw [show Subgroup.inclusion h ⟨n * z * n⁻¹, hnorm.conj_mem _ z.2 n⟩ =
          (⟨n, hn⟩ : N) * Subgroup.inclusion h z * (⟨n, hn⟩ : N)⁻¹ from Subtype.ext (by simp)]
      rw [continuousPadicHoms_map_mul, continuousPadicHoms_map_mul, continuousPadicHoms_apply_inv]
      ring
    have := hc (D' (padicHomsRestrict p h lam)) x y hxy
    rw [← this, ← Module.End.mul_apply, ← part1 n c hc, Module.End.mul_apply, hcR]
  have hex : ∀ lam : ContinuousPadicHoms p N, ∃ μ : ContinuousPadicHoms p N, padicHomsRestrict p h μ = D' (padicHomsRestrict p h lam) := by
    intro lam
    obtain ⟨μ, hμ⟩ := (hres F N N' h hN hN' hnorm).2 (D' (padicHomsRestrict p h lam)) (hinvR lam)
    exact ⟨μ, Subtype.ext (funext hμ)⟩
  choose Dfun hDfun using hex
  let Dn : Module.End ℚ_[p] (ContinuousPadicHoms p N) :=
    { toFun := Dfun
      map_add' := fun a b => hinj _ _ (by simp only [map_add, hDfun])
      map_smul' := fun a b => hinj _ _ (by simp only [map_smul, hDfun, RingHom.id_apply]) }
  have hDn : IsWeightEndomorphism p φ E N j Dn := by
    intro w lam hlam
    apply hinj
    show padicHomsRestrict p h (Dfun lam) = padicHomsRestrict p h ((w : ℚ_[p]) • lam)
    rw [hDfun, map_smul]
    exact hD' w (padicHomsRestrict p h lam)
      (fun x y hxy => hlam (Subgroup.inclusion h x) (Subgroup.inclusion h y) hxy)
  intro lam lam' hlam' x
  have hl : lam' = padicHomsRestrict p h lam := Subtype.ext (funext hlam')
  have hRD : padicHomsRestrict p h (D lam) = D' (padicHomsRestrict p h lam) := by
    rw [← hu Dn hDn]
    exact hDfun lam
  rw [hl, ← hRD]
  rfl

end
end AbsoluteGrothendieck.SecondMomentModules.T1
