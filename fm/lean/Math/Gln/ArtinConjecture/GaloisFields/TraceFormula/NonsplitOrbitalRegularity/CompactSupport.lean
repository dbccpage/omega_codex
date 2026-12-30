import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalRegularity.LocalConstancy
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_reg
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertOrbitStepZero (nRow_mul nRow_zero nRow_cont)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem reg_core {n r j L : ℕ} (hl : j + r = n + L) (hL : 0 < L) (h2r : 2 * r < n) (hjn : j < n) (hrj : r < j)
    {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    {η : (Fin r → Q.x.K) → ℂ} (hηc : HasCompactSupport η)
    (M : Matrix (Fin n) (Fin n) Q.x.K) (hM : IsUnit M.det) :
    IsLocallyConstant (fun y => Q.OrbitalIntegralAtTranslatedPoint n r j L y (Q.avR n r j η Φ) M) ∧
      HasCompactSupport (fun y => Q.OrbitalIntegralAtTranslatedPoint n r j L y (Q.avR n r j η Φ) M) := by
  have hLr : L < r := by omega
  have hrn : r ≤ n := by omega
  obtain ⟨V, hV, hinv⟩ := hΦ.2.1
  have hKΦ : IsCompact (tsupport Φ) := hΦ.2.2.1
  have hKη : IsCompact (tsupport η) := hηc
  have hK2 : IsCompact (F2 Q n r j M '' (tsupport Φ ×ˢ tsupport η)) := (hKΦ.prod hKη).image (F2_cont Q M)
  obtain ⟨C, hC, Cy, hCy, hmem⟩ := orbit_compact Q (j := j - 1) hrn (by omega) h2r (by omega) (by omega) _ hK2
  have hpC : ∀ (y : Fin L → Q.y.K) (p : Q.SectionCoordinates n r (j - 1)) x, η x ≠ 0 →
      Φ (Q.act (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x)) ≠ 0 →
      p ∈ C ∧ ∀ c : Fin L, y c ∈ Cy := by
    intro y p x hx hΦx
    have h1 := act_mem_image_tsupport_prod Q hrj M hM _ p x hx hΦx
    rw [Ty_eq_sX_EJy Q hl hL h2r hjn hLr hrj] at h1
    have h2 := hmem _ p.1 p.2.1 p.2.2.1 p.2.2.2 h1
    refine ⟨h2.1, fun c => ?_⟩
    have h3 := h2.2 ⟨c.val, by omega⟩ (by simp only [Fin.val_mk]; omega)
    simpa [yfull] using h3
  have hev : ∀ᶠ Δ in 𝓝 (0 : Fin L → Q.y.K), ∀ q ∈ C ×ˢ tsupport η, wF Q n r j L M (Δ, q) ∈ V :=
    (hC.prod hKη).eventually_forall_of_forall_eventually (P := fun Δ q => wF Q n r j L M (Δ, q) ∈ V) fun q _ => by
      have ht := (wF_cont Q (n := n) (r := r) (j := j) (L := L) M).tendsto (0, q)
      rw [wF_zero Q hrn hrj M hM] at ht
      exact ht hV
  have hpt : ∀ (y Δ : Fin L → Q.y.K), (∀ q ∈ C ×ˢ tsupport η, wF Q n r j L M (Δ, q) ∈ V) →
      ∀ (p : Q.SectionCoordinates n r (j - 1)) (x : Fin r → Q.x.K), η x ≠ 0 →
      Φ (Q.act (Q.act (Q.LowerTranslatedPoint n r j L (y + Δ)) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x)) =
        Φ (Q.act (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x)) := by
    intro y Δ hΔ p x hx
    by_cases hp : p ∈ C
    · have eL : Q.act (Q.act (Q.LowerTranslatedPoint n r j L (y + Δ)) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x) =
          Q.act (Q.act (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x)) (wF Q n r j L M (Δ, (p, x))) := by
        rw [Ty_add_eq_act_nRow Q hrj, act_act_eq_act_mul, act_act_eq_act_mul, act_act_eq_act_mul, act_act_eq_act_mul, ← Matrix.mul_assoc (Q.uP n r (j - 1) p * M) (Q.nRow n r j x),
          wF_key Q hrn hrj M hM]
      rw [eL]
      exact hinv _ _ (hΔ (p, x) ⟨hp, subset_tsupport _ hx⟩)
    · have h1 : Φ (Q.act (Q.act (Q.LowerTranslatedPoint n r j L (y + Δ)) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x)) = 0 := by
        by_contra hne; exact hp (hpC (y + Δ) p x hx hne).1
      have h2 : Φ (Q.act (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x)) = 0 := by
        by_contra hne; exact hp (hpC y p x hx hne).1
      rw [h1, h2]
  have hav : ∀ (y Δ : Fin L → Q.y.K), (∀ q ∈ C ×ˢ tsupport η, wF Q n r j L M (Δ, q) ∈ V) →
      ∀ (p : Q.SectionCoordinates n r (j - 1)), Q.avR n r j η Φ (Q.act (Q.LowerTranslatedPoint n r j L (y + Δ)) (Q.uP n r (j - 1) p * M)) =
        Q.avR n r j η Φ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) := by
    intro y Δ hΔ p
    unfold QL.avR
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show η x * Φ (Q.act (Q.act (Q.LowerTranslatedPoint n r j L (y + Δ)) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x)) =
      η x * Φ (Q.act (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x))
    by_cases hx : η x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [hpt y Δ hΔ p x hx]
  have hloc : ∀ (y Δ : Fin L → Q.y.K), (∀ q ∈ C ×ˢ tsupport η, wF Q n r j L M (Δ, q) ∈ V) →
      Q.OrbitalIntegralAtTranslatedPoint n r j L (y + Δ) (Q.avR n r j η Φ) M = Q.OrbitalIntegralAtTranslatedPoint n r j L y (Q.avR n r j η Φ) M := by
    intro y Δ hΔ
    unfold QL.OrbitalIntegralAtTranslatedPoint
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show Q.avR n r j η Φ (Q.act (Q.LowerTranslatedPoint n r j L (y + Δ)) (Q.uP n r (j - 1) p * M)) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) p)) =
      Q.avR n r j η Φ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) p))
    rw [hav y Δ hΔ p]
  refine ⟨lc_of_shift _ _ hev fun y Δ hΔ => hloc y Δ hΔ,
    hasCompactSupport_of_subset_compact _ _ (isCompact_univ_pi fun _ : Fin L => hCy) fun y hne => ?_⟩
  obtain ⟨p, hp⟩ := exists_ne_zero_of_Oy_ne_zero Q hne
  obtain ⟨x, hx, hΦx⟩ := exists_ne_zero_of_rowAverage_ne_zero Q _ hp
  exact fun c _ => (hpC y p x hx hΦx).2 c

end ArtinGaloisProofs.a5y_reg
