import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.SphericalL2
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section loc
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (v : RamanujanSelberg.Pl k)

def doubleCosetIndicator₂ (g : GL (Fin r) (v.adicCompletion k)) (y : GL (Fin r) (v.adicCompletion k)) : ℤ :=
  if ∃ u ∈ RamanujanSelberg.KO v r, ∃ w ∈ RamanujanSelberg.KO v r, y = u * g * w then 1 else 0

theorem doubleCosetIndicator_isHeckeFunction (g : GL (Fin r) (v.adicCompletion k)) : UnitarySimilitudeShimura.HFn (RamanujanSelberg.KO v r) (doubleCosetIndicator₂ v g) := by
  refine ⟨fun a ha y => ⟨?_, ?_⟩, ?_⟩
  · unfold doubleCosetIndicator₂; congr 1; apply propext; constructor
    · rintro ⟨u, hu, w, hw, e⟩; exact ⟨a⁻¹ * u, mul_mem (inv_mem ha) hu, w, hw, by rw [mul_assoc, mul_assoc, ← mul_assoc u, ← e]; group⟩
    · rintro ⟨u, hu, w, hw, e⟩; exact ⟨a * u, mul_mem ha hu, w, hw, by rw [e]; group⟩
  · unfold doubleCosetIndicator₂; congr 1; apply propext; constructor
    · rintro ⟨u, hu, w, hw, e⟩; exact ⟨u, hu, w * a⁻¹, mul_mem hw (inv_mem ha), by rw [← mul_assoc, ← e]; group⟩
    · rintro ⟨u, hu, w, hw, e⟩; exact ⟨u, hu, w * a, mul_mem hw ha, by rw [e]; group⟩
  · obtain ⟨S, hSo, -⟩ := exists_finset_hecke_eq_sum v g
    refine S.finite_toSet.subset fun z hz => ?_
    simp only [Set.mem_ofPred_eq, doubleCosetIndicator₂] at hz
    split_ifs at hz with h
    · obtain ⟨u, hu, w, hw, e⟩ := h
      rw [hSo]
      refine ⟨⟨u, hu⟩, ?_⟩
      show (QuotientGroup.mk (u * g) : _ ⧸ RamanujanSelberg.KO v r) = z
      rw [← QuotientGroup.out_eq' z, QuotientGroup.eq, e]
      simpa [mul_assoc] using hw
    · exact absurd rfl hz

end loc

section hl
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (v : RamanujanSelberg.Pl k)

theorem out_smul' (a : GL (Fin r) (v.adicCompletion k)) (z : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) :
    ∃ kk ∈ RamanujanSelberg.KO v r, (a • z).out = a * z.out * kk := by
  obtain ⟨kk, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) (a * z.out)
  refine ⟨kk, kk.2, ?_⟩
  have : a • z = ((a * z.out : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r) := by
    conv_lhs => rw [← QuotientGroup.out_eq' z]
    rfl
  rw [this, hk]

theorem doubleCosetIndicator_out_eq_ite (g : GL (Fin r) (v.adicCompletion k)) {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) (z : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) :
    doubleCosetIndicator₂ v g z.out = if z ∈ J.image (fun x : GL (Fin r) (v.adicCompletion k) => (QuotientGroup.mk x : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)) then 1 else 0 := by
  have e := RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) hJ
  have hz : z ∈ J.image (fun x : GL (Fin r) (v.adicCompletion k) => (QuotientGroup.mk x : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)) ↔ z ∈ MulAction.orbit (RamanujanSelberg.KO v r) (g : _ ⧸ RamanujanSelberg.KO v r) := by
    rw [e]; rfl
  unfold doubleCosetIndicator₂
  congr 1
  apply propext
  rw [hz]
  constructor
  · rintro ⟨u, hu, w, hw, e1⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    show (QuotientGroup.mk (u * g) : _ ⧸ RamanujanSelberg.KO v r) = z
    rw [← QuotientGroup.out_eq' z, QuotientGroup.eq, e1]
    simpa [mul_assoc] using hw
  · rintro ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨kk, hk, e2⟩ := out_smul' v u (g : _ ⧸ RamanujanSelberg.KO v r)
    obtain ⟨k2, hk2⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) g
    refine ⟨u, hu, k2 * kk, mul_mem k2.2 hk, ?_⟩
    show Quotient.out (u • (g : _ ⧸ RamanujanSelberg.KO v r)) = _
    rw [e2, hk2]; group

theorem finsum_doubleCoset_eq_sum_representatives (g : GL (Fin r) (v.adicCompletion k)) {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) {Ψ : GL (Fin r) (v.adicCompletion k) → ℂ}
    (hΨ : ∀ y, ∀ kk ∈ RamanujanSelberg.KO v r, Ψ (y * kk) = Ψ y) :
    ∑ᶠ z : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r, (doubleCosetIndicator₂ v g z.out : ℂ) * Ψ z.out = ∑ a ∈ J, Ψ a := by
  simp_rw [doubleCosetIndicator_out_eq_ite v g hJ]
  rw [finsum_eq_sum_of_support_subset _ (s := J.image (fun x : GL (Fin r) (v.adicCompletion k) => (QuotientGroup.mk x : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r))) (fun z hz => by
    simp only [Function.mem_support] at hz
    by_contra h
    rw [Finset.mem_coe] at h
    rw [if_neg h] at hz
    simp at hz)]
  rw [Finset.sum_congr rfl fun z hz => by rw [if_pos hz, Int.cast_one, one_mul]]
  rw [Finset.sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨kk, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) a
  rw [hk, hΨ _ _ kk.2]

end hl

section ci
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (v : RamanujanSelberg.Pl k)

theorem doubleCosetIndicator_mul_left (h : GL (Fin r) (v.adicCompletion k)) {kk : GL (Fin r) (v.adicCompletion k)} (hk : kk ∈ RamanujanSelberg.KO v r)
    (y : GL (Fin r) (v.adicCompletion k)) : doubleCosetIndicator₂ v h (kk * y) = doubleCosetIndicator₂ v h y := ((doubleCosetIndicator_isHeckeFunction v h).1 kk hk y).1

theorem doubleCosetIndicator_mul_right (h : GL (Fin r) (v.adicCompletion k)) {kk : GL (Fin r) (v.adicCompletion k)} (hk : kk ∈ RamanujanSelberg.KO v r)
    (y : GL (Fin r) (v.adicCompletion k)) : doubleCosetIndicator₂ v h (y * kk) = doubleCosetIndicator₂ v h y := ((doubleCosetIndicator_isHeckeFunction v h).1 kk hk y).2

theorem conv_cast (g h : GL (Fin r) (v.adicCompletion k)) {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) (y : GL (Fin r) (v.adicCompletion k)) :
    ((UnitarySimilitudeShimura.conv (RamanujanSelberg.KO v r) (doubleCosetIndicator₂ v g) (doubleCosetIndicator₂ v h) y : ℤ) : ℂ) = ∑ a ∈ J, (doubleCosetIndicator₂ v h (a⁻¹ * y) : ℂ) := by
  unfold UnitarySimilitudeShimura.conv
  have hfin : (Function.support fun δ : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r =>
      doubleCosetIndicator₂ v g δ.out * doubleCosetIndicator₂ v h (δ.out⁻¹ * y)).Finite := ((doubleCosetIndicator_isHeckeFunction v g).2).subset fun δ hδ => by
    simp only [Function.mem_support, Set.mem_ofPred_eq] at hδ ⊢
    exact fun h0 => hδ (by rw [h0, zero_mul])
  rw [show ((∑ᶠ δ : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r, doubleCosetIndicator₂ v g δ.out * doubleCosetIndicator₂ v h (δ.out⁻¹ * y) : ℤ) : ℂ) =
    Int.castRingHom ℂ (∑ᶠ δ : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r, doubleCosetIndicator₂ v g δ.out * doubleCosetIndicator₂ v h (δ.out⁻¹ * y))
    from rfl, map_finsum _ hfin]
  simp only [eq_intCast, Int.cast_mul]
  refine finsum_doubleCoset_eq_sum_representatives v g hJ (Ψ := fun u => (doubleCosetIndicator₂ v h (u⁻¹ * y) : ℂ)) fun u kk hk => ?_
  simp only [mul_inv_rev, mul_assoc]
  rw [doubleCosetIndicator_mul_left v h (inv_mem hk)]

theorem sum_representatives_mul_eq_finsum_convolution (g h : GL (Fin r) (v.adicCompletion k)) {Jg Jh : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJg : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g Jg) (hJh : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) h Jh) {ψ : GL (Fin r) (v.adicCompletion k) → ℂ}
    (hψ : ∀ y, ∀ kk ∈ RamanujanSelberg.KO v r, ψ (y * kk) = ψ y) :
    ∑ a ∈ Jg, ∑ b ∈ Jh, ψ (a * b) =
      ∑ᶠ z : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r, ((UnitarySimilitudeShimura.conv (RamanujanSelberg.KO v r) (doubleCosetIndicator₂ v g) (doubleCosetIndicator₂ v h) z.out : ℤ) : ℂ) * ψ z.out := by
  simp_rw [conv_cast v g h hJg, Finset.sum_mul]
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← finsum_comp_equiv (MulAction.toPerm a : Equiv.Perm (GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r))]
    have e : ∀ z : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r,
        (doubleCosetIndicator₂ v h (a⁻¹ * ((MulAction.toPerm a : Equiv.Perm _) z).out) : ℂ) * ψ ((MulAction.toPerm a : Equiv.Perm _) z).out =
        (doubleCosetIndicator₂ v h z.out : ℂ) * ψ (a * z.out) := fun z => by
      obtain ⟨kk, hk, e⟩ := out_smul' v a z
      simp only [MulAction.toPerm_apply]
      rw [e, show a⁻¹ * (a * z.out * kk) = z.out * kk by group, doubleCosetIndicator_mul_right v h hk, hψ _ _ hk]
    simp_rw [e]
    exact (finsum_doubleCoset_eq_sum_representatives v h hJh (Ψ := fun u => ψ (a * u)) fun u kk hk => by simp only [← mul_assoc]; exact hψ _ _ hk).symm
  · intro a _
    refine (((doubleCosetIndicator_isHeckeFunction v h).2).image fun z' => a • z').subset fun z hz => ?_
    simp only [Function.mem_support] at hz
    refine ⟨a⁻¹ • z, ?_, by simp⟩
    simp only [Set.mem_ofPred_eq]
    obtain ⟨kk, hk, e⟩ := out_smul' v a⁻¹ z
    rw [e, doubleCosetIndicator_mul_right v h hk]
    intro h0; exact hz (by rw [h0]; simp)

theorem loc_comm (g h : GL (Fin r) (v.adicCompletion k)) {Jg Jh : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJg : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g Jg) (hJh : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) h Jh) {ψ : GL (Fin r) (v.adicCompletion k) → ℂ}
    (hψ : ∀ y, ∀ kk ∈ RamanujanSelberg.KO v r, ψ (y * kk) = ψ y) :
    ∑ a ∈ Jg, ∑ b ∈ Jh, ψ (a * b) = ∑ b ∈ Jh, ∑ a ∈ Jg, ψ (b * a) := by
  rw [sum_representatives_mul_eq_finsum_convolution v g h hJg hJh hψ, sum_representatives_mul_eq_finsum_convolution v h g hJh hJg hψ]
  have hK : UnitarySimilitudeShimura.KOs v r = RamanujanSelberg.KO v r := UnitarySimilitudeShimura.LocalHeckeLift.kos_eq.trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.symm
  have h1 := doubleCosetIndicator_isHeckeFunction v g
  have h2 := doubleCosetIndicator_isHeckeFunction v h
  rw [← hK] at h1 h2
  have := UnitarySimilitudeShimura.LocalHeckeLift.conv_comm (w := v) (N := r) h1 h2
  rw [hK] at this
  rw [this]

end ci
end ArtinGaloisProofs.HeckeSpectralMeasurePair
