import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompletedIntegersResidueField

variable {k : Type} [Field k] [NumberField k] (v : Pl k)

theorem res_zero (x : v.adicCompletionIntegers k) :
    IsLocalRing.residue _ x = 0 ↔ Valued.v (x : v.adicCompletion k) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have h := x.2
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
  exact ⟨fun h' => lt_of_le_of_ne h h', fun h' => h'.ne⟩

theorem val_coe (y : k) : Valued.v (algebraMap k (v.adicCompletion k) y) = v.valuation k y :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v y

theorem approx (x : v.adicCompletionIntegers k) : ∃ r : 𝓞 k,
    Valued.v ((x : v.adicCompletion k) - algebraMap k (v.adicCompletion k) (r : k)) < 1 := by
  have ho : IsOpen {z : v.adicCompletion k | Valued.v (z - x) < 1} := by
    have h1 := Valued.isOpen_ball (v.adicCompletion k) 1
    simp only [Valuation.restrict_lt_one_iff] at h1
    exact h1.preimage (continuous_sub_right _)
  obtain ⟨y, hy⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).exists_mem_open ho ⟨x, by simp⟩
  simp only [Set.mem_ofPred_eq] at hy
  have hx1 : Valued.v (x : v.adicCompletion k) ≤ 1 := by
    have h := x.2; rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at h
  have hy1 : v.valuation k y ≤ 1 := by
    rw [← val_coe]
    calc Valued.v (algebraMap k (v.adicCompletion k) y)
        = Valued.v ((algebraMap k (v.adicCompletion k) y - x) + x) := by rw [sub_add_cancel]
      _ ≤ max (Valued.v (algebraMap k (v.adicCompletion k) y - x)) (Valued.v (x : v.adicCompletion k)) :=
          Valuation.map_add _ _ _
      _ ≤ 1 := max_le hy.le hx1
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v y hy1
  obtain ⟨e, i, hi, hei⟩ := (v.isMaximal).exists_inv d.2
  refine ⟨n * e, ?_⟩
  have hyr : y - ((n * e : 𝓞 k) : k) = y * ((i : 𝓞 k) : k) := by
    have : ((i : 𝓞 k) : k) = 1 - (e : k) * ((d : 𝓞 k) : k) := by
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hei
    have h2 : y * ((d : 𝓞 k) : k) = ((n : 𝓞 k) : k) := hnd
    rw [this]; push_cast; linear_combination ((e : 𝓞 k) : k) * h2
  have hvi : v.valuation k ((i : 𝓞 k) : k) < 1 := (HeightOneSpectrum.valuation_lt_one_iff_mem v i).mpr hi
  have hv2 : Valued.v (algebraMap k (v.adicCompletion k) y - algebraMap k (v.adicCompletion k) ((n * e : 𝓞 k) : k)) < 1 := by
    rw [← map_sub, val_coe, hyr, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hy1) hvi
  calc Valued.v ((x : v.adicCompletion k) - algebraMap k (v.adicCompletion k) ((n * e : 𝓞 k) : k))
      = Valued.v (-(algebraMap k (v.adicCompletion k) y - x) + (algebraMap k (v.adicCompletion k) y -
          algebraMap k (v.adicCompletion k) ((n * e : 𝓞 k) : k))) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_neg]) hv2

def ιr : 𝓞 k →+* IsLocalRing.ResidueField (v.adicCompletionIntegers k) :=
  (IsLocalRing.residue _).comp (algebraMap (𝓞 k) (v.adicCompletionIntegers k))

theorem ιr_surj : Function.Surjective (ιr v) := by
  intro ξ
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ξ
  obtain ⟨r, hr⟩ := approx v x
  refine ⟨r, ?_⟩
  rw [ιr, RingHom.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, res_zero]
  exact hr

theorem ιr_ker : RingHom.ker (ιr v) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, ιr, RingHom.comp_apply, res_zero]
  change Valued.v (algebraMap k (v.adicCompletion k) (r : k)) < 1 ↔ _
  rw [val_coe]
  exact HeightOneSpectrum.valuation_lt_one_iff_mem v r

def resEquiv : (𝓞 k ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers k) :=
  (Ideal.quotEquivOfEq (ιr_ker v).symm).trans (RingHom.quotientKerEquivOfSurjective (ιr_surj v))

theorem card_res : (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers k)) : ℝ) = q v := by
  rw [← Nat.card_congr (resEquiv v).toEquiv]
  simp [q, Ideal.absNorm_apply, Submodule.cardQuot_apply]

instance fin_res : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers k)) :=
  Finite.of_equiv _ (resEquiv v).toEquiv

def rep : IsLocalRing.ResidueField (v.adicCompletionIntegers k) → v.adicCompletionIntegers k :=
  Function.surjInv IsLocalRing.residue_surjective

theorem res_rep (ξ) : IsLocalRing.residue _ (rep v ξ) = ξ := Function.surjInv_eq _ ξ

theorem rep_inj : Function.Injective (rep v) := Function.injective_surjInv _

end GeneralLinearForms.Proofs₂.CompletedIntegersResidueField
