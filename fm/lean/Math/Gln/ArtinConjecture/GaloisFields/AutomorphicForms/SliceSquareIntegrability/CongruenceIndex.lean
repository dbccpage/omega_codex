import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.CompactSet
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

variable {k : Fld} [NumberField k]

abbrev FiniteAdeles₉ (k : Fld) [NumberField k] := IsDedekindDomain.FiniteAdeleRing (𝓞 k) k

theorem valued_algebraMap_eq_valuation (v : RamanujanSelberg.Pl k) (q : k) : Valued.v (algebraMap k (v.adicCompletion k) q) = v.valuation k q :=
  IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q

theorem valued_algebraMap_natCast_le_one (v : RamanujanSelberg.Pl k) (n : ℕ) : Valued.v (algebraMap k (v.adicCompletion k) (n : k)) ≤ 1 := by
  rw [valued_algebraMap_eq_valuation]
  have := IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := k) v (n : 𝓞 k)
  simpa using this

theorem comp_eq (v : RamanujanSelberg.Pl k) (q c : k) (z : FiniteAdeles₉ k) :
    (algebraMap k (FiniteAdeles₉ k) q + algebraMap k (FiniteAdeles₉ k) c * z) v =
      algebraMap k (v.adicCompletion k) q + algebraMap k (v.adicCompletion k) c * z v :=
  rfl

theorem exists_q (R : ℕ) (hR : 0 < R) (z : FiniteAdeles₉ k) (hz : ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * z v) ≤ 1) :
    ∃ q : k, (∀ v : RamanujanSelberg.Pl k, Valued.v (algebraMap k (v.adicCompletion k) q +
        algebraMap k (v.adicCompletion k) (((R : k) ^ 3)⁻¹) * z v) ≤ 1) ∧
      ∃ m : 𝓞 k, (m : k) = (R : k) ^ 4 * q := by
  obtain ⟨q, hq⟩ := NumberField.AdelicBox.exists_algebraMap_add_mem_integralFiniteAdeles (𝓞 k) k
    (algebraMap k (FiniteAdeles₉ k) (((R : k) ^ 3)⁻¹) * z)
  have hq' : ∀ v : RamanujanSelberg.Pl k, Valued.v (algebraMap k (v.adicCompletion k) q +
      algebraMap k (v.adicCompletion k) (((R : k) ^ 3)⁻¹) * z v) ≤ 1 := by
    intro v
    have := hq v
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at this
    rw [← comp_eq]; exact this
  refine ⟨q, hq', exists_int_of_val _ fun v => ?_⟩
  have hR0 : (R : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← valued_algebraMap_eq_valuation]
  set A := algebraMap k (v.adicCompletion k) with hA
  have h4 : (R : k) ^ 4 * ((R : k) ^ 3)⁻¹ = R := by field_simp
  have e : A ((R : k) ^ 4 * q) = A ((R : k) ^ 4) * (A q + A (((R : k) ^ 3)⁻¹) * z v) - (R : v.adicCompletion k) * z v := by
    rw [mul_add, ← mul_assoc, ← map_mul A ((R : k) ^ 4) (((R : k) ^ 3)⁻¹), h4, map_mul, map_natCast]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (hz v))
  rw [map_mul]
  refine mul_le_one' ?_ (hq' v)
  have := valued_algebraMap_natCast_le_one v (R ^ 4)
  rwa [Nat.cast_pow] at this

def mOf (R : ℕ) (z : FiniteAdeles₉ k) : 𝓞 k :=
  if h : 0 < R ∧ ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * z v) ≤ 1 then
    (exists_q R h.1 z h.2).choose_spec.2.choose else 0

def kap (R : ℕ) (z : FiniteAdeles₉ k) : Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ZMod (R ^ 4) :=
  fun l => ((RingOfIntegers.basis k).repr (mOf R z) l : ZMod (R ^ 4))

theorem kap_eq (R : ℕ) (hR : 0 < R) (z z' : FiniteAdeles₉ k)
    (hz : ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * z v) ≤ 1)
    (hz' : ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * z' v) ≤ 1) (h : kap R z = kap R z') (v : RamanujanSelberg.Pl k) :
    Valued.v (z v - z' v) ≤ Valued.v (R : v.adicCompletion k) ^ 3 := by
  have H : 0 < R ∧ ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * z v) ≤ 1 := ⟨hR, hz⟩
  have H' : 0 < R ∧ ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * z' v) ≤ 1 := ⟨hR, hz'⟩
  set q := (exists_q R hR z hz).choose with hqd
  set q' := (exists_q R hR z' hz').choose with hqd'
  have hq := (exists_q R hR z hz).choose_spec.1
  have hq' := (exists_q R hR z' hz').choose_spec.1
  have hm : ((mOf R z : 𝓞 k) : k) = (R : k) ^ 4 * q := by
    simp only [mOf]; rw [dif_pos H]; exact (exists_q R hR z hz).choose_spec.2.choose_spec
  have hm' : ((mOf R z' : 𝓞 k) : k) = (R : k) ^ 4 * q' := by
    simp only [mOf]; rw [dif_pos H']; exact (exists_q R hR z' hz').choose_spec.2.choose_spec
  set b := RingOfIntegers.basis k with hb
  have hdvd : ∀ l, ((R ^ 4 : ℕ) : ℤ) ∣ b.repr (mOf R z') l - b.repr (mOf R z) l := fun l =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h l)
  choose c hc using hdvd
  set m'' : 𝓞 k := ∑ l, c l • b l with hm''
  have hdiff : mOf R z' - mOf R z = ((R ^ 4 : ℕ) : 𝓞 k) * m'' := by
    rw [← b.sum_repr (mOf R z' - mOf R z)]
    simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, hc, mul_smul]
    rw [← Finset.smul_sum, ← hm'', zsmul_eq_mul]
    push_cast; ring
  have hR0 : (R : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hqq : q' - q = (m'' : k) := by
    have e := congrArg (fun x : 𝓞 k => (x : k)) hdiff
    push_cast at e
    have e2 : (R : k) ^ 4 * (q' - q) = (R : k) ^ 4 * (m'' : k) := by linear_combination e - hm' + hm
    exact mul_left_cancel₀ (pow_ne_zero _ hR0) e2
  have hv1 : v.valuation k (q' - q) ≤ 1 := by
    rw [hqq]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := k) v m''
  set A := algebraMap k (v.adicCompletion k) with hA
  have key : A (((R : k) ^ 3)⁻¹) * (z v - z' v) =
      (A q + A (((R : k) ^ 3)⁻¹) * z v) - (A q' + A (((R : k) ^ 3)⁻¹) * z' v) + A (q' - q) := by
    rw [map_sub]; ring
  have hsmall : Valued.v (A (((R : k) ^ 3)⁻¹) * (z v - z' v)) ≤ 1 := by
    rw [key]
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le (hq v) (hq' v))) ?_)
    rw [valued_algebraMap_eq_valuation]; exact hv1
  have hback : z v - z' v = A ((R : k) ^ 3) * (A (((R : k) ^ 3)⁻¹) * (z v - z' v)) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hR0), map_one, one_mul]
  rw [hback, map_mul]
  calc Valued.v (A ((R : k) ^ 3)) * Valued.v (A (((R : k) ^ 3)⁻¹) * (z v - z' v))
      ≤ Valued.v (A ((R : k) ^ 3)) * 1 := by gcongr
    _ = Valued.v (R : v.adicCompletion k) ^ 3 := by rw [mul_one, map_pow, map_natCast, map_pow]
end ArtinGaloisProofs.SliceL2Bound
