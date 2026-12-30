import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.CartanIndex
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology Polynomial
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

theorem roots_exist {r : ℕ} (a : ℕ → ℂ) (h0 : a 0 = 1) (hr : a r ≠ 0) :
    ∃ s : Fin r → ℂ, (∀ i, s i ≠ 0) ∧ ∀ j ≤ r, (Finset.univ.val.map s).esymm j = a j := by
  set q : ℂ[X] := ∑ j ∈ Finset.range r, C ((-1) ^ (r - j) * a (r - j)) * X ^ j with hq
  have hqd : q.degree < r := by
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2 fun j hj => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))
  set p : ℂ[X] := X ^ r + q with hp
  have hm : p.Monic := monic_X_pow_add hqd
  have hnd : p.natDegree = r := by rw [hp, natDegree_add_eq_left_of_degree_lt (by simpa using hqd), natDegree_X_pow]
  have hs : Splits p := IsAlgClosed.splits p
  have hcard : p.roots.card = r := by rw [← hnd]; exact splits_iff_card_roots.1 hs
  have hprod := hs.eq_prod_roots_of_monic hm
  have hcoeff : ∀ j, 1 ≤ j → j ≤ r → p.coeff (r - j) = (-1) ^ j * a j := by
    intro j h1 h2
    rw [hp, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, hq, finsetSum_coeff]
    rw [Finset.sum_eq_single (r - j)]
    · rw [coeff_C_mul_X_pow, if_pos rfl, Nat.sub_sub_self h2]
    · intro b _ hb; rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hb; exact absurd (Finset.mem_range.2 (by omega)) hb
  have hes : ∀ j ≤ r, p.roots.esymm j = a j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [h0]; simp [Multiset.esymm]
    have := hcoeff j hj1 hj
    rw [hprod, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; omega), hcard, Nat.sub_sub_self hj] at this
    have h1 : ((-1 : ℂ)) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ h1 this
  have hlen : p.roots.toList.length = r := by rw [Multiset.length_toList, hcard]
  set s : Fin r → ℂ := fun i => p.roots.toList.get ⟨i.1, by rw [hlen]; exact i.2⟩ with hsd
  have hmap : Finset.univ.val.map s = p.roots := by
    rw [Fin.univ_val_map]
    conv_rhs => rw [← Multiset.coe_toList p.roots]
    congr 1
    refine List.ext_get (by simp [hlen]) fun n h1 h2 => ?_
    simp [hsd]
  refine ⟨s, fun i hi => ?_, fun j hj => by rw [hmap]; exact hes j hj⟩
  have := hes r le_rfl
  rw [← hmap, Finset.esymm_map_val, show Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin r)), Finset.sum_singleton] at this
  exact hr (this ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi)


section Lemmas₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (v : RamanujanSelberg.Pl k)

theorem gi_zero : gi v r 0 = 1 := by
  apply Units.ext
  show (dg fun i => unif v ^ LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r 0) i).val = 1
  rw [diagonalGL_val]
  have : ∀ i : Fin r, LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r 0) i = 0 := fun i => by
    simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]
  simp [this]

theorem δ_zero : δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r 0)) = 1 := by
  have := RamanujanSelberg.HeckeCosetSatake.delta (v := v) (n := r) 0 (Nat.zero_le r)
  simp at this
  exact_mod_cast this

theorem avg_bi {Φ : GL (Fin r) (v.adicCompletion k) → ℂ} (hΦ : ∀ y, ∀ kk ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r), Φ (kk * y) = Φ y)
    (y : GL (Fin r) (v.adicCompletion k)) : ArtinGaloisProofs.a12_satake.avg Φ y = Φ y := by
  unfold ArtinGaloisProofs.a12_satake.avg
  have : (fun kk : SymplecticTransfer.IntegralGLSubgroup v (Fin r) => Φ (kk.1 * y)) = fun _ => Φ y := funext fun kk => hΦ y kk.1 kk.2
  rw [this, integral_const]
  simp

theorem sum_reps {g : GL (Fin r) (v.adicCompletion k)} {J J' : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup v (Fin r)) g J) (hJ' : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup v (Fin r)) g J')
    {Φ : GL (Fin r) (v.adicCompletion k) → ℂ} (hΦ : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (v := v) Φ) :
    ∑ x ∈ J, Φ x = ∑ x ∈ J', Φ x := by
  rw [ArtinGaloisProofs.a12_satake.fib' hΦ hJ, ArtinGaloisProofs.a12_satake.fib' hΦ hJ']
  have h1 : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ
  have h2 : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J' := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ'
  rw [reps_card_eq v h1 h2]

theorem doubleCosetDegree_mul_mul (y : GL (Fin r) (v.adicCompletion k)) {k1 k2 : GL (Fin r) (v.adicCompletion k)}
    (h1 : k1 ∈ RamanujanSelberg.KO v r) (h2 : k2 ∈ RamanujanSelberg.KO v r) : doubleCosetDegree v (k1 * y * k2) = doubleCosetDegree v y :=
  reps_card_eq v (isReps_KO_Jr v _) (ArtinGaloisProofs.a12_satake.reps_congr h1 h2 rfl (isReps_KO_Jr v y))

theorem doubleCosetDegree_one : doubleCosetDegree v (1 : GL (Fin r) (v.adicCompletion k)) = 1 := by
  have hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) (1 : GL (Fin r) (v.adicCompletion k)) {1} :=
    ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by rw [Finset.mem_singleton.1 hj]; group⟩,
      fun u hu w hw => ⟨1, ⟨Finset.mem_singleton_self _, by simpa using mul_mem hu hw⟩,
        fun j hj => Finset.mem_singleton.1 hj.1⟩⟩
  unfold doubleCosetDegree
  rw [reps_card_eq v (isReps_KO_Jr v 1) hJ, Finset.card_singleton]

theorem heckeEigenvalue_star (t : Fin r → ℂ) (g : GL (Fin r) (v.adicCompletion k)) :
    sphericalHeckeEigenvalue₂ v (fun i => star (t i)) g = star (sphericalHeckeEigenvalue₂ v t g) := by
  obtain ⟨S, hS⟩ := exists_finset_heckeEigenvalue_eq_sum v g
  rw [hS, hS, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_mul', star_prod]
  congr 1
  · unfold dl; simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [star_zpow₀]

end Lemmas₂
end ArtinGaloisProofs.HeckeSpectralMeasurePair
