import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.ComplexParameters
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements

set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open DworkFamily.St (Fld Qb Zb Gal)
open ArtinGalois.Fam (PlaceLiesAbove LiesOverWithResidueDegree Lies SatAt IsAlmostSphericalCuspForm)
open scoped Classical

namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

variable {A M K : Fld} [NumberField A] [NumberField M] [NumberField K]

theorem lies_ex (w : RamanujanSelberg.Pl K) : ∃ P, Lies P w := by
  have := w.isMaximal
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) Zb)]; exact bot_le)
  exact ⟨P, hP, e⟩

theorem exists_liesOverWithResidueDegree (h : A ≤ K) (w : RamanujanSelberg.Pl K) : ∃ (v : RamanujanSelberg.Pl A) (f : ℕ), LiesOverWithResidueDegree w v f := by
  let _ : Algebra A K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨P, hP, e⟩ := lies_ex w
  have : w.asIdeal.LiesOver (w.under (𝓞 A)).asIdeal := ⟨rfl⟩
  refine ⟨w.under (𝓞 A), w.asIdeal.inertiaDeg (𝓞 A), ⟨P, hP, e, ?_⟩, (Ideal.absNorm_pow_inertiaDeg _ _).symm⟩
  show P.under (𝓞 A) = w.asIdeal.under (𝓞 A)
  rw [← e]
  exact (under_comap h P).symm

theorem place_below_unique₂ (h : A ≤ K) {w : RamanujanSelberg.Pl K} {v v' : RamanujanSelberg.Pl A} (ho : PlaceLiesAbove w v) (ho' : PlaceLiesAbove w v') : v = v' := by
  rw [← under_of_over₂ h ho, ← under_of_over₂ h ho']

theorem deg_uniq {w : RamanujanSelberg.Pl K} {v : RamanujanSelberg.Pl A} {f f' : ℕ} (hf : LiesOverWithResidueDegree w v f) (hf' : LiesOverWithResidueDegree w v f') : f = f' :=
  Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm v) (hf.2.symm.trans hf'.2)

theorem liesOverWithResidueDegree_factor (h1 : A ≤ M) (h2 : M ≤ K) {w : RamanujanSelberg.Pl K} {v : RamanujanSelberg.Pl A} {f : ℕ} (ho : LiesOverWithResidueDegree w v f) :
    ∃ (u : RamanujanSelberg.Pl M) (f1 f2 : ℕ), LiesOverWithResidueDegree u v f1 ∧ LiesOverWithResidueDegree w u f2 ∧ f = f1 * f2 := by
  obtain ⟨u, f2, hu⟩ := exists_liesOverWithResidueDegree h2 w
  obtain ⟨v', f1, hv⟩ := exists_liesOverWithResidueDegree h1 u
  have hwv : LiesOverWithResidueDegree w v' (f1 * f2) := by
    refine ⟨?_, by rw [hu.2, hv.2, pow_mul]⟩
    obtain ⟨P, hP, e1, e2⟩ := hu.1
    refine ⟨P, hP, e1, ?_⟩
    let _ : Algebra A M := (IntermediateField.inclusion h1).toRingHom.toAlgebra
    rw [← under_comap h1 P, e2, ← under_of_over₂ h1 hv.1]
    rfl
  obtain rfl := place_below_unique₂ (h1.trans h2) ho.1 hwv.1
  exact ⟨u, f1, f2, hv, hu, deg_uniq ho hwv⟩

theorem ae_below (h : A ≤ K) {p : RamanujanSelberg.Pl A → Prop} (hp : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ v, PlaceLiesAbove w v → p v := by
  let _ : Algebra A K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hu : Tendsto (fun w : RamanujanSelberg.Pl K => w.under (𝓞 A)) cofinite cofinite :=
    Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v
  filter_upwards [hu.eventually hp] with w hw v ho
  rw [← under_of_over₂ h ho]; exact hw

theorem weakBaseChange_of_baseChange (h : A ≤ K) {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G K n → ℂ}
    (hb : ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ') :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ArtinGalois.Aut.WeakBC (ArtinGalois.Fam.mkF hn φ hb.1) ⟨1, fun _ => ArtinGalois.Fam.mkF hn φ' hb.2.1, fun _ => 0⟩ := by
  let _ : Algebra A K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  refine ⟨hb.2.2.1, ?_, ?_, ?_⟩
  · intro i; rfl
  · simp [RamanujanSelberg.RealIsobaricSum.rank, ArtinGalois.Fam.mkF]
  filter_upwards [hb.2.2.2.2] with w hw a ha
  obtain ⟨v, f, hv⟩ := exists_liesOverWithResidueDegree h w
  have e := under_of_over₂ h hv.1
  have hf : w.asIdeal.inertiaDeg (𝓞 A) = f := by
    have : w.asIdeal.LiesOver (w.under (𝓞 A)).asIdeal := ⟨rfl⟩
    have e' := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 A) (w.under (𝓞 A)).asIdeal w.asIdeal
    rw [e] at e'
    exact Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm _) (e'.trans hv.2)
  refine ⟨fun _ => a.map (· ^ f), fun _ => hw v f a hv (e ▸ ha), ?_⟩
  rw [hf]; simp

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
