import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.WeightsFixedVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FixedLocalEigenvectors
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem tk_eq_dia_unif (w : RamanujanSelberg.Pl K) (j : ℕ) : UnitaryTraceFormula.tk w n j = RamanujanSelberg.blockScalarDiagonal j (SymplecticTransfer.unif w) := by
  apply Units.ext
  ext a b
  by_cases h : a = b
  · subst h
    by_cases h' : a.val < j <;> simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, RamanujanSelberg.blockScalarDiagonal, h']
  · simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, RamanujanSelberg.blockScalarDiagonal, h]

theorem hecke_eig (w : RamanujanSelberg.Pl K) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)) (α : Fin n → ℂ) (hα : AutomorphicRepresentationsGL.HeckeM ρ α) (y : ρ.Y)
    (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), ρ.π k y = y) (j : ℕ) (hj : j ≤ n) :
    ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (UnitaryTraceFormula.tk w n j)) y =
      ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (n - j)) * (AutomorphicRepresentationsGL.ms α).esymm j) • y := by
  obtain ⟨e1, -, -, h⟩ := RamanujanSelberg.hkL K n w
  obtain ⟨ho, hh⟩ := h (SymplecticTransfer.unif w) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif j hj
  have := hh ρ α y hα fun k hk => hy k (e1 ▸ hk)
  rw [tk_eq_dia_unif, ← e1]
  unfold ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ ho, map_sum, LinearMap.sum_apply]
  rw [finsum_mem_eq_finite_toFinset_sum _ ho] at this
  simpa [Representation.asAlgebraHom_single] using this

theorem fin_part {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (hp : IsProd D U Uw) (w : RamanujanSelberg.Pl D.K) (z : GL (Fin D.N) (w.adicCompletion D.K)) (hz : z ∈ Uw w) :
    ∃ u ∈ U, ArtinGalois.CuspidalCohomologyInputs.IsFinPartA D u (RamanujanSelberg.finitePlaceEmbedding w z) := by
  let u : FiniteAdelicGL₁₁ D := Matrix.GeneralLinearGroup.map (RingHom.snd _ _) (RamanujanSelberg.finitePlaceEmbedding w z)
  have hv1 : ∀ a b, ((RamanujanSelberg.finitePlaceEmbedding w z).val a b).1 = if a = b then 1 else 0 := fun a b => by
    show ((1 : Matrix _ _ (RamanujanSelberg.Ad D.K)) a b).1 + 0 = _
    rw [Matrix.one_apply, add_zero]
    split_ifs <;> rfl
  have hv2 : ∀ a b w', ((RamanujanSelberg.finitePlaceEmbedding w z).val a b).2 w' = (if a = b then 1 else 0) +
      (RestrictedProduct.single (fun w : RamanujanSelberg.Pl D.K => w.adicCompletionIntegers D.K) w
        (z.val a b - if a = b then 1 else 0)) w' := fun a b w' => by
    show ((1 : Matrix _ _ (RamanujanSelberg.Ad D.K)) a b).2 w' + (RestrictedProduct.single (fun w : RamanujanSelberg.Pl D.K => w.adicCompletionIntegers D.K) w
        ((z.val - 1) a b)) w' = _
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> rfl
  refine ⟨u, (hp.1 u).2 fun w' => ?_, fun a b => ⟨hv1 a b, rfl⟩⟩
  by_cases h : w' = w
  · subst h
    refine ⟨z, hz, Matrix.ext fun a b => ?_⟩
    show z.val a b = ((RamanujanSelberg.finitePlaceEmbedding w' z).val a b).2 w'
    rw [hv2, RestrictedProduct.single_eq_same, add_sub_cancel]
  · refine ⟨1, one_mem _, Matrix.ext fun a b => ?_⟩
    show (1 : Matrix _ _ _) a b = ((RamanujanSelberg.finitePlaceEmbedding w z).val a b).2 w'
    rw [hv2, Matrix.one_apply, RestrictedProduct.single_eq_of_ne _ _ h, add_zero]

theorem loc_vec (hn : 0 < n) {φ ψ : RamanujanSelberg.G K n → ℂ} (hs : Sph φ) (hψ : ψ ∈ SatakeSpan φ)
    (hψc : RamanujanSelberg.IsCuspForm ψ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hπ : ∀ v a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.satR π v = a)
    (w : RamanujanSelberg.Pl K) (V : Subgroup (GL (Fin n) (w.adicCompletion K))) (hV : IsOpen (V : Set (GL (Fin n) (w.adicCompletion K))))
    (hf : ∀ z ∈ V, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w z) = ψ g) :
    ∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ z ∈ V, (π.loc w).π z y = y := by
  obtain ⟨π', -, hL⟩ := RamanujanSelberg.down K ⟨n, hn, ψ, hψc⟩
  let St : Subgroup (GL (Fin n) (w.adicCompletion K)) :=
    { carrier := {k | ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  obtain ⟨y, hy, hA⟩ := hL.1 w (Subgroup.isOpen_mono (H₂ := St) hf hV)
  have fix : ∀ z ∈ V, (π'.loc w).π z y = y := fun z hz => by
    have key := hA Bool (fun b => if b then 1 else -1) (fun b => if b then z else 1) (fun x => by
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, mul_one, one_mul, neg_one_mul]
      rw [hf z hz x, add_neg_cancel])
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, one_smul, Module.End.one_apply, neg_smul] at key
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact key)
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hs, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_span hψ] with u ⟨a, ha⟩ hu
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n ψ π' u hL).1 a (hu a ha)).2, hπ u a ha]
  obtain ⟨E, hE⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds K n π' π hn hsat w).1
  exact ⟨E y, fun e => hy (E.injective (e.trans (map_zero E).symm)), fun z hz => by rw [← hE, fix z hz]⟩

theorem main {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (hn : 0 < D.N) (φ : RamanujanSelberg.G D.K D.N → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
    (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)) (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) (hs : Sph φ) (hA : ∀ w ∉ S, RamanujanSelberg.Sat w φ (A w))
    (hP : ArtinGalois.CuspidalOccurrence.PiOf D φ Pi) (hψ : ∃ ψ ∈ SatakeSpan φ, ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, ArtinGalois.CuspidalCohomologyInputs.IsFinPartA D u h → ψ (g * h) = ψ g)
    (w : RamanujanSelberg.Pl D.K) :
    ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z ∈ Uw w, (Pi.loc w).π z y = y) ∧
    (w ∉ S → ∀ j : ℕ, 1 ≤ j → j ≤ D.N →
      (Pi.loc w).π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) (UnitaryTraceFormula.tk w D.N j)) y = ev D w j (A w) • y) := by
  obtain ⟨ψ, hψ, h0, hf⟩ := hψ
  obtain ⟨hp, -, hS, hU, -⟩ := hL
  have hψc : RamanujanSelberg.IsCuspForm ψ := (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds D.K D.N φ hn ⟨hc, hs⟩ ψ hψ h0).1.1
  obtain ⟨y, y0, hy⟩ := loc_vec hn hs hψ hψc Pi (fun v a h => (hP.2 v a h).1) w (Uw w) (hU w).1 fun z hz g => by
    obtain ⟨u, hu, hh⟩ := fin_part D U Uw hp w z hz
    exact hf u hu _ g hh
  refine ⟨y, y0, hy, fun hw j _ hj => ?_⟩
  obtain ⟨-, α, hα, e⟩ := hP.2 w (A w) (hA w hw)
  rw [hecke_eig w (Pi.loc w) α hα y (fun k hk => hy k ((hS w hw).symm ▸ (RamanujanSelberg.hkL D.K D.N w).1.symm ▸ hk)) j hj, e]
  rfl

end ArtinGaloisProofs.FixedLocalEigenvectors

theorem ArtinGalois.CuspidalOccurrence.fixLoc_holds : ArtinGalois.CuspidalOccurrence.FixLoc := by
  unfold ArtinGalois.CuspidalOccurrence.FixLoc
  intro B D U Uw S f A hn Pi hL hs hA hP hψ w
  obtain ⟨n, hpos, φ, hc⟩ := f
  dsimp only at hn
  subst hn
  exact ArtinGaloisProofs.FixedLocalEigenvectors.main D U Uw S hpos φ hc A Pi hL hs hA hP hψ w
