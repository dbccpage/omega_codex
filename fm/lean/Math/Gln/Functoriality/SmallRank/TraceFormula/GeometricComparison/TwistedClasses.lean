import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularElements
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularCentralisers
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.EllipticCharts
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TwistedClassCompleteness
theorem comm_nrm {G : Type} [Group G] (θ : G →* G) (m : ℕ) (hθ : ∀ x, θ^[m + 1] x = x) (δ c : G)
    (hN : nrm θ (m + 1) δ = c) (hc : θ c = c) : Commute δ c := by
  have h1 : c = θ (nrm θ m δ) * δ := by rw [← hN, GeometricComparison.nrm_succ']
  have h0 : θ (θ^[m] δ) = δ := (Function.iterate_succ_apply' θ m δ).symm.trans (hθ δ)
  have h2 : c = δ * θ (nrm θ m δ) := by
    have h3 : nrm θ (m + 1) δ = θ^[m] δ * nrm θ m δ := CyclicCentraliserAlgebra.nrm_succ'' θ m δ
    calc c = θ c := hc.symm
      _ = θ (nrm θ (m + 1) δ) := by rw [hN]
      _ = _ := by rw [h3, map_mul, h0]
  calc δ * c = δ * (θ (nrm θ m δ) * δ) := congrArg (δ * ·) h1
    _ = (δ * θ (nrm θ m δ)) * δ := (mul_assoc _ _ _).symm
    _ = c * δ := by rw [← h2]
theorem cz' {G : Type} [Group G] (p d q w : G) (hw : Commute w q) : p * (d * w) * q = p * d * q * w := by
  simp only [mul_assoc]; rw [hw.eq]
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)}
theorem charpoly_units_conj_inv {R : Type} [CommRing R] (h γ : GL (Fin n) R) : (h⁻¹ * γ * h).val.charpoly = γ.val.charpoly := by
  simp [Units.val_mul]
theorem charpoly_component_twistedNorm_conj (b : BaseChangeDecomposition σ m n T N) (ho : orderOf σ = m + 1) (v : T) (x : GA L (Fin n)) (β : GL (Fin n) L) (c : ℝ) (j : ℤ) :
    (GeneralLinearGroup.map (b.ιT v 0).toRingHom ((List.ofFn (b.eL ((GeometricComparison.th σ n x)⁻¹ *
      (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1).reverse.prod.2 v)).val.charpoly =
    (GeneralLinearGroup.map (algebraMap L (Fv L (b.wT v 0)))
      (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β)).val.charpoly := by
  set y := (GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x with hy
  have hZ : nrm (GeometricComparison.th σ n) (m + 1) y = x⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β) *
      (scA (aI c) ^ j) ^ (m + 1)) * x := by
    rw [hy, GeometricComparison.nrm_conj' _ _ _ _ (GeometricComparison.th_iter ho x), GeometricComparison.nrm_mul_cen _ _ _ _ (by rw [map_zpow, GeometricComparison.th_a]) (GeometricComparison.a_cen c j),
      ← GeometricComparison.nrm_map (GeneralLinearGroup.map σ.toRingHom) (GeometricComparison.th σ n) (rationalToAdelicGL₄ L (Fin n)) (fun x => (GeometricComparison.th_rat x).symm)]
  have hL := b.L_T (nrm (GeometricComparison.th σ n) (m + 1) y) v 0
  have hE : (b.eL (nrm (GeometricComparison.th σ n) (m + 1) y)).1.1 0 = (List.ofFn (b.eL y).1.1).reverse.prod := by
    rw [GeometricComparison.decomposition_twistedNorm]; exact GeometricComparison.nrm_shift m _
  rw [hE] at hL
  rw [← hL, hZ]
  have ha : (((scA (aI c) : GA L (Fin n)) ^ j) ^ (m + 1)).2 = 1 := by
    rw [Prod.pow_snd, GeometricComparison.snd_zpow', GeometricComparison.scalarIdele_archimedean_snd, _root_.one_zpow, one_pow]
  have e : (x⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β) * (scA (aI c) ^ j) ^ (m + 1)) * x).2 =
      x.2⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β)).2 * x.2 := by
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, ha, mul_one]
  rw [e, map_mul, map_mul, map_inv, GeometricComparison.component_rational_eq_map, charpoly_units_conj_inv]
end SimpleTraceFormula.TwistedClassCompleteness
namespace SimpleTraceFormula
open TwistedClassCompleteness
theorem gcCompL : GcCompL := by
  intro F L _ _ _ _ _ _ _ σ m n hp hd ho hn hS hA T N b c hc v φ₀ φ _ hE δ' hδ' x hx
  obtain ⟨⟨β, j⟩, rfl, -⟩ := ((hS L n).mem hn c hc δ').1 hδ'
  dsimp only at hx ⊢
  have hy : ∀ k, φ₀ k ((b.eL ((GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1 k) ≠ 0 := by
    intro k h
    apply hx
    simp only [GeometricComparison.Phi]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h]
    simp
  have hell := hE _ hy
  obtain ⟨hdesc, hrest⟩ := hA F L σ m n hp hd ho hn
  obtain ⟨Q, hQ⟩ := hdesc β
  set Nβ := nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β with hNβ
  have hext := b.ιT_ext v 0
  have hvcp : ((List.ofFn (b.eL ((GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1).reverse.prod.2 v).val.charpoly =
      Q.map (algebraMap F (Fv F v.1)) := by
    apply Polynomial.map_injective (b.ιT v 0).toRingHom (b.ιT v 0).toRingHom.injective
    rw [← GeometricComparison.charpoly_generalLinearGroup_map, charpoly_component_twistedNorm_conj b ho, GeometricComparison.charpoly_generalLinearGroup_map, hQ, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => (hext.1.2 a).symm ▸ rfl
  have hQm : Q.Monic := Polynomial.monic_of_injective (algebraMap F L).injective (by rw [← hQ]; exact charpoly_monic _)
  have hdeg : Q.natDegree = n := by
    rw [← natDegree_map_eq_of_injective (algebraMap F L).injective, ← hQ, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hirr : Irreducible Q := hQm.irreducible_of_irreducible_map (algebraMap F (Fv F v.1)) Q (by rw [← hvcp]; exact hell)
  obtain ⟨M, hM⟩ := MonicCharpolyExistence.ex_charpoly hQm hdeg
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : (M.map (algebraMap F L)).det = Nβ.val.det := by
      rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, Matrix.charpoly_map, hM, hQ]
    have h2 : (M.map (algebraMap F L)).det = algebraMap F L M.det := ((algebraMap F L).map_det M).symm
    rw [h2, h0, map_zero] at h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 Nβ.isUnit).ne_zero h1.symm
  let γ : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero M hdet
  have hγ : γ.val.charpoly = Q := hM
  have hγi : Irreducible γ.val.charpoly := hγ ▸ hirr
  obtain ⟨h, hh⟩ := isConj_iff.1 (((hrest γ hγi).2.2) Nβ (by rw [hQ, GeometricComparison.charpoly_generalLinearGroup_map, hγ]))
  have hNδ : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) ((GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹) =
      GeneralLinearGroup.map (algebraMap F L) γ := by
    rw [GeometricComparison.nrm_conj' _ _ _ _ (CyclicCentraliserAlgebra.th_order ho _), inv_inv, ← hNβ, hh]
  have hfix : GeneralLinearGroup.map σ.toRingHom (GeneralLinearGroup.map (algebraMap F L) γ) =
      GeneralLinearGroup.map (algebraMap F L) γ := Units.ext (CyclicCentraliserAlgebra.sm_mF_eq_mF _)
  refine ⟨γ, (GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹, j, rationalToAdelicGL₄ L _ h, Subgroup.mem_sup_left ⟨h, rfl⟩, hγi,
    comm_nrm _ m (CyclicCentraliserAlgebra.th_order ho) _ _ hNδ hfix, hNδ, ?_⟩
  have e : β = (GeneralLinearGroup.map σ.toRingHom h)⁻¹ *
      ((GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹) * h := by
    rw [map_inv]; group
  rw [GeometricComparison.th_rat, cz' _ _ _ _ (GeometricComparison.a_cen c j (rationalToAdelicGL₄ L _ h)), ← map_inv, ← map_mul, ← map_mul, ← e]
end SimpleTraceFormula
