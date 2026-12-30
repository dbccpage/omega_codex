import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocallyConstantTranslates
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities
open LocalCorrespondence (lf)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def localEmbeddingAddHom (u : RamanujanSelberg.Pl k) : u.adicCompletion k →+ RamanujanSelberg.Ad k where
  toFun := singleFiniteAdele u
  map_zero' := Prod.ext rfl (RestrictedProduct.single_zero _ u)
  map_add' := fun a b => Prod.ext (add_zero 0).symm (RestrictedProduct.single_add _ u a b)

theorem adelicMatrix_one_apply_fst (i j : Fin r) : ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp; rfl
  · simp [h]; rfl

theorem localEmbedding_mem_adelicUnipotent (u : RamanujanSelberg.Pl k) (n : GL (Fin r) (u.adicCompletion k)) (hn1 : n.val.BlockTriangular id)
    (hn2 : ∀ i, n.val i i = 1) : RamanujanSelberg.finitePlaceEmbedding u n ∈ AdelicUpperUnipotent k r := by
  rw [adelicUnipotent_eq_upperUnitriangular]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [jFin_entry]
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    have : (n.val - 1) i j = 0 := by simp [Matrix.sub_apply, hn1 hij, hne]
    rw [this, show singleFiniteAdele u (0 : u.adicCompletion k) = 0 from (localEmbeddingAddHom u).map_zero, add_zero, Matrix.one_apply_ne hne]
  · rw [jFin_entry]
    have : (n.val - 1) i i = 0 := by simp [Matrix.sub_apply, hn2 i]
    rw [this, show singleFiniteAdele u (0 : u.adicCompletion k) = 0 from (localEmbeddingAddHom u).map_zero, add_zero, Matrix.one_apply_eq]

theorem chi_jFin (Z : Fix k r) (u : RamanujanSelberg.Pl k) (n : GL (Fin r) (u.adicCompletion k)) :
    Z.χ (RamanujanSelberg.finitePlaceEmbedding u n) = (Z.ψl u (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then n.val i j else 0) : ℂ) := by
  unfold Fix.χ
  have e : (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then (RamanujanSelberg.finitePlaceEmbedding u n).val i j else 0) =
      localEmbeddingAddHom u (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then n.val i j else 0) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · have hne : i ≠ j := fun e => by subst e; omega
      rw [jFin_entry, Matrix.one_apply_ne hne, zero_add, Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]; rfl
    · exact (map_zero _).symm
  rw [e]; rfl

theorem exists_spectralMeasure_mul_locallyConstant [IsTotallyComplex k] (Z : Fix k r) {Sg T : Finset (RamanujanSelberg.Pl k)} {h₀ : RamanujanSelberg.G k r → ℂ} {j jA : ℕ}
    (hH : SobolevTestHypotheses Z j Sg T h₀) (hj : jA ≤ j)
    (hA : ∀ (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ), Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w →
      ∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d)
    (h : GT T r → ℂ) (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h) :
    ∃ ν d, Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d := by
  obtain ⟨L, B, hL, hB, hin, hlev, hsob, -⟩ := hH.2.2.2.2.1 h hlc hcs
  exact hA _ L B hH.2.1 hin hL hlev hB (sobolev_of_order_le Z hj hsob)

theorem inst1 [IsTotallyComplex k] (Z : Fix k r) (hR : Z.μU.IsMulRightInvariant) {Sg T : Finset (RamanujanSelberg.Pl k)}
    {h₀ : RamanujanSelberg.G k r → ℂ} {j : ℕ} {ν₀ : Measure (Dat k)} {K : Dat k → (GT T r → ℂ) →ₗ[ℂ] ℂ}
    (hH : SobolevTestHypotheses Z j Sg T h₀) (hInt : IsSpectralMeasureDensity Z Sg T h₀ ν₀ K)
    (hex : ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h →
      ∃ ν d, Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d)
    (w : T) (n : (lf w.1).G r) (hn1 : n.val.BlockTriangular id) (hn2 : ∀ i, n.val i i = 1)
    (h : GT T r → ℂ) (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h) :
    ∀ᵐ x ∂ν₀, K x (fun z => h (Pi.mulSingle w n⁻¹ * z)) =
      ((Z.ψl w.1 (∑ i, ∑ j, if i.val + 1 = j.val then n.val i j else 0) : ℂ))⁻¹ * K x h := by
  set m : RamanujanSelberg.G k r := RamanujanSelberg.finitePlaceEmbedding w.1 n with hmdef
  have hm : m ∈ AdelicUpperUnipotent k r := localEmbedding_mem_adelicUnipotent w.1 n hn1 hn2
  have hwT : w.1 ∈ T := w.2
  have hminv : m⁻¹ = RamanujanSelberg.finitePlaceEmbedding w.1 n⁻¹ := (map_inv _ _).symm
  have hh0 : ∀ g, h₀ (m⁻¹ * g) = h₀ g := by
    intro g
    refine hH.2.2.2.2.2 ⟨m⁻¹, inv_mem hm⟩ (fun w' hw' => ?_) (fun i j => ?_) g
    · show cpt w' m⁻¹ = 1
      rw [hminv, cpt_jFin_ne (fun e => hw' (by rw [e]; exact hwT))]
    · show ((m⁻¹).val i j).1 = _
      rw [hminv, jFin_entry]
      show ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 + (0 : InfiniteAdeleRing k) = _
      rw [add_zero, adelicMatrix_one_apply_fst]
  have hf : (fun g => (fun g => h₀ g * h (prT T g)) (m⁻¹ * g)) =
      fun g => h₀ g * (fun z => h (Pi.mulSingle w n⁻¹ * z)) (prT T g) := by
    funext g
    simp only
    rw [hh0, hminv, projectionToPlaces_localEmbedding_mul]
  have hP := P_left Z hR (fun g => h₀ g * h (prT T g)) m hm
  rw [hf] at hP
  set c : ℂ := (Z.χ m)⁻¹ with hc
  have hcn : ‖c‖ = 1 := by rw [hc, norm_inv, chi_norm, inv_one]
  have hP' : (Z.P fun g => h₀ g * (fun z => h (Pi.mulSingle w n⁻¹ * z)) (prT T g)) =
      c • Z.P (fun g => h₀ g * h (prT T g)) := by
    rw [hP]; funext g; simp [hc]
  obtain ⟨ν, d, hsm⟩ := hex h hlc hcs
  have hsm' := isWhittakerSpectralMeasure_smul Z Sg _ ν d c hcn hsm
  rw [← hP'] at hsm'
  obtain ⟨hlc', hcs'⟩ := lc_left T w n⁻¹ hlc hcs
  have I1 := hInt _ hlc' hcs' ν (c • d) hsm'
  have I2 := hInt h hlc hcs ν d hsm
  have hQ : Integrable (fun x => K x (fun z => h (Pi.mulSingle w n⁻¹ * z)) - c * K x h) ν₀ :=
    I1.1.sub (I2.1.const_mul c)
  have hz := ae_zero_of hQ (fun F hF => by
    have e1 := I1.2 F hF
    have e2 := I2.2 F hF
    have : (fun x => F x * (K x (fun z => h (Pi.mulSingle w n⁻¹ * z)) - c * K x h)) =
        fun x => F x * K x (fun z => h (Pi.mulSingle w n⁻¹ * z)) - c * (F x * K x h) := by
      funext x; ring
    rw [this, integral_sub (int_bdd hF I1.1) ((int_bdd hF I2.1).const_mul c), integral_const_mul, ← e1, ← e2,
      ← integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [sub_eq_zero]; congr 1; funext x; ring)
  filter_upwards [hz] with x hx
  have hx' : K x (fun z => h (Pi.mulSingle w n⁻¹ * z)) - c * K x h = 0 := hx
  rw [sub_eq_zero] at hx'
  rw [hx', hc, hmdef, chi_jFin]

end ArtinGaloisProofs.SpectralMeasureRelations
