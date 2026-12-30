import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.CanonicalGeneratorExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.EmbeddingsAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.PlacesOverPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveHodgeTateWeights.R

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem points_separated_by_forms_atEveryPrime : Sep_Cut_atEveryPrime p := by
  intro Xc A Cv0 _ n G ι _ io y m g c hy hio hinj hg hrel
  classical
  obtain ⟨O, hOC, hOu, hOP⟩ := exists_valuationSubring_centered G hy (Cv0.a 0)
  have hXa : Polynomial.eval₂ (constantsEmbedding G) y (Polynomial.X - Polynomial.C (Cv0.a 0)) = y - constantsEmbedding G (Cv0.a 0) := by
    simp
  have hγ1 : O.valuation (y - constantsEmbedding G (Cv0.a 0)) < 1 := by
    have := ((hOP (Polynomial.X - Polynomial.C (Cv0.a 0))).2).mp (by simp)
    rwa [hXa] at this
  have hw0 : y - constantsEmbedding G (Cv0.a 0) ≠ 0 := fun h => hy (sub_eq_zero.mp h ▸ constantsEmbedding_mem_constants G _)
  have hu : (y - constantsEmbedding G (Cv0.a 0))⁻¹ ∉ O := u_not G O hw0 hγ1
  have hπi : ∀ i, io i (Cv0.T.x - algebraMap (Qb p) Cv0.T.KK (Cv0.a 0)) = y - constantsEmbedding G (Cv0.a 0) := fun i => by
    rw [map_sub, (hio i).2, (hio i).1]; rfl
  have hC : ∀ i (s : Qb p), io i (algebraMap (Qb p) Cv0.T.KK s) ∈ O := fun i s => by
    rw [(hio i).1]; exact hOC _ (constantsEmbedding_mem_constants G s)
  have hne : ∀ i, O.comap (io i) ≠ ⊤ := fun i =>
    comap_ne_top_of_not_mem_atEveryPrime Cv0.T.toPre0AtEveryPrime G O (io i) (z := (Cv0.T.x - algebraMap (Qb p) Cv0.T.KK (Cv0.a 0))⁻¹)
      (by rw [map_inv₀, hπi]; exact hu)
  let Pl : ι → Place (Qb p) Cv0.T.KK := fun i => placeUnderEmbeddingAtEveryPrime Cv0.T.toPre0AtEveryPrime G O (io i) (hC i) (hne i)
  have hval : ∀ i, (Pl i).1.valuation (Cv0.T.x - algebraMap (Qb p) Cv0.T.KK (Cv0.a 0)) < 1 := fun i => by
    show (O.comap (io i)).valuation _ < 1
    rw [comap_valuation_lt_one_iff₆, hπi]; exact hγ1
  have hgen : ∀ i, ∃ ν : Xc.F, Cv0.T.Gen Cv0.V (Pl i) ν := fun i => by
    obtain ⟨d, hd, -⟩ := TowerGaloisTheory.exists_generator_place_stabiliser_atEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V Cv0.V_open (Pl i)
    exact ⟨d, hd⟩
  choose ν hν using hgen
  set u := (y - constantsEmbedding G (Cv0.a 0))⁻¹ with hudef
  have polarization_condition : ∀ i k, io i (g k : Cv0.T.KK) -
      constantsEmbedding G (placeResidue (TowerGaloisTheory.placeUnderFixedField₂AtEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Pl i)) (g k)) * u ∈ O := by
    intro i k
    have hpar := Cv0.unr (Pl i) (hval i)
    have hU := isUnif_placeUnderFixedField_of_parameter_atEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Pl i) hpar
    have hdx := dx_local_parameter_eq_one_atEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Cv0.a 0)
    have h1 := sub_residue_div_mem_of_simple_pole _ hU hdx (hg k _)
    have h2 : io i ((g k : Cv0.T.KK) - algebraMap (Qb p) Cv0.T.KK
        (placeResidue (TowerGaloisTheory.placeUnderFixedField₂AtEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Pl i)) (g k)) /
        (Cv0.T.x - algebraMap (Qb p) Cv0.T.KK (Cv0.a 0))) ∈ O := h1
    rw [map_sub, map_div₀, (hio i).1, hπi i, div_eq_mul_inv] at h2
    exact h2
  by_contra hc
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (c i)) ⟨j, Finset.mem_univ j⟩
  have hmax' : ∀ i, O.valuation (c i) ≤ O.valuation (c i0) := fun i => hmax i (Finset.mem_univ i)
  have hc0 : c i0 ≠ 0 := by
    intro h0
    have := hmax' j
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hj this
  obtain ⟨l, hl, hchar⟩ := Cv0.chars (Pl i0) (hval i0)
  obtain ⟨a, hres, hsum⟩ := hrel l hl
  have hres' : ∀ i, ∑ k, a k * algebraMap (Qb p) ℂ_[p] (placeResidue (TowerGaloisTheory.placeUnderFixedField₂AtEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Pl i)) (g k)) =
      GaussFieldAbelConverse.zc p (l (ν i)) := fun i => hres _ (Pl i) (ν i) rfl (hν i)
  let e : ι → G.CC := fun i => G.io (GaussFieldAbelConverse.zc p (l (ν i)))
  let H : ι → G.CC := fun i => ∑ k, G.io (a k) *
    (io i (g k : Cv0.T.KK) - constantsEmbedding G (placeResidue (TowerGaloisTheory.placeUnderFixedField₂AtEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Pl i)) (g k)) * u)
  have hsplit : ∀ i, ∑ k, G.io (a k) * io i (g k : Cv0.T.KK) = u * e i + H i := by
    intro i
    have : e i = ∑ k, G.io (a k) * constantsEmbedding G (placeResidue (TowerGaloisTheory.placeUnderFixedField₂AtEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Pl i)) (g k)) := by
      show G.io (GaussFieldAbelConverse.zc p (l (ν i))) = _
      rw [← hres' i, map_sum]
      simp only [map_mul]
      rfl
    rw [this, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have he : ∀ i, i ≠ i0 → e i = 0 := by
    intro i hi
    have hl0 : l (ν i) = 0 := by
      by_contra h
      obtain ⟨d, hdV, hMv⟩ := (hchar (Pl i) (ν i) (hval i) (hν i)).mp h
      have h7 := (TowerGaloisTheory.places_same_trace_iff_conjugate_atEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V Cv0.V_open (Pl i) (Pl i0)).mpr ⟨d, hdV, hMv⟩
      have hpar := Cv0.unr (Pl i) (hval i)
      have heq := embeddings_agree_of_same_place_atEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V G O hy (Cv0.a 0) hOP (io i) (io i0) (hio i).1 (hio i0).1
        (hio i).2 (hio i0).2 (TowerGaloisTheory.placeUnderFixedField₂AtEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Pl i)) (fun w => Iff.rfl) (fun w => h7 w w.2)
        ⟨_, hpar.1⟩ (isUnif_placeUnderFixedField_of_parameter_atEveryPrime Cv0.T.toPre0AtEveryPrime Cv0.V (Pl i) hpar) rfl
      exact hi (hinj i i0 heq)
    show G.io (GaussFieldAbelConverse.zc p (l (ν i))) = 0
    rw [hl0, map_zero, map_zero]
  have hl0 : l (ν i0) ≠ 0 := (hchar (Pl i0) (ν i0) (hval i0) (hν i0)).mpr
    ⟨1, one_mem _, one_mem _, fun z => by rw [TowerGaloisTheory.galoisTowerAction_one_atEveryPrime]⟩
  have he0 : e i0 ≠ 0 := by
    show G.io (GaussFieldAbelConverse.zc p (l (ν i0))) ≠ 0
    rw [map_ne_zero]
    intro h
    have hinjz : Function.Injective (GaussFieldAbelConverse.zc p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
    exact hl0 (hinjz (by rw [h, map_zero]))
  have he0O : (e i0)⁻¹ ∈ O := hOC _ (inv_mem ((G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))
  have hH : ∀ i, H i ∈ O := fun i =>
    sum_mem fun k _ => mul_mem (hOC _ ((G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)) (polarization_condition i k)
  have hsum' : ∑ i, c i * (u * e i + H i) = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsplit i]
  exact false_of_single_polar_term_relation O c e H u hu i0 hmax' hc0 he he0 he0O hH hsum'

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
