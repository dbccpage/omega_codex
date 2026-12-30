import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Twists.ConstantFormGL1

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.ConstantFormGLOne (sum_one partialScalar_zero₃ scalarMatrix_mul_comm₂)

namespace GeneralLinearForms.Proofs₂.CharacterFormGL1

theorem eq_diagonal_det_of_rank_one {R : Type} [CommRing R] (y : GL (Fin 1) R) : y = blockScalarDiagonal 1 (GeneralLinearGroup.det y) := by
  apply Units.ext
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha; subst hb
  show y.val 0 0 = (diagonal fun c : Fin 1 => if c.val < 1 then ((GeneralLinearGroup.det y : Rˣ) : R) else 1) 0 0
  simp [Matrix.det_fin_one]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → IwahoriForms.TwistIsCuspForm → IwahoriForms.HeckeCharacterAlmostUnramified → GammaMultiplicativity.St_triv → RankOneFormOfIdeleClassCharacter := by
  intro _ _ hmat htwF hchU _ k _ _ _ _ v ϖ t x θ hLab hθ hcu
  have hc : IsCuspForm (fun _ : G k 1 => (1 : ℂ)) :=
    ⟨continuous_const, fun _ _ => rfl, fun _ => ⟨1, fun _ => by simp⟩, ⟨1, fun _ => by simp⟩, fun i h0 h1 => absurd h1 (by omega), fun h => by
      have := congrFun h 1; simp at this⟩
  have hS : ∀ u, Sat u (fun _ : G k 1 => (1 : ℂ)) {1} := fun u => by
    refine ⟨rfl, fun _ _ _ => rfl, fun ϖ _ i hi g => ?_⟩
    unfold hecke
    have h1 : ∀ z : GL (Fin 1) (u.adicCompletion k), (∀ x, z * x = x * z) → ∑ᶠ h ∈ MulAction.orbit (KO u 1) (z : _ ⧸ KO u 1), (fun _ : G k 1 => (1 : ℂ)) (g * finitePlaceEmbedding u h.out) = 1 := fun z hz =>
      sum_one (KO u 1) (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) z hz
    have hi' : i ≤ 1 := hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
    · rw [partialScalar_zero₃, h1 1 (fun x => by simp)]
      show (1 : ℂ) = _ * _ * 1
      simp [Multiset.esymm]
    · have e1 : ({1} : Multiset ℂ).esymm 1 = 1 := by simp [Multiset.esymm, Multiset.powersetCard_one]
      rw [h1 _ (scalarMatrix_mul_comm₂ ϖ), e1]
      show (1 : ℂ) = (√(q u) : ℂ) ^ (1 * (1 - 1)) * 1 * 1
      simp
  obtain ⟨hT1, hT2⟩ := htwF k 1 (fun _ => 1) θ hθ
  have hSat : ∀ u e, IsUnramifiedWithValueAt θ u e → Sat u (fun g : G k 1 => (1 : ℂ) * θ (GeneralLinearGroup.det g)) {e} := fun u e he => by
    have := hT2 u {1} e (hS u) he
    simpa using this
  obtain ⟨hU1, hU2⟩ := hchU k θ hθ
  obtain ⟨M, hMd, hLev⟩ := hU2 1
  have hθne : ∀ a, θ a ≠ 0 := fun a h => by
    have := hθ.abs a
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hj : ∀ y : GL (Fin 1) (v.adicCompletion k), θ (GeneralLinearGroup.det (finitePlaceEmbedding v y : G k 1)) = ((x.1 (GeneralLinearGroup.det y) : ℂˣ) : ℂ) := by
    intro y
    rw [← hcu]
    unfold cu
    rw [← eq_diagonal_det_of_rank_one y]
  refine ⟨⟨1, one_pos, _, hT1 hc⟩, rfl, hSat, rfl, fun y hy => by
    rw [List.mem_singleton] at hy; rw [hy]; exact one_ne_zero, _, fun g => cx v x.1 (GeneralLinearGroup.det g), ⟨hT1 hc, ?_, M, hMd, ?_⟩, ?_, ⟨?_, ⟨t, hLab.2.1, ?_⟩, ?_⟩, ?_⟩
  · exact hU1.mono fun u ⟨e, he, _⟩ => ⟨{e}, hSat u e he, hSat u e he⟩
  · intro y g hy
    show (1 : ℂ) * θ _ = 1 * θ _
    have := hLev y g hy
    simp only at this
    rw [this]
  · intro h
    have := congrFun h 1
    simp [cx] at this
  · intro y τ g hy
    show cx v x.1 (GeneralLinearGroup.det (y * dg τ * g)) = _ * cx v x.1 (GeneralLinearGroup.det g)
    rw [map_mul, map_mul, map_mul, map_mul, ((hmat _ 1).z0 y).2.2.2.2.2.2 hy, map_one, one_mul, ((hmat _ 1).dg).2.1]
    congr 1
    simp [chL, chX, chU]
  · intro κ hκ g
    show cx v x.1 (GeneralLinearGroup.det (g * κ)) = cx v x.1 (GeneralLinearGroup.det g)
    rw [map_mul, map_mul]
    have : x.1 (GeneralLinearGroup.det κ) = 1 := by
      apply x.2.2
      have := hκ.2 0 0
      simpa [Matrix.det_fin_one] using this
    show _ * ((x.1 (GeneralLinearGroup.det κ) : ℂˣ) : ℂ) = _
    rw [this]; simp
  · intro m hm
    funext h
    have h1 := congrFun hm 1
    show act (m.mapDomain (finitePlaceEmbedding v)) _ h = 0
    unfold act at h1 ⊢
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
    have : (m.sum fun y a => a * ((1 : ℂ) * θ (GeneralLinearGroup.det (h * finitePlaceEmbedding v y)))) = θ (GeneralLinearGroup.det h) * m.sum fun y a => a * cx v x.1 (GeneralLinearGroup.det (1 * y)) := by
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun y _ => ?_
      rw [map_mul, map_mul, hj, one_mul, one_mul]
      show _ = _ * (_ * ((x.1 (GeneralLinearGroup.det y) : ℂˣ) : ℂ))
      ring
    rw [this, h1]; simp
  · intro m hm
    funext g
    have h1 := congrFun hm 1
    change act (m.mapDomain (finitePlaceEmbedding v)) _ 1 = 0 at h1
    unfold act at h1 ⊢
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)] at h1
    have : (m.sum fun y a => a * cx v x.1 (GeneralLinearGroup.det (g * y))) = cx v x.1 (GeneralLinearGroup.det g) * m.sum fun y a => a * ((1 : ℂ) * θ (GeneralLinearGroup.det ((1 : G k 1) * finitePlaceEmbedding v y))) := by
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun y _ => ?_
      rw [map_mul, map_mul, one_mul, one_mul, hj]
      show _ * (_ * ((x.1 (GeneralLinearGroup.det y) : ℂˣ) : ℂ)) = _
      ring
    rw [this, h1]; simp

end GeneralLinearForms.Proofs₂.CharacterFormGL1
