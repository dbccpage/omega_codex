import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.BoundaryTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureConstantTerm
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open _root_.ArtinAllFields.EF.An.Diag
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open ArtinSoluble.L.Op (Witt)
open _root_.ArtinAllFields.EF.Op (kappa Bd)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : EF.An.Torus K) (F : Model 𝔈 K) (s : Bool) (N M : ℕ) [NeZero N] [NeZero M]
  {A k : Type} [CommRing A] [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
include Q root

set_option maxHeartbeats 800000 in
theorem kappa_bd [Algebra (Witt p) A] (𝔟 : Bd (PowerSeries (Witt p)) (MC.LaurentRing₃ A) K)
    (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (𝔟.char u).1 = algebraMap _ _ (MC.onePow (Witt p) (𝒯.d (𝒯.S.π u))).1) (ψ : 𝕆 (Witt p) →+* MC.LaurentRing₃ A)
    (a : ∀ s, ψ (MC.𝕆.of _ s) = algebraMap _ _ s) (V) : 𝔟.φ (kappa F s N M 𝔟.S 𝔟.Λ₀ V) = ψ (inf 𝒯 _ (kappa F s N M 𝒯.S (Witt p) V)) := by
  have un (c) : ψ (inf 𝒯 _ (𝒯.E.univ (Witt p) c)) = algebraMap _ _ (MC.onePow (Witt p) (𝒯.d c)).1 := by rw [inf_univ, a]
  obtain ⟨G, _, _, _, E, S, u⟩ := Vec.exists_isUniv K
  obtain ⟨κ, hκ, κπ⟩ := u.exists_hom 𝒯.S
  obtain ⟨ι, hι, ιπ⟩ := u.exists_hom 𝔟.S
  rw [← EF.Op.kappa_map F s N M S (Witt p) Q root 𝒯.S hκ (.id _) κπ (fun _ => rfl),
    ← EF.Op.kappa_map F s N M S (Witt p) Q root 𝔟.S hι (algebraMap (Witt p) 𝔟.Λ₀) ιπ (fun _ => rfl)]
  obtain ⟨n, nil⟩ := 𝔟.nil
  have : IsAdicComplete ((𝔟.E.𝕀 𝔟.Λ₀).map 𝔟.φ) (MC.LaurentRing₃ A) :=
    isAdicComplete_of_pow_le (I := ⊥) (a := 1) (b := n) (by simp) (by rwa [← Ideal.map_pow, Ideal.map_le_iff_le_comap])
  let Φ := 𝔟.φ.comp (Edge.map hι (algebraMap (Witt p) _))
  let Ψ := (ψ.comp (inf 𝒯 _)).comp (Edge.map hκ (.id _))
  refine RingHom.congr_fun (Bdry.hom_ext (F := Φ) (F' := Ψ) ((𝔟.E.𝕀 𝔟.Λ₀).map 𝔟.φ) ?_
    (EF.An.Diag.hom_ext (p := p) (algebraMap (PowerSeries (Witt p)) _) (f := Φ.comp (algebraMap _ _)) (f' := Ψ.comp (algebraMap _ _)) ?_ ?_ ?_ ?_)) _
  all_goals intro x; simp only [Φ, Ψ, RingHom.comp_apply, Edge.map_algebraMap, mapCoeff_algebraMap, AlgHom.commutes, mapCoeff_of, push_of]
  · exact fun m => Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ((Edge.extends_map _ hι).2 m))
  · exact ⟨_, (𝔟.φ_eq _).symm⟩
  · rw [EF.An.Diag.inf_apply, dia_algebraMap_eq_inc_tw, MC.inc, aug_mapCoeff, a]; exact RingHom.mem_range_self ..
  · conv_lhs => rw [𝔟.φ_eq, 𝔟.φ₀_witt]
    conv_rhs => rw [EF.An.Diag.inf_apply, dia_algebraMap_eq_inc_tw, MC.inc, aug_mapCoeff, a, mapCoeff_algebraMap, EF.An.Two.Aux.tw_alg, AlgHom.commutes]
    rfl
  · obtain ⟨z, n, rfl⟩ := u.exists_unit x
    rw [κπ z n, ιπ z n]; exact ⟨_, EF.An.Two.Aux.onePow_mem (Witt p) _, h z n, un _⟩

theorem kappa_inf {Λ R : Type} [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] [Algebra (Witt p) R] [EF.Op.Agree p R]
    [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [Algebra (Witt p) Λ] [EF.Op.Agree p Λ] (j : Λ →+* R) [IsLocalHom j]
    (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ R z) (V) :
    inf 𝒯 R (kappa F s N M 𝒯.S R V) = MC.𝕆.map j (inf 𝒯 _ (kappa F s N M 𝒯.S Λ V)) := by
  rw [← EF.Op.kappa_map F s N M 𝒯.S Λ Q root 𝒯.S 𝒯.E.isHom_id j (fun _ _ => rfl) hj, EF.An.Diag.inf_apply, EF.An.Diag.inf_apply, ← aug_mapCoeff]
  exact congrArg _ (dia_spec_eq_amap_dia 𝒯 j _)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
