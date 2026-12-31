import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.DiagonalMeasure
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open ArtinSoluble.L.Op (Witt)
open _root_.ArtinAllFields.EF.Op (meas Bd)
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]
  {A : Type} [CommRing A]

theorem hom_ext {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] (j : Λ →+* A)
    {f f' : Iwasawa R G →+* A} (m : ∀ x, f x ∈ j.range) (m' : ∀ x, f' x ∈ j.range) (a : ∀ r, f (algebraMap R _ r) = f' (algebraMap R _ r))
    (b : ∀ g, ∃ u, u - 1 ∈ maximalIdeal Λ ∧ f (of R g) = j u ∧ f' (of R g) = j u) (x) : f x = f' x := by
  nontriviality A
  have := IsLocalRing.of_surjective' _ j.rangeRestrict_surjective
  have := j.rangeRestrict_surjective.isLocalHom
  choose u s b b' using b
  refine congrArg Subtype.val (RingHom.congr_fun (ringHom_ext' (F := f.codRestrict _ m) (F' := f'.codRestrict _ m') (maximalIdeal _) ?_ (fun g => ?_)
    (fun r => Subtype.ext (a r)) fun g => Subtype.ext ((b g).trans (b' g).symm)) x)
  · simpa only [map_natCast] using map_nonunit j.rangeRestrict _ (PComplete.mem_maximalIdeal p Λ)
  · rw [show f.codRestrict _ m (of R g) = j.rangeRestrict (u g) from Subtype.ext (b g)]; simpa only [map_sub, map_one] using map_nonunit j.rangeRestrict _ (s g)

theorem exists_laurent (j : R →+* A) (nil : maximalIdeal R ^ e ≤ RingHom.ker j) :
    ∃ ψ : 𝕆 R →+* LaurentSeries A, (∀ s, ψ (MC.𝕆.of R s) = s.map j) ∧ ∀ k x, (ψ x).coeff k = j (x.coeff k) := by
  have : IsAdicComplete ((maximalIdeal R).map ((HahnSeries.C (Γ := ℤ)).comp j)) (LaurentSeries A) := isAdicComplete_of_pow_le (I := ⊥) (a := 1) (b := e) (by simp) <| by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]; intro r m; simp [show j r = 0 from nil m]
  refine (MC.BoundaryRing₂.exists_lift ((maximalIdeal R).map ((HahnSeries.C (Γ := ℤ)).comp j)) ((HahnSeries.ofPowerSeries ℤ A).comp (PowerSeries.map j))
    (fun r m => Set.mem_of_eq_of_mem (by simp) (Ideal.mem_map_of_mem _ m)) (.of_mul_eq_one (.single (-1) 1) (by simp))).imp fun ψ h => ⟨h, fun k x => ?_⟩
  obtain ⟨m, l, s, q, d⟩ := MC.BoundaryRing₂.dense' e x k
  have := (RingHom.sub_mem_ker_iff ψ).1 (Ideal.map_le_iff_le_comap.2 (fun r m => by
    rw [Ideal.mem_comap, RingHom.mem_ker, ← MC.𝕆.of_C, h]; simp [show j r = 0 from nil m]) d)
  rw [(RingHom.sub_mem_ker_iff j).1 (nil (MC.BoundaryRing₂.coeff_spec q d)), eq_sub_of_add_eq q]
  simpa [h, HahnSeries.coeff_mul_single] using congrArg (HahnSeries.coeff · (l : ℤ)) this

set_option maxHeartbeats 500000 in
theorem coeff_bd [Algebra (Witt p) A] (nil : (p : A) ^ e = 0) (𝔟 : Bd (PowerSeries (Witt p)) (MC.LaurentRing₃ A) K)
    (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (𝔟.char u).1 = algebraMap _ _ (MC.onePow (Witt p) (𝒯.d (𝒯.S.π u))).1) : ∃ ψ : 𝕆 (Z2 p) →+* MC.LaurentRing₃ A,
    (∀ k x, MC.LaurentRing₃.coeff k (ψ x) = algebraMap _ A (algebraMap _ (Witt p) (x.coeff k))) ∧ (∀ c, ψ (inf 𝒯 _ (𝒯.E.univ (Z2 p) c)) = algebraMap _ _ (MC.onePow (Witt p) (𝒯.d c)).1) ∧
    ∀ s α, ∀ V ⊆ Vec.cpt K N, 𝔟.φ (meas F s 𝔟.S 𝔟.Λ₀ α V) = ψ (inf 𝒯 _ (meas F s 𝒯.S _ α V)) := by
  obtain ⟨ψ, a, b⟩ : ∃ ψ : 𝕆 (Z2 p) →+* MC.LaurentRing₃ A, (∀ s, ψ (MC.𝕆.of _ s) = algebraMap _ _ (s.map (algebraMap _ (Witt p)))) ∧ _ :=
    exists_laurent (e := e) ((algebraMap _ A).comp (algebraMap (Z2 p) (Witt p))) (by
      rwa [Vec.maximalIdeal_Z2, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_natCast])
  have un (c) : ψ (inf 𝒯 _ (𝒯.E.univ (Z2 p) c)) = algebraMap _ _ (MC.onePow (Witt p) (𝒯.d c)).1 := by
    rw [inf_univ, a]
    exact congrArg _ (congrArg (PowerSeries.map · (.binomialSeries ℤ_[p] (𝒯.d c).toAdd)) (padicIntHom_unique ((algebraMap _ (Witt p)).comp (padicIntHom p (Z2 p)))))
  refine ⟨ψ, b, un, fun s α V l => ?_⟩
  obtain ⟨G, _, _, _, E, S, u⟩ := Vec.exists_isUniv K
  obtain ⟨κ, hκ, κπ⟩ := u.exists_hom 𝒯.S
  obtain ⟨ι, hι, ιπ⟩ := u.exists_hom 𝔟.S
  rw [← EF.Op.meas_map F s S _ 𝒯.S hκ (.id _) κπ (fun _ => rfl) (fun _ m => κπ _ (l m).2) α,
    ← EF.Op.meas_map F s S _ 𝔟.S hι (algebraMap (Z2 p) _) ιπ (fun _ => rfl) (fun _ m => ιπ _ (l m).2) α]
  obtain ⟨n, nil⟩ := 𝔟.nil
  have : IsAdicComplete ((𝔟.E.𝕀 𝔟.Λ₀).map 𝔟.φ) (MC.LaurentRing₃ A) :=
    isAdicComplete_of_pow_le (I := ⊥) (a := 1) (b := n) (by simp) (by rwa [← Ideal.map_pow, Ideal.map_le_iff_le_comap])
  let Φ := 𝔟.φ.comp (Edge.map hι (algebraMap (Z2 p) _))
  let Ψ := (ψ.comp (inf 𝒯 _)).comp (Edge.map hκ (.id _))
  refine RingHom.congr_fun (Bdry.hom_ext (F := Φ) (F' := Ψ) ((𝔟.E.𝕀 𝔟.Λ₀).map 𝔟.φ) ?_
    (hom_ext (p := p) (algebraMap (PowerSeries (Witt p)) _) (f := Φ.comp (algebraMap _ _)) (f' := Ψ.comp (algebraMap _ _)) ?_ ?_ ?_ ?_)) _
  all_goals intro x; simp only [Φ, Ψ, RingHom.comp_apply, Edge.map_algebraMap, mapCoeff_algebraMap, AlgHom.commutes, mapCoeff_of, push_of]
  · exact fun m => Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ((Edge.extends_map _ hι).2 m))
  · exact ⟨_, (𝔟.φ_eq _).symm⟩
  · rw [inf_apply, dia_algebraMap_eq_inc_tw, MC.inc, aug_mapCoeff, a]; exact RingHom.mem_range_self ..
  · conv_lhs => rw [𝔟.φ_eq, 𝔟.agree.out x (algebraMap _ _ x) rfl, 𝔟.φ₀_witt]
    conv_rhs => rw [inf_apply, dia_algebraMap_eq_inc_tw, MC.inc, aug_mapCoeff, a, mapCoeff_algebraMap, Two.Aux.tw_alg, AlgHom.commutes]
    exact congrArg _ (PowerSeries.map_C ..).symm
  · obtain ⟨z, n, rfl⟩ := u.exists_unit x
    rw [κπ z n, ιπ z n]; exact ⟨_, Two.Aux.onePow_mem (Witt p) _, h z n, un _⟩

end ArtinAllFields.EF.An.Diag
