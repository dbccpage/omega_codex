import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistSpecialisation.AdicIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.AdicIntegralMap
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)

section K
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} (F : Model 𝔈 K) {N : ℕ}

theorem continuous_det' : Continuous fun g : GL (Fin N) K => Matrix.GeneralLinearGroup.det g := by
  rw [Units.continuous_iff]
  constructor
  · have : (Units.val ∘ fun g : GL (Fin N) K => Matrix.GeneralLinearGroup.det g) = fun g : GL (Fin N) K => (g : Matrix (Fin N) (Fin N) K).det :=
      funext fun g => Matrix.GeneralLinearGroup.val_det_apply g
    rw [this]
    exact Units.continuous_val.matrix_det
  · have : (fun g : GL (Fin N) K => ((Matrix.GeneralLinearGroup.det g)⁻¹ : Kˣ).val) = fun g : GL (Fin N) K => ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det :=
      funext fun g => by rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply]
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_det

theorem continuous_ofQuadraticIntegers : Continuous (ofUnramifiedQuadraticIntegers F) := Isometry.continuous fun (_ : ↥(Z2 p)) => congrFun rfl

theorem continuous_cen : Continuous (cen N F) := by
  unfold cen
  exact Continuous.units_map _ ((continuous_algebraMap K (Matrix (Fin N) (Fin N) K)).comp (continuous_ofQuadraticIntegers F))

theorem norm_ofQuadraticIntegers_unit (z : (Z2 p)ˣ) : ‖(ofUnramifiedQuadraticIntegers F (z : Z2 p) : K)‖ = 1 := by
  have h1 : ‖(ofUnramifiedQuadraticIntegers F (z : Z2 p) : K)‖ ≤ 1 := (z : Z2 p).2.2
  have h2 : ‖(ofUnramifiedQuadraticIntegers F ((z⁻¹ : (Z2 p)ˣ) : Z2 p) : K)‖ ≤ 1 := ((z⁻¹ : (Z2 p)ˣ) : Z2 p).2.2
  have h3 : ‖(ofUnramifiedQuadraticIntegers F (z : Z2 p) : K)‖ * ‖(ofUnramifiedQuadraticIntegers F ((z⁻¹ : (Z2 p)ˣ) : Z2 p) : K)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (ofUnramifiedQuadraticIntegers F (z : Z2 p) : K), norm_nonneg (ofUnramifiedQuadraticIntegers F ((z⁻¹ : (Z2 p)ˣ) : Z2 p) : K)]

theorem norm_det_cen (z : (Z2 p)ˣ) : ‖((cen N F z).det : K)‖ = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  have : ((cen N F z : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = Matrix.diagonal fun _ => (ofUnramifiedQuadraticIntegers F (z : Z2 p) : K) := by
    simp [cen, Matrix.algebraMap_eq_diagonal]
  rw [this, Matrix.det_diagonal, Finset.prod_const, norm_pow, norm_ofQuadraticIntegers_unit, one_pow]

theorem norm_det_of_cen {z : (Z2 p)ˣ} {g : GL (Fin N) K} (h : ‖((cen N F z * g).det : K)‖ = 1) : ‖(g.det : K)‖ = 1 := by
  rwa [map_mul, Units.val_mul, norm_mul, norm_det_cen, one_mul] at h

end K

section One
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)
  {N : ℕ} [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

theorem char_eq (η : G →* Λˣ) {e : ℕ} {V : OpenSubgroup G} (hV : ∀ g ∈ V, ((η g : Λˣ) : Λ) - 1 ∈ maximalIdeal Λ ^ e)
    {a b : G} (h : a * b⁻¹ ∈ V) :
    Ideal.Quotient.mk (E.𝕀 Λ ^ e) (algebraMap Λ (E.𝔸 Λ) ((η a)⁻¹ : Λˣ)) =
      Ideal.Quotient.mk (E.𝕀 Λ ^ e) (algebraMap Λ (E.𝔸 Λ) ((η b)⁻¹ : Λˣ)) := by
  rw [Ideal.Quotient.eq, ← map_sub]
  have key : (((η a)⁻¹ : Λˣ) : Λ) - ((η b)⁻¹ : Λˣ) = -((((η a)⁻¹ : Λˣ) : Λ) * (((η (a * b⁻¹) : Λˣ) : Λ) - 1)) := by
    rw [map_mul, map_inv, Units.val_mul]
    linear_combination (((η b)⁻¹ : Λˣ) : Λ) * Units.inv_mul (η a)
  rw [key]
  exact pow_map (algebraMap Λ (E.𝔸 Λ)) (Weak.max_le Λ E) e (neg_mem (Ideal.mul_mem_left _ _ (hV _ h)))

theorem lc_char {Y : Type} [TopologicalSpace Y] (ρ : Y → G) (hρ : Continuous ρ) (η : G →* Λˣ)
    (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (e : ℕ) :
    IsLocallyConstant (Ideal.Quotient.mk (E.𝕀 Λ ^ e) ∘ fun y => algebraMap Λ (E.𝔸 Λ) ((η (ρ y))⁻¹ : Λˣ)) := by
  obtain ⟨V, hV⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (ArtinSoluble.PComplete.mem_maximalIdeal p Λ) hη e
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  refine ⟨(fun y' => ρ y' * (ρ y)⁻¹) ⁻¹' (V : Set G), V.isOpen.preimage (hρ.mul continuous_const),
    by simpa using V.one_mem, fun y' hy' => ?_⟩
  exact char_eq Λ η hV hy'

variable [Algebra (Z2 p) Λ]

theorem fn_eq (S : Site K E) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (U : Set (GL (Fin N) K))
    (z : (Z2 p)ˣ) (g : GL (Fin N) K) :
    (η (S.π (cen N F z * g).det))⁻¹.val • E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0) =
      if cen N F z * g ∈ U then algebraMap Λ (E.𝔸 Λ) ((η (S.π (cen N F z * g).det))⁻¹ : Λˣ) else 0 := by
  split_ifs <;> simp [Algebra.smul_def]

theorem isCont_fz (S : Site K E) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {U : Set (GL (Fin N) K)}
    (hU : IsTest .univ U) (z : (Z2 p)ˣ) :
    IsCont (E.𝕀 Λ) fun g : GL (Fin N) K =>
      if cen N F z * g ∈ U then algebraMap Λ (E.𝔸 Λ) ((η (S.π (cen N F z * g).det))⁻¹ : Λˣ) else 0 :=
  isCont_ite (U := (cen N F z * ·) ⁻¹' U) ((Homeomorph.mulLeft (cen N F z)).isCompact_preimage.2 hU.compact)
    (hU.isOpen.preimage (continuous_const_mul _))
    (lc_char Λ (fun g => S.π (cen N F z * g).det) ((map_continuous S.π).comp (continuous_det'.comp (continuous_const_mul _))) η hη)

theorem isCont_Fz (S : Site K E) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {U : Set (GL (Fin N) K)}
    (hU : IsTest .univ U) (α : Pole p (F.Idx N)) :
    IsCont (E.𝕀 Λ) fun z : (Z2 p)ˣ => mu F s S Λ (fun g =>
      if cen N F z * g ∈ U then algebraMap Λ (E.𝔸 Λ) ((η (S.π (cen N F z * g).det))⁻¹ : Λˣ) else 0) α where
  compact := isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
  smooth e := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z0
    obtain ⟨V, hV, hVU⟩ := compact_open_separated_mul_left hU.compact hU.isOpen subset_rfl
    obtain ⟨Vη, hVη⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (ArtinSoluble.PComplete.mem_maximalIdeal p Λ) hη e
    have hW : V ∩ V⁻¹ ∩ ((fun w : GL (Fin N) K => S.π w.det) ⁻¹' (Vη : Set G)) ∈ 𝓝 (1 : GL (Fin N) K) :=
      Filter.inter_mem (Filter.inter_mem hV (inv_mem_nhds_one _ hV))
        ((Vη.isOpen.preimage ((map_continuous S.π).comp continuous_det')).mem_nhds (by simpa using Vη.one_mem))
    obtain ⟨O, hOW, hO, h1O⟩ := mem_nhds_iff.1 hW
    refine ⟨(fun z => cen N F z * (cen N F z0)⁻¹) ⁻¹' O, hO.preimage ((continuous_cen F).mul continuous_const),
      by simpa using h1O, fun z hz => ?_⟩
    have hw := hOW hz
    have hcw : ∀ g, cen N F z * g = (cen N F z * (cen N F z0)⁻¹) * (cen N F z0 * g) := fun g => by
      rw [mul_assoc, inv_mul_cancel_left]
    have hiff : ∀ g, cen N F z * g ∈ U ↔ cen N F z0 * g ∈ U := fun g => by
      rw [hcw g]
      constructor
      · intro h
        have := hVU (Set.mul_mem_mul (Set.mem_inv.1 hw.1.2) h)
        rwa [inv_mul_cancel_left] at this
      · intro h
        exact hVU (Set.mul_mem_mul hw.1.1 h)
    simp only [Function.comp_apply]
    rw [mk_mu F s S Λ (isCont_fz F Λ S η hη hU z) e α, mk_mu F s S Λ (isCont_fz F Λ S η hη hU z0) e α]
    congr 1
    funext g
    simp only [Function.comp_apply]
    by_cases h0 : cen N F z0 * g ∈ U
    · rw [if_pos ((hiff g).2 h0), if_pos h0]
      refine char_eq Λ η hVη ?_
      rw [hcw g, map_mul, map_mul, mul_inv_cancel_right]
      exact hw.2
    · rw [if_neg (mt (hiff g).1 h0), if_neg h0]

end One

section Two
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)
  {N : ℕ} [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  {Gu : Type} [CommGroup Gu] [TopologicalSpace Gu] [IsFiniteZpModule p Gu] {Eu : Edge p Gu} (Su : Site K Eu) (Λu : Type) [CommRing Λu]
  [IsLocalRing Λu] [IsNoetherianRing Λu] [IsAdicComplete (maximalIdeal Λu) Λu] [PComplete p Λu] [Algebra (Z2 p) Λu]

theorem map_I_le {φ : Gu →ₜ* G} (hφ : Eu.IsHom E φ) (j : Λu →+* Λ) [IsLocalHom j] :
    Eu.𝕀 Λu ≤ (E.𝕀 Λ).comap (Edge.map hφ j) := by
  have : Ideal.map (Edge.map hφ j) (Eu.𝕀 Λu) ≤ E.𝕀 Λ := by
    show Ideal.map _ (Ideal.map (algebraMap _ _) (Eu.I Λu)) ≤ Ideal.map (algebraMap _ _) (E.I Λ)
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.comp_apply, Edge.map_algebraMap]
    exact Ideal.mem_map_of_mem _ (by simpa using hφ.I_le j ha)
  exact Ideal.map_le_iff_le_comap.1 this

theorem map_mu {φ : Gu →ₜ* G} (hφ : Eu.IsHom E φ) (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (Su.π z) = S.π z)
    (j : Λu →+* Λ) [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ Λu z) = algebraMap _ Λ z)
    {f : GL (Fin N) K → Eu.𝔸 Λu} (hf : IsCont (Eu.𝕀 Λu) f) (hs : ∀ g, f g ≠ 0 → φ (Su.π g.det) = S.π g.det)
    (α : Pole p (F.Idx N)) :
    Edge.map hφ j (mu F s Su Λu f α) = mu F s S Λ (fun g => Edge.map hφ j (f g)) α := by
  have hle := map_I_le Λ Λu hφ j
  unfold mu
  rw [map_adic _ hle ((isMeas F s N Su Λu).dist α) hf]
  refine adic_congr (hf.map _ hle) fun U t => ?_
  refine meas_map F s Su Λu S hφ j hS hj (fun g hg => hs g fun h0 => ?_) α
  have := t.sub hg
  simp [Function.mem_support, h0] at this

theorem map_fz {φ : Gu →ₜ* G} (hφ : Eu.IsHom E φ) (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (Su.π z) = S.π z)
    (j : Λu →+* Λ) [IsLocalHom j] (ηu : Gu →* Λuˣ) (η : G →* Λˣ) (e : ∀ g, (η (φ g) : Λ) = j (ηu g))
    {U : Set (GL (Fin N) K)} (hU : ∀ g ∈ U, ‖(g.det : K)‖ = 1) (z : (Z2 p)ˣ) (g : GL (Fin N) K) :
    Edge.map hφ j (if cen N F z * g ∈ U then algebraMap Λu (Eu.𝔸 Λu) ((ηu (Su.π (cen N F z * g).det))⁻¹ : Λuˣ) else 0) =
      if cen N F z * g ∈ U then algebraMap Λ (E.𝔸 Λ) ((η (S.π (cen N F z * g).det))⁻¹ : Λˣ) else 0 := by
  split_ifs with hg
  · rw [Rep.Shear.map_const, ← hS _ (hU _ hg), ← map_inv ηu, ← e, map_inv φ, map_inv η]
  · exact map_zero _

theorem fz_supp {φ : Gu →ₜ* G} (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (Su.π z) = S.π z) (ηu : Gu →* Λuˣ)
    {U : Set (GL (Fin N) K)} (hU : ∀ g ∈ U, ‖(g.det : K)‖ = 1) (z : (Z2 p)ˣ) (g : GL (Fin N) K)
    (h : (if cen N F z * g ∈ U then algebraMap Λu (Eu.𝔸 Λu) ((ηu (Su.π (cen N F z * g).det))⁻¹ : Λuˣ) else 0) ≠ 0) :
    φ (Su.π g.det) = S.π g.det := by
  by_cases hg : cen N F z * g ∈ U
  · exact hS _ (norm_det_of_cen F (hU _ hg))
  · exact absurd (if_neg hg) h

end Two

end ArtinAllFieldsProofs.AdicIntegralMap
