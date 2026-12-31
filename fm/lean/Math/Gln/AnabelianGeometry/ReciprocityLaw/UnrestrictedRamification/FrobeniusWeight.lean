import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.FrobeniusWeightGraph
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.LocalCurveDeterminants
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierComposition
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Filter Matrix Weights LocalCurve

namespace FrobeniusWeight
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (chA padicComponent)

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {v : Place K} {p ℓ g : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] {ι : AlgebraicClosure K →+* PadicAlgCl ℓ}

open DeRham.Duality in
theorem determinant_sq (hX : X.cuspGroups = ∅) (V : X.topLevel.Layer p) {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : F ≃ₜ* X.Δ) {a b : Fin g → (⊤ : Subgroup F)}
    (hF : AbsoluteGrothendieck.SecondMomentDistributions.SurfSys p ⊤ g a b) {T : MulAut F} {e : X.E}
    (hT : ∀ y, (φ (T y) : X.E) = e * φ y * e⁻¹) {z : ℤ_[p]} (hz : AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p a b T z) :
    determinant V.ρ (X.proj e) ^ 2 = (z : ℚ_[p]) ^ V.N := by
  obtain ⟨π, hπ, dual⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p hF
  let x (j) : F := (Sum.elim a b j).1
  have geom (y : F) : (φ y).1 ∈ X.topLevel.geom := ⟨trivial, (φ y).2⟩
  have one : of (fun i j => (π i (x j) : ℚ_[p])) = 1 := Matrix.ext fun i j => by
    rw [of_apply, dual, ← transpose_one, transpose_apply, one_apply]
    split_ifs <;> rfl
  let A := of fun i j => V.cls (φ (x j)) i
  have hA (y : F) : V.cls (φ y) = A *ᵥ fun j => (π j y : ℚ_[p]) := funext fun i => by
    obtain ⟨d, l, hl, h⟩ := exists_integral p (f := fun y => V.cls (φ y) i)
      ((continuous_apply i).comp (V.continuousOn_cls.comp_continuous φ.continuous.subtype_val geom))
      fun y y' => map_mul φ y y' ▸ congrFun (V.cls_mul (geom y) (geom y')) i
    rw [h, AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_rep p hF hπ dual hl y trivial]
    simp only [A, x, mulVec, dotProduct, of_apply, h, PadicInt.coe_sum, PadicInt.coe_mul,
      Finset.mul_sum, mul_assoc]
  obtain ⟨B, hB⟩ : ∃ B : Matrix _ _ ℚ_[p], ∀ y, (fun j => (π j y : ℚ_[p])) = B *ᵥ V.cls (φ y) := by
    let ψ (y : X.topLevel.proj.ker) : F := φ.symm ⟨y.1.1, y.2⟩
    let f (j) : X.topLevel.H1 p := ⟨fun y => π j (ψ y),
      ((continuousOn_univ.1 (hπ j).1).comp (φ.symm.continuous.comp (by fun_prop))).subtype_val,
      fun y y' => by rw [← PadicInt.coe_add, ← (hπ j).2 _ trivial _ trivial, ← map_mul]; rfl,
      by simp [Extension.cuspidal, hX]⟩
    refine ⟨of fun j => V.basis.repr (f j), fun y => funext fun j => ?_⟩
    exact (congrArg (fun y => (π j y : ℚ_[p])) (φ.symm_apply_apply y).symm).trans
      (Layers.Classes.apply_eq_dotProduct_cls V (f j) ⟨⟨φ y, trivial⟩, (φ y).2⟩)
  have hBA : B * A = 1 := one ▸ Matrix.ext fun i j => (congrFun (hB (x j)) i).symm
  have hAB : A * B = 1 := toLin'.injective <| Layers.Classes.linearMap_ext_cls V fun y hy => by
    simpa [hB] using (hA (φ.symm ⟨y, hy.2⟩)).symm
  let M := of fun i j => (π i (T (x j)) : ℚ_[p])
  have hM : (V.ρ (X.proj e)).val * A = A * M := Matrix.ext fun i j => congrFun
    ((V.cls_conj ⟨e, trivial⟩ _).symm.trans ((congrArg V.cls (hT (x j)).symm).trans (hA _))) i
  have similitude : M * J _ _ * Mᵀ = (z : ℚ_[p]) • (1 * J (Fin g) ℚ_[p] * 1ᵀ) := by
    ext i j
    rw [← one, Matrix.smul_apply, mul_J_mul_transpose_apply, mul_J_mul_transpose_apply, smul_neg,
      neg_inj]
    simpa [M, x, AbsoluteGrothendieck.SecondMomentModules.om, PadicInt.coe_sum] using
      congrArg ((↑) : ℤ_[p] → ℚ_[p]) (hz _ _ (hπ i) (hπ j))
  have h := congrArg det similitude
  simp only [det_mul, det_transpose, det_smul, det_one, one_mul, mul_one] at h
  rw [mul_right_comm, ← sq, ← det_conj_of_mul_eq_one (N := M) hAB hBA, ← hM, Matrix.mul_assoc, hAB,
    mul_one, Fintype.card_congr (indexEquivOfInv hBA hAB), Fintype.card_fin] at h
  exact (isUnit_det_J _ _).mul_right_cancel h

open AbsoluteGrothendieck.NodalCurveGraphOfGroups in
theorem padicPart_cyclotomic (s : GaloisGroup ℚ_[ℓ]) : (padicComponent p (chA ℓ s) : ℚ_[p]) = cyclotomic p s := by
  refine congrArg Subtype.val (PadicInt.ext_of_toZModPow.1 fun i => ?_)
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicAlgClosure ℓ (primePowPNat p i)
  have h := modEq_of_isPrimitiveRoot_pow_eq hζ ((profiniteCyclotomicChar_spec s _ ζ hζ.pow_eq_one).symm.trans
    (cyclotomicCharacter.spec p (n := i) s.toRingEquiv ζ hζ.pow_eq_one))
  rw [toZModPow_padicComponent, ← ex_cast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 h).trans (ZMod.natCast_zmod_val _)

open Reduction.Decomposition in
theorem exists_frobenius (X : Extension K) (hι : Induces ι v) :
    ∃ z : localGroup X ι, IsFrobenius v (X.proj z.1.1) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := .trans ℚ K _
  have lies : (prime ι).LiesOver v.asIdeal := ⟨Ideal.ext fun x =>
    (hι.mem_iff x).trans (mem_prime (θ := ι) (x := algebraMap _ _ x)).symm⟩
  obtain ⟨σ, hσ⟩ := Galois.exists_frobenius_of_liesOver v (prime ι)
  have keeps : prime ι = prime (ι.comp (σ : AlgebraicClosure K →+* AlgebraicClosure K)) := by
    ext x
    rw [← isPrime_prime.pow_mem_iff_mem _ (NumberField.HeightOneSpectrum.one_lt_absNorm v).le,
      ← (prime ι).add_mem_iff_right (hσ x), sub_add_cancel]
    rw [mem_prime, mem_prime]
    exact iff_of_eq (congrArg (‖ι ·‖ < 1) rfl)
  have rational (θ : AlgebraicClosure K →+* PadicAlgCl ℓ) (x : ℚ) :
      θ (algebraMap ℚ _ x) = algebraMap ℚ_[ℓ] _ (algebraMap ℚ _ x) := by
    simp only [eq_ratCast, map_ratCast]
  have dense : DenseRange (algebraMap ℚ ℚ_[ℓ]) := Padic.denseRange_ratCast ℓ
  obtain ⟨s, hs⟩ := exists_algEquiv dense (rational _) (rational _) (norm_lt_one_of_prime_eq keeps)
  obtain ⟨e, rfl⟩ := X.surjective σ
  exact ⟨⟨(e, s), fun y => (hs y).symm⟩, _, isPrime_prime, lies, hσ⟩

theorem hasWeilWeight_of_nodal (hg : 2 ≤ g) (hX : X.HasType g 0) (hι : Induces ι v) (hℓ : ℓ ≠ 2)
    (h : IsNodalAt X ι g) (odd : p ≠ 2) (hp : (p : 𝓞 K) ∉ v.asIdeal) (V : X.topLevel.Layer p) :
    HasWeilWeight (determinant V.ρ) V.N := by
  obtain ⟨k, G, hG⟩ := h
  obtain ⟨α, β, hB⟩ := localBasics.surface K X ℓ ι g hg hX
  have := (localKerEquiv X ι).symm.toHomeomorph.compactSpace
  obtain ⟨-, -, acts, isOpen, -⟩ :=
    AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.nodal_stabiliser_properties_holds ℓ hℓ _ _ _ g 0 α β _ k G (AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.surfaceExtension_no_cusps_of_closed hB) (AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.nodal_of_leglessNodalConclusion hG)
  obtain ⟨hk, stable, -, -, presents, -⟩ := hG
  obtain ⟨-, -, -, -, surface⟩ := hB
  obtain ⟨z, hz⟩ := exists_frobenius X hι
  have := Subgroup.quotient_finite_of_isOpen _ isOpen
  obtain ⟨n, hn, -, fixes⟩ :=
    (AbsoluteGrothendieck.MarkedGraphOfGroups.E1 G).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite z
  obtain ⟨u, I, -, hI, hu, -⟩ := acts (z ^ n)
  have h := determinant_sq (Extension.IsClosedSurface.cuspGroups ⟨g, hg, hX⟩) V (localKerEquiv X ι)
    (DeRham.Duality.surfSys p hg (a := α) (b := β) (c := AbsoluteGrothendieck.NodalSurfaceGroup.nl _)
      (by simp only [IsSurfacePresentation, funext_iff]; exact surface))
    (T := MulAut.conjNormal (z ^ n)) (e := (z ^ n).1.1) (fun _ => rfl)
    (multiplier_eq_exponent odd hg surface hk stable presents (AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain.as_cont ℓ _ _) hI)
  rw [show u.val = chA ℓ (z ^ n).1.2 from hu fixes, padicPart_cyclotomic, cyclotomic_eq ι (z ^ n).2,
    show X.proj (z ^ n).1.1 = X.proj z.1.1 ^ n from map_pow X.proj _ n] at h
  exact hasWeilWeight_of_sq hp hz hn.ne' h

theorem hasWeilWeight_of_weightsAt (hX : X.IsClosedSurface) (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (hW : X.WeightsAt v) (odd : p ≠ 2) (hp : (p : 𝓞 K) ∉ v.asIdeal) (V : X.topLevel.Layer p) :
    HasWeilWeight (determinant V.ρ) V.N := by
  obtain ⟨ℓ, _, ι, hv, hι⟩ := localBasics.embedding K v
  have hℓ : ℓ ≠ 2 := fun h => h2 (by simpa [h] using hv)
  obtain ⟨weights, one⟩ := localOfWeights K X ℓ ι v hX hι hW
  have ⟨g, hg, type⟩ := hX
  obtain ⟨α, β, hB⟩ := localBasics.surface K X ℓ ι g hg type
  rcases AbsoluteGrothendieck.WeakMarkings.smoothXorGraphFromWeights_holds ℓ hℓ _ _ (localProj X ι) g α β hB weights one with h | h
  · obtain ⟨M⟩ := curveOfSmooth K X ℓ ι v g hg type hℓ hι h.1
    exact (curveDeterminants.weilWeight K _ v X hX.isHyperbolic.type M p _ odd hp).1 V
  · exact hasWeilWeight_of_nodal hg type hι hℓ h.1 odd hp V

end FrobeniusWeight

theorem weilWeightOfWeights : WeilWeightOfWeights := by
  intro K _ _ X hX v h2 hW
  obtain ⟨Y, X', -, ⟨F⟩, hX'⟩ := fillingsExist K X hX ⊤
  have := v.isMaximal
  obtain ⟨Q, _, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Y.L) v.asIdeal
  let w : Place Y.L := ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩
  rw [Ideal.mem_of_liesOver Q v.asIdeal, map_ofNat] at h2
  filter_upwards [eventually_cofinite_ne 2, eventually_places_over (eventually_cofinite_ne w)]
    with p odd hw hp
  obtain ⟨V⟩ := hX.nonempty_layer Y p
  exact ⟨Y, V, DualBasis.rank_ne_zero hX' (Filling.topLayer F V),
    FrobeniusWeight.hasWeilWeight_of_weightsAt (v := w) hX' h2
      ((fillingsInherit K X hX Y X' F).weights w ⟨v, hW, lies⟩) odd (fun h => hw hp.out w h rfl)
      (Filling.topLayer F V)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
