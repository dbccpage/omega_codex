import Mathlib
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Idempotent
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TraitReduction.Words
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraitOperators
open ArtinAllFields.EF.BlockStep₂ IsLocalRing Matrix

variable {p : ℕ} [Fact p.Prime] {Λ K₀ k 𝔅 ι : Type} [CommRing Λ] [IsNoetherianRing Λ] [Field K₀] [CharZero K₀] [Field k]
  [Ring 𝔅] [Algebra k 𝔅] {h : ℕ}

theorem exists_point (x₀ : Λ →+* K₀) (f : Λ →+* k) (ch : (p : k) = 0)
    (M : ι → Matrix (Fin h) (Fin h) K₀) (v : ι → 𝔅) (rt : ∀ Q : List ι →₀ Λ, evalWords x₀ M Q = 0 → evalWords f v Q = 0)
    (z : List ι →₀ k) (hz : ¬ IsNilpotent (evalWords id v z)) (c : Λ)
    (Ñ : List ι → Matrix (Fin h) (Fin h) Λ) (hÑ : ∀ w, (Ñ w).map x₀ = x₀ c • (w.map M).prod) :
    ∃ (𝔒 : Type) (_ : CommRing 𝔒) (_ : IsDomain 𝔒) (_ : IsDiscreteValuationRing 𝔒) (_ : ArtinSoluble.CA.IsCNL 𝔒)
      (g : Λ →+* 𝔒) (j : k →+* ResidueField 𝔒) (s : List ι → 𝔒) (l : 𝔒),
      RingHom.ker g = RingHom.ker x₀ ∧ (∀ a, residue 𝔒 (g a) = j (f a)) ∧ (∀ w ∈ z.support, residue 𝔒 (s w) = j (z w)) ∧
      IsUnit l ∧ ∃ u : Fin h → FractionRing 𝔒, u ≠ 0 ∧
        (∑ w ∈ z.support, s w • (Ñ w).map ((algebraMap 𝔒 (FractionRing 𝔒)).comp g)) *ᵥ u =
          algebraMap 𝔒 (FractionRing 𝔒) (g c * l) • u := by
  classical
  let σ := ↥z.support
  let B := MvPolynomial σ Λ
  let T := MonoidAlgebra B (FreeMonoid ι)
  let Yt : T := ∑ w : σ, MonoidAlgebra.single (FreeMonoid.ofList w.1) (MvPolynomial.X w)
  let LE : Polynomial B →+* T := Polynomial.eval₂RingHom' (algebraMap B T) Yt fun a => Algebra.commutes a Yt
  let φ : Polynomial B →+* Matrix (Fin h) (Fin h) (MvPolynomial σ K₀) := (phiHat x₀ M).comp LE
  let zs : σ → k := fun w => z w.1
  let ψ : Polynomial B →+* 𝔅 := (psiHat f zs v).comp LE
  have hker : ∀ P, φ P = 0 → ψ P = 0 := fun P hP => psiHat_eq_zero x₀ f zs M v rt _ hP
  let fB : B →+* k := MvPolynomial.eval₂Hom f zs
  let ζ : 𝔅 := evalWords id v z
  have hLEC : ∀ b, LE (Polynomial.C b) = MonoidAlgebra.single 1 b := fun b => by
    show Polynomial.eval₂ (algebraMap B T) Yt (Polynomial.C b) = _
    rw [Polynomial.eval₂_C]; exact MonoidAlgebra.ext_iff.mpr rfl
  have hLEX : LE Polynomial.X = Yt := by
    show Polynomial.eval₂ (algebraMap B T) Yt Polynomial.X = _
    rw [Polynomial.eval₂_X]
  have hφC : ∀ b, φ (Polynomial.C b) = algebraMap _ _ (MvPolynomial.map x₀ b) := fun b => by
    show phiHat x₀ M (LE (Polynomial.C b)) = _
    rw [hLEC, phiHat_single]
    simp only [FreeMonoid.toList_one, List.map_nil, List.prod_nil]
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  have hψC : ∀ b, ψ (Polynomial.C b) = algebraMap k 𝔅 (fB b) := fun b => by
    show psiHat f zs v (LE (Polynomial.C b)) = _
    rw [hLEC, psiHat_single]
    simp [fB, Algebra.algebraMap_eq_smul_one, FreeMonoid.toList_one]; rfl
  have hψX : ψ Polynomial.X = ζ := by
    show psiHat f zs v (LE Polynomial.X) = _
    rw [hLEX, map_sum]
    simp only [ζ, evalWords, Finsupp.sum]
    rw [← Finset.sum_coe_sort z.support]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [psiHat_single, MvPolynomial.eval₂_X]; rfl
  have hψ : ∀ P, ψ P = Polynomial.aeval ζ (P.map fB) := fun P => by
    have : ψ = ((Polynomial.aeval ζ).toRingHom).comp (Polynomial.mapRingHom fB) :=
      Polynomial.ringHom_ext (fun b => by simp [hψC]) (by simp [hψX])
    rw [this]; rfl
  let A' := Polynomial B ⧸ RingHom.ker φ
  let mk : Polynomial B →+* A' := Ideal.Quotient.mk _
  let Kζ := RingHom.ker (Polynomial.aeval ζ : Polynomial k →ₐ[k] 𝔅).toRingHom
  have hXn : ¬ IsNilpotent (Ideal.Quotient.mk Kζ (Polynomial.X : Polynomial k)) := by
    rintro ⟨n, hn⟩
    apply hz; refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at hn
    simpa using hn
  obtain ⟨J, hJ, hXJ⟩ : ∃ J : Ideal (Polynomial k ⧸ Kζ), J.IsPrime ∧ Ideal.Quotient.mk Kζ Polynomial.X ∉ J := by
    by_contra hcon
    exact hXn (nilpotent_iff_mem_prime.2 fun J hJ => by by_contra hn; exact hcon ⟨J, hJ, hn⟩)
  have := hJ
  let k'' := FractionRing ((Polynomial k ⧸ Kζ) ⧸ J)
  let π : Polynomial k →+* k'' := (algebraMap ((Polynomial k ⧸ Kζ) ⧸ J) k'').comp ((Ideal.Quotient.mk J).comp (Ideal.Quotient.mk Kζ))
  let f₀ : Polynomial B →+* k'' := π.comp (Polynomial.mapRingHom fB)
  have hf₀ : ∀ P ∈ RingHom.ker φ, f₀ P = 0 := fun P hP => by
    have h1 := hker P hP
    rw [hψ] at h1
    show algebraMap _ _ (Ideal.Quotient.mk J (Ideal.Quotient.mk Kζ (P.map fB))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (show P.map fB ∈ Kζ from h1), map_zero, map_zero]
  let f' : A' →+* k'' := Ideal.Quotient.lift _ f₀ hf₀
  let ιk : k →+* k'' := π.comp Polynomial.C
  let ιΛ : Λ →+* A' := mk.comp (Polynomial.C.comp MvPolynomial.C)
  have hf'Λ : ∀ r, f' (ιΛ r) = ιk (f r) := fun r => by
    show f₀ (Polynomial.C (MvPolynomial.C r)) = _
    simp [f₀, ιk, fB]
    exact congrArg (fun t => π (Polynomial.C t)) (MvPolynomial.eval₂_C _ _ _)
  have hf'X : ∀ w : σ, f' (mk (Polynomial.C (MvPolynomial.X w))) = ιk (z w.1) := fun w => by
    show f₀ _ = _
    simp [f₀, ιk, fB, zs]
    exact congrArg (fun t => π (Polynomial.C t)) (MvPolynomial.eval₂_X _ _ _)
  have hf'Y : f' (mk Polynomial.X) ≠ 0 := by
    show f₀ Polynomial.X ≠ 0
    simp only [f₀, π, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
    exact fun h0 => hXJ (Ideal.Quotient.eq_zero_iff_mem.1 ((IsFractionRing.injective _ k'') (h0.trans (map_zero _).symm)))
  have hφΛ : ∀ r, φ (Polynomial.C (MvPolynomial.C r)) = algebraMap _ _ (MvPolynomial.C (x₀ r)) := fun r => by
    rw [hφC, MvPolynomial.map_C]
  have hnzd : ∀ r, x₀ r ≠ 0 → ∀ a : A', a * ιΛ r = 0 → a = 0 := fun r hr a ha => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    change mk P * mk (Polynomial.C (MvPolynomial.C r)) = 0 at ha
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, map_mul, hφΛ] at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    have hu : IsUnit (algebraMap (MvPolynomial σ K₀) (Matrix (Fin h) (Fin h) (MvPolynomial σ K₀)) (MvPolynomial.C (x₀ r))) :=
      (IsUnit.map _ (IsUnit.map MvPolynomial.C (Ne.isUnit hr)))
    exact hu.mul_left_eq_zero.1 ha
  have : (RingHom.ker f').IsPrime := RingHom.ker_isPrime f'
  obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A')) (J := RingHom.ker f') bot_le
  have : 𝔭.IsPrime := h𝔭.1.1
  have hdis := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔭
  have hnot : ∀ r, x₀ r ≠ 0 → ιΛ r ∉ 𝔭 := fun r hr hm =>
    Set.disjoint_left.1 hdis hm (mem_nonZeroDivisors_iff_right.mpr (hnzd r hr))
  have hp0 : x₀ (p : Λ) ≠ 0 := by rw [map_natCast]; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpker : ιΛ (p : Λ) ∈ RingHom.ker f' := by rw [RingHom.mem_ker, hf'Λ, map_natCast f, ch, map_zero]
  have hlt : 𝔭 < RingHom.ker f' := lt_of_le_of_ne hle fun e => hnot _ hp0 (e ▸ hpker)
  have ch'' : (p : k'') = 0 := by rw [← map_natCast ιk, ch, map_zero]
  obtain ⟨𝔒, i1, i2, i3, i4, g', j', hker', hres', -⟩ := exists_trait (p := p) 𝔭 f' hlt ch'' (Q := Polynomial.X) Polynomial.monic_X
  have hsW : ∀ w (hw : w ∈ z.support), residue 𝔒 (g' (mk (Polynomial.C (MvPolynomial.X ⟨w, hw⟩)))) = j'.comp ιk (z w) :=
    fun w hw => by rw [hres', hf'X ⟨w, hw⟩]; rfl
  refine ⟨𝔒, i1, i2, i3, i4, g'.comp ιΛ, j'.comp ιk,
    fun w => if hw : w ∈ z.support then g' (mk (Polynomial.C (MvPolynomial.X ⟨w, hw⟩))) else 0, g' (mk Polynomial.X),
    ?_, fun a => by rw [RingHom.comp_apply, hres', hf'Λ]; rfl, fun w hw => by simp only [dif_pos hw]; exact hsW w hw, ?_, ?_⟩
  · ext r
    simp only [RingHom.mem_ker, RingHom.comp_apply]
    constructor
    · intro h0; by_contra hr; exact hnot r hr (hker' ▸ RingHom.mem_ker.2 h0)
    · intro h0
      have : ιΛ r = 0 := by
        show mk (Polynomial.C (MvPolynomial.C r)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, hφΛ, h0]; simp
      rw [this, map_zero]
  · refine (residue_ne_zero_iff_isUnit _).1 ?_
    rw [hres']
    exact fun h0 => hf'Y (j'.injective (h0.trans (map_zero _).symm))
  · let G : Polynomial B →+* 𝔒 := g'.comp mk
    let gB : B →+* 𝔒 := G.comp Polynomial.C
    let α := algebraMap 𝔒 (FractionRing 𝔒)
    let Zt : Matrix (Fin h) (Fin h) B := ∑ w : σ, (MvPolynomial.X w : B) • (Ñ w.1).map (MvPolynomial.C : Λ →+* B)
    have hZ1 : Zt.map (MvPolynomial.map x₀) = (MvPolynomial.C (x₀ c) : MvPolynomial σ K₀) • φ Polynomial.X := by
      show _ = _ • phiHat x₀ M (LE Polynomial.X)
      rw [hLEX, map_sum, Finset.smul_sum]
      refine Matrix.ext fun i j => ?_
      simp only [Zt]
      rw [Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      erw [phiHat_single]
      have e := congrFun (congrFun (hÑ w.1) i) j
      simp only [Matrix.map_apply, Matrix.smul_apply] at e
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, e,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, FreeMonoid.toList_ofList, MvPolynomial.C_mul]
      ring
    have hΨ : φ ((Zt.charpoly).comp (Polynomial.C (MvPolynomial.C c) * Polynomial.X)) = 0 := by
      rw [Polynomial.comp, Polynomial.hom_eval₂, map_mul, hφΛ, ← Algebra.smul_def, ← hZ1]
      have : φ.comp Polynomial.C = (algebraMap _ (Matrix (Fin h) (Fin h) (MvPolynomial σ K₀))).comp (MvPolynomial.map x₀) :=
        RingHom.ext hφC
      rw [this, ← Polynomial.eval₂_map, ← Polynomial.aeval_def, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    have hG : G ((Zt.charpoly).comp (Polynomial.C (MvPolynomial.C c) * Polynomial.X)) = 0 := by
      show g' (mk _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hΨ), map_zero]
    rw [Polynomial.comp, Polynomial.hom_eval₂, map_mul] at hG
    have hG2 : (Zt.map gB).charpoly.eval ((g'.comp ιΛ) c * g' (mk Polynomial.X)) = 0 := by
      rw [Matrix.charpoly_map, Polynomial.eval_map]; exact hG
    rw [Matrix.eval_charpoly] at hG2
    have hdet : ((Matrix.scalar (Fin h) ((g'.comp ιΛ) c * g' (mk Polynomial.X)) - Zt.map gB).map α).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hG2, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine ⟨u, hu0, ?_⟩
    have hsc : ∀ t : 𝔒, (Matrix.scalar (Fin h) t).map α *ᵥ u = α t • u := fun t => by
      funext x; simp [Matrix.scalar_apply, Matrix.diagonal_map, Matrix.mulVec_diagonal]
    have hZmap : (Zt.map gB).map α = ∑ w ∈ z.support,
        (fun w => if hw : w ∈ z.support then g' (mk (Polynomial.C (MvPolynomial.X ⟨w, hw⟩))) else 0) w •
          (Ñ w).map (α.comp (g'.comp ιΛ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Zt]
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply, map_sum, map_sum,
        ← Finset.sum_coe_sort z.support]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, dif_pos w.2, Algebra.smul_def, RingHom.comp_apply]
      rfl
    rw [← RingHom.mapMatrix_apply, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.sub_mulVec,
      sub_eq_zero, hsc, hZmap] at hu
    exact hu.symm

end ArtinAllFieldsProofs.TraitOperators
