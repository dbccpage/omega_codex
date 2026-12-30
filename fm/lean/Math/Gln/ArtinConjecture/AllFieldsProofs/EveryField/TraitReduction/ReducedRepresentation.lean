import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TraitReduction.Point
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TraitReduction.Reduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraitOperators
open ArtinAllFields.EF.BlockStep₂ IsLocalRing Matrix

variable {p : ℕ} [Fact p.Prime] {Λ k 𝔅 ι : Type} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Ring 𝔅] [Algebra k 𝔅] {h : ℕ}

theorem wordEval_comp_hom {A C 𝔄 𝔄' : Type} [Zero A] [Semiring 𝔄] [SMul C 𝔄] [Semiring 𝔄'] {C' : Type} [SMul C' 𝔄'] (Φ : 𝔄 →+* 𝔄')
    (a : A → C) (σ : C → C') (hs : ∀ c x, Φ (c • x) = σ c • Φ x) (V : ι → 𝔄) (Q : List ι →₀ A) :
    evalWords (σ ∘ a) (Φ ∘ V) Q = Φ (evalWords a V Q) := by
  unfold evalWords
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [hs, map_list_prod, List.map_map]; rfl

theorem exists_rep (𝔭 : Ideal Λ) [𝔭.IsPrime] [CharZero (FractionRing (Λ ⧸ 𝔭))] (f : Λ →+* k) (ch : (p : k) = 0)
    (M : ι → Matrix (Fin h) (Fin h) (FractionRing (Λ ⧸ 𝔭))) (v : ι → 𝔅)
    (rt : ∀ Q : List ι →₀ Λ, evalWords ((algebraMap (Λ ⧸ 𝔭) (FractionRing (Λ ⧸ 𝔭))).comp (Ideal.Quotient.mk 𝔭)) M Q = 0 → evalWords f v Q = 0)
    (z : List ι →₀ k) (hz : ¬ IsNilpotent (evalWords id v z)) (c : Λ) (hc : c ∉ 𝔭)
    (hden : ∀ (w : List ι) i j, ∃ a : Λ, (algebraMap (Λ ⧸ 𝔭) (FractionRing (Λ ⧸ 𝔭))).comp (Ideal.Quotient.mk 𝔭) a =
      (algebraMap (Λ ⧸ 𝔭) (FractionRing (Λ ⧸ 𝔭))).comp (Ideal.Quotient.mk 𝔭) c * (w.map M).prod i j) :
    ∃ (𝔒 : Type) (_ : CommRing 𝔒) (_ : IsDomain 𝔒) (_ : IsDiscreteValuationRing 𝔒) (_ : ArtinSoluble.CA.IsCNL 𝔒)
      (g : Λ →+* 𝔒) (j : k →+* ResidueField 𝔒) (ι𝔒 : FractionRing (Λ ⧸ 𝔭) →+* FractionRing 𝔒) (h' : ℕ)
      (v' : ι → Matrix (Fin h') (Fin h') (ResidueField 𝔒)),
      RingHom.ker g = 𝔭 ∧ (∀ a, residue 𝔒 (g a) = j (f a)) ∧
      ι𝔒.comp ((algebraMap (Λ ⧸ 𝔭) (FractionRing (Λ ⧸ 𝔭))).comp (Ideal.Quotient.mk 𝔭)) = (algebraMap 𝔒 (FractionRing 𝔒)).comp g ∧
      (∀ Q : List ι →₀ 𝔒, evalWords (algebraMap 𝔒 (FractionRing 𝔒)) (fun ν => (M ν).map ι𝔒) Q = 0 → evalWords (residue 𝔒) v' Q = 0) ∧
      ¬ IsNilpotent (evalWords j v' z) := by
  classical
  set x₀ := (algebraMap (Λ ⧸ 𝔭) (FractionRing (Λ ⧸ 𝔭))).comp (Ideal.Quotient.mk 𝔭) with hx₀
  have hkx : ∀ a, x₀ a = 0 ↔ a ∈ 𝔭 := fun a => by
    rw [hx₀, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hkerx : RingHom.ker x₀ = 𝔭 := Ideal.ext fun a => (RingHom.mem_ker).trans (hkx a)
  choose Ñ hÑ using hden
  have hÑ' : ∀ w, (Matrix.of (Ñ w)).map x₀ = x₀ c • (w.map M).prod := fun w => Matrix.ext fun i j => by
    simp [hÑ w i j]
  obtain ⟨𝔒, i1, i2, i3, i4, g, j, s, l, hker, hres, hs, hl, u, hu0, hu⟩ :=
    exists_point (p := p) x₀ f ch M v rt z hz c (fun w => Matrix.of (Ñ w)) hÑ'
  set α := algebraMap 𝔒 (FractionRing 𝔒) with hα
  have hgq : ∀ a ∈ 𝔭, (α.comp g) a = 0 := fun a ha => by
    have : g a = 0 := by rw [← RingHom.mem_ker, hker, hkerx]; exact ha
    simp [this]
  let gq : Λ ⧸ 𝔭 →+* FractionRing 𝔒 := Ideal.Quotient.lift 𝔭 (α.comp g) hgq
  have hgqi : Function.Injective gq := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply] at ha
    have : g a = 0 := IsFractionRing.injective 𝔒 _ (ha.trans (map_zero _).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hkerx, ← hker]; exact this
  let ι𝔒 : FractionRing (Λ ⧸ 𝔭) →+* FractionRing 𝔒 := IsFractionRing.lift hgqi
  have hι : ι𝔒.comp x₀ = α.comp g := RingHom.ext fun a => by
    rw [RingHom.comp_apply, hx₀, RingHom.comp_apply, IsFractionRing.lift_algebraMap, Ideal.Quotient.lift_mk]
  have hgc : α (g c) ≠ 0 := fun h0 => hc (by
    have : g c = 0 := IsFractionRing.injective 𝔒 _ (h0.trans (map_zero _).symm)
    rw [← hkerx, ← hker]; exact this)
  let gen0 : ι → Matrix (Fin h) (Fin h) (FractionRing 𝔒) := fun ν => (M ν).map ι𝔒
  let 𝔄 := Algebra.adjoin 𝔒 (Set.range gen0)
  have hword : ∀ w : List ι, (w.map gen0).prod = ((w.map M).prod).map ι𝔒 := fun w => by
    rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_map]; rfl
  have hent : ∀ (w : List ι) i j, ((w.map M).prod).map ι𝔒 i j = α (g (Ñ w i j)) * (α (g c))⁻¹ := fun w i j => by
    have e := congrArg ι𝔒 (hÑ w i j)
    rw [map_mul, ← RingHom.comp_apply ι𝔒 x₀, ← RingHom.comp_apply ι𝔒 x₀, hι] at e
    simp only [RingHom.comp_apply] at e
    rw [Matrix.map_apply, e, mul_comm (α (g c)), mul_assoc, mul_inv_cancel₀ hgc, mul_one]
  let S : Submodule 𝔒 (Matrix (Fin h) (Fin h) (FractionRing 𝔒)) :=
    Submodule.span 𝔒 (Set.range fun ij : Fin h × Fin h => (α (g c))⁻¹ • Matrix.single ij.1 ij.2 (1 : FractionRing 𝔒))
  have hwS : ∀ w : List ι, (w.map gen0).prod ∈ S := fun w => by
    rw [hword, Matrix.matrix_eq_sum_single (((w.map M).prod).map ι𝔒)]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have e : Matrix.single i j ((((w.map M).prod).map ι𝔒) i j) =
        g (Ñ w i j) • ((α (g c))⁻¹ • Matrix.single (i, j).1 (i, j).2 (1 : FractionRing 𝔒)) := by
      rw [hent, ← algebraMap_smul (FractionRing 𝔒) (g (Ñ w i j)), smul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hcl : ∀ A ∈ Submonoid.closure (Set.range gen0), ∃ w : List ι, (w.map gen0).prod = A := fun A hA => by
    induction hA using Submonoid.closure_induction with
    | mem x hx => obtain ⟨ν, rfl⟩ := hx; exact ⟨[ν], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w1, rfl⟩ := hx; obtain ⟨w2, rfl⟩ := hy; exact ⟨w1 ++ w2, by simp [List.prod_append]⟩
  have hle : Subalgebra.toSubmodule 𝔄 ≤ S := by
    rw [Algebra.adjoin_eq_span]
    refine Submodule.span_le.2 fun A hA => ?_
    obtain ⟨w, rfl⟩ := hcl A hA
    exact hwS w
  have : IsNoetherian 𝔒 S := isNoetherian_of_fg_of_noetherian S (Submodule.fg_span (Set.finite_range _))
  have hfin : Module.Finite 𝔒 (Subalgebra.toSubmodule 𝔄) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have : Module.Finite 𝔒 𝔄 := hfin
  have : NoZeroSMulDivisors 𝔒 𝔄 := ⟨fun {c a} hca => by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    right
    have h1 : α c • (a : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) = 0 := by
      rw [algebraMap_smul]; exact congrArg Subtype.val hca
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd (IsFractionRing.injective 𝔒 _ (h2.trans (map_zero _).symm)) hc0
    · exact Subtype.ext h2⟩
  have : Module.IsTorsionFree 𝔒 𝔄 := inferInstance
  have : Module.Free 𝔒 𝔄 := Module.free_of_finite_type_torsion_free'
  let b := (Module.Free.chooseBasis 𝔒 𝔄).reindex (Fintype.equivFin _)
  let Φ : 𝔄 →+* Matrix (Fin _) (Fin _) (ResidueField 𝔒) := (residue 𝔒).mapMatrix.comp
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul 𝔒 𝔄)).toRingHom
  have hΦ : ∀ (t : 𝔄), Φ t = (LinearMap.toMatrixAlgEquiv b (Algebra.lmul 𝔒 𝔄 t)).map (residue 𝔒) := fun _ => rfl
  have hΦs : ∀ (c : 𝔒) (t : 𝔄), Φ (c • t) = residue 𝔒 c • Φ t := fun c t => by
    rw [hΦ, hΦ, map_smul, map_smul]; ext a b; simp
  let gen : ι → 𝔄 := fun ν => ⟨gen0 ν, Algebra.subset_adjoin ⟨ν, rfl⟩⟩
  have hval : ∀ (Q : List ι →₀ 𝔒), ((evalWords id gen Q : 𝔄) : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) = evalWords α gen0 Q := fun Q => by
    show 𝔄.val (evalWords id gen Q) = _
    unfold evalWords
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun w _ => ?_
    rw [map_smul, map_list_prod, List.map_map, algebraMap_smul]; rfl
  have hvalw : ∀ w : List ι, (((w.map gen).prod : 𝔄) : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) = ((w.map M).prod).map ι𝔒 :=
    fun w => by
      show 𝔄.val _ = _
      rw [map_list_prod, List.map_map, ← hword]; rfl
  refine ⟨𝔒, i1, i2, i3, i4, g, j, ι𝔒, _, fun ν => Φ (gen ν), by rw [hker, hkerx], hres, hι, ?_, ?_⟩
  · intro Q hQ
    have h1 : evalWords id gen Q = 0 := Subtype.ext (by rw [hval]; exact hQ)
    have := wordEval_comp_hom Φ id (residue 𝔒) hΦs gen Q
    rw [h1, map_zero] at this
    exact this
  · let ζ𝔄 : 𝔄 := ∑ w ∈ z.support, s w • (w.map gen).prod
    have hΦζ : Φ ζ𝔄 = evalWords j (fun ν => Φ (gen ν)) z := by
      rw [map_sum]
      unfold evalWords Finsupp.sum
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hΦs, hs w hw, map_list_prod, List.map_map]; rfl
    rw [← hΦζ, hΦ]
    refine not_isNilpotent_reduce 𝔄 b ζ𝔄 l hl u hu0 ?_
    have hζval : (ζ𝔄 : Matrix (Fin h) (Fin h) (FractionRing 𝔒)) = ∑ w ∈ z.support, s w • ((w.map M).prod).map ι𝔒 := by
      show 𝔄.val _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul]; exact congrArg _ (hvalw w)
    have hN : ∀ w, (Matrix.of (Ñ w)).map (α.comp g) = α (g c) • ((w.map M).prod).map ι𝔒 := fun w =>
      Matrix.ext fun a b' => by
        rw [Matrix.smul_apply, hent, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, RingHom.comp_apply,
          mul_comm (α (g (Ñ w a b'))), ← mul_assoc, mul_inv_cancel₀ hgc, one_mul]
    simp only [hN, smul_comm (s _) (α (g c)), ← Finset.smul_sum, Matrix.smul_mulVec, ← hζval, map_mul, mul_smul] at hu
    exact smul_right_injective _ hgc hu

end ArtinAllFieldsProofs.TraitOperators
