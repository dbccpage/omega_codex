import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.FrobeniusDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.TensorProductLift
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigE
open SpecializationOpenStabilizer RigD FrobeniusDegreeDensity FrobeniusElementExistence₄
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} {A B D : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
  [CommRing D] [IsDomain D] [Algebra ka D] {fA : A →ₐ[ka] D} {fB : B →ₐ[ka] D} {eA : FractionFieldClosure A →+* FractionFieldClosure D} {eB : FractionFieldClosure B →+* FractionFieldClosure D}
theorem exists_absoluteIntegralClosure_extension (hb : Base ka kb l) (x : A →ₐ[ka] kb) : ∃ ph : Ab A →+* kb, ∀ u, ph (algebraMap A _ u) = x u := by
  have := hb.2.1.isAlgClosed
  obtain ⟨ph, h⟩ := exists_extension_comp_eq_of_isIntegral (algebraMap A (Ab A)) (fun a b e => inj (congrArg Subtype.val e)) Algebra.IsIntegral.isIntegral x.toRingHom
  exact ⟨ph, DFunLike.congr_fun h⟩
theorem onto (hb : Base ka kb l) (h : IsTensorProductOfAlgHoms fA fB) (hA : ExtendsAlgHomToClosure fA eA) (hB : ExtendsAlgHomToClosure fB eB) [Algebra.FiniteType ka A] [Algebra.FiniteType ka B] (τ : FractionFieldGaloisGroup B) (hτ : Geo τ) :
    ∃ g : FractionFieldGaloisGroup D, (∀ u, g (eA u) = eA u) ∧ ∀ u, g (eB u) = eB (τ u) := by
  obtain ⟨a, -, H⟩ := lift hb h hA hB 1 one_ne_zero
  obtain ⟨_, -, x, -⟩ := ex_pt (A := A) hb one_ne_zero
  obtain ⟨ph, hph⟩ := exists_absoluteIntegralClosure_extension hb x
  obtain ⟨χ, ι, -, -, -, H⟩ := H x ph hph
  obtain ⟨g, a, b, -⟩ := H 1 τ (fun _ => rfl) hτ
  exact ⟨g, a, b⟩
theorem pt (hb : Base ka kb l) (h : IsTensorProductOfAlgHoms fA fB) (hA : ExtendsAlgHomToClosure fA eA) (hB : ExtendsAlgHomToClosure fB eB) [Algebra.FiniteType ka B] (d : D) (hd : d ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : A →ₐ[ka] kb, x a ≠ 0 → (∃ z : D →ₐ[ka] kb, z d ≠ 0 ∧ z.comp fA = x) ∧ ∀ i, Frb x 0 i →
      ∃ (z : D →ₐ[ka] kb) (g : FractionFieldGaloisGroup D), z d ≠ 0 ∧ Frb z 0 g ∧ (∀ u, g (eA u) = eA (i u)) ∧ ∀ u, g (eB u) = eB u := by
  obtain ⟨a, a0, H⟩ := lift hb h hA hB d hd
  have := hb.2.1.isAlgebraic
  refine ⟨a, a0, fun x hx => ?_⟩
  have key : ∀ i, Frb x 0 i → ∃ (z : D →ₐ[ka] kb) (g : FractionFieldGaloisGroup D), (z d ≠ 0 ∧ Frb z 0 g ∧ (∀ u, g (eA u) = eA (i u)) ∧ ∀ u, g (eB u) = eB u) ∧ z.comp fA = x := by
    rintro i ⟨ph, hph, hi⟩
    obtain ⟨χ, ι, c1, c2, c3, H⟩ := H x ph hph
    obtain ⟨g, g1, g2, g3⟩ := H i 1 (fun u => by simpa using hi u _ rfl) fun _ _ => rfl
    have i0 : ∀ c, ι (algebraMap ka kb c) = algebraMap B _ (algebraMap ka B c) := fun c => by
      rw [← x.commutes, ← hph, ← c1, hA.t_alg, fA.commutes, ← fB.commutes, ← hB.t_alg, c2]; rfl
    have i1 : ∀ c, ι c ∈ Ab B := fun c => IsIntegral.map_of_comp_eq (algebraMap ka B) ι (RingHom.ext fun c => (i0 c).symm) (Algebra.IsIntegral.isIntegral c)
    have i2 : ∀ u, χ (algebraMap D _ u) ∈ Ab B := h.ind ((Ab B).toSubring.comap (χ.comp (algebraMap D _)))
      (fun u => by change χ (algebraMap D _ _) ∈ Ab B; rw [← hA.t_alg, c1]; exact i1 _) fun u => by change χ (algebraMap D _ _) ∈ Ab B; rw [← hB.t_alg, c2]; exact Subtype.property _
    have i3 : ∀ u, χ u ∈ Ab B := fun u => isIntegral_trans (A := Ab B) _
      (IsIntegral.map_of_comp_eq ((χ.comp (algebraMap D _)).codRestrict (Ab B) i2) χ rfl (Algebra.IsIntegral.isIntegral u))
    obtain ⟨b, b0, w, hw⟩ := exists_ne_zero_dvd_map_of_isIntegral (algebraMap B (Ab B)) Algebra.IsIntegral.isIntegral ⟨_, i2 d⟩ fun e => c3 hx (congrArg Subtype.val e)
    obtain ⟨_, -, y, hy, -⟩ := ex_pt hb b0
    obtain ⟨ph', hph'⟩ := exists_absoluteIntegralClosure_extension hb y
    let κ : kb →ₐ[ka] kb := ⟨ph'.comp (ι.codRestrict (Ab B) i1), fun c => by
      rw [← y.commutes c, ← hph', hph' , y.commutes]
      exact (congrArg ph' (Subtype.ext (i0 c))).trans ((hph' _).trans (y.commutes c))⟩
    let κ' := AlgEquiv.ofBijective κ (Algebra.IsAlgebraic.algHom_bijective κ)
    let ψ : Ab D →+* kb := κ'.symm.toRingEquiv.toRingHom.comp (ph'.comp (χ.codRestrict (Ab B) i3))
    have p1 : ∀ u, ψ (algebraMap D _ (fA u)) = x u := fun u => κ'.symm_apply_eq.2 (congrArg ph' (Subtype.ext (by
      change χ _ = ι _; rw [← hA.t_alg, c1, hph])))
    refine ⟨⟨ψ.comp (algebraMap D _), fun c => by rw [← fA.commutes, ← x.commutes]; exact p1 _⟩, g, ⟨fun e => hy ?_, ⟨ψ, fun _ => rfl, fun u v e => ?_⟩, g1, g2⟩, AlgHom.ext p1⟩
    · have : ph' ⟨_, i2 d⟩ = 0 := (map_eq_zero κ'.symm).1 e
      rw [← hph', hw, map_mul, this, zero_mul]
    · rw [pow_zero, pow_one, show v = ab g u from Subtype.ext e.symm]
      exact congrArg (fun t => κ'.symm (ph' t)) (Subtype.ext (g3 u))
  obtain ⟨ph, hph⟩ := exists_absoluteIntegralClosure_extension hb x
  obtain ⟨z, g, a, b⟩ := key 1 ⟨ph, hph, fun u v e => by rw [pow_zero, pow_one, show v = u from Subtype.ext e.symm]⟩
  exact ⟨⟨z, a.1, b⟩, fun i hi => let ⟨z, g, a, _⟩ := key i hi; ⟨z, g, a⟩⟩

open IntermediateField in
theorem drinfeld_mem_of_fixes_both_factors [Finite ka] (h : IsTensorProductOfAlgHoms fA fB) (hA : ExtendsAlgHomToClosure fA eA) (hB : ExtendsAlgHomToClosure fB eB) (h1 : Algebra.trdeg ka A = 1) (b : ℕ) (hb : 1 ≤ b) (Φ : RingAut (FractionFieldClosure D))
    (ΦA : ∀ x, Φ (algebraMap D _ (fA x)) = algebraMap D _ (fA x) ^ Nat.card ka ^ b) (ΦB : ∀ y, Φ (eB y) = eB y)
    (U : Subgroup (FractionFieldGaloisGroup D)) (hU : (U : Set (FractionFieldGaloisGroup D)) ∈ nhds 1) (st : ∀ g ∈ U, ∃ g' ∈ U, ∀ x, g' (Φ x) = Φ (g x)) [Algebra.FiniteType ka A]
    (m : FractionFieldGaloisGroup D) (mA : ∀ x, m (eA x) = eA x) (mB : ∀ x, m (eB x) = eB x) : m ∈ U := by
  obtain ⟨p, _⟩ := CharP.exists ka
  have : Fact p.Prime := ⟨CharP.char_is_prime ka p⟩
  have : CharP (FractionFieldClosure D) p := charP_of_injective_algebraMap (algebraMap ka _).injective p
  have := Fintype.ofFinite ka
  obtain ⟨f, -, hf⟩ := FiniteField.card ka p
  rw [Nat.card_eq_fintype_card, hf, ← pow_mul] at ΦA
  obtain ⟨n, ν, ν1, ν2⟩ := exists_integral_inj_algHom_of_fg ka A
  obtain rfl : n = 1 := by
    let := ν.toRingHom.toAlgebra
    have : IsScalarTower ka (MvPolynomial (Fin n) ka) A := .of_algebraMap_eq fun c => (ν.commutes c).symm
    have : Algebra.IsIntegral (MvPolynomial (Fin n) ka) A := ⟨ν2⟩
    have : FaithfulSMul (MvPolynomial (Fin n) ka) A := (faithfulSMul_iff_algebraMap_injective _ _).2 ν1
    have := trdeg_add_eq ka (MvPolynomial (Fin n) ka) (A := A)
    rw [h1, trdeg_eq_zero (R := MvPolynomial (Fin n) ka)] at this
    simpa using this
  let := eB.toAlgebra
  have := isAlgebraic_fractionField_closure (A := B)
  set t := algebraMap D (FractionFieldClosure D) (fA (ν (.X 0))) with ht
  have eBc : eB.comp (algebraMap B _) = (algebraMap D _).comp (fB : B →+* D) := RingHom.ext hB
  have tr : Transcendental (FractionFieldClosure B) t := AlgebraicIndependent.transcendental (x := fun i => algebraMap D (FractionFieldClosure D) (fA (ν (.X i)))) (ext_ind (R := B) eB _ (by
    have := inj.comp (h.symm.inj ν ν1)
    rwa [← RingHom.coe_comp, MvPolynomial.comp_eval₂Hom, ← eBc] at this)) 0
  have : Algebra.IsAlgebraic (FractionFieldClosure B)⟮t⟯ (FractionFieldClosure D) := ⟨fun y => by
    let T := algebraicClosure (FractionFieldClosure B)⟮t⟯ (FractionFieldClosure D)
    have h2 : ∀ u, algebraMap D (FractionFieldClosure D) u ∈ T := fun u => mem_algebraicClosure_iff'.2 (by
      let := (MvPolynomial.eval₂Hom (fB : B →+* D) fun i => fA (ν (.X i))).toAlgebra
      refine IsIntegral.map_of_comp_eq (MvPolynomial.eval₂Hom ((algebraMap (FractionFieldClosure B) _).comp (algebraMap B _)) fun _ => AdjoinSimple.gen _ t) (algebraMap D (FractionFieldClosure D)) ?_ (h.symm.int ν ν2 u)
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.algebraMap_toAlgebra]; exact hB c
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', RingHom.algebraMap_toAlgebra, Subsingleton.elim i 0]; rfl)
    obtain ⟨u, u0, hu⟩ := (isAlgebraic_fractionField_closure.1 y).exists_integral_multiple
    have h3 : u • y ∈ T := mem_algebraicClosure_iff'.2 (isIntegral_trans (A := T) _
      (IsIntegral.map_of_comp_eq ((algebraMap D (FractionFieldClosure D)).codRestrict T h2) (RingHom.id _) rfl hu))
    have := T.mul_mem (T.inv_mem (h2 u)) h3
    rw [Algebra.smul_def, inv_mul_cancel_left₀ ((map_ne_zero_iff _ inj).2 u0)] at this
    exact mem_algebraicClosure_iff.1 this⟩
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  obtain ⟨s, hs⟩ : E.FG := essFiniteType_iff.1 inferInstance
  obtain ⟨s', hs'⟩ := Algebra.FiniteType.out (R := ka) (A := A)
  let φ : RingAut (FractionFieldClosure D) := iterateFrobeniusEquiv (FractionFieldClosure D) p (f * b)
  obtain ⟨g, hg, e⟩ := RigC.desc p eA tr ⟨_, hA _⟩ (Φ⁻¹ * φ) (f * b) (Nat.mul_pos f.pos hb) (Φ.symm_apply_eq.2 (ΦA _).symm)
    (fun c => Φ.symm_apply_eq.2 (by rw [map_pow]; exact congrArg (· ^ _) (ΦB c).symm)) (U.map (MulSemiringAction.toRingAut _ _))
    (s ∪ (fun x => algebraMap D _ (fA x)) '' s') (s.finite_toSet.union (s'.finite_toSet.image _)) (fun g g1 g2 => by
      have g3 : ∀ u, g (algebraMap D _ (fB u)) = algebraMap D _ (fB u) := fun u => by rw [← hB]; exact g1 _
      obtain ⟨g', hg⟩ := GaloisGroupRestriction.mk g (h.ind ((g.toRingHom.comp (algebraMap D _)).eqLocus (algebraMap D _)) (fun u => by
        have hu : u ∈ Algebra.adjoin ka (s' : Set A) := hs' ▸ trivial
        induction hu using Algebra.adjoin_induction with
        | mem x h => exact g2 _ (Or.inr ⟨x, h, rfl⟩)
        | algebraMap c => rw [fA.commutes, ← fB.commutes]; exact g3 _
        | add x y _ _ a b => rw [map_add]; exact add_mem a b
        | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b) g3)
      refine ⟨g', hEU ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_), RingEquiv.ext hg⟩
      rw [← hs] at hx
      induction hx using adjoin_induction with
      | mem x h => exact (hg x).trans (g2 _ (Or.inl h))
      | algebraMap c => exact g'.commutes c
      | add x y _ _ a b => rw [map_add, a, b]
      | inv x _ a => rw [map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, a, b])
    (by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨g', hg', e⟩ := st g hg
      refine ⟨g', hg', RingEquiv.ext fun x => ?_⟩
      change g' x = φ.symm (Φ (g (Φ.symm (x ^ _))))
      rw [← e, RingEquiv.apply_symm_apply, map_pow, RingEquiv.eq_symm_apply]; rfl)
    (MulSemiringAction.toRingAut _ _ m) mB (by rintro _ ⟨x, rfl⟩; exact mA x)
  rwa [← show g = m from AlgEquiv.ext (RingEquiv.congr_fun e)]
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigE
