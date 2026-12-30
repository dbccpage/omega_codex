import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.Parts
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f2_21xa
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

section base
variable (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x)

def base : Bse D c where
  A := WeightDiamondIwasawaAlgebra D c
  s := l
  kind := Or.inl ⟨RingEquiv.refl _, fun x z h => (hl x z).1 h⟩

end base

theorem incl_levelwiseAlgebraMap₃ (b : Bse D c) (s : bS D c) : b.incl (levelwiseAlgebraMap D c s) = algebraMap b.A b.T (b.s s) :=
  ((Algebra.TensorProduct.includeRight : bT D c →ₐ[bS D c] b.T).commutes s).trans
    (IsScalarTower.algebraMap_apply (bS D c) b.A b.T s)

theorem incl_surj (b : Bse D c) (hs : Function.Surjective b.s) : Function.Surjective b.incl := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a t =>
    obtain ⟨s, rfl⟩ := hs a
    refine ⟨levelwiseAlgebraMap D c s * t, ?_⟩
    rw [map_mul, incl_levelwiseAlgebraMap₃]
    show (b.s s ⊗ₜ[bS D c] (1 : bT D c)) * ((1 : b.A) ⊗ₜ[bS D c] t) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩

theorem lift_base (b : Bse D c) {R : Type} [CommRing R] (σ : b.A →+* R) (φ : bT D c →+* R)
    (h : ∀ s, φ (levelwiseAlgebraMap D c s) = σ (b.s s)) :
    ∃ Φ : b.T →+* R, (∀ a, Φ (algebraMap b.A b.T a) = σ a) ∧ ∀ t, Φ (b.incl t) = φ t := by
  let _ : Algebra (bS D c) R := (σ.comp b.s).toAlgebra
  let g1 : b.A →ₐ[bS D c] R := { σ with commutes' := fun _ => rfl }
  let g2 : bT D c →ₐ[bS D c] R := { φ with commutes' := fun s => h s }
  refine ⟨(Algebra.TensorProduct.productMap g1 g2).toRingHom, fun a => ?_, fun t => ?_⟩
  · exact Algebra.TensorProduct.productMap_left_apply g1 g2 a
  · exact Algebra.TensorProduct.productMap_right_apply g1 g2 t

section cmp
variable (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x) (hls : Function.Surjective l)
  {C : Cx D c H} {J : Ideal (bT D c)}

def cmpOf (Zc : (base l hl).GoodFamilyComponent C J) : Cmp D c where
  A := Zc.Z
  alg := Zc.alg
  π := Zc.π.comp (base l hl).incl
  surj := Zc.surj.comp (incl_surj (base l hl) hls)
  compat s x h := by
    show Zc.π ((base l hl).incl (levelwiseAlgebraMap D c s)) = _
    rw [incl_levelwiseAlgebraMap₃, Zc.hπ]
    exact congrArg (algebraMap (base l hl).A Zc.Z) ((hl s x).1 h)

end cmp

section pts

theorem evF_unique {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsForm n χ φ)
    {f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (h : EvF n χ φ f) (h' : EvF n χ φ f') : f = f' := by
  have hS : f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = f'.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) :=
    ArtinGaloisProofs.ComplexRankBound.characterEvaluation_unique₂ χ h.1 h'.1
  have hX : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) =
      f' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) := by
    intro w j
    obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hF.2.2.2.1 w.1 w.2
    have hsat : HasSatakeParameters₂ w.1 φ a := ⟨ψ, hψ, hne, ha⟩
    have e : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j))) = T D c n w (j.val + 1) := by
      unfold T
      rw [dif_pos ⟨Nat.succ_pos _, j.isLt⟩]
      rfl
    rw [e, h.2 w (j.val + 1) a (Nat.succ_pos _) j.isLt hsat, h'.2 w (j.val + 1) a (Nat.succ_pos _) j.isLt hsat]
  have hrel : ∀ w : PlaceOutsideLevel D n, AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
    intro w
    have := (Ideal.Quotient.eq (I := heckeRelationIdeal D c n)).2 (Ideal.subset_span ⟨w, rfl⟩)
    rw [map_mul, map_one] at this
    exact this
  refine Ideal.Quotient.ringHom_ext (I := heckeRelationIdeal D c n) (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
  · exact RingHom.congr_fun hS r
  · rcases i with ⟨w, j⟩ | w
    · exact hX w j
    · have h1 := congrArg f (hrel w)
      have h2 := congrArg f' (hrel w)
      rw [map_mul, map_one] at h1 h2
      rw [hX w (lastIndex₂ D)] at h1
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)

theorem isOldFormLimitPoint_unique {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y y' : bT D c →+* Ql B.p}
    (h : IsOldFormLimitPoint χ y φ) (h' : IsOldFormLimitPoint χ y' φ) : y = y' := by
  obtain ⟨-, f, hf, hl⟩ := h
  obtain ⟨-, f', hf', hl'⟩ := h'
  ext t
  have he : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n = f' n := by
    filter_upwards [hf, hf'] with n hn hn' using evF_unique hn.1 hn.2 hn'.2
  exact tendsto_nhds_unique (hl t) ((hl' t).congr' (by filter_upwards [he] with n hn; rw [hn]))

theorem isOldFormLimitPoint_mem {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p} (h : IsOldFormLimitPoint χ y φ)
    (hO : ∀ n (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), EvF n χ φ f → ∀ t, f t ∈ Oof B c.Ep) (t : bT D c) :
    y t ∈ Oof B c.Ep := by
  obtain ⟨-, f, hf, hl⟩ := h
  have := c.fin
  have hc : IsClosed (Oof B c.Ep : Set (Ql B.p)) := (ArtinGaloisProofs.F8R_O.compact_Oof c.Ep).isClosed
  exact hc.mem_of_tendsto (hl t) (by filter_upwards [hf] with n hn using hO n (f n) hn.2 (t n))

end pts

end ArtinGaloisProofs.f2_21xa
