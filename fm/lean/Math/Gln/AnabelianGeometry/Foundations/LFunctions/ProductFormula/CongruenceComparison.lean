import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Part04
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Part05
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CongruenceComparison
open HE HR KroneckerEigenvalues ProductFormulaPart04 ProductFormulaPart05 BrauerInductionTensorProduct EulerProducts₂ RankOneTwistsMain FunctionFieldLFunctionRoots
variable {l p d d' : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {S Rr : ValuationSubringSet K}
theorem bs {C : CoordinateChart K} [Fact C.p.Prime] (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) : IsFunctionFieldCharPrimeToEll l C.p ka K := by
  obtain ⟨hp, hc, _, hk, -⟩ := ok
  have := Fintype.ofFinite ka
  exact ⟨hp, hl, ‹_›, charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hc), hk⟩
theorem fx (hB : IsFunctionFieldCharPrimeToEll l p ka K) (x : P ka K) : IsFrobeniusOverPlace x (frX x) := by
  obtain ⟨hp, -, _, _, hK⟩ := hB
  exact isFrobeniusOverPlace_chosenFrobenius hp hK x
theorem dn {W : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} (hW : IsMultiplicativeOn₄ ⊤ W) (g) : (W g).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (hu hW trivial)).ne_zero
theorem finite_support_and_divisor_det_eq_prod (hB : IsFunctionFieldCharPrimeToEll l p ka K) {W : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} (hW : IsMultiplicativeOn₄ ⊤ W) (hI : ∀ g ∈ InertiaOff₂ S, W g = 1) {c : ClosureValuationSubring K → ℤ} (c0 : c ⊤ = 0) (E : B.HDiv ka K)
    (hc : ∀ (x : P ka K) s, below s = x.1 → c s = E x) (hE : ∀ x, E x ≠ 0 → x.1 ∉ S) :
    {o : PlaceOrbitQuotient (⊤ : Subgroup (GK K)) | c o.out ≠ 0}.Finite ∧ dv p ⊤ W c = E.prod fun x n => (W (frX x)⁻¹).det ^ n := by
  have ⟨hp, _, _, _, hK⟩ := hB
  have := Fintype.ofFinite ka
  obtain ⟨r, -, hr⟩ := FiniteField.card ka p
  obtain ⟨b, hb⟩ := p0 l p ka K hB r (Nat.card_eq_fintype_card.trans hr)
  refine ⟨(E.support.finite_toSet.image fun x => (b x).1).subset fun o ho => ?_, ?_⟩
  · obtain ⟨x, e⟩ := b.surjective ⟨o, fun e => ho (e ▸ c0)⟩
    obtain rfl : (b x).1 = o := congrArg Subtype.val e
    exact ⟨x, Finsupp.mem_support_iff.2 (hc x _ (hb x).1 ▸ ho), rfl⟩
  rw [dv, fpr (q := fun o : PlaceOrbitQuotient ⊤ => o.out = ⊤) b _ fun o ho => by simp [ho, c0, hW.1], Finsupp.prod, ← finprod_eq_prod_of_mulSupport_subset _ fun x hx => by
    simpa using fun e => hx (by simp [e])]
  refine finprod_congr fun x => ?_
  obtain ⟨a1, a2⟩ := hb x
  rw [hc x _ a1]
  by_cases e : E x = 0
  · simp [e, hW.1]
  obtain ⟨-, a2, a3⟩ := a2 _ a1
  obtain ⟨φ, hφ⟩ := DivisorPushforward₃.hom hW
  rw [Matrix.det_eq_prod_roots_charpoly (W _⁻¹), auxCountIdentity hB hW (fun s hs i hi => hI i ⟨s, ⟨nt (hs ▸ x.2.2), hs ▸ hE x e⟩, hi⟩) (fx hB x)
    ⟨_, a1, (a3 _).2 (a2 ▸ (lo (H := ⊤) hB isOpen_univ (b x).2).2)⟩, ← Matrix.det_eq_prod_roots_charpoly]
  refine (hφ (⟨fr p ⊤ (b x).1.out, trivial⟩ ^ (-E x))).symm.trans ?_
  rw [← hφ ⟨_, trivial⟩, ← Units.val_zpow_eq_zpow_val, ← map_zpow, zpow_neg, ← inv_zpow]; rfl
theorem sa (T : Finset (P ka K)) (a : P ka K → ℤ) (x) : (∑ v ∈ T, Finsupp.single v (a v)) x = if x ∈ T then a x else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem divisorCondition (hB : IsFunctionFieldCharPrimeToEll l p ka K) {W : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} (hW : IsMultiplicativeOn₄ ⊤ W) (hI : ∀ g ∈ InertiaOff₂ S, W g = 1) {D' : ClosureValuationSubring K → ℤ} {D : B.HDiv ka K} (h : IsInvariantDivisorOff ⊤ S D')
    (hc : ∀ (x : P ka K) s, below s = x.1 → D' s = D x) {T : Finset (P ka K)} (hT : ∀ x, x ∈ T ↔ x.1 ∈ Rr) (dj : Disjoint Rr S) (e : ℕ) (b : ValuationSubring K → ℤ)
    (c) (ec : c = fun s => e * D' s + if s ≠ ⊤ ∧ below s ∈ Rr then b (below s) else 0) : {o : PlaceOrbitQuotient (⊤ : Subgroup (GK K)) | c o.out ≠ 0}.Finite ∧
    dv p ⊤ W c = (D.prod fun x n => (W (frX x)⁻¹).det ^ (e * n)) * ∏ x ∈ T, (W (frX x)⁻¹).det ^ b x.1 := by
  have := finite_support_and_divisor_det_eq_prod (c := c) hB hW hI (by simpa [ec] using .inr (by_contra fun e => (h.2.2 _ e).1 rfl)) ((e : ℤ) • D + ∑ v ∈ T, Finsupp.single v (b v.1))
    (fun x s hs => by simp [ec, sa, hc x s hs, hs, hT, nt (hs ▸ x.2.2), -Finsupp.coe_finsetSum]) fun x hx hs => hx (by
      obtain ⟨s, e⟩ := up1 x.1
      have : D x = 0 := by_contra fun z => (h.2.2 s (hc x s e ▸ z)).2 (e ▸ hs)
      rw [Finsupp.add_apply, sa, if_neg fun z => dj.notMem_of_mem_left ((hT x).1 z) hs]; simp [this])
  refine ⟨this.1, this.2.trans ?_⟩
  have z := fun (x : P ka K) (a b : ℤ) => zpow_add₀ (dn hW (frX x)⁻¹) a b
  rw [Finsupp.prod_add_index' (by simp) z, ← Finsupp.prod_finsetSum_index (by simp) z]
  congr 1
  · exact Finsupp.prod_of_support_subset _ Finsupp.support_smul _ (by simp)
  · exact Finset.prod_congr rfl fun x _ => Finsupp.prod_single_index (by simp)
theorem reduction_scalar_twist (R : Type) [CommRing R] [Algebra (PadicAlgClosureIntegers₅ l) R] (c : GK K → PadicAlgClosureIntegers₅ l) (f : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d) : rd R (sc c f) = sc (up R c) (rd R f) := by
  funext g; ext i j; simp [rd, sc, up]
theorem reduction_rank_one (R : Type) [CommRing R] [Algebra (PadicAlgClosureIntegers₅ l) R] (c : GK K → PadicAlgClosureIntegers₅ l) : rd R (o1 c) = o1 (up R c) := by
  funext g; ext i j; simp [rd, o1, up]
theorem inertiaOff_antitone {Z Z' : ValuationSubringSet K} (h : Z ⊆ Z') : InertiaOff₂ Z' ⊆ InertiaOff₂ Z := fun _ ⟨s, a, b⟩ => ⟨s, ⟨a.1, fun e => a.2 (h e)⟩, b⟩
theorem cmp (h2 : E2) (hB : IsFunctionFieldCharPrimeToEll l p ka K) {f : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d} {W : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d'} (hf : IsMultiplicativeOn₄ ⊤ f) (hW : IsMultiplicativeOn₄ ⊤ W) (hI : ∀ g ∈ InertiaOff₂ S, f g = 1 ∧ W g = 1)
    {c c' : ClosureValuationSubring K → ℤ} (h : {o : PlaceOrbitQuotient (⊤ : Subgroup (GK K)) | c o.out ≠ 0}.Finite) (h' : {o : PlaceOrbitQuotient (⊤ : Subgroup (GK K)) | c' o.out ≠ 0}.Finite) {j : ℕ}
    (a : TopTermTwistingFormula p ⊤ S (rd (IntegersModPrimePower l j) f) (rd (IntegersModPrimePower l j) W) c) (a' : TopTermTwistingFormula p ⊤ S (rd (IntegersModPrimePower l 0) f) (rd (IntegersModPrimePower l 0) W) c') (z : PadicAlgClosureIntegers₅ l)
    (q : dv p ⊤ (rd (PadicAlgClosure₃ l) W) c' = dv p ⊤ (rd (PadicAlgClosure₃ l) W) c * z) : ‖(z : PadicAlgClosure₃ l) - 1‖ < 1 := by
  have := lj (l := l) 0
  obtain ⟨φ, hφ⟩ : ∃ φ : IntegersModPrimePower l j →+* IntegersModPrimePower l 0, ∀ x : PadicAlgClosureIntegers₅ l, φ (algebraMap _ _ x) = algebraMap _ _ x :=
    ⟨Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by omega))), fun _ => rfl⟩
  have e : ∀ {e} (g : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) e), mp φ (rd (IntegersModPrimePower l j) g) = mp (algebraMap _ (IntegersModPrimePower l 0)) g := fun g => by
    funext x; ext a b; exact hφ _
  have a := topTermTwistingFormula_map (H := ⊤) (W := rd _ W) hB isOpen_univ φ (hmm _ hW).1 h a
  rw [e, e] at a
  change TopTermTwistingFormula p ⊤ S (mp _ f) (mp _ W) c' at a'
  change dv p ⊤ (mp _ W) c' = dv p ⊤ (mp _ W) c * algebraMap _ (PadicAlgClosure₃ l) z at q
  rw [divisor_value_map_ringHom _ hW.1 h, divisor_value_map_ringHom _ hW.1 h', ← map_mul] at q
  replace q : dv p ⊤ W c' = dv p ⊤ W c * z := Subtype.ext q
  refine (eqj (j := 0) (y := 1)).1 ?_ |>.trans_lt (by simpa using nl)
  generalize algebraMap (PadicAlgClosureIntegers₅ l) (IntegersModPrimePower l 0) = ψ at *
  obtain ⟨n, t, b1, b2⟩ := a
  obtain ⟨n', t', b1', b2'⟩ := a'
  have s2 : ∀ g ∈ (⊤ : Subgroup _), g ∈ InertiaOff₂ S → mp ψ f g = 1 := fun g _ h => by simp [mp, hI g h]
  have c1 := cf1 (hmm ψ hf) s2
  have c2 := cf_k2_of_trivial_on_iz (hmm ψ hf) (hmm ψ hW) s2 fun g _ h => by simp [mp, hI g h]
  obtain ⟨rfl, rfl⟩ := ((h2 l _ ka K hB _ ⊤ _ _ _ isOpen_univ).1 _ _ _ _ c1 c1 b1).1 b1'
  have k2 := ((h2 l _ ka K hB _ ⊤ _ _ _ isOpen_univ).1 _ _ 0 0 c2 c2 b2).2.1
  have k1 := (((h2 l _ ka K hB _ ⊤ _ _ _ isOpen_univ).1 _ _ _ _ c2 c2 b2).1 b2').2
  rw [divisor_value_map_ringHom _ hW.1 h] at k1 k2
  rwa [divisor_value_map_ringHom _ hW.1 h', q, map_mul, ← mul_assoc, k2.mul_eq_left, ← map_one ψ] at k1
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CongruenceComparison
