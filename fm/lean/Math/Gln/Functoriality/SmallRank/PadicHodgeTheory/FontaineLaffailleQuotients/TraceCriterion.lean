import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FilteredComplement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.ActingAlgebra
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.FamilyOfLifts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FiniteFieldQuotient
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.LatticeSubmoduleEnlargement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.Subquotients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.LocalTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.DualNumbers
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems IsLocalRing LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
open scoped Matrix

namespace LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
noncomputable section

theorem fac_hom {A R Z : Type} [CommRing A] [CommRing R] [CommRing Z] (ι : A →+* Z) (hι : Function.Injective ι)
    (j : R →+* Z) (h : ∀ r, ∃ a, ι a = j r) : ∃ κ : R →+* A, ∀ r, ι (κ r) = j r := by
  choose κ hκ using h
  exact ⟨⟨⟨⟨κ, hι (by simp [hκ])⟩, fun a b => hι (by simp [hκ])⟩, hι (by simp [hκ]),
    fun a b => hι (by simp [hκ])⟩, hκ⟩

theorem fac_GL {A R : Type} [CommRing A] [CommRing R] {n : ℕ} (κ : R →+* A) (hκ : Function.Injective κ)
    (M : GL (Fin n) A) (h1 : ∀ i j, ∃ r, κ r = M.val i j) (h2 : ∀ i j, ∃ r, κ r = M⁻¹.val i j) :
    ∃ M' : GL (Fin n) R, Matrix.GeneralLinearGroup.map κ M' = M := by
  choose a ha using h1
  choose b hb using h2
  have e1 : (Matrix.of a).map κ = M.val := Matrix.ext ha
  have e2 : (Matrix.of b).map κ = M⁻¹.val := Matrix.ext hb
  have e : Matrix.of a * Matrix.of b = 1 := Matrix.map_injective hκ (by
    show (Matrix.of a * Matrix.of b).map κ = (1 : Matrix _ _ R).map κ
    rw [Matrix.map_mul, e1, e2, Units.mul_inv, Matrix.map_one _ (map_zero κ) (map_one κ)])
  exact ⟨⟨Matrix.of a, Matrix.of b, e, mul_eq_one_comm.1 e⟩, Units.ext e1⟩

theorem inj_GL {A R : Type} [CommRing A] [CommRing R] {n : ℕ} (κ : R →+* A) (hκ : Function.Injective κ)
    {M M' : GL (Fin n) R} (h : Matrix.GeneralLinearGroup.map κ M = Matrix.GeneralLinearGroup.map κ M') : M = M' :=
  Units.ext (Matrix.ext fun i j => hκ (congrArg (fun X : GL (Fin n) A => X.val i j) h))

theorem ext_pt {R A K : Type} [CommRing R] [CommRing A] [Field K] [IsAlgClosed K] (κ : R →+* A)
    (hκ : Function.Injective κ) (hi : κ.IsIntegral) (y : R →+* K) : ∃ z : A →+* K, ∀ r, z (κ r) = y r := by
  let := κ.toAlgebra
  have : Algebra.IsIntegral R A := ⟨hi⟩
  have := RingHom.ker_isPrime y
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker y) (⊥ : Ideal A)
    (fun x hx => by
      have : x = 0 := hκ ((Ideal.mem_bot.1 hx).trans (map_zero κ).symm)
      simp [this])
  let I := Q.comap (algebraMap R A)
  have hy : ∀ a ∈ I, y a = 0 := fun a ha => by rw [show I = _ from e] at ha; exact ha
  let : Algebra (R ⧸ I) K := (Ideal.Quotient.lift I y hy).toAlgebra
  have : FaithfulSMul (R ⧸ I) K := (faithfulSMul_iff_algebraMap_injective _ _).2
    (RingHom.lift_injective_of_ker_le_ideal I hy (by rw [show I = _ from e]))
  have : FaithfulSMul (R ⧸ I) (A ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2
    Ideal.algebraMap_quotient_injective
  have : I.IsPrime := Ideal.comap_isPrime _ _
  have : Module.IsTorsionFree (R ⧸ I) (A ⧸ Q) := Module.isTorsionFree_iff_faithfulSMul.2 ‹_›
  let f : (A ⧸ Q) →ₐ[R ⧸ I] K := IsAlgClosed.lift
  exact ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => f.commutes (Ideal.Quotient.mk I r)⟩

variable {p : ℕ} [Fact p.Prime]

theorem sq_of (cl : SubquotientClosure p) {h : ℕ} {E : PadicCoeffField p} {F M N : Type} [AddCommGroup F] [Module (OE E) F]
    [AddCommGroup M] [Module (OE E) M] [AddCommGroup N] [Module (OE E) N] (c : Γ p → F →ₗ[OE E] F)
    {a : Γ p → M → M} {b : Γ p → N → N} (α : F →ₗ[OE E] M) (β : F →ₗ[OE E] N)
    (hα : ∀ g v, α (c g v) = a g (α v)) (hβ : ∀ g v, β (c g v) = b g (β v)) (hs : Function.Surjective β)
    (hk : LinearMap.ker α ≤ LinearMap.ker β) (hM : IsFontaineLaffailleSubquotient h E M a) : IsFontaineLaffailleSubquotient h E N b := by
  have st : ∀ g, LinearMap.ker α ≤ (LinearMap.ker α).comap (c g) := fun g v hv => by
    have h0 := hα g 0
    rw [map_zero, map_zero] at h0
    show α (c g v) = 0
    rw [hα, show α v = 0 from hv, ← h0]
  let d : Γ p → (F ⧸ LinearMap.ker α) → F ⧸ LinearMap.ker α := fun g => Submodule.mapQ _ _ (c g) (st g)
  have h1 := ((cl h E).2.1 M _ a d ((LinearMap.ker α).liftQ α le_rfl) (fun g v => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact hα g v)).1 (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) hM
  exact ((cl h E).2.1 N _ b d ((LinearMap.ker α).liftQ β hk) (fun g v => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact hβ g v)).2 (fun x => let ⟨v, hv⟩ := hs x; ⟨Submodule.Quotient.mk v, hv⟩) h1

def lcM (O : Type) [CommRing O] {B : Type} [CommRing B] [Algebra O B] {n : ℕ} (ρ : Γ p → GL (Fin n) B) :
    (Γ p →₀ O) →ₗ[O] Matrix (Fin n) (Fin n) B := Finsupp.linearCombination O fun g => (ρ g).val

theorem repLinearCombination_lmapDomain_mul (O : Type) [CommRing O] {B : Type} [CommRing B] [Algebra O B] {n : ℕ} {ρ : Γ p → GL (Fin n) B}
    (hρ : ∀ a b, ρ (a * b) = ρ a * ρ b) (g : Γ p) (y : Γ p →₀ O) :
    lcM O ρ (Finsupp.lmapDomain O O (g * ·) y) = (ρ g).val * lcM O ρ y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | single a o => simp [lcM, hρ, Finsupp.mapDomain_single]

theorem sq_B (cl : SubquotientClosure p) {h n a : ℕ} {E : PadicCoeffField p} {B J : Type} [CommRing B] [Algebra (OE E) B] [Finite B]
    [Finite J] (r : J → Γ p → GL (Fin n) (OE E)) (ρ : Γ p → GL (Fin a) B) (hr : ∀ j, IsFontaineLaffailleRep h (r j))
    (hr' : ∀ j a b, r j (a * b) = r j a * r j b) (hρ : ∀ a b, ρ (a * b) = ρ a * ρ b)
    (rel : ∀ y, (∀ j, lcM (OE E) (r j) y = 0) → lcM (OE E) ρ y = 0) : IsFontaineLaffailleSubquotient h E (Fin a → B) (colAct ρ) := by
  classical
  have := Fintype.ofFinite (Fin a → B)
  have hM := (cl h E).2.2 ((Fin a → B) × J × Fin n) (fun _ => Fin n → OE E) (fun i => colAct (r i.2.1))
    fun i => (cl h E).1 n _ (hr _)
  let α : ((Fin a → B) → (Γ p →₀ OE E)) →ₗ[OE E] (((Fin a → B) × J × Fin n) → Fin n → OE E) :=
    { toFun := fun y i x => lcM (OE E) (r i.2.1) (y i.1) x i.2.2
      map_add' := fun y z => by ext; simp
      map_smul' := fun o z => by ext; simp }
  let β : ((Fin a → B) → (Γ p →₀ OE E)) →ₗ[OE E] (Fin a → B) :=
    { toFun := fun y => ∑ b, lcM (OE E) ρ (y b) *ᵥ b
      map_add' := fun y z => by simp [Matrix.add_mulVec, Finset.sum_add_distrib]
      map_smul' := fun o z => by simp [Matrix.smul_mulVec, Finset.smul_sum] }
  refine sq_of cl (fun g => (Finsupp.lmapDomain (OE E) (OE E) (g * ·)).compLeft _) α β
    (fun g y => ?_) (fun g y => ?_) (fun b => ⟨Pi.single b (Finsupp.single 1 1), ?_⟩) (fun y hy => ?_) hM
  · funext i x
    exact congrFun (congrFun (repLinearCombination_lmapDomain_mul (OE E) (hr' i.2.1) g (y i.1)) x) i.2.2
  · show ∑ b, lcM (OE E) ρ (Finsupp.lmapDomain (OE E) (OE E) (g * ·) (y b)) *ᵥ b =
      (ρ g).val *ᵥ ∑ b, lcM (OE E) ρ (y b) *ᵥ b
    simp only [repLinearCombination_lmapDomain_mul _ hρ, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  · have h1 : ρ 1 = 1 := by simpa using hρ 1 1
    show ∑ b', lcM (OE E) ρ ((Pi.single b (Finsupp.single 1 1) : (Fin a → B) → (Γ p →₀ OE E)) b') *ᵥ b' = b
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]
    simp [lcM, h1]
  · show ∑ b, lcM (OE E) ρ (y b) *ᵥ b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [rel (y b) fun j => Matrix.ext fun x c => congrFun (congrFun (show α y = 0 from hy) (b, j, c)) x,
      Matrix.zero_mulVec]

theorem pt_fin {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] (y : A →ₐ[ℤ_[p]] Qp p) :
    ∃ (E : PadicCoeffField p) (y' : A →ₐ[ℤ_[p]] OE E), FiniteDimensional ℚ_[p] E ∧ ∀ x, (y' x : Qp p) = y x := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := A)
  let E : PadicCoeffField p := IntermediateField.adjoin ℚ_[p] (y '' s)
  have : Finite (y '' s) := (s.finite_toSet.image _).to_subtype
  have fd : FiniteDimensional ℚ_[p] E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have h1 : ∀ x, y x ∈ E := fun x => by
    have hx : x ∈ Submodule.span ℤ_[p] (s : Set A) := hs ▸ trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul o a _ ha =>
      rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
      exact mul_mem (E.algebraMap_mem _) ha
  have h2 : ∀ x, ‖y x‖ ≤ 1 := fun x => by
    have hi : IsIntegral ℤ_[p] (y x) := (Algebra.IsIntegral.isIntegral x).map y
    let φ : ℤ_[p] →+* (AutomorphyLiftingStatement.Ol p).toSubring := (algebraMap ℤ_[p] (Qp p)).codRestrict _ fun z =>
      AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 ((OE ⊥).algebraMap_mem z).2
    have h3 : IsIntegral (AutomorphyLiftingStatement.Ol p) (y x) := IsIntegral.map_of_comp_eq φ (RingHom.id _) rfl hi
    obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := AutomorphyLiftingStatement.Ol p) (K := Qp p)).1 h3
    rw [← hz]
    exact AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 z.2
  exact ⟨E, y.codRestrict (OE E) fun x => ⟨h1 x, h2 x⟩, fd, fun _ => rfl⟩
end
end LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems IsLocalRing LocalGlobalTorsion.FontaineLaffailleDualNumbers₂

namespace LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem fin_kill {A : Type} [CommRing A] [Algebra ℤ_[l] A] [Module.Finite ℤ_[l] A] {e : ℕ}
    (he : (l : A) ^ e = 0) : Finite A := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' ℤ_[l] A
  refine Finite.of_surjective (fun c : Fin m → Fin (l ^ e) => f fun i => ((c i : ℕ) : ℤ_[l])) fun x => ?_
  obtain ⟨x, rfl⟩ := hf x
  choose d hd using fun i => Ideal.mem_span_singleton'.1 (PadicInt.appr_spec e (x i))
  refine ⟨fun i => ⟨(x i).appr e, PadicInt.appr_lt _ _⟩, ?_⟩
  have : x = (fun i => (((x i).appr e : ℕ) : ℤ_[l])) + (l : ℤ_[l]) ^ e • d := funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, hd]; ring
  conv_rhs => rw [this]
  rw [map_add, map_smul, Algebra.smul_def, map_pow, map_natCast, he, zero_mul, add_zero]

theorem nil_max {E : LocalLiftingRing.Cf l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) [Finite T.R] {t : T.R} (ht : t ∈ maximalIdeal T.R) :
    IsNilpotent t := by
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := T.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hN
  exact ⟨N, by simpa [hN] using Ideal.pow_mem_pow ht N⟩

theorem l_max {E : LocalLiftingRing.Cf l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : (l : T.R) ∈ maximalIdeal T.R := by
  simpa using T.lam (l : LocalLiftingRing.OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one

def iO (E : PadicHodge.PadicCoeffField l) : PadicHodge.OE E →+* Ol l :=
  (PadicHodge.OE E).val.toRingHom.codRestrict (Ol l).toSubring fun o => mem_padicClosureIntegers_iff_norm_le_one₂.2 o.2.2
def dO {E E' : PadicHodge.PadicCoeffField l} (h : E ≤ E') : LocalLiftingRing.OE E →+* PadicHodge.OE E' :=
  (LocalLiftingRing.OE E).subtype.codRestrict (PadicHodge.OE E').toSubring fun o => ⟨h o.2.1, LocalLiftingRing.nle o⟩

theorem nil_u {B : Type} [CommRing B] (u : Ol l →+* B) (hl : IsNilpotent (l : B)) {o : Ol l}
    (ho : ‖(o : Ql l)‖ < 1) : IsNilpotent (u o) := by
  have h0 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h0 ho
  have e : o ^ k = (l : Ol l) * ⟨(o : Ql l) ^ k / l, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
      rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hk.le h0.le)⟩ := Subtype.ext (by
    simp [mul_div_cancel₀ _ (LocalLiftingRing.l_ne (l := l))])
  refine IsNilpotent.of_pow (m := k) ?_
  rw [← map_pow, e, map_mul, map_natCast]
  exact (Commute.all _ _).isNilpotent_mul_right hl

theorem ex_B {E : LocalLiftingRing.Cf l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) [Finite T.R] {E' : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E'] (hle : E ≤ E')
    {D : Type} [CommRing D] (u : Ol l →+* D) (v : T.R →+* D) (c : Cmp T u v) (hv : Function.Injective v) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (PadicHodge.OE E') B) (w : B →+* D) (v' : T.R →+* B),
      Function.Injective w ∧ IsFiniteLocalResidueAlgebra E' B ∧ (∀ t, w (v' t) = v t) ∧
      ∀ o, w (algebraMap (PadicHodge.OE E') B o) = u (iO E' o) := by
  let _ : Algebra (PadicHodge.OE E') D := (u.comp (iO E')).toAlgebra
  let B := Algebra.adjoin (PadicHodge.OE E') (Set.range v)
  have nt : Nontrivial D := hv.nontrivial
  have hl : IsNilpotent (l : D) := by simpa using (nil_max T (l_max T)).map v
  have f1 : Module.Finite (PadicHodge.OE E') B := by
    have : (Subalgebra.toSubmodule B).FG := by
      rw [Algebra.adjoin_eq_span]
      refine Submodule.fg_span ?_
      rw [show Set.range v = (MonoidHom.mrange v.toMonoidHom : Set D) from rfl, Submonoid.closure_eq]
      exact Set.finite_range v
    exact Module.Finite.iff_fg.2 this
  have key : ∀ b ∈ B, ∃ o, IsNilpotent (b - algebraMap (PadicHodge.OE E') D o) := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      obtain ⟨o, ho⟩ := T.res t
      refine ⟨dO hle o, ?_⟩
      have := (nil_max T ho).map v
      rwa [map_sub, ← c o] at this
    | algebraMap o => exact ⟨o, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact (Commute.all _ _).isNilpotent_add ha hb⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a * b, ?_⟩
      rw [map_mul, show ∀ x y a b : D, x * y - a * b = (x - a) * y + (y - b) * a from fun _ _ _ _ => by ring]
      exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right ha)
        ((Commute.all _ _).isNilpotent_mul_right hb)
  have nB : ∀ b : B, IsNilpotent (b : D) → IsNilpotent b := fun b ⟨n, hn⟩ => ⟨n, Subtype.ext hn⟩
  have key' : ∀ b : B, ∃ o, IsNilpotent (b - algebraMap (PadicHodge.OE E') B o) := fun b =>
    (key b b.2).imp fun o ho => nB _ ho
  have un : ∀ b : B, IsUnit b ∨ IsNilpotent b := fun b => by
    obtain ⟨o, ho⟩ := key' b
    rw [← sub_add_cancel b (algebraMap (PadicHodge.OE E') B o)]
    by_cases h : IsUnit o
    · exact .inl (ho.isUnit_add_right_of_commute (h.map _) (Commute.all _ _))
    · exact .inr ((Commute.all _ _).isNilpotent_add ho
        (nB _ (nil_u u hl (o := iO E' o) (not_not.1 (TameTaylorWilesSystems.FontaineLaffailleLifts.isUnit_iff_not_norm_lt_one.not.1 h)))))
  refine ⟨B, inferInstance, inferInstance, B.val.toRingHom,
    v.codRestrict B.toSubring fun t => Algebra.subset_adjoin ⟨t, rfl⟩, Subtype.val_injective, ⟨?_, ?_, fun b =>
      (key' b).imp fun o ho hu => hu.not_isNilpotent ho⟩, fun _ => rfl, fun _ => rfl⟩
  · let _ : Algebra ℤ_[l] B := ((algebraMap (PadicHodge.OE E') B).comp (algebraMap ℤ_[l] (PadicHodge.OE E'))).toAlgebra
    have : IsScalarTower ℤ_[l] (PadicHodge.OE E') B := .of_algebraMap_eq fun _ => rfl
    have : Module.Finite ℤ_[l] B := Module.Finite.trans (PadicHodge.OE E') B
    obtain ⟨e, he⟩ := nB (l : B) (by simpa using hl)
    exact fin_kill he
  · exact .of_isUnit_or_isUnit_one_sub_self fun b => (un b).imp id fun h => h.isUnit_one_sub
end
end LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
noncomputable section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem finA (fd : FiniteDimensional ℚ_[l] E) {A : Type} [CommRing A] [Algebra ℤ_[l] A] [Module.Finite ℤ_[l] A]
    (aO : OE E →+* A) (hz : ∀ z : ℤ_[l], ∃ o : OE E, algebraMap ℤ_[l] A z = aO o) :
    let _ := aO.toAlgebra
    Module.Finite (OE E) A := by
  let _ := aO.toAlgebra
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[l]) (M := A)
  suffices h : ∀ x, x ∈ Submodule.span (OE E) (s : Set A) from ⟨⟨s, eq_top_iff.2 fun x _ => h x⟩⟩
  intro x
  have hx : x ∈ Submodule.span ℤ_[l] (s : Set A) := hs ▸ trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul z a _ ha =>
    obtain ⟨o, ho⟩ := hz z
    rw [Algebra.smul_def, ho, show aO o * a = o • a from rfl]
    exact Submodule.smul_mem _ _ ha

theorem mkC (fd : FiniteDimensional ℚ_[l] E) (T : CompleteNoetherianLocalAlgebra E) {A B S : Type} [CommRing A] [Algebra ℤ_[l] A]
    [Module.Finite ℤ_[l] A] [CommRing B] [Finite S] [Nonempty S] (ι : A →+* (S → Ql l)) (hι : Function.Injective ι)
    (aO : OE E →+* A) (hz : ∀ z : ℤ_[l], ∃ o : OE E, algebraMap ℤ_[l] A z = aO o)
    (hιa : ∀ o s, ι (aO o) s = o) (f : A →+* B) (v : T.R →+* B) (hv : Function.Injective v)
    (hfv : ∀ t, ∃ c, f c = v t) (hfa : ∀ o, f (aO o) = v (algebraMap _ _ o))
    (hnil : ∀ c, IsNilpotent (f c) → ∀ s, ‖ι c s‖ < 1) (hT : IsNilpotent (maximalIdeal T.R)) :
    ∃ (C : CompleteNoetherianLocalAlgebra E) (κ : C.R →+* A) (φ : C.R →ₐ[OE E] T.R), Function.Injective κ ∧ Function.Surjective φ ∧
      Module.Finite (OE E) C.R ∧ (∀ r, v (φ r) = f (κ r)) ∧ (∀ c, (∃ t, f c = v t) → ∃ r, κ r = c) ∧
      (∀ o, κ (algebraMap _ _ o) = aO o) ∧ (∀ c : C.R, (∀ y : PolarisedDeformation.Pt C, y c = 0) → c = 0) ∧ κ.IsIntegral := by
  let _ := aO.toAlgebra
  have fA := finA fd aO hz
  have := noethO fd
  let ιa : A →ₐ[OE E] (S → Ql l) := { ι with commutes' := fun o => funext fun s => hιa o s }
  let C0 : Subalgebra (OE E) A :=
    { carrier := {c | ∃ t, f c = v t}
      mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [map_mul, map_mul, ha, hb]⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
      algebraMap_mem' := fun o => ⟨algebraMap _ _ o, hfa o⟩ }
  have : Module.Finite (OE E) C0 := Module.Finite.iff_fg.2 (IsNoetherian.noetherian (Subalgebra.toSubmodule C0))
  let e0 := AlgEquiv.ofInjective (ιa.comp C0.val) (hι.comp Subtype.val_injective)
  have : Module.Finite (OE E) (C0.map ιa) := by
    rw [show C0.map ιa = (ιa.comp C0.val).range by rw [AlgHom.range_comp, Subalgebra.range_val]]
    exact Module.Finite.equiv e0.toLinearEquiv
  obtain ⟨C, jj, hjj, hr, -, -⟩ := TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.exists_completeNoetherianLocal_subring fd (C0.map ιa) fun b hb => by
    obtain ⟨c, ⟨t, ht⟩, rfl⟩ := hb
    obtain ⟨o, ho⟩ := T.res t
    refine ⟨o, fun s => ?_⟩
    have h1 : IsNilpotent (f (c - aO o)) := by
      rw [map_sub, ht, hfa, ← map_sub]
      obtain ⟨N, hN⟩ := hT
      exact ⟨N, by
        have := Ideal.pow_mem_pow ho N
        rw [hN] at this
        rw [← map_pow]; simpa using congrArg v (Ideal.mem_bot.1 this)⟩
    have := hnil _ h1 s
    rwa [map_sub, Pi.sub_apply, hιa] at this
  have mem : ∀ r, ∃ c ∈ C0, ι c = jj r := fun r => by
    have : jj r ∈ C0.map ιa := hr ▸ ⟨r, rfl⟩
    obtain ⟨c, hc, e⟩ := this
    exact ⟨c, hc, e⟩
  obtain ⟨κ, hκ⟩ := fac_hom ι hι jj.toRingHom fun r => (mem r).imp fun c h => h.2
  have κi : Function.Injective κ := fun a b e => hjj (by
    have := congrArg ι e; rwa [hκ, hκ] at this)
  have κC : ∀ c, (∃ t, f c = v t) → ∃ r, κ r = c := fun c hc => by
    have : ι c ∈ (C0.map ιa) := ⟨c, hc, rfl⟩
    rw [← hr] at this
    obtain ⟨r, hr'⟩ := this
    exact ⟨r, hι (by rw [hκ]; exact hr')⟩
  have κa : ∀ o, κ (algebraMap _ _ o) = aO o := fun o => hι (by
    rw [hκ]; show jj (algebraMap _ _ o) = _; rw [jj.commutes]; funext s; exact (hιa o s).symm)
  obtain ⟨φ, hφ⟩ := fac_hom v hv (f.comp κ) fun r => by
    obtain ⟨c, ⟨t, ht⟩, e⟩ := mem r
    exact ⟨t, by rw [RingHom.comp_apply, show κ r = c from hι (by rw [hκ, e]; rfl), ht]⟩
  have φa : ∀ o : OE E, φ (algebraMap _ _ o) = algebraMap _ _ o := fun o => hv (by rw [hφ, RingHom.comp_apply, κa, hfa])
  refine ⟨C, κ, { φ with commutes' := φa }, κi, fun t => ?_, ?_, hφ, κC, κa, fun c hc => hjj ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hfv t
    obtain ⟨r, rfl⟩ := κC c ⟨t, hc⟩
    exact ⟨r, hv (by rw [← hc]; exact hφ r)⟩
  · have : Module.Finite (OE E) jj.range := hr ▸ this
    exact Module.Finite.equiv (AlgEquiv.ofInjective jj hjj).symm.toLinearEquiv
  · rw [map_zero]; funext s
    exact hc ((Pi.evalAlgHom (OE E) (fun _ : S => Ql l) s).comp jj)
  · let _ := κ.toAlgebra
    have : IsScalarTower (OE E) C.R A := .of_algebraMap_eq fun o => (κa o).symm
    have : Module.Finite C.R A := Module.Finite.of_restrictScalars_finite (OE E) C.R A
    exact fun x => Algebra.IsIntegral.isIntegral (R := C.R) x
end
end LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
noncomputable section
variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}

theorem covOf (fd : FiniteDimensional ℚ_[l] E) (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) [Finite T.R] {n h : ℕ} {k : Fld} {P : Ideal Zb}
    {j : Qb →+* Ql l} (a : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k) (hj : Ind j P) {ρb : Rep n (kl l)} {ρ : Rep n T.R}
    (hL : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal T.R) ρ) (hl : h + 2 ≤ l)
    {A B S : Type} [CommRing A] [Algebra ℤ_[l] A] (hA : TameTaylorWilesSystems.IsFiniteLocalPadicAlgebra l A) [CommRing B] [Finite S] [Nonempty S]
    (ι : A →+* (S → Ql l)) (hι : Function.Injective ι) (aO : LocalLiftingRing.OE E →+* A)
    (hz : ∀ z : ℤ_[l], ∃ o : LocalLiftingRing.OE E, algebraMap ℤ_[l] A z = aO o ∧ (o : Ql l) = algebraMap ℤ_[l] (Ql l) z)
    (hιa : ∀ o s, ι (aO o) s = o) (f : A →+* B) (v : T.R →+* B) (hv : Function.Injective v)
    (hfv : ∀ t, ∃ c, f c = v t) (hfa : ∀ o, f (aO o) = v (algebraMap _ _ o))
    (hnil : ∀ c, IsNilpotent (f c) → ∀ s, ‖ι c s‖ < 1) {X : GL (Fin n) A} {μ : Fin n → ℕ}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients l A)} (σt : Γ l → GL (Fin n) A) (F : TameTaylorWilesSystems.IsFontaineLaffaille h X μ σt Y)
    (hσ : ∀ γ, Matrix.GeneralLinearGroup.map f (σt γ) = Matrix.GeneralLinearGroup.map v (ρ (res j γ))) :
    LocalGlobalTorsion.Cov (loc k P) ρb (TameTaylorWilesSystems.Box n h k P) T ρ := by
  have := hA.1
  have hT : IsNilpotent (maximalIdeal T.R) := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := T.R)
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hN
    exact ⟨N, hN⟩
  obtain ⟨e, he⟩ := nil_max T (l_max T)
  obtain ⟨C, κ, φ, κi, φs, fC, hφ, κC, κa, red0, κint⟩ :=
    mkC fd T ι hι aO (fun z => (hz z).imp fun _ h => h.1) hιa f v hv hfv hfa hnil hT
  obtain ⟨hom, cts, -⟩ := (TameTaylorWilesSystems.fLex l n h A X μ hA hl F.le).2.1 σt Y F
  have ent : ∀ γ, ∃ M : GL (Fin n) C.R, Matrix.GeneralLinearGroup.map κ M = σt γ := fun γ =>
    fac_GL κ κi _ (fun i i' => κC _ ⟨(ρ (res j γ)).val i i', by
      simpa using congrArg (fun M : GL (Fin n) B => M.val i i') (hσ γ)⟩) (fun i i' => κC _ ⟨(ρ (res j γ))⁻¹.val i i', by
      have := congrArg (fun M : GL (Fin n) B => M⁻¹.val i i') (hσ γ)
      simpa [← map_inv] using this⟩)
  choose σ' hσ' using ent
  let σ : Rep n C.R := fun g => σ' (Function.invFun (res j) g)
  have rg : ∀ x ∈ loc k P, res j (Function.invFun (res j) x) = x := fun x hx =>
    Function.invFun_eq (by
      have : x ∈ (res j).range := by rw [(trans l).range P j hj]; exact hx.1
      exact this)
  have ev : ∀ g ∈ loc k P, ∀ i i', φ ((σ g).val i i') = (ρ g).val i i' := fun g hg i i' => hv (by
    rw [hφ, show κ ((σ g).val i i') = (σt (Function.invFun (res j) g)).val i i' from
      congrArg (fun M : GL (Fin n) A => M.val i i') (hσ' _)]
    have := congrArg (fun M : GL (Fin n) B => M.val i i') (hσ (Function.invFun (res j) g))
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this, rg g hg])
  refine ⟨C, φ, σ, φs, fC, ⟨fun x hx y hy => ?_, fun N => ?_, fun g hg i i' => ?_⟩, fun g hg => ?_, fun c hc => red0 c hc,
    fun y s hy => ?_⟩
  · refine inj_GL κ κi ?_
    simp only [σ, hσ', map_mul, TameTaylorWilesSystems.FontaineLaffailleLifts.invFun_mul hj hx hy, hom _ trivial _ trivial]
  · obtain ⟨U, hU, hU'⟩ := cts (N + e)
    obtain ⟨k', -, fk', hk'⟩ := ((trans l).op P j k hj a.1).2.2 U hU
    refine ⟨Gal k', (IntermediateField.fixingSubgroup_isOpen k').mem_nhds (one_mem _), fun g hg hH i i' => ?_⟩
    have hγ : Function.invFun (res j) g ∈ U := hk' (show res j _ ∈ loc k' P by
      rw [rg g hH]; exact ⟨hH.1, hg⟩)
    obtain ⟨d, hd'⟩ := hU' _ hγ trivial i i'
    obtain ⟨r, hr⟩ := κC ((l : A) ^ e * d) ⟨0, by
      rw [map_zero, map_mul, map_pow, map_natCast, ← map_natCast v, ← map_pow, he, map_zero, zero_mul]⟩
    have : ((σ g).val - 1) i i' = (l : C.R) ^ N * r := κi (by
      rw [map_mul, map_pow, map_natCast, hr, ← mul_assoc, ← pow_add, ← hd']
      have := congrArg (fun M : GL (Fin n) A => M.val i i') (hσ' (Function.invFun (res j) g))
      simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at this
      simp [Matrix.sub_apply, Matrix.one_apply, ← this, apply_ite κ, σ])
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (l_max C) N)
  · obtain ⟨o, h1, h2⟩ := hL.red g hg i i'
    refine ⟨o, ?_, h2⟩
    by_contra hn
    have hu := (IsLocalRing.notMem_maximalIdeal.1 hn).map φ
    rw [map_sub, AlgHom.commutes, ev g hg] at hu
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 hu
  · exact Units.ext (Matrix.ext fun i i' => ev g hg i i')
  · obtain ⟨z, hzκ⟩ := ext_pt κ κi κint (y : C.R →+* Ql l)
    have yc : ∀ z0 : ℤ_[l], z (algebraMap ℤ_[l] A z0) = algebraMap ℤ_[l] (Qp l) z0 := fun z0 => by
      obtain ⟨o, ho, ho'⟩ := hz z0
      rw [ho, ← κa, hzκ]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact ho'
    let yt : A →ₐ[ℤ_[l]] Qp l := ⟨z, yc⟩
    obtain ⟨E'', y', fd'', hy'⟩ := pt_fin yt
    have F'' := TameTaylorWilesSystems.AinfFrobeniusEquations.IsFontaineLaffaille.map y' F
    refine (TameTaylorWilesSystems.Fr.crystalline_of_isFontaineLaffaille (TameTaylorWilesSystems.fontaineLaffailleCrystalline_holds l) hl a hd hj fd'' F'' fun γ => Units.ext (Matrix.ext fun i i' => ?_)).1
    have h1 := congrArg (fun M : GL (Fin n) (Ql l) => M.val i i') (hy (res j γ) (TameTaylorWilesSystems.FontaineLaffailleLifts.mem_loc hd hj γ))
    have h2 := congrArg (fun M : GL (Fin n) A => M.val i i') (hσ' γ)
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at h2
    change ((y' ((σt γ).val i i') : PadicHodge.OE E'') : Qp l) = (gen s (res j γ)).val i i'
    have h3 : σ (res j γ) = σ' γ := by simp only [σ, TameTaylorWilesSystems.FontaineLaffailleLifts.invFun_res]
    rw [hy', ← h1, ← h2]
    show z (κ _) = y ((σ (res j γ)).val i i')
    rw [h3]
    exact hzκ _
end
end LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem coe_iO_eq {E' : PadicHodge.PadicCoeffField l} (o : PadicHodge.OE E') : ((iO E' o : Ol l) : Ql l) = o := rfl

theorem repLinearCombination_map_res_eq_zero {E : LocalLiftingRing.Cf l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {E' : PadicHodge.PadicCoeffField l} {J : Type} {n a : ℕ} (r : J → Rep n (Ol l))
    (r' : J → Γ l → GL (Fin n) (PadicHodge.OE E')) {k : Fld} {P : Ideal Zb} {jj : Qb →+* Ql l} (hd : Dec P ≤ Gal k)
    (hjj : Ind jj P) (hr' : ∀ i γ x x', (((r' i γ).val x x' : PadicHodge.OE E') : Ql l) = ((r i (res jj γ)).val x x' : Ql l))
    {ρ : Rep a T.R} (hQ : LocalGlobalTorsion.Quo (loc k P) T (Empty.elim : Empty → T.R) r (fun _ => Empty.elim) ρ)
    {D : Type} [CommRing D] (u : Ol l →+* D) (v : T.R →+* D) (c : LocalGlobalTorsion.Cmp T u v) {B : Type} [CommRing B]
    [Algebra (PadicHodge.OE E') B] (w : B →+* D) (hw : Function.Injective w) (v' : T.R →+* B)
    (hwv : ∀ t, w (v' t) = v t) (hwu : ∀ o, w (algebraMap _ B o) = u (iO E' o)) (y : Γ l →₀ PadicHodge.OE E')
    (hy : ∀ i, lcM (PadicHodge.OE E') (r' i) y = 0) :
    lcM (PadicHodge.OE E') (fun γ => Matrix.GeneralLinearGroup.map v' (ρ (res jj γ))) y = 0 := by
  classical
  let y2 : G →₀ MvPolynomial Empty (Ol l) :=
    Finsupp.mapDomain (res jj) (y.mapRange (fun o => MvPolynomial.C (iO E' o)) (by simp))
  have key : ∀ {M : Type} [AddCommMonoid M] (F : G → MvPolynomial Empty (Ol l) → M), (∀ g, F g 0 = 0) →
      (∀ g Q₁ Q₂, F g (Q₁ + Q₂) = F g Q₁ + F g Q₂) →
      y2.sum F = y.sum (fun γ o => F (res jj γ) (MvPolynomial.C (iO E' o))) := fun F h0 hadd => by
    rw [Finsupp.sum_mapDomain_index h0 hadd, Finsupp.sum_mapRange_index (fun γ => h0 _)]
  have eq0 := hQ D u v c y2 (fun g hg => by
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
      exact TameTaylorWilesSystems.FontaineLaffailleLifts.mem_loc hd hjj γ) (fun i => by
      rw [key _ (fun g => by simp) (fun g Q₁ Q₂ => by simp [add_smul])]
      refine Matrix.ext fun x x' => Subtype.ext ?_
      have := congrArg (fun M : Matrix (Fin n) (Fin n) (PadicHodge.OE E') => ((M x x' : PadicHodge.OE E') : Ql l)) (hy i)
      simp only [lcM, Finsupp.linearCombination_apply, Finsupp.sum] at this
      simp only [Finsupp.sum, MvPolynomial.eval_C]
      simpa [Matrix.sum_apply, hr', coe_iO_eq] using this)
  rw [key _ (fun g => by simp) (fun g Q₁ Q₂ => by simp [add_smul])] at eq0
  refine Matrix.ext fun x x' => hw ?_
  have := congrArg (fun M : Matrix (Fin a) (Fin a) D => M x x') eq0
  simp only [Finsupp.sum, MvPolynomial.eval₂_C, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
  simp only [lcM, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply, map_sum, Matrix.zero_apply, map_zero]
  simpa [Matrix.sum_apply, Algebra.smul_def, hwu, hwv] using this
end
end LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalGlobalTorsion.FontaineLaffailleDualNumbers₂

namespace LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem norm_lt_one_of_isNilpotent_map {E' : PadicHodge.PadicCoeffField l} {S : Type} (Ct : Subalgebra (PadicHodge.OE E') (S → PadicHodge.OE E')) [IsLocalRing Ct] {B : Type}
    [CommRing B] [Nontrivial B] (f : Ct →+* B)
    (hres : ∀ c : Ct, ∃ o : PadicHodge.OE E', ∀ s, ‖((c.1 s : PadicHodge.OE E') : Qp l) - o‖ < 1) (c : Ct) (hc : IsNilpotent (f c))
    (s : S) : ‖((c.1 s : PadicHodge.OE E') : Ql l)‖ < 1 := by
  obtain ⟨o, ho⟩ := hres c
  by_cases h0 : ‖(o : Qp l)‖ < 1
  · simpa using LocalLiftingRing.norm_add_lt_of_lt_of_lt₂ (ho s) h0
  exfalso
  have hd : c - algebraMap _ Ct o ∈ maximalIdeal Ct := by
    refine (mem_maximalIdeal _).2 fun hu => ?_
    have := hu.map ((Pi.evalRingHom _ s).comp Ct.val.toRingHom)
    exact TameTaylorWilesSystems.FontaineLaffailleLifts.isUnit_iff_not_norm_lt_one.1 this (by simpa using ho s)
  have hcu : IsUnit c := by
    by_contra hn
    have := sub_mem ((mem_maximalIdeal _).2 hn) hd
    rw [sub_sub_cancel] at this
    exact (mem_maximalIdeal _).1 this ((TameTaylorWilesSystems.FontaineLaffailleLifts.isUnit_iff_not_norm_lt_one.2 h0).map _)
  obtain ⟨m, hm⟩ := hc
  exact not_isUnit_zero (hm ▸ (hcu.map f).pow m)

theorem exists_algebraMap_padicInt_eq_comp_dO {E : LocalLiftingRing.Cf l} {E' : PadicHodge.PadicCoeffField l} (hle : E ≤ E') {S : Type} (Ct : Subalgebra (PadicHodge.OE E') (S → PadicHodge.OE E'))
    (z : ℤ_[l]) : ∃ o : LocalLiftingRing.OE E, algebraMap (PadicHodge.OE E') Ct (algebraMap ℤ_[l] (PadicHodge.OE E') z) =
      (algebraMap (PadicHodge.OE E') Ct).comp (dO hle) o ∧ (o : Ql l) = algebraMap ℤ_[l] (Ql l) z := by
  refine ⟨⟨algebraMap ℤ_[l] (Ql l) z, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, ((PadicHodge.OE ⊥).algebraMap_mem z).2⟩⟩, ?_, rfl⟩
  · rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l)]; exact E.algebraMap_mem _
  · rw [RingHom.comp_apply]; congr 1

theorem cov_B (gr : Grid l) {E : LocalLiftingRing.Cf l} {k : Fld} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) [Finite T.R] (fd : FiniteDimensional ℚ_[l] E)
    {a h : ℕ} {P : Ideal Zb} {ρb : Rep a (kl l)} {ρ : Rep a T.R} {jj : Qb →+* Ql l} (hjj : Ind jj P)
    (hl : 4 * h + 7 ≤ l) (hA : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k)
    (hL : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal T.R) ρ) {E' : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E'] (hle : E ≤ E')
    {D : Type} [CommRing D] (u : Ol l →+* D) (v : T.R →+* D) (c : LocalGlobalTorsion.Cmp T u v)
    {B : Type} [CommRing B] [Algebra (PadicHodge.OE E') B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] (PadicHodge.OE E') B]
    (hB : IsFiniteLocalResidueAlgebra E' B) (w : B →+* D) (hw : Function.Injective w) (v' : T.R →+* B) (hv' : Function.Injective v')
    (hwv : ∀ t, w (v' t) = v t) (hwu : ∀ o, w (algebraMap _ B o) = u (iO E' o)) {XB : GL (Fin a) B}
    {μ : Fin a → ℕ} {YB : Matrix (Fin a) (Fin a) (AinfWithCoefficients l B)}
    (FB : TameTaylorWilesSystems.IsFontaineLaffaille h XB μ (fun γ => Matrix.GeneralLinearGroup.map v' (ρ (res jj γ))) YB) :
    LocalGlobalTorsion.Cov (loc k P) ρb (TameTaylorWilesSystems.Box a h k P) T ρ := by
  have := hB.2.1
  obtain ⟨S, _, Ct, fC, _, fs, _, hres⟩ := gr E' B inferInstance hB
  let _ : Algebra ℤ_[l] Ct := ((algebraMap (PadicHodge.OE E') Ct).comp (algebraMap ℤ_[l] (PadicHodge.OE E'))).toAlgebra
  have : IsScalarTower ℤ_[l] (PadicHodge.OE E') Ct := .of_algebraMap_eq fun _ => rfl
  have : IsNoetherianRing (PadicHodge.OE E') := isNoetherian_of_tower ℤ_[l] inferInstance
  have : Module.Finite (PadicHodge.OE E') Ct := Module.Finite.iff_fg.2 (IsNoetherian.noetherian (Subalgebra.toSubmodule Ct))
  have finC : TameTaylorWilesSystems.IsFiniteLocalPadicAlgebra l Ct := ⟨Module.Finite.trans (PadicHodge.OE E') Ct, ‹_›⟩
  let fZ : Ct →ₐ[ℤ_[l]] B := fC.restrictScalars ℤ_[l]
  obtain ⟨Xt, hXt⟩ := TameTaylorWilesSystems.AinfFrobeniusEquations.lift_GL (fZ : Ct →+* B) fs XB
  have e : Matrix.GeneralLinearGroup.map fZ.toRingHom Xt = XB := hXt
  subst e
  obtain ⟨ρt, Yt, Ft, hpsh, -⟩ := ((TameTaylorWilesSystems.fLex l a h Ct Xt μ finC (by omega) FB.le).2.2 B fZ).2 fs inferInstance _ YB FB
  let aO : LocalLiftingRing.OE E →+* Ct := (algebraMap (PadicHodge.OE E') Ct).comp (dO hle)
  let ι : Ct →+* (S → Ql l) :=
    (RingHom.pi fun s => (PadicHodge.OE E').val.toRingHom.comp (Pi.evalRingHom _ s)).comp Ct.val.toRingHom
  have hι : Function.Injective ι := fun x y e => Subtype.ext (funext fun s => Subtype.ext (congrFun e s))
  have hfa : ∀ o, fC (aO o) = v' (algebraMap _ _ o) := fun o => hw (by
    rw [show fC (aO o) = algebraMap _ B (dO hle o) from fC.commutes _, hwu, hwv]
    exact c o)
  exact covOf fd T hA hd hjj hL (by omega) finC ι hι aO (exists_algebraMap_padicInt_eq_comp_dO hle Ct) (fun o s => rfl) fC v' hv'
    (fun t => fs (v' t)) hfa (fun c hc s => norm_lt_one_of_isNilpotent_map Ct (fC : Ct →+* B) hres c hc s) ρt Ft (fun γ => congrFun hpsh γ)

theorem fLt_main (cl : SubquotientClosure l) (fl : SubquotientIsFontaineLaffaille l) (gr : Grid l) {E : LocalLiftingRing.Cf l} {k : Fld} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {n a h : ℕ}
    {J : Type} [Finite J] (r : J → Rep n (Ol l)) {P : Ideal Zb} {ρb : Rep a (kl l)} {ρ : Rep a T.R}
    (hS : LocalGlobalTorsion.Std k T) (hl : 4 * h + 7 ≤ l) (hA : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k)
    (hr : ∀ j, IsRep (loc k P) (r j) ∧ TameTaylorWilesSystems.Box n h k P (r j)) (hL : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal T.R) ρ)
    (hQ : LocalGlobalTorsion.Quo (loc k P) T (Empty.elim : Empty → T.R) r (fun _ => Empty.elim) ρ) :
    LocalGlobalTorsion.Cov (loc k P) ρb (TameTaylorWilesSystems.Box a h k P) T ρ := by
  obtain ⟨-, fd, fT, -⟩ := hS
  obtain ⟨jj, hjj⟩ := TameTaylorWilesSystems.FontaineLaffailleLifts.ex_j hA
  choose Ei ρi Xi μi Yi fdi ei Fi _hdr using fun i => TameTaylorWilesSystems.Fr.exists_isFontaineLaffaille (TameTaylorWilesSystems.fLess' l) (TameTaylorWilesSystems.fontaineLaffailleCrystalline_holds l) hl hA hd hjj (hr i).2
  have : ∀ i, FiniteDimensional ℚ_[l] (Ei i) := fdi
  let E' : PadicHodge.PadicCoeffField l := E ⊔ ⨆ i, Ei i
  have : FiniteDimensional ℚ_[l] E' := IntermediateField.finiteDimensional_sup _ _
  have hle : E ≤ E' := le_sup_left
  have hli : ∀ i, Ei i ≤ E' := fun i => (le_iSup Ei i).trans le_sup_right
  let r' : J → Γ l → GL (Fin n) (PadicHodge.OE E') := fun i => BreuilKisin.psh (PadicHodge.inc (hli i)).toRingHom (ρi i)
  have Fr' := fun i => TameTaylorWilesSystems.AinfFrobeniusEquations.IsFontaineLaffaille.map (PadicHodge.inc (hli i)) (Fi i)
  have hr' : ∀ i γ x x', (((r' i γ).val x x' : PadicHodge.OE E') : Ql l) = ((r i (res jj γ)).val x x' : Ql l) :=
    fun i γ x x' => TameTaylorWilesSystems.FontaineLaffailleLifts.entry_eq_of_eq_pullback (ei i) γ x x'
  obtain ⟨D, _, u, v, c, hv⟩ := exists_inj T fd
  have := fT
  obtain ⟨B, _, _, w, v', hw, hB, hwv, hwu⟩ := ex_B T hle u v c hv
  have := hB.1
  have := hB.2.1
  let : Algebra ℤ_[l] B := ((algebraMap (PadicHodge.OE E') B).comp (algebraMap ℤ_[l] (PadicHodge.OE E'))).toAlgebra
  have : IsScalarTower ℤ_[l] (PadicHodge.OE E') B := .of_algebraMap_eq fun _ => rfl
  have hv' : Function.Injective v' := fun x y e => hv (by rw [← hwv, ← hwv, e])
  let ρB : Γ l → GL (Fin a) B := fun γ => Matrix.GeneralLinearGroup.map v' (ρ (res jj γ))
  have homB : ∀ x y, ρB (x * y) = ρB x * ρB y := fun x y => by
    simp only [ρB, map_mul, hL.hom _ (TameTaylorWilesSystems.FontaineLaffailleLifts.mem_loc hd hjj x) _ (TameTaylorWilesSystems.FontaineLaffailleLifts.mem_loc hd hjj y)]
  have finO : TameTaylorWilesSystems.IsFiniteLocalPadicAlgebra l (PadicHodge.OE E') := ⟨PadicHodge.W.fin_OE E', TameTaylorWilesSystems.FontaineLaffailleLifts.locO E'⟩
  have homr : ∀ i x y, r' i (x * y) = r' i x * r' i y := fun i x y =>
    ((TameTaylorWilesSystems.fLex l n h _ _ _ finO (by omega) (Fr' i).le).2.1 _ _ (Fr' i)).1 x trivial y trivial
  have hsq := sq_B cl r' ρB (fun i => ⟨_, _, _, Fr' i⟩) homr homB
    (fun y hy => repLinearCombination_map_res_eq_zero T r r' hd hjj hr' hQ u v c w hw v' hwv hwu y hy)
  obtain ⟨XB, μ, YB, FB⟩ := fl h a E' B ρB inferInstance hl hB hsq
  exact cov_B gr T fd hjj hl hA hd hL hle u v c hB w hw v' hv' hwv hwu FB
end
end LocalGlobalTorsion.T.FontaineLaffailleCoverFactor
end
section

namespace LocalGlobalTorsion.T

theorem fLt_of (h1 : ∀ (p : ℕ) [Fact p.Prime], LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.SubquotientClosure p) (h2 : ∀ (p : ℕ) [Fact p.Prime], LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.SubquotientIsFontaineLaffaille p)
    (h3 : ∀ (p : ℕ) [Fact p.Prime], LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.Grid p) : LocalGlobalTorsion.T.FLt :=
  fun l _ _ _ T _ _ _ _ _ r _ _ _ hS hl hA hd hr hL hQ =>
    FontaineLaffailleCoverFactor.fLt_main (h1 l) (h2 l) (h3 l) T r hS hl hA hd hr hL hQ

end LocalGlobalTorsion.T

end
section

namespace LocalGlobalTorsion.T
theorem fLt_holds : FLt := fLt_of (fun p _ => LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.subquotientClosure_holds p) (fun p _ => LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.subquotientIsFontaineLaffaille_of_quoK_of_rebase p (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.subquotientClosure_holds p)
  (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.finiteSubquotientIsQuotient_holds p) (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.quoK_holds p) (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.epsK_holds p) (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.rebase_holds p) (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.finiteFontaineLaffailleIsSubquotient_of_closure₂ p (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.subquotientClosure_holds p)))
  (fun p _ => LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.grid_property_holds p)
end LocalGlobalTorsion.T
end
