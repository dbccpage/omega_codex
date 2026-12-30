import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.RationalForm
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.EntryCongruences
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.Main
import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.TotallyComplexStatement
set_option autoImplicit false
noncomputable section
open scoped Pointwise Topology
open Matrix NumberField
namespace ArtinAllFieldsLemmas.RationalPolynomialFunctions
open ArtinAllFieldsProofs.P3_11

theorem cg_of_entries {K : Type} [Field K] {N : ℕ} {O : Type} [CommRing O] (ι : O →+* ℂ) (p b : ℕ) (φ : K →+* ℂ)
    (S : Set K) (hS : ∀ y ∈ S, ∃ o : O, ι o = φ y) (x : Matrix (Fin N) (Fin N) K)
    (h : ∀ i j, ∃ y ∈ S, x i j = (if i = j then 1 else 0) + (p : K) ^ b * y) : IsCongruentToIdentity ι p b (x.map φ) := fun i j => by
  obtain ⟨y, hy, e⟩ := h i j
  obtain ⟨o, ho⟩ := hS y hy
  refine ⟨o, ?_⟩
  rw [Matrix.map_apply, e, map_add, map_mul, map_pow, map_natCast, ho, apply_ite φ, map_one, map_zero]

set_option maxHeartbeats 800000 in
theorem main (hBW : BorelWeil) (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) (p : ℕ) [Fact p.Prime]
    (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin (n + 1)) (AdelicSymplecticBasics.Fv E w)))
    {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[p] O] (ι : O →+* ℂ) (hι : Function.Injective ι)
    (k : (E →+* ℂ) → Fin (n + 1) → ℤ) (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ))
    (hp : ∀ τ, (p : 𝓞 E) ∈ (ext τ).1.asIdeal)
    (hext : ∀ τ x, (ext τ).2 (algebraMap E (AdelicSymplecticBasics.Fv E (ext τ).1) x) = τ x)
    (hO : ∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers E, ∃ o : O, ι o = (ext τ).2 y)
    {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E (n + 1)) W) (hρ : ArtinGalois.RCt.IsWt (IntegralWeightHeckeData.wtW k) ρ) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (Np T₁ J Jm : Subgroup (ArithmeticGroupCohomology.GLa E (n + 1))) (hT : T₁ ≤ J) (hJm : Jm ≤ J),
      (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) → (∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) →
      (∀ g, g ∈ Jm ↔ GLIwahoriLevelData.IsLowerUnipotentCongruence p b g) →
      ∀ lam : T₁ →* Oˣ, IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module O V) (σ : Representation O J V) (v : V) (ell : V →ₗ[O] O)
        (σℂ : Representation ℂ (ArithmeticGroupCohomology.GLa E (n + 1)) W) (B : V →+ Module.Dual ℂ W),
        Module.Free O V ∧ Module.Finite O V ∧ SchwartzLifting.IwahoriModuleHypotheses p Np J Jm T₁ σ hJm hT lam v ell ∧ IntegralWeightHeckeData.IsContragredientLattice p ι σ ρ σℂ B := by
  classical
  obtain ⟨l, e, hla, he⟩ := hρ
  choose P P' i0 hn using fun i => normal_exists hBW _ (l.anti (AutomorphicRepresentationsGL.coE i)) (l.ξ i) (l.hw i)
  choose Q Q' j0 hn' using fun i => normal_exists hBW _ (l.anti (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (l.ξ' i) (l.hw' i)
  choose m₁ hm₁ using fun i s t => ((hn i).rat s t).cong ι p
  choose m₂ hm₂ using fun i s t => ((hn' i).rat s t).cong ι p
  let mm : ℕ := (∑ i, ∑ s, ∑ t, m₁ i s t) + ∑ i, ∑ s, ∑ t, m₂ i s t
  have hle₁ : ∀ i s t, m₁ i s t ≤ mm := fun i s t =>
    le_add_right ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
      ((Finset.single_le_sum (f := fun s => ∑ t, m₁ i s t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans
        (Finset.single_le_sum (f := fun i => ∑ s, ∑ t, m₁ i s t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))))
  have hle₂ : ∀ i s t, m₂ i s t ≤ mm := fun i s t =>
    le_add_left ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
      ((Finset.single_le_sum (f := fun s => ∑ t, m₂ i s t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans
        (Finset.single_le_sum (f := fun i => ∑ s, ∑ t, m₂ i s t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))))
  let F : (i : AutomorphicRepresentationsGL.CP E) → GL (Fin (n + 1)) ℂ → Matrix (Fin (l.d i)) (Fin (l.d i)) ℂ := fun i x => P' i * l.ξ i x * P i
  let F' : (i : AutomorphicRepresentationsGL.CP E) → GL (Fin (n + 1)) ℂ → Matrix (Fin (l.d' i)) (Fin (l.d' i)) ℂ :=
    fun i x => Q' i * l.ξ' i x * Q i
  let K : ((E →+* ℂ) → GL (Fin (n + 1)) ℂ) → Matrix (Idx l.d l.d') (Idx l.d l.d') ℂ := fun x =>
    kr l.d l.d' fun i => (F i (x (AutomorphicRepresentationsGL.coE i)), F' i (x (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))))
  let KP' := kr l.d l.d' fun i => (P' i, Q' i)
  let KP := kr l.d l.d' fun i => (P i, Q i)
  have hPP : ∀ i, P i * P' i = 1 ∧ Q i * Q' i = 1 := fun i =>
    ⟨mul_eq_one_comm.1 (hn i).inv, mul_eq_one_comm.1 (hn' i).inv⟩
  have hKP' : KP' * KP = 1 := by
    rw [← map_mul, ← map_one (kr l.d l.d')]
    congr 1; funext i; exact Prod.ext (hn i).inv (hn' i).inv
  have hKP : KP * KP' = 1 := mul_eq_one_comm.1 hKP'
  have hIwahoriPowerSubgroup : K 1 = 1 := by
    rw [← map_one (kr l.d l.d')]
    refine congrArg (kr l.d l.d') (funext fun i => ?_)
    simp [F, F', (hn i).inv, (hn' i).inv]
  have hKmul : ∀ x y, K (x * y) = K x * K y := fun x y => by
    rw [← map_mul]
    refine congrArg (kr l.d l.d') (funext fun i => Prod.ext ?_ ?_)
    · simp only [F, Pi.mul_apply, map_mul, Prod.fst_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P i) (P' i), (hPP i).1, Matrix.one_mul]
    · simp only [F', Pi.mul_apply, map_mul, Prod.snd_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q i) (Q' i), (hPP i).2, Matrix.one_mul]
  let A : ArithmeticGroupCohomology.GLa E (n + 1) →* ((E →+* ℂ) → GL (Fin (n + 1)) ℂ) :=
    Pi.monoidHom fun τ => (Matrix.GeneralLinearGroup.map (ext τ).2).comp (ArithmeticGroupCohomology.localComponentGL (ext τ).1)
  have hA : ∀ g τ i j, (A g τ).val i j = (ext τ).2 ((ArithmeticGroupCohomology.localComponentGL (ext τ).1 g).val i j) := fun _ _ _ _ => rfl
  let S : ArithmeticGroupCohomology.GLa E (n + 1) →* Matrix (Idx l.d l.d') (Idx l.d l.d') ℂ :=
    { toFun := fun g => K (A g)
      map_one' := by rw [map_one, hIwahoriPowerSubgroup]
      map_mul' := fun g h => by rw [map_mul, hKmul] }
  let e2 : W ≃ₗ[ℂ] (Idx l.d l.d' → ℂ) := e.trans
    (Matrix.toLin'OfInv hKP hKP')
  let σℂ : Representation ℂ (ArithmeticGroupCohomology.GLa E (n + 1)) W :=
    { toFun := fun g => e2.symm.toLinearMap ∘ₗ Matrix.mulVecLin (S g) ∘ₗ e2.toLinearMap
      map_one' := LinearMap.ext fun w => by simp
      map_mul' := fun g h => LinearMap.ext fun w => by
        simp [Matrix.mulVec_mulVec, Module.End.mul_apply] }
  have hσℂ : ∀ g w, e2 (σℂ g w) = S g *ᵥ e2 w := fun g w => e2.apply_symm_apply _
  have hrat : ∀ γ, ρ γ = σℂ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E (n + 1) γ) := by
    intro γ
    refine LinearMap.ext fun w => e2.injective ?_
    rw [hσℂ]
    have hAγ : ∀ τ : E →+* ℂ, A (ArithmeticGroupCohomology.rationalToAdelicGL₅ E (n + 1) γ) τ = Matrix.GeneralLinearGroup.map τ γ := fun τ =>
      Units.ext (Matrix.ext fun i j => hext τ (γ.val i j))
    have hS : S (ArithmeticGroupCohomology.rationalToAdelicGL₅ E (n + 1) γ) = KP' * kr l.d l.d' (fun i => (l.ξ i (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ),
        l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)))) * KP := by
      rw [← map_mul, ← map_mul]
      refine congrArg (kr l.d l.d') (funext fun i => ?_)
      simp only [hAγ]
      rfl
    have hρe : e (ρ γ w) = kr l.d l.d' (fun i => (l.ξ i (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ),
        l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)))) *ᵥ e w := by
      funext q
      exact he γ w q
    show KP' *ᵥ e (ρ γ w) = S _ *ᵥ (KP' *ᵥ e w)
    rw [hρe, hS, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc _ KP, hKP, Matrix.mul_one]
  have hK : ∀ c, mm ≤ c → ∀ x, (∀ τ, IsCongruentToIdentity ι p c (x τ).val ∧ IsCongruentToIdentity ι p c (x τ)⁻¹.val) → IsCongruentToIdentity ι p (c - mm) (K x) := by
    intro c hc x hx
    refine IsCongruentToIdentity.kr _ _ ι p _ fun i => ⟨fun s t => ?_, fun s t => ?_⟩
    · obtain ⟨o, ho⟩ := hm₁ i s t c ((hle₁ i s t).trans hc) _ (hx (AutomorphicRepresentationsGL.coE i)).1 (hx (AutomorphicRepresentationsGL.coE i)).2
      refine ⟨(p : O) ^ (c - m₁ i s t - (c - mm)) * o, ?_⟩
      have h1 : (P' i * l.ξ i 1 * P i) s t = if s = t then 1 else 0 := by
        rw [map_one, Matrix.mul_one, (hn i).inv, Matrix.one_apply]
      rw [h1] at ho
      rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by have := hle₁ i s t; omega)]
      exact ho
    · obtain ⟨o, ho⟩ := hm₂ i s t c ((hle₂ i s t).trans hc) _ (hx (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).1
        (hx (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).2
      refine ⟨(p : O) ^ (c - m₂ i s t - (c - mm)) * o, ?_⟩
      have h1 : (Q' i * l.ξ' i 1 * Q i) s t = if s = t then 1 else 0 := by
        rw [map_one, Matrix.mul_one, (hn' i).inv, Matrix.one_apply]
      rw [h1] at ho
      rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by have := hle₂ i s t; omega)]
      exact ho
  let p0 : Idx l.d l.d' := fun i => (i0 i, j0 i)
  let Ch : ArithmeticGroupCohomology.GLa E (n + 1) → ℂ := fun g => ∏ τ, chi (l.a τ) (A g τ).val
  have hlow : ∀ g, (∀ τ, Lo (A g τ).val) → ∀ q, S g p0 q = if q = p0 then Ch g else 0 := by
    intro g hg q
    show kr l.d l.d' _ p0 q = _
    rw [kroneckerFamily_apply]
    have e1 : ∀ i s, F i (A g (AutomorphicRepresentationsGL.coE i)) (i0 i) s = if s = i0 i then chi (l.a (AutomorphicRepresentationsGL.coE i)) (A g (AutomorphicRepresentationsGL.coE i)).val else 0 :=
      fun i s => (hn i).lower _ (hg _) s
    have e2 : ∀ i s, F' i (A g (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (j0 i) s = if s = j0 i then
        chi (l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (A g (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).val else 0 :=
      fun i s => (hn' i).lower _ (hg _) s
    simp only [p0, e1, e2]
    split_ifs with hq
    · simp only [Ch, prod_embeddings_eq_prod_places fun τ => chi (l.a τ) (A g τ).val]
      simp [hq]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases h1 : (q i).1 = i0 i
      · rw [if_neg fun h2 => hi (Prod.ext h1 h2), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hupp : ∀ g, (∀ τ, Up (A g τ).val) → ∀ q, S g q p0 = if q = p0 then Ch g else 0 := by
    intro g hg q
    show kr l.d l.d' _ q p0 = _
    rw [kroneckerFamily_apply]
    have e1 : ∀ i s, F i (A g (AutomorphicRepresentationsGL.coE i)) s (i0 i) = if s = i0 i then chi (l.a (AutomorphicRepresentationsGL.coE i)) (A g (AutomorphicRepresentationsGL.coE i)).val else 0 :=
      fun i s => (hn i).upper _ (hg _) s
    have e2 : ∀ i s, F' i (A g (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) s (j0 i) = if s = j0 i then
        chi (l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (A g (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).val else 0 :=
      fun i s => (hn' i).upper _ (hg _) s
    simp only [p0, e1, e2]
    split_ifs with hq
    · simp only [Ch, prod_embeddings_eq_prod_places fun τ => chi (l.a τ) (A g τ).val]
      simp [hq]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases h1 : (q i).1 = i0 i
      · rw [if_neg fun h2 => hi (Prod.ext h1 h2), mul_zero]
      · rw [if_neg h1, zero_mul]
  refine ⟨mm, fun b hb Np T₁ J Jm hT hJm hNp hT₁ hJ hJm' lam hlam => ?_⟩
  have hJc : ∀ j : J, ∀ τ, IsCongruentToIdentity ι p b (A (j : ArithmeticGroupCohomology.GLa E (n + 1)) τ).val := fun j τ =>
    cg_of_entries ι p b (ext τ).2 _ (hO τ) _ (((hJ _).1 j.2 (ext τ).1).1 (hp τ))
  have hJS : ∀ j : J, IsCongruentToIdentity ι p (b - mm) (S (j : ArithmeticGroupCohomology.GLa E (n + 1))) := fun j =>
    hK b hb _ fun τ => ⟨hJc j τ, by
      have := hJc j⁻¹ τ
      rwa [Subgroup.coe_inv, map_inv] at this⟩
  have hint : ∀ (j : J) s t, ∃ o, ι o = S (j : ArithmeticGroupCohomology.GLa E (n + 1)) s t := fun j s t => by
    obtain ⟨o, ho⟩ := hJS j s t
    exact ⟨(if s = t then 1 else 0) + (p : O) ^ (b - mm) * o, by simp [ho, apply_ite ι]⟩
  choose T hTe using hint
  let TO : J →* Matrix (Idx l.d l.d') (Idx l.d l.d') O :=
    { toFun := fun j => Matrix.of (T j)
      map_one' := Matrix.map_injective hι (Matrix.ext fun s t => by simp [hTe, Matrix.one_apply, apply_ite ι])
      map_mul' := fun a c => Matrix.map_injective hι (Matrix.ext fun s t => by simp [hTe, Matrix.mul_apply]) }
  have hTO : ∀ j : J, (TO j).map ι = S (j : ArithmeticGroupCohomology.GLa E (n + 1)) := fun j => Matrix.ext fun s t => hTe j s t
  let σ : Representation O J (Idx l.d l.d' → O) :=
    { toFun := fun j => Matrix.vecMulLinear (TO j⁻¹)
      map_one' := LinearMap.ext fun x => by simp
      map_mul' := fun a c => LinearMap.ext fun x => by simp [Matrix.vecMul_vecMul, Module.End.mul_apply] }
  have hσ : ∀ j x, σ j x = x ᵥ* TO j⁻¹ := fun _ _ => rfl
  let v : Idx l.d l.d' → O := Pi.single p0 1
  let ell : (Idx l.d l.d' → O) →ₗ[O] O := LinearMap.proj p0
  let B : (Idx l.d l.d' → O) →+ Module.Dual ℂ W :=
    { toFun := fun x => ∑ q, ι (x q) • ((LinearMap.proj q : (Idx l.d l.d' → ℂ) →ₗ[ℂ] ℂ) ∘ₗ e2.toLinearMap)
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib] }
  have hB : ∀ x w, B x w = (fun q => ι (x q)) ⬝ᵥ e2 w := fun x w => by simp [B, dotProduct]
  have hdiag1 : ∀ j : J, (∀ τ i, (A (j : ArithmeticGroupCohomology.GLa E (n + 1)) τ).val i i = 1) → Ch j = 1 := fun j h =>
    Finset.prod_eq_one fun τ _ => Finset.prod_eq_one fun i _ => by rw [h τ i, _root_.one_zpow]
  have hσv : ∀ j : J, (∀ τ, Lo (A ((j⁻¹ : J) : ArithmeticGroupCohomology.GLa E (n + 1)) τ).val) →
      ∀ q, ι (σ j v q) = if q = p0 then Ch ((j⁻¹ : J) : ArithmeticGroupCohomology.GLa E (n + 1)) else 0 := by
    intro j hj q
    rw [hσ, Matrix.single_one_vecMul, ← hlow _ hj q, ← hTO]
    rfl
  have hell : ∀ (j : J), (∀ τ, Up (A ((j⁻¹ : J) : ArithmeticGroupCohomology.GLa E (n + 1)) τ).val) → ∀ c : O,
      ι c = Ch ((j⁻¹ : J) : ArithmeticGroupCohomology.GLa E (n + 1)) → ell ∘ₗ σ j = c • ell := by
    intro j hj c hc
    refine LinearMap.ext fun x => hι ?_
    show ι ((x ᵥ* TO j⁻¹) p0) = ι (c * x p0)
    rw [Matrix.vecMul, dotProduct, map_sum, map_mul, hc]
    refine (Finset.sum_congr rfl fun q _ => ?_).trans (Fintype.sum_ite_eq' p0 fun q => Ch _ * ι (x q))
    rw [map_mul, show ι (TO j⁻¹ q p0) = S _ q p0 from hTe _ q p0, hupp _ hj q]
    split_ifs <;> ring
  have hchT : ∀ a : T₁, ι ((lam a : Oˣ) : O) = Ch (Subgroup.inclusion hT a : ArithmeticGroupCohomology.GLa E (n + 1)) := by
    intro a
    rw [hlam a]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [chi, ← Equiv.prod_comp Fin.revPerm, hla]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hA]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    congr 1
    simp only [IntegralWeightHeckeData.wtW]
    have h1 : ((Fin.rev j : Fin (n + 1)) : ℕ) = n - (j : ℕ) := by rw [Fin.val_rev]; omega
    have h2 := j.isLt
    push_cast
    omega
  have hTinv : ∀ (a : T₁) τ, (ArithmeticGroupCohomology.localComponentGL (ext τ).1 (((Subgroup.inclusion hT a)⁻¹)⁻¹ : J).1).val.IsDiag := fun a τ => by
    rw [inv_inv]
    exact (((hT₁ _).1 a.2 (ext τ).1).1 (hp τ)).1
  refine ⟨Idx l.d l.d' → O, inferInstance, inferInstance, σ, v, ell, σℂ, B, inferInstance, inferInstance,
    ⟨fun c => ?_, fun a => ?_, fun j hj => ?_, by simp [v, ell], fun a => ?_, fun a => ?_⟩,
    ⟨fun o x => LinearMap.ext fun w => ?_, ?_, hrat, fun g g' h => ?_, fun j x => LinearMap.ext fun w => ?_⟩⟩
  ·
    let U : Set J := ⋂ τ : E →+* ℂ, ⋂ s : Fin (n + 1), ⋂ t : Fin (n + 1), {j : J |
      ((ArithmeticGroupCohomology.localComponentGL (ext τ).1 (j : ArithmeticGroupCohomology.GLa E (n + 1))).val s t - (if s = t then 1 else 0)) /
        (p : AdelicSymplecticBasics.Fv E (ext τ).1) ^ (c + mm) ∈ (ext τ).1.adicCompletionIntegers E}
    have hUo : IsOpen U := isOpen_iInter_of_finite fun τ => isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite
      fun t => (Valued.isOpen_valuationSubring _).preimage
        ((((ArtinAllFieldsLemmas.HighestWeightLatticeDatum.entry_continuous _ s t).comp continuous_subtype_val).sub continuous_const).div_const _)
    have hUc : ∀ j ∈ U, ∀ τ, IsCongruentToIdentity ι p (c + mm) (A (j : ArithmeticGroupCohomology.GLa E (n + 1)) τ).val := by
      intro j hj τ s t
      simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hj
      obtain ⟨o, ho⟩ := hO τ _ (hj τ s t)
      refine ⟨o, ?_⟩
      have hp0 : ((p : ℂ)) ^ (c + mm) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      rw [ho, hA, map_div₀, map_pow, map_natCast, mul_div_cancel₀ _ hp0, map_sub, apply_ite (ext τ).2, map_one, map_zero]
      ring
    refine isOpen_iff_forall_mem_open.2 fun j₀ hj₀ =>
      ⟨(fun j => j₀⁻¹ * j) ⁻¹' (U ∩ (fun j => j⁻¹) ⁻¹' U), fun j hj x => ?_,
        (hUo.inter (hUo.preimage continuous_inv)).preimage (continuous_const.mul continuous_id), by
          have h1 : (1 : J) ∈ U := by simp [U, Matrix.one_apply, zero_mem]
          simp [h1]⟩
    have hk : ∀ y, ∃ z, σ (j₀⁻¹ * j) y - y = ((p : O) ^ c) • z := by
      intro y
      have hC := hK (c + mm) (Nat.le_add_left _ _) (A ((j₀⁻¹ * j)⁻¹ : J).1) fun τ => ⟨hUc _ hj.2 τ, by
        have := hUc _ hj.1 τ
        rwa [Subgroup.coe_inv, map_inv, Pi.inv_apply, inv_inv]⟩
      rw [Nat.add_sub_cancel] at hC
      choose o ho using hC
      refine ⟨y ᵥ* Matrix.of o, ?_⟩
      have e : TO (j₀⁻¹ * j)⁻¹ = 1 + (p : O) ^ c • Matrix.of o := Matrix.ext fun s t => hι (by
        rw [show ι (TO (j₀⁻¹ * j)⁻¹ s t) = S _ s t from hTe _ s t]
        refine (ho s t).trans ?_
        simp [Matrix.one_apply, apply_ite ι])
      rw [hσ, e, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul, add_sub_cancel_left]
    obtain ⟨z, hz⟩ := hk x
    obtain ⟨z', hz'⟩ := hj₀ x
    refine ⟨σ j₀ z + z', ?_⟩
    rw [smul_add, ← map_smul, ← hz, ← hz', map_sub, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    abel
  ·
    have ha : ((Subgroup.inclusion hJm a)⁻¹ : J).1 ∈ Jm := inv_mem a.2
    have h := fun τ => ((hJm' _).1 ha (ext τ).1).1 (hp τ)
    funext q
    refine hι ?_
    rw [hσv _ (fun τ s t hst => by rw [hA, (h τ).1 s t hst, map_zero]) q,
      hdiag1 _ (fun τ i => by rw [hA, (h τ).2.1 i, map_one])]
    simp [v, Pi.single_apply, apply_ite ι]
  ·
    have ha : (j⁻¹ : J).1 ∈ Np := inv_mem hj
    have h := fun τ => ((hNp _).1 ha (ext τ).1).1 (hp τ)
    rw [hell j (fun τ s t hst => by rw [hA, (h τ).1 hst, map_zero]) 1
      (by rw [map_one, hdiag1 _ (fun τ i => by rw [hA, (h τ).2 i, map_one])]), one_smul]
  ·
    funext q
    refine hι ?_
    rw [hσv _ (fun τ s t hst => by rw [hA, hTinv a τ (ne_of_lt hst), map_zero]) q, inv_inv, ← hchT a]
    simp [v, Pi.single_apply, apply_ite ι]
  ·
    refine hell _ (fun τ s t hst => by rw [hA, hTinv a τ (ne_of_gt (show t < s from hst)), map_zero]) _ ?_
    rw [inv_inv, hchT a]
  · simp [hB, dotProduct, Finset.mul_sum, mul_assoc]
  · refine ⟨Idx l.d l.d', Pi.basisFun O _, ?_⟩
    have e' : (fun i => B (Pi.basisFun O (Idx l.d l.d') i)) = ⇑((Pi.basisFun ℂ (Idx l.d l.d')).map e2.symm).dualBasis := by
      funext i
      refine ((Pi.basisFun ℂ (Idx l.d l.d')).map e2.symm).ext fun q => ?_
      rw [Module.Basis.dualBasis_apply_self, hB]
      simp [dotProduct, Pi.single_apply, eq_comm]
    rw [e']
    exact ⟨Module.Basis.linearIndependent _, Module.Basis.span_eq _⟩
  · refine LinearMap.ext fun w => e2.injective ?_
    rw [hσℂ, hσℂ]
    show K (A g) *ᵥ _ = K (A g') *ᵥ _
    rw [show A g = A g' from funext fun τ => congrArg (Matrix.GeneralLinearGroup.map (ext τ).2) (h _ (hp τ))]
  · rw [LinearMap.comp_apply, hB, hB, hσℂ, Matrix.dotProduct_mulVec]
    congr 1
    funext q
    rw [hσ, ← Subgroup.coe_inv, ← hTO, Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun s _ => map_mul ι _ _

end ArtinAllFieldsLemmas.RationalPolynomialFunctions
