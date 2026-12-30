import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.AmaxModP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.CohomologyOfSums
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.FreePerfectAlgebras
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.ExtDimensionShifting

open CategoryTheory CategoryTheory.Abelian Function Ideal PadicHodge Polynomial
open scoped TensorProduct
namespace PerfectRingCohomology.AlmostBasis
open Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algebraPadicIntAmax
theorem core {L F M : Type*} [AddCommGroup L] [Module ℤ_[p] L] [AddCommGroup F] [Module (Ainf p) F]
    [AddCommGroup M] [Module (AmaxRing p) M] (hL : ∀ x : L, (p : ℤ_[p]) ^ 1 • x = 0) (hM : ∀ x : M, (p : AmaxRing p) ^ 1 • x = 0)
    (u : L →ₛₗ[σZ p] M) (v : L → F) (ψ : F →ₛₗ[algebraMap (Ainf p) (AmaxRing p)] M) (hu : ∀ g, ψ (v g) = u g)
    {U : AmaxRing p} (hU : (Pf.O p).mq 1 U = (Pf.O p).ev1 X) (S : (ℕ →₀ F) →+ M)
    (hS : ∀ j y, S (Finsupp.single j y) = U ^ j • ψ y)
    (S₁ : ∀ x : Fl p, nF x < 1 → ∀ y, S y = 0 → tm x • y = 0)
    (S₂ : ∀ x : Fl p, nF x < 1 → ∀ z, ∃ y, S y = algebraMap (Ainf p) (AmaxRing p) (tm x) • z)
    {r : ℕ} (g : Fin r → L) (h₁ : ∀ z, ∃ a : Fin r → ℤ, z = ∑ k, a k • g k)
    (h₂ : ∀ a : Fin r → Ainf p, ∑ k, a k • v (g k) = 0 → ∀ k, a k ∈ J0 p)
    (h₃ : ∀ x : Fl p, nF x < 1 → ∀ z : F, ∃ a : Fin r → Ainf p, tm x • z = ∑ k, a k • v (g k)) :
    IsAlmostIso p (aOf u) := by
  intro x hx
  refine ⟨fun t ht => ?_, fun z => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m : Fin r → AmaxRing p, t = ∑ k, m k ⊗ₜ[ℤ_[p]] g k := by
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul m z =>
        obtain ⟨a, rfl⟩ := h₁ z
        exact ⟨fun k => a k • m, by simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul]⟩
      | add s t hs ht =>
        obtain ⟨m, rfl⟩ := hs; obtain ⟨m', rfl⟩ := ht
        exact ⟨m + m', by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
    choose P hP using fun k => G.evalModP_surjective (Pf.O p) ((Pf.O p).mq 1 (m k))
    let cfP : (WittVector p (Pf.O p).T)[X] → F → (ℕ →₀ F) := fun P y =>
      Finsupp.onFinset P.support (fun j => (show Ainf p from P.coeff j) • y) fun j h =>
        mem_support_iff.2 fun e => h (by rw [e]; exact zero_smul (Ainf p) y)
    have key : ∀ P y m, (Pf.O p).ev1 P = (Pf.O p).mq 1 m → S (cfP P y) = m • ψ y := by
      have eq : ∀ m m' (z : M), (Pf.O p).mq 1 m = (Pf.O p).mq 1 m' → m • z = m' • z := fun m m' z h => by
        obtain ⟨c, hc⟩ := (G.amaxModPow_mk_eq_iff _ 1 _ _).1 h
        rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, hM, smul_zero]
      intro P y
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ =>
        intro m hm
        obtain ⟨a, ha⟩ := (Pf.O p).amaxQuotientMk_surjective 1 ((Pf.O p).ev1 P)
        obtain ⟨b, hb⟩ := (Pf.O p).amaxQuotientMk_surjective 1 ((Pf.O p).ev1 Q)
        have : cfP (P + Q) y = cfP P y + cfP Q y := Finsupp.ext fun j =>
          (congrArg (fun c : Ainf p => c • y) (coeff_add P Q j)).trans (add_smul (R := Ainf p) _ _ y)
        rw [this, map_add, hP a ha.symm, hQ b hb.symm, ← add_smul]
        exact eq _ _ _ (by rw [map_add, ha, hb, ← map_add, hm])
      | monomial j w =>
        intro m hm
        have : cfP (monomial j w) y = Finsupp.single j ((show Ainf p from w) • y) := Finsupp.ext fun k => by
          refine (congrArg (fun c : Ainf p => c • y) (coeff_monomial (n := j) (a := w) (m := k))).trans ?_
          rw [Finsupp.single_apply]
          split_ifs
          · rfl
          · exact zero_smul (Ainf p) y
        rw [this, hS, map_smulₛₗ, smul_smul]
        refine eq _ _ _ ?_
        rw [← hm, map_mul, map_pow, hU, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_comm, evalAmaxModP_C]; rfl
    have h0 : S (∑ k, cfP (P k) (v (g k))) = 0 := by
      rw [map_sum, ← ht, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [key _ _ _ (hP k), hu, aOf_tmul]
    have h1 : ∀ j k, tm x * (show Ainf p from (P k).coeff j) ∈ J0 p := fun j => h₂ _ (by
      have := congrArg (fun t : ℕ →₀ F => t j) (S₁ x hx _ h0)
      simp only [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.smul_sum] at this
      exact (Finset.sum_congr rfl fun k _ => mul_smul (α := Ainf p) _ _ _).trans this)
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h2 : (Pf.O p).mq 1 (algebraMap (Ainf p) (AmaxRing p) (tm x) * m k) = 0 := by
      rw [map_mul, ← hP, (P k).as_sum_support_C_mul_X_pow, map_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := J_kill (Pf.O p) (J0_eq (p := p) ▸ h1 j k)
      rw [map_mul, map_mul, algebraMap_ainf_eq_eval_C _ ((P k).coeff j)] at this
      rw [map_mul, ← mul_assoc]
      refine mul_eq_zero_of_left (Eq.trans ?_ this) _
      exact congrArg₂ (· * ·) (congrArg ((Pf.O p).mq 1) (Pf.mM_id_apply (B := Pf.O p) (fun _ h => h) _).symm)
        (congrArg (fun w => (Pf.O p).ev1 (C w)) (WittVector.ext fun _ => rfl))
    obtain ⟨c, hc⟩ := (G.amaxModPow_mk_eq_zero_iff _ 1 _).1 h2
    rw [TensorProduct.smul_tmul', smul_eq_mul, hc, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact kill_tensor 1 hL _
  · obtain ⟨x₁, x₂, h1, h2, rfl⟩ := G.split hx
    obtain ⟨y, hy⟩ := S₂ x₂ h2 z
    rw [show tm (x₁ * x₂) = tm x₁ * tm x₂ from map_mul (WittVector.teichmuller p) _ _, map_mul, mul_smul, ← hy]
    clear hy
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add y y' a b =>
      obtain ⟨t, ht⟩ := a; obtain ⟨t', ht'⟩ := b
      exact ⟨t + t', by rw [map_add, map_add, smul_add, ht, ht']⟩
    | single j y =>
      obtain ⟨a, ha⟩ := h₃ x₁ h1 y
      refine ⟨∑ k, (U ^ j * algebraMap (Ainf p) (AmaxRing p) (a k)) ⊗ₜ g k, ?_⟩
      rw [hS, smul_comm, ← map_smulₛₗ, ha, map_sum, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [aOf_tmul, map_smulₛₗ, hu, mul_smul]
variable (hX : PerfectTestObject p ⥤ Type)
def ΨE : (ab (Ainf p)).obj (onE hX (TiltModTFunctor p) ⋙ sf (Ainf p) ℕ) ⟶ (ab (AmaxRing p)).obj (onE hX (AmaxModPowFunctor p 1)) :=
  semiMk (F := onE hX (TiltModTFunctor p) ⋙ sf (Ainf p) ℕ) (F' := onE hX (AmaxModPowFunctor p 1)) (fun c => Ψ c.1.toPf) fun a => Ψ_nat a.1.f
theorem ΨE_semi : Semi (algebraMap (Ainf p) (AmaxRing p)) (ΨE hX) :=
  semiMk_semi (F := onE hX (TiltModTFunctor p) ⋙ sf (Ainf p) ℕ) (F' := onE hX (AmaxModPowFunctor p 1)) (fun c => Ψ c.1.toPf)
    fun a => Ψ_nat a.1.f
def ψE : (ab (Ainf p)).obj (onE hX (TiltModTFunctor p)) ⟶ (ab (AmaxRing p)).obj (onE hX (AmaxModPowFunctor p 1)) :=
  semiMk (F := onE hX (TiltModTFunctor p)) (F' := onE hX (AmaxModPowFunctor p 1)) (fun c => ψ c.1.toPf 0) fun a => ψ_nat a.1.f 0
theorem ψE_semi : Semi (algebraMap (Ainf p) (AmaxRing p)) (ψE hX) :=
  semiMk_semi (F := onE hX (TiltModTFunctor p)) (F' := onE hX (AmaxModPowFunctor p 1)) (fun c => ψ c.1.toPf 0) fun a => ψ_nat a.1.f 0
instance : IsIso (ΨE hX) := by
  have : ∀ c, IsIso ((ΨE hX).app c) := fun c => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨fun x y e => ULift.ext _ _ ((Ψ_bij _ (G.perfectTestObject_torsionFree c.1)).1 (congrArg ULift.down e)),
      fun z => ((Ψ_bij _ (G.perfectTestObject_torsionFree c.1)).2 z.down).elim fun y e => ⟨⟨y⟩, congrArg ULift.up e⟩⟩
  exact NatIso.isIso_of_isIso_app _
theorem post_bij {C : Type 1} [Category.{0} C] {P Y Z : Fab C} (a : Y ⟶ Z) [IsIso a] (q : ℕ) :
    Bijective fun x : Ext.{2} P Y q => x.comp (Ext.mk₀ a) (add_zero q) :=
  bijective_iff_has_inverse.2 ⟨fun x => x.comp (Ext.mk₀ (inv a)) (add_zero q),
    fun x => by simp, fun x => by simp⟩
theorem base (hA : ∀ i, IsAlmostFinitelyGenerated p (Ainf p) (TiltModTCohomology hX i))
    (hS : ∀ i, IsAlmostIso p (FunctorExtGroup.sum (ZZ _) (onE hX (TiltModTFunctor p)) ℕ i)) (D : CompatibleComparisonMaps hX) (hD : U1 p D) (i : ℕ) :
    IsAlmostIso p (D.A i 1) := by
  obtain ⟨r, g, h₁, h₂, h₃⟩ := basis hX hA i
  obtain ⟨U, hU⟩ := (Pf.O p).amaxQuotientMk_surjective 1 ((Pf.O p).ev1 X)
  let Ψs : FunctorExtGroup (ZZ _) (onE hX (TiltModTFunctor p) ⋙ sf (Ainf p) ℕ) i →ₛₗ[algebraMap (Ainf p) (AmaxRing p)] MM hX i 1 :=
    FunctorExtGroup.semilinearMap₂ (ΨE hX) (ΨE_semi hX)
  have hb : Bijective Ψs := post_bij (ΨE hX) i
  have e₁ : vE hX ≫ ψE hX = D.u 1 := NatTrans.ext (funext fun c => AddCommGrpCat.ext fun x =>
    ULift.ext _ _ (Eq.trans (evalAmaxModP_C c.1.toPf _) (hD c x.down).symm))
  have e₂ : ∀ j, (ab (Ainf p)).map (finsuppInclusion (onE hX (TiltModTFunctor p)) j) ≫ ΨE hX =
      ψE hX ≫ (ab (AmaxRing p)).map (U ^ j • 𝟙 _) := fun j => NatTrans.ext (funext fun c => AddCommGrpCat.ext fun x =>
    ULift.ext _ _ ((Ψ_single c.1.toPf j x.down).trans (ψ_pow c.1.toPf hU j x.down)))
  refine core (zModPow_cohomology_p_pow_smul hX i 1) (amaxModPow_cohomology_p_pow_smul i 1) (D.U i 1) (V hX i) (FunctorExtGroup.semilinearMap₂ (ψE hX) (ψE_semi hX))
    (fun x => (post_post x _ _).trans (congrArg (fun w => Ext.comp x (Ext.mk₀ w) (add_zero i)) e₁)) hU
    (Ψs.toAddMonoidHom.comp (FunctorExtGroup.sum (ZZ _) (onE hX (TiltModTFunctor p)) ℕ i).toAddMonoidHom) (fun j y => ?_)
    (fun x hx y hy => (hS i x hx).1 y (hb.1 (hy.trans (map_zero Ψs).symm))) (fun x hx z => ?_) g h₁ h₂ h₃
  · refine (congrArg Ψs (Finsupp.lsum_single (Ainf p) (fun j => FunctorExtGroup.map (finsuppInclusion (onE hX (TiltModTFunctor p)) j)) j y)).trans ?_
    exact (post_post y _ _).trans ((congrArg (fun w => Ext.comp y (Ext.mk₀ w) (add_zero i)) (e₂ j)).trans
      (post_post y _ _).symm)
  · obtain ⟨z, rfl⟩ := hb.2 z
    obtain ⟨y, hy⟩ := (hS i x hx).2 z
    exact ⟨y, (congrArg Ψs hy).trans (Ψs.map_smulₛₗ _ _)⟩
end
end PerfectRingCohomology.AlmostBasis
theorem PerfectRingCohomology.Q.primitiveComparisonModP_holds (p : ℕ) [Fact p.Prime] : PerfectRingCohomology.Q.PrimitiveComparisonModP p := fun ι _ f d hb hS h D hD => by
  obtain ⟨h₀, u, hu, hB⟩ := PerfectRingCohomology.Q.cov (p := p) ι f d hb hS
  exact PerfectRingCohomology.AlmostBasis.base _ (h ι f d hb hS) (PerfectRingCohomology.Q.sum' _ h₀ u hu hB _ _ (PerfectRingCohomology.good_sum.good _ PerfectRingCohomology.E.good_modT_finsupp) ℕ
    (PerfectRingCohomology.E.good_modT_finsupp ℕ)) D hD
