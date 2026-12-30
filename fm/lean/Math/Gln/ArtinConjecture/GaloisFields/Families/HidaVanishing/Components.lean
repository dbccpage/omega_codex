import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.TensorPointExt
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckePointLift
open ArtinGalois.Fam ArtinGaloisProofs.F8F_rec ArtinGaloisProofs.AnchorFamilyExistence
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem main [CanP] (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h61 : OccurringPointsClosed) (h64 : SimplePointIdealCorollary)
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor C.loci φ0) (b : FiniteOrderDiamondBase D c)
    (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x)
    (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (hfu : ∀ f', b.IsTo f' → f' = f)
    (Z : Over b 𝓕.A) (hZ : 𝓕.IsGoodComponent Z) (y : Z.bar →+* Ql B.p)
    (hyg : C.Good (y.comp (Z.bT.comp 𝓕.π))) (s : bT D c)
    (hsep : ∀ y' : bT D c →+* Ql B.p, C.OccursInDegree D.β y' →
      (∀ f, b.IsTo f → ∀ u z, IsLimS D c u z → y' (levelwiseAlgebraMap D c u) = y (Z.bB (f z))) →
      y' s = y (Z.bT (𝓕.π s)) → y' = y.comp (Z.bT.comp 𝓕.π)) :
    ∃ (Q : Polynomial (WeightIwasawaAlgebra D b.c')) (h : WeightIwasawaAlgebra D b.c'), h ≠ 0 ∧ (Q.map (y.comp Z.bB)).eval (y (Z.bT (𝓕.π s))) ≠ 0 ∧
      ∀ x' : WeightIwasawaAlgebra D b.c' →+* Ql B.p, ArtinGalois.Fam.HidaVanishing.IsArithmeticPoint x' → x' h ≠ 0 → ∀ y'' : bT D c →+* Ql B.p, C.OccursInDegree D.β y'' →
        ArtinGalois.Fam.HidaVanishing.AboveB b x' y'' →
        (Q.map x').eval (y'' s) = 0 ∨
          ∃ z : Z.Z →+* Ql B.p, z.comp (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z) = x' ∧ z.comp (Z.ρ.comp 𝓕.π) = y'' := by
  classical
  let bB : Bse D c := limitFamilyBase b f hf l hl
  let aT : WeightIwasawaAlgebra D b.c' →+* bB.T := algebraMap bB.A bB.T
  have hfin : Module.Finite bB.A (bB.X C) := by
    have := ArtinGaloisProofs.f6_64.familyBase_isNormalCompleteNoetherianLocal bB
    exact ArtinGaloisProofs.f6_64.x_finite bB C hC
  have hnoe : IsNoetherianRing (bB.X C) := by
    have := ArtinGaloisProofs.f6_64.familyBase_isNormalCompleteNoetherianLocal bB
    exact .of_finite bB.A _
  have : Nontrivial (WeightIwasawaAlgebra D b.c') := (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z).domain_nontrivial
  obtain ⟨Φ, hΦa, hΦi⟩ := lift_base bB (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z) (Z.ρ.comp 𝓕.π) fun u => by
    show Z.ρ (𝓕.π (levelwiseAlgebraMap D c u)) = algebraMap (WeightIwasawaAlgebra D b.c') Z.Z (f (l u))
    rw [𝓕.compat u (l u) ((hl u _).2 rfl)]
    exact hZ.1 f hf (l u)
  have hΦinj : Function.Injective (Φ.comp (algebraMap bB.A bB.T)) := fun u v h =>
    Z.inj ((hΦa u).symm.trans (h.trans (hΦa v)))
  have hgZ : C.Good ((algebraMap Z.Z (FractionRing Z.Z)).comp (Z.ρ.comp 𝓕.π)) := hZ.2
  have hgen : C.Good (((algebraMap Z.Z (FractionRing Z.Z)).comp Φ).comp bB.incl) := by
    convert hgZ using 1
    refine RingHom.ext fun t => ?_
    show algebraMap Z.Z (FractionRing Z.Z) (Φ (bB.incl t)) = algebraMap Z.Z (FractionRing Z.Z) (Z.ρ (𝓕.π t))
    rw [hΦi]; rfl
  have hmin : RingHom.ker Φ ∈ (bB.OccurringPointsIdeal C).minimalPrimes := min_of_good hC h64 bB Φ hΦinj hgen
  have hΦs : Function.Surjective Φ := by
    intro w
    have hw : w ∈ Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range Z.ρ) := by rw [Z.gen]; exact Algebra.mem_top
    induction hw using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := 𝓕.surj a
      exact ⟨bB.incl t, hΦi t⟩
    | algebraMap r => exact ⟨algebraMap bB.A bB.T r, hΦa r⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u * v, map_mul _ _ _⟩
  let yX : bB.T →+* Ql B.p := (y.comp (algebraMap Z.Z Z.bar)).comp Φ
  have hyXi : yX.comp bB.incl = y.comp (Z.bT.comp 𝓕.π) := RingHom.ext fun t => by
    show y (algebraMap Z.Z Z.bar (Φ (bB.incl t))) = y (algebraMap Z.Z Z.bar (Z.ρ (𝓕.π t)))
    rw [hΦi]; rfl
  have hyXa : ∀ a, yX (algebraMap bB.A bB.T a) = y (Z.bB a) := fun a =>
    congrArg (fun w => y (algebraMap Z.Z Z.bar w)) (hΦa a)
  obtain ⟨Q0, -, huq⟩ := (h64 B D c H C hC C.EisensteinClosureIdeal bB).1 (Ql B.p) yX (by rw [hyXi]; exact goodAwayFromIdeal_of_good C _ hyg)
  have huniq : ∀ P ∈ (bB.OccurringPointsIdeal C).minimalPrimes, P ≤ RingHom.ker yX → P = RingHom.ker Φ := fun P hP hPle =>
    (huq P ⟨hP, hPle⟩).trans (huq _ ⟨hmin, fun a ha => RingHom.mem_ker.2 (by
      show y (algebraMap Z.Z Z.bar (Φ a)) = 0
      rw [RingHom.mem_ker.1 ha, map_zero, map_zero])⟩).symm
  have hint : ∀ P : Ideal bB.T, bB.OccurringPointsIdeal C ≤ P → ((Ideal.Quotient.mk P).comp (algebraMap bB.A bB.T)).IsIntegral := by
    intro P hP
    let g : bB.X C →+* bB.T ⧸ P :=
      Ideal.Quotient.lift (bB.OccurringPointsIdeal C) (Ideal.Quotient.mk P) fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (hP ha)
    have hg : Function.Surjective g :=
      Ideal.Quotient.lift_surjective_of_surjective _ _ Ideal.Quotient.mk_surjective
    have e : (Ideal.Quotient.mk P).comp (algebraMap bB.A bB.T) = g.comp (algebraMap bB.A (bB.X C)) :=
      RingHom.ext fun a => rfl
    rw [e]
    exact ((RingHom.Finite.of_surjective g hg).comp (RingHom.finite_algebraMap.2 hfin)).to_isIntegral
  have key : ∀ P ∈ (bB.OccurringPointsIdeal C).minimalPrimes, P ≠ RingHom.ker Φ → ∃ g : Polynomial (WeightIwasawaAlgebra D b.c'),
      g.eval₂ aT (bB.incl s) ∈ P ∧ (g.map (y.comp Z.bB)).eval (y (Z.bT (𝓕.π s))) ≠ 0 := by
    intro P hP hne
    have := hP.1.1
    by_contra hcon
    push Not at hcon
    let ev : Polynomial (WeightIwasawaAlgebra D b.c') →+* Ql B.p := Polynomial.eval₂RingHom (y.comp Z.bB) (y (Z.bT (𝓕.π s)))
    obtain ⟨x, hxa, hxt⟩ := exists_pt ((Ideal.Quotient.mk P).comp aT)
      (Ideal.Quotient.mk P (bB.incl s)) (hint P hP.1.2) ev fun g hg => by
        have h1 : Ideal.Quotient.mk P (g.eval₂ aT (bB.incl s)) = 0 := by
          rw [Polynomial.hom_eval₂]; exact hg
        have h2 := hcon g (Ideal.Quotient.eq_zero_iff_mem.1 h1)
        exact (Polynomial.eval_map (p := g) (f := y.comp Z.bB) (y (Z.bT (𝓕.π s)))).symm.trans h2
    let y' : bB.T →+* Ql B.p := x.comp (Ideal.Quotient.mk P)
    have hy'a : ∀ a, y' (algebraMap bB.A bB.T a) = y (Z.bB a) := fun a => by
      have := RingHom.congr_fun hxa a
      exact this.trans (Polynomial.eval₂_C _ _)
    have hy's : y' (bB.incl s) = y (Z.bT (𝓕.π s)) := by
      exact hxt.trans (Polynomial.eval₂_X _ _)
    have hocc : C.OccursInDegree D.β (y'.comp bB.incl) := occurs_of_supportIdeal_le_ker C h61 hC bB y' fun a ha =>
      RingHom.mem_ker.2 (by
        show x (Ideal.Quotient.mk P a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (hP.1.2 ha), map_zero])
    have heq := hsep (y'.comp bB.incl) hocc (fun f' hf' u z hz => by
      rw [hfu f' hf', ← (hl u z).1 hz]
      show y' (bB.incl (levelwiseAlgebraMap D c u)) = _
      rw [incl_levelwiseAlgebraMap₂, hy'a]; rfl) hy's
    have hyy : y' = yX := T_ext bB y' yX (fun a => (hy'a a).trans (hyXa a).symm)
      (fun t => (RingHom.congr_fun heq t).trans (RingHom.congr_fun hyXi t).symm)
    apply hne
    apply huniq P hP
    intro a ha
    rw [← hyy]
    exact RingHom.mem_ker.2 (by
      show x (Ideal.Quotient.mk P a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero])
  have hfs : (bB.OccurringPointsIdeal C).minimalPrimes.Finite := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact (minimalPrimes.finite_of_isNoetherianRing _).image _
  choose! g hgP hgev using key
  let S := hfs.toFinset.erase (RingHom.ker Φ)
  refine ⟨∏ P ∈ S, g P, 1, one_ne_zero, ?_, ?_⟩
  · rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun P hP => ?_
    obtain ⟨hne, hP'⟩ := Finset.mem_erase.1 hP
    exact hgev P (hfs.mem_toFinset.1 hP') hne
  · intro x' _ _ y'' hocc habove
    obtain ⟨Ψ, hΨa, hΨi⟩ := lift_base bB x' y'' fun u => habove f hf u (l u) ((hl u _).2 rfl)
    have hΨc : Ψ.comp bB.incl = y'' := RingHom.ext hΨi
    have := RingHom.ker_isPrime Ψ
    have hX : bB.OccurringPointsIdeal C ≤ RingHom.ker Ψ := sInf_le ⟨Ql B.p, inferInstance, Ψ, rfl, by rw [hΨc]; exact hocc⟩
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le hX
    by_cases hPK : P = RingHom.ker Φ
    · right
      have hle : RingHom.ker Φ ≤ RingHom.ker Ψ := by rw [← hPK]; exact hPle
      refine ⟨Φ.liftOfSurjective hΦs ⟨Ψ, hle⟩, RingHom.ext fun a => ?_, RingHom.ext fun t => ?_⟩
      · show Φ.liftOfSurjective hΦs ⟨Ψ, hle⟩ (algebraMap _ Z.Z a) = x' a
        have e1 : Φ.liftOfSurjective hΦs ⟨Ψ, hle⟩ (Φ (algebraMap bB.A bB.T a)) = Ψ (algebraMap bB.A bB.T a) :=
          RingHom.liftOfSurjective_comp_apply (f := Φ) hΦs ⟨Ψ, hle⟩ _
        rw [hΦa a] at e1
        exact e1.trans (hΨa a)
      · show Φ.liftOfSurjective hΦs ⟨Ψ, hle⟩ (Z.ρ (𝓕.π t)) = y'' t
        have e1 : Φ.liftOfSurjective hΦs ⟨Ψ, hle⟩ (Φ (bB.incl t)) = Ψ (bB.incl t) :=
          RingHom.liftOfSurjective_comp_apply (f := Φ) hΦs ⟨Ψ, hle⟩ _
        rw [hΦi t] at e1
        exact e1.trans (hΨi t)
    · left
      have hmem : P ∈ S := Finset.mem_erase.2 ⟨hPK, hfs.mem_toFinset.2 hP⟩
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero hmem ?_
      have h0 := hPle (hgP P hP hPK)
      rw [RingHom.mem_ker, Polynomial.hom_eval₂] at h0
      rw [Polynomial.eval_map, ← hΨi s, show x' = Ψ.comp aT from (RingHom.ext hΨa).symm]
      exact h0

end ArtinGaloisProofs.HeckePointLift
