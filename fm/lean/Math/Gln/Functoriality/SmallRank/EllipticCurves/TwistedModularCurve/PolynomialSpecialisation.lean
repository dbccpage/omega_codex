import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
section
open Polynomial EllipticTateModule
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory.TwistedCurvePlaneModel

lemma descent {F Fb : Type} [Field F] [CharZero F] [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
    (P : Fb[X][Y]) (h : ∀ σ : Fb ≃ₐ[F] Fb, P.map (mapRingHom (σ : Fb →+* Fb)) = P) :
    ∃ Q : F[X][Y], Q.map (mapRingHom (algebraMap F Fb)) = P := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro n
  have : P.coeff n ∈ lifts (algebraMap F Fb) := by
    rw [lifts_iff_coeff_lifts]
    intro m
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have := congrArg (fun Q : Fb[X][Y] => (Q.coeff n).coeff m) (h σ)
    simpa using this
  obtain ⟨q, hq⟩ := (mem_lifts _).1 this
  exact ⟨q, hq⟩

section place
variable {K : Type} [Field K] {a : K} (p : PlaceOverPoint₂ a)

lemma vle {z : AlgClosureRatFunc K} (hz : z ∈ p.O) : p.O.valuation z ≤ 1 := (p.O.valuation_le_one_iff z).2 hz

def ph : p.O →+* K where
  toFun z := p.π z
  map_one' := p.rd.one
  map_mul' x y := p.rd.mul _ _ (vle p x.2) (vle p y.2)
  map_zero' := (p.rd.ker 0 (by simp)).2 (by simp)
  map_add' x y := p.rd.add _ _ (vle p x.2) (vle p y.2)

def pin : K[X] →+* p.O := (algebraMap K[X] (AlgClosureRatFunc K)).codRestrict p.O (fun q => (p.pol q).1)

lemma ph_comp_pin_eq_evalRingHom : (ph p).comp (pin p) = evalRingHom a := RingHom.ext fun q => (p.pol q).2

lemma sub_pin : p.O.subtype.comp (pin p) = algebraMap K[X] (AlgClosureRatFunc K) := RingHom.ext fun _ => rfl

lemma spec_prod {T : Type} [Fintype T] (y : T → AlgClosureRatFunc K) (hy : ∀ t, y t ∈ p.O) (P : K[X][Y])
    (hP : P.map (algebraMap K[X] (AlgClosureRatFunc K)) = ∏ t, (X - C (y t))) :
    P.map (evalRingHom a) = ∏ t, (X - C (p.π (y t))) := by
  have h1 : P.map (pin p) = ∏ t, (X - C (⟨y t, hy t⟩ : p.O)) := by
    apply map_injective p.O.subtype Subtype.val_injective
    rw [map_map, sub_pin, hP, Polynomial.map_prod]
    simp
  rw [← ph_comp_pin_eq_evalRingHom p, ← map_map, h1, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  rfl

lemma spec_root {z : AlgClosureRatFunc K} (hz : z ∈ p.O) (P : K[X][Y]) (h : aeval z P = 0) :
    (P.map (evalRingHom a)).eval (p.π z) = 0 := by
  have h1 : P.eval₂ (pin p) ⟨z, hz⟩ = 0 := by
    apply Subtype.val_injective
    have := hom_eval₂ P (pin p) p.O.subtype ⟨z, hz⟩
    rw [sub_pin] at this
    exact this.trans h
  have := hom_eval₂ P (pin p) (ph p) ⟨z, hz⟩
  rw [h1, map_zero, ph_comp_pin_eq_evalRingHom] at this
  rw [eval_map]
  exact this.symm

lemma pi_sum {M : Type} [Fintype M] (c : M → K) (w : M → AlgClosureRatFunc K) (hw : ∀ m, w m ∈ p.O) :
    (∑ m, algebraMap K[X] (AlgClosureRatFunc K) (C (c m)) * w m) ∈ p.O ∧
    p.π (∑ m, algebraMap K[X] (AlgClosureRatFunc K) (C (c m)) * w m) = ∑ m, c m * p.π (w m) := by
  have e : (∑ m, algebraMap K[X] (AlgClosureRatFunc K) (C (c m)) * w m) =
      ((∑ m, pin p (C (c m)) * ⟨w m, hw m⟩ : p.O) : AlgClosureRatFunc K) := by
    rw [← p.O.subtype_apply, map_sum]
    rfl
  rw [e]
  refine ⟨SetLike.coe_mem _, ?_⟩
  change ph p _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, ← RingHom.comp_apply, ph_comp_pin_eq_evalRingHom]
  simp only [coe_evalRingHom, eval_C]
  rfl

lemma valuation_natCast_eq_one₄ [CharZero K] {n : ℕ} (hn : n ≠ 0) : p.O.valuation (n : AlgClosureRatFunc K) = 1 := by
  have h := p.pol (n : K[X])
  rw [map_natCast] at h
  have h1 := vle p h.1
  refine le_antisymm h1 (not_lt.1 fun h2 => ?_)
  have := (p.rd.ker _ h1).2 h2
  rw [h.2] at this
  simp at this
  exact hn this
end place

section roots
variable {K T : Type} [Field K] [Fintype T] (w : T → K)

lemma der_eval (b : K) : (derivative (∏ t, (X - C (w t)))).eval b =
    ∑ s, ∏ t ∈ Finset.univ.erase s, (b - w t) := by
  rw [derivative_prod_finset]
  simp [eval_finsetSum, eval_prod]

lemma simple_unique {b : K} (h0 : (∏ t, (X - C (w t))).eval b = 0)
    (h1 : (derivative (∏ t, (X - C (w t)))).eval b ≠ 0) : ∃ t, w t = b ∧ ∀ s, w s = b → s = t := by
  rw [eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨t, -, ht⟩ := h0
  have ht : w t = b := by
    simp only [eval_sub, eval_X, eval_C] at ht
    exact (sub_eq_zero.1 ht).symm
  refine ⟨t, ht, fun s hs => ?_⟩
  by_contra hne
  apply h1
  rw [der_eval]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = t
  · exact Finset.prod_eq_zero (i := s) (by simp [hu, hne]) (by simp [hs])
  · exact Finset.prod_eq_zero (i := t) (by simp [Ne.symm hu]) (by simp [ht])

lemma simple_of_inj (hw : Function.Injective w) (t : T) :
    (derivative (∏ t, (X - C (w t)))).eval (w t) ≠ 0 := by
  rw [der_eval, Finset.sum_eq_single t]
  · rw [Finset.prod_ne_zero_iff]
    intro s hs
    exact sub_ne_zero.2 fun e => (Finset.mem_erase.1 hs).1 (hw e).symm
  · intro u _ hu
    exact Finset.prod_eq_zero (i := t) (by simp [Ne.symm hu]) (by simp)
  · simp

lemma prod_stable (hw : Function.Injective w) (g : K →+* K) (hg : ∀ t, ∃ s, w s = g (w t)) :
    (∏ t, (X - C (w t))).map g = ∏ t, (X - C (w t)) := by
  choose e he using hg
  have hi : Function.Injective e := fun s t h => hw (g.injective (by rw [← he, ← he, h]))
  rw [Polynomial.map_prod]
  refine Fintype.prod_bijective e (Finite.injective_iff_bijective.1 hi) _ _ fun t => ?_
  simp [he]
end roots

lemma bivariateEval_eq_eval_map_evalRingHom {F k : Type} [Field F] [Field k] [Algebra F k] (Φ : F[X][Y]) (a b : k) :
    ev2 Φ a b = ((Φ.map (mapRingHom (algebraMap F k))).map (evalRingHom a)).eval b := by
  rw [map_evalRingHom_eval]; rfl

lemma main {F Fb : Type} [Field F] [CharZero F] [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
    (placeExtension_holds : T.PlacesDetectIntegrality) {T : Type} [Fintype T] (y : T → AlgClosureRatFunc Fb) (hy : Function.Injective y)
    (hO : ∀ (a : Fb) (p : PlaceOverPoint₂ a) t, y t ∈ p.O) (t₀ : T)
    (hG : ∀ h, Geo h → ∀ t, ∃ s, y s = h (y t))
    (hσ : ∀ σ : Fb ≃ₐ[F] Fb, ∃ g : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb,
      (∀ q, g (algebraMap Fb[X] (AlgClosureRatFunc Fb) q) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (σ : Fb →+* Fb))) ∧
      (∀ t, ∃ s, y s = g (y t)) ∧ ∃ h, Geo h ∧ h (y t₀) = g (y t₀)) :
    ∃ Φ Ψ : F[X][Y], Φ.Monic ∧ Irreducible (Φ.map (mapRingHom (algebraMap F Fb))) ∧ Φ ∣ Ψ ∧
      ∀ (a : Fb) (p : PlaceOverPoint₂ a), (∀ b, ev2 Φ a b = 0 → ev2 (derivative Ψ) a b ≠ 0 →
        ∃ t, p.π (y t) = b ∧ ∀ s, p.π (y s) = b → s = t) ∧
      (Function.Injective (fun t => p.π (y t)) → ∀ t, ev2 (derivative Ψ) a (p.π (y t)) ≠ 0) ∧
      ∀ t, (∃ h, Geo h ∧ y t = h (y t₀)) → ev2 Φ a (p.π (y t)) = 0 := by
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  obtain ⟨-, hint, hinv, -⟩ := placeExtension_holds Fb
  have hyi : ∀ t, IsIntegral Fb[X] (y t) := fun t => hint _ fun a p => hO a p t
  have hι : Function.Injective (algebraMap Fb[X] (AlgClosureRatFunc Fb)) := by
    rw [IsScalarTower.algebraMap_eq Fb[X] (FractionRing Fb[X]) (AlgClosureRatFunc Fb)]
    exact (algebraMap (FractionRing Fb[X]) (AlgClosureRatFunc Fb)).injective.comp (IsFractionRing.injective _ _)
  have : Module.IsTorsionFree Fb[X] (AlgClosureRatFunc Fb) := Module.isTorsionFree_iff_algebraMap_injective.2 hι
  obtain ⟨P, hP⟩ : ∃ P : Fb[X][Y], P.map (algebraMap Fb[X] (AlgClosureRatFunc Fb)) = ∏ t, (X - C (y t)) := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro n
    apply hinv
    · have : (∏ t, (X - C (y t))) = (∏ t, (X - C (⟨y t, hyi t⟩ : integralClosure Fb[X] (AlgClosureRatFunc Fb)))).map
          (integralClosure Fb[X] (AlgClosureRatFunc Fb)).val.toRingHom := by
        rw [Polynomial.map_prod]; simp
      rw [this, coeff_map]
      exact Subtype.property _
    · intro h hh
      have := congrArg (fun Q => coeff Q n) (prod_stable y hy (h : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (hG h hh))
      simp only [coeff_map] at this
      exact this
  have hroot : ∀ (Q : Fb[X][Y]) (h : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb), Geo h → ∀ z, aeval (h z) Q = h (aeval z Q) := by
    intro Q h hh z
    have := hom_eval₂ Q (algebraMap Fb[X] (AlgClosureRatFunc Fb)) (h : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) z
    rw [show (h : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (algebraMap Fb[X] (AlgClosureRatFunc Fb)) = algebraMap Fb[X] (AlgClosureRatFunc Fb) from
      RingHom.ext hh] at this
    exact this.symm
  have hm := minpoly.monic (hyi t₀)
  obtain ⟨Ψ, hΨ⟩ := descent (F := F) P (by
    intro σ
    obtain ⟨g, hg, hs, -⟩ := hσ σ
    apply map_injective _ hι
    rw [map_map, show (algebraMap Fb[X] (AlgClosureRatFunc Fb)).comp (mapRingHom (σ : Fb →+* Fb)) =
      (g : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (algebraMap Fb[X] (AlgClosureRatFunc Fb)) from RingHom.ext fun q => (hg q).symm,
      ← map_map, hP]
    exact prod_stable y hy _ hs)
  obtain ⟨Φ, hΦ⟩ := descent (F := F) (minpoly Fb[X] (y t₀)) (by
    intro σ
    obtain ⟨g, hg, -, h, hh, he⟩ := hσ σ
    have h0 : aeval (y t₀) ((minpoly Fb[X] (y t₀)).map (mapRingHom (σ : Fb →+* Fb))) = 0 := by
      apply h.injective
      rw [← hroot _ h hh, he, map_zero, aeval_def, eval₂_map,
        show (algebraMap Fb[X] (AlgClosureRatFunc Fb)).comp (mapRingHom (σ : Fb →+* Fb)) =
          (g : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (algebraMap Fb[X] (AlgClosureRatFunc Fb)) from RingHom.ext fun q => (hg q).symm]
      have := hom_eval₂ (minpoly Fb[X] (y t₀)) (algebraMap Fb[X] (AlgClosureRatFunc Fb)) (g : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (y t₀)
      rw [← aeval_def, minpoly.aeval, map_zero] at this
      exact this.symm
    exact eq_of_monic_of_dvd_of_natDegree_le hm (hm.map _)
      (minpoly.isIntegrallyClosed_dvd (hyi t₀) h0) natDegree_map_le)
  have hj : Function.Injective (mapRingHom (algebraMap F Fb)) := map_injective _ (algebraMap F Fb).injective
  have hΦm : Φ.Monic := monic_of_injective hj (hΦ ▸ hm)
  have hd : Φ ∣ Ψ := by
    rw [← Polynomial.map_dvd_map _ hj hΦm, hΦ, hΨ]
    apply minpoly.isIntegrallyClosed_dvd (hyi t₀)
    rw [aeval_def, ← eval_map, hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp)
  refine ⟨Φ, Ψ, hΦm, hΦ ▸ minpoly.irreducible (hyi t₀), hd, fun a p => ?_⟩
  have hs := spec_prod p y (hO a p) P hP
  have hD : ∀ b, ev2 (derivative Ψ) a b = (derivative (∏ t, (X - C (p.π (y t))))).eval b := by
    intro b
    rw [bivariateEval_eq_eval_map_evalRingHom, ← derivative_map, ← derivative_map, hΨ, hs]
  refine ⟨fun b h0 h1 => simple_unique (fun t => p.π (y t)) ?_ (hD b ▸ h1), fun hi t => ?_, ?_⟩
  · obtain ⟨Q, rfl⟩ := hd
    rw [← hs, ← hΨ, Polynomial.map_mul, Polynomial.map_mul, eval_mul, ← bivariateEval_eq_eval_map_evalRingHom, h0, zero_mul]
  · rw [hD]
    exact simple_of_inj (fun t => p.π (y t)) hi t
  · rintro t ⟨h, hh, he⟩
    rw [bivariateEval_eq_eval_map_evalRingHom, hΦ]
    apply spec_root p (hO a p t)
    rw [he, hroot _ h hh, minpoly.aeval, map_zero]
end MoretBaillyTheory.TwistedCurvePlaneModel
end
end
section
open Polynomial EllipticTateModule
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
namespace PolynomialSpecialisation
open TwistedCurveLocalPoints

theorem map_evalRingHom_eq_specialisation {F : Type} [Field F] (Fb : Type) [Field Fb] [Algebra F Fb] (W : WeierstrassCurve F[X]) (t : F) :
    (W.map (evalRingHom t)).map (algebraMap F Fb) = spc Fb W (algebraMap F Fb t) := by
  rw [WeierstrassCurve.map_map, spc]
  congr 1
  refine RingHom.ext fun p => ?_
  simp [eval₂_at_apply]

theorem core (mb : MoretBaillyPop) (gi : T.GeometricIrreducibilityAndFamily) (poly : T.TwistedPlaneModelStrong)
    (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
    (S : Type) [Finite S] [Nonempty S] (k : S → Type) [∀ v, NontriviallyNormedField (k v)] [∀ v, ProperSpace (k v)]
    [∀ v, Algebra F (k v)] (Ω : S → Type) [∀ v, Field (Ω v)] [∀ v, Algebra (k v) (Ω v)] (j : ∀ v, Fb →+* Ω v)
    (D : S → Set (Fb ≃ₐ[F] Fb)) (hI : ¬ IsSquare (-1 : F))
    (hd : DenseRange (fun (x : F) (v : S) => algebraMap F (k v) x))
    (hj : ∀ v x, j v (algebraMap F Fb x) = algebraMap (k v) (Ω v) (algebraMap F (k v) x))
    (hinv : ∀ v x, (∀ σ ∈ D v, σ x = x) → j v x ∈ Set.range (algebraMap (k v) (Ω v)))
    (W : WeierstrassCurve F[X]) (hfam : Fam W) (h2 : (spc Fb W 2).Δ ≠ 0) 
    (τ : S → F) (h3 : ∀ v, (spc Fb W (algebraMap F Fb (τ v))).Δ ≠ 0)
    (l : Fin 2 → ℕ) (ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod (l i))) (lev : Lev F Fb l ρ)
    (β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W 2)) (hB : ∀ i, IsTorsionBasis₂ _ _ (β i))
    (hdet : ∀ i (σ : Fb ≃ₐ[F] Fb) M, Eqv _ (β i) 1 σ M → M.det = (ρ i σ).val.det) (S₀ : Set S)
    (hS : ∀ v ∈ S₀, ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (l i)), g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ (β i) g σ (ρ i σ).val)
    (hN : ∀ v ∉ S₀, ∀ i (β₁ : (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W (algebraMap F Fb (τ v)))), IsTorsionBasis₂ _ _ β₁ →
      ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (l i)), g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ β₁ g σ (ρ i σ).val)
    (U : ∀ v, Set (k v × k v × k v)) (hUo : ∀ v, IsOpen (U v))
    (hU2 : ∀ v ∈ S₀, (algebraMap F (k v) (W.a₂.eval 2), algebraMap F (k v) (W.a₄.eval 2),
      algebraMap F (k v) (W.a₆.eval 2)) ∈ U v)
    (hU3 : ∀ v ∉ S₀, (algebraMap F (k v) (W.a₂.eval (τ v)), algebraMap F (k v) (W.a₄.eval (τ v)),
      algebraMap F (k v) (W.a₆.eval (τ v))) ∈ U v) :
    ∃ (N : IntermediateField F Fb) (A : WeierstrassCurve Fb), FiniteDimensional F N ∧ Normal F N ∧
    (∀ v, ∀ x ∈ N, j v x ∈ Set.range (algebraMap (k v) (Ω v))) ∧
    A.a₁ = 0 ∧ A.a₃ = 0 ∧ A.Δ ≠ 0 ∧ A.a₂ ∈ N ∧ A.a₄ ∈ N ∧ A.a₆ ∈ N ∧
    (∀ i, ∃ α : (Fin 2 → ZMod (l i)) →+ Pt A, IsTorsionBasis₂ A _ α ∧ ∀ σ ∈ N.fixingSubgroup, Eqv A α 1 σ (ρ i σ).val) ∧
    ∀ v (σ : Fb ≃ₐ[F] Fb), ∃ p ∈ U v, j v (σ A.a₂) = algebraMap _ _ p.1 ∧ j v (σ A.a₄) = algebraMap _ _ p.2.1 ∧
      j v (σ A.a₆) = algebraMap _ _ p.2.2 := by
  obtain ⟨Φ, Ψ, hm, hirr, hdiv, hA, hb2, hb3⟩ := poly F Fb W hI hfam h2 S τ h3 l ρ lev β hB hdet
  have t2 : algebraMap F Fb 2 = 2 := map_ofNat _ 2
  have hpts : ∀ v, ∃ p ∈ PlaneOpenSet (algebraMap F (k v)) W Ψ (U v),
      (Φ.map (mapRingHom (algebraMap F (k v)))).evalEval p.1 p.2 = 0 ∧
      (derivative (Φ.map (mapRingHom (algebraMap F (k v))))).evalEval p.1 p.2 ≠ 0 := by
    intro v
    by_cases hv : v ∈ S₀
    · choose g hg1 hg2 using hS v hv
      obtain ⟨b, e0, e1, e2⟩ := hb2 g hg1
      obtain ⟨bv, hbv⟩ := hinv v b (fun σ hσ => e2 σ (fun i => hg2 i σ hσ))
      exact local_pt (j v) (hj v) W Φ Ψ hdiv (U v) 2 b bv hbv.symm (by rw [t2]; exact e0) (by rw [t2]; exact e1)
        (by rw [t2]; exact h2) (hU2 v hv)
    · obtain ⟨β₁, hβ₁, hb3v⟩ := hb3 v
      choose g hg1 hg2 using fun i => hN v hv i (β₁ i) (hβ₁ i)
      obtain ⟨b, e0, e1, e2⟩ := hb3v g hg1
      obtain ⟨bv, hbv⟩ := hinv v b (fun σ hσ => e2 σ (fun i => hg2 i σ hσ))
      exact local_pt (j v) (hj v) W Φ Ψ hdiv (U v) (τ v) b bv hbv.symm e0 e1 (h3 v) (hU3 v hv)
  obtain ⟨a, b, hab, hc⟩ := mb F Fb S k hd Φ hm (fun v => gi.1 F Fb Φ hm hirr (k v))
    (fun v => PlaneOpenSet (algebraMap F (k v)) W Ψ (U v)) (fun v => isOpen_planeOpenSet _ W Ψ (hUo v)) hpts
  have hjr : ∀ v, (j v).comp (algebraMap F Fb) = (algebraMap (k v) (Ω v)).comp (algebraMap F (k v)) :=
    fun v => RingHom.ext (hj v)
  have hjs : ∀ v (τ : Fb ≃ₐ[F] Fb), ((j v).comp (τ : Fb →+* Fb)).comp (algebraMap F Fb) =
      (algebraMap (k v) (Ω v)).comp (algebraMap F (k v)) := fun v τ => RingHom.ext fun x => by simp [hj]
  have conj : ∀ v (τ : Fb ≃ₐ[F] Fb), ∃ p ∈ PlaneOpenSet (algebraMap F (k v)) W Ψ (U v),
      j v (τ a) = algebraMap (k v) (Ω v) p.1 ∧ j v (τ b) = algebraMap (k v) (Ω v) p.2 := fun v τ =>
    hc v (Ω v) ((j v).comp (τ : Fb →+* Fb)) (fun x => RingHom.congr_fun (hjs v τ) x)
  obtain ⟨N, hfd, hnm, haN, hbN, hNle⟩ := exists_normal (F := F) a b
  have hcoef : ∀ p : F[X], eval₂ (algebraMap F Fb) a p ∈ N := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simp
    | add p q hp hq => simpa [eval₂_add] using N.add_mem hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, eval₂_mul, eval₂_X]
      exact N.mul_mem h haN
  obtain ⟨v₀⟩ := ‹Nonempty S›
  obtain ⟨p₀, hp₀, q1, q2⟩ := hc v₀ (Ω v₀) (j v₀) (hj v₀)
  have hD : (spc Fb W a).Δ ≠ 0 := by
    rw [spc, WeierstrassCurve.map_Δ]
    intro h
    apply hp₀.2.1
    apply (algebraMap (k v₀) (Ω v₀)).injective
    rw [← bridge1 _ _ (j v₀) _ (hjr v₀) W.Δ q1, map_zero]
    have h' : eval₂ (algebraMap F Fb) a W.Δ = 0 := h
    rw [h', map_zero]
  have hP : ev2 (derivative Ψ) a b ≠ 0 := by
    intro h
    apply hp₀.2.2
    apply (algebraMap (k v₀) (Ω v₀)).injective
    rw [← bridge _ _ (j v₀) _ (hjr v₀) (derivative Ψ) q1 q2, map_zero]
    have h' : ev (algebraMap F Fb) (derivative Ψ) a b = 0 := h
    rw [h', map_zero]
  refine ⟨N, spc Fb W a, hfd, hnm, ?_, ?_, ?_, hD, hcoef _, hcoef _, hcoef _, ?_, ?_⟩
  · intro v x hx
    let T : IntermediateField F Fb := ((algebraMap (k v) (Ω v)).fieldRange.comap (j v)).toIntermediateField
      (fun y => ⟨algebraMap F (k v) y, (hj v y).symm⟩)
    have hT : ∀ y, j v y ∈ Set.range (algebraMap (k v) (Ω v)) → y ∈ T := fun y hy => hy
    have hTi : ∀ y, y ∈ T → j v y ∈ Set.range (algebraMap (k v) (Ω v)) := fun y hy => hy
    refine hTi x (hNle T (fun τ => ?_) hx)
    obtain ⟨p, _, e1, e2⟩ := conj v τ
    exact ⟨hT _ ⟨p.1, e1.symm⟩, hT _ ⟨p.2, e2.symm⟩⟩
  · show eval₂RingHom _ a W.a₁ = 0
    rw [hfam.a₁, map_zero]
  · show eval₂RingHom _ a W.a₃ = 0
    rw [hfam.a₃, map_zero]
  · intro i
    obtain ⟨α, hαB, hα⟩ := hA a b hD hab hP i
    refine ⟨α, hαB, fun σ hσ => hα σ ?_ ?_⟩
    · exact (IntermediateField.mem_fixingSubgroup_iff N σ).1 hσ a haN
    · exact (IntermediateField.mem_fixingSubgroup_iff N σ).1 hσ b hbN
  · intro v σ
    obtain ⟨p, hp, e1, _⟩ := conj v σ
    have e1' : ((j v).comp (σ : Fb →+* Fb)) a = algebraMap (k v) (Ω v) p.1 := e1
    exact ⟨(_, _, _), hp.1, bridge1 _ _ _ _ (hjs v σ) W.a₂ e1', bridge1 _ _ _ _ (hjs v σ) W.a₄ e1',
      bridge1 _ _ _ _ (hjs v σ) W.a₆ e1'⟩
end PolynomialSpecialisation

theorem auxiliaryCurveExistsWithLocalCurves_of_moretBailly (mb : MoretBaillyTheory.MoretBaillyPop) (gi : MoretBaillyTheory.T.GeometricIrreducibilityAndFamily) (gi2 : MoretBaillyTheory.T.WeierstrassFamilyExists) (poly : MoretBaillyTheory.T.TwistedPlaneModelStrong) : MoretBaillyTheory.AuxiliaryCurveExistsWithLocalCurves := by
  intro F _ _ Fb _ _ _ S _ _ k _ _ _ Ω _ _ j D hI hd hj hinv E E₁ e1 e3 eΔ hE₁ l ρ lev
  obtain ⟨W, τ, hfam, rfl, hτ⟩ := gi2 F S E E₁ e1 e3 (fun v => ⟨(hE₁ v).1, (hE₁ v).2.1⟩)
  obtain rfl : E₁ = fun v => W.map (evalRingHom (τ v)) := funext fun v => (hτ v).symm
  have c2 : (W.map (evalRingHom 2)).map (algebraMap F Fb) = spc Fb W 2 := by
    rw [PolynomialSpecialisation.map_evalRingHom_eq_specialisation, map_ofNat]
  have c3 : ∀ v, (W.map (evalRingHom (τ v))).map (algebraMap F Fb) = spc Fb W (algebraMap F Fb (τ v)) :=
    fun v => PolynomialSpecialisation.map_evalRingHom_eq_specialisation Fb W (τ v)
  have h2 : (spc Fb W 2).Δ ≠ 0 := by
    rw [← c2, WeierstrassCurve.map_Δ]
    exact fun h => eΔ ((map_eq_zero _).1 h)
  have h3 : ∀ v, (spc Fb W (algebraMap F Fb (τ v))).Δ ≠ 0 := by
    intro v
    rw [← c3, WeierstrassCurve.map_Δ]
    exact fun h => (hE₁ v).2.2 ((map_eq_zero _).1 h)
  rw [c2]
  intro β hB hdet S₀ hS hN U hUo hU2 hU3
  refine PolynomialSpecialisation.core mb gi poly F Fb S k Ω j D hI hd hj hinv W hfam h2 τ h3 l ρ lev β hB hdet S₀ hS ?_ U hUo hU2 hU3
  intro v hv i
  have h := hN v hv i
  rw [c3 v] at h
  exact h

end MoretBaillyTheory
end
end
