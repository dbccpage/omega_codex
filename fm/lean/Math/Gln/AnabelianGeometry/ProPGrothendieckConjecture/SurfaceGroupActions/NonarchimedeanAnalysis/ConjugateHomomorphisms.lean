import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ConjugateOnInvariants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Limits

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
section
variable {k Ω C : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [NormedField C] (ι : k →+* C) (t : Ω) [Algebra.IsAlgebraic k⟮t⟯ Ω]
  {O : Set (ValuationSubring Ω)} (h : ∀ V ∈ O, IsPlaceTrivialOnConstants k V)
def cjR : Subring Ω where
  carrier := {f | (∀ V ∈ O, f ∈ V) ∧ IsNormBoundedOn (vl ι f) O}
  mul_mem' a b := ⟨fun V m => mul_mem (a.1 V m) (b.1 V m), isNormBoundedOn_congr (isNormBoundedOn_mul a.2 b.2) fun V m => (placeValue_mul₅ ι t (h V m) (a.1 V m) (b.1 V m)).symm⟩
  add_mem' a b := ⟨fun V m => add_mem (a.1 V m) (b.1 V m), isNormBoundedOn_congr (isNormBoundedOn_add a.2 b.2) fun V m => (placeValue_add₃ ι t (h V m) (a.1 V m) (b.1 V m)).symm⟩
  neg_mem' a := ⟨fun V m => neg_mem (a.1 V m), isNormBoundedOn_congr (isNormBoundedOn_neg a.2) fun V m => (placeValue_neg ι t (h V m) (a.1 V m)).symm⟩
  one_mem' := ⟨fun V _ => one_mem V, isNormBoundedOn_congr (isNormBoundedOn_const 1 O) fun V m => (placeValue_one₄ ι (h V m)).symm⟩
  zero_mem' := ⟨fun V _ => zero_mem V, isNormBoundedOn_congr (isNormBoundedOn_const 0 O) fun V m => (placeValue_zero₂ ι (h V m)).symm⟩
variable {E : Type} [NormedField E] [Algebra C E] {ξ : (ValuationSubring Ω → C) → E}
def cjH (x : IsUltrafilterLimitPoint O ξ) : cjR ι t h →+* E where
  toFun f := ξ (vl ι f.1)
  map_one' := (pt_congr x (1 : cjR ι t h).2.2 fun V m => placeValue_one₄ ι (h V m)).trans ((pt_const x 1).trans (map_one _))
  map_zero' := (pt_congr x (0 : cjR ι t h).2.2 fun V m => placeValue_zero₂ ι (h V m)).trans ((pt_const x 0).trans (map_zero _))
  map_mul' a b := (pt_congr x (a * b).2.2 fun V m => placeValue_mul₅ ι t (h V m) (a.2.1 V m) (b.2.1 V m)).trans (pt_mul x a.2.2 b.2.2)
  map_add' a b := (pt_congr x (a + b).2.2 fun V m => placeValue_add₃ ι t (h V m) (a.2.1 V m) (b.2.1 V m)).trans (pt_add x a.2.2 b.2.2)
theorem aeval_mem_of_mem_subring {f : Ω} (a : f ∈ cjR ι t h) (p : k[X]) : aeval f p ∈ cjR ι t h :=
  ⟨fun V m => place_aeval_mem (h V m) (a.1 V m) p, isNormBoundedOn_congr (isNormBoundedOn_polynomial_eval a.2 (p.map ι)) fun V m => (placeValue_aeval₂ ι t (h V m) (a.1 V m) p).symm⟩
theorem conjugateHom_aeval (x : IsUltrafilterLimitPoint O ξ) {f : Ω} (a : f ∈ cjR ι t h) (p : k[X]) : cjH ι t h x ⟨aeval f p, aeval_mem_of_mem_subring ι t h a p⟩ = aeval (ξ (vl ι f)) (p.map ι) :=
  (pt_congr x (aeval_mem_of_mem_subring ι t h a p).2 fun V m => placeValue_aeval₂ ι t (h V m) (a.1 V m) p).trans (pt_poly x a.2 _)
theorem conjugate_hom_apply_eq_aeval_div_aeval (x : IsUltrafilterLimitPoint O ξ) {f : Ω} (a : f ∈ cjR ι t h) {p q : k[X]} (c : IsCoprime p q) (g : cjR ι t h) (e : g.1 * aeval f q = aeval f p) :
    cjH ι t h x g = aeval (ξ (vl ι f)) (p.map ι) / aeval (ξ (vl ι f)) (q.map ι) := by
  have e : g * ⟨_, aeval_mem_of_mem_subring ι t h a q⟩ = ⟨_, aeval_mem_of_mem_subring ι t h a p⟩ := Subtype.ext e
  have e := congrArg (cjH ι t h x) e
  rw [map_mul, conjugateHom_aeval ι t h x a, conjugateHom_aeval ι t h x a] at e
  refine eq_div_of_mul_eq (fun o => ?_) e
  rw [o, mul_zero] at e
  obtain ⟨u, v, c⟩ := c
  have := congrArg (fun r : k[X] => aeval (ξ (vl ι f)) (r.map ι)) c
  simp only [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, o, ← e, Polynomial.map_one, map_one] at this
  simp at this
end
theorem limitPlacesConjugate_holds : LimitPlacesConjugate := by
  intro p _ C _ _ _ _ _ hp k Ω _ _ _ _ ι t _ _ B d ht Y hY E _ _ _ _ _ ξ ξ' x x' e
  have : CharZero k := ι.charZero
  have := isGalois_adjoin_simple_of_isAlgClosed (k := k) t
  have : CharZero E := (ac_up hp).1
  have P := (valuesAtPlaces_holds p C hp k Ω ι t B d ht).2.2.2.1
  have h : ∀ V ∈ PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' Y, IsPlaceTrivialOnConstants k V := fun V m => m.1.1
  have st : ∀ (s : Ω ≃ₐ[k⟮t⟯] Ω), ∀ V ∈ PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' Y, s • V ∈ PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' Y := fun s V m =>
    ⟨(P s V).2.1 m.1, by rw [Set.mem_preimage, (P s V).2.2.1]; exact m.2⟩
  have sv : ∀ (s : Ω ≃ₐ[k⟮t⟯] Ω) f, vl ι (s f) = fun V => vl ι f (s⁻¹ • V) := fun s f => funext fun V => by rw [placeValue_smul, inv_inv]
  have a : t ∈ cjR ι t h := ⟨fun V m => m.1.2.1, by obtain ⟨M, b⟩ := exists_norm_le_of_isClosedDiscsLessOpenDiscs hY; exact ⟨M, fun V m => b _ m.2⟩⟩
  obtain ⟨s, hs⟩ := homs_conjugate_of_agree_on_invariants (K := k⟮t⟯) (cjR ι t h) (fun s f m => ⟨fun V o => by simpa using ((P s⁻¹ V).2.2.2 f).1.1 (m.1 _ (st s⁻¹ V o)), by
    obtain ⟨M, b⟩ := m.2; rw [sv]; exact ⟨M, fun V o => b _ (st s⁻¹ V o)⟩⟩) (cjH ι t h x) (cjH ι t h x') fun f fx => by
      obtain ⟨⟨z, hz⟩, ez⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed f.1).2 fx
      obtain ⟨u, v, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hz
      have ez : aeval t u / aeval t v = f.1 := ez
      by_cases v0 : aeval t v = 0
      · have : f = 0 := Subtype.ext (by rw [← ez, v0, div_zero]; rfl)
        rw [this, map_zero, map_zero]
      obtain ⟨u', v', e1, e2, c⟩ := extract_gcd u v
      generalize gcd u v = g at e1 e2
      subst e1 e2
      rw [map_mul] at v0
      have q : f.1 * aeval t v' = aeval t u' := by
        rw [← ez, map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul v0), div_mul_cancel₀ _ (right_ne_zero_of_mul v0)]
      have c := (gcd_isUnit_iff _ _).1 c
      rw [conjugate_hom_apply_eq_aeval_div_aeval ι t h x a c f q, conjugate_hom_apply_eq_aeval_div_aeval ι t h x' a c f q, e _ rfl]
  refine ⟨s⁻¹, ?_⟩
  rintro _ ⟨f, rfl, m⟩
  rw [← sv]
  exact hs ⟨f, m⟩
theorem limitPlacesConjugate_of_maximum_principle : DiscDomainNormalFormMaximumPrinciple → LimitPlacesConjugate := fun _ => limitPlacesConjugate_holds
end ProPGrothendieck.SurfaceActionLimitTower.A
