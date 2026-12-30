import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem exists_ratFuncClosure_ringHom_complex {R : Type} [CommRing R] (a : R →+* RatFuncClosure₂) (b : R →+* ℂ)
    (ha : Function.Injective a) (hb : Function.Injective b) (φ : ℚ[X] →+* R)
    (h : a.comp φ = algebraMap ℚ[X] RatFuncClosure₂) : ∃ J' : RatFuncClosure₂ →+* ℂ, ∀ r, J' (a r) = b r := by
  let _ := a.toAlgebra
  let _ := b.toAlgebra
  let _ := φ.toAlgebra
  have : IsDomain R := ha.isDomain a
  have : FaithfulSMul R RatFuncClosure₂ := (faithfulSMul_iff_algebraMap_injective R RatFuncClosure₂).2 ha
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).2 hb
  have : IsScalarTower ℚ[X] R RatFuncClosure₂ := IsScalarTower.of_algebraMap_eq' h.symm
  have h0 : Algebra.IsAlgebraic ℚ[X] RatFuncClosure₂ :=
    (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc ℚ)).2 inferInstance
  have hi : Function.Injective (algebraMap ℚ[X] RatFuncClosure₂) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) RatFuncClosure₂]
    exact (algebraMap (RatFunc ℚ) RatFuncClosure₂).injective.comp (IsFractionRing.injective _ _)
  have hφ : Function.Injective (algebraMap ℚ[X] R) := by
    rw [← h] at hi
    exact Function.Injective.of_comp (f := a) hi
  have : Algebra.IsAlgebraic R RatFuncClosure₂ := ⟨fun w => (h0.isAlgebraic w).extendScalars hφ⟩
  exact ⟨(IsAlgClosed.lift : RatFuncClosure₂ →ₐ[R] ℂ).toRingHom,
    fun r => (IsAlgClosed.lift : RatFuncClosure₂ →ₐ[R] ℂ).commutes r⟩

def IsLiftEndValuePair {S : Set ℂ} (x : Lf S) (g : G (Lf S)) (a z : ℂ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y, Lf S)), IsFiniteCovering p ∧ ∃ f ∈ PolynomialIntegralFunctions kk p,
    ∃ r s, p r = x ∧ p s = x ∧ MovesInCover p g r s ∧ a = f r ∧ z = f s

theorem mv_map_of_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : C(Z, X)) (k : C(Y, Z)) {g : G X} {r s : Y} (h : MovesInCover (q.comp k) g r s) :
    MovesInCover q g (k r) (k s) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨profinitePathMap k c, P.map k hc, (profinitePathMap_comp q k c).symm⟩

theorem liftEndValuePair_add_mul (h1 : C1) (h2 : C2) (hR : FunctionRingStatement) {S : Set ℂ} (hS : S.Finite) {x : Lf S}
    {g : G (Lf S)} (hg : g ∈ P x x) {a z a' z' : ℂ} (H : IsLiftEndValuePair x g a z)
    (H' : IsLiftEndValuePair x g a' z') : IsLiftEndValuePair x g (a + a') (z + z') ∧ IsLiftEndValuePair x g (a * a') (z * z') := by
  obtain ⟨Y, _, p, hp, f, hf, r, s, hr, hs, hm, rfl, rfl⟩ := H
  obtain ⟨Y', _, p', hp', f', hf', r', s', hr', hs', hm', rfl, rfl⟩ := H'
  let q : C({w : Y × Y' // p w.1 = p' w.2}, Y) :=
    ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
  let k : C({w : Y × Y' // p w.1 = p' w.2}, Y') :=
    ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
  have e : p.comp q = p'.comp k := ContinuousMap.ext fun w => w.2
  have hc : IsFiniteCovering (p.comp q) := (h2 _ _ _ p' p hp' q fun _ => rfl).2 hp
  let r0 : {w : Y × Y' // p w.1 = p' w.2} := ⟨(r, r'), hr.trans hr'.symm⟩
  have hr0 : (p.comp q) r0 = x := hr
  obtain ⟨s0, ⟨hs0, hm0⟩, -⟩ := h1 _ _ _ hc r0 x g (hr0.symm ▸ hg)
  have e1 : q s0 = s := (h1 _ _ _ hp r x g (hr.symm ▸ hg)).unique
    ⟨hs0, mv_map_of_comp p q hm0⟩ ⟨hs, hm⟩
  have e2 : k s0 = s' := (h1 _ _ _ hp' r' x g (hr'.symm ▸ hg)).unique
    ⟨s0.2.symm.trans hs0, mv_map_of_comp p' k (e ▸ hm0)⟩ ⟨hs', hm'⟩
  have i1 : f.comp q ∈ PolynomialIntegralFunctions kk (p.comp q) := by
    obtain ⟨Q, m, c, h⟩ := hf
    exact ⟨Q, m, c, fun y => h _⟩
  have i2 : f'.comp k ∈ PolynomialIntegralFunctions kk (p.comp q) := by
    obtain ⟨Q, m, c, h⟩ := hf'
    rw [e]
    exact ⟨Q, m, c, fun y => h _⟩
  obtain ⟨j1, j2⟩ := (hR S _ _ hS hc kk).1 _ i1 _ i2
  subst e1 e2
  exact ⟨⟨_, _, _, hc, _, j1, r0, s0, hr0, hs0, hm0, rfl, rfl⟩,
    ⟨_, _, _, hc, _, j2, r0, s0, hr0, hs0, hm0, rfl, rfl⟩⟩

theorem isLiftEndValuePair_const_and_base (hR : FunctionRingStatement) {S : Set ℂ} (hS : S.Finite) {x : Lf S}
    {g : G (Lf S)} (hg : g ∈ P x x) : (∀ c ∈ kk, IsLiftEndValuePair x g c c) ∧ IsLiftEndValuePair x g x.1 x.1 := by
  have hc : IsFiniteCovering (ContinuousMap.id (Lf S)) :=
    ⟨fun _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
      ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
        (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩, fun y => Set.finite_singleton y⟩
  have hm : MovesInCover (ContinuousMap.id (Lf S)) g x x := ⟨g, hg, gmap_id_apply g⟩
  obtain ⟨-, a, b, -⟩ := hR S _ _ hS hc kk
  exact ⟨fun c h => ⟨_, _, _, hc, _, a c h, x, x, rfl, rfl, hm, rfl, rfl⟩,
    ⟨_, _, _, hc, _, b ⟨Subtype.val, continuous_subtype_val⟩ fun _ => rfl, x, x, rfl, rfl, hm,
      rfl, rfl⟩⟩

theorem isLiftEndValuePair_eq_zero_iff (hI : GaloisAlgebraFact4) {S : Set ℂ} (hS : S.Finite) {x : Lf S} (hx : x.1 ∉ kk)
    {g : G (Lf S)} {a z : ℂ} (H : IsLiftEndValuePair x g a z) : a = 0 ↔ z = 0 := by
  obtain ⟨Y, _, p, hp, f, hf, r, s, hr, hs, ⟨c, hc, -⟩, rfl, rfl⟩ := H
  have hj : Joined r s := by
    obtain ⟨_, γ, -⟩ := Set.Nonempty.of_closure ⟨c, hc⟩
    exact ⟨γ⟩
  exact ⟨fun h => hI S Y p hS hp f hf r s (hr.symm ▸ hx) h hj,
    fun h => hI S Y p hS hp f hf s r (hs.symm ▸ hx) h hj.symm⟩

theorem actionFifthImplication_holds : actionFifthImplication := by
  intro h1 h2 hI hR hA j J S x hS hJ hx g hg
  obtain ⟨hP, -, -, -, -, hj, -, hL⟩ := hA
  obtain ⟨hk, -, hL⟩ := hL J tt hP
  obtain ⟨b1, b2⟩ := isLiftEndValuePair_const_and_base hR hS hg
  let N : Subring (RatFuncClosure₂ × ℂ) :=
    { carrier := {v | IsLiftEndValuePair x g (J v.1) v.2}
      mul_mem' := fun {a b} ha hb => by
        have := (liftEndValuePair_add_mul h1 h2 hR hS hg ha hb).2
        rwa [← map_mul] at this
      add_mem' := fun {a b} ha hb => by
        have := (liftEndValuePair_add_mul h1 h2 hR hS hg ha hb).1
        rwa [← map_add] at this
      one_mem' := by simpa using b1 1 (one_mem _)
      zero_mem' := by simpa using b1 0 (zero_mem _)
      neg_mem' := fun {a} ha => by
        simpa using (liftEndValuePair_add_mul h1 h2 hR hS hg (b1 (-1) (neg_mem (one_mem _))) ha).2 }
  have hz : ∀ v : N, v.1.1 = 0 ↔ v.1.2 = 0 := fun v => by
    rw [← isLiftEndValuePair_eq_zero_iff hI hS (hx ▸ hk) v.2, map_eq_zero]
  have ht : (tt, J tt) ∈ N := by
    rw [hx] at b2
    exact b2
  let ψ : ℚ[X] →+* RatFuncClosure₂ × ℂ := (algebraMap ℚ[X] RatFuncClosure₂).prod (J.comp (algebraMap ℚ[X] RatFuncClosure₂))
  have hC : ∀ c : ℚ, ψ (C c) ∈ N := fun c => by
    refine b1 _ ?_
    have : J (algebraMap ℚ[X] RatFuncClosure₂ (C c)) = c :=
      eq_ratCast (J.comp ((algebraMap ℚ[X] RatFuncClosure₂).comp C)) c
    change J (algebraMap ℚ[X] RatFuncClosure₂ (C c)) ∈ kk
    rw [this]
    exact SubfieldClass.ratCast_mem kk c
  have hX : ψ X ∈ N := ht
  have hψ : ∀ q, ψ q ∈ N := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact mul_mem (hC c) (pow_mem hX n)
  obtain ⟨J', hJ'⟩ := exists_ratFuncClosure_ringHom_complex ((RingHom.fst _ _).comp N.subtype)
    ((RingHom.snd _ _).comp N.subtype)
    ((injective_iff_map_eq_zero _).2 fun v h => Subtype.ext (Prod.ext h ((hz v).1 h)))
    ((injective_iff_map_eq_zero _).2 fun v h => Subtype.ext (Prod.ext ((hz v).2 h) h))
    (ψ.codRestrict N hψ) (RingHom.ext fun _ => rfl)
  have key : ∀ w z, IsLiftEndValuePair x g (J w) z → J' w = z := fun w z h => hJ' ⟨(w, z), h⟩
  obtain ⟨a, ha⟩ := hL J' (key _ _ ht)
  refine ⟨⟨a, fun c => J.injective ?_⟩, hg, ?_⟩
  · rw [← ha]
    refine key _ _ (b1 _ ?_)
    rw [hJ.1 c, ← SetLike.mem_coe, ← (hj j).1]
    exact ⟨c, rfl⟩
  · intro Y _ p hp f hf r s hr hs hm w _ hw
    exact (ha w).symm.trans (key _ _ ⟨Y, _, p, hp, f, hf, r, s, hr, hs, hm, hw, rfl⟩)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
