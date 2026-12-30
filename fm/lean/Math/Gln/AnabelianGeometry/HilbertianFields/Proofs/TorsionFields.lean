import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open MulAction

namespace Torsion
variable {G A E : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] [MulAction G E]

theorem conj {S : Set A} (hS : ∀ (b : G), ∀ P ∈ S, b • P ∈ S) {a : G} (h : ∀ P ∈ S, a • P = P) (b : G) : ∀ P ∈ S, (b * a * b⁻¹) • P = P :=
  fun P hP => by rw [mul_smul, mul_smul, h _ (hS b⁻¹ P hP), smul_inv_smul]

theorem nsmul_smul_eq_zero_of_torsion {n : ℕ} {P : A} (h : n • P = 0) (b : G) : n • b • P = 0 := by rw [smul_comm, h, smul_zero]

theorem torsionFixingSubgroup_normal (m : ℕ) : (torsionFixingSubgroup₃ G A m).Normal := ⟨fun a ha b => (mem_fixingSubgroup_iff G).2
  (conj (S := {P : A | m • P = 0}) (fun b _ h => nsmul_smul_eq_zero_of_torsion h b) ((mem_fixingSubgroup_iff G).1 ha) b)⟩

theorem isOpen_normalCore_stabilizer [TopologicalSpace G] (h : ∀ y : E, IsOpen (stabilizer G y : Set G)) {x : E} (f : (orbit G x).Finite) :
    IsOpen ((stabilizer G x).normalCore : Set G) := by
  have : ((stabilizer G x).normalCore : Set G) = ⋂ y ∈ orbit G x, (stabilizer G y : Set G) := by
    ext a
    simp only [Set.mem_iInter, SetLike.mem_coe, mem_stabilizer_iff]
    constructor
    · rintro q _ ⟨b, rfl⟩
      have e : (b⁻¹ * a * b⁻¹⁻¹) • x = x := q b⁻¹
      rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at e
      exact e
    · intro q b
      have e : a • b⁻¹ • x = b⁻¹ • x := q _ ⟨b⁻¹, rfl⟩
      change (b * a * b⁻¹) • x = x
      rw [mul_smul, mul_smul, e, smul_inv_smul]
  rw [this]
  exact f.isOpen_biInter fun y _ => h y
end Torsion
open Torsion

theorem hilbertianTorsionFields_of_boundedRank (tie : HilbertianFields.HilbertianOfTied) (stp : HilbertianFields.TiedOfGeneralizedDerivedSeries) (rnk : HilbertianFields.TiedOfBoundedRank) (flt : HilbertianFields.TorsionFiltrationRankBound) (to1 : HilbertianFields.TorsionFixingMemOfPowMem) (to2 : HilbertianFields.GeneralizedDerivedSeriesFixesTorsion) (gal : HilbertianFields.GaloisGroupCompactOpenStabilizers) :
    HilbertianFields.Torsion := by
  intro K E A _ _ _ _ _ _ n M hK card op fix
  refine tie K E M hK ?_
  obtain ⟨cpt, hE⟩ := gal K E
  let B : Subgroup Gal(E/K) := ⨅ ℓ : {ℓ : ℕ // ℓ.Prime}, torsionFixingSubgroup₃ Gal(E/K) A (ℓ.1 ^ 2)
  have mB : ∀ a, a ∈ B ↔ ∀ ℓ : ℕ, ℓ.Prime → a ∈ torsionFixingSubgroup₃ Gal(E/K) A (ℓ ^ 2) := fun a =>
    Subgroup.mem_iInf.trans ⟨fun h ℓ p => h ⟨ℓ, p⟩, fun h ℓ => h ℓ.1 ℓ.2⟩
  have nB : B.Normal := ⟨fun a ha b => (mB _).2 fun ℓ p => (torsionFixingSubgroup_normal _).conj_mem a ((mB a).1 ha ℓ p) b⟩
  by_cases mv : MovesSomePoint B (M : Set E)
  · obtain ⟨r, hr⟩ := flt n
    have orb : ∀ x : E, (orbit Gal(E/K) x).Finite := fun x => (hE x).2
    have key : ∀ x ∈ (M : Set E), ∀ p : ℕ, p.Prime → ∀ H : Subgroup Gal(E/K), H ≤ B → (∀ h ∈ H, h ^ p ∈ (stabilizer Gal(E/K) x).normalCore) →
        (stabilizer Gal(E/K) x).normalCore.relIndex H ≤ p ^ r := fun x hx p hp H le pw => by
      obtain ⟨m, hm⟩ := to1 Gal(E/K) A p _ hp op (isOpen_normalCore_stabilizer (fun y => (hE y).1) (orb x)) fun a ha b =>
        fix _ (conj (S := {P : A | IsOfFinAddOrder P}) (fun b P h => by
          obtain ⟨k, k0, hk⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
          exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, k0, nsmul_smul_eq_zero_of_torsion hk b⟩) ha b) x hx
      exact hr Gal(E/K) A p m H _ hp (card p hp) (fun h hh => (mB h).1 (le hh) p hp) pw fun h hh =>
        hm h hh.2 ((mB h).1 (le hh.1)) (pw h hh.1)
    refine rnk Gal(E/K) E (M : Set E) B r orb mv ?_
    intros
    apply key <;> assumption
  · by_cases m0 : MovesSomePoint (⊤ : Subgroup Gal(E/K)) (M : Set E)
    · obtain ⟨c, hc⟩ := to2 n
      refine stp Gal(E/K) E (M : Set E) ⊤ c (fun x => (hE x).1) isClosed_univ m0 ?_
      rintro ⟨b, hb, q⟩
      exact mv ⟨b, (mB b).2 fun ℓ p => hc Gal(E/K) A ℓ p (card ℓ p) op hb, q⟩
    · exact isTiedToConjugates_of_not_movesSomePoint _ m0

end HilbertianFields.HilbertianProofs
