import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open Filter MvPolynomial
open G (Spec)
variable {α β σ τ R Ω C : Type} [CommRing R] [Field Ω] [Field C]

variable (C) in
def gen (u : σ → R) : Filter (σ → C) := ⨅ F : MvPolynomial σ ℤ, 𝓟 {v | aeval v F = 0 ↔ aeval u F = 0}

theorem map_aeval_int₃ {A B : Type} [CommRing A] [CommRing B] (j : A →+* B) (u : σ → A) (F : MvPolynomial σ ℤ) :
    j (aeval u F) = aeval (fun s => j (u s)) F := comp_aeval_apply (f := u) j.toIntAlgHom F

theorem exists_spec [IsAlgClosed C] [Finite τ] {u : σ → Ω} {u' : σ → C} (h : ∀ F : MvPolynomial σ ℤ, aeval u' F = 0 ↔ aeval u F = 0)
    (v : τ → Ω) : ∃ v', Spec (Sum.elim u v) (Sum.elim u' v') := by
  obtain ⟨K, _, _, _, x, rfl, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra K Ω) (_ : Algebra K C) (x : σ → K),
      algebraMap K Ω ∘ x = u ∧ algebraMap K C ∘ x = u' := by
    let f : MvPolynomial σ ℤ →+* Ω := (aeval u).toRingHom
    have := RingHom.ker_isPrime f
    have i := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker f) (f := (aeval u').toRingHom) (fun F => (h F).2) fun F => (h F).1
    exact ⟨FractionRing (_ ⧸ RingHom.ker f), inferInstance, (IsFractionRing.lift f.kerLift_injective).toAlgebra, (IsFractionRing.lift i).toAlgebra,
      fun s => algebraMap (_ ⧸ RingHom.ker f) _ (Ideal.Quotient.mk _ (X s)),
      _root_.funext fun s => (IsFractionRing.lift_algebraMap _ _).trans (aeval_X u s),
      _root_.funext fun s => (IsFractionRing.lift_algebraMap _ _).trans (aeval_X u' s)⟩
  obtain ⟨I, m, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval v : MvPolynomial τ K →ₐ[K] Ω))
  obtain ⟨v', rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal C m
  have key : ∀ (A : Type) [Field A] [Algebra K A] (v : τ → A) (F : MvPolynomial (σ ⊕ τ) ℤ),
      aeval (Sum.elim (algebraMap K A ∘ x) v) F = aeval v (F.eval₂ (Int.castRingHom _) (Sum.elim (MvPolynomial.C ∘ x) X)) := fun A _ _ v F => by
    induction F using MvPolynomial.induction_on with
    | C a => rw [eval₂_C]; simp
    | add _ _ a b => simp [a, b]
    | mul_X _ i a => cases i <;> simp [a]
  exact ⟨v', fun F e => by rw [key] at e ⊢; exact le e v' rfl⟩

theorem isAlgClosed_of_pi [IsAlgClosed C] (π : (α → C) →+* Ω) (s : Function.Surjective π) : IsAlgClosed Ω :=
  .of_exists_root _ fun P m i => by
    obtain ⟨Q, rfl, d, q⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective π s P) m
    choose x e using fun a => IsAlgClosed.exists_root (Q.map (Pi.evalRingHom _ a)) (by
      rw [q.degree_map, d]; exact (Polynomial.degree_pos_of_irreducible i).ne')
    refine ⟨π x, ?_⟩
    rw [Polynomial.eval_map_apply, show Q.eval x = 0 from _root_.funext fun a => (Polynomial.eval_map_apply (p := Q) (Pi.evalRingHom (fun _ => C) a) x).symm.trans (e a), map_zero]

def Eqns (Q : ∀ (k : Type) [Field k], (α → k) → Prop) : Prop :=
  ∃ I : Ideal (MvPolynomial α ℤ), ∀ (k : Type) [Field k] (w : α → k), Q k w ↔ I ≤ RingHom.ker (aeval w)

namespace Eqns
variable {P Q : ∀ (k : Type) [Field k], (α → k) → Prop}

theorem and (h : Eqns P) (g : Eqns Q) : Eqns fun k _ w => P k w ∧ Q k w :=
  let ⟨I, a⟩ := h; let ⟨J, b⟩ := g; ⟨I ⊔ J, by simp [a, b]⟩

theorem all {Q : β → ∀ (k : Type) [Field k], (α → k) → Prop} (h : ∀ b, Eqns (Q b)) : Eqns fun k _ w => ∀ b, Q b k w := by
  choose I a using h
  exact ⟨⨆ b, I b, by simp [a]⟩

theorem congr (h : Eqns P) (e : ∀ (k : Type) [Field k] w, Q k w ↔ P k w) : Eqns Q := by simpa only [Eqns, e] using h

theorem eq (F F' : MvPolynomial α ℤ) (e : ∀ (k : Type) [Field k] (j : MvPolynomial α ℤ →+* k), Q k (fun a => j (X a)) ↔ j F = j F') : Eqns Q :=
  ⟨.span {F - F'}, fun k _ w => by simpa [sub_eq_zero] using e k (aeval w).toRingHom⟩

theorem transfer [Finite σ] [Finite τ] [IsAlgClosed Ω] [IsAlgClosed C] {Q : ∀ (k : Type) [Field k], (σ → k) → (τ → k) → Prop}
    (h : Eqns fun k _ (w : σ ⊕ τ → k) => Q k (fun s => w (.inl s)) fun t => w (.inr t)) (u : σ → Ω) :
    ∀ᶠ u' in gen C u, (∃ v, Q C u' v) ↔ ∃ v, Q Ω u v := by
  obtain ⟨I, h⟩ := h
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian I
  replace h : ∀ (k : Type) [Field k] u v, Q k u v ↔ ∀ F ∈ S, aeval (Sum.elim u v) F = 0 := fun k _ u v => (h k (Sum.elim u v)).trans Submodule.span_le
  refine mem_iff_ultrafilter.2 fun 𝒰 le => ?_
  obtain ⟨K, _, π, s, z⟩ : ∃ (K : Type) (_ : Field K) (π : ((σ → C) → C) →+* K), Function.Surjective π ∧ ∀ f, π f = 0 ↔ ∀ᶠ i in 𝒰, f i = 0 :=
    ⟨Germ (𝒰 : Filter (σ → C)) C, inferInstance, Germ.coeRingHom _, Quot.mk_surjective, fun _ => Germ.coe_eq⟩
  have := isAlgClosed_of_pi π s
  have los : ∀ {α : Type} (w : (σ → C) → α → C) (F : MvPolynomial α ℤ), aeval (fun a => π fun i => w i a) F = 0 ↔ ∀ᶠ i in 𝒰, aeval (w i) F = 0 :=
    fun w F => by
      rw [← map_aeval_int₃, z]
      exact eventually_congr (.of_forall fun i => (map_aeval_int₃ (Pi.evalRingHom (fun _ => C) i) _ F).congr_left)
  have same : ∀ F : MvPolynomial σ ℤ, aeval (fun a => π fun i => i a) F = 0 ↔ aeval u F = 0 := fun F =>
    (los id F).trans ((eventually_congr (le_principal_iff.1 (le_iInf_iff.1 le F))).trans eventually_const)
  have up : ∀ v : (σ → C) → τ → C, Q K (fun a => π fun i => i a) (fun t => π fun i => v i t) ↔ ∀ᶠ i in 𝒰, Q C i (v i) := fun v => by
    simp only [h, eventually_all_finset, ← los]
    congr! with F _; rename_i x; cases x <;> rfl
  have key : (∀ᶠ i in 𝒰, ∃ v, Q C i v) ↔ ∃ v, Q Ω u v := by
    constructor
    · intro e
      obtain ⟨v, e⟩ := e.choice
      obtain ⟨v', k⟩ := exists_spec (fun F => (same F).symm) fun t => π fun i => v i t
      exact ⟨v', (h ..).2 fun F m => k F ((h ..).1 ((up v).2 e) F m)⟩
    · rintro ⟨v, e⟩
      obtain ⟨v', k⟩ := exists_spec same v
      obtain ⟨w, rfl⟩ := s.comp_left v'
      exact ((up fun i t => w t i).1 ((h ..).2 fun F m => k F ((h ..).1 e F m))).mono fun _ e => ⟨_, e⟩
  by_cases e : ∃ v, Q Ω u v
  exacts [(key.2 e).mono fun _ k => iff_of_true k e, (Ultrafilter.eventually_not.2 (mt key.1 e)).mono fun _ k => iff_of_false k e]

end Eqns
end ArtinSoluble.L.Purity₂.Tr
