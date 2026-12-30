import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Multiplicative
open scoped Classical
theorem functional_eq_one_of_trivial_on_cocycles {Q X A : Type} [Group Q] [MulAction Q X] [CommGroup A] [IsMulTorsionFree A] (C : Subgroup Q) [nC : C.Normal] [fC : C.FiniteIndex] (hC : ∀ c ∈ C, ∀ x : X, c • x = x) (a b : Q) (T : Set (Q → X → A))
    (hT : ∀ F ∈ T, M2c F) (ex : ∀ α β, ∃ F ∈ T, F a = α ∧ F b = β) (u : (X → A) →* A) (hu : ∀ F ∈ T, ∀ c ∈ C, u (F c) = 1) (β : X → A) : u β = 1 := by
  have := C.fintypeQuotientOfFiniteIndex
  obtain ⟨F, m, fa, rfl⟩ := ex 1 β
  have f := hT F m
  obtain ⟨s, hs⟩ : ∃ s : X → A, s = ∏ h : Q ⧸ C, F h.out := ⟨_, rfl⟩
  have k : ∀ u : (X → A) →* A, (∀ F ∈ T, ∀ c ∈ C, u (F c) = 1) → ∀ g, u s = u (F g) ^ C.index * u fun x => s (g⁻¹ • x) := fun u hu g => by
    have e : (fun x => s (g⁻¹ • x)) = ∏ h : Q ⧸ C, fun x => F h.out (g⁻¹ • x) := by ext; simp [hs]
    rw [e, hs, map_prod, map_prod, Subgroup.index, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Equiv.prod_comp (Equiv.mulLeft (g : Q ⧸ C))]
    refine Finset.prod_congr rfl fun h _ => ?_
    have o : (g * h : Q ⧸ C).out * (g * h.out)⁻¹ ∈ C := (QuotientGroup.eq_one_iff _).1 (by simp)
    rw [← map_mul, ← one_mul (u (_ * _)), ← hu F m _ o, ← map_mul]
    refine congrArg u (funext fun x => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, ← f]
    nth_rw 3 [← hC _ (inv_mem o) x]
    rw [← f, inv_mul_cancel_right]
    rfl
  have z : ∀ u : (X → A) →* A, (∀ F ∈ T, ∀ c ∈ C, u (F c) = 1) → u s = 1 := fun u hu => by
    obtain ⟨G, g, ga, -⟩ := ex s 1
    have : ∀ i : ℕ, u (G (a ^ i)) = u s ^ i := fun i => by
      induction i with
      | zero => rw [pow_zero, pow_zero, ← map_one u]; exact congrArg u (funext (m2_c1 (hT G g)))
      | succ i ih =>
        have e := k u hu (a ^ i)
        rw [show F (a ^ i) = 1 from funext (cocycle_pow_eq_one f fa i), map_one, one_pow, one_mul] at e
        rw [pow_succ (u s), ← ih, e, ← map_mul, ← ga]
        exact congrArg u (funext fun x => by rw [pow_succ, hT G g]; rfl)
    exact (pow_eq_one_iff_left fC.1).1 ((this _).symm.trans (hu G g _ (C.pow_index_mem a)))
  have e := k u hu b
  have e' : (u fun x => s (b⁻¹ • x)) = 1 := z (u.comp (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ => A) (b⁻¹ • x))) fun G g c o =>
    (congrArg u (funext fun x => (cocycle_conj_eq_smul (hT G g) (hC _ (inv_mem o) _)).symm)).trans (hu G g _ (by simpa using nC.conj_mem c o b))
  rw [z u hu, e', mul_one] at e
  exact (pow_eq_one_iff_left fC.1).1 e.symm
theorem g9_holds : ProPGrothendieck.CurveTowers.A.P.G9 := by
  intro p _ Y r S t ⟨_, _, w, hw⟩ _ a Y' π P n z τ H γ ⟨cπ, sπ, kπ, _⟩ _ _ _ hγ
  by_contra! no
  obtain ⟨γ, rfl⟩ := sπ γ
  let O := H.comap π cπ
  have : DiscreteTopology (Y.Q ⧸ O.toSubgroup) := QuotientGroup.discreteTopology O.isOpen
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have cm : ∀ y, Commute (w 0) y → ∀ x, Commute (t x) y := fun y o x => (Subgroup.mem_centralizer_singleton_iff.1 (closure_minimal ((Subgroup.closure_le (Subgroup.centralizer {y})).2 (by
    rintro _ ⟨i, rfl⟩; exact Subgroup.mem_centralizer_singleton_iff.2 (Subsingleton.elim 0 i ▸ o))) (Set.isClosed_centralizer _) (hw.le ⟨x, rfl⟩)) :)
  have hC : ∀ c ∈ O.toSubgroup.normalCore, ∀ x : Y.Q ⧸ O.toSubgroup, c • x = x := fun c o x => by
    rw [Subgroup.normalCore_eq_ker] at o
    exact Equiv.congr_fun o x
  have kC : ∀ k, π k = 1 → k ∈ O.toSubgroup.normalCore := fun k o q => show π _ ∈ H by simp [o, one_mem]
  obtain ⟨x, hx⟩ : ∃ x : Y.Q ⧸ O.toSubgroup, ∀ g, g⁻¹ • x = x ↔ π g ∈ H := ⟨(1 : Y.Q), fun g => QuotientGroup.eq.trans (by simp [O])⟩
  let e := Pi.evalMonoidHom fun _ : Y.Q ⧸ O.toSubgroup => Multiplicative ℤ_[p]
  have := functional_eq_one_of_trivial_on_cocycles O.toSubgroup.normalCore hC (S.a 0) (S.b 0) {F | M2c F ∧ Continuous F ∧ ∀ i : Fin r, F (S.c i.succ (ofAdd 1)) = 1} (fun _ => And.left)
    (fun α β => (m2_sh S α β).imp fun F o => ⟨⟨o.1, o.2.1, o.2.2.2.2⟩, o.2.2.1, o.2.2.2.1⟩) (e x / e (γ⁻¹ • x) / (e (γ • x) / e x)) (fun F ⟨f, c, m⟩ d o => ?_) (Pi.mulSingle x (ofAdd 1))
  · have n1 := mt (hx γ).1 hγ
    have n2 : γ • x ≠ x := fun o => n1 (inv_smul_eq_iff.2 o.symm)
    have := congrArg toAdd this
    simp [e, n1, n2] at this
  let K : Subgroup Y.Q := ⟨⟨⟨{k | π k = 1 ∧ F k = 1}, fun {k l} u v => ⟨by rw [map_mul, u.1, v.1, one_mul], funext fun y => by rw [f, u.2, v.2]; simp⟩⟩, map_one π, funext (m2_c1 f)⟩,
    fun {k} u => ⟨by rw [map_inv, u.1, inv_one], funext fun y => by simpa [u.2] using m2_ci f k y⟩⟩
  have : K.Normal := ⟨fun k u g => ⟨by simp [u.1], funext fun y => by simpa [u.2] using cocycle_conj_eq_smul f (g := g⁻¹) (x := y) (hC _ (inv_mem (kC k u.1)) _)⟩⟩
  have kK : π.ker ≤ K := kπ.le.trans (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨i, rfl⟩
    exact ⟨kπ.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)), funext (cocycle_pow_eq_one f (m i) _)⟩)) ((isClosed_eq cπ continuous_const).inter (isClosed_eq c continuous_const)))
  obtain ⟨E, hE⟩ : ∃ E : Y'.Q → ℤ_[p], ∀ g, E (π g) = (F g x).toAdd := ⟨fun q => (F (Function.surjInv sπ q) x).toAdd, fun g => by
    have := (kK (show g⁻¹ * Function.surjInv sπ (π g) ∈ π.ker by simp [Function.surjInv_eq])).2
    beta_reduce
    rw [← mul_inv_cancel_left g (Function.surjInv sπ (π g)), f, this, Pi.one_apply, mul_one]⟩
  have o1 : γ⁻¹ * d * γ ∈ O.toSubgroup.normalCore := by simpa using Subgroup.Normal.conj_mem inferInstance d o γ⁻¹
  have o2 := mul_mem o1 (inv_mem o)
  have v := no 0 E _ ⟨γ⁻¹ * d * γ * d⁻¹, show t _ = 1 by simp [mul_assoc, (cm _ (cm _ rfl γ).symm d).left_comm], rfl⟩ ⟨((cπ.isClosedMap.isQuotientMap cπ sπ).continuous_iff.2
    ((continuous_toAdd.comp ((continuous_apply x).comp c)).congr fun g => (hE g).symm)).continuousOn, sπ.forall.2 fun g u => sπ.forall.2 fun h _ => by rw [← map_mul, hE, hE, hE, f, (hx g).2 u.1, toAdd_mul]⟩
    (by simp) (sπ.forall.2 fun q => by simpa only [map_mul, map_inv] using show π _ ∈ H.toSubgroup from o2 q)
  have y : ∀ y, F (γ⁻¹ * d * γ * d⁻¹) y = F d (γ • y) / F d y := fun y => by
    rw [f, hC _ (inv_mem o1), cocycle_conj_eq_smul f (hC _ (inv_mem o) _), div_eq_mul_inv, eq_inv_of_mul_eq_one_left (m2_ci f d y), hC d o]
  have j := cocycle_conj_eq_smul f (g := γ⁻¹) (x := x) (hC _ (inv_mem o2) _)
  rw [inv_inv] at j
  rw [← map_inv, ← map_mul, ← map_mul, hE, hE, j, y, y, smul_inv_smul] at v
  exact div_eq_one.2 (toAdd.injective v)
end ProPGrothendieck.CurveTowers.A.P
