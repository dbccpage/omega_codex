import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.Statements.SatoTate.GaloisData
import Gln.Functoriality.SmallRank.Statements.SatoTate.Chambers
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace WeightTraceForm
variable {n : ℕ}

abbrev lc (v : W n → IntLaurentPolynomialRing n) : (W n →₀ IntLaurentPolynomialRing n) →ₗ[IntLaurentPolynomialRing n] IntLaurentPolynomialRing n := Finsupp.linearCombination (IntLaurentPolynomialRing n) v

theorem lc_eq (v : W n → IntLaurentPolynomialRing n) (F : W n →₀ IntLaurentPolynomialRing n) : lc v F = F.sum fun g c => c * v g := by
  simp [lc, Finsupp.linearCombination_apply]

def T (e : W n) (a : IntLaurentPolynomialRing n) (F : W n →₀ IntLaurentPolynomialRing n) : W n →₀ IntLaurentPolynomialRing n := F.mapDomain (· + e) - a • F

theorem lc_T (u : W n → IntLaurentPolynomialRing n) (e : W n) (a : IntLaurentPolynomialRing n) (F : W n →₀ IntLaurentPolynomialRing n) :
    lc u (T e a F) = lc (fun g => u (g + e)) F - a * lc u F := by
  rw [T, map_sub, map_smul, lc, Finsupp.linearCombination_mapDomain, smul_eq_mul]
  rfl

theorem lc_mul_right (v : W n → IntLaurentPolynomialRing n) (w : IntLaurentPolynomialRing n) (F : W n →₀ IntLaurentPolynomialRing n) :
    lc (fun g => v g * w) F = w * lc v F := by
  rw [lc_eq, lc_eq, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun g _ => by ring

def Chr (v : W n → IntLaurentPolynomialRing n) : Prop := v 0 = 1 ∧ ∀ g h, v (g + h) = v g * v h

theorem exists_op {ι : Type} (S : Finset ι) (e : ι → W n) (a : ι → IntLaurentPolynomialRing n) :
    ∃ E : W n →₀ IntLaurentPolynomialRing n, ∀ v, Chr v → lc v E = ∏ s ∈ S, (v (e s) - a s) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Finsupp.single 0 1, fun v hv => by simp [lc, hv.1]⟩
  | insert s S hs ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨T (e s) (a s) E, fun v hv => ?_⟩
    rw [lc_T, Finset.prod_insert hs, ← hE v hv]
    have h : (fun g => v (g + e s)) = fun g => v g * v (e s) := funext fun g => hv.2 g (e s)
    rw [h, lc_mul_right]; ring

def tw (s : Perm (Fin n)) (F : W n →₀ IntLaurentPolynomialRing n) : W n →₀ IntLaurentPolynomialRing n := F.mapRange (act s) (map_zero _)

theorem lc_tw (s : Perm (Fin n)) (v : W n → IntLaurentPolynomialRing n) (F : W n →₀ IntLaurentPolynomialRing n) :
    lc (fun g => act s (v g)) (tw s F) = act s (lc v F) := by
  rw [lc_eq, lc_eq, tw, Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  simp

theorem chr (s : Perm (Fin n)) : Chr (fun g : W n => act s (laurentMonomial₃ g)) :=
  ⟨by show act s (laurentMonomial₃ 0) = 1; rw [laurentMonomial_zero₄, map_one],
    fun g h => by show act s (laurentMonomial₃ (g + h)) = act s (laurentMonomial₃ g) * act s (laurentMonomial₃ h); rw [laurentMonomial_add, map_mul]⟩

theorem dvd_Del {i j : Fin n} (h : i ≠ j) : laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ Del n := by
  have hm : (i, j) ∈ (Finset.univ : Finset (Fin n)).offDiag :=
    Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩
  unfold Del
  rw [← Finset.mul_prod_erase _ _ hm]
  exact Dvd.intro _ rfl

theorem exists_E (G : Subgroup (Perm (Fin n))) : ∃ (E : W n →₀ IntLaurentPolynomialRing n) (Q : IntLaurentPolynomialRing n) (m : ℕ),
    (∀ t ∈ G, t ≠ 1 → lc (fun g => act t (laurentMonomial₃ g)) E = 0) ∧
      Del n ^ m = lc (fun g => act 1 (laurentMonomial₃ g)) E * Q := by
  let ι := {s : Perm (Fin n) // s ∈ G ∧ s ≠ 1}
  have hi0 : ∀ x : ι, ∃ i, x.1 i ≠ i := fun x => by
    by_contra hc
    exact x.2.2 (Equiv.ext fun a => by simpa using not_not.1 (not_exists.1 hc a))
  choose i hi using hi0
  obtain ⟨E, hE⟩ := exists_op (Finset.univ : Finset ι) (fun x => er (i x)) (fun x => laurentMonomial₃ (er (x.1 (i x))))
  have hval : ∀ t : Perm (Fin n), lc (fun g => act t (laurentMonomial₃ g)) E =
      ∏ x : ι, (laurentMonomial₃ (er (t (i x))) - laurentMonomial₃ (er (x.1 (i x)))) := fun t => by
    rw [hE _ (chr t)]; simp only [act_laurentMonomial, permWeight_unitVector]
  have hdvd : lc (fun g => act 1 (laurentMonomial₃ g)) E ∣ Del n ^ Fintype.card ι := by
    rw [hval 1]
    have h : ∏ x : ι, (laurentMonomial₃ (er ((1 : Perm (Fin n)) (i x))) - laurentMonomial₃ (er (x.1 (i x)))) ∣ ∏ _x : ι, Del n :=
      Finset.prod_dvd_prod_of_dvd _ _ fun x _ => by
        rw [Perm.one_apply]; exact dvd_Del (hi x).symm
    rwa [Finset.prod_const, Finset.card_univ] at h
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨E, Q, _, ?_, hQ⟩
  intro t ht h1
  rw [hval]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨t, ht, h1⟩ : ι)) (sub_self _)

end WeightTraceForm
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace WeightTraceForm
variable {n : ℕ}

theorem eigen_step (G : Subgroup (Perm (Fin n))) (f : W n → IntLaurentPolynomialRing n)
    (hann : ∀ F : W n →₀ IntLaurentPolynomialRing n, (∀ s ∈ G, lc (fun g => act s (laurentMonomial₃ g)) F = 0) →
      ∀ᶠ M in deep n, lc (fun g => f (M + g)) F = 0)
    (E : W n →₀ IntLaurentPolynomialRing n) (hz : ∀ t ∈ G, t ≠ 1 → lc (fun g => act t (laurentMonomial₃ g)) E = 0) (r : Fin n) :
    ∀ᶠ M in deep n, lc (fun w => f (M + er r + w)) E = laurentMonomial₃ (er r) * lc (fun w => f (M + w)) E := by
  have h := hann (T (er r) (laurentMonomial₃ (er r)) E) ?_
  · filter_upwards [h] with M hM
    rw [lc_T] at hM
    have h2 : (fun w => f (M + (w + er r))) = fun w => f (M + er r + w) :=
      funext fun w => by congr 1; abel
    rw [h2] at hM
    exact sub_eq_zero.1 hM
  · intro t ht
    rw [lc_T]
    have h3 : (fun w => act t (laurentMonomial₃ (w + er r))) = fun w => act t (laurentMonomial₃ w) * act t (laurentMonomial₃ (er r)) :=
      funext fun w => (chr t).2 w _
    rw [h3, lc_mul_right]
    by_cases h1 : t = 1
    · subst h1
      rw [act_one, sub_self]
    · rw [hz t ht h1, mul_zero, mul_zero, sub_self]

theorem eigen (g : W n → IntLaurentPolynomialRing n) (h : ∀ᶠ M in deep n, ∀ r, g (M + er r) = laurentMonomial₃ (er r) * g M) :
    ∃ C, ∀ᶠ M in deep n, g M = laurentMonomial₃ M * C := by
  obtain ⟨Dd, hD, hp, hc⟩ := deep_conn h
  obtain ⟨M₀, hM₀⟩ : Dd.Nonempty := nonempty_of_mem hD
  refine ⟨laurentMonomial₃ (-M₀) * g M₀, ?_⟩
  filter_upwards [hD] with M hM
  refine hc (fun M => g M = laurentMonomial₃ M * (laurentMonomial₃ (-M₀) * g M₀)) M₀ hM₀ ?_ ?_ M hM
  · show g M₀ = laurentMonomial₃ M₀ * (laurentMonomial₃ (-M₀) * g M₀)
    rw [← mul_assoc, laurentMonomial_mul_neg, one_mul]
  · intro M hM r _
    show g M = laurentMonomial₃ M * _ ↔ g (M + er r) = laurentMonomial₃ (M + er r) * _
    rw [hp M hM r, laurentMonomial_add, mul_comm (laurentMonomial₃ M) (laurentMonomial₃ (er r)), mul_assoc, (isUnit_laurentMonomial _).mul_right_inj]

theorem lc_tw_inv (s : Perm (Fin n)) (u : W n → IntLaurentPolynomialRing n) (hu : ∀ w, act s (u w) = u w) (E : W n →₀ IntLaurentPolynomialRing n) :
    lc u (tw s E) = act s (lc u E) := by
  have h : (fun w => act s (u w)) = u := funext hu
  have h2 := lc_tw s u E
  rwa [h] at h2

theorem lc_tw_val (s t : Perm (Fin n)) (E : W n →₀ IntLaurentPolynomialRing n) :
    lc (fun g => act t (laurentMonomial₃ g)) (tw s E) = act s (lc (fun g => act (s⁻¹ * t) (laurentMonomial₃ g)) E) := by
  have h : (fun g : W n => act t (laurentMonomial₃ g)) = fun g => act s (act (s⁻¹ * t) (laurentMonomial₃ g)) :=
    funext fun w => by rw [← act_mul, mul_inv_cancel_left]
  rw [h]
  exact lc_tw s _ E

def TwistDifferenceOperator (G : Subgroup (Perm (Fin n))) (E : W n →₀ IntLaurentPolynomialRing n) (Q : IntLaurentPolynomialRing n) (m : ℕ) : W n →₀ IntLaurentPolynomialRing n :=
  Finsupp.single 0 (Del n ^ m) - ∑ s : G, act s Q • tw s E

theorem lc_Op (G : Subgroup (Perm (Fin n))) (E : W n →₀ IntLaurentPolynomialRing n) (Q : IntLaurentPolynomialRing n) (m : ℕ) (v : W n → IntLaurentPolynomialRing n) :
    lc v (TwistDifferenceOperator G E Q m) = Del n ^ m * v 0 - ∑ s : G, act s Q * lc v (tw s E) := by
  simp only [TwistDifferenceOperator, map_sub, map_sum, map_smul, smul_eq_mul]
  congr 1
  simp [lc]

theorem Op_val (G : Subgroup (Perm (Fin n))) (E : W n →₀ IntLaurentPolynomialRing n) (Q : IntLaurentPolynomialRing n) (m : ℕ)
    (hz : ∀ t ∈ G, t ≠ 1 → lc (fun g => act t (laurentMonomial₃ g)) E = 0)
    (hQ : Del n ^ m = lc (fun g => act 1 (laurentMonomial₃ g)) E * Q) (t : Perm (Fin n)) (ht : t ∈ G) :
    lc (fun g => act t (laurentMonomial₃ g)) (TwistDifferenceOperator G E Q m) = 0 := by
  rw [lc_Op, Finset.sum_eq_single (⟨t, ht⟩ : G)]
  · show _ - act t Q * _ = 0
    rw [lc_tw_val, inv_mul_cancel, ← map_mul, mul_comm Q, ← hQ, map_pow, act_Del, laurentMonomial_zero₄, map_one,
      mul_one, sub_self]
  · intro s _ hs
    rw [lc_tw_val, hz _ (G.mul_mem (G.inv_mem s.2) ht), map_zero, mul_zero]
    intro h1
    apply hs
    ext1
    exact inv_mul_eq_one.1 h1
  · intro h; exact absurd (Finset.mem_univ _) h

theorem core (G : Subgroup (Perm (Fin n))) (f : W n → IntLaurentPolynomialRing n)
    (hinv : ∀ s ∈ G, ∀ M, act s (f M) = f M)
    (hann : ∀ F : W n →₀ IntLaurentPolynomialRing n, (∀ s ∈ G, lc (fun g => act s (laurentMonomial₃ g)) F = 0) →
      ∀ᶠ M in deep n, lc (fun g => f (M + g)) F = 0)
    (hne : ∀ᶠ M in deep n, f M ≠ 0) :
    ∃ (h : IntLaurentPolynomialRing n) (m : ℕ), h ≠ 0 ∧ ∀ᶠ M in deep n, Del n ^ m * f M = ∑ s : G, act s (h * laurentMonomial₃ M) := by
  obtain ⟨E, Q, m, hz, hQ⟩ := exists_E G
  obtain ⟨C, hC⟩ := eigen (fun M => lc (fun w => f (M + w)) E)
    (eventually_all.2 fun r => eigen_step G f hann E hz r)
  have hfin : ∀ᶠ M in deep n, Del n ^ m * f M = ∑ s : G, act s ((Q * C) * laurentMonomial₃ M) := by
    filter_upwards [hann _ (Op_val G E Q m hz hQ), hC] with M h1 h2
    rw [lc_Op, add_zero, sub_eq_zero] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : lc (fun w => f (M + w)) E = laurentMonomial₃ M * C := h2
    have h4 : lc (fun w => f (M + w)) (tw s E) = act s (lc (fun w => f (M + w)) E) :=
      lc_tw_inv s (fun w => f (M + w)) (fun w => hinv s s.2 (M + w)) E
    rw [h4, h3, map_mul, map_mul, map_mul]
    ring
  refine ⟨Q * C, m, ?_, hfin⟩
  intro h0
  obtain ⟨M, hM, hM2⟩ := (hfin.and hne).exists
  have h6 : Del n ^ m * f M = 0 := by
    rw [hM, h0]
    simp
  exact mul_ne_zero (pow_ne_zero _ Del_ne_zero) hM2 h6

end WeightTraceForm
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem gTr (hann : VanishingOperatorsAnnihilate) (_hk : BasedRingDualityBasics) : GTr := by
  intro n R B _ D h2 p G hF
  refine WeightTraceForm.core G (fun M => p.k (D.b (p.v M))) (fun s hs M => hF.1 s hs _) (fun F hz => ?_) ?_
  · have h := hann n R B D h2 p G hF F (fun s hs => by rw [← WeightTraceForm.lc_eq]; exact hz s hs)
    filter_upwards [h] with M hM
    rw [WeightTraceForm.lc_eq]
    exact hM
  · filter_upwards [p.lead] with M hl h0
    have h1 := hl.1
    rw [h0] at h1
    simp at h1

end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace ChamberSignIntegrals
section
variable {n : ℕ}

def WeightedLinearForm (G : W n → ℂ) (f : IntLaurentPolynomialRing n) : ℂ := f.coeff.sum fun w a => (a : ℂ) * G w

theorem weightedLinearForm_add (G : W n → ℂ) (f f' : IntLaurentPolynomialRing n) : WeightedLinearForm G (f + f') = WeightedLinearForm G f + WeightedLinearForm G f' := by
  unfold WeightedLinearForm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · simp
  · intro w a b; push_cast; ring

theorem weightFunctional_zero (G : W n → ℂ) : WeightedLinearForm G 0 = 0 := by simp [WeightedLinearForm]

theorem coeff_smul_monomial_eq_single (c : ℤ) (w : W n) : (c • laurentMonomial₃ w : IntLaurentPolynomialRing n).coeff = Finsupp.single w c := by
  ext v
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial, Finsupp.single_apply]
  split_ifs <;> simp

theorem weightFunctional_smul_monomial (G : W n → ℂ) (c : ℤ) (w : W n) : WeightedLinearForm G (c • laurentMonomial₃ w) = c * G w := by
  unfold WeightedLinearForm
  rw [coeff_smul_monomial_eq_single, Finsupp.sum_single_index]
  simp

theorem weightFunctional_monomial (G : W n → ℂ) (w : W n) : WeightedLinearForm G (laurentMonomial₃ w) = G w := by
  have := weightFunctional_smul_monomial G 1 w
  simpa using this

theorem weightFunctional_bar (G : W n → ℂ) (f : IntLaurentPolynomialRing n) : WeightedLinearForm G (bar f) = WeightedLinearForm (fun w => G (-w)) f := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp [weightFunctional_zero]
  | hadd f f' hf hf' => rw [map_add, weightedLinearForm_add, weightedLinearForm_add, hf, hf']
  | hm w c => rw [map_zsmul, bar_laurentMonomial, weightFunctional_smul_monomial, weightFunctional_smul_monomial]

theorem weightFunctional_const_mul (c : ℂ) (G : W n → ℂ) (f : IntLaurentPolynomialRing n) : WeightedLinearForm (fun w => c * G w) f = c * WeightedLinearForm G f := by
  simp only [WeightedLinearForm, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ee (e : ℤˣ) : ((e : ℤ) : ℂ) * ((e : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

theorem nrm (e : ℤˣ) : ‖((e : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

theorem ss (ε : ℤˣ) (β : W n) : (ε : ℤ) • (ε : ℤ) • β = β := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self]; simp

theorem units_smul_weight_inj (ε : ℤˣ) {a a' : W n} : (ε : ℤ) • a = (ε : ℤ) • a' ↔ a = a' := by
  constructor
  · intro h
    have := congrArg (fun x : W n => (ε : ℤ) • x) h
    simpa only [ss] using this
  · rintro rfl; rfl

theorem gap_smul (ε : ℤˣ) {C : ℤ} {β : W n} (h : Gap C β) : Gap C ((ε : ℤ) • β) := by
  intro i j hij
  have := h i j hij
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using this
  · simp only [Units.val_neg, Units.val_one, Pi.smul_apply, smul_eq_mul]
    rw [show -1 * β i - -1 * β j = -(β i - β j) by ring, abs_neg]
    exact this
end

section
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n) (e ε : ℤˣ)

def sY : Set (W n) := {β | (ε : ℤ) • β ∈ g.Y e}
def sr (β : W n) : B :=
  if h : ∃ ρ, g.k (D.b ρ) = (e : ℤ) • g.Φ ((ε : ℤ) • β) then h.choose else D.o
def sc (ρ : B) (β : W n) : ℂ := ((e : ℤ) : ℂ) * g.co (g.k (D.b ρ)) ((ε : ℤ) • β)
def sA (β β' : W n) : ℂ := g.co (g.Φ ((ε : ℤ) • β)) ((ε : ℤ) • β')

variable {g e ε}

theorem sr_spec {β : W n} (h : β ∈ sY g e ε) :
    g.k (D.b (sr g e ε β)) = (e : ℤ) • g.Φ ((ε : ℤ) • β) := by
  have h' : ∃ ρ, g.k (D.b ρ) = (e : ℤ) • g.Φ ((ε : ℤ) • β) := h
  unfold sr
  rw [dif_pos h']
  exact h'.choose_spec

theorem key (hFi : D.ScalarProductProperties) (hE : g.E) {β : W n} (h : β ∈ sY g e ε) (x : R) :
    g.co (g.k x) ((ε : ℤ) • β) = ((e : ℤ) : ℂ) * (D.b.repr x (sr g e ε β) : ℂ) := by
  have hy : g.k ((e : ℤ) • D.b (sr g e ε β)) = g.Φ ((ε : ℤ) • β) := by
    rw [map_zsmul, sr_spec h, smul_smul, ← Units.val_mul, Int.units_mul_self]; simp
  have h1 := hE.2.2.2.2 x _ _ hy
  have hip : D.ip x ((e : ℤ) • D.b (sr g e ε β)) = (e : ℤ) * D.ip x (D.b (sr g e ε β)) := by
    unfold Dat.ip
    rw [map_zsmul, mul_smul_comm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have h5 := hFi.2.2.2.2.1 x (sr g e ε β)
  unfold Gal.co
  rw [← h1, hip, h5]
  push_cast
  rfl

variable (g) in
def coH (hFa : g.CoefficientLinearity) (γ : W n) : IntLaurentPolynomialRing n →+ ℂ := AddMonoidHom.mk' (fun f => g.co f γ) fun f f' => hFa.1 f f' γ

theorem co_sum (hFa : g.CoefficientLinearity) {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (γ : W n) :
    g.co (∑ i ∈ s, f i) γ = ∑ i ∈ s, g.co (f i) γ :=
  map_sum (coH g hFa γ) f s

theorem co_monomial_mul (hFa : g.CoefficientLinearity) (w : W n) (f : IntLaurentPolynomialRing n) (γ : W n) :
    g.co (laurentMonomial₃ w * f) γ = g.co f (γ - w) := by
  rw [hFa.2.2.1]
  exact weightFunctional_monomial (fun w => g.co f (γ - w)) w

theorem co_repr (hFa : g.CoefficientLinearity) (x : R) (γ : W n) :
    g.co (g.k x) γ = (D.b.repr x).sum fun ρ m => (m : ℂ) * g.co (g.k (D.b ρ)) γ := by
  let F : R →+ ℂ := (coH g hFa γ).comp (g.k : R →+* IntLaurentPolynomialRing n).toAddMonoidHom
  have : F x = (D.b.repr x).sum fun ρ m => (m : ℂ) * g.co (g.k (D.b ρ)) γ := by
    conv_lhs => rw [← D.b.linearCombination_repr x, Finsupp.linearCombination_apply]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun ρ _ => ?_
    change g.co (g.k (_ • D.b ρ)) γ = _
    rw [map_zsmul, hFa.2.1]
  exact this

variable {κ : R}

theorem s_adj (hFi : D.ScalarProductProperties) (hE : g.E) (hFa : g.CoefficientLinearity)
    (hκ : g.k κ = ∑ i, laurentMonomial₃ ((ε : ℤ) • er i)) {β : W n} (h : β ∈ sY g e ε) (ρ : B) :
    ((D.b.repr (D.θ κ * D.b (sr g e ε β)) ρ : ℤ) : ℂ) = ∑ i, sc g e ε ρ (β - er i) := by
  have h1 : ∑ i, sc g e ε ρ (β - er i) = ((e : ℤ) : ℂ) * g.co (g.k (κ * D.b ρ)) ((ε : ℤ) • β) := by
    rw [map_mul, hκ, Finset.sum_mul, co_sum hFa, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [co_monomial_mul hFa, sc, smul_sub]
  rw [h1, key hFi hE h, ← mul_assoc, ee, one_mul]
  have h2 : D.b.repr (D.θ κ * D.b (sr g e ε β)) ρ = D.b.repr (κ * D.b ρ) (sr g e ε β) := by
    rw [← hFi.2.2.2.2.1 (D.θ κ * D.b (sr g e ε β)) ρ, ← hFi.2.2.2.2.1 (κ * D.b ρ) (sr g e ε β), mul_comm κ,
      hFi.2.2.1 (D.b ρ) κ, hFi.2.2.2.2.2.1]
  rw [h2]

theorem signed_coeff_eq_pair_value (hFa : g.CoefficientLinearity) {β : W n} (h : β ∈ sY g e ε) (β' : W n) :
    sc g e ε (sr g e ε β) β' = sA g ε β β' := by
  rw [sc, sr_spec h, hFa.2.1, ← mul_assoc, ee, one_mul, sA]

theorem signed_coeff_product_recurrence (hFa : g.CoefficientLinearity) (hΦ : ∀ γ, bar (g.k κ) * g.Φ γ = ∑ r, g.Φ (γ - (ε : ℤ) • er r))
    {β : W n} (h : β ∈ sY g e ε) (β' : W n) :
    ((D.b.repr (D.θ κ * D.b (sr g e ε β))).sum fun ρ m => (m : ℂ) * sc g e ε ρ β') =
      ∑ i, sA g ε (β - er i) β' := by
  have h1 : ((D.b.repr (D.θ κ * D.b (sr g e ε β))).sum fun ρ m => (m : ℂ) * sc g e ε ρ β') =
      ((e : ℤ) : ℂ) * g.co (g.k (D.θ κ * D.b (sr g e ε β))) ((ε : ℤ) • β') := by
    rw [co_repr hFa]
    simp only [sc, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, map_mul, sr_spec h, g.star, mul_smul_comm, hFa.2.1, ← mul_assoc, ee, one_mul, hΦ, co_sum hFa]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sA, smul_sub]

theorem s_orth (hFj : g.CoefficientOrbitExpansion) : Orth (sA g ε) := by
  intro η hη a a'
  obtain ⟨C, hC⟩ := hFj.2.2.2.2 η hη ((ε : ℤ) • a) ((ε : ℤ) • a')
  refine ⟨C, fun β hβ => ?_⟩
  have := hC ((ε : ℤ) • β) (gap_smul ε hβ)
  simp only [units_smul_weight_inj, ← smul_add] at this
  exact this

theorem s_cl (hFc : g.CoefficientNormBounds) (η : ℝ) (hη : η > 0) (F : Finset (W n)) :
    ∃ C, ∀ γ, Gap C γ → ∀ ρ, ∑ a ∈ F, ‖sc g e ε ρ (γ + a)‖ ^ 2 ≤ 1 + η := by
  obtain ⟨C, hC⟩ := hFc.1 η hη (F.image fun a => (ε : ℤ) • a)
  refine ⟨C, fun γ hγ ρ => ?_⟩
  have := hC ((ε : ℤ) • γ) (gap_smul ε hγ) ρ
  rw [Finset.sum_image fun a _ a' _ h => (units_smul_weight_inj ε).1 h] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) this
  rw [sc, norm_mul, nrm, one_mul, smul_add]

theorem s_f1 (hFc : g.CoefficientNormBounds) : ∃ η > (0 : ℝ), ∃ C, ∀ β ρ, Gap C β → ‖sc g e ε ρ β - 1‖ ≤ η → β ∈ sY g e ε := by
  obtain ⟨η, hη, C, hC⟩ := hFc.2
  exact ⟨η, hη, C, fun β ρ hβ h => ⟨ρ, hC _ ρ e (gap_smul ε hβ) h⟩⟩

theorem exists_chamberSetting (hFi : D.ScalarProductProperties) (hE : g.E) (hFa : g.CoefficientLinearity) (hFj : g.CoefficientOrbitExpansion) (hFc : g.CoefficientNormBounds)
    (hκ : g.k κ = ∑ i, laurentMonomial₃ ((ε : ℤ) • er i))
    (hΦ : ∀ γ, bar (g.k κ) * g.Φ γ = ∑ r, g.Φ (γ - (ε : ℤ) • er r))
    (hθ : ∀ c, 0 ≤ D.b.repr (D.θ κ) c) (h' : IntLaurentPolynomialRing n) (h0 : h' ≠ 0)
    (hint : ∀ f β, ∃ z : ℤ, WeightedLinearForm (fun w => g.co f ((ε : ℤ) • (β - w))) h' = z)
    (hl2 : ∃ m : ℕ, MemLp (fun t => ev t (Del n ^ m) / ev t h') 2 (dz n)) :
    ∃ X : Cx n B, X.Y = {β | (ε : ℤ) • β ∈ g.Y e} := by
  refine ⟨{ Y := sY g e ε, r := sr g e ε, P := fun a => D.b.repr (D.θ κ * D.b a), c := sc g e ε,
            A := sA g ε, h := h', Pp := ?_, e3 := ?_, adj := ?_, cA := ?_, sumCoeffEqShiftSum := ?_, orth := s_orth hFj,
            cl := fun η hη F => s_cl hFc η hη F, f1 := s_f1 hFc, int := ?_, h0 := h0, l2 := hl2 }, rfl⟩
  · intro a c
    refine hFi.2.2.2.2.2.2.2 _ _ hθ (fun c => ?_) c
    rw [D.b.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  · intro β h ρ
    rw [sc, key hFi hE h, ← mul_assoc, ee, one_mul, D.b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · intro β h ρ
    exact s_adj hFi hE hFa hκ h ρ
  · intro β h β'
    exact signed_coeff_eq_pair_value hFa h β'
  · intro β h β'
    exact signed_coeff_product_recurrence hFa hΦ h β'
  · intro ρ β
    obtain ⟨z, hz⟩ := hint (g.k (D.b ρ)) β
    refine ⟨(e : ℤ) * z, ?_⟩
    have := weightFunctional_const_mul ((e : ℤ) : ℂ) (fun w => g.co (g.k (D.b ρ)) ((ε : ℤ) • (β - w))) h'
    rw [hz] at this
    push_cast
    exact this
end
end ChamberSignIntegrals
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace ChamberSignIntegrals
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} {g : Gal D n}

theorem l2_bar (hE : g.E) : MemLp (fun t => ev t (Del n ^ g.m) / ev t (bar g.h)) 2 (dz n) := by
  refine MemLp.mono hE.2.2.1
    ((continuous_ev _).measurable.div (continuous_ev _).measurable).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Gal.u, norm_div, ev_bar, RCLike.norm_conj, le_refl]

theorem int_one (hFa : g.CoefficientLinearity) (f : IntLaurentPolynomialRing n) (β : W n) :
    ∃ z : ℤ, WeightedLinearForm (fun w => g.co f (((1 : ℤˣ) : ℤ) • (β - w))) g.h = z := by
  refine ⟨(Del n ^ g.m * f).coeff β, ?_⟩
  simp only [Units.val_one, one_smul]
  exact hFa.2.2.2.1 f β

theorem int_neg (hFa : g.CoefficientLinearity) (f : IntLaurentPolynomialRing n) (β : W n) :
    ∃ z : ℤ, WeightedLinearForm (fun w => g.co f (((-1 : ℤˣ) : ℤ) • (β - w))) (bar g.h) = z := by
  refine ⟨(Del n ^ g.m * f).coeff (-β), ?_⟩
  rw [weightFunctional_bar]
  have := hFa.2.2.2.1 f (-β)
  rw [← this]
  refine congrArg (fun G => WeightedLinearForm G g.h) (funext fun w => ?_)
  congr 1
  ext i
  simp
  ring
end ChamberSignIntegrals

theorem cxE : ChamberSettingsExist := by
  intro n R B _ D _ g hFi hE hFa hFj hFc e ε
  have hb : g.k (D.θ D.π) = bar (e1 n) := g.sh.2.2
  have ha : g.k D.π = e1 n := g.sh.2.1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ChamberSignIntegrals.exists_chamberSetting (κ := D.π) hFi hE hFa hFj hFc ?_ ?_ hFi.2.2.2.1 g.h g.h0
      (ChamberSignIntegrals.int_one hFa) ⟨g.m, hE.2.2.1⟩
    · simp [ha, e1]
    · intro γ
      rw [ha, hFa.2.2.2.2.2.1]
      simp
  · refine ChamberSignIntegrals.exists_chamberSetting (κ := D.θ D.π) hFi hE hFa hFj hFc ?_ ?_ ?_ (bar g.h)
      (fun h => g.h0 (bar_injective (by simpa using h))) (ChamberSignIntegrals.int_neg hFa) ⟨g.m, ChamberSignIntegrals.l2_bar hE⟩
    · simp [hb, e1, map_sum]
    · intro γ
      rw [hb, bar_bar, hFa.2.2.2.2.1]
      simp
    · intro c
      rw [hFi.2.1]
      exact D.πp c
end SchurFunctorLifts
end
end
