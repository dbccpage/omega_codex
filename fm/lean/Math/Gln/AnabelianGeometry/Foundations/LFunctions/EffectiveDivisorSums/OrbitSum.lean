import Mathlib

noncomputable section

namespace PadicSections
namespace G

section
variable {X : Type} (f : X → X) (P : X → Prop)

def InForwardOrbit (V W : {x : X // P x}) : Prop := ∃ i : ℕ, f^[i] V.1 = W.1

variable {f P}

theorem exists_iterate_symm_of_periodicPts (hper : ∀ x, x ∈ Function.periodicPts f) {a b : X} {i : ℕ}
    (h : f^[i] a = b) : ∃ j : ℕ, f^[j] b = a := by
  have hn := Function.isPeriodicPt_minimalPeriod f a
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (hper a)
  refine ⟨Function.minimalPeriod f a * i - i, ?_⟩
  rw [← h, ← Function.iterate_add_apply]
  have e : Function.minimalPeriod f a * i - i + i = Function.minimalPeriod f a * i := by
    have : i ≤ Function.minimalPeriod f a * i := Nat.le_mul_of_pos_left i hpos
    omega
  rw [e]
  exact (hn.mul_const i).eq

theorem exists_iterate_eq_of_eqvGen_inForwardOrbit (hper : ∀ x, x ∈ Function.periodicPts f) {a b : {x : X // P x}}
    (h : Relation.EqvGen (InForwardOrbit f P) a b) : ∃ i : ℕ, f^[i] a.1 = b.1 := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨0, rfl⟩
  | symm x y _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact exists_iterate_symm_of_periodicPts hper hi
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨i, hi⟩ := ih1
    obtain ⟨j, hj⟩ := ih2
    exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

theorem exists_iterate_quot_out_eq (hper : ∀ x, x ∈ Function.periodicPts f) (V : {x : X // P x}) :
    ∃ i : ℕ, f^[i] (Quot.out (Quot.mk (InForwardOrbit f P) V)).1 = V.1 := by
  apply exists_iterate_eq_of_eqvGen_inForwardOrbit hper
  apply Quot.eqvGen_exact
  rw [Quot.out_eq]

theorem minimalPeriod_quot_out_mk (hper : ∀ x, x ∈ Function.periodicPts f) (V : {x : X // P x}) :
    Function.minimalPeriod f (Quot.out (Quot.mk (InForwardOrbit f P) V)).1 =
      Function.minimalPeriod f V.1 := by
  obtain ⟨i, hi⟩ := exists_iterate_quot_out_eq hper V
  rw [← hi, Function.minimalPeriod_apply_iterate (hper _)]

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {X : Type} {f : X → X} {P : X → Prop}

theorem iterate_invariant_iff (hP : ∀ x, P (f x) ↔ P x) (i : ℕ) (x : X) : P (f^[i] x) ↔ P x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', hP, ih]

theorem quot_mk_inForwardOrbit_iterate (hP : ∀ x, P (f x) ↔ P x) (x : {x : X // P x}) (i : ℕ) :
    Quot.mk (InForwardOrbit f P) ⟨f^[i] x.1, (iterate_invariant_iff hP i x.1).2 x.2⟩ =
      Quot.mk (InForwardOrbit f P) x :=
  (Quot.sound ⟨i, rfl⟩).symm

theorem finsum_eq_finsum_orbit_minimalPeriod_mul {R : Type} [CommRing R] (hper : ∀ x, x ∈ Function.periodicPts f)
    (hP : ∀ x, P (f x) ↔ P x) (m : ℕ) (hA : {x : X | f^[m] x = x}.Finite) (g : X → R)
    (h : Quot (InForwardOrbit f P) → R)
    (hg : ∀ (V : X) (hV : P V), f^[m] V = V → g V = h (Quot.mk _ ⟨V, hV⟩)) :
    ∑ᶠ (V : X) (_ : f^[m] V = V ∧ P V), g V =
      ∑ᶠ O ∈ {O : Quot (InForwardOrbit f P) | Function.minimalPeriod f (Quot.out O).1 ∣ m},
        (Function.minimalPeriod f (Quot.out O).1 : R) * h O := by
  set A : Set X := {V | f^[m] V = V ∧ P V} with hAdef
  have hAfin : A.Finite := hA.subset fun V hV => hV.1
  set d : Quot (InForwardOrbit f P) → ℕ := fun O => Function.minimalPeriod f (Quot.out O).1 with hd
  have hinj : Function.Injective fun O : Quot (InForwardOrbit f P) => (Quot.out O).1 := by
    intro O O' e
    have e' : Quot.out O = Quot.out O' := Subtype.ext e
    rw [← Quot.out_eq O, ← Quot.out_eq O', e']
  have hBfin : {O : Quot (InForwardOrbit f P) | d O ∣ m}.Finite :=
    (hAfin.preimage hinj.injOn).subset fun O hO =>
      ⟨(Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hO).eq, (Quot.out O).2⟩
  change ∑ᶠ V ∈ A, g V = ∑ᶠ O ∈ {O : Quot (InForwardOrbit f P) | d O ∣ m}, (d O : R) * h O
  rw [finsum_mem_eq_finite_toFinset_sum _ hAfin, finsum_mem_eq_finite_toFinset_sum _ hBfin]
  calc ∑ V ∈ hAfin.toFinset, g V
      = ∑ x ∈ hBfin.toFinset.sigma (fun O => Finset.range (d O)), h x.1 := by
        symm
        apply Finset.sum_bij (fun x _ => f^[x.2] (Quot.out x.1).1)
        · rintro ⟨O, i⟩ hx
          simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            Finset.mem_range] at hx
          rw [Set.Finite.mem_toFinset]
          refine ⟨?_, (iterate_invariant_iff hP i _).2 (Quot.out O).2⟩
          have hx1 : f^[m] (Quot.out O).1 = (Quot.out O).1 :=
            (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hx.1).eq
          show f^[m] (f^[i] (Quot.out O).1) = f^[i] (Quot.out O).1
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hx1]
        · rintro ⟨O, i⟩ hx ⟨O', i'⟩ hx' e
          simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            Finset.mem_range] at hx hx'
          simp only at e
          have hO : O = O' := by
            rw [← Quot.out_eq O, ← Quot.out_eq O', ← quot_mk_inForwardOrbit_iterate hP (Quot.out O) i,
              ← quot_mk_inForwardOrbit_iterate hP (Quot.out O') i']
            congr 1
            exact Subtype.ext e
          subst hO
          have hi : i = i' :=
            Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hx.2) (Set.mem_Iio.2 hx'.2) e
          subst hi
          rfl
        · intro V hV
          rw [Set.Finite.mem_toFinset] at hV
          set W : {x : X // P x} := ⟨V, hV.2⟩
          have hdW : d (Quot.mk _ W) = Function.minimalPeriod f V := minimalPeriod_quot_out_mk hper W
          obtain ⟨i, hi⟩ := exists_iterate_quot_out_eq hper W
          have hpos : 0 < d (Quot.mk _ W) := by
            rw [hdW]; exact Function.minimalPeriod_pos_of_mem_periodicPts (hper V)
          refine ⟨⟨Quot.mk _ W, i % d (Quot.mk _ W)⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
              Finset.mem_range]
            refine ⟨?_, Nat.mod_lt _ hpos⟩
            rw [hdW]
            exact Function.isPeriodicPt_iff_minimalPeriod_dvd.1 hV.1
          · show f^[i % Function.minimalPeriod f (Quot.out (Quot.mk _ W)).1]
              (Quot.out (Quot.mk _ W)).1 = V
            rw [Function.iterate_mod_minimalPeriod_eq, hi]
        · rintro ⟨O, i⟩ hx
          simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            Finset.mem_range] at hx
          have hmem : P (f^[i] (Quot.out O).1) := (iterate_invariant_iff hP i _).2 (Quot.out O).2
          have hx1 : f^[m] (Quot.out O).1 = (Quot.out O).1 :=
            (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hx.1).eq
          have hfm : f^[m] (f^[i] (Quot.out O).1) = f^[i] (Quot.out O).1 := by
            rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hx1]
          show h O = g (f^[i] (Quot.out O).1)
          rw [hg _ hmem hfm, quot_mk_inForwardOrbit_iterate hP (Quot.out O) i, Quot.out_eq]
    _ = ∑ O ∈ hBfin.toFinset, (d O : R) * h O := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun O _ => ?_
        show ∑ _s ∈ Finset.range (d O), h O = _
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end

end G
end PadicSections
