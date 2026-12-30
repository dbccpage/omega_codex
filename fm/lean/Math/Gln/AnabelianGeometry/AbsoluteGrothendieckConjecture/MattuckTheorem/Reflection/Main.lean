import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Reflection.ImplicitFunction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Reflection.ClassVanishing

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm dv RiemannRochSubspace₄)
noncomputable section
section
variable {C : Type} [NontriviallyNormedField C] [IsAlgClosed C] [CharZero C] {X : Cv C} {E : Type} {𝓕 : Filter E}

theorem tendsto_value_chartAtPlace {u y : X.F} {pl : C → Place C X.F} (h : IsChartAtPlace u y pl) {f : X.F} (hf : f ∈ (pl 0).1) {s : E → C}
    (hs : Tendsto s 𝓕 (𝓝 0)) : Tendsto (fun p : E => vl (pl (s p)) f) 𝓕 (𝓝 (vl (pl 0) f)) := by
  obtain ⟨-, d, hd, -⟩ := h.reg f hf
  exact hd.hasDerivAt.continuousAt.tendsto.comp hs
theorem eventually_places_ne_of_tendsto_value {P Q : E → Place C X.F} {Z Z' : Place C X.F} (h : Z ≠ Z')
    (hP : ∀ f ∈ Z.1, Tendsto (fun p : E => vl (P p) f) 𝓕 (𝓝 (vl Z f)))
    (hQ : ∀ f ∈ Z'.1, Tendsto (fun p : E => vl (Q p) f) 𝓕 (𝓝 (vl Z' f))) : ∀ᶠ p : E in 𝓕, P p ≠ Q p := by
  obtain ⟨f, h1, h2, h3⟩ := exists_function_separating_places h
  filter_upwards [((hP f h1).sub (hQ f h2)).eventually_ne (sub_ne_zero.2 h3)] with p hp e
  exact hp (by rw [e, sub_self])
theorem eventually_injective_and_divisor_eq_zero {I : Type} [Fintype I] {P : I → E → Place C X.F} {Z : I → Place C X.F} (hZ : Function.Injective Z)
    (hP : ∀ i : I, ∀ f ∈ (Z i).1, Tendsto (fun p : E => vl (P i p) f) 𝓕 (𝓝 (vl (Z i) f))) {H : Dv C X.F}
    (hH : ∀ i : I, H (Z i) = 0) :
    ∀ᶠ p : E in 𝓕, Function.Injective (fun i : I => P i p) ∧ ∀ i : I, H (P i p) = 0 := by
  have h1 : ∀ᶠ p : E in 𝓕, ∀ i j : I, i ≠ j → P i p ≠ P j p :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases h : i = j
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (eventually_places_ne_of_tendsto_value (hZ.ne h) (hP i) (hP j)).mono fun _ hp _ => hp
  have h2 : ∀ᶠ p : E in 𝓕, ∀ i : I, ∀ V ∈ H.support, P i p ≠ V :=
    eventually_all.2 fun i => (eventually_all_finset _).2 fun V hV =>
      eventually_places_ne_of_tendsto_value (Q := fun _ => V) (fun e : Z i = V => Finsupp.mem_support_iff.1 hV (e ▸ hH i)) (hP i)
        fun _ _ => tendsto_const_nhds
  filter_upwards [h1, h2] with p p1 p2
  exact ⟨fun i j e => by_contra fun h => p1 i j h e,
    fun i => by_contra fun h => p2 i _ (Finsupp.mem_support_iff.2 h) rfl⟩
end

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]

theorem nonspecialDivisorReflection_holds (X : Cv C) : NonspecialDivisorReflection X := by
  intro g A B _ _ uA yA uB yB pA pB hg hB cA cB iA iB hAB h1
  classical
  have hZ : Function.Injective (Sum.elim (fun i : A => pA i 0) (fun j : B => pB j 0)) :=
    Function.Injective.sumElim iA iB hAB
  obtain ⟨ψ, H, e, h0, hd, hH, ho, he, hv, hs⟩ := exists_adapted_basis_linearSystem hg hB hZ h1
  have hψ : ∀ i : A ⊕ B, Val (Sum.elim (fun i : A => pA i 0) (fun j : B => pB j 0) i) ψ 0 :=
    fun i => place_val_zero_iff.2 (Or.inr (ho i).ge)
  have hε : ∀ i m : A, vl (pA i 0) (e m) = (if m = i then 1 else 0) ∧
      ∃ d : C, HasStrictDerivAt (fun a : C => vl (pA i a) (e m)) d 0 := fun i m =>
    ⟨hv i m, ((cA i).reg _ (mem_place_of_mem_linearSystem (he m) (hH (.inl i)))).2.imp fun _ h => h.1⟩
  obtain ⟨l, β, L, b0, bd, hb⟩ := exists_implicit_function_of_linear_system (fun (i : A) (a : C) => vl (pA i a) ψ) (fun (j : B) (a : C) => vl (pB j a) ψ)
    (fun (i m : A) (a : C) => vl (pA i a) (e m)) (fun (j : B) (m : A) (a : C) => vl (pB j a) (e m))
    (fun i => ⟨vl_eq_of_val (hψ (.inl i)), ((cA i).reg _ (mem_place_of_val₈ (hψ (.inl i)))).2.imp fun _ h => h.1⟩)
    (fun j => ⟨vl_eq_of_val (hψ (.inr j)), ((cB j).reg _ (mem_place_of_val₈ (hψ (.inr j)))).2.imp fun _ h => ⟨h.1, h.2 (ho (.inr j))⟩⟩)
    hε (fun j m => ((cB j).reg _ (mem_place_of_mem_linearSystem (he m) (hH (.inr j)))).2.imp fun _ h => h.1)
  refine ⟨β, L, b0, bd, ?_⟩
  have t1 : Tendsto (fun p : (A → C) × (B → C) => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have hn := eventually_injective_and_divisor_eq_zero (𝓕 := 𝓝 (0 : (A → C) × (B → C)))
    (P := fun (i : A ⊕ B) (p : (A → C) × (B → C)) => Sum.elim (fun i : A => pA i (p.1 i)) (fun j : B => pB j (p.2 j)) i)
    hZ (by
      rintro (i | j) f hf
      · exact tendsto_value_chartAtPlace (cA i) hf (((continuous_apply i).comp continuous_fst).tendsto' _ _ rfl)
      · exact tendsto_value_chartAtPlace (cB j) hf (((continuous_apply j).comp continuous_snd).tendsto' _ _ rfl)) hH
  filter_upwards [hb, hn, t1.eventually (eventually_eq_zero_of_sum_mul_eq_zero (fun (i m : A) (a : C) => vl (pA i a) (e m)) hε)] with p p1 p2 p3
  have h2 := sum_class_eq_zero_iff_forall_value_eq_zero h0 hd hH ho he hv hs p2.1 p2.2 (l p.1) p1.1 p3
  rw [Fintype.sum_sum_type] at h2
  exact h2.trans p1.2

end
end AbsoluteGrothendieck.CurvePlaceCharts
