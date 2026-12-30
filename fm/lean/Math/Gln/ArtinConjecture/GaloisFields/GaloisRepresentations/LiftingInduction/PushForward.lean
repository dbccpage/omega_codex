import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIteration
variable {A B : Type} [CommRing A] [CommRing B]

theorem adic_surj (I : Ideal A) [IsPrecomplete I A] (f : A →+* B) (hf : Function.Surjective f) :
    IsPrecomplete (I.map f) B := by
  refine ⟨fun u hu => ?_⟩
  have key : ∀ n (a : {a : A // f a = u n}), ∃ b : {b : A // f b = u (n + 1)}, a.1 - b.1 ∈ I ^ n := by
    intro n a
    have h := hu (Nat.le_succ n)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow] at h
    obtain ⟨e, he, h'⟩ := (Ideal.mem_map_iff_of_surjective f hf).1 h
    refine ⟨⟨a.1 - e, ?_⟩, by simpa using he⟩
    rw [map_sub, a.2, h']
    simp
  choose nx hnx using key
  let g : ∀ n, {a : A // f a = u n} := fun n =>
    Nat.rec ⟨Function.surjInv hf (u 0), Function.surjInv_eq hf (u 0)⟩ (fun k a => nx k a) n
  have hg : ∀ {m n}, m ≤ n → (g m).1 - (g n).1 ∈ I ^ m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have := Ideal.pow_le_pow_right hk (hnx k (g k))
      have := add_mem ih this
      simpa [g] using this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I A) (f := fun n => (g n).1)
    (fun h => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact hg h)
  refine ⟨f L, fun n => ?_⟩
  have h := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h ⊢
  have := Ideal.mem_map_of_mem f h
  rwa [map_sub, (g n).2, Ideal.map_pow] at this

theorem jac_comap [IsLocalRing A] [IsLocalRing B] (f : A →+* B) (hf : Function.Surjective f) :
    (Ring.jacobson B).comap f = Ring.jacobson A := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.ringJacobson_eq_maximalIdeal]
  have := Ideal.comap_isMaximal_of_surjective f hf (K := IsLocalRing.maximalIdeal B)
  exact IsLocalRing.eq_maximalIdeal inferInstance

theorem completeLocal_of_surjective [Nontrivial B] {p : ℕ} (h : IsCompleteNoetherianLocal₅ p A) (f : A →+* B) (hf : Function.Surjective f) : IsCompleteNoetherianLocal₅ p B := by
  have := h.noeth
  have := h.loc
  have hB : IsLocalRing B := IsLocalRing.of_surjective' f hf
  have hn : IsNoetherianRing B := isNoetherianRing_of_surjective A B f hf
  have hm : (Ring.jacobson A).map f = Ring.jacobson B := by
    rw [← jac_comap f hf, Ideal.map_comap_of_surjective f hf]
  refine ⟨hn, hB, ?_, ?_, ?_⟩
  · have := h.isAdicComplete₂
    have h1 := adic_surj (Ring.jacobson A) f hf
    rw [hm] at h1
    have h2 : IsHausdorff (Ring.jacobson B) B := IsHausdorff.of_isLocalRing _ _ (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top)
    exact ⟨⟩
  · have := h.fin
    exact Finite.of_surjective (Ideal.quotientMap (Ring.jacobson B) f (jac_comap f hf).ge)
      (Ideal.quotientMap_surjective hf)
  · have := Ideal.mem_map_of_mem f h.ch
    rwa [hm, map_natCast] at this

theorem completeLocal_of_surjective_target {p : ℕ} [IsLocalRing A] [IsNoetherianRing A] (hc : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
    (f : A →+* B) (hf : Function.Surjective f) (h : IsCompleteNoetherianLocal₅ p B) : IsCompleteNoetherianLocal₅ p A := by
  have := h.loc
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hc
  · have := h.fin
    exact Finite.of_injective (Ideal.quotientMap (Ring.jacobson B) f (jac_comap f hf).ge)
      (Ideal.quotientMap_injective' (jac_comap f hf).le)
  · rw [← jac_comap f hf, Ideal.mem_comap, map_natCast]; exact h.ch

variable {n : ℕ}
theorem map_th (f : A →+* B) (u : ℤˣ) (X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  unfold th
  split_ifs
  · rfl
  · ext i j
    simp [inverseTranspose₆, ← map_inv]

theorem jac_map (f : A →+* B) (hf : Function.Surjective f) : (Ring.jacobson A).map f ≤ Ring.jacobson B := by
  have : RingHomSurjective f := ⟨hf⟩
  exact Ideal.map_le_iff_le_comap.2 (Ring.le_comap_jacobson f)

theorem lift_push {δ s : Qb} {F : Fld} {r : Rep n A} (h : ArtinGalois.Lift.IsLift δ s F r) (f : A →+* B)
    (hf : Function.Surjective f) : ArtinGalois.Lift.IsLift δ s F (push f r) where
  hom := fun a ha b hb => by
    simp only [push]
    rw [h.hom a ha b hb, map_mul, map_th]
  cont := fun N => by
    obtain ⟨U, hU, h'⟩ := h.cont N
    refine ⟨U, hU, fun g hg hg' i j => ?_⟩
    have h1 := Ideal.mem_map_of_mem f (h' g hg hg' i j)
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono (jac_map f hf) N h1
    simpa [push, Matrix.one_apply, apply_ite f] using h2
  red := fun g hg i j => by
    have h1 := jac_map f hf (Ideal.mem_map_of_mem f (h.red g hg i j))
    simpa [push, sg, Matrix.diagonal_apply, apply_ite f] using h1

theorem unr_push {δ : Qb} {F : Fld} {T T' : Ideal Zb → Prop} {r : Rep n A} (h : UnrOff δ F T r) (f : A →+* B)
    (hT : ∀ P, T P → T' P) : UnrOff δ F T' (push f r) := fun P hP hS g hg => by
  obtain ⟨h1, h2⟩ := h P hP (fun x => hS (hT P x)) g hg
  exact ⟨by simp [push, h1], h2⟩

theorem std_push {D : Type} [CommRing D] {δ : Qb} {F₀ F : Fld} {V : Finset (Ideal Zb)} {ρl : Ideal Zb → Rep n D}
    {g : D →+* A} {r : Rep n A} (h : ArtinGalois.Lift.Std δ F₀ F V ρl g r) (f : A →+* B) :
    ArtinGalois.Lift.Std δ F₀ F V ρl (f.comp g) (push f r) := fun P hP x hx => by
  obtain ⟨X, hX⟩ := h P hP x hx
  refine ⟨Matrix.GeneralLinearGroup.map f X, fun y hy => ?_⟩
  simp only [push]
  rw [hX y hy, map_mul, map_mul, map_inv]
  rfl

theorem agree_trans {H : Subgroup G} {J J' J'' C C' : Ideal A} {a : Rep n (A ⧸ J)} {b : Rep n (A ⧸ J')}
    {c : Rep n (A ⧸ J'')} (h : Agree H _ _ C a b) (h' : Agree H _ _ C' b c) (hC : C ≤ C') :
    Agree H _ _ C' a c := fun g hg i j x z hx hz => by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((b g).val i j)
  simpa using add_mem (hC (h g hg i j x y hx hy)) (h' g hg i j y z hy hz)

theorem agree_factor {H : Subgroup G} {J J' C : Ideal A} (hJ : J ≤ J') (hC : J' ≤ C) (r : Rep n (A ⧸ J)) :
    Agree H _ _ C (push (Ideal.Quotient.factor hJ) r) r := fun g _ i j a a' ha ha' => by
  refine hC ((Ideal.Quotient.mk_eq_mk_iff_sub_mem a a').1 ?_)
  rw [ha, ← Ideal.Quotient.factor_mk hJ a', ha']
  rfl

theorem pa_le_pa_of_le (p : ℕ) (J : Ideal A) {i j : ℕ} (h : i ≤ j) : pa p j J ≤ pa p i J :=
  Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h))

theorem gal_anti {k k' : Fld} (h : k ≤ k') {g : G} (hg : g ∈ Gal k') : g ∈ Gal k :=
  IntermediateField.fixingSubgroup_antitone h hg

theorem gal_fix {k : Fld} {g : G} (hg : g ∈ Gal k) {x : Qb} (hx : x ∈ k) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

end ArtinGaloisProofs.LiftingIteration
