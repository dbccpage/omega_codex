import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.CompleteIntersections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.AndreFlatness
open Polynomial

variable {A : Type} [CommRing A] (ℓ : ℕ) (ϖ : A) (P : Type) [CommRing P] [Algebra A P]

structure Ambient where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra A R]
  [free : Module.Free A R]
  isPreperfectoid : IsPreperfectoid ℓ (algebraMap A R ϖ)
  π : R →ₐ[A] P
  surjective : Function.Surjective π

attribute [instance] Ambient.ring Ambient.algebra Ambient.free

structure Model where
  C : Type
  [ring : CommRing C]
  [algebra : Algebra A C]
  π : C →ₐ[A] P
  exists_presentation : ∃ (S : Ambient ℓ ϖ P) (l : List S.R) (ψ : S.R →ₐ[A] C), Function.Surjective ψ ∧
    IsRegularList ϖ l ∧ RingHom.ker ψ = Ideal.ofList l ∧ ∀ x, π (ψ x) = S.π x

attribute [instance] Model.ring Model.algebra

variable {ℓ ϖ P}

namespace Ambient

abbrev ofMonoid {R M : Type} [CommRing R] [Algebra A R] [Module.Free A R] [AddCommMonoid M] [Module ℚ≥0 M]
    (h : IsPreperfectoid ℓ (algebraMap A R ϖ)) (π : AddMonoidAlgebra R M →ₐ[A] P)
    (hπ : Function.Surjective π) : Ambient ℓ ϖ P where
  R := AddMonoidAlgebra R M
  free := .trans (S := R)
  isPreperfectoid := by
    rw [IsScalarTower.algebraMap_apply A R]
    exact h.addMonoidAlgebra
  π := π
  surjective := hπ

theorem exists_lift {R M : Type} [CommRing R] [Algebra A R] [AddCommMonoid M] (π : R →ₐ[A] P)
    (F : Multiplicative M →* P) :
    ∃ π' : AddMonoidAlgebra R M →ₐ[A] P, ∀ m r, π' (.single m r) = π r * F (.ofAdd m) :=
  ⟨AddMonoidAlgebra.liftNCAlgHom π F fun _ _ => .all _ _, fun _ _ => AddMonoidAlgebra.liftNC_single _ _ _ _⟩

theorem adjoin_one (S : Ambient ℓ ϖ P) {l : List S.R} (hl : IsRegularList ϖ l) {F : S.R[X]} (hF : F.Monic)
    (b : P) : ∃ (S' : Ambient ℓ ϖ P) (φ : S.R →ₐ[A] S'.R) (w : S'.R), (∀ x, S'.π (φ x) = S.π x) ∧
      S'.π w = b ∧ IsRegularList ϖ (F.eval₂ φ w :: l.map φ) := by
  obtain ⟨π, hπ⟩ := exists_lift (M := ℚ≥0) S.π 1
  obtain ⟨c, hc⟩ := S.surjective (b - 1)
  have e : ∀ x, π (algebraMap S.R _ x) = S.π x := fun x => by simp [hπ]
  refine ⟨ofMonoid S.isPreperfectoid π fun y => (S.surjective y).elim fun x hx => ⟨_, (e x).trans hx⟩,
    IsScalarTower.toAlgHom A S.R (AddMonoidAlgebra S.R ℚ≥0),
    (.single 1 1 + algebraMap S.R _ c : AddMonoidAlgebra S.R ℚ≥0), e, by simp [hπ, hc],
    hl.addMonoidAlgebra, ?_⟩
  change IsRegularMod ϖ (Ideal.ofList (l.map (algebraMap S.R (AddMonoidAlgebra S.R ℚ≥0)))) (aeval _ F)
  intro J _ x hx
  rw [map_sup_ofList_map] at hx ⊢
  exact mem_map_of_monic_mul_mem (hF.comp_X_add_C c) (by rwa [aeval_comp, map_add, aeval_X, aeval_C])

theorem adjoin (S : Ambient ℓ ϖ P) {l : List S.R} (hl : IsRegularList ϖ l) {ι : Type} (s : List ι)
    (hs : s.Nodup) {F : ι → S.R[X]} (hF : ∀ i, (F i).Monic) (b : ι → P) :
    ∃ (S' : Ambient ℓ ϖ P) (φ : S.R →ₐ[A] S'.R) (w : ι → S'.R), (∀ x, S'.π (φ x) = S.π x) ∧
      (∀ i, S'.π (w i) = b i) ∧ IsRegularList ϖ ((s.map fun i => (F i).eval₂ φ (w i)) ++ l.map φ) := by
  classical
  induction s with
  | nil =>
    choose w hw using fun i => S.surjective (b i)
    exact ⟨S, .id _ _, w, fun _ => rfl, hw, by simpa using hl⟩
  | cons i s ih =>
    rw [List.nodup_cons] at hs
    obtain ⟨S₁, φ₁, w₁, hφ₁, hw₁, h₁⟩ := ih hs.2
    obtain ⟨S₂, φ₂, w₂, hφ₂, hw₂, h₂⟩ := S₁.adjoin_one h₁ ((hF i).map (φ₁ : S.R →+* S₁.R)) (b i)
    refine ⟨S₂, φ₂.comp φ₁, fun j => if j = i then w₂ else φ₂ (w₁ j), fun x => (hφ₂ _).trans (hφ₁ x),
      fun j => by by_cases h : j = i <;> simp [h, hw₂, hφ₂, hw₁], ?_⟩
    convert h₂ using 1
    rw [List.map_cons, List.cons_append, List.map_append, List.map_map, List.map_map, eval₂_map]
    refine congrArg₂ _ (by simp; rfl) (congrArg₂ _ (List.map_congr_left fun j hj => ?_) rfl)
    simp only [ne_of_mem_of_not_mem hj hs.1, if_false]
    exact (hom_eval₂ (F j) (φ₁ : S.R →+* S₁.R) (φ₂ : S₁.R →+* S₂.R) (w₁ j)).symm

theorem exists_model (S : Ambient ℓ ϖ P) {l : List S.R} (hl : IsRegularList ϖ l) (h : ∀ f ∈ l, S.π f = 0) :
    ∃ (M : Model ℓ ϖ P) (ψ : S.R →ₐ[A] M.C), (∀ x, M.π (ψ x) = S.π x) ∧ ∀ f ∈ l, ψ f = 0 :=
  have le : Ideal.ofList l ≤ RingHom.ker S.π := Ideal.span_le.2 h
  ⟨⟨S.R ⧸ Ideal.ofList l, Ideal.Quotient.liftₐ _ S.π le, S, l, Ideal.Quotient.mkₐ A _,
      Ideal.Quotient.mk_surjective, hl, Ideal.mk_ker, fun _ => rfl⟩, Ideal.Quotient.mkₐ A _, fun _ => rfl,
    fun _ hf => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)⟩

end Ambient

theorem exists_descend {R C C' : Type} [CommRing R] [CommRing C] [CommRing C'] [Algebra A R] [Algebra A C]
    [Algebra A C'] {ψ : R →ₐ[A] C} (hψ : Function.Surjective ψ) {l : List R}
    (hker : RingHom.ker ψ = Ideal.ofList l) (χ : R →ₐ[A] C') (hχ : ∀ f ∈ l, χ f = 0) :
    ∃ φ : C →ₐ[A] C', ∀ x, φ (ψ x) = χ x :=
  have le : RingHom.ker ψ ≤ RingHom.ker χ := hker.le.trans (Ideal.span_le.2 hχ)
  ⟨AlgHom.liftOfSurjective ψ hψ χ le, AlgHom.liftOfSurjective_apply ψ hψ χ le⟩

namespace Model

theorem nonempty {R : Type} [CommRing R] [Algebra A R] [Module.Free A R]
    (h : IsPreperfectoid ℓ (algebraMap A R ϖ)) (π : R →ₐ[A] P)
    (hP : ∀ b : P, b ∈ Subring.closure (Set.range fun F : Multiplicative ℚ≥0 →* P => F (.ofAdd 1))) :
    Nonempty (Model ℓ ϖ P) := by
  obtain ⟨π', hπ'⟩ := Ambient.exists_lift π (monomials id)
  have : Function.Surjective π' := fun b => Subring.closure_le (t := π'.toRingHom.range).2
    (Set.forall_mem_range.2 fun F => ⟨.single (.single F 1) 1, by simp [hπ']⟩) (hP b)
  exact ((Ambient.ofMonoid h π' this).exists_model (l := []) trivial (by simp)).nonempty

variable (M : Model ℓ ϖ P)

theorem surjective : Function.Surjective M.π := by
  obtain ⟨S, l, ψ, -, -, -, hπ⟩ := M.exists_presentation
  exact fun y => (S.surjective y).elim fun x hx => ⟨_, (hπ x).trans hx⟩

theorem pow_eq : algebraMap A M.C ϖ ^ ℓ = ℓ := by
  obtain ⟨S, l, ψ, -⟩ := M.exists_presentation
  simpa using congrArg ψ S.isPreperfectoid.pow_eq

theorem exists_dvd_sub_pow (c : M.C) : ∃ b, (ℓ : M.C) ∣ c - b ^ ℓ := by
  obtain ⟨S, l, ψ, hψ, -⟩ := M.exists_presentation
  obtain ⟨c, rfl⟩ := hψ c
  obtain ⟨b, hb⟩ := S.isPreperfectoid.surjective c
  exact ⟨ψ b, by simpa using map_dvd ψ hb⟩

theorem isFlatMod : IsFlatMod ϖ (⊥ : Ideal M.C) := by
  obtain ⟨S, l, ψ, hψ, hl, hker, -⟩ := M.exists_presentation
  have key : ∀ (J : Ideal A) x, ψ x ∈ J.map (algebraMap A M.C) ⊔ ⊥ ↔
      x ∈ J.map (algebraMap A S.R) ⊔ Ideal.ofList l := fun J x => by
    rw [sup_bot_eq, ← ψ.comp_algebraMap, ← Ideal.map_map, ← hker]
    exact SetLike.ext_iff.1 (Ideal.comap_map_of_surjective (ψ : S.R →+* M.C) hψ _) x
  intro J a N hN c hc
  obtain ⟨c, rfl⟩ := hψ c
  exact (key _ _).2 (hl.isFlatMod J a N hN c ((key _ _).1 (by rwa [map_mul, ψ.commutes])))

theorem regular (hϖ : ∀ a, ϖ * a = 0 → a = 0) (c : M.C) (hc : algebraMap A M.C ϖ * c = 0) : c = 0 := by
  have := M.isFlatMod ⊥ ϖ 1 (by simp) c (by simp [hc])
  rwa [show (⊥ : Ideal A).colon {ϖ} = ⊥ from eq_bot_iff.2 fun a ha =>
    hϖ a ((mul_comm _ _).trans (Submodule.mem_colon_singleton.1 ha)), Ideal.map_bot, sup_idem] at this

theorem exists_roots {ι : Type} [Fintype ι] {F : ι → M.C[X]} (hF : ∀ i, (F i).Monic) {b : ι → P}
    (hb : ∀ i, (F i).eval₂ M.π (b i) = 0) :
    ∃ (M' : Model ℓ ϖ P) (φ : M.C →ₐ[A] M'.C), (∀ x, M'.π (φ x) = M.π x) ∧
      ∃ w : ι → M'.C, ∀ i, M'.π (w i) = b i ∧ (F i).eval₂ φ (w i) = 0 := by
  obtain ⟨S, l, ψ, hψ, hl, hker, hπ⟩ := M.exists_presentation
  have : ∀ i, ∃ G : S.R[X], G.map ψ = F i ∧ G.Monic := fun i =>
    (lifts_and_natDegree_eq_and_monic (map_surjective (ψ : S.R →+* M.C) hψ (F i)) (hF i)).imp
      fun G h => ⟨h.1, h.2.2⟩
  choose G hG hGm using this
  obtain ⟨S', χ, w, hχ, hw, hl'⟩ := S.adjoin hl _ (Finset.nodup_toList .univ) hGm b
  have key : ∀ {D : Type} [CommRing D] [Algebra A D] (α : S'.R →ₐ[A] D) (β : M.C →ₐ[A] D),
      (∀ x, β (ψ x) = α (χ x)) → ∀ i, α ((G i).eval₂ χ (w i)) = (F i).eval₂ β (α (w i)) := by
    intro D _ _ α β h i
    rw [← hG, eval₂_map]
    exact (hom_eval₂ _ _ (α : S'.R →+* D) _).trans (congrArg (eval₂ · _ _) (RingHom.ext fun x => (h x).symm))
  obtain ⟨M', ψ', hψ', h₀⟩ := S'.exists_model hl' (by
    simp only [List.forall_mem_append, List.forall_mem_map]
    refine ⟨fun i _ => by rw [key S'.π M.π (by simp [hπ, hχ]), hw, hb], fun f hf => ?_⟩
    rw [hχ, ← hπ, RingHom.mem_ker.1 (hker.ge (Ideal.subset_span hf)), map_zero])
  simp only [List.forall_mem_append, List.forall_mem_map] at h₀
  obtain ⟨φ, hφ⟩ := exists_descend hψ hker (ψ'.comp χ) h₀.2
  exact ⟨M', φ, hψ.forall.2 (by simp [hφ, hψ', hχ, hπ]), fun i => ψ' (w i),
    fun i => ⟨(hψ' _).trans (hw i), (key ψ' φ hφ i).symm.trans (h₀.1 i (by simp))⟩⟩

theorem exists_frobenius (hP : IsPreperfectoid ℓ (algebraMap A P ϖ)) :
    ∃ (M' : Model ℓ ϖ P) (φ : M.C →ₐ[A] M'.C), (∀ x, M'.π (φ x) = M.π x) ∧
      ∀ c, (ℓ : M.C) ∣ c ^ ℓ → algebraMap A M'.C ϖ ∣ φ c := by
  classical
  obtain ⟨S, l, ψ, hψ, hl, hker, hπ⟩ := M.exists_presentation
  have hS := S.isPreperfectoid
  choose g h hg using hS.surjective
  have : ∀ f ∈ l, ∃ b, S.π (g f) = algebraMap A P ϖ * b ∧ b ^ ℓ + S.π (h f) = 0 := fun f hf => by
    have e := congrArg S.π (hg f)
    rw [map_sub, ← hπ f, RingHom.mem_ker.1 (hker.ge (Ideal.subset_span hf)), map_zero, map_pow, map_mul,
      map_natCast] at e
    obtain ⟨b, hb⟩ := hP.injective (S.π (g f)) ⟨-S.π (h f), by linear_combination -e⟩
    rw [hb, ← hP.pow_eq] at e
    exact ⟨b, hb, cancel_pow hP.regular ℓ (by linear_combination -e)⟩
  choose! b hb hb' using this
  obtain ⟨S', χ, w, hχ, hw, hl'⟩ := S.adjoin (hl.roots hS (g := g) fun f => ⟨_, hg f⟩) _ l.nodup_dedup
    (fun f => monic_X_pow_add_C (h f) hS.prime.ne_zero) b
  replace hl' : IsRegularList ϖ ((l.dedup.map fun f => w f ^ ℓ + χ (h f)) ++
      l.map fun f => χ (g f) - algebraMap A _ ϖ * w f) := hl'.congr (List.rel_append (by simp) (by simp))
  obtain ⟨M', ψ', hψ', h₀⟩ := S'.exists_model hl' (by
    simp only [List.forall_mem_append, List.forall_mem_map, List.mem_dedup]
    exact ⟨fun f hf => by simp [hw, hχ, hb' f hf], fun f hf => by simp [hw, hχ, hb f hf]⟩)
  simp only [List.forall_mem_append, List.forall_mem_map, List.mem_dedup, map_add, map_pow, map_sub,
    map_mul, AlgHom.commutes, sub_eq_zero] at h₀
  obtain ⟨φ, hφ⟩ := exists_descend hψ hker (ψ'.comp χ) fun f hf => by
    have e := congrArg (ψ'.comp χ) (hg f)
    simp only [map_sub, map_pow, map_mul, map_natCast, AlgHom.comp_apply, h₀.2 f hf, mul_pow,
      M'.pow_eq] at e ⊢
    linear_combination e + ℓ * h₀.1 f hf
  refine ⟨M', φ, hψ.forall.2 (by simp [hφ, hψ', hχ, hπ]), hψ.forall.2 fun c ⟨y, hy⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := hψ y
  have hc : c ∈ Ideal.span {algebraMap A S.R ϖ} ⊔ Ideal.ofList (l.map g) := by
    rw [hS.mem_iff_pow_mem (J := Ideal.span {(ℓ : S.R)} ⊔ Ideal.ofList l)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))]
    · exact Ideal.mem_span_singleton_sup.2 ⟨y, c ^ ℓ - ℓ * y, hker.le (by simp [hy]), by ring⟩
    · rw [Ideal.map_sup, Ideal.map_sup, map_frobeniusMod_ofList hS.prime fun f => ⟨_, hg f⟩]
      congr 1
      simp only [Ideal.map_span, Set.image_singleton, frobeniusMod_apply, hS.pow_eq]
  rw [hφ, ← Ideal.mem_span_singleton, ← Ideal.mem_comap]
  refine sup_le (α := Ideal S.R) (Ideal.span_le.2 (by simp)) (Ideal.span_le.2 fun x hx => ?_) hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  exact Ideal.mem_span_singleton.2 ⟨_, h₀.2 f hf⟩

end Model

theorem map_mem_map {C C' : Type} [CommRing C] [CommRing C'] [Algebra A C] [Algebra A C'] (φ : C →ₐ[A] C')
    {J : Ideal A} {c : C} (h : c ∈ J.map (algebraMap A C)) : φ c ∈ J.map (algebraMap A C') := by
  rw [← φ.comp_algebraMap, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem (φ : C →+* C') h

theorem Model.exists_root_mem (I : ℕ → Ideal A) (h₀ : I 0 = ⊤) (hI : Antitone I)
    (step : ∀ (M : Model ℓ ϖ P) k, ∃ (M' : Model ℓ ϖ P) (φ : M.C →ₐ[A] M'.C), (∀ x, M'.π (φ x) = M.π x) ∧
      ∀ b ∈ (I k).map (algebraMap A M.C), b ^ ℓ ∈ (I ((k + 1) * ℓ)).map (algebraMap A M.C) →
        φ b ∈ (I (k + 1)).map (algebraMap A M'.C)) (M : Model ℓ ϖ P) (n k : ℕ) :
    ∃ (M' : Model ℓ ϖ P) (φ : M.C →ₐ[A] M'.C), (∀ x, M'.π (φ x) = M.π x) ∧
      ∀ b, b ^ ℓ ^ n ∈ (I (k * ℓ ^ n)).map (algebraMap A M.C) → φ b ∈ (I k).map (algebraMap A M'.C) := by
  have one : ∀ (M : Model ℓ ϖ P) k, ∃ (M' : Model ℓ ϖ P) (φ : M.C →ₐ[A] M'.C), (∀ x, M'.π (φ x) = M.π x) ∧
      ∀ b, b ^ ℓ ∈ (I (k * ℓ)).map (algebraMap A M.C) → φ b ∈ (I k).map (algebraMap A M'.C) := by
    intro M k
    induction k with
    | zero => exact ⟨M, .id _ _, fun _ => rfl, by simp [h₀, Ideal.map_top]⟩
    | succ k ih =>
      obtain ⟨M₁, φ₁, e₁, h₁⟩ := ih
      obtain ⟨M₂, φ₂, e₂, h₂⟩ := step M₁ k
      exact ⟨M₂, φ₂.comp φ₁, fun x => (e₂ _).trans (e₁ x), fun b hb =>
        h₂ (φ₁ b) (h₁ b (Ideal.map_mono (hI (Nat.mul_le_mul_right _ k.le_succ)) hb))
          (map_pow φ₁ b ℓ ▸ map_mem_map φ₁ hb)⟩
  induction n generalizing k with
  | zero => exact ⟨M, .id _ _, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨M₁, φ₁, e₁, h₁⟩ := ih (k * ℓ)
    obtain ⟨M₂, φ₂, e₂, h₂⟩ := one M₁ k
    refine ⟨M₂, φ₂.comp φ₁, fun x => (e₂ _).trans (e₁ x), fun b hb => h₂ (φ₁ b) ?_⟩
    rw [← map_pow]
    exact h₁ _ (by rwa [← pow_mul, mul_assoc, ← pow_succ'])

theorem Model.exists_dvd_of_pow_eq_zero (hϖ : ∀ a, ϖ * a = 0 → a = 0)
    (hP : IsPreperfectoid ℓ (algebraMap A P ϖ)) (M : Model ℓ ϖ P) (n N : ℕ) :
    ∃ (M' : Model ℓ ϖ P) (φ : M.C →ₐ[A] M'.C), (∀ x, M'.π (φ x) = M.π x) ∧
      ∀ b, b ^ n = 0 → φ b ∈ (Ideal.span {ϖ ^ N}).map (algebraMap A M'.C) := by
  obtain ⟨M', φ, e, h⟩ := M.exists_root_mem (fun k => Ideal.span {ϖ ^ k}) (by simp)
    (fun a b h => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)) (fun M k => by
      obtain ⟨M', φ, e, h⟩ := M.exists_frobenius hP
      refine ⟨M', φ, e, ?_⟩
      simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_pow]
      rintro _ ⟨b, rfl⟩ ⟨c, hc⟩
      rw [map_mul, map_pow, φ.commutes, pow_succ]
      refine mul_dvd_mul_left _ (h b ⟨c, cancel_pow (M.regular hϖ) (k * ℓ) ?_⟩)
      rw [← M.pow_eq]
      linear_combination hc) n N
  exact ⟨M', φ, e, fun b hb => h b (by
    rw [pow_eq_zero_of_le (Nat.lt_pow_self hP.prime.one_lt).le hb]; exact zero_mem _)⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.AndreFlatness
