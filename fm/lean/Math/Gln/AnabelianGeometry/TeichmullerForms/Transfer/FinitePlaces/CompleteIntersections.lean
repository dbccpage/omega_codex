import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Preperfectoid

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.AndreFlatness

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {ϖ : A} {ℓ : ℕ}

def IsFlatMod (ϖ : A) (I : Ideal R) : Prop :=
  ∀ (J : Ideal A) (a : A) (N : ℕ), ϖ ^ N ∈ Ideal.span {a} ⊔ J → ∀ c : R,
    algebraMap A R a * c ∈ J.map (algebraMap A R) ⊔ I → c ∈ Ideal.map (algebraMap A R) (J.colon {a}) ⊔ I

def IsRegularMod (ϖ : A) (I : Ideal R) (f : R) : Prop :=
  ∀ J : Ideal A, ϖ ∈ J → ∀ c, f * c ∈ J.map (algebraMap A R) ⊔ I → c ∈ J.map (algebraMap A R) ⊔ I

def IsRegularList (ϖ : A) : List R → Prop
  | [] => True
  | f :: l => IsRegularList ϖ l ∧ IsRegularMod ϖ (Ideal.ofList l) f

theorem isFlatMod_bot [Module.Free A R] : IsFlatMod ϖ (⊥ : Ideal R) := by
  intro J a N _ c hc
  let b := Module.Free.chooseBasis A R
  rw [sup_bot_eq] at hc ⊢
  have : ∀ x ∈ J.map (algebraMap A R), ∀ i, b.repr x i ∈ J := fun x hx i => by
    rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map] at hx
    exact Submodule.smul_induction_on hx (fun r hr y _ => by simpa using J.mul_mem_right _ hr)
      fun x y hx hy => by simpa using J.add_mem hx hy
  rw [← b.linearCombination_repr c, Finsupp.linearCombination_apply]
  refine Ideal.sum_mem _ fun i _ => ?_
  simp only [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Submodule.mem_colon_singleton.2 ?_))
  have := this _ hc i
  rwa [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm] at this

theorem exists_of_mem_map_sup {I : Ideal R} {J : Ideal A} {a : A} {c : R}
    (h : c ∈ (Ideal.span {a} ⊔ J).map (algebraMap A R) ⊔ I) :
    ∃ c₁, ∃ c₀ ∈ J.map (algebraMap A R) ⊔ I, c₁ * algebraMap A R a + c₀ = c := by
  rwa [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_assoc, Ideal.mem_span_singleton_sup] at h

theorem IsRegularMod.of_pow_mem {I : Ideal R} {f : R} (hf : IsRegularMod ϖ I f) (hI : IsFlatMod ϖ I)
    (N : ℕ) (J : Ideal A) (hJ : ϖ ^ N ∈ J) (c : R) (hc : f * c ∈ J.map (algebraMap A R) ⊔ I) :
    c ∈ J.map (algebraMap A R) ⊔ I := by
  induction N generalizing J c with
  | zero => exact hf J (by simpa using J.mul_mem_left ϖ hJ) c hc
  | succ N ih =>
    have hϖ : ϖ ∈ Ideal.span {ϖ} ⊔ J := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    obtain ⟨c₁, c₀, h₀, rfl⟩ := exists_of_mem_map_sup
      (hf _ hϖ c (sup_le_sup_right (Ideal.map_mono le_sup_right) I hc))
    have := ih (J.colon {ϖ}) (Submodule.mem_colon_singleton.2 (by rwa [pow_succ] at hJ)) c₁
      (hI J ϖ 1 (by rwa [pow_one]) _ (by convert sub_mem hc (Ideal.mul_mem_left _ f h₀) using 1; ring))
    have le : Ideal.map (algebraMap A R) (J.colon {ϖ}) ⊔ I ≤
        (J.map (algebraMap A R) ⊔ I).colon {algebraMap A R ϖ} := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => Submodule.mem_colon_singleton.2 ?_)
        fun x hx => Submodule.mem_colon_singleton.2 (Ideal.mem_sup_right (I.mul_mem_right _ hx))
      rw [smul_eq_mul, ← map_mul]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Submodule.mem_colon_singleton.1 hx))
    exact add_mem (Submodule.mem_colon_singleton.1 (le this)) h₀

theorem IsRegularList.isFlatMod [Module.Free A R] {l : List R} (h : IsRegularList ϖ l) :
    IsFlatMod ϖ (Ideal.ofList l) := by
  induction l with
  | nil => rw [Ideal.ofList_nil]; exact isFlatMod_bot
  | cons f l ih =>
    intro J a N hN c hc
    rw [Ideal.ofList_cons, sup_left_comm, Ideal.mem_span_singleton_sup] at hc ⊢
    obtain ⟨r, j, hj, e⟩ := hc
    obtain ⟨r₁, r₀, h₀, rfl⟩ := exists_of_mem_map_sup (h.2.of_pow_mem (ih h.1) N _ hN r (by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_assoc, Ideal.mem_span_singleton_sup]
      exact ⟨c, -j, neg_mem hj, by linear_combination -e⟩))
    refine ⟨r₁, c - r₁ * f, ih h.1 J a N hN _ ?_, by ring⟩
    convert add_mem hj (Ideal.mul_mem_left _ f h₀) using 1
    linear_combination -e

theorem IsRegularList.congr {l l' : List R} (h : IsRegularList ϖ l)
    (e : List.Forall₂ (fun f f' => algebraMap A R ϖ ∣ f - f') l l') : IsRegularList ϖ l' := by
  suffices IsRegularList ϖ l' ∧ ∀ J : Ideal A, ϖ ∈ J →
    J.map (algebraMap A R) ⊔ Ideal.ofList l = J.map (algebraMap A R) ⊔ Ideal.ofList l' from this.1
  induction e with
  | nil => exact ⟨trivial, fun _ _ => rfl⟩
  | @cons f f' l l' hf _ ih =>
    obtain ⟨h', e⟩ := ih h.1
    have mem : ∀ J : Ideal A, ϖ ∈ J → f - f' ∈ J.map (algebraMap A R) ⊔ Ideal.ofList l :=
      fun J hJ => Ideal.mem_sup_left (Ideal.mem_of_dvd _ hf (Ideal.mem_map_of_mem _ hJ))
    refine ⟨⟨h', fun J hJ c hc => ?_⟩, fun J hJ => ?_⟩
    · rw [← e J hJ] at hc ⊢
      exact h.2 J hJ c (by convert add_mem hc (Ideal.mul_mem_left _ c (mem J hJ)) using 1; ring)
    · rw [Ideal.ofList_cons, Ideal.ofList_cons, sup_left_comm, sup_left_comm _ (Ideal.span {f'}), ← e J hJ]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_sup]
      exacts [⟨1, _, mem J hJ, by ring⟩, ⟨1, _, neg_mem (mem J hJ), by ring⟩]

theorem map_sup_ofList_map {S : Type} [CommRing S] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    (J : Ideal A) (l : List R) : J.map (algebraMap A S) ⊔ Ideal.ofList (l.map (algebraMap R S)) =
      (J.map (algebraMap A R) ⊔ Ideal.ofList l).map (algebraMap R S) := by
  rw [Ideal.map_sup, Ideal.map_ofList, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

theorem IsRegularList.addMonoidAlgebra {M : Type} [AddCommMonoid M] {l : List R} (h : IsRegularList ϖ l) :
    IsRegularList ϖ (l.map (algebraMap R (AddMonoidAlgebra R M))) := by
  induction l with
  | nil => trivial
  | cons f l ih =>
    refine ⟨ih h.1, fun J hJ c hc => ?_⟩
    rw [map_sup_ofList_map, mem_map_iff_coeff] at hc ⊢
    exact fun m => h.2 J hJ _ (coeff_algebraMap_mul f c m ▸ hc m)

theorem map_frobeniusMod_ofList (hℓ : ℓ.Prime) {g : R → R} (hg : ∀ f, (ℓ : R) ∣ f - g f ^ ℓ) (l : List R) :
    (Ideal.ofList (l.map g)).map (frobeniusMod R hℓ) = (Ideal.ofList l).map (Ideal.Quotient.mk _) := by
  rw [Ideal.map_ofList, Ideal.map_ofList, List.map_map]
  exact congrArg _ (List.map_congr_left fun f _ =>
    (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hg f))).symm)

theorem IsRegularList.roots [Module.Free A R] (hR : IsPreperfectoid ℓ (algebraMap A R ϖ)) {g : R → R}
    (hg : ∀ f, (ℓ : R) ∣ f - g f ^ ℓ) {l : List R} (h : IsRegularList ϖ l) :
    IsRegularList ϖ (l.map g) := by
  induction l with
  | nil => trivial
  | cons f l ih =>
    refine ⟨ih h.1, fun J hJ c hc => ?_⟩
    let J' : Ideal A := .span ((· ^ ℓ) '' J)
    have hJ' : ϖ ^ ℓ ∈ J' := Ideal.subset_span ⟨ϖ, hJ, rfl⟩
    have hℓ : (ℓ : R) ∈ J'.map (algebraMap A R) ⊔ Ideal.ofList l := by
      rw [← hR.pow_eq, ← map_pow]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hJ')
    have key := hR.mem_iff_pow_mem (I := J.map (algebraMap A R) ⊔ Ideal.ofList (l.map g))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hJ)) hℓ (by
        rw [Ideal.map_sup, Ideal.map_sup, map_frobeniusMod_ofList hR.prime hg]
        congr 1
        rw [Ideal.map_map, Ideal.map_map, Ideal.map_span, Set.image_image]
        exact congrArg Ideal.span (Set.image_congr fun a _ => by
          simp only [RingHom.comp_apply, frobeniusMod_apply, map_pow]))
    rw [key] at hc ⊢
    refine h.2.of_pow_mem h.1.isFlatMod ℓ J' hJ' _ ?_
    convert add_mem hc (Ideal.mul_mem_left _ (c ^ ℓ) (Ideal.mem_of_dvd _ (hg f) hℓ)) using 1
    ring

theorem IsFlatMod.mem_span_inter (h : IsFlatMod ϖ (⊥ : Ideal R)) {ι : Type} [Fintype ι]
    {J : Ideal A} {N : ℕ} (hJ : ϖ ^ N ∈ J) (r : ι → A) (V : Submodule A (ι → A)) {c : ι → R}
    (hc : c ∈ Submodule.span R ((algebraMap A R ∘ ·) '' (V : Set (ι → A))))
    (hr : ∑ i, algebraMap A R (r i) * c i ∈ J.map (algebraMap A R)) :
    c ∈ Submodule.span R ((algebraMap A R ∘ ·) '' {a | a ∈ V ∧ ∑ i, r i * a i ∈ J}) := by
  classical
  let ρ : (ι → A) →ₗ[A] A := ∑ i, r i • LinearMap.proj i
  let ρ' : (ι → R) →ₗ[R] R := ∑ i, algebraMap A R (r i) • LinearMap.proj i
  let e : (ι → A) →ₗ[A] ι → R := (Algebra.linearMap A R).compLeft ι
  have hρ : ∀ a, ρ a = ∑ i, r i * a i := fun a => by simp [ρ]
  have hρ' : ∀ c, ρ' c = ∑ i, algebraMap A R (r i) * c i := fun a => by simp [ρ', Algebra.smul_def]
  have bound : ∀ (s : Set (ι → A)) (I : Ideal A), (∀ a ∈ s, ρ a ∈ I) →
      Submodule.span R (e '' s) ≤ Submodule.comap ρ' (I.map (algebraMap A R)) := fun s I hs =>
    Submodule.span_le.2 (Set.forall_mem_image.2 fun a ha => by
      simpa [hρ, hρ', e] using Ideal.mem_map_of_mem (algebraMap A R) (hs a ha))
  simp only [← hρ]
  rw [← hρ'] at hr
  change c ∈ Submodule.span R (e '' _) at hc ⊢
  obtain ⟨t, ht, hct⟩ := Submodule.mem_span_finite_of_mem_span hc
  obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.1 ht
  rw [Finset.coe_image] at hct
  clear hc ht
  set T := Submodule.span R (e '' {a | a ∈ V ∧ ρ a ∈ J})
  induction s using Finset.induction generalizing c with
  | empty => obtain rfl : c = 0 := by simpa using hct
             exact zero_mem _
  | insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.mem_span_insert] at hct
    obtain ⟨u, c', hc', rfl⟩ := hct
    let J' : Ideal A := J ⊔ (Submodule.span A (s : Set (ι → A))).map ρ
    have hu := h J' (ρ a) N (Ideal.mem_sup_right (Ideal.mem_sup_left hJ)) u (Ideal.mem_sup_left (by
      have h₁ : ρ' c' ∈ J'.map (algebraMap A R) :=
        bound s J' (fun b hb => Ideal.mem_sup_right ⟨b, Submodule.subset_span hb, rfl⟩) hc'
      convert sub_mem (Ideal.map_mono (le_sup_left : J ≤ J') hr) h₁ using 1
      rw [map_add, map_smul, add_sub_cancel_right, smul_eq_mul, mul_comm]
      simp [hρ, hρ', e]))
    have le : Ideal.map (algebraMap A R) (J'.colon {ρ a}) ⊔ ⊥ ≤
        (T ⊔ Submodule.span R (e '' s)).colon {e a} := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => Submodule.mem_colon_singleton.2 ?_) bot_le
      obtain ⟨j, hj, _, ⟨b, hb, rfl⟩, hx⟩ := Submodule.mem_sup.1 (Submodule.mem_colon_singleton.1 hx)
      refine Submodule.mem_sup.2 ⟨e (x • a - b), Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩, e b, ?_, by simp⟩
      · exact sub_mem (V.smul_mem _ hs.1) (Submodule.span_le.2 hs.2 hb)
      · rwa [map_sub, map_smul, ← hx, add_sub_cancel_right]
      · exact Submodule.span_subset_span A R _ (Submodule.apply_mem_span_image_of_mem_span e hb)
    obtain ⟨y, hy, y', hy', e'⟩ := Submodule.mem_sup.1 (Submodule.mem_colon_singleton.1 (le hu))
    rw [← e', add_assoc] at hr ⊢
    rw [map_add, Ideal.add_mem_iff_right _ (bound _ J (fun _ h => h.2) hy)] at hr
    exact add_mem hy (ih hr hs.2 (add_mem hy' hc'))

theorem IsFlatMod.mem_span (h : IsFlatMod ϖ (⊥ : Ideal R)) {ι κ : Type} [Fintype ι] [Fintype κ]
    {J : Ideal A} {N : ℕ} (hJ : ϖ ^ N ∈ J) (r : κ → ι → A) {c : ι → R}
    (hr : ∀ k, ∑ i, algebraMap A R (r k i) * c i ∈ J.map (algebraMap A R)) :
    c ∈ Submodule.span R ((algebraMap A R ∘ ·) '' {a | ∀ k, ∑ i, r k i * a i ∈ J}) := by
  classical
  suffices ∀ s : Finset κ,
    c ∈ Submodule.span R ((algebraMap A R ∘ ·) '' {a | ∀ k ∈ s, ∑ i, r k i * a i ∈ J}) by
    simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [pi_eq_sum_univ c]
    exact sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨fun j => if i = j then 1 else 0, by simp, by ext; simp⟩)
  | insert k s _ ih =>
    let V : Submodule A (ι → A) := ⨅ k ∈ s, Submodule.comap (∑ i, r k i • LinearMap.proj i) J
    have hV : ∀ a, a ∈ V ↔ ∀ k ∈ s, ∑ i, r k i * a i ∈ J := fun a => by simp [V]
    refine Submodule.span_mono (Set.image_mono fun a ha => ?_) (h.mem_span_inter hJ (r k) V
      (Submodule.span_mono (Set.image_mono fun a => (hV a).2) ih) (hr k))
    exact (Finset.forall_mem_insert _ _ _).2 ⟨ha.2, (hV a).1 ha.1⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.AndreFlatness
