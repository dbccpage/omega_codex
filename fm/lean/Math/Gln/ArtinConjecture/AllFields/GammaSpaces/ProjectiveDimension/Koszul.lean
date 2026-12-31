import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.ModuleDiagrams
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension

variable {k : Type} [Field k] {X N : Type} [AddCommGroup N] [Module k N] (y : X → N →ₗ[k] N)

def koszulDifferential₃ : (List X → N) →ₗ[k] List X → N := LinearMap.pi fun l =>
  l.rec (motive := fun _ => (List X → N) →ₗ[k] N) 0 fun x l r => y x ∘ₗ LinearMap.proj l - r ∘ₗ LinearMap.funLeft k N (x :: ·)

@[simp] lemma koszul_differential_nil (c) : koszulDifferential₃ y c [] = 0 := rfl
@[simp] lemma koszul_differential_cons (c x l) : koszulDifferential₃ y c (x :: l) = y x (c l) - koszulDifferential₃ y (fun l => c (x :: l)) l := rfl
@[simp] lemma koszulDifferential_zero₂ (l) : koszulDifferential₃ y (fun _ => 0) l = 0 := congrFun (koszulDifferential₃ y).map_zero l
lemma koszulDifferential_sub₃ (a b : List X → N) (l) : koszulDifferential₃ y (fun l => a l - b l) l = koszulDifferential₃ y a l - koszulDifferential₃ y b l := congrFun ((koszulDifferential₃ y).map_sub a b) l
lemma koszulDifferential_neg₂ (a : List X → N) (l) : koszulDifferential₃ y (fun l => -a l) l = -koszulDifferential₃ y a l := congrFun ((koszulDifferential₃ y).map_neg a) l

lemma koszulDifferential_map₂ (T : N →ₗ[k] N) (σ : X → X) (h : ∀ x n, y x (T n) = T (y (σ x) n)) (c : List X → N) (l) :
    koszulDifferential₃ y (fun l => T (c (l.map σ))) l = T (koszulDifferential₃ y c (l.map σ)) := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => simp [h, ih fun l => c (σ x :: l)]

lemma koszulDifferential_koszulDifferential₂ (comm : ∀ x z n, y x (y z n) = y z (y x n)) (c) : koszulDifferential₃ y (koszulDifferential₃ y c) = 0 := by
  ext l
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    have := koszulDifferential_map₂ y (y x) id (comm · x) c l
    simp only [List.map_id] at this
    simp [koszulDifferential_sub₃, this, ih]

structure IsAlt (c : List X → N) : Prop where
  rep (a x l) : c (a ++ x :: x :: l) = 0
  swap (a x z l) : c (a ++ x :: z :: l) = -c (a ++ z :: x :: l)

lemma IsAlt.ins {c : List X → N} (h : IsAlt c) (x : X) : IsAlt fun l => c (x :: l) := ⟨fun a => h.rep (x :: a), fun a => h.swap (x :: a)⟩

lemma IsAlt.map {M : Type} [AddCommGroup M] [Module k M] {c : List X → M} (h : IsAlt c) (T : M →ₗ[k] N) : IsAlt fun l => T (c l) :=
  ⟨fun a x l => by simp [h.rep], fun a x z l => by simp [h.swap a x z]⟩

lemma IsAlt.eq_zero {c : List X → N} (h : IsAlt c) {l : List X} (hl : ¬ l.Nodup) : c l = 0 := by
  induction l generalizing c with
  | nil => simp at hl
  | cons x l ih =>
    by_cases hx : x ∈ l
    · clear ih hl
      induction hx generalizing c with
      | head l => exact h.rep [] x l
      | tail z _ ih => exact (h.swap [] x z _).trans (neg_eq_zero.2 (ih (h.ins z)))
    · exact ih (h.ins x) fun e => hl (e.cons hx)

variable (k X N) in
def alt (m : ℕ) : Submodule k (List X → N) where
  carrier := {c | IsAlt c ∧ ∀ l : List X, l.length ≠ m → c l = 0}
  zero_mem' := ⟨⟨by simp, by simp⟩, by simp⟩
  add_mem' h h' := ⟨⟨by simp [h.1.rep, h'.1.rep], fun a x z l => by simp [h.1.swap a x z, h'.1.swap a x z, add_comm]⟩,
    fun l e => by simp [h.2 l e, h'.2 l e]⟩
  smul_mem' r _ h := ⟨h.1.map (r • LinearMap.id (R := k)), fun l e => by simp [h.2 l e]⟩

lemma koszulDifferential_mem_alternating {m : ℕ} {c} (h : c ∈ alt k X N m) : koszulDifferential₃ y c ∈ alt k X N (m + 1) := by
  obtain ⟨h, hm⟩ := h
  refine ⟨⟨fun a x l => ?_, fun a x z l => ?_⟩, fun l hl => ?_⟩
  · clear hm
    induction a generalizing c with
    | nil => simp [show ∀ l, c (x :: x :: l) = 0 from h.rep [] x]
    | cons w a ih => simp [h.rep, ih (h.ins w)]
  · clear hm
    induction a generalizing c with
    | nil => simp [show ∀ l, c (x :: z :: l) = -c (z :: x :: l) from h.swap [] x z, koszulDifferential_neg₂]; abel
    | cons w a ih => simp [h.swap a x z, ih (h.ins w)]; abel
  · have z (l' : List X) (e : l'.length + 1 = l.length) : c l' = 0 := hm _ (by omega)
    clear h hm hl
    induction l generalizing c with
    | nil => rfl
    | cons x l ih => rw [koszul_differential_cons, z l rfl, ih fun l' e => z _ (by simpa using e)]; simp

structure IsKoszul : Prop where
  comm : ∀ x z n, y x (y z n) = y z (y x n)
  int : ∀ z, ∃ J : N →ₗ[k] N, (∀ n, y z (J n) = n) ∧ ∀ x ≠ z, ∀ n, y x n = 0 → y x (J n) = 0

variable {y} [Fintype X]

lemma IsKoszul.exact (hy : IsKoszul y) {m : ℕ} {c} (h : c ∈ alt k X N (m + 1)) (hc : koszulDifferential₃ y c = 0) : ∃ b ∈ alt k X N m, koszulDifferential₃ y b = c := by
  classical
  suffices ∀ s : Finset X, ∃ b ∈ alt k X N m, ∀ x ∈ s, ∀ l, (c - koszulDifferential₃ y b) (x :: l) = 0 by
    obtain ⟨b, hb, e⟩ := this .univ
    refine ⟨b, hb, funext ?_⟩
    rintro (_ | ⟨x, l⟩)
    exacts [(h.2 _ (by simp)).symm, (sub_eq_zero.1 (e x (by simp) l)).symm]
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert z s hz ih =>
    obtain ⟨b, hb, e⟩ := ih
    obtain ⟨J, J1, J2⟩ := hy.int z
    have ha := sub_mem h (koszulDifferential_mem_alternating y hb)
    have hd : koszulDifferential₃ y (c - koszulDifferential₃ y b) = 0 := by rw [map_sub, hc, koszulDifferential_koszulDifferential₂ y hy.comm, sub_self]
    generalize ea : c - koszulDifferential₃ y b = a at *
    refine ⟨b + fun l => J (a (z :: l)), add_mem hb ⟨(ha.1.ins z).map J, fun l hl => by simp [ha.2 (z :: l) (by simpa using hl)]⟩, fun x hx l => ?_⟩
    rw [map_add, ← sub_sub, ea]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp [J1, show ∀ l, a (x :: x :: l) = 0 from ha.1.rep [] x]
    · have this (l) : y x (a l) = 0 := by simpa [e x hx] using congrFun hd (x :: l)
      simp [e x hx, J2 x (ne_of_mem_of_not_mem hx hz) _ (this _), show ∀ l, a (z :: x :: l) = -a (x :: z :: l) from ha.1.swap [] z x]

variable {Γ : Type} [Group Γ] [MulAction Γ X] (ρ : Representation k Γ N)

variable (X) in
def listRep : Representation k Γ (List X → N) where
  toFun g := (ρ g).compLeft _ ∘ₗ LinearMap.funLeft k N (List.map (g⁻¹ • ·))
  map_one' := LinearMap.ext fun _ => funext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [Function.comp_def, mul_smul]

omit [Fintype X] in
@[simp] lemma listRep_apply (g c l) : listRep X ρ g c l = ρ g (c (l.map (g⁻¹ • ·))) := rfl

theorem IsKoszul.injDim (hy : IsKoszul y) (hρ : HasMean ρ) (eqv : ∀ (g : Γ) x n, y x (ρ g n) = ρ g (y (g⁻¹ • x) n)) (Z : RepresentationDiagram k Γ)
    (ι : und Z →ₗ[k] N) (hι : ∀ g v, ι (rho Z g v) = ρ g (ι v)) (inj : Function.Injective ι) (ex : ∀ n, (∀ x, y x n = 0) ↔ ∃ v, ι v = n) :
    HasInjectiveDimensionLT Z (Fintype.card X + 1) := by
  have h1 (m g c) (h : c ∈ alt k X N m) : listRep X ρ g c ∈ alt k X N m :=
    ⟨⟨fun a x l => by simp [h.1.rep], fun a x z l => by simp [h.1.swap _ (g⁻¹ • x) (g⁻¹ • z)]⟩,
      fun l hl => by rw [listRep_apply, h.2 _ (by simpa using hl), map_zero]⟩
  have h2 (g c) : koszulDifferential₃ y (listRep X ρ g c) = listRep X ρ g (koszulDifferential₃ y c) := funext (koszulDifferential_map₂ y (ρ g) _ (eqv g) c)
  let K (m) := ofRep ((listRep X ρ).subrepresentation (alt k X N m) (h1 m))
  let C (m) := ofRep ((listRep X ρ).subrepresentation (alt k X N m ⊓ LinearMap.ker (koszulDifferential₃ y)) fun g c h =>
    ⟨h1 m g c h.1, (h2 g c).trans ((congrArg _ h.2).trans (map_zero _))⟩)
  have hK (m) : Injective (K m) := by
    obtain ⟨μ, m1, m2⟩ := hρ
    let ν : (Γ → alt k X N m) →ₗ[k] List X → N := LinearMap.pi fun l => μ ∘ₗ (LinearMap.proj l ∘ₗ (alt k X N m).subtype).compLeft Γ
    have hν (h) : ν h ∈ alt k X N m :=
      ⟨IsAlt.map (c := fun l γ => (h γ).1 l) ⟨fun a x l => funext fun γ => (h γ).2.1.rep a x l,
        fun a x z l => funext fun γ => (h γ).2.1.swap a x z l⟩ μ, fun l hl => (congrArg μ (funext fun γ => (h γ).2.2 l hl)).trans μ.map_zero⟩
    exact injective_of_mean ⟨(ν.codRestrict _ hν :), fun v => Subtype.ext (funext fun l => m1 (v.1 l)),
      fun g h => Subtype.ext (funext fun l => m2 g fun γ => (h γ).1 (l.map (g⁻¹ • ·)))⟩
  have step (m j) (h : HasInjectiveDimensionLT (C (m + 1)) j) (W : RepresentationDiagram k Γ) (i : und W →ₗ[k] List X → N)
      (hi : ∀ g v, i (rho W g v) = listRep X ρ g (i v)) (inj : Function.Injective i)
      (ex : ∀ c, c ∈ alt k X N m ∧ koszulDifferential₃ y c = 0 ↔ ∃ v, i v = c) : HasInjectiveDimensionLT W (j + 1) := by
    let f : W ⟶ K m := homMk (i.codRestrict _ fun v => ((ex _).2 ⟨v, rfl⟩).1 :) fun g v => Subtype.ext (hi g v)
    let d : K m ⟶ C (m + 1) := homMk ((koszulDifferential₃ y).restrict (p := alt k X N m) (q := alt k X N (m + 1) ⊓ LinearMap.ker (koszulDifferential₃ y))
      fun c h => ⟨koszulDifferential_mem_alternating y h, koszulDifferential_koszulDifferential₂ y hy.comm c⟩ :) fun g c => Subtype.ext (h2 g c.1)
    refine (shortExact_of_lm f d (fun c => ⟨fun e => ?_, ?_⟩) (fun a b e => inj (congrArg Subtype.val e)) fun c => ?_).hasInjectiveDimensionLT_X₁
      j h (hasInjectiveDimensionLT_of_ge (K m) 1 _ (by omega))
    · exact ((ex c.1).1 ⟨c.2, congrArg Subtype.val e⟩).imp fun v e => Subtype.ext e
    · rintro ⟨v, rfl⟩; exact Subtype.ext ((ex _).2 ⟨v, rfl⟩).2
    · obtain ⟨b, hb, e⟩ := hy.exact c.2.1 c.2.2
      exact ⟨⟨b, hb⟩, Subtype.ext e⟩
  have hC (j m) (h : Fintype.card X < j + m) : HasInjectiveDimensionLT (C m) j := by
    induction j generalizing m with
    | zero =>
      refine IsZero.hasInjectiveDimensionLT_zero ((IsZero.iff_id_eq_zero _).2 (lm_ext fun c => Subtype.ext (funext fun l => ?_)))
      by_cases hl : l.Nodup
      exacts [c.2.1.2 l (by have := hl.length_le_card; omega), c.2.1.1.eq_zero hl]
    | succ j ih =>
      exact step m j (ih _ (by omega)) _ (alt k X N m ⊓ LinearMap.ker (koszulDifferential₃ y)).subtype (fun _ _ => rfl) Subtype.val_injective
        fun c => ⟨fun h => ⟨⟨c, h⟩, rfl⟩, fun ⟨v, e⟩ => e ▸ v.2⟩
  obtain ⟨i, i0, i1⟩ : ∃ i : und Z →ₗ[k] List X → N, (∀ v, i v [] = ι v) ∧ ∀ v l, l ≠ [] → i v l = 0 := by
    classical
    exact ⟨LinearMap.single k (fun _ => N) [] ∘ₗ ι, by simp, by simp +contextual⟩
  refine step 0 _ (hC _ _ (by omega)) Z i (fun g v => funext fun l => by cases l <;> simp [i0, i1, hι])
    (fun a b e => inj (by rw [← i0, e, i0])) fun c => ⟨fun ⟨h, e⟩ => ?_, ?_⟩
  · have z (x l) : c (x :: l) = 0 := h.2 _ (by simp)
    obtain ⟨v, hv⟩ := (ex (c [])).1 fun x => by simpa using congrFun e [x]
    exact ⟨v, funext fun l => by cases l <;> simp [i0, i1, hv, z]⟩
  · rintro ⟨v, rfl⟩
    refine ⟨⟨⟨by simp [i1], by simp [i1]⟩, by simp +contextual [i1]⟩, funext ?_⟩
    rintro (_ | ⟨x, _ | _⟩) <;> simp [i0, i1, (ex _).2 ⟨v, rfl⟩]

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
