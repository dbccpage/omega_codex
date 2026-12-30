import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.MinimalComplexes
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.FunctionalCalculus
noncomputable section
namespace ArtinAllFields.OperatorCalculus.Mod
open CategoryTheory IsLocalRing Polynomial Filter
open HomologicalComplex hiding X

variable {R S : Type} [CommRing R] [CommRing S] {J : Ideal R} {x : R →+* S} {P Y Z : Cx R} {i : ℤ} {r : ℕ}

def HomotopyEnd (Z : Cx R) : Type := End ((ho R).obj Z)
deriving Ring, Algebra R

def cl (f : Z ⟶ Z) : HomotopyEnd Z := (ho R).map f

def clHom : End Z →ₐ[R] HomotopyEnd Z where
  toFun := cl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem cl_surj : Function.Surjective (cl (Z := Z)) := (ho R).map_surjective

theorem cl_eq {f g : Z ⟶ Z} : cl f = cl g ↔ Htpy f g := htpy_iff.symm

theorem cl_sub (f g : Z ⟶ Z) : cl (f - g) = cl f - cl g := map_sub clHom f g

theorem cl_pow (f : End Z) (n : ℕ) : cl (f ^ n : End Z) = cl f ^ n := map_pow clHom f n

theorem cl_unit {f : Z ⟶ Z} : IsUnit (cl f) ↔ homotopyEquivalences _ _ f := (isUnit_iff_isIso _).trans equiv_iff.symm

variable (x) in
def HomotopyClassRankAt (c : HomotopyEnd Z) (i : ℤ) (r : ℕ) : Prop := ∃ f, cl f = c ∧ RankAt x f i r

theorem rk_cl {f : Z ⟶ Z} : HomotopyClassRankAt x (cl f) i r ↔ RankAt x f i r :=
  ⟨fun ⟨g, e, h⟩ => by simpa using ((cl_eq.1 e.symm).null x i).add h, fun h => ⟨f, rfl, h⟩⟩

theorem HomotopyClassRankAt.dvd {c d : HomotopyEnd Z} (h : HomotopyClassRankAt x c i r) (k : c ∣ d) : HomotopyClassRankAt x d i r := by
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨g, rfl⟩ := cl_surj.exists.1 k
  exact ⟨g ≫ f, rfl, h.precomp g⟩

theorem HomotopyClassRankAt.mul {c : HomotopyEnd Z} (h : HomotopyClassRankAt x c i r) (d : HomotopyEnd Z) : HomotopyClassRankAt x (d * c) i r := by
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨g, rfl⟩ := cl_surj d
  exact ⟨f ≫ g, rfl, h.postcomp g⟩

theorem rk_zero : HomotopyClassRankAt x (0 : HomotopyEnd Z) i 0 := ⟨0, rfl, 1, by simp, 0, 0, 0, 0, by simp⟩

theorem rk_split [IsLocalHom x] {z : End Z} {n : ℕ} (h : SplitAt x z i n) : ∃ q : R[X], HomotopyClassRankAt x (aeval (cl z) (X ^ n * (1 - X * q))) i 0 := by
  obtain ⟨Q, u, h⟩ := h.2
  obtain ⟨c, e⟩ := (IsUnit.of_map x _ u).exists_right_inv
  obtain ⟨q, hq⟩ : X ∣ 1 - Q * C c := X_dvd_iff.2 (by simp [e])
  refine ⟨q, HomotopyClassRankAt.dvd (c := aeval (clHom z) (X ^ n * Q)) ⟨_, ?_, h⟩ (_root_.map_dvd _ ⟨C c, by rw [← hq]; ring⟩)⟩
  rw [aeval_algHom_apply, map_mul, aeval_X_pow]
  rfl

variable (J) in
def IsHomotopyNilpotent (c : HomotopyEnd Z) : Prop := ∀ i, ∃ n : ℕ, HomotopyClassRankAt (Ideal.Quotient.mk J) (c ^ n) i 0

theorem isHomotopyNilpotent_class_iff {f : Z ⟶ Z} : IsHomotopyNilpotent J (cl f) ↔ Nil (Ideal.Quotient.mk J) (End.of f) :=
  forall_congr' fun _ => exists_congr fun n => (cl_pow f n) ▸ rk_cl

theorem IsHomotopyNilpotent.mul {c d : HomotopyEnd Z} (h : IsHomotopyNilpotent J c) (k : Commute c d) : IsHomotopyNilpotent J (c * d) :=
  fun i => (h i).imp fun n h => h.dvd ⟨_, k.mul_pow n⟩

theorem exists_small (su : Function.Surjective x) (c : HomotopyEnd Z) : ∃ v, cl v = c * c ∧ ∀ i, HomotopyClassRankAt x c i 0 → Sm (RingHom.ker x) (v.f i) := by
  obtain ⟨w, rfl⟩ := cl_surj c
  choose! a b h using fun i (h : HomotopyClassRankAt x (cl w) i 0) => null_one su (rk_cl.1 h)
  obtain ⟨v, e, k⟩ := exists_sq w a b
  refine ⟨v, cl_eq.2 e, fun i r => ?_⟩
  obtain ⟨α, β, e⟩ := k i
  rw [e]
  exact add_mem ((h i r).right α) ((h i r).left β)

theorem exists_cofinal {M : Type} [CommMonoid M] (N : Submonoid M) {f : ℤ → M} (h : ∀ i, f i ∈ N) :
    ∃ W : ℕ → M, (∀ n, W n ∈ N) ∧ ∀ i, ∀ᶠ n in atTop, f i ∣ W n :=
  ⟨fun n => ∏ i ∈ Finset.Icc (-n : ℤ) n, f i, fun _ => prod_mem fun i _ => h i,
    fun i => eventually_atTop.2 ⟨i.natAbs, fun n l => Finset.dvd_prod_of_mem f (Finset.mem_Icc.2 (by omega))⟩⟩

theorem exists_tiny (N : Submonoid R[X]) {z : HomotopyEnd Z} {Q : ℤ → R[X]} (m : ∀ i, Q i ∈ N) (h : ∀ i, HomotopyClassRankAt (Ideal.Quotient.mk J) (aeval z (Q i)) i 0) :
    ∃ (W : ℕ → R[X]) (w : ℕ → (Z ⟶ Z)), (∀ n, W n ∈ N) ∧ Tiny J w ∧ (∀ n, cl (w n) = aeval z (W n)) ∧ ∀ i, ∃ n, Q i ∣ W n := by
  obtain ⟨W, m, d⟩ := exists_cofinal N m
  choose w e s using fun n => exists_small (Ideal.Quotient.mk_surjective (I := J)) (aeval z (W n))
  rw [Ideal.mk_ker] at s
  exact ⟨fun n => W n * W n, w, fun n => mul_mem (m n) (m n), fun i => (d i).mono fun n d => s n i ((h i).dvd (_root_.map_dvd _ d)),
    by simp [e], fun i => (d i).exists.imp fun _ d => d.mul_right _⟩

theorem IsHomotopyNilpotent.tiny {c : HomotopyEnd Z} (h : IsHomotopyNilpotent J c) : ∃ (k : ℕ → ℕ) (w : ℕ → (Z ⟶ Z)), Tiny J w ∧ ∀ n, cl (w n) = c ^ k n := by
  choose n h using h
  obtain ⟨W, w, m, t, e, -⟩ := exists_tiny (J := J) (.powers X) (z := c) (Q := fun i => X ^ n i) (fun i => ⟨_, rfl⟩) (by simpa)
  choose k hk using m
  exact ⟨k, w, t, by simp [e, ← hk]⟩

def press (ι : P ⟶ Z) (π : Z ⟶ P) : HomotopyEnd Z →ₗ[R] HomotopyEnd P := Linear.leftComp R _ ((ho R).map ι) ∘ₗ Linear.rightComp R _ ((ho R).map π)

section
variable {ι : P ⟶ Z} {π : Z ⟶ P}

theorem press_mid (a b : HomotopyEnd Z) : press ι π (a * cl (π ≫ ι) * b) = press ι π a * press ι π b := by
  obtain ⟨a, rfl⟩ := cl_surj a
  obtain ⟨b, rfl⟩ := cl_surj b
  rfl

variable (h : ι ≫ π = 𝟙 P)
include h

theorem idem_cl : IsIdempotentElem (cl (π ≫ ι)) := congr(cl (π ≫ $h ≫ ι))

theorem press_one : press ι π 1 = 1 := congr(cl $h)

theorem press_mul {a b : HomotopyEnd Z} (c : Commute (cl (π ≫ ι)) a ∨ Commute (cl (π ≫ ι)) b) : press ι π (a * b) = press ι π a * press ι π b := by
  rw [← press_mid]
  rcases c with c | c
  · rw [← c.eq, mul_assoc, ← one_mul (cl _), press_mid, press_one h, one_mul]
  · rw [mul_assoc, c.eq, ← mul_assoc, ← mul_one (_ * cl _), press_mid, press_one h, mul_one]

end

theorem serves_iff (ι : P ⟶ Z) (π : Z ⟶ P) (w : Z ⟶ Z) :
    (Htpy (w ≫ π ≫ ι) (π ≫ ι ≫ w) ∧ homotopyEquivalences _ _ (ι ≫ w ≫ π) ∧ Nil (Ideal.Quotient.mk J) (End.of (w - w ≫ π ≫ ι))) ↔
      Commute (cl (π ≫ ι)) (cl w) ∧ IsUnit (press ι π (cl w)) ∧ IsHomotopyNilpotent J (cl w - cl (π ≫ ι) * cl w) := by
  rw [← cl_eq, ← cl_unit, ← isHomotopyNilpotent_class_iff, cl_sub]
  rfl

theorem exists_monic {M N : ModuleCat.{0} R} [Module.Finite R N] {f : Module.End R M} {s : M ⟶ N} {t : N ⟶ M}
    (h : Sm J (ModuleCat.ofHom f - s ≫ t)) : ∃ Q : R[X], Q.Monic ∧ Sm J (ModuleCat.ofHom (aeval f Q)) := by
  obtain ⟨Q, m, e⟩ := LinearMap.exists_monic_and_aeval_eq_zero R (t ≫ s).hom
  have key (Q : R[X]) : Sm J (t ≫ ModuleCat.ofHom (aeval f Q) - ModuleCat.ofHom (aeval (t ≫ s).hom Q) ≫ t) := by
    induction Q using Polynomial.induction_on with
    | C a => exact (congrArg (Sm J) (by ext; simp)).mp (zero_mem _)
    | add _ _ a b => exact (congrArg (Sm J) (by ext; simp; abel)).mp (add_mem a b)
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * X ^ n = Q at ih
      exact (congrArg (Sm J) (by ext; simp)).mp (add_mem ((h.left t).right (ModuleCat.ofHom (aeval f Q))) (ih.left (t ≫ s)))
  have := key Q
  rw [e] at this
  exact ⟨Q * X, m.mul monic_X, (congrArg (Sm J) (by ext; simp)).mp (add_mem (h.right (ModuleCat.ofHom (aeval f Q))) (this.left s))⟩

variable [IsNoetherianRing R] [∀ i, IsAdicComplete J (Z.X i)]

theorem Tiny.solv {w : ℕ → (Z ⟶ Z)} (t : Tiny J w) : Solv (E := End Z) w where
  ex c := (solve_chain (a := fun _ => 𝟙 Z) (.inr t) c).exists
  un _ h := congrFun ((solve_chain (a := fun _ => 𝟙 Z) (.inr t) 0).unique (y₂ := 0) (fun n => (h n).trans (zero_add _).symm) (by simp))

theorem Tiny.solv_cl {w : ℕ → (Z ⟶ Z)} (t : Tiny J w) : Solv fun n => cl (w n) where
  ex c := by
    obtain ⟨c, rfl⟩ := cl_surj.comp_left c
    obtain ⟨x, h⟩ := t.solv.ex c
    exact ⟨fun n => cl (x n), fun n => congrArg cl (h n)⟩
  un x h := solve_zero (a := fun _ => 𝟙 Z) (.inr t) x fun n => (h n).trans (Category.id_comp _).symm

theorem IsHomotopyNilpotent.exists_inv {c : HomotopyEnd Z} (h : IsHomotopyNilpotent J c) : ∃ y, y * (1 - c) = 1 := by
  obtain ⟨k, w, t, e⟩ := h.tiny
  obtain ⟨y, hy⟩ := t.solv_cl.ex fun n => ∑ j ∈ Finset.range (k n), c ^ j
  refine ⟨y 0, sub_eq_zero.1 (t.solv_cl.un (fun n => y n * (1 - c) - 1) (fun n => ?_) 0)⟩
  rw [hy n, add_mul, geom_sum_mul_neg, e]
  noncomm_ring

theorem fix_pow {C : Type*} [Category C] {A B : C} {a : A ⟶ A} {b : B ⟶ B} {g : A ⟶ B} (e : g = a ≫ g ≫ b) (n : ℕ) :
    g = (End.of a ^ n : End A) ≫ g ≫ (End.of b ^ n : End B) := by
  induction n with
  | zero => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | succ n ih =>
    have k (u : A ⟶ A) (v : B ⟶ B) : u ≫ g ≫ v = (u ≫ a) ≫ g ≫ b ≫ v := by simp [← reassoc_of% e]
    rw [pow_succ', pow_succ]
    exact ih.trans (k _ _)

theorem fix_zero {a : (ho R).obj Y ⟶ (ho R).obj Y} {b : (ho R).obj Z ⟶ (ho R).obj Z} (h : IsHomotopyNilpotent J (Z := Y) a ∨ IsHomotopyNilpotent J (Z := Z) b)
    (g : (ho R).obj Y ⟶ (ho R).obj Z) (e : g = a ≫ g ≫ b) : g = 0 := by
  obtain ⟨k, u, v, t, hu, hv⟩ : ∃ (k : ℕ → ℕ) (u : ℕ → (Y ⟶ Y)) (v : ℕ → (Z ⟶ Z)), (Tiny J u ∨ Tiny J v) ∧
      (∀ n, (ho R).map (u n) = (End.of a ^ k n : End _)) ∧ ∀ n, (ho R).map (v n) = (End.of b ^ k n : End _) := by
    rcases h with h | h <;> obtain ⟨k, w, t, e⟩ := h.tiny
    · exact ⟨k, w, _, .inl t, e, fun n => ((ho R).map_surjective _).choose_spec⟩
    · exact ⟨k, _, w, .inr t, fun n => ((ho R).map_surjective _).choose_spec, e⟩
  exact solve_zero t (fun _ => g) (fun n => by rw [hu, hv]; exact fix_pow e _) 0

variable [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]

theorem exists_split {e : HomotopyEnd Z} (ee : e * e = e) (h : ∀ i, ∃ r, HomotopyClassRankAt (Ideal.Quotient.mk J) e i r) :
    ∃ (P : Cx R) (ι : P ⟶ Z) (π : Z ⟶ P), (∀ i, Module.Free R (P.X i) ∧ Module.Finite R (P.X i)) ∧ ι ≫ π = 𝟙 P ∧ cl (π ≫ ι) = e := by
  choose r h using h
  obtain ⟨F, rfl, fin⟩ : ∃ F : End Z, clHom F = e ∧ ∀ i, ∃ (s : Z.X i ⟶ .of R ((Fin (r i) → R) × (Fin (r i) → R))) (t : _),
      Sm J (F.f i - s ≫ t) := by
    obtain ⟨w, rfl⟩ := cl_surj e
    choose a b s t m using fun i => rank_one Ideal.Quotient.mk_surjective (rk_cl.1 (h i))
    rw [Ideal.mk_ker] at m
    obtain ⟨v, e, k⟩ := exists_sq w a b
    refine ⟨v, (cl_eq.2 e).trans ee, fun i => ?_⟩
    obtain ⟨α, β, e⟩ := k i
    exact ⟨ModuleCat.ofHom ((s i).hom.prod (β ≫ s i).hom), ModuleCat.ofHom ((t i ≫ α).hom.coprod (t i).hom),
      (congrArg (Sm J) (by rw [e]; ext; simp; abel)).mp (add_mem ((m i).right α) ((m i).left β))⟩
  choose s t fin using fin
  let ev (i) : End Z →ₐ[R] Module.End R (Z.X i) := ⟨⟨⟨⟨fun f => (f.f i).hom, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  choose Q mo sm using fun i => exists_monic (f := ev i F) (fin i)
  simp only [aeval_algHom_apply] at sm
  obtain ⟨W, mo, d⟩ := exists_cofinal ⟨⟨{Q : R[X] | Q.Monic}, Monic.mul⟩, monic_one⟩ (f := Q) mo
  have dv {f g : End Z} {i} (h : Sm J (f.f i)) : f ∣ g → Sm J (g.f i) := by
    rintro ⟨c, rfl⟩
    exact h.left (c.f i)
  have ti : Tiny J fun n => (aeval F (W n) : End Z) := fun i => (d i).mono fun n d => dv (f := aeval F (Q i)) (sm i) (_root_.map_dvd _ d)
  obtain ⟨ε, εε, ⟨u, hu⟩, co, inv⟩ := exists_clean (z := F) (W := W) mo ti.solv
  have un : IsUnit (1 - F + F * ε) := by
    generalize 1 - F + F * ε = G at inv
    have iso (i) : IsIso (G.f i) := by
      obtain ⟨n, m⟩ := (ti i).exists
      obtain ⟨y, c, d⟩ := inv n
      have := (Module.End.isUnit_iff (ev i y * ev i G)).2 ((ConcreteCategory.isIso_iff_bijective _).1 (Sm.isIso (f := (y * G).f i) (dv m d)))
      exact (ConcreteCategory.isIso_iff_bijective _).2 ((Module.End.isUnit_iff _).1 ((c.map (ev i)).isUnit_mul_iff.1 this).2)
    exact (isUnit_iff_isIso _).2 (Hom.isIso_of_components G)
  have a : clHom F * clHom ε = clHom ε := by rw [hu, map_mul, ← mul_assoc, ee]
  have eq : clHom ε = clHom F := (un.map clHom).mul_left_cancel (by
    rw [map_add, map_sub, map_mul, map_one]
    simp [add_mul, sub_mul, a, ee, (co.map clHom).eq, (IsIdempotentElem.map εε clHom).eq])
  obtain ⟨P, ι, π, ιπ, πι⟩ := IsIdempotentComplete.idempotents_split Z ε εε
  refine ⟨P, ι, π, fun i => ?_, ιπ, πι ▸ eq⟩
  have k : u.f i ≫ F.f i = π.f i ≫ ι.f i := congr($(πι.trans hu).f i).symm
  have l : ι.f i ≫ π.f i = 𝟙 _ := congr($(ιπ).f i)
  obtain ⟨G, _, hG⟩ : ∃ G : Z.X i ⟶ Z.X i, IsIso G ∧ ι.f i ≫ u.f i ≫ s i ≫ t i = ι.f i ≫ G :=
    ⟨𝟙 _ - u.f i ≫ (F.f i - s i ≫ t i), Sm.isIso (J := J) (by rw [sub_sub_cancel]; exact (fin i).left _), by simp [k, reassoc_of% l]⟩
  exact free_of_retract (ι.f i ≫ u.f i ≫ s i) (t i ≫ CategoryTheory.inv G ≫ π.f i) (by simp [reassoc_of% hG, l])

end ArtinAllFields.OperatorCalculus.Mod
