import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LongExactSequences
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory HomologicalComplex CochainComplex Function Sh
variable {R k κ : Type} [CommRing R] [Field k] {G G' : Type*} {X Y Z : ArtinAllFields.OperatorCalculus.Cx R} {i j : ℤ}

def hm (j : ℤ) (f : X ⟶ Y) : X.homology j →ₗ[R] Y.homology j := (homologyMap f j).hom

theorem homologyMap_comp_apply₃ (f : X ⟶ Y) (g : Y ⟶ Z) (z) : hm j (f ≫ g) z = hm j g (hm j f z) := by simp [hm, homologyMap_comp]
theorem homologyMap_eq_of_homotopy₃ {f g : X ⟶ Y} (h : ArtinAllFields.OperatorCalculus.Htpy f g) : hm j f = hm j g := congrArg ModuleCat.Hom.hom (h.some.homologyMap_eq j)
@[simp] theorem homologyMap_zero₂ : hm j (0 : X ⟶ Y) = 0 := by simp [hm]
@[simp] theorem homologyMap_id₂ : hm j (𝟙 X) = 1 := by simp [hm]; rfl

variable (𝔲 : Set G) (a : G → (X ⟶ X)) (b : G → (Y ⟶ Y))

def ev (j : ℤ) : FreeAlgebra R G →ₐ[R] Module.End R (X.homology j) := FreeAlgebra.lift R fun g => hm j (a g)

@[simp] theorem ev_ι (g) : ev a j (.ι R g) = hm j (a g) := FreeAlgebra.lift_ι_apply ..

def IntertwinesOperators (f : X.homology i →ₗ[R] Y.homology j) : Prop := ∀ g z, f (hm i (a g) z) = hm j (b g) (f z)
def Cen : Prop := ∀ u ∈ 𝔲, ∀ j, IntertwinesOperators a a (hm j (a u))

inductive Cones : ∀ {Y : ArtinAllFields.OperatorCalculus.Cx R}, (G → (Y ⟶ Y)) → Prop
  | refl : Cones a
  | iso {Y Z : ArtinAllFields.OperatorCalculus.Cx R} {b : G → (Y ⟶ Y)} {c : G → (Z ⟶ Z)} : Cones b → (∀ j, ∃ e : Y.homology j ≃ₗ[R] Z.homology j, IntertwinesOperators b c e.toLinearMap) → Cones c
  | step {Y Z : ArtinAllFields.OperatorCalculus.Cx R} (b : G → (Y ⟶ Y)) (c : G → (Z ⟶ Z)) (u) : Cones b → u ∈ 𝔲 → Cen 𝔲 b → Cen 𝔲 c →
    (∀ j, ∃ (h : _ →ₗ[R] Z.homology j) (d : _ →ₗ[R] Y.homology (j + 1)), IntertwinesOperators b c h ∧ IntertwinesOperators c b d ∧ Exact (hm j (b u)) h ∧ Exact h d) → Cones c

variable {𝔲 a b}

theorem IntertwinesOperators.ev {f : X.homology i →ₗ[R] Y.homology j} (h : IntertwinesOperators a b f) (x z) : f (ev a i x z) = ev b j x (f z) := by
  induction x generalizing z <;> simp [*, h _ _]

theorem of_eqv (h : InductionComplexes.Eqv a b) (j) : ∃ e : X.homology j ≃ₗ[R] Y.homology j, IntertwinesOperators a b e.toLinearMap :=
  h.elim fun e h => ⟨(e.toHomologyIso j).toLinearEquiv, fun g z => show hm j e.hom _ = hm j _ (hm j e.hom _) by rw [← homologyMap_comp_apply₃, ← homologyMap_comp_apply₃, homologyMap_eq_of_homotopy₃ (h.1 g)]⟩

theorem Cones.congr (h : Cones 𝔲 a b) {c : G → (Y ⟶ Y)} (e : ∀ g j, hm j (b g) = hm j (c g)) : Cones 𝔲 a c := h.iso fun j => ⟨.refl _ _, fun g => LinearMap.congr_fun (e g j)⟩

theorem Cones.kos {K : Kos κ (ModuleCat.{0} R)} {t : G → (K ⟶ K)} (h : Cones 𝔲 a fun g => (t g).1) (e : t '' 𝔲 = Set.range (PatchedBaseChange.opU K)) (l) :
    Cones 𝔲 a fun g => ((Kos.cones l).map (t g)).1 := by
  have cen (l) : Cen 𝔲 fun g => ((Kos.cones l).map (t g)).1 := fun u m j g z => by
    obtain ⟨k, e⟩ := e.le ⟨u, m, rfl⟩
    simp only [← homologyMap_comp_apply₃, ← e, PatchedBaseChange.cones_opU]
    exact congrArg (hm j · z) (((Kos.cones l).map (t g)).2 k).symm
  induction l with
  | nil => exact h
  | cons k l ih =>
  obtain ⟨u, m, e⟩ := e.ge ⟨k, rfl⟩
  refine ih.step _ _ u m (cen _) (cen _) fun j => ?_
  simp only [e, PatchedBaseChange.cones_opU]
  let f := ((Kos.cones l).obj K).U k
  have := HasDerivedCategory.standard (ModuleCat.{0} R)
  have d := DerivedCategory.mappingCone_triangle_distinguished f
  have ex {S : ShortComplex (ModuleCat.{0} R)} := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1
  have nat {T : Pretriangulated.Triangle (ArtinAllFields.OperatorCalculus.Cx R)} (φ : G → (T ⟶ T)) :
      IntertwinesOperators (fun g => (φ g).hom₂) (fun g => (φ g).hom₃) (hm j T.mor₂) ∧ IntertwinesOperators (fun g => (φ g).hom₃) (fun g => (φ g).hom₁) (homologyδOfTriangle T j _ rfl).hom := by
    refine ⟨fun g z => by simp only [← homologyMap_comp_apply₃, (φ g).comm₂], fun g z => ?_⟩
    have := congrArg ((homologyFunctor (ModuleCat.{0} R) (.up ℤ) 0).shiftMap · j (j + 1) (add_comm _ _)) (φ g).comm₃
    simp only [Functor.shiftMap_comp] at this
    exact congrArg (·.hom z) (this.trans (Functor.shiftMap_comp' ..)).symm
  have n := nat fun g => mappingCone.triangleMap f f _ _ (((Kos.cones l).map (t g)).2 k)
  exact ⟨_, _, n.1, n.2, ex (homologyMap_exact₂_of_distTriang _ d j), ex (homologyMap_exact₃_of_distTriang _ d j _ rfl)⟩

open mappingCone in
theorem cone_null (f : X ⟶ X) : ArtinAllFields.OperatorCalculus.Htpy (map f f f f rfl) 0 := by
  refine ⟨descHomotopy f _ _ 0 (inl f) ?_ ?_⟩ <;> simp [mappingCone.map]

theorem kos_null [Fintype κ] (K : Kos κ (ModuleCat.{0} R)) (k) : hm j (kos.map (PatchedBaseChange.opU K k)) = 0 := by
  obtain ⟨e⟩ := PatchedBaseChange.cones_perm (𝒞 := ModuleCat.{0} R) (List.perm_cons_erase (a := k) (l := Finset.univ.toList) (by simp))
  change hm j ((Kos.cones _).map _).1 = 0
  rw [← NatIso.naturality_2 e, PatchedBaseChange.cones_opU]
  exact (homologyMap_eq_of_homotopy₃ ⟨(((cone_null _).some.compRight (e.inv.app K).1).compLeft (e.hom.app K).1).trans (.ofEq (by erw [Limits.zero_comp, Limits.comp_zero]))⟩).trans homologyMap_zero₂

open scoped IsMulCommutative in
theorem exists_pow {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] {f u : Module.End R M} (c : u * f = f * u) (l : ∀ z, ∃ y, u y = f z) :
    ∃ n : ℕ, ∃ y ∈ Algebra.adjoin R {f, u}, f ^ n = u * y := by
  have key {A : Type} [CommRing A] [Module A M] [Module.Finite A M] (i : ∀ a : A, (∀ z : M, a • z = 0) → a = 0) (f u : A) (l : ∀ z : M, ∃ y, u • y = f • z) : ∃ n : ℕ, u ∣ f ^ n := by
    obtain ⟨q, m, -, c, e⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A (algebraMap A (Module.End A M) f) (.span {u}) <| by
      rintro _ ⟨z, rfl⟩; obtain ⟨y, e⟩ := l z
      rw [Module.algebraMap_end_apply, ← e]; exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
    rw [Polynomial.aeval_algebraMap_apply] at e
    have : q.eval f = 0 := i _ (LinearMap.congr_fun e)
    rw [q.eval_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, one_mul] at this
    exact ⟨_, (dvd_add_right (Finset.dvd_sum fun i m => (Ideal.mem_span_singleton.1 (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 m)) (c i))).mul_right (f ^ i))).1
      ((dvd_zero u).trans this.symm.dvd)⟩
  have := Algebra.isMulCommutative_adjoin R (s := {f, u}) (fun a ha b hb _ => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact c | exact c.symm)
  have := Module.Finite.of_restrictScalars_finite R (Algebra.adjoin R {f, u}) M
  obtain ⟨n, y, e⟩ := key (A := Algebra.adjoin R {f, u}) (fun a h => Subtype.ext (LinearMap.ext h)) ⟨f, Algebra.subset_adjoin (.inl rfl)⟩ ⟨u, Algebra.subset_adjoin (.inr rfl)⟩ l
  exact ⟨n, y, y.2, congrArg Subtype.val e⟩

namespace Cones
variable (h : Cones 𝔲 a b)
include h

theorem nilpotent {x} (z : ∀ j ≥ i, ev a j x = 0) : ∀ j ≥ i, ∃ n : ℕ, ∀ z, ev b j (x ^ n) z = 0 := by
  induction h with
  | refl => exact fun j l => ⟨1, by simp [z j l]⟩
  | iso _ e ih => exact fun j l => (e j).elim fun e k => (ih j l).imp fun n h => e.surjective.forall.2 fun z => (k.ev _ z).symm.trans (by rw [h, map_zero])
  | step b c u _ _ _ _ e ih =>
    intro j l
    obtain ⟨h, d, eh, ed, -, ex⟩ := e j
    obtain ⟨n, hn⟩ := ih j l
    obtain ⟨m, hm⟩ := ih (j + 1) (by omega)
    refine ⟨n + m, fun z => ?_⟩
    obtain ⟨y, e⟩ := (ex _).1 ((ed.ev _ z).trans (hm _))
    rw [pow_add, map_mul, Module.End.mul_apply, ← e, ← eh.ev, hn, map_zero]

variable (fin : ∀ j, IsNoetherian R (X.homology j))
include fin

theorem noeth (j) : IsNoetherian R (Y.homology j) := by
  induction h generalizing j with
  | refl => exact fin j
  | iso _ e ih => exact isNoetherian_of_linearEquiv (e j).choose
  | step b c u _ _ _ _ e ih => obtain ⟨h, d, -, -, -, ex⟩ := e j; exact isNoetherian_of_range_eq_ker h d ex.linearMap_ker_eq.symm

theorem extend (χ : FreeAlgebra R G →+* k) (hχ : ∀ u ∈ 𝔲, χ (.ι R u) = 0) (ℓ : X.homology i →ₗ[R] R) (hℓ : ∀ u ∈ 𝔲, ∀ z, ℓ (hm i (a u) z) = 0) {x} (n : χ x ≠ 0)
    (o : ∀ z, ev b (i + 1) x z = 0) : ∃ (f : X.homology i →ₗ[R] Y.homology i) (y : _) (l : _ →ₗ[R] R), IntertwinesOperators a b f ∧ χ y ≠ 0 ∧ (∀ u ∈ 𝔲, ∀ z, l (hm i (b u) z) = 0) ∧
      ∀ z, l (f z) = ℓ (ev a i y z) := by
  induction h generalizing x with
  | refl => exact ⟨.id, 1, ℓ, fun _ _ => rfl, by simp, hℓ, by simp⟩
  | iso _ e ih =>
    choose e k using e
    obtain ⟨f, y, l, hf, hy, hl, eq⟩ := ih n fun z => (e _).map_eq_zero_iff.1 (((k _).ev ..).trans (o _))
    exact ⟨e i ∘ₗ f, y, l ∘ₗ (e i).symm, fun g z => (congrArg (e i) (hf g z)).trans (k i g _), hy,
      fun u m => (e i).surjective.forall.2 fun z => (congrArg l ((e i).symm_apply_eq.2 (k i u z).symm)).trans (hl u m z), by simpa⟩
  | step b c u p m cb cc e ih =>
    choose h d eh ed e₁ e₂ using e
    have := p.noeth fin
    obtain ⟨x, n, o⟩ : ∃ x, χ x ≠ 0 ∧ ∀ z, ev b (i + 1) x z = 0 := by
      obtain ⟨r, y, my, e⟩ := exists_pow (f := ev b (i + 1) x) (LinearMap.ext ((cb u m _).ev x)) fun z => (e₁ _ _).1 (((eh _).ev ..).trans (o _))
      obtain ⟨y, rfl⟩ := Algebra.adjoin_le (S := (ev b (i + 1)).range) (Set.pair_subset ⟨x, rfl⟩ ⟨_, ev_ι b u⟩) my
      exact ⟨x ^ r - .ι R u * y, by simp [hχ u m, n], by simp [e]⟩
    obtain ⟨f, y, l, hf, hy, hl, eq⟩ := ih n o
    have r (z) : ev c i x z ∈ (h i).range := (e₂ _ _).1 (((ed _).ev ..).trans (o _))
    obtain ⟨l', k⟩ : ∃ l' : _ →ₗ[R] R, ∀ {z v}, h i v = ev c i x z → l' z = l v := by
      refine ⟨(h i).ker.liftQ l (fun z e => ((e₁ i z).1 e).elim fun v e => e ▸ hl u m v) ∘ₗ (h i).quotKerEquivRange.symm.toLinearMap ∘ₗ (ev c i x).codRestrict _ r, fun {z v} e => ?_⟩
      rw [LinearMap.comp_apply]; exact LinearMap.congr_arg ((h i).quotKerEquivRange.symm_apply_eq (y := (h i).ker.mkQ v) |>.2 (Subtype.ext e.symm))
    refine ⟨h i ∘ₗ f, y * x, l', fun g z => (congrArg (h i) (hf g z)).trans (eh i g _), by simp [n, hy], fun u m z => (r z).elim fun v e => (k ?_).trans (hl u m v),
      fun z => (k ((eh i).ev ..)).trans ?_⟩
    · rw [eh, e, (cc u m i).ev]
    · rw [← hf.ev, eq, map_mul]; rfl
end Cones

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
