import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelLoweringReduction
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.CommutingProducts
open ArtinGalois.Fam CategoryTheory ArtinGaloisProofs.LevelInclusion ArtinGaloisProofs.LevelMatchingDescent groupCohomology
noncomputable section
namespace ArtinSoluble.X.Fr.LevelHomologicalAlgebra
variable {R G α ι κ Ω : Type} [CommRing R] [Group G] {P X X' : CochainComplex (ModuleCat.{0} R) ℕ} {V W : Rep.{0} R G}

theorem guard_ex [Zero α] {p : Prop} {q : p → α → Prop} (h : ∀ a, ∃ x, q a x) : ∃ x, ∀ a, q a x :=
  (em p).elim (fun a => (h a).imp fun _ b _ => b) fun n => ⟨0, (absurd · n)⟩

theorem mono_cochains (a : V ⟶ W) (_ : Mono a) : Mono ((cochainsFunctor R G).map a) :=
  HomologicalComplex.mono_of_mono_f _ fun i => cochainsMap_id_f_map_mono a i

theorem cochains_comm (e : G →* G) (a : V ⟶ W) (φ : Rep.res e V ⟶ V) (φ' : Rep.res e W ⟶ W)
    (h : ∀ f, a.hom.toLinearMap (φ.hom.toLinearMap f) = φ'.hom.toLinearMap (a.hom.toLinearMap f)) :
    cochainsMap e φ ≫ (cochainsFunctor R G).map a = (cochainsFunctor R G).map a ≫ cochainsMap e φ' :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => h _)

def fold (u : α → (X ⟶ X)) (l : List α) : X ⟶ X := l.foldr (fun a g => u a ≫ g) (𝟙 X)

theorem exists_list [Finite R] [Finite α] (u : α → (X ⟶ X)) (c : ∀ a b, u a ≫ u b = u b ≫ u a) : ∃ l, (∀ a, a ∈ l) ∧
    ∀ g : X ⟶ X, (∃ e : α ↪ α, ∀ a, ∃ s : Rˣ, g ≫ u (e a) = (s : R) • (u a ≫ g)) → g ≫ fold u l = fold u l ≫ g := by
  obtain ⟨l, nd, hl⟩ := Finite.exists_univ_list α
  refine ⟨(List.replicate (Nat.card Rˣ) l).flatten, fun a => List.mem_flatten.2 ⟨l, List.mem_replicate.2 ⟨Nat.card_pos.ne', rfl⟩, hl a⟩, fun g ⟨e, h⟩ => ?_⟩
  have mul {a a' b b' : X ⟶ X} {s t : Rˣ} (x : g ≫ a' = (s : R) • (a ≫ g)) (y : g ≫ b' = (t : R) • (b ≫ g)) :
      g ≫ a' ≫ b' = (s * t).1 • ((a ≫ b) ≫ g) := by rw [← Category.assoc, x]; simp [y, mul_smul]
  have one (l : List α) : ∃ s : Rˣ, g ≫ fold u (l.map e) = (s : R) • (fold u l ≫ g) := by
    induction l with
    | nil => exact ⟨1, by simp [fold]⟩
    | cons a l ih => exact ⟨_, mul (h a).choose_spec ih.choose_spec⟩
  have app (l m) : fold u (l ++ m) = fold u l ≫ fold u m := by
    induction l with
    | nil => exact (Category.id_comp _).symm
    | cons a l ih => exact (congrArg (u a ≫ ·) ih).trans (Category.assoc ..).symm
  obtain ⟨s, hs⟩ := one l
  have p : (l.map e).Perm l := (List.subperm_of_subset (nd.map e.injective) fun a _ => hl a).perm_of_length_le (by simp)
  rw [show fold u (l.map e) = fold u l from p.foldr_eq' (fun a _ b _ z => by rw [← Category.assoc, c, Category.assoc]) _] at hs
  have (k : ℕ) : g ≫ fold u (List.replicate k l).flatten = (s ^ k).1 • (fold u (List.replicate k l).flatten ≫ g) := by
    induction k with
    | zero => simp [fold]
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, app, pow_succ', mul hs ih]
  rw [this, pow_card_eq_one', Units.val_one, one_smul]

theorem descend {U : ι → (X ⟶ X)} {N : κ → (X ⟶ X)} {O : Ω → (X ⟶ X)} {U' N' O'} {o : Ω → (P ⟶ P)} (h : Matches P X' ι κ U' N' Ω o O') (a : X ⟶ X') (b : X' ⟶ X)
    (e : α → ι) (l : List α) (_ : Mono a) (_ : ∀ i, Finite (X.homology i)) (_ : ∀ i, Finite (X'.homology i)) (E : b ≫ a = fold (U' <| e ·) l)
    (hU : ∀ j, U j ≫ a = a ≫ U' j ∧ ∀ w, U' j ≫ U' (e w) = U' (e w) ≫ U' j) (hN : ∀ j, N j ≫ a = a ≫ N' j ∧ ∀ w, N' j ≫ U' (e w) = U' (e w) ≫ N' j)
    (hO : ∀ j, O j ≫ a = a ≫ O' j ∧ O' j ≫ fold (U' <| e ·) l = fold (U' <| e ·) l ≫ O' j) : Matches P X ι κ U N Ω o O := by
  have back {x : X ⟶ X} {y} (h : x ≫ a = a ≫ y) (k : y ≫ fold (U' <| e ·) l = fold (U' <| e ·) l ≫ y) : y ≫ b = b ≫ x := by
    simpa only [← cancel_mono a, ← E, Category.assoc, h] using k
  have cm {x : X ⟶ X} {y w} (h : x ≫ a = a ≫ y) (k : y ≫ U' (e w) = U' (e w) ≫ y) : U (e w) ≫ x = x ≫ U (e w) := by
    simp only [← cancel_mono a, Category.assoc, h, reassoc_of% h, (hU (e w)).1, reassoc_of% (hU (e w)).1, k]
  refine matches_down U N U' N' o O O' a b (hU · |>.1) (hN · |>.1) (fun j => back (hU j).1 (fold_comm _ _ _ fun w _ => (hU j).2 w))
    (fun j => back (hN j).1 (fold_comm _ _ _ fun w _ => (hN j).2 w)) (fun j => back (hO j).1 (hO j).2) (fun i => ?_) (fun i => ?_) h
  · rw [E]; exact (fold_good U' N' e (fun w j => ((hU j).2 w).symm) (fun w j => ((hN j).2 w).symm) i l).2
  · rw [show a ≫ b = fold (U <| e ·) l by rw [← cancel_mono a, Category.assoc, E]; exact (fold_incl _ _ a (fun w => (hU _).1) l).symm]
    exact fold_onto U N e (fun w j => cm (hU j).1 ((hU j).2 w)) (fun w j => cm (hN j).1 ((hN j).2 w)) i l

end ArtinSoluble.X.Fr.LevelHomologicalAlgebra
