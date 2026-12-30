import Gln.GaussianModel.Cohomology.Family.Smooth.Defs
import Gln.GaussianModel.Cohomology.Classes.Sheaf.ExactSequences
import Gln.GaussianModel.Cohomology.Complexes.Abelian

set_option backward.isDefEq.respectTransparency false

namespace RamanujanBound.Variety.Rep
open CategoryTheory Function
variable {k : Type} [Field k] {X : Variety k} {Λ : Type} [Ring Λ] [Algebra k Λ] {B E F G M N Q Q' N' : X.Rep Λ}

theorem exists_lift_injective (u : E ⟶ G) {i : F ⟶ G} (j : Injective i.hom) (h : ∀ m, ∃ n, i n = u m) : ∃ v : E ⟶ F, ∀ m, i (v m) = u m := by
  obtain ⟨l, z⟩ := Mod.exists_lift u.mod j h
  have z m : i (l m) = u m := congr($z m)
  exact ⟨⟨l, fun r m => j (by simp [z])⟩, z⟩

theorem exists_desc_surjective (u : E ⟶ G) {p : E ⟶ F} (s : Surjective p.hom) (h : ∀ m, p m = 0 → u m = 0) : ∃ v : F ⟶ G, ∀ m, v (p m) = u m := by
  obtain ⟨l, z⟩ := Mod.exists_desc u.mod s h
  have z m : l (p m) = u m := congr($z m)
  exact ⟨⟨l, fun r => s.forall.2 fun m => by rw [← p.comm, z, z, u.comm]⟩, z⟩

theorem exists_lift_projective [CategoryTheory.Projective B] (u : B ⟶ G) (p : F ⟶ G) (h : ∀ g, ∀ m ∈ B.deg g, ∃ n, p n = u m) :
    ∃ v : B ⟶ F, ∀ m, p (v m) = u m := by
  have : Epi (toImage p) := (GaussianCohomology.Cut.epi_rep _).2 p.hom.surjective_rangeRestrict
  obtain ⟨v, e⟩ := Projective.factors (lift u (B.induction h fun _ _ => (p.hom.range.comap u.hom).add_mem) : B ⟶ image p) (toImage p)
  exact ⟨v, fun m => congr(($e m).1)⟩

instance projective_freeOn (V : Type) [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V] [Module.Projective Λ V] (g : X.G) :
    CategoryTheory.Projective (X.freeOn Λ V g) := by
  obtain ⟨g, rfl⟩ := neg_surjective g
  refine ⟨fun {E F} u p e => ?_⟩
  let i : V →ₗ[Λ] (X.freeOn Λ V (-g)).Part g := ⟨⟨fun v => ⟨(1 : X.A) ⊗ₜ v, Mod.tmul_mem_times (M := X.O) (by simpa using X.one_mem) v⟩,
    fun _ _ => Part.ext (TensorProduct.tmul_add ..)⟩, fun _ _ => rfl⟩
  obtain ⟨f, h⟩ := Module.projective_lifting_property (p.part g) (u.part g ∘ₗ i) (part_surjective ((GaussianCohomology.Cut.epi_rep _).1 e) g)
  refine ⟨E.fromFree f, hom_ext fun x => x.inductionOn (fun (a : X.A) v => ?_) fun _ _ a b => by simp only [map_add, a, b]⟩
  exact ((p.hom.map_smul a (f v).1).trans congr(a • ($h v).1)).trans ((u.hom.map_smul ..).symm.trans (congrArg _ (TensorProduct.tmul_eq_smul_one_tmul a v).symm))

theorem exists_lift_good (η : B ⟶ M.H 0) (h : ∀ g, B.deg g = ⊥ ∨ M.Good g) (t : X.torsion M = ⊥) : ∃ u : B ⟶ M, ∀ m, X.toH M (u m) = η m := by
  refine exists_lift_injective η (i := M.toH) (LinearMap.ker_eq_bot.1 (ker_toH.trans t))
    (B.induction (fun g m a => ?_) fun _ _ => ((X.toH M).range.comap η.hom).add_mem)
  obtain z | z := h g
  · exact ⟨0, by simp [show m = 0 from z.le a]⟩
  · exact (z.exists (η.mod.map_mem a)).imp fun _ => And.right

theorem exists_pushout_elementwise (u : E ⟶ F) (v : E ⟶ G) (f : F ⟶ B) (g : G ⟶ B) (h : ∀ m, f (u m) = g (v m)) : ∃ (W : X.Rep Λ) (a : F ⟶ W) (b : G ⟶ W) (c : W ⟶ B),
    (∀ w, ∃ x y, a x + b y = w) ∧ (∀ x y, a x = b y ↔ ∃ m, u m = x ∧ v m = y) ∧ (∀ x, c (a x) = f x) ∧ ∀ y, c (b y) = g y := by
  refine ⟨coker (pair u (-v)), inl F G ≫ toCoker _, inr F G ≫ toCoker _, desc (copair f g) ?_, ?_, fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · rintro _ ⟨m, rfl⟩; change f (u m) + g (-v m) = 0; simp [h]
  · rintro ⟨w⟩; exact ⟨w.1, w.2, congrArg Submodule.Quotient.mk w.fst_add_snd⟩
  · refine (Submodule.Quotient.eq _).trans (exists_congr fun m => ?_); change (u m, -v m) = (x, 0) - (0, y) ↔ _; simp
  · change f x + g 0 = _; simp
  · change f 0 + g y = _; simp

theorem sheafExact_iff {u : E ⟶ F} {v : F ⟶ G} : SheafExact u v ↔ (∀ m, v (u m) = 0) ∧ ∀ (x : X.Point) n, v n = 0 → ∃ a ∉ x.ideal, ∃ m, u m = a • n :=
  ⟨fun h => ⟨h.zero, fun x => (exactOn_iff h.zero).1 h.exact x trivial⟩, fun h => ⟨h.1, (exactOn_iff h.1).2 fun x _ => h.2 x⟩⟩

theorem SheafExact.exists {u : E ⟶ F} {v : F ⟶ G} (h : SheafExact u v) (x : X.Point) {n} (z : v n = 0) : ∃ a ∉ x.ideal, ∃ m, u m = a • n :=
  (sheafExact_iff.1 h).2 x n z

theorem SheafExact.of_exact {u : E ⟶ F} {v : F ⟶ G} (h : Exact u.hom v.hom) : SheafExact u v := ⟨h.apply_apply_eq_zero, .of_exact h⟩

theorem NoExtTwo.of_isoOn (h : NoExtTwo Q N) (v : Q ⟶ Q') (w : N ⟶ N') (hv : X.IsoOn .univ v.hom) (hw : X.IsoOn .univ w.hom) : NoExtTwo Q' N' := by
  intro A B C i d p u a b c e
  obtain ⟨Ω, L, j, q, f, g, a, b, c, e⟩ := h (w ≫ i) d p (v ≫ u) (a.comp hw.inj) ⟨fun _ => b.zero _, hw.surj.exactOn_comp.2 b.exact⟩ c e
  exact ⟨Ω, L, j, q ≫ v, f, g, a, ⟨by simp [b.zero], hv.inj.exactOn_comp.2 b.exact⟩, hv.surj.comp c, e⟩

theorem NoExtTwo.saturate (h : NoExtTwo N N) (l : M.Like N) : NoExtTwo (M.H 0) (M.H 0) := by
  obtain ⟨e⟩ := l
  have := (IsoOn.of_bijective (bijective_iso e.symm)).comp (X.isoOn_toH N .univ)
  exact h.of_isoOn (N.toH ≫ e.inv) (N.toH ≫ e.inv) this this

theorem exists_retraction_H [CategoryTheory.Projective B] {i : N ⟶ E} {p : E ⟶ B} (a : X.InjOn .univ i.hom) (b : SheafExact i p) (c : X.SurjOn .univ p.hom)
    (h : ∀ g, B.deg g = ⊥ ∨ N.cohomologyDegreePart 1 g = ⊥) : ∃ r : E ⟶ N.H 0, ∀ m, r (i m) = X.toH N m := by
  have S := ShortExact.of_on a b.exact c
  obtain ⟨s, e⟩ := exists_lift_projective B.toH (mapH p 0) fun g m d => by
    obtain z | z := h g
    · exact ⟨0, by simp [show m = 0 from z.le d]⟩
    · exact (S.exact₃ 0 _).1 (z.le (S.δ_mem (B.toH.mod.map_mem d)))
  obtain ⟨r, h⟩ := exists_lift_injective (E.toH - p ≫ s) (i := mapH i 0) S.injective fun m =>
    (S.exact₂ 0 _).1 (((X.mapH 0 p.hom).map_sub (X.toH E m) (s (p m))).trans (sub_eq_zero.2 (e (p m)).symm))
  exact ⟨r, fun m => S.injective ((h _).trans (by simp [b.zero]))⟩

theorem NoExtTwo.unobstructed (h : NoExtTwo M M) : M.Unobstructed := by
  intro B₂ B₁ B₀ _ e d p γ ed dp s z ker
  obtain ⟨A, i, b, c, gen, eq, ci, cb⟩ := exists_pushout_elementwise γ e 0 d (by simp [ed.zero])
  replace ci x : c (i x) = 0 := ci x
  have inj : Injective i.hom := (injective_iff_map_eq_zero _).2 fun x z => by
    obtain ⟨m, rfl, o⟩ := (eq x 0).1 (z.trans (map_zero _).symm); exact ker m o
  have ic : SheafExact i c := sheafExact_iff.2 ⟨ci, fun x w z => by
    obtain ⟨m, y, rfl⟩ := gen w
    obtain ⟨a, n, v, h⟩ := ed.exists x (n := y) (by simpa [ci, cb] using z)
    exact ⟨a, n, a • m + γ v, by simp [(eq _ _).2 ⟨v, rfl, h⟩]⟩⟩
  obtain ⟨Ω, L, j, q, f, g, ji, jq, qs, gj, pg⟩ := h i c p (𝟙 M) (.of_injective inj) ic (sheafExact_iff.2
    ⟨fun w => by obtain ⟨m, y, rfl⟩ := gen w; simp [ci, cb, dp.zero], fun x n z =>
      let ⟨a, o, y, h⟩ := dp.exists x z; ⟨a, o, b y, (cb y).trans h⟩⟩) s
  replace pg m : p (g m) = q m := pg m
  obtain ⟨W, α, β, τ, gen', eq', τα, τβ⟩ := exists_pushout_elementwise f j c g fun m => (gj m).symm
  refine (exists_retraction_H (i := i ≫ α) (p := τ) (injOn_iff.2 fun x _ m z => ?_) (sheafExact_iff.2 ⟨by simp [τα, ci], fun x w z => ?_⟩)
    (surjOn_iff.2 fun x _ y => ?_) z).elim fun r h => ⟨b ≫ α ≫ r, fun m => by simp [← h, (eq _ _).2 ⟨m, rfl, rfl⟩]⟩
  · obtain ⟨v, h, z⟩ := (eq' (i m) 0).1 (z.trans (map_zero _).symm)
    obtain ⟨a, n, z⟩ := injOn_iff.1 ji x trivial v z
    exact ⟨a, n, inj (by rw [map_smul, ← h, ← map_smul, z, map_zero, map_zero])⟩
  · obtain ⟨m, y, rfl⟩ := gen' w
    rw [map_add, τα, τβ] at z
    obtain ⟨a, n, v, h⟩ := jq.exists x (n := y) (by obtain ⟨m, y, rfl⟩ := gen m; simpa [ci, cb, dp.zero, pg] using congr(p $z))
    obtain ⟨a', n', l, h'⟩ := ic.exists x (n := a • m + f v) (by simp [← gj, h, ← smul_add, z])
    exact ⟨a' * a, x.isPrime.mul_notMem n' n, l, by simp [h', (eq' _ _).2 ⟨v, rfl, h⟩, mul_smul]⟩
  · obtain ⟨a, n, l, h⟩ := surjOn_iff.1 qs x trivial (p y)
    obtain ⟨a', n', v, h'⟩ := dp.exists x (n := a • y - g l) (by simp [pg, h])
    exact ⟨a' * a, x.isPrime.mul_notMem n' n, α (b v) + β (a' • l), by simp [τα, τβ, cb, h', mul_smul, smul_sub]⟩

theorem Unobstructed.of_H (h : (M.H 0).Unobstructed) : M.Unobstructed := by
  intro B₂ B₁ B₀ _ e d p γ ed dp s z ker
  have t := X.isoOn_toH M .univ
  obtain ⟨η, h⟩ := h e d (p ≫ M.toH) (γ ≫ M.toH) ed ⟨by simp [dp.zero], t.inj.exactOn_comp.2 dp.exact⟩ (t.surj.comp s)
    (fun g => (z g).imp_right (Mod.eq_bot_of_surjective (mapH M.toH 1).mod (X.mapH_toH_bijective M 1).2)) fun m z => by simp [ker m z]
  have b := X.toH_H_bijective M
  obtain ⟨v, e⟩ := exists_lift_injective η (i := (M.H 0).toH) b.1 fun _ => b.2 _
  exact ⟨v, fun m => b.1 ((e _).trans (h m))⟩

end RamanujanBound.Variety.Rep
