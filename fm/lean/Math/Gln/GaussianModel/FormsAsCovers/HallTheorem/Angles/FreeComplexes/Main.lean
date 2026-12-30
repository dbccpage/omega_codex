import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.CastelnuovoMumfordPresentation

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large

attribute [local instance] Abelian.hasFiniteBiproducts

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}
  [Cells 𝔸] {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → MvPolynomial V ℤ} {Y : 𝔸.Mod R} {W T : Val R}

abbrev compHom {A B C : Pencil ι (Val R)} (u : A.Hom B) (v : B.Hom C) : A.Hom C :=
  ⟨u.src ≫ v.src, u.tgt ≫ v.tgt, fun i => by simp [reassoc_of% u.comm i, v.comm]⟩

theorem exists_sum (A : κ → Pencil ι (Val R)) (f : ∀ k, _ ⟶ Y) (z : ∀ k, lin 𝔸 d x (A k) ≫ f k = 0) :
    ∃ (B : _) (u : ∀ k, (A k).Hom B) (p : _), lin 𝔸 d x B ≫ p = 0 ∧ (∀ k, (O 𝔸 R d).map (u k).tgt ≫ p = f k) ∧ B.size = ∑ k, (A k).size := by
  let B : Pencil ι (Val R) := ⟨⨁ fun k => (A k).src, ⨁ fun k => (A k).tgt, fun i => biproduct.map fun k => (A k).map i⟩
  let u (k) : (A k).Hom B := ⟨biproduct.ι (fun k => (A k).src) k, biproduct.ι (fun k => (A k).tgt) k, by simp [B]⟩
  have e (k) : (O 𝔸 R d).map (u k).tgt ≫ ∑ l, (O 𝔸 R d).map (biproduct.π _ l) ≫ f l = f k := by
    rw [Preadditive.comp_sum, Fintype.sum_eq_single k] <;> simp +contextual [← Functor.map_comp_assoc, u, B, Ne.symm, biproduct.ι_π_ne]
  refine ⟨B, u, _, ?_, e, by simp [Pencil.size, B, len_biproduct, Finset.sum_add_distrib]⟩
  rw [← Category.id_comp (lin .. ≫ _), ← CategoryTheory.Functor.map_id, ← biproduct.total, Functor.map_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Functor.map_comp_assoc, lin_comm_assoc (u k), e, z, comp_zero]

theorem exists_desc [Split R] (v : W ⟶ T) {p : _ ⟶ Y} (z : (O 𝔸 R d).map v ≫ p = 0) : ∃ q, (O 𝔸 R d).map (cokernel.π v) ≫ q = p :=
  (isTri_kernel 𝔸 d (cokernel.π v)).desc p (zero_of_epi_comp ((O 𝔸 R d).map (Abelian.factorThruImage v))
    (by rwa [← Functor.map_comp_assoc, Abelian.image.fac]))

variable (𝔸 d x κ) [LocallyFiniteOrder G] [Spans 𝔸 x]

theorem exists_hom : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] [Split R] (A : Pencil ι (Val R)) (Y) (f : _ ⟶ Y), lin 𝔸 d x A ≫ f = 0 →
    ∃ (B : _) (u : A.Hom B), B.size ≤ C * (A.size + ‖Y‖) ∧ ∀ F, IsGood d F → Pencil.gain (corank d x F) B u.tgt = F.r f := by
  obtain ⟨C, h⟩ := exists_connective 𝔸 d
  obtain ⟨D, k⟩ := exists_presents 𝔸 d x
  refine ⟨D * (C + 1), fun R _ _ _ A Y f z => ?_⟩
  obtain ⟨Z, e, i, c, l⟩ := h R Y
  obtain ⟨B, u, p, q, w, m⟩ := k R A Z (f ≫ e) c (by simp [reassoc_of% z])
  refine ⟨B, u, ?_, fun F g => by rw [q.gain g, w, F.comp_inj _ (i.inj g)]⟩
  grw [m, l]
  push_cast
  rw [mul_assoc]
  gcongr
  linarith [mul_nonneg C.cast_nonneg (size_nonneg A), FinPart.norm_nonneg Y]

theorem exists_cut : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] [Split R] (A A' : Pencil ι (Val R)) (s : κ → A.Hom A') (Y Y') (y : κ → (Y ⟶ Y'))
    (f : _ ⟶ Y) (f' : _ ⟶ Y'), lin 𝔸 d x A ≫ f = 0 → lin 𝔸 d x A' ≫ f' = 0 → (∀ k, (O 𝔸 R d).map (s k).tgt ≫ f' = f ≫ y k) →
    ∃ e : Pencil.Cut s 1, e.B.size + e.B'.size ≤ C * (A.size + A'.size + ‖Y‖ + ‖Y'‖) ∧ ∀ F, IsGood d F →
      Pencil.gain (corank d x F) e.B (biproduct.desc fun l => (e.u l).tgt) = F.r f ∧
      Pencil.gain (corank d x F) e.B' (biproduct.desc fun l => (e.u' l).tgt) = F.r f' := by
  obtain ⟨C, h⟩ := exists_connective 𝔸 d
  obtain ⟨D, k⟩ := exists_presents 𝔸 d x
  refine ⟨D * (1 + C) * (2 + Fintype.card κ * D), fun R _ _ _ A A' s Y Y' y f f' z z' sq => ?_⟩
  obtain ⟨Z, e, i, c, l⟩ := h R Y
  obtain ⟨Z', e', i', c', l'⟩ := h R Y'
  choose y' ext using fun k => i.extend c' (y k ≫ e')
  obtain ⟨B, u, p, q, w, m⟩ := k R A Z (f ≫ e) c (by simp [reassoc_of% z])
  obtain ⟨S, a, b, g, zero, ha, hb, size⟩ : ∃ (S : _) (a : A'.Hom S) (b : κ → B.Hom S) (g : _), lin 𝔸 d x S ≫ g = 0 ∧
      (O 𝔸 R d).map a.tgt ≫ g = f' ≫ e' ∧ (∀ k, (O 𝔸 R d).map (b k).tgt ≫ g = p ≫ y' k) ∧ S.size = A'.size + Fintype.card κ * B.size := by
    obtain ⟨S, a, g, zero, ha, size⟩ := exists_sum (x := x) (d := d) (Y := Z') (fun o : Option κ => o.elim A' fun _ => B)
      (fun o => o.rec (f' ≫ e') fun k => p ≫ y' k) (by
        rintro (_ | k)
        exacts [((reassoc_of% z') _).trans zero_comp, ((reassoc_of% q.zero) _).trans zero_comp])
    exact ⟨S, a none, fun k => a (some k), g, zero, ha none, fun k => ha (some k), by simpa using size⟩
  let v := biproduct.desc fun k => (s k).tgt ≫ a.tgt - u.tgt ≫ (b k).tgt
  obtain ⟨g, rfl⟩ := exists_desc v (p := g) (by
    simp [v, biproduct.desc_eq, Preadditive.sum_comp, ha, hb, reassoc_of% sq, reassoc_of% w, ext])
  obtain ⟨B', u', p', q', w', m'⟩ := k R (S.quot v) Z' g c' (by rwa [← Category.assoc, lin_comp] at zero)
  let π : S.Hom B' := compHom (B := S.quot v) ⟨𝟙 _, cokernel.π v, by simp⟩ u'
  have one {X Y : 𝔸.Mod R} (F : RankFn (𝔸.Mod R)) (f : X ⟶ Y) : F.r (biproduct.desc fun _ : Fin 1 => f) = F.r f :=
    le_antisymm (by simpa [biproduct.desc_eq] using F.right ..) (by simpa using F.right (biproduct.ι _ 0) (biproduct.desc fun _ : Fin 1 => f))
  refine ⟨⟨B, B', fun k => compHom (b k) π, fun _ => u, fun _ => compHom a π, fun k _ => ?_⟩, ?_, fun F o => ⟨?_, ?_⟩⟩
  · simpa [v, π, sub_eq_zero, -cokernel.condition, -cokernel.condition_assoc] using biproduct.ι _ k ≫= cokernel.condition v =≫ u'.tgt
  · have n : (S.quot v).size ≤ S.size := add_le_add le_rfl (len_le_of_epi (cokernel.π v))
    obtain ⟨M, e, a, b, c, d⟩ : ∃ M, A.size + A'.size + ‖Y‖ + ‖Y'‖ = M ∧ A.size ≤ M ∧ A'.size ≤ M ∧ ‖Y‖ ≤ M ∧ ‖Y'‖ ≤ M := by
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> linarith [size_nonneg A, size_nonneg A', FinPart.norm_nonneg Y, FinPart.norm_nonneg Y']
    dsimp only
    grw [e, m', n, size, m, l, l', a, b, c, d]
    push_cast
    linarith
  · simp only [q.gain_desc o, one, w, F.comp_inj _ (i.inj o)]
  · simp only [q'.gain_desc o, one, π, Functor.map_comp_assoc, w', ha, F.comp_inj _ (i'.inj o)]

end FormsAsCovers.Hall.Angles.Free
