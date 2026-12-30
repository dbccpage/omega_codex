import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.Main
import Gln.GaussianModel.Ramanujan.Stability.Heart
import Gln.GaussianModel.Ramanujan.Stability.Mass
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits RamanujanBound Real Slicing

noncomputable section

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {C C' : Type*} [Category C] [Abelian C] [SemiLength C] [Category C'] [Abelian C'] [SemiLength C'] {a α δ : ℝ} {X Y Z V : D}

theorem Glue.exists_cover {σ : Slicing D} (x : σ.below (a + π) X) (y : σ.below a Y) (k : X ⟶ Y) :
    ∃ (W : D) (e : W ⟶ X), σ.below (a + π) W ∧ e ≫ k = 0 ∧ ∀ {S} (u : X ⟶ S), σ.above a S → e ≫ u = 0 → u = 0 := by
  obtain ⟨W, e, t⟩ := IsTri.cocone k
  exact ⟨W, e, t.isExt.below₁ x y, t.zero, fun u s z => by obtain ⟨v, rfl⟩ := t.desc u z; rw [y.perp s le_rfl v, comp_zero]⟩

theorem len_of_isTri (F : D ⥤ C) [F.IsHomological] {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) : len (F.obj Y) = rank (F.map f) + rank (F.map g) :=
  len_of_exact (F.map_distinguished_exact _ t.choose_spec)

theorem Gluing.IsGeneric.of_homological {K : Type*} [Ring K] [Linear K C] [Linear K C'] {F : D ⥤ C} {F' : D ⥤ C'} [F.IsHomological] [F'.Additive]
    {g : Gluing K F F'} (h : g.IsGeneric) {c : ℝ} (l : ∀ {T} (t : T ⟶ V), c + rank (F.map t) ≤ len (F.obj V) + rank (F'.map t)) : c ≤ rank (g.app V) := by
  refine (h.of_weakKernels (fun b => ?_) (𝟙 _) (𝟙 (F'.obj V)) fun t => ?_).trans (by simp)
  · obtain ⟨M, i, t⟩ := IsTri.cocone b
    exact ⟨M, i, t.zero, F.map_distinguished_exact _ t.choose_spec⟩
  · rw [Category.id_comp, Category.comp_id, rank_of_epi, len_cokernel]; linarith [l t]

variable [IsTriangulated D]

@[reducible] def cohomology (σ : Slicing D) (a : ℝ) : D ⥤ σ.Heart a where
  obj E := ⟨σ.slice a (a + π) E, σ.between_slice ..⟩
  map f := ObjectProperty.homMk (σ.sliceMap a (a + π) f)

instance (σ : Slicing D) : (cohomology σ a).Additive where

instance (σ : Slicing D) {K : Type*} [Ring K] [Linear K D] : (cohomology σ a).Linear K := ⟨fun f k => ObjectProperty.hom_ext _ <| by
  have : σ.loMap (a + π) (k • f) = k • σ.loMap (a + π) f := (σ.below_lo ..).hom_ext (by simp)
  change σ.hiMap a _ = k • σ.hiMap a _
  exact (σ.above_hi ..).hom_ext (by simp [this])⟩

instance (σ : Slicing D) : (cohomology σ a).IsHomological where
  exact T m := (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A x z => by
    replace z : x.hom ≫ σ.hiMap a (σ.loMap (a + π) T.mor₂) = 0 := congrArg (·.hom) z
    obtain ⟨d, t⟩ := (σ.isTri a (σ.lo (a + π) T.obj₂)).rot
    obtain ⟨W, e, low, zero, onto⟩ := Glue.exists_cover A.2.below ((σ.below_lo a _).shift 1) (x.hom ≫ d)
    obtain ⟨y, hy⟩ := t.lift (e ≫ x.hom) (by simpa using zero)
    obtain ⟨k, hk⟩ := (σ.isTri a _).lift (y ≫ σ.loMap (a + π) T.mor₂) (by rw [Category.assoc, ← π_hiMap, reassoc_of% hy, z, comp_zero])
    obtain ⟨W', e', low', zero', onto'⟩ := Glue.exists_cover low (σ.below_lo ..) k
    obtain ⟨u, hu⟩ := (isTri_of_mem m).lift (e' ≫ y ≫ σ.loι _ _) (by
      rw [Category.assoc, Category.assoc, ← loMap_ι, ← reassoc_of% hk, reassoc_of% zero', zero_comp])
    have hu : low'.lift u ≫ σ.loMap _ T.mor₁ = e' ≫ y := low'.hom_ext (by simpa using hu)
    refine ⟨⟨σ.hi a W', low'.between_hi a⟩, ObjectProperty.homMk (A.2.above.desc (e' ≫ e)), Preadditive.epi_of_cancel_zero _ fun {S} s h => ?_,
      ObjectProperty.homMk (σ.hiMap a (low'.lift u)), ObjectProperty.hom_ext _ ((σ.above_hi ..).hom_ext ?_)⟩
    · exact ObjectProperty.hom_ext _ (onto _ S.2.above (onto' _ S.2.above (by simpa using σ.hiπ a W' ≫= congrArg (·.hom) h)))
    · simpa [reassoc_of% hu] using! e' ≫= hy.symm

variable (σ σ' : Stability D)

instance instSemiLengthHeart : SemiLength (σ.Heart a) where
  len X := σ.rk (a + π / 2) X.obj
  len_nonneg _ := σ.rk_nonneg ..
  len_add S h := σ.rk_add (Heart.shortExact_iff.1 h).isExt (.inr (σ.rk_of_below S.X₁.2.below)) (.inl (σ.rk_of_above S.X₃.2.above))

theorem len_cohomology (E : D) : len ((cohomology σ.toSlicing a).obj E) = σ.rk (a + π / 2) E := (σ.rk_hi (a := a) _).trans (σ.rk_lo (a := a + π) E)

theorem exists_factor (a : ℝ) (f : X ⟶ Y) : ∃ (I : D) (p : X ⟶ I) (i : I ⟶ Y), p ≫ i = f ∧ rank ((cohomology σ.toSlicing a).map f) = σ.rk (a + π / 2) I ∧
    (∀ α ≥ a, σ.below α X → σ.below α I) ∧ ∀ α ≤ a + π, σ.above α Y → σ.above α I := by
  obtain ⟨Z, g, t⟩ := IsTri.cone f
  obtain ⟨I, i, s⟩ := IsTri.cocone (g ≫ σ.hiπ a Z)
  obtain ⟨p, q, r, rfl, -⟩ := t.octahedral_cocone (σ.isTri a Z) s
  refine ⟨I, p, i, rfl, ?_, fun α l b => r.isExt.below₂ b (σ.below_lo a Z).mono, fun α l b => s.isExt.above₁ b (σ.above_hi a Z)⟩
  obtain ⟨e, s⟩ := s.inv
  have x := rank_le_tgt ((cohomology σ.toSlicing a).map q); have y := rank_le_src ((cohomology σ.toSlicing a).map e)
  rw [len_cohomology, σ.rk_of_below (θ := a + π / 2) (σ.below_lo a Z)] at x
  rw [len_cohomology, σ.rk_of_above (θ := a + π / 2) ((σ.above_hi a Z).shift (θ := a + π) (-1))] at y
  rw [← len_cohomology, Functor.map_comp]
  have := rank_sylvester ((cohomology σ.toSlicing a).map p) ((cohomology σ.toSlicing a).map i)
  exact (rank_comp_le_mid ..).antisymm (by linarith [len_of_isTri (cohomology σ.toSlicing a) r, len_of_isTri (cohomology σ.toSlicing a) s])

variable {σ σ'} {F : D ⥤ C}

theorem rank_le_of_below (l : a ≤ α) (h : ∀ I, σ.below α I → len (F.obj I) ≤ σ.rk (a + π / 2) I) (b : σ.below α X) (f : X ⟶ Y) :
    rank (F.map f) ≤ rank ((cohomology σ.toSlicing a).map f) := by
  obtain ⟨I, p, i, rfl, e, k, -⟩ := exists_factor σ a f
  rw [e, F.map_comp]; exact (rank_comp_le_mid ..).trans (h I (k α l b))

theorem rank_le_of_above (l : α ≤ a + π) (h : ∀ I, σ.above α I → len (F.obj I) ≤ σ.rk (a + π / 2) I) (b : σ.above α Y) (f : X ⟶ Y) :
    rank (F.map f) ≤ rank ((cohomology σ.toSlicing a).map f) := by
  obtain ⟨I, p, i, rfl, e, -, k⟩ := exists_factor σ a f
  rw [e, F.map_comp]; exact (rank_comp_le_mid ..).trans (h I (k α l b))

namespace Gluing.IsGeneric

variable {K : Type*} [Ring K] [Linear K C] [Linear K D] [F.IsHomological]

theorem mono_of_above {g : Gluing K F (cohomology σ.toSlicing a)} (gen : g.IsGeneric) (l : α ≤ a + π)
    (h : ∀ I, σ.above α I → len (F.obj I) ≤ σ.rk (a + π / 2) I) (b : σ.above α V) : Mono (g.app V) :=
  (mono_iff_rank _).2 ((rank_le_src _).antisymm (gen.of_homological fun t => by rw [len_obj g.J.toFunctor]; linarith [rank_le_of_above l h b t]))

theorem epi_of_below {g : Gluing K (cohomology σ.toSlicing a) F} (gen : g.IsGeneric) (l : a ≤ α)
    (h : ∀ I, σ.below α I → len (F.obj I) ≤ σ.rk (a + π / 2) I) (b : σ.below α V) : Epi (g.app V) :=
  (epi_iff_rank _).2 ((rank_le_tgt _).antisymm (gen.of_homological fun t => by
    obtain ⟨_, f, s⟩ := IsTri.cone t
    rw [len_obj g.J'.toFunctor]; linarith [rank_le_of_below l h b f, len_of_isTri F s, len_of_isTri (cohomology σ.toSlicing a) s]))

end Gluing.IsGeneric

theorem rank_eq_cohomology [F.IsHomological] (h : ∀ E, len (F.obj E) = σ.rk (a + π / 2) E) (f : X ⟶ Y) :
    rank (F.map f) = rank ((cohomology σ.toSlicing a).map f) := by
  have le {X Y} (f : X ⟶ Y) := have ⟨α, b⟩ := σ.exists_below X; rank_le_of_below (le_max_left a α) (fun I _ => (h I).le) (b.mono (le_max_right ..)) f
  obtain ⟨_, g, t⟩ := IsTri.cone f
  linarith [le f, le g, len_of_isTri F t, len_of_isTri (cohomology σ.toSlicing a) t, h Y, len_cohomology σ (a := a) Y]

variable {θ φ η : ℝ}

theorem Glue.proj_le_rk (h : σ.Between (φ - 3 * π / 2) (φ + 3 * π / 2) X) : σ.proj φ X ≤ σ.rk φ X := by
  have x := σ.proj_nonneg (θ := φ + π) (h.below.between_hi (φ + π / 2)).mono
  have y := σ.proj_nonneg (θ := φ - π) (h.above.between_lo (φ - π / 2)).mono
  rw [σ.proj_add_pi] at x; rw [σ.proj_sub_pi] at y
  linarith [σ.rk_eq_sub φ X, σ.proj_additive φ (σ.isExt (φ + π / 2) X)]

theorem proj_le_of_test {c ψ w : ℝ} (pos : 0 ≤ δ) (l : w ≤ π) (x : c * cos φ = cos θ + δ * cos ψ) (y : c * sin φ = sin θ + δ * sin ψ)
    (h : σ'.proj θ X ≤ σ.proj θ X + δ * (σ.mass X * cos w)) (b : σ.Between (ψ - w) (ψ + w) X) : σ'.proj θ X ≤ c * σ.proj φ X := by
  grw [h, σ.mass_mul_cos_le b l]
  exact le_of_eq (by unfold Stability.proj; linear_combination -(σ.Z X).re * x - (σ.Z X).im * y)

theorem rk_le_of_below (near : σ.Turns σ'.toSlicing id η) (pos : 0 ≤ η) (small : |φ - θ| + η ≤ π) (l : α + η ≤ θ + π / 2) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ Q, σ.Between (θ - π / 2 - η) (α + 2 * η) Q → σ'.proj θ Q ≤ c * σ.proj φ Q) (b : σ.below α X) : σ'.rk θ X ≤ c * σ.rk φ X := by
  have := le_abs_self (φ - θ); have := neg_abs_le (φ - θ)
  have down {s E} (b : σ'.below s E) : σ.below (s + η) E := below_imp_iff.2 (fun _ u => (near.above u).mono) E b
  have up {s E} (b : σ'.above s E) : σ.above (s - η) E := below_imp_iff.1 (fun _ u => (near.below u).mono) E b
  have q' : σ'.Between _ _ (σ'.hi _ X) := (near.below b).between_hi (θ - π / 2)
  have q : σ.Between (θ - π / 2 - η) (α + 2 * η) _ := ⟨up q'.above, (down q'.below).mono⟩
  rw [← σ'.rk_hi (θ := θ) (a := θ - π / 2) X, σ'.rk_eq_proj (θ := θ) q'.mono]
  refine (h _ q).trans (mul_le_mul_of_nonneg_left ((Glue.proj_le_rk q.mono).trans ?_) c0)
  simpa [σ.rk_of_below (θ := φ + π) (down (σ'.below_lo (θ - π / 2) X))] using σ.rk_le₃ (σ'.isExt (θ - π / 2) X) φ

theorem rk_le_of_above (near : σ.Turns σ'.toSlicing id η) (pos : 0 ≤ η) (small : |φ - θ| + η ≤ π) (l : θ - π / 2 ≤ α - η) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ Q, σ.Between (α - 2 * η) (θ + π / 2 + η) Q → σ'.proj θ Q ≤ c * σ.proj φ Q) (b : σ.above α X) : σ'.rk θ X ≤ c * σ.rk φ X := by
  have := le_abs_self (φ - θ); have := neg_abs_le (φ - θ)
  have down {s E} (b : σ'.below s E) : σ.below (s + η) E := below_imp_iff.2 (fun _ u => (near.above u).mono) E b
  have up {s E} (b : σ'.above s E) : σ.above (s - η) E := below_imp_iff.1 (fun _ u => (near.below u).mono) E b
  have q' : σ'.Between _ _ (σ'.lo _ X) := (near.above b).between_lo (θ + π / 2)
  have q : σ.Between (α - 2 * η) (θ + π / 2 + η) _ := ⟨(up q'.above).mono, down q'.below⟩
  rw [← σ'.rk_lo (θ := θ) (a := θ + π / 2) X, σ'.rk_eq_proj (θ := θ) q'.mono]
  refine (h _ q).trans (mul_le_mul_of_nonneg_left ((Glue.proj_le_rk q.mono).trans ?_) c0)
  simpa [σ.rk_of_above (θ := φ - π) (up (σ'.above_hi (θ + π / 2) X))] using σ.rk_le₁ (σ'.isExt (θ + π / 2) X) φ

end

end FormsAsCovers.Hall
