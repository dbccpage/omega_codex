import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.CoordinateRelation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GenericFibreTheory.Rational FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.Ranks (nef_sub)
open Lift (numbers)
attribute [local instance] Abelian.hasFiniteBiproducts

theorem exists_ops {G C : Type*} [Category C] [Abelian C] {c} (h : Lift.IsSylvester c) {X Y : Ops G C} (y : Y ⟶ X) {U} (π : X.obj ⟶ U) [Epi π] (z : y.f ≫ π = 0)
    (u : ∀ {V} (k : _ ⟶ V), y.f ≫ k = 0 → ∃ l, π ≫ l = k) : ∃ e : G → _, (∀ s, X.e s ≫ π = π ≫ e s) ∧ c (cokernel y) = c ⟨U, e⟩ := by
  choose e comm using fun s => u (X.e s ≫ π) (by rw [← y.comm_assoc, z, comp_zero])
  obtain ⟨l, fac⟩ := u (cokernel.π y).f (congrArg (·.f) (cokernel.condition y))
  let p : X ⟶ ⟨U, e⟩ := ⟨π, (comm · |>.symm)⟩
  let q : (⟨U, e⟩ : Ops G C) ⟶ cokernel y := ⟨l, fun s => (cancel_epi π).1 (by rw [reassoc_of% comm, fac, reassoc_of% fac, Ops.Hom.comm])⟩
  have : Epi p := (Ops.forget G C).epi_of_epi_map ‹_›
  exact ⟨e, p.comm, (h.mono q (epi_of_epi_fac (f := p) (h := cokernel.π y) (by ext; exact fac))).antisymm (h.mono _ (epi_of_epi_fac (cokernel.π_desc y p (by ext; exact z))))⟩

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R] {A : Language.Rich 𝔸} (D : Lift.Support A) (L : ℕ) (e : ℝ) (M : GrMod 𝒜 (Spaces R)) (Q : 𝔸.Mod R)

structure Rounded : Prop where
  has : D.Has Q
  span : ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q), (∀ c ∈ A.nef, L • D.h - c ∈ A.nef → IsIso (u.app c)) ∧ ∀ j ∈ Icc 1 L, isoError (v.app (j • D.h)) + irreg Q (j • D.h) ≤ e

variable {D L e M Q} in
theorem Rounded.parts [Algebra ℚ R] (h : Rounded D (L + 1) e M Q) : Nonempty (Partial D.h D.charts L e M (coh 0 Q)) ∧ ∀ j ∈ Icc 1 L, irreg Q (j • D.h) ≤ e := by
  obtain ⟨Z, u, v, iso, near⟩ := h.span
  replace near j m := near j (Icc_subset_Icc_right L.le_succ m)
  have nef := D.ample.nef
  refine ⟨⟨.ofSpan u v ?_ fun j m => by linarith [near j m, Robustness.Ranks.side_nonneg.trans (Robustness.Ranks.neg_le_irreg (X := Q) (a := j • D.h))]⟩,
    fun j m => by linarith [near j m, (isoError_parts (le_refl (isoError (v.app (j • D.h))))).2.2]⟩
  rintro _ (m | @⟨n, c, m, k⟩)
  · exact iso _ (nsmul_mem nef _) (nef_sub nef (by grind))
  have dom := ((D.small _ (.inl ⟨c, k, rfl⟩)).of_le nef (inv_le_one_of_one_le₀ (le_trans (by norm_num) (Lift.le_huge (n := 0))))).congr (one_smul ..) rfl
  refine iso _ ?_ ?_
  · convert add_mem (nef_sub nef (mem_Icc.1 m).1) dom.1 using 1; module
  convert add_mem (nef_sub nef (mem_Icc.1 m).2) dom.2 using 1; module

end

def HasLifts (d' L : ℕ) [NeZero d'] (C : ℝ) : Prop := ∀ {P P' ι V K Φ N A A' : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] [OpField K]
  [OpField Φ] [Grand.Variety.Consts K Φ] {𝒱 𝒲 : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup A] [Module 𝒱.R A] [AddCommGroup A'] [Module 𝒱.R A'] {d n}
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {k : f.lines.Fits H H'} {Λ : Degrees K Φ} {deg : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (p : Lift.Worlds.Part (X'.self.all.rich H')) {ρ : Ray n deg (k.mid p.D.h) F} {φ} {W : Words.Pair N 𝒱} {T ξ ω e η E Q}
  {g : Bool → Module.End 𝒱.R N} {M : Sheet A X H 𝒱} {M' : Sheet A' X H 𝒱} {κ : NNReal} (w : IsWord F φ W) (J : Spaces 𝒱.R ⥤ Spaces 𝒲.R) [J.Additive]
  (y : Bool → (Ops.mk (spaceOf W) ω ⟶ ⟨spaceOf W, ω⟩)), L ≤ n → p.D.charts.Finite → Ray.Acts f F φ W p.D.charts ξ → (pencilOf T ρ φ W ξ).e = ω →
  (∀ b, Sends W W (g b) ∧ (y b).f = onPairs W W (g b)) → Codes ρ φ W p.D.charts ξ L e (W.hi.map (g false)) (W.hi.map (g true) ⊔ W.hi.map (g false)) M' →
  0 < κ → κ * η ≤ e.1 → (∀ ⦃x y⦄ (s : x ⟶ y), M'.rank s = κ * M.rank s) → (∀ {U V} (s : U ⟶ V), rank (J.map s) = rank s) →
  Rounded p.D (L + 1) e ((ρ.mod w).free k T) E → Rounded p.D (L + 1) η ((M.mod.free k T).map J) Q →
    |p.family.limit.c 𝒱 (cokernel (y false)) - p.family.limit.c 𝒱 (cokernel (biproduct.desc y)) - κ * p.expectedLength Q| ≤ C * e

set_option maxHeartbeats 800000 in
theorem exists_lifts (d' : ℕ) [NeZero d'] : ∃ L > (numbers d').N + d', ∃ C ≥ 0, HasLifts d' L C := by
  obtain ⟨L, far, C, C0, main⟩ := exists_exact d'
  refine ⟨L, far, C, C0, ?_⟩
  intro P P' ι V K Φ N A A' _ _ _ _ _ _ _ _ _ 𝒱 𝒲 _ _ _ _ _ _ d n X X' f H H' k Λ deg F p ρ φ W T ξ ω e η E Q g M M' κ w J _ y le fin acts same each codes pos small ranks keeps a b
  subst same
  have mem : d' + 1 ∈ Icc 1 L ∧ (numbers d').b ∈ Icc 1 L := by have := (p.D.window 𝒱.R).order; clear * - this far; grind
  obtain ⟨c⟩ := codes.encodes w le mem
  set I := W.hi.map (g false); set I' := W.hi.map (g true) ⊔ I
  have s : Sends W (divide W I) .id := sends_id le_rfl le_sup_right
  obtain ⟨z, first⟩ := exact_pairs (K := divide W I) (each false).1 le_rfl rfl
  obtain ⟨z', second⟩ := exact_pairs (K := divide W I') ((each true).1.comp s) le_rfl (sup_assoc ..).symm
  have e₁ := epi_pairs (P := W) (P' := divide W I) rfl le_sup_right
  have e₂ := epi_pairs (P := divide W I) (P' := divide W I') rfl (sup_le_sup_right le_sup_right _)
  have both {U} (t : spaceOf W ⟶ U) : (biproduct.desc y).f ≫ t = 0 ↔ ∀ b, onPairs W W (g b) ≫ t = 0 := by
    simp only [← (each _).2]
    refine ⟨fun h b => by rw [← biproduct.ι_desc y b]; exact (Category.assoc ..).trans ((_ ≫= h).trans comp_zero), fun h => ?_⟩
    rw [biproduct.desc_eq]
    simp [h]
  obtain ⟨u, x, left⟩ := exists_ops (p.family.limit.2 𝒱) (y false) (onPairs W (divide W I) .id) (((each _).2 =≫ _).trans z) fun t h => first.desc' t (((each _).2 =≫ t).symm.trans h)
  obtain ⟨v, x', right⟩ := exists_ops (p.family.limit.2 𝒱) (biproduct.desc y) (onPairs W (divide W I) .id ≫ onPairs _ (divide W I') .id)
    ((both _).2 (Bool.rec (((reassoc_of% z) _).trans zero_comp) (((each _).1.comp_eq_assoc s _).trans z'))) fun t h => by
      obtain ⟨t, rfl⟩ := first.desc' t ((both t).1 h _)
      obtain ⟨t, rfl⟩ := second.desc' t (((each _).1.comp_eq_assoc s _).symm.trans ((both _).1 h _))
      exact ⟨t, Category.assoc ..⟩
  rw [left, right]
  exact main p (c.presents (T := T) (Q := ⟨_, u⟩) (Q' := ⟨_, v⟩) (π := ⟨_, x⟩)
    (π' := ⟨onPairs _ _ .id, fun s => (cancel_epi (onPairs W (divide W I) .id)).1 (((reassoc_of% x s) _).symm.trans ((x' s).trans (Category.assoc ..)))⟩) w acts le mem).some
    e₁ e₂ pos small a.parts.1.some b.parts.1.some (Sheet.eventually_partial k T ranks J keeps _ _ fin) a.has b.has fun j m => ⟨a.parts.2 j m, b.parts.2 j m⟩

end FormsAsCovers.Summit.Far.Subquotient₃
