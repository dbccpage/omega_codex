import Gln.GaussianModel.Cohomology.GenericBundles.DiagonalTwists
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.ExactComplex
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.ProjectiveSpaceToLines

noncomputable section

namespace GaussianCohomology.Angles.Sheaf

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Symmetric FormsAsCovers.Hall.Angles.Free FormsAsCovers.Hall.Angles.OnLines MvPolynomial

variable {k R : Type} [Field k] [Ring R] [Algebra k R] {r L : ℕ} (j : R →ₐ[k] R) {κ : Ends r L r →ₙ+* R} {poly : MvPolynomial (Fin (r + 1)) k →ₐ[k] R}

theorem rel_single {A B : Type} [DecidableEq A] [Zero B] {a b : A} {P} (h : ∀ p q, P p q ↔ a = p ∧ b = q) (y : B) : rel P y = .single a b y :=
  Matrix.ext fun _ _ => by simp [rel, Matrix.single_apply, h]

theorem exists_path (coord : ∀ i, poly (.X i) = κ (arrow r L r i)) (t : ℕ) (m : Fin (r + 1) →₀ ℕ) : ∃ o : Ends r L r,
    o.1 = rel (fun a b => a.1 = t ∧ b.1 = t + m.degree) (psi r (monomial m 1)) ∧ κ o = κ (vertex r L r t) * poly (monomial m 1) := by
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective m
  induction s using Multiset.induction with
  | empty => exact ⟨vertex r L r t, rel_congr (fun a b => by simp [Fin.ext_iff]; omega) (by simp [-toSpace_ring]), by simp⟩
  | cons i s ih =>
    obtain ⟨o, e, h⟩ := ih
    rw [← Multiset.singleton_add, add_comm _ s, map_add, Multiset.toFinsupp_singleton, monomial_add_single, monomial_add_single, pow_one, pow_one, map_add, Finsupp.degree_single]
    refine ⟨o * arrow r L r i, ?_, by rw [map_mul, map_mul, h, coord, mul_assoc]⟩
    rw [Subring.coe_mul, e, map_mul]
    exact (rel_mul fun _ _ _ _ _ => by omega).trans (rel_congr (fun a b => ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨⟨b - 1, by omega⟩, by dsimp only; omega⟩⟩)
      (congrArg _ ((lines r).toSpace.ring_x i).symm))

variable [Norm R] [Neumann R] [NeZero r]

local notation "Up" => FinPart.map (up r R)

theorem exists_compatible_twist_maps {A : Type} (a : A → ℤ) (b : A → Fin r → ℤ) (h : ∀ t i, b t i = a t - r + 1) :
    ∃ e : ∀ t, O (lines r) R (b t) ⟶ O (space r) R (a t) ⋙ Up, (∀ t W, IsIso ((e t).app W)) ∧ ∀ s t, ∀ x ∈ spaceDeg r (a s - a t), ∀ W,
      (timesO _ R (psi r x) _ _).app W ≫ (e t).app W = (e s).app W ≫ (Up).map ((timesO _ R x _ _).app W) := by
  obtain ⟨a, rfl⟩ : ∃ c : A → ℤ, (c · + r) = a := ⟨(a · - r), by simp⟩
  obtain rfl : b = fun t => (lines r).toSpace.deg (a t) + 1 := funext₂ (by simpa using h)
  obtain ⟨j, h⟩ := exists_trace r R
  refine ⟨_, fun t => isIso_upMap j h (a t), fun s t x m => times_mateO (Φ := up r R) (traceAt j (a t)) (traceAt j (a s)) _ fun E => ?_⟩
  exact (((j.app E).comm (a t) (a s) x).trans (_ ≫= GrMod.restrict_act _ _ (lines r).toSpace.mem (((lines r).toSpace.coindObj E).twist 1)
    (by rwa [add_sub_add_right_eq_sub] at m))).symm

def lifted (a b : ℤ) : (line R (fun _ : Fin (r + 1) => 1) a ⟶ line R (fun _ => 1) b) →+
    ((Up).obj ((O (space r) R a).obj (unit R)) ⟶ (Up).obj ((O (space r) R b).obj (unit R))) :=
  (Up).mapAddHom.comp (.mk' (fun f => ObjectProperty.homMk (((space r).of R).map f)) fun _ _ => ObjectProperty.hom_ext _ ((space r).of R).map_add)

theorem lifted_pure (a b : ℤ) (c : R) (x) : lifted a b ((Fr _ a).map (ModuleCat.ofHom (.toSpanSingleton R R c)) ≫ (timesFr _ x b a).app _) =
    (Up).map ((O (space r) R a).map (scalar c)) ≫ (Up).map ((timesO _ R x b a).app _) := by
  rw [← Functor.map_comp]; exact (Up).congr_map (ObjectProperty.hom_ext _ (((space r).of R).map_comp ..))

variable (R r L) in
theorem exists_retracts : ∃ ρ : ∀ t : Fin (L + 1), Retract ((Up).obj ((O (space r) R (-1 - t.1)).obj (unit R))) ((small r L R).G.obj (unit R)),
    (∀ t, (small r L R).words.act (.of (.inr (vertex r L r t.1))) = (ρ t).r ≫ (ρ t).i) ∧
    ∀ (a b : Fin (L + 1)) (o : Ends r L r) (c : R), ∀ x ∈ spaceDeg r (-1 - a.1 - (-1 - b.1)), o.1 = .single a b (psi r x) →
      (small r L R).words.act (.of (.inl c) * .of (.inr o)) = (ρ a).r ≫
        lifted (-1 - a.1) (-1 - b.1) ((Fr _ _).map (ModuleCat.ofHom (.toSpanSingleton R R c)) ≫ (timesFr _ x _ _).app _) ≫ (ρ b).i := by
  obtain ⟨e, _, h⟩ := exists_compatible_twist_maps (R := R) (fun t : Fin (L + 1) => -1 - t.1) (-level r L r ·) fun _ _ => by simp [level]; ring
  have act {o : Ends r L r} {a b y} (h : o.1 = .single a b y) : (small r L R).words.act (.of (.inr o)) = _ :=
    (Operates.free_of ..).trans ((congrArg ((bundles (lines r) R).mat (level r L r) · (unit R)) h).trans (Twists.mat_single ..))
  have coeff (c : R) : (small r L R).words.act (.of (.inl c)) = biproduct.map fun t => (O (lines r) R (-level r L r t)).map (scalar c) := Operates.free_of ..
  have one (a) : (timesO (lines r) R 1 (-a) (-a)).app (unit R) = 𝟙 _ := (bundles (lines r) R).one a _
  refine ⟨fun t => ⟨inv ((e t).app _) ≫ biproduct.ι (fun t => (O (lines r) R (-level r L r t)).obj (unit R)) t, biproduct.π _ t ≫ (e t).app _, ?_⟩,
    fun t => ?_, fun a b o c x m p => ?_⟩
  · simp only [Category.assoc, biproduct.ι_π_self_assoc, IsIso.inv_hom_id]
  · refine (act (o := vertex r L r t) (a := t) (b := t) (rel_single (by omega) 1)).trans ?_
    simp only [AddMonoidHom.mk'_apply, one, Category.assoc, IsIso.hom_inv_id_assoc, Category.id_comp]
  · refine ((Operates.mul ..).trans (congrArg₂ (· ≫ ·) (coeff c) (act p))).trans ?_
    simp only [↓lifted_pure, AddMonoidHom.mk'_apply, (IsIso.eq_comp_inv _).2 (h a b x m (unit R)), Category.assoc, biproduct.map_π_assoc,
      NatTrans.naturality_assoc, Functor.comp_map]

theorem exists_words (coord : ∀ i, poly (.X i) = κ (arrow r L r i)) :
    ∃ ρ : ∀ t : Fin (L + 1), Retract ((Up).obj ((O (space r) R (-1 - t.1)).obj (unit R))) ((small r L R).G.obj (unit R)),
      (∀ t, (small r L R).words.act (.of (.inr (vertex r L r t.1))) = (ρ t).r ≫ (ρ t).i) ∧
      ∀ (a b : Fin (L + 1)) y, IsWeightedHomogeneous (fun _ => (1 : ℤ)) y (b.1 - a.1) → ∃ w f,
        (small r L R).words.act w = (ρ a).r ≫ lifted (-1 - a.1) (-1 - b.1) f ≫ (ρ b).i ∧ Multiplies y f ∧
        FreeRing.lift (Sum.elim j κ) w = κ (vertex r L r a) * poly y := by
  obtain ⟨ρ, v, h⟩ := exists_retracts R r L
  refine ⟨ρ, v, fun a b y m => ?_⟩
  induction m using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, 0, by rw [AddMonoidHom.map_zero, AddMonoidHom.map_zero, Limits.zero_comp, Limits.comp_zero], .zero, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨v, f, t, p, s⟩ := p
    obtain ⟨w, g, t', q, s'⟩ := q
    refine ⟨v + w, f + g, ?_, p.add q, by rw [map_add, map_add, s, s', mul_add]⟩
    rw [AddMonoidHom.map_add, AddMonoidHom.map_add, t, t', Preadditive.add_comp, Preadditive.comp_add]
  | monomial m c l =>
    obtain ⟨o, p, q⟩ := exists_path coord a m
    have n : (m.degree : ℤ) = b.1 - a.1 := .trans (by simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply]) l
    replace l : Finsupp.weight (fun _ => (1 : ℤ)) m = -1 - a.1 - (-1 - b.1) := by omega
    refine ⟨_, _, h a b o (algebraMap k R c) _ (isWeightedHomogeneous_monomial _ m 1 l) (p.trans (rel_single (by omega) _)), .monomial l c, ?_⟩
    rw [show monomial m c = c • monomial m (1 : k) by simp [smul_monomial], map_smul, mul_smul_comm, Algebra.smul_def]; simp [q]

end GaussianCohomology.Angles.Sheaf
