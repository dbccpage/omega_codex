import Gln.GaussianModel.Cohomology.GenericBundles.DiagonalTwists
import Gln.GaussianModel.Cohomology.GenericBundles.ExplicitRanks
import Gln.GaussianModel.Cohomology.GenericBundles.TwistedSum
import Gln.GaussianModel.Cohomology.GenericBundles.Twisting
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.ProjectiveSpaceToLines

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Hall.Angles.Free Real GaussianFoundations GaussianFoundations.Laurent

theorem exists_spanning {V G A : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] (ω : V → G) [GradedRing (Deg ω)] [Height ω] [Fintype A]
    [DecidableEq A] (deg : A → G) : ∃ (n : ℕ) (b : Fin n → Ord ω deg), Submodule.span ℤ (.range b) = ⊤ := by
  have fin (g) : Module.Finite ℤ (Deg ω g) := by
    have : Finite {m : V →₀ ℕ // Finsupp.weight ω m = g} := .of_injective (β := FormsAsCovers.Hall.Angles.Free.Mon ω 0 g)
      (fun m => ⟨expo m, Signs.has_poly.2 ⟨m, rfl, by rw [← weight_exponent, m.2, add_zero]⟩⟩) fun _ _ e => by ext s; simpa using congr($(e).1 s)
    refine Module.Finite.iff_fg.2 ((Submodule.fg_span (Set.finite_range fun m : {m : V →₀ ℕ // Finsupp.weight ω m = g} => MvPolynomial.monomial m.1 (1 : ℤ))).of_le fun y h => ?_)
    induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | monomial m c e =>
      rw [← mul_one c, ← smul_eq_mul, ← MvPolynomial.smul_monomial]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨m, e⟩, rfl⟩)
  have : Module.Finite ℤ (Ord ω deg) := .of_injective (N := ∀ a b, Deg ω (deg b - deg a))
    (AddMonoidHom.mk' (fun (m : Ord ω deg) a b => (⟨m.1 a b, m.2 a b⟩ : Deg ω (deg b - deg a))) fun _ _ => rfl).toIntLinearMap
    fun _ _ e => Subtype.ext (Matrix.ext fun a b => congr(($e a b).1))
  exact Module.Finite.exists_fin

variable (r L : ℕ) (R : Type) [OpField R]

abbrev big := frame (double (level r L (-1)) (level r L r)) (lines r) R

abbrev BigEnds := Ord (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (double (level r L (-1)) (level r L r))

def angle : Fin 3 → ℝ := ![0, π / 3, -(π / 3)]

def emb : Word R (Ends r L r) →+* Word R (BigEnds r L) := FreeRing.map (Sum.map id Ord.inr)

theorem exists_big : ∃ i : (big r L R).G.obj (unit R) ≅ ((twists (lines r) R).sum (level r L (-1))).obj ((small r L R).G.obj (unit R)),
    (∀ w, (big r L R).words.act (emb r L R w) ≫ i.hom = i.hom ≫ ((twists (lines r) R).sum _).map ((small r L R).words.act w)) ∧
      ∀ o : Ends r L (-1), (big r L R).words.act (.of (.inr (Ord.inl o))) ≫ i.hom = i.hom ≫ (twists (lines r) R).mat _ o _ := by
  obtain ⟨e, h⟩ := exists_adds (lines r) (unit R)
  obtain ⟨i, a, b, c⟩ := h.exists_iso (level r L (-1)) (level r L r)
  refine ⟨i, Operates.intertwine _ _ _ _ _ ?_, fun o => (Operates.free_of .. =≫ _).trans (b o)⟩
  rintro (x | o) <;> rw [emb, FreeRing.map_of, Frame.words, Frame.words, Operates.free_of, Operates.free_of]
  exacts [a (scalar x), c o]

variable {r L R}

theorem vertex_eq (o) (a : Fin (L + 1)) : (vertex r L o a).1 = .single a a 1 := by
  ext1 b c; simp only [vertex, rel, Matrix.of_apply, Matrix.single_apply]; grind

theorem level_le (o) (a) : level r L o 0 ≤ level r L o a := fun _ => by simp [level]

theorem level_one [NeZero L] (o) : level r L o 1 = level r L o 0 + 1 := by
  ext; simp [level, Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos L)), add_comm (1 : ℤ)]

theorem angle_mem (t) : -(π / 3) ≤ angle t ∧ angle t ≤ π / 3 := by fin_cases t <;> constructor <;> simp [angle] <;> angles

variable (R) in
theorem generic_angle [NeZero r] {s : Scale r} (start : s.b₀ = 0) (t) : Generic ((s.lines R).rankFn (angle t)) := by
  have := FormsAsCovers.Hall.Angles.OnLines.point_right s (by simp [start]); have := pi_gt_three
  have := angle_mem t
  exact generic_stab R (by linarith) (by linarith)

variable (L R) in
structure Model (s : Scale r) where
  c : ℝ
  S : Set Site
  j : R →+* R
  κ : BigEnds r L →ₙ+* R
  x : Fin 3 → R
  pos : 0 < c
  countable : S.Countable
  range : j.range = lying R Sᶜ
  center : ∀ a ∈ Subring.center R, j a = a
  lies_κ (o : BigEnds r L) : Lies S (κ o)
  lies_x (t : Fin 3) : Lies S (x t)
  orthogonal : OrthogonalIdempotents x
  sum : κ 1 = ∑ t, x t
  realises (t : Fin 3) : Realises (big r L R).words ((s.lines R).rankFn (angle t)) c (FreeRing.lift (Sum.elim j κ)) (x t)

variable (L R) in
theorem nonempty_model [NeZero r] [NeZero L] [IsHard (Laurent.lin R)] {s : Scale r} (start : s.b₀ = 0) : Nonempty (Model L R s) := by
  obtain ⟨_, b, span⟩ := exists_spanning (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (double (level r L (-1)) (level r L r))
  obtain ⟨c, S, j, κ, x, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exists_realises (big r L R) span fun t =>
    (generic_angle R start t).explicit (a := (0, 0)) (a' := (0, 1)) (fun _ => by have := NeZero.pos r; simp [level]; omega)
      (fun a => add_le_add (level_le _ a.1) (level_le _ a.2)) (by simp only [double, level_one, lines_h]; abel) span
  exact ⟨c, S, j, κ, x, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

namespace Model

variable {s : Scale r} (K : Model L R s)

def arrows : Ends r L r →ₙ+* R := K.κ.comp Ord.inr.toNonUnitalRingHom

abbrev φ : Word R (Ends r L r) →+* R := FreeRing.lift (Sum.elim K.j K.arrows)

theorem comp_emb : (FreeRing.lift (Sum.elim K.j K.κ)).comp (emb r L R) = K.φ := by ext (x | o) <;> simp [emb]; rfl

theorem commute_x (o t) : Commute (K.κ o) (K.x t) := by simpa using (K.realises t).commute (.of (.inr o))

def on (t : Fin 3) : BigEnds r L →ₙ+* R where
  toFun o := K.κ o * K.x t
  map_mul' a b := by rw [(K.commute_x b t).symm.mul_mul_mul_comm, K.orthogonal.idem, map_mul K.κ]
  map_zero' := by rw [map_zero K.κ, zero_mul]
  map_add' a b := by rw [map_add K.κ, add_mul]

def homs (t : Fin 3) : Ends r L (-1) →ₙ+* R := (K.on t).comp Ord.inl.toNonUnitalRingHom

theorem homs_apply (t o) : K.homs t o = K.κ (Ord.inl o) * K.x t := rfl

theorem commute_inl (w o) : Commute (K.φ w) (K.κ (Ord.inl o)) := by
  induction w using FreeRing.induction_on with
  | neg_one => simp
  | add _ _ a b => rw [map_add]; exact a.add_left b
  | mul _ _ a b => rw [map_mul]; exact a.mul_left b
  | of x =>
    rw [FreeRing.lift_of]
    obtain x | n := x
    · exact (Apart.commute ⟨_, K.lies_κ _, K.range.le ⟨x, rfl⟩⟩).symm
    · exact Commute.map (show Ord.tensor 1 n * Ord.tensor o 1 = Ord.tensor o 1 * Ord.tensor 1 n by simp [Ord.tensor_mul]) K.κ

theorem commute_homs (t o w) : Commute (K.φ w) (K.homs t o) := (K.commute_inl w o).mul_right (K.comp_emb ▸ (K.realises t).commute (emb r L R w))

theorem twist (t) (a : Fin (L + 1)) {F : FormsAsCovers.Hall.Angles.RankFn ((lines r).Mod R)}
    (same : ∀ {X Y} (g : X ⟶ Y), F.r g = ((s.lines R).rankFn (angle t)).r (((twists (lines r) R).obj (level r L (-1) a)).map g)) :
    Realises (small r L R).words F K.c K.φ (K.homs t (vertex r L _ a)) := by
  obtain ⟨i, u, v⟩ := exists_big r L R
  have h := (K.realises t).twist u (a := a) (b := .of (.inr (Ord.inl (vertex r L _ a))))
    (by rw [v, vertex_eq, Twists.mat_single, Twists.one, Category.id_comp])
    (by rw [FreeRing.lift_of, Sum.elim_inr, ← map_mul K.κ, ← Ord.inl.map_mul]; congr 2; ext1; simp [vertex_eq])
    (fun w => by rw [← RingHom.comp_apply, K.comp_emb, FreeRing.lift_of]; exact K.commute_inl ..) same
  rwa [K.comp_emb, FreeRing.lift_of] at h

theorem rank_twist_one [NeZero L] (F : FormsAsCovers.Hall.Angles.RankFn ((lines r).Mod R)) {X Y} (g : X ⟶ Y) :
    F.r g = F.r (((twists (lines r) R).obj (level r L (-1) 1)).map g) := by
  rw [show level r L (-1) 1 = 0 by rw [level_one]; ext; simp [level]]
  let e : (twists (lines r) R).obj 0 ≅ 𝟭 _ := NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (((lines r).twistZero R).app X.obj))
    fun f => ObjectProperty.hom_ext _ (((lines r).twistZero R).hom.naturality f.hom)
  rw [← NatIso.naturality_2 e g, F.iso_comp, F.comp_iso]; rfl

theorem centre [NeZero L] (t) : Realises (small r L R).words ((s.lines R).rankFn (angle t)) K.c K.φ (K.homs t (vertex r L _ 1)) := by
  have h := K.twist t 1 (rank_twist_one _)
  rwa [Fin.val_one', Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos L))] at h

end Model

end GaussianCohomology.Angles
