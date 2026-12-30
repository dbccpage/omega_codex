import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Defs
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.RegularOperators
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.InfiniteRoot
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Main

noncomputable section

namespace RamanujanBound.Variety.Covering.Operands

open ArthurParameters.Nef LeafTransversalData TensorProduct

variable {k K : Type} [Field k] [Field K] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω]
  [𝒞.Invariant Γ] (E : C.Operands 𝒞) {c : X.Form}

@[irreducible] def letters : Letters E.N := (nonempty_letters E.flat E.resolvable).some

abbrev blank : C.Coordinates 𝒞 := ⟨E.letters.U, E.letters.deg, 0, fun _ => zero_mem _, fun _ => (add_zero _).symm, fun _ _ => rfl⟩

namespace Symbols

variable {E} {ι : k →+* K} {D : LenCat K} {p : ℕ} {F : Fld p} (S : E.Symbols c ι D F)

def τ : E.letters.U →ₗ[k] C.Germs (X.A ⊗[k] S.R) := (LinearMap.liftBaseChangeEquiv X.A).symm (S.σ ∘ₗ E.letters.q.hom)

theorem τ_mem (u) : S.τ u ∈ C.formal (X.const S.R) (c.deg - E.letters.deg) :=
  neg_add_eq_sub E.letters.deg c.deg ▸ S.σ_mem (E.letters.q.map_mem (tmul_mem_constDeg (by simpa using X.one_mem) u))

theorem τ_shift (γ u) : C.shift γ (S.τ u) = C.mapGerms ((S.move γ).baseChange X.A) (S.τ u) := S.σ_shift γ _

theorem lift_τ (v) : S.τ.liftBaseChange X.A v = S.σ (E.letters.q v) :=
  LinearMap.congr_fun ((LinearMap.liftBaseChangeEquiv X.A).apply_symm_apply (S.σ ∘ₗ E.letters.q.hom)) v

attribute [irreducible] τ

end Symbols

variable [PerfectField k] [X.Projective] [X.Integral] (p : ℕ) [Fact p.Prime] [CharP k p] (sm : X.SmoothAlong C.I) (hc : c.val ∉ X.torsion X.A)

variable (c) in
abbrev alg := ops E.letters (c.deg - E.letters.deg) p

abbrev operators : C.Operators 𝒞 where
  toAlg := (E.alg c p).toAlg
  resolvable := Ops.resolvable _
  flat := Ops.flatOn _ sm
  colour B := ((E.alg c p).exists_root hc sm).choose (E.e B)
  colour_mem B := (((E.alg c p).exists_root hc sm).choose_spec _ (E.e_mem B)).1
  colour_shift γ B := ((((E.alg c p).exists_root hc sm).choose_spec _ (E.e_mem _)).2.1 γ).trans (congrArg _ (E.e_shift γ B))

theorem exists_colour {T : C.Piece} {J : Ideal X.A} [X.Homog J] (base : X.zeros J ⊆ T.base) (B : 𝒞) (y : X.Point) :
    ∃ (s : X.Form) (v z : _), s.val ∉ y.ideal ∧ E.letters.Frac p c s.deg v z ∧
      (∀ e, s.val ^ p ^ e • E.e B - C.toGerms (E.letters.q (v e)) ∈ C.vanish _ T (J.map (X.frobenius p e).ring)) ∧
      s.val • (E.operators p sm hc).colour B - C.toGerms ((E.alg c p).q z) ∈ C.vanish _ T J :=
  (((E.alg c p).exists_root hc sm).choose_spec _ (E.e_mem B)).2.2 T J base y

open CategoryTheory GrMod

omit [PerfectField k] [X.Projective]

variable {p} {Y : Variety k} {f : Variety.Map Y X} {D : ℕ → Type} [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)]
  (L : Levels f E.letters.U (c.deg - E.letters.deg) p D) {L' : Levels f E.letters.U (c.deg - E.letters.deg) p D}

def LevelsSatisfyRelations : Prop := ∃ t : X.Form, t.val ∉ X.torsion X.A ∧ ∀ e, ∀ F ∈ E.letters.rel, (L.level e).poly (t.val • F) = 0

variable (h : E.LevelsSatisfyRelations L)

def act : (E.alg c p).Action f (L.sheaf 0) := ((E.alg c p).exists_action L h.choose_spec.1 h.choose_spec.2).choose

theorem act_q (x) : (E.act L h).ρ ((E.alg c p).q x) = L.action.ρ x := ((E.alg c p).exists_action L h.choose_spec.1 h.choose_spec.2).choose_spec x

def _root_.ArthurParameters.Nef.Commutes {D : Type} [SmallCategory D] [Abelian D] {𝒜 : X.Alg} {M N : Y.Sheaf D} (α : 𝒜.Action f M) (β : 𝒜.Action f N) (u : M ⟶ N) : Prop :=
  ∀ x m, u.el (α.ρ x m) = β.ρ x (u.el m)

def _root_.ArthurParameters.Nef.ActsBy {D : Type} [SmallCategory D] [Abelian D] {𝒜 : X.Alg} {M : Y.Sheaf D} (α : 𝒜.Action f M) (z : 𝒜.B) (s : X.A) (u : M ⟶ M) : Prop :=
  ∀ m, α.ρ z m = f.ring s • u.el m

theorem act_map (h' : E.LevelsSatisfyRelations L') {φ : ∀ e, (L.level e).sheaf 0 ⟶ (L'.level e).sheaf 0} (H : ∀ e, (L.level e).IsHom (L'.level e) (φ e)) :
    Commutes (E.act L h) (E.act L' h') (L.map L' φ) := fun x m => by
  obtain ⟨x, rfl⟩ := (E.alg c p).onto x
  rw [act_q, act_q]; exact Levels.action_map H x m

theorem act_frac (φ : ∀ e, (L.level e).sheaf 0 ⟶ (L.level e).sheaf 0) {s : X.Form} {v z} (fr : E.letters.Frac p c s.deg v z)
    (H : ∀ e b w, (L.level e).word (v e) ((L.level e).incl 0 b w) =
      (L.level e).root (c.val * s.val ^ p ^ e) ((L.level e).incl 0 b ((FreydMitchellEmbedding (D e)).map ((φ e).app b) w))) :
    ActsBy (E.act L h) ((E.alg c p).q z) s.val (L.map L φ) := fun m => by
  have := Levels.smul_action (E := E.blank) (c := c) L φ 1 fr.frac (fun e b w => congrArg _ (H e b w)) m
  rw [Form.val_one, one_smul, one_smul] at this
  rw [act_q]; exact this

end RamanujanBound.Variety.Covering.Operands
