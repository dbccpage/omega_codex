import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open CategoryTheory Sh
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S Q : F.Lev} {R R' : ℕ → Type} [∀ j, CommRing (R j)]
  [∀ j, Algebra ℤ_[p] (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] {y : Datum N (StageRingProduct R) S} {k : Type} [Field k] {d : ℤ} {A B : Set (D.Ops N S R × k)}

theorem Last.image {κ κ' : Type*} {X Y : ArtinAllFields.OperatorCalculus.Cx k} {op : κ → (X ⟶ X)} {A B} (h : Last A B op d) {f : X ⟶ Y} (e : IsHomotopyEquivalence f) (op' : κ' → (Y ⟶ Y)) (s : κ → κ')
    (c : Carries f op fun T => op' (s T)) : Last (Prod.map s id '' A) (Prod.map s id '' B) op' d := by
  refine (h.he e c).congr (fun d => ?_) ?_ <;> simp only [homologyRelations, rels, iSup_image] <;> rfl

theorem op_mul (x : StageRingProduct R →+* k) (a b : D.Ops N S R) (V) : (D.op x ⊥ b).app V ≫ (D.op x ⊥ a).app V = (D.op x ⊥ (a * b)).app V :=
  (NatTrans.congr_app (patchOp_mul D.X (D.lev S) x _ ⊥ a b) V).symm

attribute [local irreducible] patchingFunctor patch patchOp

theorem Last.rings (ok : y.Ok) (_ : ∀ j, IsSt p (R' j)) (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) {x : StageRingProduct R' →+* k} (ae : FactorsThroughGerm x) {x'} (e : x' = x.comp (sqMap φ))
    (h : Last A B (D.sop ⊥ x' y) d) {y' V} (hy : y.map (sqMap φ) = y') (hV : D.ordWild y' = V) :
    Last (Prod.map (D.push S φ) id '' A) (Prod.map (D.push S φ) id '' B) (fun T => (D.op x ⊥ T).app ((D.sharp y').obj V)) d := by
  subst e hy hV
  obtain ⟨c, l, car, iso⟩ := D.change_sharp φ ok ae (.inl rfl) .ord fun i => (D.nonempty_baseChange_ordWild φ ok i).some
  delta Sh.Num.sop Sh.Num.borelChartComplex at h
  exact h.image (iso.isHomotopyEquivalence_of_isog_of_isUnit (by simp)) _ _ car

theorem Last.level (ok : y.Ok) {z : Datum N (StageRingProduct R) Q} (ok' : z.Ok) (ex : y.Extends z) (nb : z.Numbered) (disc : z.disc = 1) {x : StageRingProduct R →+* k} (ae : FactorsThroughGerm x)
    (c : ∀ a ∈ A, ∀ b ∈ A, ∀ i, Commute (a.1 i) (b.1 i)) (h : Last A B (fun T => (D.op x ⊥ T).app ((D.sharp y).obj (D.ordWild z))) d) :
    ∃ A' : Set (D.Ops N Q R × k), (∀ a ∈ A', ∃ v ∉ Q.primes, ∃ i, a.1 = D.hecke N Q R v i) ∧
      Last (Prod.map (D.push Q (R' := R) fun _ => .id _) id '' A ∪ A') (Prod.map (D.push Q (R' := R) fun _ => .id _) id '' B) (fun T => D.patchedOperatorEnd x ⊥ T z) d := by
  obtain ⟨f, l, car, iso⟩ := D.compare_ord ok' ae (.inl rfl) nb
  have := h.kos (ι := {v : Tame S // v.1.1 ∉ Q.primes} × Fin N) (op' := fun T : D.Ops N Q R => (D.op x ⊥ T).app ((D.sharp z).obj (D.ordWild z)))
    (s := D.push Q (R' := R) fun _ => .id _) (fun a => D.hecke N Q R a.1.1 (a.2 + 1)) (fun a => (-1) ^ (a.2.1 + 1)) (fun a => x (y.s a.1 a.2))
    (D.change_level ok' ae (.inl rfl) ok ex (Num.IsFin.isTower .ord ok')) (by simp) ((Num.IsFin.ord (D := D) (y := z)).betti ok' ae (.inl rfl)) fun a ha b hb => by
      rw [op_mul, op_mul]
      exact congrArg (fun T => (D.op x ⊥ T).app _) (funext fun i => (c a ha b hb i).map (Oper.pushHom (.id _) (D.lev_mono Q ex.le i.2)))
  exact ⟨_, by rintro _ ⟨a, rfl⟩; exact ⟨_, a.1.2, _, rfl⟩, this.he (iso.isHomotopyEquivalence_of_isog_of_isUnit (by simp [disc])) car⟩

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
