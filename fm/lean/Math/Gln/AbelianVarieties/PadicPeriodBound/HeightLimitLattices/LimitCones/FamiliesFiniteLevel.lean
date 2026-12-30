import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.LimitLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.Sequences
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.Morphisms
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.PositiveForms

open Filter Topology Matrix Fintype
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem PP Tower Tower.Sight
namespace Wc
variable {A : Arith} {dg : Degree A} {T : Tower} {S : T.Sight}

def eF (S : T.Sight) (j : ℕ) (x : S.PlaceFamilyLattice A j) : A.M.Sub (T.G j × (S.P j × Bool)) := fam fun p => ioG (T.π j) (x p)
def eH (X : LimitLatticeCrossStatement) (dg : Degree A) (S : T.Sight) (j : ℕ) :
    LatticeHom (S.PlaceFamilyLattice A j) (A.M.Sub (T.G j × (S.P j × Bool))) where
  toFun := eF S j
  map_sup' x y := by
    obtain ⟨f, hf⟩ := (X dg (T.π j)).hom
    refine Eq.trans ?_ (Sub.pi_sup _ _)
    refine congrArg Sub.pi (funext fun p => ?_)
    simp only [← hf]
    exact map_sup f (x p.1) (y p.1)
  map_inf' x y := by
    obtain ⟨f, hf⟩ := (X dg (T.π j)).hom
    refine Eq.trans ?_ (Sub.pi_inf _ _)
    refine congrArg Sub.pi (funext fun p => ?_)
    simp only [← hf]
    exact map_inf f (x p.1) (y p.1)
def FiniteLevelFamilySublattice (A : Arith) (S : T.Sight) (j : ℕ) : Sublattice (S.PlaceFamilyLattice A j) where
  carrier := {x | ∀ p, A.Word (x p)}
  supClosed' _ a _ b p := Arith.word_sup (a p) (b p)
  infClosed' _ a _ b p := Arith.word_inf (a p) (b p)
theorem DF_dense (j) : ValLat.cl (FiniteLevelFamilySublattice A S j : Set (S.PlaceFamilyLattice A j)) = Set.univ :=
  FamT.dense (D := {U | A.Word U}) (Set.eq_univ_of_forall fun U ε hε =>
    let ⟨V, a, b⟩ := A.dense Unit U ε hε; ⟨V, a, b⟩)
theorem word_familySubobject (X : LimitLatticeCrossStatement) (dg : Degree A) {j} {x : S.PlaceFamilyLattice A j} (h : x ∈ FiniteLevelFamilySublattice A S j) : A.Word (eF S j x) :=
  Arith.word_pi fun p => (X dg _).word _ (h p.1)
theorem length_familySubobject_eq_mul_val (X : LimitLatticeCrossStatement) (dg : Degree A) (j) (x : S.PlaceFamilyLattice A j) : lg (eF S j x) = S.s.w j * val x := by
  have := (S.card_pos j).ne'
  rw [eF, fam, length_pi₂, FamT.val_def, S.w_eq]
  simp only [(X dg _).lg, Fintype.sum_prod_type, val_eq_length, wt, Finset.sum_const, Finset.card_univ, card_prod,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  field_simp
theorem val_const (j) (U : A.M.Sub Unit) : val (show S.PlaceFamilyLattice A j from fun _ => U) = val U := by
  have := (S.card_pos j).ne'
  rw [FamT.val_def]
  simp only [wt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
theorem mass_finiteLevelFamilies_eq_one (j) : mass (S.PlaceFamilyLattice A j) = 1 := (val_const (S := S) j ⊤).trans A.mass
theorem rel_le {j} {x y : S.PlaceFamilyLattice A j} {δ : ℝ} (h : ∀ p, ValLat.rel (x p) (y p) ≤ δ) : ValLat.rel x y ≤ δ := by
  have hp := S.card_pos j
  refine (FamT.val_sub _ _).trans_le ?_
  have := Finset.sum_le_sum (s := Finset.univ) fun p _ => h p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  exact (inv_mul_le_iff₀ hp).2 this
theorem val_mvS (g) (U : A.M.Sub Unit) : val (mvS g U) = val U := A.act_length g Unit U
theorem rel_finsetSup {L N : Type} [RkLat L] (s : Finset N) (f : N → L) (z : L) :
    ValLat.rel (s.sup f) z ≤ ∑ n ∈ s, ValLat.rel (f n) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ValLat.rel_of_le (bot_le : (⊥ : L) ≤ z)).le
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (ValLat.rel_sup_left_le _ _ _).trans (by linarith)
theorem exists_words {N : Type} [Fintype N] (g : N → GG Name) {x z : A.M.Sub Unit} (h : ∀ n, mvS (g n) x ≤ z)
    {δ : ℝ} (hδ : 0 < δ) : ∃ x' z', A.Word x' ∧ A.Word z' ∧ (∀ n, mvS (g n) x' ≤ z') ∧
      ValLat.rel x x' ≤ δ ∧ ValLat.rel z' z ≤ δ := by
  have hN : (0 : ℝ) ≤ card N := Nat.cast_nonneg _
  obtain ⟨x', hw, hd⟩ := A.dense Unit x (δ / (card N + 1)) (by positivity)
  rw [ValLat.d1_eq, lt_div_iff₀ (by positivity)] at hd
  have h₁ := ValLat.rel_nonneg x x'
  have h₂ := ValLat.rel_nonneg x' x
  refine ⟨x', Finset.univ.sup fun n => mvS (g n) x', hw, PP.Word.finsetSup _ fun n _ => Arith.word_act _ hw,
    fun n => Finset.le_sup (f := fun n => mvS (g n) x') (Finset.mem_univ n), by nlinarith, ?_⟩
  refine (rel_finsetSup _ _ _).trans ?_
  have : ∑ n, ValLat.rel (mvS (g n) x') z ≤ ∑ _n : N, ValLat.rel x' x := Finset.sum_le_sum fun n _ =>
    (ValLat.rel_anti_right _ (h n)).trans (ValLat.rel_map_le (f := mvS (g n))
      (fun _ _ l => (A.act.hom (g n)).mono l) (val_mvS _) _ _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith
theorem cls_le {L : ℕ → Type} [∀ j, RkLat (L j)] {N : Type} [RkLat N] (U : RkLat.IsUltra T.U L N) {x y : ∀ j, L j}
    (h : ∀ j, ValLat.rel (x j) (y j) ≤ 1 / ((j : ℝ) + 1)) : U.cls x ≤ U.cls y :=
  U.cls_le_cls.2 (squeeze_zero (fun _ => ValLat.rel_nonneg _ _) h
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left T.le))
theorem morOn_mono {κ ρ : Type} [Fintype κ] [Fintype ρ] {X Y : Obj A κ} {b : Matrix ρ X.ι ℝ} {r h h' : ℝ}
    (hX : X.IsAdmissibleObject) (l : h ≤ h') : Obj.MorOn r h X Y b → Obj.MorOn r h' X Y b
  | ⟨φ, a, c⟩ => ⟨φ, a, fun x hx => by
    have : Real.exp (2 * h) * X.Q x ≤ Real.exp (2 * h') * X.Q x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (hX.pos.nonneg x)
    exact ⟨(c x hx).1.trans this, (c x hx).2.trans this⟩⟩
theorem ev {p : ℕ → Prop} : (∀ᶠ j in (S.s.U : Filter ℕ), p j) ↔ ∀ᶠ j in (T.U : Filter ℕ), p j := by rw [S.U_eq]

end Wc
end HeightLimitLattices
