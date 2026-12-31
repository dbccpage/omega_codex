import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MvPolynomial
noncomputable section
namespace EtaleDuality.AffineModificationTower
variable {B : Type} [CommRing B] (s : B) {q : ℕ} (v : Fin q → B)

def towerRelationIdeal (d : ℕ) : Ideal (MvPolynomial (Fin q) B) :=
  Ideal.span (Set.range fun a => C (s ^ d) * X a - C (v a))
abbrev Bd (d : ℕ) : Type := MvPolynomial (Fin q) B ⧸ towerRelationIdeal s v d
def inc (d : ℕ) : B →+* Bd s v d := (Ideal.Quotient.mk (towerRelationIdeal s v d)).comp C
def gen (d : ℕ) (a : Fin q) : Bd s v d := Ideal.Quotient.mk (towerRelationIdeal s v d) (X a)

theorem gen_rel (d : ℕ) (a : Fin q) : inc s v d s ^ d * gen s v d a = inc s v d (v a) := by
  have h : C (s ^ d) * X a - C (v a) ∈ towerRelationIdeal s v d := Ideal.subset_span ⟨a, rfl⟩
  have := (Ideal.Quotient.eq_zero_iff_mem).2 h
  simp only [map_sub, map_mul, sub_eq_zero] at this
  simpa [inc, gen] using this

variable {s v}
def lift {T : Type} [CommRing T] (b : B →+* T) (w : Fin q → T) (d : ℕ) (h : ∀ a, b s ^ d * w a = b (v a)) :
    Bd s v d →+* T :=
  Ideal.Quotient.lift _ (eval₂Hom b w) (fun x hx => by
    refine Submodule.span_induction (p := fun x _ => eval₂Hom b w x = 0) ?_ (by simp) ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      simp [h a]
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero])

theorem lift_inc {T : Type} [CommRing T] (b : B →+* T) (w : Fin q → T) (d : ℕ) (h) :
    (lift b w d h).comp (inc s v d) = b := by
  ext x
  simp [lift, inc]

variable (s v)
def tr (d : ℕ) : Bd s v d →+* Bd s v (d + 1) :=
  lift (inc s v (d + 1)) (fun a => inc s v (d + 1) s * gen s v (d + 1) a) d (fun a => by
    rw [← gen_rel s v (d + 1) a]
    ring)

theorem tr_inc (d : ℕ) : (tr s v d).comp (inc s v d) = inc s v (d + 1) := lift_inc _ _ _ _

theorem tr_gen (d : ℕ) (a : Fin q) : tr s v d (gen s v d a) = inc s v (d + 1) s * gen s v (d + 1) a := by
  simp [tr, lift, gen]

def seq : ℕ ⥤ CommRingCat := Functor.ofSequence (X := fun d => CommRingCat.of (Bd s v d))
  fun d => CommRingCat.ofHom (tr s v d)

theorem seq_succ (d : ℕ) : (seq s v).map (homOfLE (Nat.le_add_right d 1)) = CommRingCat.ofHom (tr s v d) :=
  Functor.ofSequence_map_homOfLE_succ _ d

def toSeq : (Functor.const ℕ).obj (CommRingCat.of B) ⟶ seq s v :=
  NatTrans.ofSequence (fun d => CommRingCat.ofHom (inc s v d)) fun d => by
    rw [seq_succ]
    refine (Category.id_comp _).trans ?_
    exact (congrArg CommRingCat.ofHom (tr_inc s v d)).symm.trans (CommRingCat.ofHom_comp _ _)

abbrev TowerLimitRing : Type := ↑(colimit (seq s v))
def ci (d : ℕ) : Bd s v d →+* TowerLimitRing s v := (colimit.ι (seq s v) d).hom
def sig : B →+* TowerLimitRing s v := (ci s v 0).comp (inc s v 0)

theorem ci_tr (d : ℕ) : (ci s v (d + 1)).comp (tr s v d) = ci s v d := by
  have := colimit.w (seq s v) (homOfLE (Nat.le_succ d))
  rw [show homOfLE (Nat.le_succ d) = homOfLE (Nat.le_add_right d 1) from rfl, seq_succ] at this
  exact congrArg CommRingCat.Hom.hom this

theorem ci_inc (d : ℕ) : (ci s v d).comp (inc s v d) = sig s v := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← ih, ← tr_inc, ← RingHom.comp_assoc, ci_tr]

def wi (d : ℕ) (a : Fin q) : TowerLimitRing s v := ci s v d (gen s v d a)

theorem wi_eq_sig_mul_wi_succ (d : ℕ) (a : Fin q) : wi s v d a = sig s v s * wi s v (d + 1) a := by
  have := RingHom.congr_fun (ci_tr s v d) (gen s v d a)
  rw [wi, ← this, RingHom.comp_apply, tr_gen, map_mul, wi, ← ci_inc s v (d + 1)]
  rfl

theorem wi_zero_eq_sig (a : Fin q) : wi s v 0 a = sig s v (v a) := by
  have := gen_rel s v 0 a
  simp only [pow_zero, one_mul] at this
  rw [wi, this]
  rfl

def tw : ℕᵒᵖ ⥤ Over (Sp B) :=
  Over.lift ((seq s v).op ⋙ Scheme.Spec) 
    { app := fun d => Scheme.Spec.map (((toSeq s v).app d.unop).op)
      naturality := fun i j a => by
        have e : (toSeq s v).app j.unop ≫ (seq s v).map a.unop = (toSeq s v).app i.unop :=
          ((toSeq s v).naturality a.unop).symm.trans (Category.id_comp _)
        change Scheme.Spec.map ((seq s v).map a.unop).op ≫ Scheme.Spec.map ((toSeq s v).app j.unop).op =
          Scheme.Spec.map ((toSeq s v).app i.unop).op ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp, ← op_comp, e] }

def cn : Cone (tw s v) where
  pt := Over.mk (specMapOfRingHom₂ (sig s v))
  π := 
    { app := fun d => Over.homMk (Spec.map (colimit.ι (seq s v) d.unop)) (by
        change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (inc s v d.unop)) = specMapOfRingHom₂ (sig s v)
        have e : CommRingCat.ofHom (inc s v d.unop) ≫ colimit.ι (seq s v) d.unop = CommRingCat.ofHom (sig s v) := by
          rw [← ci_inc s v d.unop]
          rfl
        exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map e))
      naturality := fun i j a => by
        refine Over.OverMorphism.ext ?_
        refine (Category.id_comp _).trans ?_
        change Spec.map _ = Spec.map _ ≫ Spec.map ((seq s v).map a.unop)
        exact (congrArg Spec.map (colimit.w (seq s v) a.unop)).symm.trans (Spec.map_comp _ _) }

def ringTowerConeIsLimit : IsLimit (cn s v) := by
  have h := isLimitOfPreserves Scheme.Spec (colimit.isColimit (seq s v)).op
  refine isLimitOfReflects (Over.forget (Sp B)) ?_
  exact h

end EtaleDuality.AffineModificationTower
