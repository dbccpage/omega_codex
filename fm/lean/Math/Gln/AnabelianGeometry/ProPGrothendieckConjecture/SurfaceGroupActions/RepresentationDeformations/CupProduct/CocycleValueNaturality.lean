import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
section
variable {A G : Type} [AddCommGroup A] [Group G]

def ccN (c : G → G → A) : Prop := IsTrivialActionTwoCocycle c ∧ ∀ x, c 1 x = 0 ∧ c x 1 = 0

def ccE (c : G → G → A) (_ : ccN c) : Type := A × G

def ccM (c : G → G → A) (x y : A × G) : A × G := (x.1 + y.1 + c x.2 y.2, x.2 * y.2)

def ccI (c : G → G → A) (x : A × G) : A × G := (-x.1 - c x.2⁻¹ x.2, x.2⁻¹)

theorem cc_ab {a b c d : A} (e : a + b = c + d) (x y z : A) : x + y + a + z + b = x + (y + z + d) + c := by
  rw [← sub_eq_zero, show x + y + a + z + b - (x + (y + z + d) + c) = a + b - (c + d) by abel, e, sub_self]

variable {c : G → G → A} (h : ccN c)

instance ccG : Group (ccE c h) :=
  @Group.ofLeftAxioms (ccE c h) ⟨ccM c⟩ ⟨ccI c⟩ ⟨((0 : A), (1 : G))⟩
    (fun (x y z : A × G) => Prod.ext (cc_ab (h.1 x.2 y.2 z.2) x.1 y.1 z.1) (mul_assoc x.2 y.2 z.2))
    (fun (x : A × G) => Prod.ext (show 0 + x.1 + c 1 x.2 = x.1 by rw [(h.2 _).1, zero_add, add_zero]) (one_mul x.2))
    (fun (x : A × G) => Prod.ext (show -x.1 - c x.2⁻¹ x.2 + x.1 + c x.2⁻¹ x.2 = 0 by abel) (inv_mul_cancel x.2))

def ccU : ccE c h → A × G := id

theorem cc_mul (x y : ccE c h) : ccU h (x * y) = ((ccU h x).1 + (ccU h y).1 + c (ccU h x).2 (ccU h y).2, (ccU h x).2 * (ccU h y).2) := rfl

theorem cc_one : ccU h (1 : ccE c h) = (0, 1) := rfl

theorem cc_inv (x : ccE c h) : ccU h x⁻¹ = (-(ccU h x).1 - c (ccU h x).2⁻¹ (ccU h x).2, (ccU h x).2⁻¹) := rfl

theorem cc_ext {x y : ccE c h} (e1 : (ccU h x).1 = (ccU h y).1) (e2 : (ccU h x).2 = (ccU h y).2) : x = y := Prod.ext e1 e2

def ccK (z : A × G) : ccE c h := z

theorem cc_K (z : A × G) : ccU h (ccK h z) = z := rfl

def ccS : ccE c h →* G where
  toFun x := (ccU h x).2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cc_S (x : ccE c h) : ccS h x = (ccU h x).2 := rfl

theorem cc_sol (k m n : ccE c h) (e : k * m = n) : (ccU h k).1 = (ccU h n).1 - (ccU h m).1 - c (ccU h k).2 (ccU h m).2 := by
  rw [← e, cc_mul]
  show _ = (ccU h k).1 + (ccU h m).1 + c (ccU h k).2 (ccU h m).2 - (ccU h m).1 - c (ccU h k).2 (ccU h m).2
  rw [add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]

theorem cc_cm (x y : ccE c h) : (ccU h (x * y * x⁻¹ * y⁻¹)).1 = c (ccU h x).2 (ccU h y).2 - c (ccU h y).2 (ccU h x).2 -
    c ((ccU h x).2 * (ccU h y).2 * (ccU h x).2⁻¹ * (ccU h y).2⁻¹) ((ccU h y).2 * (ccU h x).2) := by
  rw [cc_sol h _ (y * x) (x * y) (by group)]
  simp only [cc_mul, cc_inv]
  abel

theorem centralExtension_prod_fst_eq_sum {n : ℕ} (K : Fin n → ccE c h) : (ccU h (List.ofFn K).prod).1 =
    ∑ i, ((ccU h (K i)).1 + c ((List.ofFn fun j => (ccU h (K j)).2).take i).prod (ccU h (K i)).2) := by
  induction n with
  | zero => simp [cc_one]
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, cc_mul, Fin.sum_univ_castSucc, ih (fun i => K (Fin.castSucc i))]
    have e2 : (ccU h (List.ofFn fun i => K (Fin.castSucc i)).prod).2 = (List.ofFn fun j => (ccU h (K (Fin.castSucc j))).2).prod := by
      rw [← cc_S, map_list_prod, List.map_ofFn]
      rfl
    rw [e2, add_assoc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · rw [List.ofFn_succ' (fun j => (ccU h (K j)).2), List.concat_eq_append, Fin.val_castSucc,
        List.take_append_of_le_length (by simp)]
    · rw [List.ofFn_succ' (fun j => (ccU h (K j)).2), List.concat_eq_append, Fin.val_last,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

theorem cc_rel {g : ℕ} (α β : Fin g → ccE c h) : (ccU h (rel α β)).1 = cv c (fun i => (ccU h (α i)).2) (fun i => (ccU h (β i)).2) := by
  rw [rel, centralExtension_prod_fst_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cc_cm]
  rfl

theorem cc_rels {g : ℕ} (α β : Fin g → ccE c h) : (ccU h (rel α β)).2 = rel (fun i => (ccU h (α i)).2) (fun i => (ccU h (β i)).2) := by
  rw [← cc_S, ProSigmaSurfaceGroups.map_surfaceRel]
  rfl
end

section
variable {A G : Type} [AddCommGroup A] [Group G] {g : ℕ}

theorem cv_comp_monoidHom {G' : Type} [Group G'] (t : G →* G') (c : G' → G' → A) (a b : Fin g → G) :
    cv c (t ∘ a) (t ∘ b) = cv (fun x y => c (t x) (t y)) a b := by
  have e1 : ∀ i, cm (t ∘ a) (t ∘ b) i = t (cm a b i) := fun i => by simp [cm]
  have e3 : List.ofFn (cm (t ∘ a) (t ∘ b)) = (List.ofFn (cm a b)).map t := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext e1)
  have e2 : ∀ i, pf (t ∘ a) (t ∘ b) i = t (pf a b i) := fun i => by
    rw [pf, pf, e3, ← List.map_take, map_list_prod]
  simp only [cv, e1, e2, Function.comp_apply, map_mul]

theorem map_cv_addMonoidHom {A' : Type} [AddCommGroup A'] (φ : A →+ A') (c : G → G → A) (a b : Fin g → G) :
    φ (cv c a b) = cv (fun x y => φ (c x y)) a b := by
  simp [cv, map_sum]
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
