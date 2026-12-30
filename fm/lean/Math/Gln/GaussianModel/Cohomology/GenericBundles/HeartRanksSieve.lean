import Gln.GaussianModel.Cohomology.GenericBundles.ComplexAction
import Gln.GaussianModel.Cohomology.GenericBundles.Ranks
import Gln.GaussianModel.Cohomology.Formula.EquationSystems

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall.Angles Formula Preadditive

variable {A M ι κ p q : Type} [Ring A] [Fintype ι] [Fintype κ] [Fintype p] [Fintype q]

section

variable {M : Type*} [AddCommGroup M] (ρ : A →+ M →+ M)

def Solves (out : Matrix ι q A) (eqs : Matrix ι κ A) (z : q → M) : Prop := ∃ v : ι → M, (∀ k, ∑ i, ρ (eqs i k) (v i) = 0) ∧ ∀ j, ∑ i, ρ (out i j) (v i) = z j

def Holds (t : System A) (z : M) : Prop := ∃ v : t.ι → M, (∀ k, ∑ i, ρ (t.eqs i k) (v i) = 0) ∧ ∑ i, ρ (t.out i) (v i) = z

open Classical in
def allOut (s t : System A) (m : Matrix p q A) : Matrix (p × s.ι ⊕ q × t.ι) q A :=
  .fromRows (.of fun a j => s.out a.2 * m a.1 j) (.of fun a j => if a.1 = j then t.out a.2 else 0)

open Classical in
variable (p q) in
def allEqs (s t : System A) : Matrix (p × s.ι ⊕ q × t.ι) (p × s.κ ⊕ q × t.κ) A :=
  .fromBlocks (.of fun a b => if a.1 = b.1 then s.eqs a.2 b.2 else 0) 0 0 (.of fun a b => if a.1 = b.1 then t.eqs a.2 b.2 else 0)

theorem solves_all (mul : ∀ a b x, ρ (a * b) x = ρ b (ρ a x)) (s t : System A) (m : Matrix p q A) (z) :
    Solves ρ (allOut s t m) (allEqs p q s t) z ↔ ∃ a : p → M, (∀ i, Holds ρ s (a i)) ∧ ∀ j, Holds ρ t (z j - ∑ i, ρ (m i j) (a i)) := by
  classical
  have e (P : Prop) [Decidable P] (a x) : ρ (if P then a else 0) x = if P then ρ a x else 0 := by split_ifs <;> simp
  constructor
  · refine fun ⟨v, h, k⟩ => ⟨_, fun i => ⟨fun a => v (.inl (i, a)), fun l => ?_, rfl⟩, fun j => ⟨fun a => v (.inr (j, a)), fun l => ?_, ?_⟩⟩
    · simpa [allEqs, e, Fintype.sum_prod_type_right] using h (.inl (i, l))
    · simpa [allEqs, e, Fintype.sum_prod_type_right] using h (.inr (j, l))
    · simp [← k j, allOut, e, mul, Fintype.sum_prod_type]
  · rintro ⟨a, h, k⟩
    choose u h h' using h
    choose v k k' using k
    exact ⟨Sum.elim u.uncurry v.uncurry, by simp [allEqs, e, Fintype.sum_prod_type, h, k], 
      by simp [allOut, e, mul, Fintype.sum_prod_type (α₁ := p), Fintype.sum_prod_type_right (α₁ := q), k', ← h']⟩

end

variable {D : Type*} [Category* D] [Preadditive D] {X Y Z E : D} (α : Operates A X)

def Operates.on (Z : D) : A →+ (Z ⟶ X) →+ (Z ⟶ X) := .mk' (fun a => rightComp Z (α.act a)) fun _ _ => by ext; simp [rightComp]

@[simp] theorem Operates.on_apply (a) (f : Z ⟶ X) : α.on Z a f = f ≫ α.act a := rfl

def Generates (t : System A) (e : E ⟶ X) : Prop := ∀ ⦃Z⦄ (z : Z ⟶ X), Holds (α.on Z) t z ↔ ∃ w, w ≫ e = z

def Detects (t : System A) (u : X ⟶ Y) : Prop := ∀ ⦃Z⦄ (z : Z ⟶ X), Holds (α.on Z) t z ↔ z ≫ u = 0

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

theorem exists_solutions (out : Matrix ι q A) (eqs : Matrix ι κ A) : ∃ (E : D) (e : E ⟶ ⨁ fun _ : q => X),
    (∀ {Z} (z : Z ⟶ _), Solves (α.on Z) out eqs (z ≫ biproduct.π (fun _ => X) ·) ↔ ∃ w, w ≫ e = z) ∧
      ∀ F : RankFn D, F.r e = F.r (α.mat (.fromCols eqs out)) - F.r (α.mat eqs) := by
  obtain ⟨E, k, t⟩ := IsTri.cocone (α.mat eqs)
  have ap {Z q} [Fintype q] (v : ι → (Z ⟶ X)) (m : Matrix ι q A) (j) : biproduct.lift v ≫ α.mat m ≫ biproduct.π _ j = ∑ i, α.on Z (m i j) (v i) := by
    simp [Operates.mat, biproduct.lift_desc]
  refine ⟨E, k ≫ α.mat out, fun z => ⟨fun ⟨v, a, b⟩ => ?_, ?_⟩, fun F => ?_⟩
  · obtain ⟨w, e⟩ := t.lift (biproduct.lift v) (biproduct.hom_ext _ _ fun j => by rw [Category.assoc, ap, a, zero_comp])
    exact ⟨w, biproduct.hom_ext _ _ fun j => by rw [reassoc_of% e, Category.assoc, ap, b]⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, e⟩ : ∃ v, biproduct.lift v = w ≫ k := ⟨(w ≫ k ≫ biproduct.π _ ·), by ext; simp⟩
    exact ⟨v, by simp only [← ap, e, Category.assoc, t.zero_assoc, zero_comp, comp_zero, implies_true, and_self]⟩
  · obtain ⟨K, l, s⟩ := IsTri.cocone (k ≫ α.mat out)
    have both {Z} (z : Z ⟶ _) : z ≫ α.mat (.fromCols eqs out) = 0 ↔ z ≫ α.mat eqs = 0 ∧ z ≫ α.mat out = 0 := by
      simp only [biproduct.hom_ext_iff]; simp [Operates.mat]
    have a := F.isExact_of_lift ((both (l ≫ k)).2 (by simp [t.zero, s.zero])) fun z h => by
      obtain ⟨z, rfl⟩ := t.lift z ((both z).1 h).1
      obtain ⟨z, rfl⟩ := s.lift z (by simpa using ((both _).1 h).2)
      exact ⟨z, by simp⟩
    have b := F.frobenius l k (α.mat out)
    have c := (F.isExact s).ghost (𝟙 _) k
    simp only [s.zero, F.zero, Category.id_comp] at b c
    linarith [a.add, F.exact t]

theorem exists_generates (t : System A) : ∃ (E : D) (e : E ⟶ X), Generates α t e := by
  obtain ⟨E, e, h, -⟩ := exists_solutions α (.replicateCol Unit t.out) t.eqs
  refine ⟨E, e ≫ biproduct.π _ (), fun Z z => ?_⟩
  simpa [Solves, Holds, biproduct.hom_ext_iff, Unique.forall_iff] using h (biproduct.lift fun _ => z)

variable {α} {s t : System A} {e : E ⟶ X} {u : X ⟶ Y}

theorem Generates.detects (h : Generates α t e) (k : IsTri e u) : Detects α t u := fun _ z => (h z).trans ⟨by rintro ⟨_, rfl⟩; simp [k.zero], k.lift z⟩

variable (α t) in
theorem exists_detects : ∃ (Y : D) (u : X ⟶ Y), Detects α t u :=
  let ⟨_, e, h⟩ := exists_generates α t; let ⟨Y, u, k⟩ := IsTri.cone e; ⟨Y, u, h.detects k⟩

theorem rank_image (h : Generates α s e) (k : Detects α t u) (m : Matrix p q A) (F : RankFn D) : F.r (biproduct.matrix fun i j => e ≫ α.act (m i j) ≫ u) =
    F.r (α.mat (.fromCols (allEqs p q s t) (allOut s t m))) - F.r (α.mat (.fromCols (allEqs p q s t) (allOut s t 0))) := by
  obtain ⟨E₁, g, a, r₁⟩ := exists_solutions α (allOut s t m) (allEqs p q s t)
  obtain ⟨E₀, f, b, r₀⟩ := exists_solutions α (allOut s t (0 : Matrix p q A)) (allEqs p q s t)
  have mul (Z a b x) : α.on Z (a * b) x = α.on Z b (α.on Z a x) := by simp [α.mul]
  simp only [solves_all _ (mul _), h _, k _] at a b
  have ker {Z} (z : Z ⟶ _) : z ≫ biproduct.map (fun _ : q => u) = 0 ↔ ∃ w, w ≫ f = z := by
    rw [← b, biproduct.hom_ext_iff]
    simpa using fun _ => ⟨0, fun _ => ⟨0, zero_comp⟩⟩
  have z := (ker f).2 ⟨𝟙 _, by simp⟩
  obtain ⟨w, hw⟩ := (a f).1 ⟨0, fun _ => ⟨0, zero_comp⟩, fun j => by simpa using z =≫ biproduct.π _ j⟩
  have d := (F.isExact_of_lift z fun z => (ker z).1).desc g
  have x : F.r (biprod.desc f g) = F.r g := le_antisymm (F.le_of_eq_comp (biprod.desc w (𝟙 _)) (𝟙 _) (by apply biprod.hom_ext' <;> simp [hw]))
    (F.le_of_eq_comp biprod.inr (𝟙 _))
  suffices F.r (biproduct.matrix fun i j => e ≫ α.act (m i j) ≫ u) = F.r (g ≫ biproduct.map fun _ => u) by linarith [r₀ F, r₁ F]
  apply le_antisymm
  · obtain ⟨v, hv⟩ := (a (biproduct.matrix fun i j => e ≫ α.act (m i j))).1 ⟨(biproduct.π (fun _ => E) · ≫ e), fun _ => ⟨_, rfl⟩, by simp [biproduct.desc_eq]⟩
    exact F.le_of_eq_comp v (𝟙 _) (by ext; simp [reassoc_of% hv])
  · obtain ⟨y, c, d⟩ := (a g).2 ⟨𝟙 _, by simp⟩
    choose v c using c
    refine F.le_of_eq_comp (biproduct.lift v) (𝟙 _) (biproduct.hom_ext _ _ fun j => .symm ?_)
    simpa [sub_eq_zero, sum_comp, biproduct.lift_desc, ← c] using d j

variable {R : Type} [Ring R] [Norm R] [Neumann R] {F : RankFn D} {c : ℝ} {φ : A →+* R} {x : R}

theorem realModuleDim_solutions (out : Matrix ι q R) (eqs : Matrix ι κ R) : rdim R (eqs.vecMulLinear.ker.map out.vecMulLinear) = mrank (.fromCols eqs out) - mrank eqs := by
  have : eqs.vecMulLinear.ker ⊓ out.vecMulLinear.ker = (eqs.fromCols out).vecMulLinear.ker := by ext; simp [funext_iff]
  rw [dim_map, this]
  linarith! [realDim_ker_add_lrank eqs.vecMulLinear, realDim_ker_add_lrank (eqs.fromCols out).vecMulLinear, show mrank eqs = _ from mrank.eq_1 _, mrank.eq_1 (eqs.fromCols out)]

theorem space_keeps (t : System A) (h : ∀ a, Commute (φ a) x) : x ∈ keeping (t.space φ) :=
  (t.definable (B := φ.range) (by simp)).keeps (by rintro _ ⟨a, rfl⟩; exact h a)

theorem Realises.matrix (h : Realises α F c φ x) (g : Generates α s e) (k : Detects α t u) {P Q : R} (hP : R ∙ P = s.space φ) (hQ : ∀ y, y * Q = 0 ↔ y ∈ t.space φ)
    (m : Matrix p q A) : F.r (biproduct.matrix fun i j => e ≫ α.act (m i j) ≫ u) = c * mrank (m.map (P * φ · * x * Q)) := by
  let ρ : A →+ R →+ R := .mk' (fun a => .mulRight (φ a * x)) fun _ _ => by ext; simp [add_mul, mul_add]
  have ap (a y) : ρ a y = y * φ a * x := (mul_assoc ..).symm
  have left (a y) : y * x * φ a = y * φ a * x := ((h.commute a).right_comm y).symm
  have xx (y) : y * x * x = y * x := by rw [mul_assoc, h.idem]
  have holds (t z) : Holds ρ t z ↔ z ∈ t.space φ ∧ z * x = z := by
    simp only [Holds, System.mem_space]
    refine ⟨fun ⟨v, a, b⟩ => ⟨⟨(v · * x), by simp [left, ← ap, a, b]⟩, by simp [← b, ap, Finset.sum_mul, xx]⟩, fun ⟨⟨v, a, b⟩, c⟩ => ⟨v, ?_⟩⟩
    simp [ap, ← Finset.sum_mul, a, b, c]
  let S (m : Matrix p q A) := ((allEqs p q s t).map (φ · * x)).vecMulLinear.ker.map ((allOut s t m).map (φ · * x)).vecMulLinear
  have dim (m) := realModuleDim_solutions ((allOut s t m).map (φ · * x)) ((allEqs p q s t).map (φ · * x))
  have mem (m z) : z ∈ S m ↔ _ := .trans (by simp [S, Solves, funext_iff, Matrix.vecMul, dotProduct, ρ])
    (solves_all ρ (fun a b y => by simp [ap, left, xx, ← mul_assoc]) s t m z)
  simp only [holds, ← hQ, ← hP, Submodule.mem_span_singleton, ap] at mem
  let f : (q → R) →ₗ[R] q → R := (LinearMap.toSpanSingleton R R Q).compLeft q
  have a : S m ⊓ f.ker = S 0 := by
    ext z
    rw [Submodule.mem_inf, mem, mem, LinearMap.mem_ker, funext_iff]
    refine ⟨fun ⟨⟨a, _, k⟩, l⟩ => ⟨0, fun _ => ⟨⟨0, by simp⟩, by simp⟩, fun j => ⟨by simpa [f] using l j, ?_⟩⟩, fun ⟨_, _, k⟩ => ⟨⟨0, fun _ => ⟨⟨0, by simp⟩, by simp⟩, by simpa using k⟩, fun j => ?_⟩⟩
    · simpa [sub_mul, Finset.sum_mul, xx] using (k j).2
    · simpa [f] using (k j).1
  have b : (S m).map f = (m.map (P * φ · * x * Q)).vecMulLinear.range := by
    apply le_antisymm
    · rintro _ ⟨z, n, rfl⟩
      obtain ⟨a, k, l⟩ := (mem m z).1 n
      choose v k using fun i => (k i).1
      exact ⟨v, funext fun j => .symm (by simpa [f, ← k, sub_mul, sub_eq_zero, Finset.sum_mul, Matrix.vecMul, dotProduct, mul_assoc] using (l j).1)⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨fun j => ∑ i, v i * P * φ (m i j) * x, (mem ..).2 ⟨(v · * P * x),
        fun i => ⟨Submodule.mem_span_singleton.1 ((hP ▸ space_keeps s h.commute) _ (Submodule.mem_span_singleton.2 ⟨v i, rfl⟩)), xx _⟩, by simp [left, xx]⟩,
        by ext; simp [f, Finset.sum_mul, Matrix.vecMul, dotProduct, mul_assoc]⟩
  have d := dim_map f (S m)
  rw [a, b, dim m, dim 0] at d
  rw [rank_image g k, h.rank, h.rank, ← mul_sub, Matrix.fromCols_map, Matrix.fromCols_map]
  exact congrArg _ (.trans (by ring) d.symm)

theorem exists_operators (t : System A) (φ : A →+* R) : ∃ P Q : R, R ∙ P = t.space φ ∧ ∀ y, y * Q = 0 ↔ y ∈ t.space φ := by
  obtain ⟨f, a, b⟩ := exists_retraction_of_fg (Module.Finite.iff_fg.1 (inferInstance : Module.Finite R (t.space φ)))
  have e (y) : y * f 1 = f y := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨f 1, 1 - f 1, le_antisymm (by simpa using a 1) fun y m => Submodule.mem_span_singleton.2 ⟨y, (e y).trans (b y m)⟩, fun y => ?_⟩
  rw [mul_sub, mul_one, e, sub_eq_zero]
  exact ⟨(· ▸ a y), fun m => (b y m).symm⟩

theorem Realises.exc (h : Realises α F c φ x) (g : Generates α s e) (k : Detects α t u) : F.r (e ≫ u) = c * exc (img (s.space φ) x) (t.space φ) := by
  obtain ⟨P, -, hP, -⟩ := exists_operators s φ
  obtain ⟨-, Q, -, hQ⟩ := exists_operators t φ
  have : t.space φ = pre ⊥ Q := by ext; simp [hQ]
  rw [this, ← relDim_img_eq_relDim_pre, relDim_bot, ← hP, img_span, img_span, realDim_span_singleton]
  refine .trans (le_antisymm (F.le_of_eq_comp (biproduct.ι (fun _ => E) ()) (biproduct.π _ ())) (F.le_of_eq_comp (biproduct.π _ ()) (biproduct.ι (fun _ => Y) ()) ?_))
    ((h.matrix g k hP hQ (1 : Matrix Unit Unit A)).trans (by simp [mrank_unique]))
  ext; simp

end GaussianCohomology.Angles
