import Gln.GaussianModel.ArthurParameters.Ramified.HeckeRepresentation
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Levi

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Soergel Matrix
variable {ι ι₁ ι₂ R X : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {C : Cartan ι} {C₁ : Cartan ι₁} {C₂ : Cartan ι₂}
  [CommRing R] [Ring X] [Algebra R X] {f : LaurentPolynomial ℤ →+* R} {B : C.Node → X} {Φ : C.AffWeyl → X}

def kl (B : C.Node → X) (w : C.AffWeyl) : X := comb B (exists_isKazhdanLusztigElement w).choose

theorem map_kl {Y : Type} [Ring Y] [Algebra R Y] (F : X →ₐ[R] Y) (w) : F (kl B w) = kl (F ∘ B) w := by
  simp [kl, comb, Finsupp.linearCombination_apply, map_finsuppSum, map_list_prod]

theorem IsHecke.kl_eq (h : IsHecke f B Φ) {c w} (k : IsKazhdanLusztigElement c w) : kl B w = comb B c := by rw [kl, h.comb_eq, h.comb_eq, (exists_isKazhdanLusztigElement w).choose_spec.unique k]

theorem kl_self {c} {w : C.AffWeyl} (h : IsKazhdanLusztigElement c w) : classOf c w = 1 :=
  sub_eq_zero.1 (LaurentPolynomial.ext fun n => by_contra fun ne => (h.lower w n (by simpa using ne)).1.false)

theorem kl_lower {c n} {y w : C.AffWeyl} (h : IsKazhdanLusztigElement c w) (ne : (classOf c y).coeff n ≠ 0) : y = w ∧ n = 0 ∨ y.length < w.length ∧ 0 < n := by
  obtain rfl | k := eq_or_ne y w
  · exact .inl ⟨rfl, (Finsupp.single_apply_ne_zero.1 (show Finsupp.single 0 (1 : ℤ) n ≠ 0 by rwa [kl_self h] at ne)).1⟩
  · exact .inr (h.lower y n (by simpa [k] using ne))

variable (C C₁ C₂) in
structure Parts where
  left : C₁.Embedding C
  right : C₂.Embedding C
  cover (j : ι) : (∃ i, left i = j) ∨ ∃ i, right i = j
  zero (i j : _) : C.A (left i) (right j) = 0

variable (C₁ C₂) in
def parts : Parts (C₁.times C₂) C₁ C₂ := ⟨⟨.inl, Sum.inl_injective, fun _ _ => rfl⟩, ⟨.inr, Sum.inr_injective, fun _ _ => rfl⟩, by simp, fun _ _ => rfl⟩

namespace Parts
variable (S : Parts C C₁ C₂) (μ : ι₁ → ℤ) (ν : ι → ℤ) (α : C₁.Root) (a : C₁.AffRoot) (w : C₁.Weyl) (y : C₁.AffWeyl) (z : C₂.AffWeyl) (s : C₁.Node)

@[simps] def symm : Parts C C₂ C₁ := ⟨S.right, S.left, fun j => (S.cover j).symm, fun i j => (C.finite.zero_comm _ _).1 (S.zero j i)⟩

@[simp] theorem symm_symm : S.symm.symm = S := rfl

def vec : (ι₁ → ℤ) →ₗ[ℤ] ι → ℤ := Fintype.linearCombination ℤ fun i => Pi.single (S.left i) 1

@[simp] theorem vec_dot : S.vec μ ⬝ᵥ ν = μ ⬝ᵥ ν ∘ S.left := by simp only [vec, Fintype.linearCombination_apply, sum_dotProduct, smul_dotProduct, single_one_dotProduct]; rfl

@[simp] theorem dot_vec : ν ⬝ᵥ S.vec μ = ν ∘ S.left ⬝ᵥ μ := by rw [dotProduct_comm, vec_dot, dotProduct_comm]

@[simp] theorem vec_left : S.vec μ ∘ S.left = μ := by ext; simp [vec, Fintype.linearCombination_apply, Pi.single_apply, S.left.injective.eq_iff]

@[simp] theorem vec_right : S.vec μ ∘ S.right = 0 := by
  have (i j : _) : S.right j ≠ S.left i := fun e => by simpa [e] using S.zero i j
  ext; simp [vec, Fintype.linearCombination_apply, this]

@[simp] theorem symm_vec (μ) : S.symm.vec μ ∘ S.left = 0 := S.symm.vec_right μ

theorem single_eq (i) : Pi.single (S.left i) 1 = S.vec (Pi.single i 1) := by simp [vec]

theorem A_eq (i) : C.A (S.left i) = S.vec (C₁.A i) := funext fun j => by
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := S.cover j
  exacts [(S.left.map_A i j).trans (congrFun (S.vec_left _) j).symm, (S.zero i j).trans (congrFun (S.vec_right _) j).symm]

theorem reg_eq : C₁.A.det • C.reg ∘ S.left = C.A.det • C₁.reg := by
  have : C₁.A *ᵥ C.reg ∘ S.left = C.A.det • 1 := funext fun i => by simpa [A_eq] using! C.A_reg (S.left i)
  simpa only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] using! congr(C₁.A.adjugate *ᵥ $this)

theorem reg_nonneg : 0 ≤ μ ⬝ᵥ C.reg ∘ S.left ↔ 0 ≤ μ ⬝ᵥ C₁.reg := by
  rw [← smul_nonneg_iff_nonneg_of_pos_left C₁.finite.det_pos, ← dotProduct_smul, reg_eq, dotProduct_smul, smul_nonneg_iff_nonneg_of_pos_left C.finite.det_pos]

theorem exists_weyl : ∃ v : C.Weyl, ∀ ν, v.wt ν = ν + S.vec (w.wt (ν ∘ S.left) - ν ∘ S.left) := by
  refine Weyl.induction ⟨1, by simp⟩ (fun i w ⟨v, e⟩ => ⟨C.s (S.left i) * v, fun ν => ?_⟩) w
  simp [Root.refl_wt, e, single_eq, A_eq, -zsmul_eq_mul, -dotProduct_single]; module

def weyl : C₁.Weyl →* C.Weyl := .mk' (fun w => (S.exists_weyl w).choose) fun _ _ => Weyl.ext fun ν => by
  rw [Weyl.mul_wt, (S.exists_weyl _).choose_spec, (S.exists_weyl _).choose_spec, (S.exists_weyl _).choose_spec]; simp [Pi.add_comp, Pi.sub_comp]; abel

theorem weyl_wt : (S.weyl w).wt ν = ν + S.vec (w.wt (ν ∘ S.left) - ν ∘ S.left) := (S.exists_weyl w).choose_spec ν

@[simp] theorem weyl_co : (S.weyl w).co (S.vec μ) = S.vec (w.co μ) := dotProduct_eq _ _ fun ν => by
  simp [dotProduct_comm _ ν, Weyl.dot_co, ← map_inv, weyl_wt, Pi.add_comp, Pi.sub_comp, -vec_dot]

theorem exists_root : ∃ β : C.Root, β.wt = S.vec α.wt ∧ β.co = S.vec α.co := by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  exact ⟨S.weyl w • C.simple (S.left i), by simp [weyl_wt, A_eq, single_eq]⟩

def root : C.Root := (S.exists_root α).choose

@[simp] theorem root_wt : (S.root α).wt = S.vec α.wt := (S.exists_root α).choose_spec.1

@[simp] theorem root_co : (S.root α).co = S.vec α.co := (S.exists_root α).choose_spec.2

@[simp] theorem root_simple (i) : S.root (C₁.simple i) = C.simple (S.left i) := Root.wt_injective (by simp [A_eq])

@[simp] theorem root_neg : S.root (-α) = -S.root α := Root.wt_injective (by simp)

@[simp] theorem root_smul : S.root (w • α) = S.weyl w • S.root α := Root.wt_injective (by simp [weyl_wt])

@[simp] theorem symm_smul (w) : S.symm.weyl w • S.root α = S.root α := Root.wt_injective (by simp [weyl_wt])

@[simp] theorem weyl_refl : S.weyl α.refl = (S.root α).refl := Weyl.ext (by simp [weyl_wt, Root.refl_wt, -zsmul_eq_mul, sub_eq_add_neg])

theorem root_cases (β : C.Root) : (∃ α, S.root α = β) ∨ ∃ α, S.symm.root α = β := by
  refine Root.induction (fun j => (S.cover j).imp (fun ⟨i, e⟩ => ⟨C₁.simple i, by simp [e]⟩) fun ⟨i, e⟩ => ⟨C₂.simple i, by simp [e]⟩) ?_ β
  rintro j _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;> obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := S.cover j
  exacts [.inl ⟨C₁.s i • α, by simp⟩, .inl ⟨α, by simpa using (S.symm_smul α (C₂.s i)).symm⟩, .inr ⟨α, by simpa using (S.symm.symm_smul α (C₁.s i)).symm⟩,
    .inr ⟨C₂.s i • α, by simp⟩]

@[simp] theorem root_pos : (S.root α).Pos ↔ α.Pos := by
  rw [Root.pos_iff_co, Root.pos_iff_co, root_co]
  exact ⟨fun h => S.vec_left α.co ▸ fun _ => h _, fun h => Finset.sum_nonneg fun i _ => smul_nonneg (h i) (Pi.single_nonneg.2 zero_le_one)⟩

theorem vec_cone (m : μ ∈ C₁.cone) : S.vec μ ∈ C.cone := by
  obtain ⟨c, p, rfl⟩ := m
  simp only [vecMul_eq_sum, map_sum, map_smul, ← A_eq]
  exact sum_mem fun i _ => zsmul_mem_cone (C.A_mem_cone _) (p i)

theorem comp_cone (m : ν ∈ C.cone) : ν ∘ S.left ∈ C₁.cone := by
  obtain ⟨c, p, rfl⟩ := m
  change LinearMap.funLeft ℤ ℤ S.left (c ᵥ* C.A) ∈ C₁.cone
  simp only [vecMul_eq_sum, map_sum, map_smul]
  refine sum_mem fun j _ => zsmul_mem_cone (?_ : C.A j ∘ S.left ∈ _) (p j)
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := S.cover j
  exacts [by simpa [A_eq] using C₁.A_mem_cone i, by simp [show C.A (S.right i) = _ from S.symm.A_eq i]]

theorem isHighest : (S.root α).IsHighest ↔ α.IsHighest := by
  refine ⟨fun h β m => Root.wt_injective (by simpa using congr($(h (S.root β) (by simpa using S.vec_cone _ m)).wt ∘ S.left)), fun h β m => ?_⟩
  obtain ⟨β, rfl⟩ | ⟨β, rfl⟩ := S.root_cases β <;> have := S.comp_cone _ m <;> simp [Pi.sub_comp] at this
  · rw [h β this]
  · exact (lt_asymm h.pos (by simpa using cone_pos C₁.A_reg_pos this (by simpa using α.wt_ne_zero))).elim

def aff : C₁.AffWeyl →* C.AffWeyl := .mk' (fun y => ⟨S.vec y.shift, S.weyl y.lin⟩) fun _ _ => by ext1 <;> simp

@[simps] def wall : C.AffRoot := ⟨S.root a.root, a.level⟩

def node : C₁.Node → C.Node := Sum.map S.left fun θ => ⟨S.root θ, (S.isHighest _).2 θ.2⟩

theorem node_cases (s : C.Node) : (∃ t, S.node t = s) ∨ ∃ t, S.symm.node t = s := by
  obtain j | ⟨θ, h⟩ := s
  · exact (S.cover j).imp (fun ⟨i, e⟩ => ⟨.inl i, e ▸ rfl⟩) fun ⟨i, e⟩ => ⟨.inl i, e ▸ rfl⟩
  obtain ⟨α, rfl⟩ | ⟨α, rfl⟩ := S.root_cases θ
  exacts [.inl ⟨.inr ⟨α, (isHighest ..).1 h⟩, rfl⟩, .inr ⟨.inr ⟨α, (isHighest ..).1 h⟩, rfl⟩]

@[simp] theorem node_aff : (S.node s).aff = S.wall s.aff := by cases s <;> simp [node, Node.aff, wall]

@[simp] theorem wall_pos : (S.wall a).Pos ↔ a.Pos := by simp [AffRoot.Pos]

@[simp] theorem wall_refl : (S.wall a).refl = S.aff a.refl := by ext1 <;> simp [aff, -zsmul_eq_mul]

@[simp] theorem aff_smul : S.aff y • S.wall a = S.wall (y • a) := by ext1 <;> simp [aff, weyl_wt]

@[simp] theorem symm_aff_smul : S.symm.aff z • S.wall a = S.wall a := by ext1 <;> simp [aff, weyl_wt]

theorem commute : S.symm.aff z * S.aff y = S.aff y * S.symm.aff z :=
  AffWeyl.induction (by simp) (fun y s _ h => map_mul S.aff .. ▸ Commute.mul_right h
    (eq_mul_inv_iff_mul_eq.1 (by simpa using AffRoot.refl_smul (S.wall s.aff) (S.symm.aff z))).symm) y

theorem length_eq : (S.aff y * S.symm.aff z).length = y.length + z.length := by
  refine AffWeyl.induction ?_ (fun z s p h => ?_) z
  · refine AffWeyl.induction (by simp) (fun y s p h => ?_) y
    simpa [Node.refl, AffWeyl.length_up p, show (S.aff y).length = y.length by simpa using h] using AffWeyl.length_up (w := S.aff y) (s := S.node s) (by simpa)
  have (a : _) : S.aff y • S.symm.wall a = S.symm.wall a := S.symm.symm_aff_smul a y
  simpa [Node.refl, AffWeyl.length_up p, h, mul_assoc, add_assoc] using AffWeyl.length_up (w := S.aff y * S.symm.aff z) (s := S.symm.node s) (by simpa [mul_smul, this])

theorem exists_eq (w : C.AffWeyl) : ∃ y z, S.aff y * S.symm.aff z = w := by
  refine AffWeyl.induction ⟨1, 1, by simp⟩ ?_ w
  rintro _ s - ⟨y, z, rfl⟩
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := S.node_cases s
  exacts [⟨y * t.refl, z, by simp [mul_assoc, S.commute, Node.refl]⟩, ⟨y, z * t.refl, by simp [mul_assoc, Node.refl]⟩]

theorem mul_inj {y y' z z'} : S.aff y * S.symm.aff z = S.aff y' * S.symm.aff z' ↔ y = y' ∧ z = z' := by
  rw [← inv_mul_eq_iff_eq_mul, ← mul_inv_eq_one, ← mul_assoc, mul_assoc, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← AffWeyl.length_eq_zero, length_eq]
  simp [inv_mul_eq_one, mul_inv_eq_one, eq_comm (a := y)]

theorem kazhdanLusztigWordProduct_append {u' p} (h : ∀ y, kazhdanLusztigWordProduct u' (S.aff y * S.symm.aff z) = kazhdanLusztigWordProduct [] y * p) (u y) : kazhdanLusztigWordProduct (List.map S.node u ++ u') (S.aff y * S.symm.aff z) = kazhdanLusztigWordProduct u y * p := by
  induction u generalizing y with
  | nil => exact h y
  | cons s u ih =>
    have : rise (S.node s) (S.aff y * S.symm.aff z) = rise s y := by
      unfold rise; rw [node_aff, _root_.mul_inv_rev, mul_smul, ← map_inv, ← map_inv, aff_smul, symm_aff_smul, wall_pos]
    simp [kazhdanLusztigWordProduct, coe_mulC, onLeft_apply, Node.refl, this, ← mul_assoc, ← map_mul, ih, add_mul, -LaurentPolynomial.T_mul]

variable {y z} in
theorem kl_mul (h : IsHecke f B Φ) : kl B (S.aff y * S.symm.aff z) = kl (B ∘ S.node) y * kl (B ∘ S.symm.node) z := by
  classical
  have (a b : _) : ∃ c, comb B c = comb (B ∘ S.node) a * comb (B ∘ S.symm.node) b ∧ (∀ w ∈ c.support, ∃ u ∈ a.support, ∃ u' ∈ b.support, w.length = u.length + u'.length) ∧
      ∀ y z, classOf c (S.aff y * S.symm.aff z) = classOf a y * classOf b z := by
    refine ⟨∑ u ∈ a.support, ∑ u' ∈ b.support, .single (u.map S.node ++ u'.map S.symm.node) (a u * b u'), ?_, fun w m => ?_, fun y z => ?_⟩
    · simp only [map_sum, comb_single]; simp [comb, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum, -zsmul_eq_mul, smul_smul, mul_comm]
    · obtain ⟨u, p, m⟩ := Finsupp.mem_support_finsetSum _ m
      obtain ⟨u', q, m⟩ := Finsupp.mem_support_finsetSum _ m
      exact ⟨u, p, u', q, by simp [((Finsupp.mem_support_single ..).1 m).1]⟩
    have (u' : _) := S.kazhdanLusztigWordProduct_append z (u' := u'.map S.symm.node) (p := kazhdanLusztigWordProduct u' z) fun y => by
      simpa [S.commute, mul_comm] using S.symm.kazhdanLusztigWordProduct_append y (u' := []) (p := kazhdanLusztigWordProduct [] y) (fun z => by
        simp [S.commute, kazhdanLusztigWordProduct, Finsupp.single_apply, show 1 = S.aff y * S.symm.aff z ↔ 1 = y ∧ 1 = z by simp [← S.mul_inj], ite_and]) u' z
    simp only [classOf, map_sum, Finsupp.linearCombination_single]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum, this, mul_mul_mul_comm]
  obtain ⟨c, e, supp, val⟩ := this (exists_isKazhdanLusztigElement y).choose (exists_isKazhdanLusztigElement z).choose
  have a := (exists_isKazhdanLusztigElement y).choose_spec; have b := (exists_isKazhdanLusztigElement z).choose_spec
  refine (h.kl_eq ⟨fun w m => ?_, fun w n ne => ?_⟩).trans e
  · obtain ⟨u, p, u', q, _⟩ := supp w m
    have := a.parity u p; have := b.parity u' q; rw [length_eq]; omega
  obtain ⟨y', z', rfl⟩ := S.exists_eq w
  simp only [Finsupp.sub_apply, val, Finsupp.single_apply, mul_inj, length_eq] at ne ⊢
  split_ifs at ne with k
  · simp [← k.1, ← k.2, kl_self a, kl_self b] at ne
  rw [sub_zero, AddMonoidAlgebra.coeff_mul_apply_left] at ne
  obtain ⟨j, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have p := kl_lower a (left_ne_zero_of_mul ne); have q := kl_lower b (right_ne_zero_of_mul ne)
  clear * - p q k; grind

variable {y} in
theorem kl_aff (h : IsHecke f B Φ) : kl B (S.aff y) = kl (B ∘ S.node) y := by
  have k : IsHecke f (B ∘ S.symm.node) (Φ ∘ S.symm.aff) :=
    ⟨fun _ => h.sq _, by simp [h.one], fun {w s} p => by simpa [Node.refl] using h.up (w := S.symm.aff w) (s := S.symm.node s) (by simpa)⟩
  simpa [k.kl_eq (c := .single [] 1) (w := 1) ⟨by simp, by simp [classOf, kazhdanLusztigWordProduct]⟩] using S.kl_mul (y := y) (z := 1) h

theorem hecke_comm (h : IsHecke f B Φ) (s t) : Commute (B (S.node s)) (B (S.symm.node t)) := by
  have one (s) : B s = Φ s.refl + f (.T 1) • 1 := by simp [show Φ s.refl = _ by simpa [h.one] using h.up (w := 1) (s := s) (by simp)]
  have a := h.up (w := S.symm.aff t.refl) (s := S.node s) (by simp)
  have b := h.up (w := S.symm.symm.aff s.refl) (s := S.symm.node t) (by simp [-symm_symm])
  simp [one, Node.refl, S.commute] at a b
  simp only [one, Node.refl, node_aff, wall_refl]
  exact .add_left (.add_right (b.symm.trans a) (.smul_right (.one_right _) _)) (.smul_left (.one_left _) _)

end Parts

def Full (w : C.AffWeyl) : Prop := ∀ u : List C.Node, (u.map Node.refl).prod = w → ∀ s, s ∈ u

theorem Full.mem (S : Parts C C₁ C₂) {y z} (h : Full y) {u : List C.Node} (e : (u.map Node.refl).prod = S.aff y * S.symm.aff z) (s) : S.node s ∈ u := by
  obtain ⟨l, z', k, m⟩ : ∃ (l : List C₁.Node) (z : _), (u.map Node.refl).prod = S.aff (l.map Node.refl).prod * S.symm.aff z ∧ ∀ s ∈ l, S.node s ∈ u := by
    refine u.rec ⟨[], 1, by simp⟩ fun s u ⟨l, z, k, m⟩ => ?_
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := S.node_cases s
    exacts [⟨t :: l, z, by simp +contextual [k, m, Node.refl, mul_assoc]⟩, ⟨l, t.refl * z, by simp +contextual [k, m, Node.refl, ← mul_assoc, S.commute]⟩]
  exact m s (h l (S.mul_inj.1 (k.symm.trans e)).1 s)

theorem Full.mul (S : Parts C C₁ C₂) {y z} (p : Full y) (q : Full z) : Full (S.aff y * S.symm.aff z) := fun u e s => by
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := S.node_cases s
  exacts [p.mem S e t, q.mem S.symm (e.trans (S.commute ..).symm) t]

theorem rank_times (p : ∀ i, ∃ j ≠ i, C₁.A i j ≠ 0) (q : ∀ i, ∃ j ≠ i, C₂.A i j ≠ 0) : ∀ i, ∃ j ≠ i, (C₁.times C₂).A i j ≠ 0
  | .inl i => have ⟨j, ne, h⟩ := p i; ⟨.inl j, by simpa, h⟩
  | .inr i => have ⟨j, ne, h⟩ := q i; ⟨.inr j, by simpa, h⟩

variable (C) in
def Connected : Prop := ∀ p : ι → Prop, (∀ i j, p i → ¬p j → C.A i j = 0) → ∀ i j, p i → p j

theorem Connected.co_pos (h : Connected C) {θ : C.Root} (top : θ.IsHighest) (i) : 0 < θ.co i := by
  have p := Root.pos_iff_co.1 top.pos
  refine (p i).lt_of_ne' fun e => θ.co_ne_zero (funext fun j => h (θ.co · = 0) (fun i j (e : _ = _) ne => ?_) i j e)
  have le (j) (_ : j ∈ Finset.univ) : C.A i j * θ.co j ≤ 0 := by
    obtain rfl | k := eq_or_ne i j
    exacts [by simp [e], mul_nonpos_of_nonpos_of_nonneg (C.finite.offDiag_nonpos _ _ k) (p j)]
  exact (mul_eq_zero_iff_right ne).1 ((Finset.sum_eq_zero_iff_of_nonpos le).1 ((Finset.sum_nonpos le).antisymm (top.nonneg (simple_pos i))) j (Finset.mem_univ _))

theorem Connected.highest_eq (h : Connected C) {θ β : C.Root} (a : θ.IsHighest) (b : β.IsHighest) : β = θ := by_contra fun ne => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 β.wt_ne_zero
  have p (i) : 0 ≤ β.wt i := not_lt.1 fun l => (b.nonneg (simple_pos i)).not_gt (by simpa using Root.pairing_pos (α := -β) (β := C.simple i) (by simpa))
  have : β.wt ⬝ᵥ θ.co = 1 := (a.le_one ne).antisymm (Int.add_one_le_of_lt (a := 0) (Finset.sum_pos' (fun j _ => mul_nonneg (p j) (h.co_pos a j).le)
    ⟨i, Finset.mem_univ _, mul_pos ((p i).lt_of_ne' n) (h.co_pos a i)⟩))
  by_cases k : (θ.refl • β).Pos
  exacts [ne (a _ (by simpa [Root.refl_wt, this] using k.mem_cone)), ne (b _ (by simpa [Root.refl_wt, this] using (Root.neg_pos.2 k).mem_cone)).symm]

theorem Connected.length_le (h : Connected C) {u : List C.Node} {s} (no : s ∉ u) : (u.map Node.refl).prod.length ≤ Nat.card C.Root := by
  obtain ⟨k, ν, ne, fix⟩ : ∃ (k : ℤ) (ν : ι → ℤ), k ≠ 0 ∧ ∀ t ≠ s, k * t.aff.level = t.aff.root.wt ⬝ᵥ ν := by
    obtain i | θ := s; swap
    · exact ⟨1, 0, one_ne_zero, Sum.rec (by simp [Node.aff]) fun β ne => (ne (congrArg _ (Subtype.ext (h.highest_eq θ.2 β.2)))).elim⟩
    obtain ⟨θ, top, -⟩ := (C.simple i).exists_highest
    obtain ⟨c, e, sign⟩ := θ.exists_coeff
    have : C.A *ᵥ C.A.adjugate *ᵥ Pi.single i 1 = C.A.det • Pi.single i 1 := by rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    refine ⟨-(c i * C.A.det), C.A.adjugate *ᵥ Pi.single i 1, neg_ne_zero.2 (mul_pos ((sign i).2.2 (h.co_pos top i)) C.finite.det_pos).ne', Sum.rec (fun j ne => ?_) fun β _ => ?_⟩
    · exact .symm ((congrFun this j).trans (by simp [Node.aff, show j ≠ i by simpa using ne]))
    simp only [Node.aff, h.highest_eq top β.2, Root.neg_wt, neg_dotProduct, e, ← dotProduct_mulVec, this, dotProduct_smul]; simp [mul_comm]
  have : ∀ a ∈ (u.map Node.refl).prod.inversions, k * a.level = a.root.wt ⬝ᵥ ν := by
    induction u using List.reverseRecOn with
    | nil => simp [AffWeyl.inversions]
    | append_singleton u t ih =>
      replace fix := fix t (by grind)
      refine fun a m => (eq_or_ne a t.aff).elim (· ▸ fix) fun n => ?_
      have := ih (by grind) _ ⟨t.smul_pos a m.1 n, by simpa [mul_smul] using m.2⟩
      rw [AffRoot.refl_level, AffRoot.smul_root, Root.smul_wt, AffRoot.refl_lin, Root.refl_wt, sub_dotProduct, smul_dotProduct, smul_eq_mul] at this
      linear_combination this + a.root.wt ⬝ᵥ t.aff.root.co * fix
  exact Nat.card_le_card_of_injective (·.1.root) fun a b (e : a.1.root = b.1.root) => Subtype.ext (AffRoot.ext e (mul_left_cancel₀ ne (by rw [this _ a.2, this _ b.2, e])))

end ArthurParameters.Ramified
