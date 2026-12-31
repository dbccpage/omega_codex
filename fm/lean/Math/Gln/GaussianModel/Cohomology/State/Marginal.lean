import Gln.GaussianModel.Cohomology.State.Power

noncomputable section

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent Window ClassSpace Finset
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
variable {k R E B B₁ B₂ : Type} [Field k] [OpField R] [Algebra k R] [OpField E] [Algebra k E] [Ring B] [Algebra k B] [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
  {X Y Z : RamanujanBound.Variety k} [X.Projective] [Y.Projective] [Z.Projective] {m : ℕ} {W : Window X B} {W₁ : Window Y B₁} {W₂ : Window Z B₂} {μ : B →ₐ[k] E} {v : E}
  {γ : Fin m → Laurent.Sym} {C : Set Site} {ν : Power k m B →ₐ[k] E} {s t : Finset (Fin m)}

def part (γ : Fin m → Laurent.Sym) (s : Finset (Fin m)) (v : E) : E := spread γ fun i => if i ∈ s then v else 1

namespace IsPower
variable (h : IsPower μ v γ C ν)
include h

theorem lies_ite (s : Finset (Fin m)) (i) : Lies C (if i ∈ s then v else 1) := by split_ifs; exacts [h.lies, .of_fixed smul_one]

theorem lies_part (s : Finset (Fin m)) : Lies (⋃ i ∈ (s : Set (Fin m)), γ i '' C) (part γ s v) := lies_spread _ (h.lies_ite s) (by simp +contextual)

theorem norm_part (s : Finset (Fin m)) : ‖part γ s v‖ = ‖v‖ ^ #s := by simp [part, h.spread.norm (h.lies_ite s), apply_ite]

theorem part_mul (d : Disjoint s t) : part γ s v * part γ t v = part γ (s ∪ t) v :=
  (h.spread.mul (h.lies_ite s) (h.lies_ite t)).trans (congrArg _ (funext fun i => by by_cases m : i ∈ s <;> simp [m, disjoint_left.1 d]))

end IsPower

variable (W μ v W₁) in
structure Marginal (ι : B₁ →ₐ[k] Power k m B) (s : Finset (Fin m)) (F : ClassSpace Y E) : Prop where
  mem (b) : ι b ∈ Algebra.adjoin k (⋃ i ∈ s, .range (slot k (B := B) i))
  rational {R : Type} [OpField R] [Algebra k R] {ρ : Power k m B →ₐ[k] R} : (∀ i, W.Regular (ρ.comp (slot k i)) 1) → W₁.Regular (ρ.comp ι) 1
  wild {γ : Fin m → Laurent.Sym} {C : Set Site} {ν : Power k m B →ₐ[k] E} :
    IsPower μ v γ C ν → (∀ b, Lies (⋃ i ∈ (s : Set (Fin m)), γ i '' C) (ν (ι b))) ∧ W₁.Regular (ν.comp ι) (part γ s v) ∧ W₁.cl (ν.comp ι) (part γ s v) = F

theorem commute_slot {i j : Fin m} (n : i ≠ j) (a b : B) : Commute (slot k i a) (slot k j b) := (Pi.mulSingle_commute (f := fun _ => B) n a b).tprod

theorem marginal_slot (h : W.Regular μ v) (i : Fin m) : Marginal W W μ v (slot k i) {i} (W.cl μ v) where
  mem b := Algebra.subset_adjoin (Set.mem_iUnion₂_of_mem (mem_singleton_self i) ⟨b, rfl⟩)
  rational r := r i
  wild {γ C ν} p := by
    rw [p.slot, show part γ {i} v = copy k (γ i) v from .trans (congrArg (spread γ) (by grind)) (spread_single i v), regular_map, h.cl_map]
    exact ⟨fun b => by simpa only [← AlgHom.comp_apply, p.slot, coe_singleton, Set.biUnion_singleton] using! (p.lies_rep b).image (γ i), h,
      (map_of_copy (φ := .id k E) (γ i) (fun _ => rfl) _).trans (ClassSpace.map_id _)⟩

variable [Module.Finite k B₁] [Module.Finite k B₂]

theorem Marginal.prod {ι₁ ι₂ F G} (a : Marginal W W₁ μ v ι₁ s F) (b : Marginal W W₂ μ v ι₂ t G) (d : Disjoint s t) :
    ∃ ι, (∀ x y, ι (x ⊗ₜ y) = ι₁ x * ι₂ y) ∧ Marginal W (W₁.prod W₂) μ v ι (s ∪ t) (box (.sites k E) F G) := by
  have c (x y) : Commute (ι₁ x) (ι₂ y) := Algebra.commute_of_mem_adjoin_of_forall_mem_commute (b.mem y) fun _ u => .symm <|
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a.mem x) fun _ w => by
      obtain ⟨⟨i, p, _, rfl⟩, j, q, _, rfl⟩ := And.intro (Set.mem_iUnion₂.1 u) (Set.mem_iUnion₂.1 w)
      exact commute_slot (d.symm.forall_ne_finset p q) ..
  refine ⟨Algebra.TensorProduct.lift ι₁ ι₂ c, fun _ _ => rfl, fun x => ?_, fun r => ?_, fun {γ C ν} p => ?_⟩
  · exact x.inductionOn (fun x y => mul_mem (Algebra.adjoin_mono (by simp [Set.iUnion_or, Set.iUnion_union_distrib]) (a.mem x))
      (Algebra.adjoin_mono (by simp [Set.iUnion_or, Set.iUnion_union_distrib]) (b.mem y))) fun _ _ a b => by rw [map_add]; exact add_mem a b
  · simpa only [regular_prod, AlgHom.comp_assoc, Algebra.TensorProduct.lift_comp_includeLeft, Algebra.TensorProduct.lift_comp_includeRight'] using
      And.intro (a.rational r) (b.rational r)
  obtain ⟨⟨l, r, rfl⟩, l', r', rfl⟩ := And.intro (a.wild p) (b.wild p)
  rw [← p.part_mul d, coe_union, Set.biUnion_union]
  refine ⟨fun x => x.inductionOn (fun x y => ?_) fun _ _ a b => by rw [map_add, map_add]; exact (lying E _).add_mem a b,
    r.box_apart r' (fun x y => (lies_prod.2 ⟨p.lies_part s, l x⟩).apart (lies_prod.2 ⟨p.lies_part t, l' y⟩) (p.spread.disjoint (by simpa))) fun _ _ => map_mul ν _ _⟩
  rw [Algebra.TensorProduct.lift_tmul, map_mul]
  exact (lying E _).mul_mem ((l x).mono Set.subset_union_left) ((l' y).mono Set.subset_union_right)

theorem Imitable.marginals [Y.IsSmooth] {φ : R →ₒ[k] E} (h : Imitable W φ μ v) (pos : 0 < ‖v‖) {J : Type} [Finite J] {ι : J → B₁ →ₐ[k] Power k m B} {s : J → _} {F}
    (M : ∀ j, Marginal W W₁ μ v (ι j) (s j) F) (G : Finset (ClassSpace Y R)) : ∃ ρ : Power k m B →ₐ[k] R, (∀ i, W.Regular (ρ.comp (slot k i)) 1) ∧
      ∀ j, ∀ g ∈ G, ‖v‖ ^ #(s j) * chi (g * W₁.cl (ρ.comp (ι j)) 1) = chi (ClassSpace.map φ.alg g * F) := by
  have (g : ClassSpace Y R) : ∃ c > (0 : ℝ), ∀ b : Bool, ∃ T, W₁.Trial T ((if b then c else -c) • g) := by
    obtain ⟨ε, p, H⟩ := W₁.exists_trial
    obtain ⟨c, q, l⟩ := exists_pos_mul_lt p ‖g‖
    exact ⟨c, q, fun b => H R _ (by cases b <;> simpa [norm_smul, abs_of_pos q, mul_comm] using l.le)⟩
  choose c cp T H using this
  obtain ⟨ρ, γ, C, ν, p, reg, le⟩ := h m fun x : J × G × Bool => Algebra.TensorProduct.map (.id k R) (ι x.1) (T x.2.1 x.2.2)
  refine ⟨ρ, reg, fun j g mem => ?_⟩
  obtain ⟨l, r, rfl⟩ := (M j).wild p
  have ap {x : E} (l : Lies _ x) := (p.lies_part (s j)ᶜ).apart l (p.spread.disjoint (t := s j) (by simp [disjoint_compl_left]))
  obtain ⟨r', e⟩ := r.apart (fun b => ap (l b)) (ap (p.lies_part _))
  rw [show part γ (s j)ᶜ v * part γ (s j) v = spread γ fun _ => v by rw [p.part_mul disjoint_compl_left]; simp [part, union_comm]] at r' e
  have rep {N : Type} [OpField N] [Algebra k N] (P : Pairing k R N N) (ρ : Power k m B →ₐ[k] N) (T) :
      P.rep (.id k R) ρ (Algebra.TensorProduct.map (.id k R) (ι j) T) = P.rep (.id k R) (ρ.comp (ι j)) T := T.inductionOn (by simp) (by simp +contextual)
  have key (b : Bool) := le (j, ⟨g, mem⟩, b)
  simp only [rep, (commute_rep _ r'.commute _).eq, Trial.norm (H ..) _ r', e, p.norm_part, p.spread.norm fun _ => p.lies, Fin.prod_const,
    fun b => mul_one (M := R) _ ▸ map_one (Pairing.sites k R).right ▸ Trial.norm (H g b) (.sites k R) ((M j).rational reg), ← cap_map, ← ClassSpace.act.eq_def,
    act_eq_mul, pull_id, ClassSpace.map_id, map_smul, smul_apply, smul_mul_assoc, mul_smul_comm, smul_eq_mul, norm_one] at key
  rw [show ‖v‖ ^ m = ‖v‖ ^ #(s j)ᶜ * ‖v‖ ^ #(s j) by rw [← pow_add, card_compl_add_card, Fintype.card_fin]] at key
  refine mul_left_cancel₀ (mul_pos (cp g) (pow_pos pos #(s j)ᶜ)).ne' ?_
  have a := key true; have b := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at a b
  linarith

end GaussianCohomology.State
