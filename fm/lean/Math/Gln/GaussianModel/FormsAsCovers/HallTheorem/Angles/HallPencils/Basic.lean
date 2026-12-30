import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.RingActionRanks
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits RamanujanBound Finset
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField Lies exists_lies)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {F : Type} [OpField F] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rank_comp_act {M : Type*} [Category M] [Abelian M] [SemiLength M] {X Y : M} {ρ : F →+* End X} {ρ' : F →+* End Y} {f : X ⟶ Y}
    (h : ∀ x, act ρ x ≫ f = f ≫ act ρ' x) (x : F) : rank (f ≫ act ρ' x) = rank f * ‖x‖ := by
  simpa using rank_unique (r := fun x => rank (f ≫ act ρ' x)) (fun x y => by simpa [reassoc_of% h y] using rank_comp_le_right (act ρ y) (f ≫ act ρ' x))
    (fun x y => by simpa using rank_comp_le_left (f ≫ act ρ' y) (act ρ' x)) (fun {p q} a b c d => by
      rw [map_add, Preadditive.comp_add]; apply rank_add_of_orthogonal (act ρ p) (act ρ' q) <;> simp [reassoc_of% h p, a, b, d]) x

theorem exists_commuting {α : Type} [Countable α] (y : α → F) : ∃ m : F →+* F, ∀ x a, y a * m x = m x * y a := by
  obtain ⟨S, c, l⟩ := exists_lies y
  obtain ⟨g, e⟩ := Site.exists_extend c (GaussianFoundations.TestsBoundedBy.even).injective.injOn
  refine ⟨(MulSemiringAction.toRingHom _ F g⁻¹).comp (copyAlong GaussianFoundations.TestsBoundedBy.odd), fun x a =>
    ((l.apply a).apart ((lies_copyAlong _ x).image g⁻¹) (Set.disjoint_right.2 ?_)).commute⟩
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ n
  simpa using (e _ n).symm.trans (g.apply_symm_apply _)

variable (F) in
def action (V : Type 1) [Category.{0} V] [Abelian V] [SemiLength V] [h : Acts F V] : Action F h.T.toFunctor := ⟨h.ρ, h.natural⟩

structure IsNormal {R : Type*} [Ring R] (e : R) (y : ι → R) : Prop where
  idem : e * e = e
  mul (i) : e * y i = y i

section
variable {V : Type 1} [Category.{0} V] [Abelian V] [SemiLength V] [h : Acts F V] {X Y : V}

@[simp] theorem rank_tens (f : X ⟶ Y) (x : F) : rank ((action F V).tens f x) = ‖x‖ * rank f :=
  (rank_comp_act (h.natural f) x).trans (by rw [rank_map, one_mul, mul_comm])

theorem Model.corank_eq (y : Model F ι) (A : Pencil ι V) : y.corank A = ‖y.1‖ * len A.tgt - rank ((action F V).mat (y.1 * y.2 ·) A.map) := rfl

theorem Model.abs_corank_le (y : Model F ι) (A : Pencil ι V) : |y.corank A| ≤ len A.tgt :=
  abs_sub_le_of_nonneg_of_le (mul_nonneg (norm_nonneg _) (len_nonneg _)) (mul_le_of_le_one_left (len_nonneg _) (GaussianFoundations.Laurent.rank_le_one _)) (rank_nonneg _)
    ((rank_le_tgt _).trans (by rw [len_obj h.T.toFunctor, one_mul]))

theorem Model.corank_join (z : Model F (ι ⊕ κ)) (A : Pencil ι V) (s : κ → (X ⟶ A.tgt)) : z.corank (A.join s) =
    ‖z.1‖ * len A.tgt - rank (biprod.desc ((action F V).mat (fun i => z.1 * z.2 (.inl i)) A.map) ((action F V).mat (fun k => z.1 * z.2 (.inr k)) s)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts h.T.toFunctor
  rw [corank_eq, ← rank_epi_comp (h.T.mapBiprod A.src X).inv, Functor.mapBiprod_inv]; congr 2
  ext <;> simp [Action.mat, Preadditive.comp_sum, ← (action F V).tens_one]

theorem IsNormal.gain {y : Model F ι} (n : IsNormal y.1 y.2) (A : Pencil ι V) (u : X ⟶ A.tgt) : A.gain y.corank u = (action F V).gain y.1 y.2 A.map u := by
  let a := action F V
  have h₁ := rank_desc_split (e := a.tens (𝟙 _) y.1) (d := a.tens (𝟙 _) y.1) (m := a.mat y.2 A.map) (h := a.tens u 1) (by simp [n.idem])
    (by simp [Action.mat, Preadditive.sum_comp, n.mul]) (by simp)
  rw [show a.tens u 1 ≫ (𝟙 _ - a.tens (𝟙 _) y.1) = a.tens u (1 - y.1) by simp, rank_biprod_desc, rank_biprod_desc, rankMod_comm] at h₁
  have h₂ : rankMod (a.tens u 1) (a.mat y.2 A.map) = rank (a.mat y.2 (A.quot u).map) := by
    rw [a.tens_one, rankMod_map, ← a.tens_one]; simp [Action.mat, Preadditive.sum_comp]
  rw [h₂] at h₁
  simp [-map_sub, a, Pencil.gain, Action.gain, Model.corank_eq, n.mul, len_cokernel, GaussianFoundations.Laurent.rank_one_sub n.idem] at h₁ ⊢; linarith

theorem IsNormal.gain_desc {y : Model F ι} (n : IsNormal y.1 y.2) (A : Pencil ι V) (u : Fin 1 → (X ⟶ A.tgt)) :
    A.gain y.corank (biproduct.desc u) = (action F V).gain y.1 y.2 A.map (u 0) := by
  rw [n.gain, eq_comm, Action.gain, rankMod, ← rank_epi_comp (h.T.map (biproduct.π (fun _ : Fin 1 => X) 0))]
  simp [Action.gain, rankMod, biproduct.desc_eq, Action.tens_apply]

theorem tens_smul [Algebra ℚ F] [Linear ℚ V] (q : ℚ) (f : X ⟶ Y) (x : F) : (action F V).tens (q • f) x = (action F V).tens f (q • x) := by
  have : h.T.map (q • 𝟙 Y) = act (h.ρ Y) (algebraMap ℚ F q) :=
    congr($(Subsingleton.elim (mapAction (algebraMap ℚ (End Y)) h.T.toFunctor) ((h.ρ Y).comp (algebraMap ℚ F))) q)
  simpa [Algebra.smul_def] using (action F V).tens f x ≫= ((action F V).tens_one _).trans (this.trans ((action F V).tens_id _).symm)

theorem rank_matrix {P Q μ : Type} [Fintype P] [Fintype Q] [Fintype μ] [DecidableEq μ] {E : μ → μ → F} (u : IsUnits E) (o : μ) (s : P ↪ μ) (t : Q ↪ μ)
    (c : P → Q → (X ⟶ Y)) : rank (biproduct.matrix c) = Fintype.card μ * rank (∑ p, ∑ q, (action F V).tens (c p q) (E (t q) (s p))) := by
  classical
  let a := action F V
  have := u.norm_corner (fun _ _ => Commute.one_right _) o
  rw [mul_one, norm_one] at this
  refine .trans (by rw [rank_tens, ← mul_assoc, this, one_mul]) (congrArg (Fintype.card μ * · : ℝ → ℝ) (?_ : rank (a.tens (biproduct.matrix c) (E o o)) = _))
  refine le_antisymm (le_of_eq_of_le (congrArg _ ?_) (rank_comp_comp_le (∑ p, a.tens (biproduct.π _ p) (E (s p) o)) _ (∑ q, a.tens (biproduct.ι (fun _ => Y) q) (E o (t q)))))
    (le_of_eq_of_le (congrArg _ ?_) (rank_comp_comp_le (∑ p, a.tens (biproduct.ι (fun _ => X) p) (E o (s p))) _ (∑ q, a.tens (biproduct.π _ q) (E (t q) o))))
  · rw [show biproduct.matrix c = ∑ p, ∑ q, biproduct.π _ p ≫ c p q ≫ biproduct.ι (fun _ => Y) q by
      simp [biproduct.matrix, biproduct.desc_eq, biproduct.lift_eq, Preadditive.comp_sum]]
    simp only [Preadditive.sum_comp]; simp [a, Preadditive.comp_sum, u.mul, apply_ite ((action F V).tens _), comp_ite]
  · simp only [Preadditive.sum_comp]; simp [a, Preadditive.comp_sum, u.mul]

end

namespace Model

variable {J : Type 1} (V : J → Type 1) [∀ j, Category.{0} (V j)] [∀ j, Abelian (V j)] [∀ j, SemiLength (V j)] [∀ j, Acts F (V j)]

theorem exists_normal (y : Model F ι) : ∃ z : Model F ι, IsNormal z.1 z.2 ∧ ∀ j (A : Pencil ι (V j)), y.corank A = z.corank A := by
  obtain ⟨x, e⟩ := OpField.regular y.1
  exact ⟨(y.1 * x, (y.1 * y.2 ·)), ⟨by simp [← mul_assoc, e], by simp [← mul_assoc, e]⟩, by simp [corank_eq, ← mul_assoc, e, GaussianFoundations.Laurent.rank_mul_quasi e]⟩

theorem exists_mix (y x : Model F ι) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    ∃ z : Model F ι, ∀ j (A : Pencil ι (V j)), z.corank A = t * y.corank A + (1 - t) * x.corank A := by
  obtain ⟨m, c⟩ := exists_commuting fun p : Bool × Option ι => p.2.elim (cond p.1 y x).1 (cond p.1 y x).2
  obtain ⟨p, i, rfl⟩ := GaussianFoundations.Laurent.exists_idempotent (R := F) lo hi
  rw [← GaussianFoundations.Laurent.rank_one_sub i]
  obtain ⟨i', o, o'⟩ : (1 - p) * (1 - p) = 1 - p ∧ p * (1 - p) = 0 ∧ (1 - p) * p = 0 := by simp [mul_sub, sub_mul, i]
  generalize 1 - p = q at *
  have d (r a z) := Commute.left_comm (c r a) z
  simp [Option.forall] at c d
  have mm (a b z) : m a * (m b * z) = m (a * b) * z := by simp [mul_assoc]
  have scale (j) {ι : Type} [Fintype ι] {X Y : V j} (f : ι → (X ⟶ Y)) (y : ι → F) (c : ∀ r i, y i * m r = m r * y i) (r) :
      rank ((action F _).mat (m r * y ·) f) = rank ((action F _).mat y f) * ‖r‖ := by
    have k (X : V j) (r) : act (((action F _).ρ X).comp m) r = (action F _).tens (𝟙 X) (m r) := ((action F _).tens_id _).symm
    rw [← rank_comp_act (ρ := ((action F _).ρ X).comp m) (ρ' := ((action F _).ρ Y).comp m)] <;> simp [k, Action.mat, Preadditive.sum_comp, Preadditive.comp_sum, c]
  have norm {e : F} (c : ∀ r, e * m r = m r * e) (r) : ‖m r * e‖ = ‖e‖ * ‖r‖ := by
    simpa using rank_unique (r := fun r => ‖m r * e‖) (fun a b => by rw [map_mul, mul_assoc, ← c b, ← mul_assoc]; apply IsRank.left)
      (fun a b => by rw [map_mul, mul_assoc]; apply IsRank.right) (fun {p q} a _ b d => by
        rw [map_add, add_mul]; apply IsRank.split (e := m p) <;> simp [mul_assoc, c, mm, a, b, d]) r
  refine ⟨(m p * y.1 + m q * x.1, fun i => m p * y.2 i + m q * x.2 i), fun j A => ?_⟩
  simp only [corank_eq]
  rw [show (action F _).mat _ A.map = (action F _).mat (fun i => m p * (y.1 * y.2 i)) A.map + (action F _).mat (fun i => m q * (x.1 * x.2 i)) A.map by
      simp [-map_mul, Action.mat, mul_add, add_mul, mul_assoc, d, mm, i, i', o, o', sum_add_distrib],
    rank_add_of_orthogonal ((action F _).tens (𝟙 _) (m p)) ((action F _).tens (𝟙 _) (m q)), scale j _ _ _ p, scale j _ _ _ q, IsRank.split (e := m p), norm, norm]
  · ring
  all_goals simp [-map_mul, Action.mat, Preadditive.sum_comp, Preadditive.comp_sum, mul_assoc, c, d, mm, i, i', o, o']

theorem exists_quot (z : Model F (ι ⊕ Unit)) : ∃ y : Model F ι, ∀ j (A : Pencil ι (V j)), y.corank A = z.corank (A.join fun _ => 𝟙 _) := by
  obtain ⟨⟨e, z⟩, n, same⟩ := z.exists_normal V
  obtain ⟨i, l⟩ : IsNormal e z := n
  obtain ⟨w, r⟩ := OpField.regular (z (.inr ()))
  have k : z (.inr ()) * (w * e) * z (.inr ()) = z (.inr ()) := by simpa [mul_assoc, l] using r
  refine ⟨(e - z (.inr ()) * (w * e), z ∘ .inl), fun j A => ?_⟩
  let a := action F (V j)
  rw [same, corank_join, corank_eq, rank_biprod_desc, rankMod_comm]; dsimp only
  rw [IsRank.sub_idem (by rw [← mul_assoc, k]) (by simp [mul_assoc, i]) (by rw [← mul_assoc, l]), GaussianFoundations.Laurent.rank_mul_quasi k]
  have (h : _ ⟶ _) : rank (h ≫ a.tens (𝟙 A.tgt) (1 - z (.inr ()) * (w * e))) = rankMod (Y := (Acts.T (F := F)).obj A.src) (a.tens (𝟙 _) (z (.inr ()))) h := by
    refine (rank_le_rankMod (by simp [k]) h).antisymm (le_of_eq_of_le (congrArg rank ?_) (rank_comp_le_left _ (cokernel.π (a.tens (𝟙 _) (z (.inr ()))))))
    rw [map_sub, show a.tens (𝟙 A.tgt) (z (.inr ()) * (w * e)) = a.tens (𝟙 _) (w * e) ≫ a.tens (𝟙 _) (z (.inr ())) by simp]; simp [-Action.tens_comp, a.tens_one]
  have := this (a.mat (z ∘ .inl) A.map)
  simp [a, Action.mat, Preadditive.sum_comp, sub_mul, l] at this ⊢; linarith

variable [Algebra ℚ F] [∀ j, Linear ℚ (V j)]

variable (F) in
theorem exists_ordinary (y : Rep ι) : ∃ z : Model F ι, ∀ j (A : Pencil ι (V j)), (y.size + 1) * z.corank A = y.corank A := by
  classical
  obtain ⟨E, -, u, -⟩ := exists_units (Option (y.P ⊕ y.Q)) F Set.countable_empty
  let s : y.P ↪ Option (y.P ⊕ y.Q) := .trans .inl .some
  let t : y.Q ↪ Option (y.P ⊕ y.Q) := .trans .inr .some
  have card : (y.size + 1 : ℝ) = Fintype.card (Option (y.P ⊕ y.Q)) := by simp [Rep.size]
  have norm (I : Finset y.Q) : (y.size + 1) * ‖∑ q ∈ I, E (t q) (t q)‖ = #I := by
    induction I using Finset.induction with
    | empty => simp
    | insert q I n k =>
      have := u.norm_corner (fun _ _ => Commute.one_right _) (t q)
      rw [mul_one, ← card] at this
      rw [sum_insert n, IsRank.split (e := E (t q) (t q)), mul_add, k, this, add_comm] <;> simp [mul_sum, sum_mul, u.mul, n]
  refine ⟨(∑ q, E (t q) (t q), fun i => ∑ p, ∑ q, y.mat i p q • E (t q) (s p)), fun j A => ?_⟩
  rw [corank_eq, mul_sub, ← mul_assoc, norm, Rep.corank, len_cokernel, kron, rank_matrix u none s t, card]; congr 1
  · simp
  congr 2; simp only [Action.mat, mul_sum]; simp [sum_mul, u.mul, tens_smul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm

theorem exists_subst (y : Model F ι) (m : ι → κ → ℚ) :
    ∃ z : Model F κ, ∀ j (A : Pencil κ (V j)), z.corank A = y.corank ⟨A.src, A.tgt, fun i => ∑ k, m i k • A.map k⟩ :=
  ⟨(y.1, fun k => ∑ i, m i k • y.2 i), fun j A => by simp [corank_eq, Action.mat, mul_sum, tens_smul]; rw [sum_comm]⟩

end Model

end FormsAsCovers.Hall.Angles
