import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.NaturalMatrixField
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.MeanOfGradings
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks

namespace FormsAsCovers.Hall

open GaussianFoundations GaussianFoundations.Laurent Filter Topology Function Tuples Tuples.Stab Glue

def AgreeOverSubfield {R₀ R J : Type} [OpField R₀] [OpField R] (i : R₀ →ₒ R) (S : Set Site) (z : Bool → J → R) : Prop :=
  ∀ (I : Type) (g : I → Laurent.Sym), Pairwise (Disjoint on fun n => g n '' S) →
    ∀ f ∈ Subring.closure {f : (I → Bool) → R | (∃ c, Lies (⋃ n, g n '' S)ᶜ c ∧ f = fun _ => i c) ∨ ∃ n l, f = fun π => g n • z (π n) l},
      ∀ π π', ‖f π‖ = ‖f π'‖

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {J : Type} [Fintype J] {η : ℝ}

namespace Glue

theorem exists_uniform_near [RamanujanBound.IsHard k] (pos : 0 < η) : ∃ n : ℕ, ∀ {B : Type} [Ring B] [MulSemiringAction Laurent.Sym B] (Z : Register (Op k) B) {S : Set Site},
    S.Countable → ∀ u : J → Fin n → B, (∀ x a, u x a ∈ Z.ops S) → ∀ ρ : (Fin n → Bool) → ℕ → B →+* Op L,
    (∀ π b, Tendsto (‖ρ π · b‖) (hyperfilter ℕ) (𝓝 (Z.r b))) →
      ∃ (side : Fin n → Bool) (e : Bool → Fin n → Op k) (N : ℕ), (∀ b, CompleteOrthogonalIdempotents (e b)) ∧ (∀ b a, side a ≠ b → e b a = 0) ∧
        NearIso η 1 1 (fun x => ρ side N (∑ a, Z.const (e true a) * u x a)) fun x => ρ side N (∑ a, Z.const (e false a) * u x a) := by
  refine (exists_near k J pos).imp fun n rel B _ _ Z S c u m ρ t => ?_
  let Λ := ultra (hyperfilter ℕ) fun _ => L
  have limit (π) : ∃ ψ : B →+* Op (Ultraproduct (hyperfilter ℕ) fun _ => L), (∀ b, (ψ b).graph = Λ.lim fun i => (ρ π i b).graph) ∧ ∀ b, ‖ψ b‖ = Z.r b :=
    (RamanujanBound.exists_action_lim Λ (ρ π) fun _ => trivial).imp fun ψ e => ⟨e, fun b => by
      rw [← Op.rk_range, show (ψ b).range = Λ.lim fun i => (ρ π i b).range by simp [Op.range, e]]
      exact tendsto_nhds_unique (Λ.tendsto_rk _) (t π b)⟩
  choose ψ graph r using limit
  obtain ⟨F, _, β, -, norm, -, gen⟩ := Z.exists_field _ (r default)
  obtain ⟨side, e, orth, zero, near⟩ := rel Z c u m (pure ()) (fun _ => β) fun b => norm b ▸ tendsto_const_nhds
  obtain ⟨φ, q⟩ := Z.roomy.exists_emb β (ψ side) (by simp [r, norm]) gen
  obtain ⟨N, Ψ, h⟩ := (((eventually_pure.1 near).map φ (fun _ => q _) fun _ => q _).eventually Λ (fun _ => graph ..) fun _ => graph ..).exists
  have : Maass.IsRich L := ⟨Products.out.rich⟩
  obtain ⟨θ, l⟩ := exists_op_in Ψ
  exact ⟨side, e, N, orth, zero, θ, by simp, le_of_eq_of_le (by rw [norm_one, two_mul]) ((le_err l).trans h.le)⟩

variable (L) in
noncomputable def trueRanks : Hidden (Op L) where
  A := ⊤
  r _ x := ‖x‖
  stage _ := ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => rank_smul .., fun {x z} _ _ i c => by
    rw [← rank_add_of_blocks (e := z) (f := z)] <;> simp [mul_sub, sub_mul, c.symm.left_comm, mul_assoc, i.eq, c.symm.eq],
    fun _ _ => ⟨norm_nonneg _, rank_mul_le_right ..⟩, fun _ => rfl⟩
  mv_mem _ _ _ := trivial
  mul _ _ _ _ _ _ _ a b := Apart.rank_mul ⟨_, a, b⟩
  line _ S T x y E _ _ a b h s := by
    have c := E.norm_row (fun i j => (h i j).2.1.commute) fun i j => (h i j).2.2.commute
    have d := E.norm_col (fun i j => (h i j).2.1.commute) fun i j => (h i j).2.2.commute
    have o {S} {x : Op L} (l : Lies S x) : On S x.range ∧ On S x.ker := by
      have := Op.lies_iff.1 l; exact ⟨(On S).map this, (On S).comap this⟩
    have p : rk (x.range ⊓ y.range) = ‖x‖ * ‖y‖ := Tuples.Stable.rk_inf (o a).1 (o b).1
    have q : rk (x.ker ⊓ y.ker) = (1 - ‖x‖) * (1 - ‖y‖) := by rw [Tuples.Stable.rk_inf (o a).2 (o b).2, Op.rk_ker, Op.rk_ker]
    have := rk_sup_add_inf x.range y.range
    simp only [Op.rk_range] at this
    cases s <;> simp only [Bool.not_true, Bool.not_false] <;> linarith

theorem nearIso_copies {P : Type} [Fintype P] {q : P → Op L} (h : CompleteOrthogonalIdempotents q) (g : P → Laurent.Sym) (x : J → Op L)
    (a : (fun p l => g p • x l) ⫫ q) : NearIso 0 1 1 x (fun l => ∑ p, q p * g p • x l) ∧ NearIso 0 1 1 (fun l => ∑ p, q p * g p • x l) x := by
  classical
  obtain ⟨o, -⟩ := Finset.nonempty_of_sum_ne_zero (h.complete.trans_ne one_ne_zero)
  have inner (γ : Laurent.Sym) (x : J → Op L) : ∃ τ : Op L × Op L, τ.1 * τ.2 = 1 ∧ τ.2 * τ.1 = 1 ∧ ∀ l, τ.1 * x l * τ.2 = γ • x l :=
    have ⟨τ, e⟩ := Tuples.exists_inner γ fun l : Option J => l.elim 0 x
    ⟨(τ.1, τ⁻¹.1), by simp, by simp, fun l => (e l).symm⟩
  choose τ p₁ p₂ e using fun p => inner (g p * (g o)⁻¹) fun l => g o • x l
  obtain ⟨γ, f, d⟩ := a.exists_copy τ
  replace f (p l) : γ • g p • x l = g p • x l := congrFun₂ f p l
  have c₁ (p r) : Commute (γ • (τ p).1) (q r) := (prod_apart.1 ((d.apply p).symm.apply r).symm).1.commute
  have c₂ (p r) : Commute (γ • (τ p).2) (q r) := (prod_apart.1 ((d.apply p).symm.apply r).symm).2.commute
  have mul {u : P → Op L} (c : ∀ p r, Commute (u p) (q r)) (v : P → Op L) : (∑ p, q p * u p) * ∑ p, q p * v p = ∑ p, q p * (u p * v p) := by
    simp [Finset.sum_mul_sum, (c ..).mul_mul_mul_comm, h.mul_eq]
  obtain ⟨σ, s₁, s₂, s⟩ := inner (g o) x
  have := NearIso.conj (p := 1) (x := x) (α := (∑ p, q p * γ • (τ p).1) * σ.1) (β := σ.2 * ∑ p, q p * γ • (τ p).2) ⟨by simp, by simp, by simp⟩ (by
    rw [mul_one, mul_assoc, ← mul_assoc (∑ p, _), mul c₂]; simp only [← smul_mul', p₂, smul_one, mul_one, h.complete, one_mul, s₂])
  have key {y} (c : ∀ r, Commute (σ.1 * y * σ.2) (q r)) : (∑ p, q p * γ • (τ p).1) * σ.1 * y * (σ.2 * ∑ p, q p * γ • (τ p).2) =
      ∑ p, q p * (γ • (τ p).1 * (σ.1 * y * σ.2) * γ • (τ p).2) := by
    rw [← mul fun p r => (c₁ p r).mul_left (c r), ← mul_assoc]; congr 1; simp only [Finset.sum_mul, mul_assoc]
  have one : (∑ p, q p * γ • (τ p).1) * σ.1 * 1 * (σ.2 * ∑ p, q p * γ • (τ p).2) = 1 := by
    rw [key (by simp [s₁])]; simp only [mul_one, s₁, ← smul_mul', p₁, smul_one, h.complete]
  have all (l) : (∑ p, q p * γ • (τ p).1) * σ.1 * x l * (σ.2 * ∑ p, q p * γ • (τ p).2) = ∑ p, q p * g p • x l := by
    rw [key fun r => s l ▸ (((a.apply o).apply l).symm.apply r).symm.commute, s, ← f]; simp only [← smul_mul', e]; simp only [mul_smul, inv_smul_smul, f]
  simpa only [one, all] using this

end Glue

theorem AgreeOverSubfield.nearIso [RamanujanBound.IsHard k] {i : Op k →ₒ Op L} {S : Set Site} {z : Bool → J → Op L} (h : AgreeOverSubfield i S z) (c : S.Countable)
    (lies : ∀ b l, Lies S (z b l)) (pos : 0 < η) : NearIso η 1 1 (z true) (z false) := by
  obtain ⟨n, rel⟩ := exists_uniform_near (k := k) (L := L) (J := J) pos
  obtain ⟨s⟩ : Nonempty Site := inferInstance
  choose g eq using fun b : Hid => Site.exists_extend c (f := fun s => code (.inl b, s)) fun _ _ _ _ => by simp
  have sub (b) {H} (m : b ∈ H) : g b '' S ⊆ zone H ∅ ∅ := by rintro _ ⟨s, n, rfl⟩; simpa [eq b s n]
  let A : Patterns (Op k) (Op L) (Hid → Bool) := ⟨i, trueRanks L, fun _ => true, {f | ∃ n l, f = fun π => g n • z (π n) l},
    by rintro _ ⟨b, l, rfl⟩ π; exact ((lies ..).image _).mono (sub b trivial), fun m π => h Hid g
      (fun a b n => disjoint_compl_right.mono (sub a (H := {a}) rfl) ((sub b (H := {a}ᶜ) n.symm).trans (zone_compl ▸ zone_mono le_rfl (by simp) (by simp)))) _
      (Subring.closure_mono (fun _ => .imp_left fun ⟨c, l, e⟩ => ⟨c, Lies.mono l (Set.subset_compl_comm.1 (Set.iUnion_subset fun b =>
        (sub b (H := .univ) trivial).trans (by simp [zone_compl]))), e.symm⟩) m) ..⟩
  have mem (l) (a : Fin n) := Hidden.letter_mem (Z := trueRanks L) (x := fun v => g (v, false, a) • z true l) (fun _ => trivial)
    (fun v => ((lies ..).image _).mono (sub _ ⟨rfl, rfl⟩)) s
  let pat (side : Fin n → Bool) (b : Hid) := if h : b.2.2 < n then side ⟨_, h⟩ else true
  obtain ⟨side, e, N, orth, zero, near⟩ := rel A.register (Set.countable_singleton s)
    (fun l a => ⟨_, Patterns.letter_mem (A := A) (x := fun v π => g (v, false, a) • z (π (v, false, a)) l) (fun _ => ⟨_, _, rfl⟩) (mem l a)⟩) mem
    (fun side N => ((Pi.evalRingHom _ N).comp (Pi.evalRingHom _ (pat side))).comp A.ring.subtype)
    fun side b => (Hidden.tendsto_rank (A.proj b)).congr fun N => (Patterns.norm_eq b _ N).symm
  have complete (b) : CompleteOrthogonalIdempotents fun p : Fin n × Fin (N + 1) => con (i (e b p.1)) * lab (Op L) p.2 s := by
    refine ⟨OrthogonalIdempotents.iff_mul_eq.2 fun p q => ?_, by
      simp [Fintype.sum_prod_type, ← Finset.mul_sum, (completeOrthogonalIdempotents_label ..).complete, ← map_sum, (orth b).complete]⟩
    rw [(apart_zone (lies_zone_labelIdempotent p.2 s) (lies_con (Nominal.lies (i (e b q.1))))).commute.mul_mul_mul_comm, ← map_mul, ← map_mul, (orth b).mul_eq, (completeOrthogonalIdempotents_label ..).mul_eq]
    split_ifs <;> first | rfl | grind | simp
  have off (b) (p : Fin n × Fin (N + 1)) : Lies (zone ∅ .univ .univ) (con (i (e b p.1)) * lab (Op L) p.2 s) :=
    (lying (Op L) _).mul_mem (widen (lies_con (Nominal.lies (i (e b p.1))))) (widen (lies_zone_labelIdempotent p.2 s))
  have mean (b) := nearIso_copies (complete b) (fun p => g (p.2, false, p.1)) (z b) ⟨zone .univ ∅ ∅,
    lies_pi.2 fun _ => lies_pi.2 fun _ => ((lies ..).image _).mono (sub _ (Set.mem_univ _)), lies_pi.2 fun p => (off b p).mono (by simp [zone_compl])⟩
  refine (((mean true).1.trans (η' := η) ?_ (by simp)).trans (mean false).2 (by simp)).mono (by simp)
  have sum (b l) : ∑ a, con (i (e b a)) * ∑ v : Fin (N + 1), lab (Op L) v s * g (v, false, a) • z (pat side (v, false, a)) l =
      ∑ p : Fin n × Fin (N + 1), con (i (e b p.1)) * lab (Op L) p.2 s * g (p.2, false, p.1) • z b l := by
    refine .trans (Finset.sum_congr rfl fun a _ => ?_) (Fintype.sum_prod_type _).symm
    by_cases q : side a = b
    · simp [pat, q, Finset.mul_sum, mul_assoc]
    · simp [zero b a q]
  simp only [← sum]; simp only [map_sum] at near; exact near

end FormsAsCovers.Hall
