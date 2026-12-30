import Gln.GaussianModel.AllRanks.ModeratePlaces.OperatorSizes
import Gln.GaussianModel.AllRanks.ModeratePlaces.FibreNumbers

noncomputable section

namespace Grand.Place

open GaussianFoundations GaussianFoundations.Galois Maass Toric Volume
open GaussianFoundations.Laurent (Op Products)
open GaussianFoundations.Integers (constants)
open Lower (Cost tiltedCostHeight)
open scoped Pointwise GaussianFoundations.Laurent

variable {Λ : Lin} [World Λ] {E : Type} [AddCommGroup E] {s t : ℝ}

variable (Λ) in
abbrev cost : Cost (constants Λ) := tiltedCostHeight ⟨Λ, (SitedFieldEmbedding.id Λ).toPartialFieldEmb ⊤, le_top, id⟩ 1 rfl

theorem eq_tiltedHeight_one_for_cost {ι : Type} [Finite ι] (A : Λ.Sub ι) : cost Λ A = tiltHt 1 A := congrArg (tiltHt · A) abs_one

def unitOp {Ω : Lin} : Auto Ω →* Op Ω := ofMap.toMonoidHom.comp (Units.coeHom _)

@[simp] theorem graph_unitOp {Ω : Lin} (a : Auto Ω) : (unitOp a).graph = a.1.graph := graph_ofMap _

variable (Λ E) in
structure Central where
  auto : E → Auto Λ
  on (φ : E) : On ∅ (auto φ).1.graph
  add (φ ψ : E) : auto (φ + ψ) = auto φ * auto ψ
  rich : (constants Λ).Rich

namespace Central

variable (ρ : Central Λ E) {ψ : E} {A B : Set E}

def op (φ : E) : Op Λ := unitOp (ρ.auto φ)

theorem op_add (φ ψ) : ρ.op (φ + ψ) = ρ.op φ * ρ.op ψ := by simp [op, ρ.add]

@[simp] theorem op_zero : ρ.op 0 = 1 := by simp [op, show ρ.auto 0 = 1 by simpa using ρ.add 0 0]

theorem indep (φ) (a : Auto Λ) : Indep (ρ.auto φ).1.graph a.1.graph := ⟨∅, ρ.on φ, by simpa using on_univ _⟩

theorem commute (φ) (x : Op Λ) : Commute (ρ.op φ) x := (Op.tensor (Op.apart_iff.2 ⟨∅, by simpa [op] using ρ.on φ, by simpa using on_univ _⟩)).1

theorem disc_eq (φ) (a : Auto Λ) : disc (matrixClass a) (matrixClass (ρ.auto φ)) = cost Λ ((ρ.auto φ)⁻¹ * a).1.graph := by
  rw [eq_tiltedHeight_one_for_cost, ← InvertibleMatrixClass.tilt_matrixClass, matrixClass_mul_of_indep (Auto.indep_inv (ρ.indep φ a)), matrixClass_inv, inv_mul_eq_div, disc]

theorem rowsBounded_add (a : RowsBounded (cost Λ) (ρ.op '' A) s) (b : RowsBounded (cost Λ) (ρ.op '' B) t) (o : 0 ∈ A) (o' : 0 ∈ B) :
    RowsBounded (cost Λ) (ρ.op '' (A + B)) (s + 2 * t) :=
  (a.mul ρ.rich zero_le_one b ⟨0, o, by simp⟩ ⟨0, o', by simp⟩ (Set.forall_mem_image.2 fun φ _ _ _ =>
    Op.apart_iff.2 ⟨∅, by simpa [op] using ρ.on φ, by simpa using on_univ _⟩)).mono (Set.image_image2_distrib ρ.op_add).le

variable [Module ℚ E]

def Small (ψ : E) (s : ℝ) : Prop := ∀ t : ℚ, tiltHt 1 (ρ.auto (t • ψ)).1.graph ≤ |(t : ℝ)| * s

variable {ρ}

theorem Small.smul (h : ρ.Small ψ s) (q : ℚ) : ρ.Small (q • ψ) (|(q : ℝ)| * s) := fun t => by simpa [mul_smul, mul_assoc] using h (t * q)

theorem Small.rowsBounded_points_of_small (h : ρ.Small ψ s) : RowsBounded (cost Λ) (ρ.op '' points (seg ψ)) (4 * s) := fun β _ g m => by
  have s0 : 0 ≤ s := by simpa using (tiltHt_nonneg zero_le_one _).trans (h 1)
  obtain ⟨q, q0, e⟩ : ∃ q : ℕ, q ≠ 0 ∧ ∀ b, ∃ j ≤ q, ρ.op (j • (q : ℚ)⁻¹ • ψ) = g b := by
    simp only [Set.mem_image, mem_points_seg, exists_exists_and_eq_and] at m
    choose t m e using m
    obtain ⟨q, q0, d⟩ : ∃ q ≠ 0, ∀ b, (t b).den ∣ q := ⟨∏ b, (t b).den, by simp [Finset.prod_eq_zero_iff], fun b => Finset.dvd_prod_of_mem _ (by simp)⟩
    refine ⟨q, q0, fun b => ?_⟩
    obtain ⟨r, k⟩ := d b
    obtain ⟨j, n⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (m b).1)
    have w : ((j * r : ℕ) : ℚ) = t b * q := by simp [k, ← mul_assoc, n]
    exact ⟨j * r, Nat.cast_le.1 (w.trans_le (mul_le_of_le_one_left (by simp) (m b).2)), by rw [← Nat.cast_smul_eq_nsmul ℚ, w]; simp [smul_smul, q0, e]⟩
  have k (n : ℕ) : RowsBounded (cost Λ) (ρ.op '' ((· • (q : ℚ)⁻¹ • ψ) '' Set.Iio (2 ^ n))) (2 * 2 ^ n * (s / q)) := by
    induction n with
    | zero => exact RowsBounded.one.mono (by simp [Set.subset_def]) (by positivity)
    | succ n c =>
      refine (ρ.rowsBounded_add (B := {0, 2 ^ n • (q : ℚ)⁻¹ • ψ}) (t := 2 ^ n * (s / q)) c ((operatorSizeLe_insert_one_range _ fun _ : Unit => ρ.op (2 ^ n • (q : ℚ)⁻¹ • ψ)).mono
        (by simp [Set.image_pair]) ?_) ⟨0, by simp⟩ (.inl rfl)).mono (Set.image_mono (Set.image_subset_iff.2 fun j (l : j < _) => ?_)) (by rw [pow_succ]; linarith)
      · rw [Fintype.sum_unique, eq_tiltedHeight_one_for_cost, ← Nat.cast_smul_eq_nsmul ℚ]; simpa [op, inv_mul_eq_div] using h.smul (q : ℚ)⁻¹ (2 ^ n)
      obtain k | k := lt_or_ge j (2 ^ n)
      · exact ⟨_, ⟨j, k, rfl⟩, 0, by simp⟩
      · exact ⟨_, ⟨j - 2 ^ n, Set.mem_Iio.2 (by omega), rfl⟩, _, .inr rfl, by simp only [← add_smul, Nat.sub_add_cancel k]⟩
  refine (k (Nat.log 2 q + 1) fun b => let ⟨j, l, e⟩ := e b; ⟨_, ⟨j, l.trans_lt (Nat.lt_pow_succ_log_self one_lt_two q), rfl⟩, e⟩).trans ?_
  grw [pow_succ, show (2 : ℝ) ^ Nat.log 2 q ≤ q from mod_cast Nat.pow_log_le_self 2 q0]
  exact le_of_eq (by field_simp; ring)

theorem operatorSizeLe_of_hasWidth {N : E → ℝ} {P : Val E → ℝ} {M : ℝ} {ζ : E} {ε : ℚ} (h : ∀ ψ, ρ.Small ψ (N ψ)) (z : ρ.Small ζ 0) (w : HasWidth N P M) (e : 0 ≤ ε) (T : ℕ) :
    RowsBounded (cost Λ) (ρ.op '' points ((ε : ℝ) • (P + T • seg ζ))) (16 * ε * M) := by
  have add {R s ψ t} (r : IsPolytope R) (o : 0 ≤ R) (c : RowsBounded (cost Λ) (ρ.op '' points R) s) (h : ρ.Small ψ t) :
      RowsBounded (cost Λ) (ρ.op '' points (R + seg ψ)) (s + 2 * (4 * t)) :=
    points_add r (isPolytope_seg ψ) ▸ ρ.rowsBounded_add c h.rowsBounded_points_of_small (by simpa [mem_points]) (by simp [mem_points, seg_nonneg])
  have e' := Rat.cast_nonneg (K := ℝ).2 e
  have key (s : Multiset E) : ∃ R, IsPolytope R ∧ 0 ≤ R ∧ (∀ G : Val E, R G = ε * (s.map fun φ => |G φ|).sum) ∧
      RowsBounded (cost Λ) (ρ.op '' points R) (16 * ε * (s.map N).sum) := by
    induction s using Multiset.induction with
    | empty => exact ⟨0, .zero, le_rfl, by simp, RowsBounded.one.mono (by simp) (by simp)⟩
    | cons ψ s i =>
      obtain ⟨R, r, o, q, c⟩ := i
      have o' := add_nonneg o (seg_nonneg (ε • ψ))
      refine ⟨_, by fun_prop, add_nonneg o' (seg_nonneg (-ε • ψ)), fun G => ?_,
        (add (by fun_prop) o' (add r o c ((h ψ).smul ε)) ((h ψ).smul (-ε))).mono le_rfl (by simp [abs_of_nonneg e']; linarith)⟩
      simp [seg, q, add_assoc, Val.map_rat, abs_of_nonneg e']; ring
  obtain ⟨s, l, k⟩ := w
  obtain ⟨R, r, o, q, c⟩ := key s
  refine (add r o c (z.smul (ε * T))).mono (Set.image_mono (points_mono fun G => ?_)) (by grw [k]; simp)
  rw [seg_smul (by positivity)]
  simpa [q, mul_add, mul_assoc] using mul_le_mul_of_nonneg_left (l G) e'

end Central

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] (ρ : Central Λ E) {e : SitedFieldEmbedding Ω Λ}
  (neutral : ∀ {κ : Type} [Finite κ] {X : Ω.Sub κ}, k X → Neutral (e X)) {Z : Finset (Op Ω)} {A : Finset E} {m : E → Auto Ω} {x : Op Ω}

local notation "K" => Op k.lin
local notation "θ" => Op.mapHom (Emb.toHom (SitedFieldEmbedding.toEmb e))

omit [Complete Ω] [Products Ω] in
theorem map_unitOp (a : Auto Ω) : θ (unitOp a) = unitOp (Auto.hom e.toHom a) := Op.graph_inj.1 (by simp [Auto.val_hom])

omit [Complete Ω] [Products Ω] in
theorem map_apart {y : Op Ω} (h : x ⫫ y) : θ x ⫫ θ y :=
  Op.apart_iff.2 ((Op.apart_iff.1 h).imp fun _ h => by simpa using And.intro (e.on h.1) (e.on h.2))

theorem operatorSizeLe_image {X : Sys Ω} (r : Rep k X Z) (o : 1 ∈ Z) (l : (Height.mk Λ (e.toPartialFieldEmb ⊤) le_top neutral).tilt X 1 ≤ t) : RowsBounded (cost Λ) (θ '' Z) t := by
  intro β _ g m
  choose x m q using m
  grw [← l, ← Lower.sys_tiltedCostHeight _ zero_le_one rfl, ← operatorSizeLe_of_rep r o _ m, ← funext q, ← map_rels]; rfl

include neutral

theorem cost_size_section_graph_le (z : RowsBounded (cost Λ) (θ '' Z) t) (o : 1 ∈ Z) (c : RowsBounded (cost Λ) (ρ.op '' A) s) (a0 : 0 ∈ A) (m0 : m 0 = 1)
    (sep : Volume.Sep (A.image (unitOp <| m ·)) Z) (h : x ∈ sp K (A.image (unitOp <| m ·) * Z)) :
    cost Λ (θ x).graph ≤ s + ∑ φ ∈ A, disc (InvertibleMatrixClass.emb e (matrixClass (m φ))) (matrixClass (ρ.auto φ)) + 2 * t := by
  have one : 1 ∈ θ '' A.image (unitOp <| m ·) := ⟨_, Finset.mem_image_of_mem _ a0, by simp only [m0, _root_.map_one]⟩
  have one' : 1 ∈ θ '' Z := ⟨1, o, _root_.map_one _⟩
  obtain ⟨γ, _, w, y, p, rfl⟩ := mem_combs h
  refine (RowsBounded.mul ρ.rich zero_le_one ?_ z one one' ?_).graph ⟨1, one, 1, one', one_mul 1⟩
    ⟨γ, ‹_›, (θ <| w ·), (θ <| y ·), fun j => ⟨?_, by simpa using neutral (p j).2⟩, by simp only [map_sum, map_mul]⟩
  · refine (c.twist (fun φ : A => ⟨φ, φ.2, rfl⟩) fun φ => unitOp ((ρ.auto φ)⁻¹ * Auto.hom e.toHom (m φ))).mono ?_ ?_
    · simp only [Finset.coe_image, Set.image_image, Set.image_subset_iff, map_unitOp]
      exact fun φ n => ⟨⟨φ, n⟩, by simp only [Central.op, ← map_mul, mul_inv_cancel_left]⟩
    · simp only [← A.sum_coe_sort, InvertibleMatrixClass.emb_matrixClass, ρ.disc_eq, graph_unitOp, le_rfl]
  · rintro _ ⟨_, a, rfl⟩ _ ⟨_, b, rfl⟩; exact map_apart (sep _ a _ b)
  · rw [← Set.image_mul, ← Finset.coe_mul]; exact ⟨_, (p j).1, rfl⟩

theorem exists_row (z : RowsBounded (cost Λ) (θ '' Z) t) (o : 1 ∈ Z) (sep : Volume.Sep (A.image (unitOp <| m ·)) Z) (h : x ∈ sp K (A.image (unitOp <| m ·) * Z))
    (ψ : E) {a : Auto Ω} (off : ∀ w ∈ Z, unitOp a ⫫ w) : ∃ y : A → Op Λ, ∑ φ, y φ * ρ.op (φ - ψ) = θ (unitOp a⁻¹ * x) ∧
      cost Λ (Lin.Map.cotuple fun φ => mapOf (y φ)).graph ≤
        ∑ φ ∈ A, (disc (InvertibleMatrixClass.emb e (matrixClass a)) (matrixClass (ρ.auto ψ)) + disc (InvertibleMatrixClass.emb e (matrixClass (m φ))) (matrixClass (ρ.auto φ))) + 2 * t := by
  obtain ⟨c, p, rfl⟩ := exists_coeffs (g := fun j : A × Z => unitOp (m j.1) * j.2.1) h (by simp +contextual [Set.mul_subset_iff]; grind)
  let ν (φ : A) := ((ρ.auto ψ)⁻¹ * Auto.hom e.toHom a)⁻¹ * ((ρ.auto φ)⁻¹ * Auto.hom e.toHom (m φ))
  have eq (φ) : unitOp (ν φ) * ρ.op (φ - ψ) = θ (unitOp a⁻¹) * θ (unitOp (m φ)) := by
    simp only [map_unitOp, Central.op, ← map_mul, ν, map_inv, mul_inv_rev, inv_inv]
    rw [← Auto.commute (ρ.indep ..), show ρ.auto φ = _ from sub_add_cancel φ.1 ψ ▸ ρ.add (φ - ψ) ψ, ← mul_assoc, ← mul_assoc (ρ.auto _), Auto.commute (ρ.indep ..)]
    simp [mul_assoc]
  have one : 1 ∈ θ '' Z := ⟨1, o, _root_.map_one _⟩
  refine ⟨fun φ => ∑ w : Z, unitOp (ν φ) * θ w * θ (c (φ, w)), ?_,
    (RowsBounded.mul ρ.rich zero_le_one ((operatorSizeLe_insert_one_range _ (unitOp <| ν ·)).mono le_rfl ?_) z (.inl rfl) one ?_).row ⟨1, .inl rfl, 1, one, one_mul 1⟩
      fun φ => ⟨Z, _, _, _, fun w => ⟨Set.mul_mem_mul (.inr ⟨φ, rfl⟩) ⟨w, w.2, rfl⟩, by simpa using neutral (p _)⟩, rfl⟩⟩
  · simp only [map_mul, map_sum, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← eq]
    simp only [mul_assoc (unitOp _), mul_assoc (ρ.op _), fun φ x y => (ρ.commute φ (x * y)).eq]
  · rw [← A.sum_coe_sort]
    exact Finset.sum_le_sum fun φ _ => by grw [graph_unitOp, Cost.mul_le, Cost.inv_eq, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, ρ.disc_eq, ρ.disc_eq]
  rintro _ n _ ⟨w, m, rfl⟩
  have i (φ) {b : Auto Ω} (h : unitOp b ⫫ w) : Indep ((ρ.auto φ)⁻¹ * Auto.hom e.toHom b).1.graph (θ w).graph :=
    Auto.indep_mul (Auto.indep_inv ⟨∅, ρ.on φ, by simpa using on_univ _⟩) (by rw [← graph_unitOp, ← map_unitOp]; exact Op.apart_iff.1 (map_apart h))
  obtain rfl | ⟨φ, rfl⟩ := n
  · exact .of_fixed smul_one
  · exact Op.apart_iff.2 (graph_unitOp (ν φ) ▸ Auto.indep_mul (Auto.indep_inv (i _ (off w m))) (i _ (sep _ (Finset.mem_image_of_mem _ φ.2) _ m)))

end Grand.Place
