import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BoundaryProducts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PushforwardDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc 
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}

theorem det_mulM (F : Model 𝔈 K) (k : Kˣ) : ∃ n : ℤ, ‖(F.mulM k).det‖ = (p : ℝ) ^ (-n) ∧ Multivectors.modul (k : K) * (p : ℂ_[p]) ^ (2 * n) = 1 := by
  have hp := (Fact.out : p.Prime)
  have ne (σ : Emb p K) : ‖embIn ℂ_[p] σ k‖ = ‖(k : K)‖ := C.Rec.norm_emb (cEmb σ) _
  have e : (Matrix.of fun i j => embIn ℂ_[p] (F.emb (true, i)) (F.b j)) * (F.mulM k).map (e2 true) =
      .diagonal (fun i => embIn ℂ_[p] (F.emb (true, i)) k) * Matrix.of fun i j => embIn ℂ_[p] (F.emb (true, i)) (F.b j) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simpa [Model.mulM] using F.sum_embIn_repr (F.emb (true, i)) (k * F.b j)
  replace e := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, mul_left_inj' (F.det_emb_b true)] at e
  have h : ‖(F.mulM k).det‖ = ‖(k : K)‖ ^ F.a := by
    rw [← C.Rec.norm_emb (e2 true), AlgHom.map_det, AlgHom.mapMatrix_apply, e]; simp [ne]
  obtain ⟨n, hn⟩ := Q2.exists_norm (k := (F.mulM k).det) (norm_ne_zero_iff.1 (h ▸ pow_ne_zero _ (norm_ne_zero_iff.2 k.ne_zero)))
  have := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ_[p] ℂ_[p] (k : K))
  simp only [norm_algebraMap', norm_prod, C.Rec.norm_emb, Finset.prod_const, Finset.card_univ, AlgHom.card, F.finrank_eq] at this
  rw [pow_mul', ← h, hn, Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.2 k.ne_zero), ← zpow_natCast, ← zpow_mul,
    zpow_right_inj₀ (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)] at this
  refine ⟨-n, by rw [hn, neg_neg], ?_⟩
  rw [Multivectors.modul, this, ← zpow_add₀ (by exact_mod_cast hp.ne_zero)]
  simp [mul_comm]

theorem vol_eq (d d' : Fin N → Kˣ) : vol true d * vol false d' = ∏ e : {e : Fin N × Fin N // e.1 < e.2}, Multivectors.modul ((d e.1.1 * d' e.1.2 : Kˣ) : K) := by
  have m (a b : Kˣ) : Multivectors.modul ((a * b : Kˣ) : K) = Multivectors.modul (a : K) * Multivectors.modul (b : K) := by
    simp only [Multivectors.modul, Units.val_mul, map_mul]
    rw [Padic.valuation_mul (Algebra.norm_ne_zero_iff.2 a.ne_zero) (Algebra.norm_ne_zero_iff.2 b.ne_zero), neg_add,
      zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  rw [← Finset.prod_subtype (Finset.univ.filter fun e : Fin N × Fin N => e.1 < e.2) (by simp) fun e => Multivectors.modul ((d e.1 * d' e.2 : Kˣ) : K)]
  simp only [m, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_finset_product _ .univ Finset.Ioi (by simp)]
    simp [Multivectors.borel, Nat.sub_sub, add_comm]
  · rw [Finset.prod_finset_product_right _ .univ Finset.Iio (by simp)]
    simp [Multivectors.borel]

variable (F N) in
abbrev Up : Type := {i : F.Idx N // i.2.1 < i.2.2}
variable (F N) in
def upEquiv : Up F N ≃ Fin F.a × {e : Fin N × Fin N // e.1 < e.2} :=
  ⟨fun i => (i.1.1, ⟨i.1.2, i.2⟩), fun i => ⟨(i.1, i.2.1), i.2.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem card_up : 2 * (Fintype.card (Up F N) : ℤ) = dimSubLegCount F N := by
  rw [Fintype.card_congr (upEquiv F N), Fintype.card_prod, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_finset_product_right _ .univ Finset.Iio (by simp)]
  have : ∀ N : ℕ, 2 * ∑ i : Fin N, (i : ℤ) = N * N - N := fun N => by
    induction N with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; push_cast; linarith
  simp [dimSubLegCount, dimY]
  linear_combination (F.m + 1) * this N

theorem cocycle_topClass (Z) : deRhamComplex.Cocycle Z (dimSubLegCount F N) (AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N) := by
  rw [← card_up, ← Finset.card_univ, ← Finset.length_toList, AlexanderSpanierDeRhamCochain.upperEntriesTopClass, AlexanderSpanierDeRhamCochain.prod]
  induction (Finset.univ : Finset (Up F N)).toList with
  | nil => exact Wall.one_cocycle.1
  | cons i L ih => simpa [mul_add, add_comm] using (AlexanderSpanierDeRhamCochain.top_cocycle (r := 1 / 2) (by norm_num) (Hol.coord _ i.1 1)).mul ih

variable (F N) in
def UpLe (ρ : ℝ) : Set (Pt p (Hol (MatrixDisc F N))) := {x | ∀ i : Up F N, x (Hol.coord _ i.1 1) ≤ ρ}
theorem isClosed_upLe (ρ) : IsClosed (UpLe F N ρ) := by
  rw [UpLe, Set.setOf_forall]; exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem topClass_mem_null {x} (h : x ∉ UpLe F N (1 / 2)) : AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N ∈ deRhamComplex.null x := (not_forall.1 h).elim fun i hi =>
  Wall.germ_eq_zero.1 (Wall.list_zero (j := i) (by simp) (Wall.germ_eq_zero.2 (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne fun e => hi e.le) _)))

theorem coord_le {x : Pt p (Hol (MatrixDisc F N))} {ρ ρ' : ℝ} (t : x ∈ Tri F N) (u : x ∈ UpLe F N ρ) (le : ρ ≤ ρ')
    (d : ∀ k b, x (Hol.coord _ (b, k, k) 1) ≤ ρ') : ∀ i, x (Hol.coord _ i 1) ≤ ρ' := fun (b, i, j) => by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [(u ⟨(b, i, j), h⟩).trans le, d _ _, (t (b, i, j) h).trans_le ((x.nonneg _).trans (d i b))]

theorem exists_exactIn_torus_act_topClass_sub (d d' : Fin N → Kˣ) : ∃ ρ < 1, ExactIn (spec _) (UpLe F N ρ) (dimSubLegCount F N)
    ((vol true d * vol false d') • AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F (diag d) (diag d')) (AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N) - AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N) := by
  have hp := (Fact.out : p.Prime).ne_zero
  let A := (Matrix.blockDiagonal fun e : {e : Fin N × Fin N // e.1 < e.2} => F.mulM (d e.1.1 * d' e.1.2 : Kˣ)).submatrix (upEquiv F N) (upEquiv F N)
  obtain ⟨n, hn, e⟩ : ∃ n : ℤ, ‖A.det‖ = (p : ℝ) ^ (-n) ∧ vol true d * vol false d' * (p : ℂ_[p]) ^ (2 * n) = 1 := by
    rw [vol_eq, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
    refine Finset.prod_hom_rel (r := fun (a : Q2 p) (b : ℂ_[p]) => ∃ n : ℤ, ‖a‖ = (p : ℝ) ^ (-n) ∧ b * (p : ℂ_[p]) ^ (2 * n) = 1) ⟨0, by simp⟩ fun e a b ⟨n, h, k⟩ => ?_
    obtain ⟨m, h', k'⟩ := det_mulM F (d e.1.1 * d' e.1.2)
    exact ⟨m + n, by rw [norm_mul, h, h', neg_add, zpow_add₀ (by exact_mod_cast hp)],
      by rw [mul_add, zpow_add₀ (by exact_mod_cast hp), mul_mul_mul_comm, k, k', mul_one]⟩
  have hu : (MatrixDisc F N).IsMor (𝔈.disc (Up F N)) ⊤ fun x i => x i.1 := fun i => Disc.T_mem i.1
  obtain ⟨ρ, hρ, h⟩ := Top.affine (MatrixDisc F N) 𝔈 hu (PerfectoidCovers.mor_const 0) hn (r := 1 / 2) (by norm_num)
  have t : AlexanderSpanierDeRhamCochain.map (Hol.pull (MatrixDisc F N) _ fun x (i : Up F N) => x i.1) (AlexanderSpanierDeRhamCochain.topOf (𝔈.disc (Up F N))) = AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N := by
    simp only [AlexanderSpanierDeRhamCochain.topOf, AlexanderSpanierDeRhamCochain.upperEntriesTopClass, AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map, Function.comp_def, AlexanderSpanierDeRhamCochain.map_top,
      fun i : Up F N => PerfectoidCovers.pull_coord hu (i := i.1) (k := i) fun _ => rfl]
  have s : (Hol.pull (MatrixDisc F N) (𝔈.disc (Up F N)) fun x => 𝔈.lin A (fun i => x i.1) + 0) = (twoSidedMulPullback F (diag d) (diag d')).comp (Hol.pull _ _ fun x i => x i.1) := by
    rw [twoSidedMulPullback, PerfectoidCovers.pull_comp (PerfectoidCovers.mor_lin _) hu]
    congr 1; funext x i
    rw [add_zero]
    have (j : F.Idx N) : F.mulMat (diag d).1 (diag d').1 i.1 j = if i.1.2 = j.2 then F.mulM (d i.1.2.1 * d' i.1.2.2 : Kˣ) i.1.1 j.1 else 0 := by
      by_cases a : i.1.2.1 = j.2.1 <;> by_cases b : i.1.2.2 = j.2.2 <;>
        simp [Model.mulMat, Model.mulM, Prod.ext_iff, a, b, Matrix.diagonal_apply_ne', mul_right_comm _ (F.b _)]
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun j hj => ?_) fun j => ?_
    · rw [this, if_neg fun e : i.1.2 = j.2 => hj ⟨⟨j, e ▸ i.2⟩, rfl⟩, zero_smul]
    · rw [this]; simp [A, Matrix.blockDiagonal_apply, upEquiv]
  have z : above (Hol.pull (MatrixDisc F N) _ fun _ => 0) (spec _) (ball (𝔈.disc (Up F N)) (1 / 2)) = spec _ := Set.inter_eq_left.2 fun x hx f B hB => by
    obtain ⟨r, -, hx⟩ := Set.mem_iUnion₂.1 hx
    refine hx _ B fun y _ => ?_
    rw [Hol.ev_pull (PerfectoidCovers.mor_const _)]
    exact hB 0 ((𝔈.rad_power_le (by norm_num)).2 fun _ => 𝔈.rad_origin.trans_le (by norm_num))
  replace h := h.smul (vol true d * vol false d')
  rw [s, ← AlexanderSpanierDeRhamCochain.map_map, t, z, card_up, smul_sub, smul_smul, e, one_smul] at h
  refine ⟨ρ, hρ.2, h.mono fun x hx i => ?_⟩
  rw [← PerfectoidCovers.pull_coord hu (i := i.1) (k := i) fun _ => rfl]
  exact ((mem_ball_iff _ hρ).1 hx.2).2 i
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
