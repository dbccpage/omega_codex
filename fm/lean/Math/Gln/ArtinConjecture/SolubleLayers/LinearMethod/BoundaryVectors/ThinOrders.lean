import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ThinOrdersAlgebra
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {F : Model 𝔈 K}

variable (F) in
theorem exists_frame (hp : 7 ≤ p) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝔉 : Frame N F, ∀ i ≠ 𝔉.o, ∀ r c, ‖𝔉.B i r c‖ ≤ ε := ThinOrderLinearAlgebra.nonempty F hp hN hε

namespace Frame
variable (𝔉 : Frame N F)

theorem linearIndependent : LinearIndependent ℚ_[p] 𝔉.b₀ := ThinOrderLinearAlgebra.indep 𝔉
theorem trace_b₀ (i) : Algebra.trace ℚ_[p] K (𝔉.b₀ i).trace = if i = .inl 𝔉.o then 2 else 0 := by
  have e (l) : 𝔉.tr (𝔉.dual l) = if l = 𝔉.o then 1 else 0 := by rw [← mul_one (𝔉.dual l), 𝔉.tr_dual, ← 𝔉.B_o, ThinOrderLinearAlgebra.co_B, Pi.single_apply]
  apply (algebraMap _ ℂ_[p]).injective
  rw [ThinOrderLinearAlgebra.trace_tr 𝔉, ThinOrderLinearAlgebra.algebraMap_trace_eq_sum_embeddings]
  rcases i with l | l <;> simp only [b₀, Sum.elim_inl, Sum.elim_inr, ThinOrderLinearAlgebra.tr_smul, e] <;> by_cases h : l = 𝔉.o <;>
    simp [h, ThinOrderLinearAlgebra.e2_ω, one_add_one_eq_two, map_ofNat]
theorem weilPairingCoordinate_eq_basis (i) : WeilPairingCoordinate 𝔈 𝔉.ω 𝔉.γ i = 𝔉.E (𝔉.b₀ i) := congrArg (weil 𝔈) (by
  cases i <;> simp only [b₀, Sum.elim_inl, Sum.elim_inr, Matrix.smul_mul, ThinOrderLinearAlgebra.tr_smul, 𝔉.tr_dual] <;> rfl)
theorem norm_le_one {k : Mat K N} (h : ∀ l, ‖𝔉.co k l‖ ≤ 1) (r c) : ‖k r c‖ ≤ 1 := ThinOrderLinearAlgebra.entry_le 𝔉 ((ThinOrderLinearAlgebra.mem_ord 𝔉).2 h) r c

theorem eventually_subgroup : ∀ᶠ j in atTop, ∃ U : Subgroup (GG K N), (∀ k, k ∈ U ↔ (k.1, k.2⁻¹) ∈ 𝔉.U j) ∧ IsOpen (𝔉.U j) ∧ IsCompact (𝔉.U j) ∧
    𝔉.U j ⊆ cpt K N ×ˢ cpt K N ∧ ∀ z, (cen N F z, cen N F z) ∈ U := ThinOrderLinearAlgebra.subgroup 𝔉

def change (m : ℤ) : Matrix (Two N F) (Two N F) (Q2 p) :=
  (p : Q2 p) ^ m • .fromBlocks (.of fun i l => F.vec (𝔉.B l) i) 0 0 (.of fun i l => F.vec (𝔉.B l) i)

def pt (m : ℕ) (k : Mat K N × Mat K N) : Two N F → 𝔈.X :=
  Sum.elim (𝔈.pt true fun l => 𝔉.co k.1 l / (p : Q2 p) ^ m) (𝔈.pt false fun l => 𝔉.co k.2 l / (p : Q2 p) ^ m)

def half (m : ℤ) : Matrix (F.Idx N) (F.Idx N) (Q2 p) := .of fun i l => (p : Q2 p) ^ m * F.vec (𝔉.B l) i

theorem change_eq (m) : 𝔉.change m = .fromBlocks (𝔉.half m) 0 0 (𝔉.half m) := by rw [change, Matrix.fromBlocks_smul, smul_zero]; rfl

theorem lin_change (m x) : 𝔈.lin (𝔉.change m) x = Sum.elim (𝔈.lin (𝔉.half m) (x ∘ .inl)) (𝔈.lin (𝔉.half m) (x ∘ .inr)) := by
  ext (i | i) <;> simp [change_eq, Curve.lin]

theorem half_mulVec (m k) : (𝔉.half m).mulVec (fun l => 𝔉.co k l / (p : Q2 p) ^ m) = F.vec k := funext fun i => by
  conv_rhs => rw [← 𝔉.sum_co k, Model.vec, Matrix.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => Eq.trans ?_ (congrFun (F.repr_inclusion_mul _ _) _).symm
  exact (mul_right_comm ..).trans (congrArg (· * _) (mul_div_cancel₀ _ (zpow_ne_zero m (NeZero.ne _))))

theorem coord_half (m : ℕ) (s) (σ : Emb p K) (x) :
    F.coord s σ (𝔈.lin (𝔉.half m) x) = ∑ l, ((p : ℂ_[p]) ^ m * 𝔈.coord s (side σ) (x l)) • (𝔉.B l).map (embIn ℂ_[p] σ) := by
  ext r c
  simp only [F.coord_eq_sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, ← F.sum_embIn_repr σ (𝔉.B _ r c), Curve.coord, Curve.lin,
    map_sum, 𝔈.q_smul, half, Matrix.of_apply, map_mul, zpow_natCast, map_pow, map_natCast, smul_eq_mul, Finset.mul_sum, Model.vec]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem isUnit_change (m : ℤ) : IsUnit (𝔉.change m) := by
  have h := Matrix.mulVec_surjective_iff_isUnit.1 (F.vec_bijective.2.forall.2 fun k => ⟨_, 𝔉.half_mulVec m k⟩)
  rw [change_eq]; exact Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨h, h⟩
theorem lin_pt (m : ℕ) (k) : 𝔈.lin (𝔉.change m) (𝔉.pt m k) = pt₂ F k := by
  simp only [lin_change, pt, Sum.elim_comp_inl, Sum.elim_comp_inr, 𝔈.lin_pt, ← zpow_natCast, half_mulVec]; rfl
theorem isZeros (m : ℕ) : (𝔈.disc (Two N F)).IsZeros (den N F · ∘ 𝔈.lin (𝔉.change m)) (𝔉.pt m) := by
  refine ThinOrderLinearAlgebra.zeros_pull (𝔉.isUnit_change m) ?_
  simp only [lin_pt]
  have h := (F.isZeros (N := N) true).prod (F.isZeros (N := N) false)
  let φ (x : Two N F → 𝔈.X) := (x ∘ .inl, x ∘ .inr)
  have e (x) : ((𝔈.disc (F.Idx N)).prod (𝔈.disc (F.Idx N))).T (φ x) = (𝔈.disc (Two N F)).T x := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have r (x) : (𝔈.disc (Two N F)).rad x = ((𝔈.disc (F.Idx N)).prod (𝔈.disc (F.Idx N))).rad (φ x) := by simp only [Disc.rad, e]
  have mor : (𝔈.disc (Two N F)).IsMor ((𝔈.disc (F.Idx N)).prod (𝔈.disc (F.Idx N))) ⊤ φ := by
    simpa only [Disc.IsMor, e, LocalModelAction.lin_one, id] using (𝔈.isMor_lin (1 : Matrix (Two N F) (Two N F) _)).mono le_top
  refine ⟨fun i => ?_, Sum.rec (fun i => h.zero (.inl i)) fun i => h.zero (.inr i), .of_comp (f := φ) h.inj,
    Sum.rec (fun i => h.cont (.inl i)) fun i => h.cont (.inr i), by simp only [r]; exact h.proper, ?_⟩
  · have := mor.comp_mem (h.mem i); cases i <;> exact this
  · simp only [r, ← e]
    exact fun ρ r U a b => h.near ρ r (U.map φ) a (Sum.rec (fun i => b (.inl i)) fun i => b (.inr i))

theorem pt_mem_box_iff (m : ℕ) {e : ℝ} (h0 : 1 / 2 ≤ e) (h1 : e ≤ 1) (k) :
    𝔉.pt m k ∈ box (𝔈.disc (Two N F)) (radii p _ (cyc p m ^ e)) ↔ (∀ l, ‖𝔉.co k.1 l‖ ≤ 1) ∧ ∀ l, ‖𝔉.co k.2 l‖ ≤ 1 := by
  have n : ‖(p : Q2 p)‖ = (p : ℝ)⁻¹ := LocalModelProperties.norm_p (PadicAlgCl p)
  rw [pt, Vec.pt_mem_box_iff 𝔈 m h0 h1]
  simp only [norm_div, norm_pow, n, inv_pow, div_inv_eq_mul, mul_le_iff_le_one_left (pow_pos (Nat.cast_pos.2 (NeZero.pos p) : (0 : ℝ) < p) m)]

theorem E_pt (m : ℕ) (κ : Mat K N) (k) :
    𝔉.E κ (𝔉.pt m k) = ex 𝔈 (Algebra.trace ℚ_[p] K (κ * (k.1 * k.2)).trace / (p : ℚ_[p]) ^ (2 * m)) := by
  rw [E, pt, weil_pt]
  simp only [Matrix.of_apply, div_mul_div_comm]
  simp only [← mul_div_assoc, ← Finset.sum_div, ← ThinOrderLinearAlgebra.tr_mul]
  refine congrArg (ex 𝔈) ((algebraMap _ ℂ_[p]).injective ?_)
  simp only [map_div₀, ThinOrderLinearAlgebra.trace_tr 𝔉, ThinOrderLinearAlgebra.algebraMap_trace_eq_sum_embeddings, two_mul, pow_add, map_mul, map_pow, map_natCast, Finset.sum_div]

theorem padicLog_eq_sum_trace_div (m : ℕ) (κ : Mat K N) (x) : P.padicLogarithm (𝔉.E κ x) = (∑ σ : Emb p K, (κ.map (embIn ℂ_[p] σ) *
    (F.coord true σ (𝔈.lin (𝔉.change m) x ∘ .inl) * F.coord false σ (𝔈.lin (𝔉.change m) x ∘ .inr))).trace) /
      (p : ℂ_[p]) ^ (2 * m) := by
  rw [eq_div_iff (NeZero.ne _), E, padicLog_weil_eq_sum, ← F.emb.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [lin_change, Sum.elim_comp_inl, Sum.elim_comp_inr, coord_half, F.side_emb, Matrix.of_apply, 𝔉.e2_tr, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.trace_sum, Finset.sum_comm (s := (.univ : Finset (Fin (F.m + 1)))) (t := (.univ : Finset (F.Idx N)))]
  iterate 3 refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [AddMonoidHom.map_trace, Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, comp_apply]; ring

theorem norm_det_coord {m : ℕ} (hm : 1 ≤ m) {T : ℂ_[p]} (hT : ‖T‖ = cyc p m) {x}
    (hx : x ∈ box (𝔈.disc (Two N F)) (radii p _ (cyc p m ^ (2 / 3 : ℝ))))
    (hW : ∀ i, ‖WeilPairingCoordinate 𝔈 𝔉.ω 𝔉.γ i x - centre 𝔉.o T i‖ < ‖T‖) (i) :
    ‖(F.coord true (F.emb (false, i)) (𝔈.lin (𝔉.change m) x ∘ .inl)).det‖ = 1 ∧
    ‖(F.coord false (F.emb (true, i)) (𝔈.lin (𝔉.change m) x ∘ .inr)).det‖ = 1 := by
  have p1 : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have key (σ : Emb p K) {c : F.Idx N → ℂ_[p]} (h : ‖c 𝔉.o‖ = p ^ m ∧ ∀ i, ‖c i‖ ≤ p ^ (m + 1)) :
      ‖(∑ l, ((p : ℂ_[p]) ^ m * c l) • (𝔉.B l).map (embIn ℂ_[p] σ)).det‖ = 1 := by
    have u : ‖(p : ℂ_[p]) ^ m * c 𝔉.o‖ = 1 := by rw [norm_mul, norm_pow, LocalModelProperties.norm_p, h.1, inv_pow, inv_mul_cancel₀ (by positivity)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 𝔉.o), 𝔉.B_o, Matrix.map_one _ (map_zero _) (map_one _)]
    generalize (p : ℂ_[p]) ^ m * c 𝔉.o = v at u
    have near (A : Matrix (Fin N) (Fin N) ℂ_[p]) (h : ∀ r c, ‖A r c‖ < 1) : ‖(v • 1 + A).det‖ = 1 := by
      have := (ThinOrderLinearAlgebra.det_near (v • 1) (v • 1 + A) fun r c => by by_cases e : r = c <;> simp [e, u, h]).2
      rw [sub_eq_add_neg] at this
      simpa [u] using IsUltrametricDist.norm_eq_of_add_norm_lt_max (this.trans_le (by simp [u]))
    refine near _ fun r s => ?_
    rw [Matrix.sum_apply]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l hl => (norm_mul_le_of_le (norm_mul_le_of_le le_rfl (h.2 l))
      ((LF.norm_emb (cEmb σ) _).trans_le (𝔉.small l (Finset.ne_of_mem_erase hl) r s))).trans_eq ?_).trans_lt (inv_lt_one_of_one_lt₀ p1)
    rw [norm_pow, LocalModelProperties.norm_p, inv_pow, pow_succ]; field_simp
  simp only [lin_change, Sum.elim_comp_inl, Sum.elim_comp_inr, coord_half, F.side_emb]
  exact (𝔉.isThin.norm_coord 𝔈 hm hT hx hW).imp (key _ (c := fun i => 𝔈.coord true false (x (.inl i)))) (key _ (c := fun i => 𝔈.coord false true (x (.inr i))))

end Frame

end ArtinSoluble.L.Vec
