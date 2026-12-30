import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.CMExtension
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CochainData

noncomputable section
namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open NumberField Module
open scoped Z.K Matrix
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]

structure Frame (X : Z.K.CMTypeData k p) (r : ℕ) (V Mx : Set (Pl K)) (n : Type) extends Setup X r V Mx where
  b : Basis n k K
  b_int : ∀ i, DividesAt V 1 (b i)
  repr_int : ∀ x, DividesAt V 1 x → ∀ i, DividesAt V 1 (algebraMap k K (b.repr x i))
  ω : X.Φ → ℂ
  ω_unit : ∀ s, ‖X.Ω s / X.ι (ω s)‖ = 1

namespace Frame
variable {X : Z.K.CMTypeData k p} {r N : ℕ} {V Mx : Set (Pl K)} {n : Type} [Fintype n] [DecidableEq n] (S : Frame X r V Mx n)

theorem ω_ne (s) : S.ω s ≠ 0 := fun e => by simpa [e] using S.ω_unit s

def co : K ≃ₗ[k] n → k := S.b.equivFun

def ρ : Kˣ →* GL n k := Units.map (Algebra.leftMulMatrix S.b).toMonoidHom

def y : K ≃ₗ[k] n → k := S.b.traceDual.equivFun

theorem ρ_apply (g : Kˣ) (i j) : (S.ρ g).val i j = S.co (g * S.b j) i := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem ρ_co (g : Kˣ) (x : K) : (S.ρ g).val *ᵥ S.co x = S.co (g * x) := Algebra.leftMulMatrix_mulVec_repr _ _ _

theorem y_apply (z : K) (i) : S.y z i = Algebra.trace k K (z * S.b i) := S.b.traceDual_repr_apply z i

theorem y_co (z x : K) : S.y z ⬝ᵥ S.co x = Algebra.trace k K (z * x) := by
  conv_rhs => rw [← S.b.sum_equivFun x, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [y_apply, mul_smul_comm, map_smul, mul_comm]; rfl

theorem y_ρ (z : K) (g : Kˣ) : S.y z ᵥ* (S.ρ g).val = S.y (z * g) :=
  dotProduct_eq _ _ (S.co.surjective.forall.2 fun x => by rw [← Matrix.dotProduct_mulVec, ρ_co, y_co, y_co, mul_assoc])

theorem dvd_y {z : K} (h : DividesAt V ((p ^ N : ℕ) : K) z) : EisensteinKronecker.Dvd X N (S.y z) := fun a => by
  have := hp.out.pos
  change ‖X.ι (a.2.1 (S.y z a.1))‖ * _ ≤ _
  rw [← le_div_iff₀ (by positivity), y_apply, (S.trace_norm _ _).1, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
    (S.dividesAt_iff_norm_le.1 (h.dividesAt_mul_right (S.b_int _)) i).trans (by simp [norm_p])

theorem isAut (g : UnitsAt V) : EisensteinKronecker.IsAut X (S.ρ g) := by
  have (g : UnitsAt V) (i : n) : EisensteinKronecker.Dvd X 0 ((S.ρ g).val i) := Prod.forall.2 fun j => S.res_surj.forall.2 fun s => by
    simpa [Z.K.emb, ρ_apply, Setup.res_apply, co] using S.dividesAt_iff_norm_le.1 (S.repr_int _ ((S.b_int j).dividesAt_mul_left (.unit g)) i) s
  exact fun i => ⟨this g i, map_inv S.ρ g.1 ▸ this g⁻¹ i⟩

theorem exists_co : ∃ D : ℕ, D ≠ 0 ∧ ∀ x, IsIntegral ℤ x → ∀ i, IsIntegral ℤ (D * S.co x i) := by
  obtain ⟨D, ne, h⟩ := exists_den fun a : _ × n => S.co (integralBasis K a.1) a.2
  refine ⟨D, ne, fun x hx i => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((mem_span_integralBasis K (x := x)).2 ⟨⟨x, hx⟩, rfl⟩)
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, mul_smul_comm]
  exact .sum _ fun j _ => (h (j, i)).zsmul _

theorem dual_int (i : n) : DividesAt V 1 (p ^ finrank ℚ K * S.b.traceDual i) := by
  obtain ⟨D, ne, h⟩ := S.exists_co
  obtain ⟨ε, g, e, d⟩ := S.exists_eps (c := (D : K)) (mod_cast ne)
  have := codifferent_bounded (x := ε • S.b.traceDual i) S.lt fun t => by
    rw [← Algebra.trace_trace (S := k), smul_mul_assoc, map_smul, mul_comm, ← Algebra.traceForm_apply,
      ← Basis.traceDual_repr_apply, Basis.traceDual_traceDual]
    refine Algebra.isIntegral_trace (.tower_bot (algebraMap k K).injective ?_)
    have := (h t t.2 i).algebraMap (B := K)
    rw [map_mul, map_natCast] at this
    rw [smul_eq_mul, map_mul, e]
    exact ((S.repr_int _ (.int t.2) i).dividesAt_mul_left (.unit g)).isInt ((DividesAt.int this).trans (d.mul .rfl))
  exact fun v m => by simpa [Algebra.smul_def, e, g.2 v m] using this v m

theorem exists_alpha {β : k} (β0 : β ≠ 0) {M : K} (M0 : M ≠ 0) : ∃ α : k, α ≠ 0 ∧ (∀ s : X.Φ, ‖X.ι (s.1 α)‖ = ‖X.ι (s.1 β)‖⁻¹) ∧
    ∀ x : n → k, (∀ i, IsIntegral ℤ (x i / α)) → DividesAt V 1 (S.co.symm x * algebraMap k K β) ∧ DividesAt Vᶜ M (S.co.symm x) := by
  obtain ⟨D, ne, h⟩ := exists_den S.b
  have b0 : algebraMap k K β ≠ 0 := by simpa
  obtain ⟨ε, g, e, d⟩ := S.exists_eps (c := algebraMap k K β * M * D) (by simp [ne, β0, M0])
  refine ⟨ε / β, div_ne_zero (fun h => g.1.ne_zero (by simp [← e, h])) β0, S.res_surj.forall.2 fun i => ?_, fun x hx => ?_⟩
  · simp [Setup.res_apply, e, S.norm_eq_one (g.2 _ (S.place_embedding_mem i))]
  have : S.co.symm x * algebraMap k K β = ∑ i, g.1 * S.b i * algebraMap k K (x i / (ε / β)) := by
    rw [co, Basis.equivFun_symm_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := g.1.ne_zero
    simp only [map_div₀, e, Algebra.smul_def]; field_simp
  rw [← dividesAt_mul_left_iff b0 (c := M), mul_comm _ (S.co.symm x), this]
  refine ⟨.sum fun i => .dividesAt_mul_right ((S.b_int i).dividesAt_mul_left (.unit g)) (.int (hx i).algebraMap),
    .sum fun i => .dividesAt_mul_right (.trans ?_ (d.mul .rfl)) (.int (hx i).algebraMap)⟩
  rw [mul_assoc _ (D : K)]; exact DividesAt.rfl.dividesAt_mul_right (.int (h i))

def vec (i : Fin (r + 1)) (a : n × X.Φ) : ℂ := if S.res i = a.2 then S.σ i (S.b.traceDual a.1) / S.ω (S.res i) else 0

theorem sum_vec (z : n × X.Φ → ℂ) : ∑ i, (S.ω (S.res i) * ∑ j, z (j, S.res i) * S.σ i (S.b j)) • S.vec i = z := by
  ext ⟨a, s⟩
  trans ∑ j, z (j, s) * s.1 (Algebra.trace k K (S.b j * S.b.traceDual a))
  swap; · simp
  simp only [(S.trace_norm _ _).1, Finset.sum_filter, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, vec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have := S.ω_ne s
  split_ifs with h
  · simp only [h, map_mul, smul_eq_mul]; field_simp
  · simp

def v : Basis (Fin (r + 1)) ℂ (n × X.Φ → ℂ) := basisOfTopLeSpanOfCardEqFinrank S.vec
  (fun z _ => (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨_, S.sum_vec z⟩) (by simpa [finrank_eq_card_basis S.b] using S.card)

theorem coe_v : ⇑S.v = S.vec := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

theorem repr_v (z i) : S.v.repr z i = S.ω (S.res i) * ∑ j, z (j, S.res i) * S.σ i (S.b j) := by
  conv_lhs => rw [← S.sum_vec z, ← coe_v, Basis.repr_sum_self]

theorem sum_σ (b : Basis n k K) (x : K) (i) : ∑ j, (S.res i).1 (b.equivFun x j) * S.σ i (b j) = S.σ i x := by
  simp only [Setup.res_apply, ← map_mul, ← Algebra.smul_def, ← map_sum, b.sum_equivFun]

theorem repr_emb (x : K) (i) : S.v.repr (Z.K.emb X.Φ (S.co x)) i = S.ω (S.res i) * S.σ i x :=
  (S.repr_v _ _).trans (congrArg _ (S.sum_σ S.b x i))

theorem repr_gl (g : Kˣ) (z i) : S.v.repr ((X.gl (S.ρ g)).val *ᵥ z) i = S.σ i g * S.v.repr z i := by
  have (j : n) (s : X.Φ) : ((X.gl (S.ρ g)).val *ᵥ z) (j, s) = ∑ l, z (l, s) * s.1 ((S.ρ g).val j l) := by
    simp [Z.K.CMTypeData.gl, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, mul_comm]
  simp only [repr_v, this, Finset.sum_mul]
  rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum _ _ (S.σ i g)]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  simp only [mul_assoc, ← Finset.mul_sum, ρ_apply, co, sum_σ, map_mul]; ring

theorem eig_eq (g : Kˣ) (i) : EisensteinKronecker.eig S.v (X.gl (S.ρ g)) i = S.σ i g := by simp [EisensteinKronecker.eig, repr_gl]

theorem isDiag (g : Kˣ) : EisensteinKronecker.IsDiag S.v (X.gl (S.ρ g)) := fun i => S.v.ext_elem fun j => by
  by_cases h : i = j <;> simp [eig_eq, repr_gl, h]

theorem det_eq (g : Kˣ) : (X.gl (S.ρ g)).val.det = ∏ i, S.σ i g := by
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix S.v, ← Matrix.det_diagonal]
  congr 1; ext i j
  by_cases h : i = j <;> simp [LinearMap.toMatrix_apply, repr_gl, h]

theorem sum_y (z : K) (i) : ∑ a : n × X.Φ, X.Ω a.2 * X.ι (Z.K.emb X.Φ (S.y z) a * S.v i a) =
    X.Ω (S.res i) / X.ι (S.ω (S.res i)) * X.ι (S.σ i z) := by
  rw [← S.sum_σ S.b.traceDual z, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single (S.res i) fun s h => by simp [coe_v, vec, h.symm]]
  simp [coe_v, vec, Z.K.emb, y]; ring

theorem norm_v {B : ℝ} (h : ∀ s, p ^ (2 * (r + 1)) / ‖X.ι (S.ω s)‖ ≤ B) (i a) : ‖X.ι (S.v i a)‖ ≤ B := by
  refine le_trans ?_ (h (S.res i))
  rw [coe_v, vec]; split_ifs
  · have := hp.out.pos
    rw [map_div₀, norm_div]; gcongr
    rw [← inv_mul_le_one₀ (by positivity)]
    simpa [S.degree, norm_p] using S.dividesAt_iff_norm_le.1 (S.dual_int a.1) i
  · rw [map_zero, norm_zero]; positivity

variable {u : Fin r → Kˣ} {m : ℕ}

theorem closure_ρ (u : Fin r → Kˣ) : Subgroup.closure (Set.range fun j => S.ρ (u j)) = (Subgroup.closure (Set.range u)).map S.ρ := by
  rw [MonoidHom.map_closure, ← Set.range_comp]; rfl

theorem _root_.ArtinSoluble.C.Zeta.MixedLevelCochains.IsFund.le (h : IsFund u) (m : ℕ) : Subgroup.closure (Set.range fun j => u j ^ m) ≤ GlobalUnits K :=
  (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun j => (GlobalUnits K).pow_mem (h.un j) m)

theorem isTorus (h : IsFund u) (m0 : m ≠ 0) : EisensteinKronecker.IsTorus X S.v fun j => S.ρ (u j ^ m) where
  bounded := by
    obtain ⟨D, D0, hD⟩ := S.exists_co
    obtain ⟨E, E0, hE⟩ := exists_den S.b
    refine ⟨D * E, mul_ne_zero D0 E0, ?_⟩
    rw [closure_ρ]
    rintro _ ⟨g, hg, rfl⟩ i j
    have := hD (E • (g * S.b j)) (by
      rw [nsmul_eq_mul, mul_left_comm]; exact ((DividesAt.unit ⟨g, h.le m hg⟩).isInt (by simp [DividesAt])).mul (hE j)) i
    rw [map_nsmul] at this
    simpa [ρ_apply, mul_assoc] using this
  norm j := by simp only [eig_eq]; exact S.norm_prod_embeddings_unit ((GlobalUnits K).pow_mem (h.un j) m)
  indep := by
    simp only [eig_eq]
    refine Fintype.linearIndependent_iff.2 fun c hc => h.indep c (S.bij.2.forall.2 ?_)
    rintro (i | i) <;> simpa [mul_left_comm (c _), ← Finset.mul_sum, m0] using congrFun hc i
  aniso := by
    refine ⟨‖∏ i, S.ω (S.res i)‖ / (exists_den S.b).choose ^ (r + 1), ?_⟩
    obtain ⟨D0, hD⟩ := (exists_den S.b).choose_spec
    generalize (exists_den S.b).choose = D at *
    refine ⟨div_pos (norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun _ _ => S.ω_ne _)) (by positivity), ?_⟩
    rintro z ⟨l, e : Z.K.emb X.Φ (fun i => (l i : k)) = z⟩ ne
    obtain ⟨x, hx⟩ := S.co.surjective fun i => (l i : k)
    rw [← e, ← hx] at ne ⊢
    obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, (t : K) = D * x := by
      refine ⟨⟨D * x, show IsIntegral ℤ _ from ?_⟩, rfl⟩
      rw [← S.b.sum_equivFun x, Finset.mul_sum, ← co, hx]
      exact .sum _ fun i _ => by rw [mul_smul_comm, Algebra.smul_def]; exact (l i).isIntegral_coe.algebraMap.mul (hD i)
    have x0 : x ≠ 0 := by rintro rfl; simp at ne
    have : 1 ≤ ‖∏ i, S.σ i t‖ := by
      rw [← one_le_sq_iff₀ (norm_nonneg _), ← S.abs_norm, ← Algebra.coe_norm_int]
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.2 (show t ≠ 0 by rintro rfl; simp [D0, x0] at ht))
    simp only [repr_emb, Finset.prod_mul_distrib, norm_mul]
    rw [div_le_iff₀ (by positivity), mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg _) (by simpa [ht, Finset.prod_mul_distrib, mul_comm] using this)

end Frame
end ArtinSoluble.C.Zeta.MixedLevelCochains
