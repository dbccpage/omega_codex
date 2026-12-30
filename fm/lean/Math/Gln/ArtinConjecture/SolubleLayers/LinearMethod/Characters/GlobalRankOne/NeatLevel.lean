import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTestsDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.CharacterCase.GlobalRankOne
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc Op
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K]

section
variable {F : Type} [NormedField F] [IsUltrametricDist F] {x : F}
theorem geom (h : ‖x - 1‖ < 1) (N : ℕ) : ∃ e, ‖e‖ ≤ ‖x - 1‖ ∧ x ^ N - 1 = (N + e) * (x - 1) := by
  have x1 : ‖x‖ ≤ 1 := by simpa [h.le] using IsUltrametricDist.norm_add_le_max (x - 1) 1
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨e, a, b⟩ := ih
    refine ⟨N * (x - 1) + x * e, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_), by push_cast; linear_combination x * b⟩
    exacts [(norm_mul_le_of_le (IsUltrametricDist.norm_natCast_le_one _ _) le_rfl).trans_eq (one_mul _), (norm_mul_le_of_le x1 a).trans_eq (one_mul _)]

theorem norm_pow_pow {N : ℕ} (h : ‖x - 1‖ < ‖(N : F)‖) (n : ℕ) : ‖x ^ N ^ n - 1‖ = ‖(N : F)‖ ^ n * ‖x - 1‖ := by
  have N1 := IsUltrametricDist.norm_natCast_le_one F N
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨e, a, b⟩ := geom (h.trans_le N1) N
    have : ‖x ^ N - 1‖ = ‖(N : F)‖ * ‖x - 1‖ := by
      rw [b, norm_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (a.trans_lt h).ne', max_eq_left (a.trans h.le)]
    rw [pow_succ', pow_mul, ih ((this.trans_le (mul_le_of_le_one_left (norm_nonneg _) N1)).trans_lt h), this]; ring
end

def cw (w : RamanujanSelberg.Pl K) : (FiniteAdeles₈ K)ˣ →* w.adicCompletion K := ⟨⟨fun y => y.1 w, rfl⟩, fun _ _ => rfl⟩
def cg (w : RamanujanSelberg.Pl K) : FiniteAdelicGeneralLinear₂ K 1 →* w.adicCompletion K := (cw w).comp GeneralLinearGroup.det

theorem cg_eq (w) (g : FiniteAdelicGeneralLinear₂ K 1) : cg w g = g.1 0 0 w := congrArg (fun x : FiniteAdeles₈ K => x w) (det_fin_one g.1)
theorem continuous_cw (w : RamanujanSelberg.Pl K) : Continuous (cw w) := (RestrictedProduct.continuous_eval w).comp (Units.continuous_val (M := FiniteAdeles₈ K))
theorem ext_of_localComponent {x y : (FiniteAdeles₈ K)ˣ} (h : ∀ w, cw w x = cw w y) : x = y := Units.ext (DFunLike.ext _ _ h)
theorem cg_ext {x y : FiniteAdelicGeneralLinear₂ K 1} (h : ∀ w, cg w x = cg w y) : x = y := Units.ext <| Matrix.ext fun i j => by
  rw [Fin.eq_zero i, Fin.eq_zero j]; exact DFunLike.ext _ _ (by simpa only [cg_eq] using h)

open Classical in
theorem localComponent_part (S w) (y : (FiniteAdeles₈ K)ˣ) : cw w (part (K := K) S y) = if w ∈ S then cw w y else 1 := by
  change ind S w * (cw w y - 1) + 1 = _
  rw [ind_apply]; split_ifs <;> simp
open Classical in
theorem cg_part (S w) (y : FiniteAdelicGeneralLinear₂ K 1) : cg w (part (K := K) S y) = if w ∈ S then cg w y else 1 := by
  rw [cg_eq, cg_eq]; change ind S w * (y.1 0 0 w - 1) + 1 = _
  rw [ind_apply]; split_ifs <;> simp

theorem int_iff {w : RamanujanSelberg.Pl K} {x : w.adicCompletion K} : ‖x‖ ≤ 1 ↔ x ∈ w.adicCompletionIntegers K := Valued.toNormedField.norm_le_one_iff

theorem exists_idele (f : ∀ w : RamanujanSelberg.Pl K, w.adicCompletion K) (h0 : ∀ w, f w ≠ 0) (h : ∀ᶠ w in cofinite, ‖f w‖ = 1) : ∃ y, ∀ w, cw w y = f w :=
  ⟨.mkOfMulEqOne (⟨f, h.mono fun _ h => int_iff.1 h.le⟩ : FiniteAdeles₈ K) (⟨f⁻¹, h.mono fun _ h => int_iff.1 (by simp [h])⟩ : FiniteAdeles₈ K)
    (DFunLike.ext _ _ fun w => mul_inv_cancel₀ (h0 w)), fun _ => rfl⟩

theorem cpt_mem_KO_iff_norm_eq_one (w) (g : FiniteAdelicGeneralLinear₂ K 1) : cpt w g ∈ RamanujanSelberg.KO w 1 ↔ ‖cg w g‖ = 1 := by
  have le (g : FiniteAdelicGeneralLinear₂ K 1) : cpt w g ∈ RamanujanSelberg.KO w 1 → ‖cg w g‖ ≤ 1 := fun ⟨a, h⟩ => by
    rw [cg_eq, int_iff, ← show (a.1 0 0).1 = g.1 0 0 w from congrArg (·.1 0 0) h]; exact (a.1 0 0).2
  have g0 := ((Group.isUnit g).map (cg w)).ne_zero
  refine ⟨fun h => (le g h).antisymm ?_, fun h => ⟨GeneralLinearGroup.scalar _ (.mkOfMulEqOne ⟨_, int_iff.1 h.le⟩ ⟨(cg w g)⁻¹, int_iff.1 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ g0))), Units.ext <| Matrix.ext fun i j => by rw [Fin.eq_zero i, Fin.eq_zero j]; exact cg_eq w g⟩⟩
  have := le g⁻¹ (by rwa [map_inv, inv_mem_iff])
  rwa [map_inv, norm_inv, inv_le_one₀ (norm_pos_iff.2 g0)] at this

theorem exists_level (q : RamanujanSelberg.Pl K) : ∃ r > 0, ∃ U : Subgroup (FiniteAdelicGeneralLinear₂ K 1), IsNeat U ∧ ∀ g, g ∈ U ↔ (∀ w, ‖cg w g‖ = 1) ∧ ‖cg q g - 1‖ < r := by
  have fin : {x : K | IsOfFinOrder x ∧ x ≠ 1}.Finite := (Embeddings.finite_of_norm_le K ℂ 1).subset fun x ⟨h, _⟩ =>
    ⟨h.exists_pow_eq_one.elim fun n e => .of_pow e.1 (e.2 ▸ isIntegral_one), fun φ => (φ.toMonoidHom.isOfFinOrder h).norm_eq_one.le⟩
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (fin.image (algebraMap K (q.adicCompletion K))).isClosed.isOpen_compl 1
    fun ⟨x, h, e⟩ => h.2 ((algebraMap K (q.adicCompletion K)).injective (e.trans (map_one _).symm))
  have : T2Space (FiniteAdeles₈ K) := .of_injective_continuous (f := fun (x : FiniteAdeles₈ K) w => x w) DFunLike.coe_injective RestrictedProduct.continuous_coe
  let O : Submonoid (AdelicMatrix K 1) := (Z.K.Ad.integralFiniteAdeles₈ K).toSubmonoid.comap detMonoidHom
  let e : AdelicMatrix K 1 ≃ₜ FiniteAdeles₈ K := (Homeomorph.funUnique (Fin 1) _).trans (Homeomorph.funUnique (Fin 1) (FiniteAdeles₈ K))
  have hO : (O : Set (AdelicMatrix K 1)) = e ⁻¹' Z.K.Ad.integralFiniteAdeles₈ K := Set.ext fun x => .of_eq (congrArg (· ∈ Z.K.Ad.integralFiniteAdeles₈ K) (det_fin_one x))
  have m (g : FiniteAdelicGeneralLinear₂ K 1) : g.1 ∈ O ↔ ∀ w, ‖cg w g‖ ≤ 1 := forall_congr' fun w => int_iff.symm
  have hU : {g : FiniteAdelicGeneralLinear₂ K 1 | ∀ w, ‖cg w g‖ = 1} = O.units := Set.ext fun g => .trans (by
    rw [← forall_and]; refine forall_congr' fun w => ?_
    rw [map_inv, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((Group.isUnit g).map (cg w)).ne_zero), le_antisymm_iff]) ((m g).and (m g⁻¹)).symm
  have cl : IsClopen {g : FiniteAdelicGeneralLinear₂ K 1 | ‖cg q g - 1‖ < r} := by
    simp only [← dist_eq_norm]
    exact (IsUltrametricDist.isClopen_ball (1 : q.adicCompletion K) r).preimage (f := cg q) ((continuous_cw q).comp GeneralLinearGroup.continuous_det)
  refine ⟨r, r0, ⟨⟨⟨{g | ∀ w, ‖cg w g‖ = 1} ∩ {g | ‖cg q g - 1‖ < r}, fun {a b} h k => ⟨fun w => by simp [h.1 w, k.1 w], ?_⟩⟩, by simp, by simpa⟩,
    fun {a} h => ⟨fun w => by simp [h.1 w], ?_⟩⟩, ⟨IsOpen.inter ?_ cl.2, IsCompact.inter_right ?_ cl.1, fun γ a h o => ?_⟩, fun _ => .rfl⟩
  · rw [Set.mem_setOf, map_mul, ← sub_add_sub_cancel _ (cg q a), ← mul_sub_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by simpa [h.1 q] using k.2) h.2)
  · rw [Set.mem_setOf, ← one_mul ‖_‖, ← h.1 q, ← norm_mul, mul_sub_one, ← map_mul, mul_inv_cancel, map_one, norm_sub_rev]; exact h.2
  · rw [hU]; exact Submonoid.isOpen_units (U := O) (by rw [hO]; exact e.isOpen_preimage.2 Z.K.Ad.isOpen_integral_finiteAdeles₂)
  · rw [hU]; exact Submonoid.units_isCompact (by rw [hO]; exact e.isCompact_preimage.2 Z.K.Ad.isCompact_integral_finiteAdeles)
  have h : ‖cg q (a⁻¹ * iK K 1 γ * a) - 1‖ < r := h.2
  rw [(cg q).map_mul, mul_comm (cg q _), ← (cg q).map_mul, mul_inv_cancel_left, cg_eq, ← dist_eq_norm] at h
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Fin.eq_zero i, Fin.eq_zero j]
  exact by_contra fun ne => hr h ⟨γ.1 0 0, ⟨by simpa using (detMonoidHom.comp (Units.coeHom _)).isOfFinOrder o, ne⟩, rfl⟩

theorem exists_cond {S : Set (RamanujanSelberg.Pl K)} (fin : S.Finite) {N : ℕ} (hN : ¬ p ∣ N) (h : ∀ w ∈ S, (N : 𝓞 K) ∈ w.asIdeal) : ∃ V : OpenSubgroup (FiniteAdeles₈ K)ˣ,
    ∀ χ : (FiniteAdeles₈ K)ˣ →* ℂ_[p], Continuous χ → (∀ y, ‖χ y ^ 2 - 1‖ < 1) → ∀ u ∈ V, χ (part S u) = 1 := by
  refine ⟨⟨⨅ (χ : (FiniteAdeles₈ K)ˣ →* ℂ_[p]) (_ : Continuous χ) (_ : ∀ y, ‖χ y ^ 2 - 1‖ < 1), (χ.comp (part S)).ker, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_⟩,
    fun χ a b u h => Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h χ) a) b⟩
  have cz (w : RamanujanSelberg.Pl K) : CharZero (w.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have N0 (w : RamanujanSelberg.Pl K) : (N : w.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 fun h => hN (h ▸ dvd_zero _)
  have N1 w (hw : w ∈ S) : ‖(N : w.adicCompletion K)‖ < 1 := by simpa only [map_natCast] using (FinitePlace.norm_lt_one_iff_mem K w _).2 (h w hw)
  have sq (F : Type) [NormedField F] [CompleteSpace F] [CharZero F] {n : F} (a : n ≠ 0) (b : ‖n‖ < 1) : ∀ᶠ u : F in 𝓝 1, ∃ x, ‖x - 1‖ < ‖n‖ ∧ x ^ 2 = u := by
    letI : NontriviallyNormedField F := .ofNormNeOne ⟨n, a, b.ne⟩
    have := (hasStrictDerivAt_pow 2 (1 : F)).map_nhds_eq (by simp)
    rw [one_pow] at this; rw [← this]
    exact image_mem_map (eventually_norm_sub_lt 1 (norm_pos_iff.2 a))
  filter_upwards [fin.eventually_all.2 fun w hw => ((continuous_cw w).tendsto 1).eventually (sq _ (N0 w) (N1 w hw))] with u hu
  have (w : RamanujanSelberg.Pl K) : ∃ x, ‖x‖ = 1 ∧ x ^ 2 = cw w (part S u) ∧ Tendsto (x ^ N ^ ·) atTop (𝓝 1) := by
    rw [localComponent_part]; split_ifs with hw; swap; · exact ⟨1, by simp⟩
    obtain ⟨x, a, b⟩ := hu w hw
    have l := a.trans (N1 w hw)
    refine ⟨x, by simpa [l.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using l.ne), b, ?_⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simpa only [norm_pow_pow a, zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (N1 w hw)).mul_const ‖x - 1‖
  choose x x1 x2 x3 using this
  obtain ⟨y, hy⟩ := exists_idele x (fun w => norm_ne_zero_iff.1 (by simp [x1])) (.of_forall x1)
  have tv (z : ℕ → (FiniteAdeles₈ K)ˣ) (a : ∀ n w, ‖cw w (z n)‖ ≤ 1) (b : ∀ w, Tendsto (cw w <| z ·) atTop (𝓝 1)) : Tendsto (fun n => (z n).1) atTop (𝓝 1) :=
    ((RestrictedProduct.isEmbedding_structureMap (A := fun w : RamanujanSelberg.Pl K => (w.adicCompletionIntegers K : Set (w.adicCompletion K)))
      (𝓕 := cofinite)).continuous.tendsto fun _ => ⟨1, one_mem _⟩).comp
      (f := fun n w => ⟨_, int_iff.1 (a n w)⟩) (tendsto_pi_nhds.2 fun w => tendsto_subtype_rng.2 (b w))
  have t : Tendsto (y ^ N ^ ·) atTop (𝓝 1) := Units.isEmbedding_embedProduct.tendsto_nhds_iff.2
    ((tv (y ^ N ^ ·) (by simp [hy, x1]) (by simpa [hy] using x3)).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp
      (tv (fun n => (y ^ N ^ n)⁻¹) (by simp [hy, x1]) fun w => by simpa [hy] using (x3 w).inv₀ one_ne_zero)))
  simp only [SetLike.mem_coe, Subgroup.mem_iInf]
  intro χ c s
  have n1 : ‖(N : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]; exact hp.1.coprime_iff_not_dvd.2 hN
  have := ((((c.tendsto 1).comp t).pow 2).sub_const 1).norm
  simp only [Function.comp, map_pow, pow_right_comm _ _ 2, norm_pow_pow ((s y).trans_eq n1.symm), n1] at this
  change χ (part S u) = 1
  rw [← ext_of_localComponent (x := y ^ 2) (y := part S u) fun w => by rw [map_pow, hy, x2], map_pow, ← sub_eq_zero]
  simpa using this
end ArtinSoluble.L.CharacterCase.GlobalRankOne
