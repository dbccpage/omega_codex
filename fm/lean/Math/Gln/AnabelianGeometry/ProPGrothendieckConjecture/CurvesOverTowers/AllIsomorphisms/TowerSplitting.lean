import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Reduction.Functions

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {V : X.ValuationRings} {t b : X.Ω} {ρ : Qb p}
theorem exists_sheet_splitting_tower (hp : p ≠ 2) (z : IsClassWithoutForm A e) (h : A.AllClassesExpandOnSheet t V ρ b) {H : Subgroup X.Au} (l : H ≤ A.J) {t' V' ρ' b'} (ht : Transcendental (Qb p) t') (le : H ≤ X.PointwiseFixingSubgroup (insert t' X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ H)) (sh : IsSheetOverDisc X t' ∅ H V' ρ' b')
    (i : PadicSimpsonCocycles.SheetPlacesOverDisc X t' V' ρ' b' ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (m : ℕ) : ∃ b₁, IsSheetOverDisc X t' ∅ {s ∈ H | (p : ℤ_[p]) ^ m ∣ e s} V' ρ' b₁ ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X t' V' ρ' b₁ ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t' V' ρ' b' := by
  obtain ⟨c, φ, L⟩ := h.2 e z.1
  obtain ⟨rfl, rfl⟩ := z.2 _ _ _ _ _ _ L
  obtain ⟨y, f, q, -, ei, u⟩ := L.2.2.2 m
  rw [l1_ap, map_zero, ZMod.val_zero, pow_zero, one_mul] at q
  subst q
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have n W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t' V' ρ' b') : y ∈ W ∧ ‖X.ev W y ^ p ^ m - 1‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
    have a := mem_place_of_pow_mem (NeZero.ne _) (u W (i w)).1
    have c := (u W (i w)).2
    beta_reduce at c
    rw [show ser (0 : ℕ → ℂ_[p]) _ = 0 by simp [ser], NormedSpace.exp_zero, place_ev_pow w.1.1 a, PadicComplex.coe_eq, ← map_one (algebraMap (Qb p) ℂ_[p]), ← map_sub, norm_algebraMap', ← le_div_iff₀ (by positivity), one_div, ← inv_pow] at c
    exact ⟨a, c⟩
  have n1 := s0_one ((n _ sh.2.1).2.trans_lt (pow_lt_one₀ (by positivity) l2_q1 m.succ_ne_zero))
  have n0 := norm_ne_zero_iff.1 (n1.trans_ne one_ne_zero)
  have y0 := ne_zero_pow (NeZero.ne _) n0
  have k s (j : s ∈ H) : s (X.c (X.ev V' y)⁻¹ * y) = X.c (X.ζ m ^ (e s).appr m) * (X.c (X.ev V' y)⁻¹ * y) := by rw [map_mul, (mem_Fx_insert_Cs_iff.1 (le j)).2, ei s (l j), map_pow, mul_left_comm]
  have o : X.ev V' (X.c (X.ev V' y)⁻¹ * y) = 1 := by rw [place_ev_c_mul sh.2.1.1.1 _ (n _ sh.2.1).1, inv_mul_cancel₀ y0]
  obtain ⟨b₁, s1, s2⟩ := sl_holds p X hp H ⟨t', b', (X.c (X.ev V' y)⁻¹ * y) ^ p ^ m, V', ρ'⟩ ht le g sh (fun s j => by
    show s (_ ^ _) = _ ^ _
    rw [map_pow, k s j, mul_pow (X.c (_ ^ _)), ← map_pow, pow_right_comm, (X.ep m).1.pow_eq_one, one_pow, map_one, one_mul]) _ _ (NeZero.ne (p ^ m)) rfl o fun W w => by
    have a := mul_mem (c_mem_valuationSubring w.1.1 (X.ev V' y)⁻¹) (n W w).1
    refine ⟨pow_mem a _, .inl ?_⟩
    show ‖X.ev W (_ ^ _) - 1‖ * p ≤ _
    rw [place_ev_pow w.1.1 a, place_ev_c_mul w.1.1 _ (n W w).1, inv_mul_eq_div, div_pow, div_sub_one n0, norm_div, n1, div_one, Nat.cast_pow, norm_pow, norm_prime_padicAlgClosure, ← le_div_iff₀ p0, div_eq_mul_inv, ← pow_succ, ← sub_add_sub_cancel _ 1]
    exact norm_add_le_of_norm_le₂ (n W w).2 ((norm_sub_rev _ _).trans_le (n _ sh.2.1).2)
  refine ⟨b₁, (Set.ext fun s => and_congr_right fun j => ?_ : _ = {s ∈ H | (p : ℤ_[p]) ^ m ∣ e s}) ▸ s1, fun W w => ((s2 W).1 w).1⟩
  rw [k s j, mul_eq_right₀ fun x => by simp [x, place_ev_zero sh.2.1.1.1, -map_inv₀] at o, map_eq_one_iff _ X.c.injective, ← pow_zero (X.ζ m), compatibleRoot_pow_eq_pow_iff_natCast_eq X.ep, natCast_appr_eq_toZModPow₂, Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
theorem localInvarianceWithoutForm_holds : LocalInvarianceWithoutForm := by
  intro p _ X hp A e t V ρ b g z h n fx gt gV _ W w u j q
  obtain ⟨ht, hJ, -, sh, -⟩ := h.1
  replace w := (Sh_and_Sp_subset_of_norm_le sh (r := p * ρ) (mul_ne_zero (NeZero.ne _) sh.1) (by rw [norm_mul, norm_prime_padicAlgClosure]; exact mul_le_of_le_one_left (norm_nonneg _) l2_q1.le)).2 w
  refine PadicInt.ext_of_toZModPow.1 fun m => ((PadicInt.ker_toZModPow m).ge (Ideal.mem_span_singleton.2 ?_)).trans (map_zero _).symm
  obtain ⟨c, s1, i⟩ := exists_sheet_splitting_tower hp z h le_rfl ht (l1_le hJ) (l1_cs A).2 sh le_rfl m
  have s2 := l2_sh s1 g (J' := {s ∈ A.J | (p : ℤ_[p]) ^ m ∣ e s}) fun s => and_congr ((normalizes_inv n).1 s) (by rw [show e (g⁻¹ * s * g) = e s from congrFun fx s])
  obtain ⟨Y, y, q'⟩ := (s1.2.2.2.1 _ w.1.2.2).2.1
  obtain ⟨s, k, rfl⟩ := exists_smul_eq_of_ev_eq ht sh (i y) w q'
  have y' := (smul_mem_sheet_places_iff s1 g).2 y
  rw [gt, gV] at s2 y'
  have a := (n.1 s).2 k
  have E (b) : PadicSimpsonCocycles.SheetPlacesOverDisc X t V (X.res g ρ) b = PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := by simp only [PadicSimpsonCocycles.SheetPlacesOverDisc, norm_padicAbsGaloisGroup_apply]
  have := (s1.2.2.2.2 _ (l1_le hJ (mul_mem (mul_mem (inv_mem k) j) a)) _ (E c ▸ s0_sub hp ht s2 (by simpa only [PadicSimpsonCocycles.IsSheetOverDisc, E, norm_padicAbsGaloisGroup_apply, map_ne_zero] using s1) y') (by
    rwa [← mul_smul, show s⁻¹ * u * (g * s * g⁻¹) * g = s⁻¹ * (u * g * s) by group, mul_smul, mul_smul, q, inv_smul_smul])).2
  rwa [z.1.1 _ (mul_mem (inv_mem k) j) _ a, z.1.1 _ (inv_mem k) _ j, vertexHom_map_inv z.1 k, show e (g * s * g⁻¹) = e s from (congrFun fx _).symm.trans (congrArg e (by group)), neg_add_cancel_comm] at this
theorem verticesSplit_holds : VerticesSplit := by
  intro p _ X hp A e a d N χ v n A₁ z zo hm vx i le eA ⟨s₀, s1, s2, s3⟩
  let H : Subgroup X.Au := ⟨⟨⟨{s ∈ A.J | p • χ s = 0}, fun a c => ⟨mul_mem a.1 c.1, by rw [hm.1 _ a.1 _ c.1, smul_add, a.2, c.2, add_zero]⟩⟩, one_mem _, by simp [map_one_eq_zero_of_hom hm]⟩, fun a => ⟨inv_mem a.1, by rw [vertexHom_map_inv hm a.1, smul_neg, a.2, neg_zero]⟩⟩
  obtain ⟨K, o, zK⟩ := hm.2.2 {0} rfl
  obtain ⟨ht, hJ, sh, cu, -, mv⟩ := vx
  obtain ⟨b, h, j⟩ := exists_sheet_splitting_tower hp z zo.2.2.2.2 (H := H) (fun _ m => m.1) ht (fun _ m => l1_le hJ m.1) (l1_up o (H' := H) (fun s m => ⟨o.1 m, by simp [show χ s = 0 from zK s m]⟩) fun _ m => m.1).2.1 sh i n
  refine ⟨b, fun δ m c => ?_⟩
  have g := mem_Fx_insert_Cs_iff.1 (l1_le hJ m)
  have E : PadicSimpsonCocycles.SheetPlacesOverDisc X v.t (δ • v.V) v.ρ (δ b) = δ • PadicSimpsonCocycles.SheetPlacesOverDisc X v.t v.V v.ρ b := Set.ext fun W => by
    obtain ⟨W, rfl⟩ := MulAction.surjective δ W
    simpa only [g.1, res_eq_one_of_mem_J m, AlgEquiv.one_apply, Set.smul_mem_smul_set_iff] using smul_mem_sheet_places_iff h δ
  have su W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X v.t (δ • v.V) v.ρ (δ b)) : W ∈ v.P := by
    rw [E] at w
    obtain ⟨W, w, rfl⟩ := w
    refine ⟨smul_mem_PP_of_mem_Fx_insert_Cs (l1_le hJ m) (j w).1, ?_⟩
    rw [← sh.2.2.1 δ ⟨m, by simp [c]⟩, ev_smul_apply_of_fixes_c w.1.1 g.2 (s0_val sh W w.1).1]; exact (j w).2
  have ev : X.ev (δ • v.V) v.t = X.ev v.V v.t := by rw [← ev_smul_apply_of_fixes_c sh.2.1.1.1 g.2 sh.2.1.1.2.1, g.1]
  refine ⟨⟨ht, le.1.1.trans hJ, ?_, fun W w => ⟨le.2 ▸ (cu W (su W w)).1, (cu W (su W w)).2.1, by simpa only [SheetVertexData.S, ev] using (cu W (su W w)).2.2⟩, ⟨s₀, s1, by rwa [Set.indicator_of_mem s1], by rwa [Set.indicator_of_mem s1]⟩, fun s k => ?_⟩, E, j⟩
  · have := l2_sh h δ (J' := {s ∈ A₁.J | p • Set.indicator A₁.J χ s = 0}) fun s => by
      rw [show (_ ∈ {s ∈ A₁.J | _}) ↔ s ∈ A₁.J ∧ p • χ s = 0 from and_congr_right fun k => by rw [Set.indicator_of_mem k], eA, and_right_comm, ← show χ (δ⁻¹ * s * δ) = χ s from congrFun (cj_eq_self_of_mem_J hm m) s, ← show e (δ⁻¹ * s * δ) = e s from congrFun (cj_eq_self_of_mem_J z.1 m) s]
      exact and_congr_left' (and_congr_left' ((normalizes_inv (normalizes_of_mem_group m)).1 s))
    rwa [g.1, res_eq_one_of_mem_J m] at this
  · rw [Set.indicator_of_mem k]
    exact fun q => (mv s (le.1.1 k) q).imp_right fun x y => (x y).imp fun _ w => ⟨w.1, fun W u => w.2 W (su W u)⟩
end ProPGrothendieck.CurvesOverTowers
