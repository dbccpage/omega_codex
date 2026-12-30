import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {V O : Subgroup Y.Q} {t u : MulAut Y.Q}
theorem conj_stabilizes_of_isOpen_of_mem (o : IsOpen (V : Set Y.Q)) {c} (m : c ∈ V) : IsOpenInvariant (conj c) V := ⟨o, fun y => (V.le_normalizer m y).symm⟩
variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (vu : IsVirtuallyUnipotentOnLayers D) (rt : UnipotentRoots) (ro : RootsMapOntoRoots) (le : V ≤ O)
include hD vu rt ro le
theorem rk_tw (m : t ∈ D) {n : ℕ} {q} (mq : q ∈ O) (e : u = t ^ n * conj q) (kV : IsOpenInvariant u V) (gV : ∃ N, IsUnipotentLogarithm V u N) (kO : IsOpenInvariant t O) (gO : ∃ N, IsUnipotentLogarithm O t N) {r} {c : Fin r → O} (h : SO.U.HasRootsOnCharacters O t (SaturatedLogarithmImage D O) c) (i j) (ne : SaturatedLogarithmImage D O ≠ O) :
    ∃ y' ∈ V, ∃ M ≠ 0, ∃ y₁, IsRootDifference D V y₁ ∧ y' ^ (M : ℕ) * y₁⁻¹ ∈ SaturatedLogarithmImage D V ∧ y' * (((c i).1 * (c j).1⁻¹) ^ n)⁻¹ ∈ SaturatedLogarithmImage D O := by
  have ct := (hD t m).2.1
  have su : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ u := e ▸ (fdM Y).mul_mem ((fdM Y).pow_mem (hD t m).1 n) (fd_in Y q)
  have vp := virtuallyUnipotent_of_forall_characteristic su fun W w => by
    obtain ⟨a, a0, g⟩ := vu t m W w
    obtain ⟨M, M0, b, d, md, f⟩ := t1_P w.1 ct n q a0
    exact ⟨M, M0, e ▸ f ▸ isUnipotentOnForms_iff_exists_log.1 (isUnipotentOnForms_mul_conj (continuous_coe_pow (continuous_coe_pow ct a) b) (Ke_of_Cr w (continuous_coe_pow (continuous_coe_pow ct a) b)) md (isUnipotentOnForms_pow (isUnipotentOnForms_iff_exists_log.2 g) b))⟩
  obtain ⟨M, M0, b, d, md, f⟩ := t1_P kV.1 ct n q one_ne_zero
  rw [← e, pow_one] at f
  have f' : t ^ b = u ^ M * conj (⟨d, md⟩⁻¹ : V).1 := by simp [f]
  have g : ∃ N, IsUnipotentLogarithm V (t ^ b) N := f' ▸ isUnipotentOnForms_iff_exists_log.1 (isUnipotentOnForms_mul_conj (continuous_coe_pow su.1 M) (kV.pow M) (inv_mem md) (isUnipotentOnForms_pow (isUnipotentOnForms_iff_exists_log.2 gV) M))
  have k1 := trivialMod_saturatedLogarithmImage (pow_mem m b) (continuous_coe_pow ct b) (f' ▸ (kV.pow M).mul (conj_stabilizes_of_isOpen_of_mem kV.1 (inv_mem md))) g
  have k2 := trivialOnQuotient_of_unipotent_of_pow M0 rk_st su.1 kV (isUnipotentOnForms_iff_exists_log.2 gV) k1 md f
  have k3 := trivialMod_saturatedLogarithmImage m ct kO gO
  have k4 := trivialOnQuotient_of_unipotent_of_pow one_ne_zero rk_st su.1 (e ▸ (kO.pow n).mul (conj_stabilizes_of_isOpen_of_mem kO.1 mq)) (e ▸ isUnipotentOnForms_mul_conj (continuous_coe_pow ct n) (kO.pow n) mq (isUnipotentOnForms_pow (isUnipotentOnForms_iff_exists_log.2 gO) n)) (trivialOnQuotient_pow k3 n) mq ((pow_one u).trans e)
  obtain ⟨r', c', h'⟩ := rt p Y V _ u _ kV.1 rk_st k2 gV.choose_spec vp
  choose s hs using (ro p Y u O V _ _ le (saturatedLogarithmImage_mono hD kV.1 le) kV.1 rk_st rk_st vp _ r r' _ c' gV.choose_spec k4 k2 (e ▸ liesOverRationalPointOutside_pow_mul_conj kO.1 k3 h n ⟨q, mq⟩) h' ne).1
  refine ⟨_, (c' (s i) * (c' (s j))⁻¹).2, M, M0, _, ⟨_, pow_mem m b, r', _, s i, s j, g, k1, f' ▸ liesOverRationalPointOutside_pow_mul_conj kV.1 k2 h' M _, rfl⟩, mem_saturatedLogarithmImage_iff.2 ⟨?_, fun l a _ => ?_⟩, mem_saturatedLogarithmImage_iff.2 ⟨?_, fun l a z => ?_⟩⟩
  · exact ((c' (s i) * (c' (s j))⁻¹) ^ M * (c' (s i) ^ M * ⟨d, md⟩⁻¹ * (c' (s j) ^ M * ⟨d, md⟩⁻¹)⁻¹)⁻¹).2
  · obtain ⟨φ, w⟩ := exists_monoidHom_eq_form a
    exact (w ((c' (s i) * (c' (s j))⁻¹) ^ M * (c' (s i) ^ M * ⟨d, md⟩⁻¹ * (c' (s j) ^ M * ⟨d, md⟩⁻¹)⁻¹)⁻¹)).trans (by simp)
  · exact mul_mem (le (Subtype.prop _)) ((c i * (c j)⁻¹) ^ n)⁻¹.2
  obtain ⟨φ, w⟩ := exists_monoidHom_eq_form a
  have x i := (w ((c i ^ n * ⟨q, mq⟩)⁻¹ * Subgroup.inclusion le (c' (s i)))).symm.trans ((mem_saturatedLogarithmImage_iff.1 (hs i)).2 l a z)
  refine (w (Subgroup.inclusion le (c' (s i)) * (Subgroup.inclusion le (c' (s j)))⁻¹ * ((c i * (c j)⁻¹) ^ n)⁻¹)).trans ?_
  have x1 := x i
  have x2 := x j
  simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul] at x1 x2 ⊢
  linear_combination x1 - x2
theorem rk_dn (o : IsOpen (V : Set Y.Q)) (ne : SaturatedLogarithmImage D O ≠ O) {y} (h : IsRootDifference D O y) : ∀ᶠ n in atTop, ∃ y' ∈ V, ∃ M ≠ 0, ∃ y₁, IsRootDifference D V y₁ ∧ y' ^ (M : ℕ) * y₁⁻¹ ∈ SaturatedLogarithmImage D V ∧ y' * (y ^ p ^ n)⁻¹ ∈ SaturatedLogarithmImage D O := by
  obtain ⟨t, m, r, c, i, j, g, k, h, rfl⟩ := h
  exact (eventually_prime_pow_stabilizes_and_unipotent hD o vu m).mono fun n a => rk_tw hD vu rt ro le m O.one_mem (by simp) a.1 a.2 (preserves_of_trivialOnQuotient (Subgroup.isOpen_mono le o) k) g h i j ne
theorem exists_rootDifference_pow_mul_inv_mem (o : IsOpen (V : Set Y.Q)) (ne : SaturatedLogarithmImage D O ≠ O) {y} (h : IsRootDifference D V y) : ∃ M ≠ 0, ∃ y₁, IsRootDifference D O y₁ ∧ y ^ (M : ℕ) * y₁⁻¹ ∈ SaturatedLogarithmImage D O := by
  obtain ⟨t, m, r, c, i, j, g, k, h, rfl⟩ := h
  obtain ⟨n, k', g'⟩ := (eventually_prime_pow_stabilizes_and_unipotent hD (Subgroup.isOpen_mono le o) vu m).exists
  obtain ⟨-, ⟨r', c', h'⟩, w⟩ := rk_tr hD o vu rt ro le (pow_mem m _) ((preserves_of_trivialOnQuotient o k).pow _) k' (rk_lp g _)
  choose s hs using (w _ _ c' (fun i => c i ^ p ^ n) h' (by simpa using liesOverRationalPointOutside_pow_mul_conj o k h (p ^ n) 1) ne).2
  refine ⟨p ^ n, NeZero.ne _, _, ⟨_, pow_mem m _, r', c', s i, s j, g', trivialMod_saturatedLogarithmImage (pow_mem m _) (continuous_coe_pow k.1 _) k' g', h', rfl⟩, mem_saturatedLogarithmImage_iff.2 ⟨mul_mem (le ((c i * (c j)⁻¹) ^ p ^ n).2) (c' (s i) * (c' (s j))⁻¹)⁻¹.2, fun l a z => ?_⟩⟩
  obtain ⟨φ, w⟩ := exists_monoidHom_eq_form a
  have x i := (w ((c' (s i))⁻¹ * Subgroup.inclusion le (c i) ^ p ^ n)).symm.trans ((mem_saturatedLogarithmImage_iff.1 (hs i)).2 l a z)
  refine (w ((Subgroup.inclusion le (c i) * (Subgroup.inclusion le (c j))⁻¹) ^ p ^ n * (c' (s i) * (c' (s j))⁻¹)⁻¹)).trans ?_
  have x1 := x i
  have x2 := x j
  simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul] at x1 x2 ⊢
  linear_combination x1 - x2
end ProPGrothendieck.SO.A
