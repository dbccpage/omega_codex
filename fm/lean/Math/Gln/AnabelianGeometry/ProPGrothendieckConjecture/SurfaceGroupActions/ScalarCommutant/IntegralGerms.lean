import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.B (ConvergesOnOpenPolydisc₄ openPolydiscSubalgebra gw_of_norm_coeff_le_one)
open ProPGrothendieck.SurfaceGroupOuterActions.M (s3O s3_X mk_cl cf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : Fr p} {T : Y.F → Y.F}
theorem integralGerm_key (rp : FamiliesFromGenerators₂) (o : EvOp T) {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (ρ : rootsOfUnity p ℂ_[p] → Y.Q →* Matrix n n (PS p Unit))
    (c : ∀ ζ k l I, Continuous fun y => ρ ζ y k l I) (b : ∀ ζ i k l I, ‖ρ ζ (Y.z i) k l I‖ ≤ 1 ∧ ‖(ρ ζ (Y.z i) - 1) k l 0‖ < 1) (q : ∀ i k l, isRootOfUnityGermFamily fun ζ => ρ ζ (Y.z i) k l)
    (k l) (a : ℂ_[p]) {F : _ → Y.Q → PS p Unit} (e : ∀ ζ y, F ζ y = a • ρ ζ y k l) (y) : (isRootOfUnityGermFamily fun ζ => F ζ y) ∧ isRootOfUnityGermFamily fun ζ => cf T (F ζ) y := by
  have f : ∀ ζ, IsIntegralFamily₂ (ρ ζ) := fun ζ => by
    obtain ⟨r, ⟨r1, r2⟩, -⟩ := rp.1 p Y Unit n _ (b ζ)
    refine (show r = ρ ζ from MonoidHom.ext (mem_closed_submonoid_of_generators₂ Y.pro Y.fr (r.eqLocusM (ρ ζ)) ?_ (congrFun r2))) ▸ r1
    show IsClosed {y | r y = ρ ζ y}
    simp only [← Matrix.ext_iff, Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun l => mk_cl (fun I => (r1 k l I).1) (c ζ k l)
  have t : ∀ y, isRootOfUnityGermFamily fun ζ => F ζ y := fun y => by
    simp only [e]
    refine isRootOfUnityGermFamily.sm ⟨fun ζ => gw_of_norm_coeff_le_one fun I => ((f ζ k l I).2 y).1, fun η ζ u h => ?_⟩ a
    obtain ⟨r, r1, r2⟩ := (rp.2 p Y Unit n _ (f (η * ζ))).2.2.2.2.2 (fun _ => u - 1) fun _ => h
    obtain ⟨s, s1, s2⟩ := (rp.2 p Y Unit n _ (f ζ)).2.2.2.2.2 (fun _ => η.1 * u - 1) fun _ => norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) h
    obtain rfl := (rp.1 p Y Empty n (s ∘ Y.z) fun i k l I => (s2 k l I).2 _).unique ⟨r2, funext fun i => Matrix.ext fun k l => funext fun I => by
      obtain rfl : I = 0 := Subsingleton.elim _ _
      exact (r1.2 _ k l).tsum_eq.symm.trans (((q i k l).2 η ζ u h).trans (s1.2 _ k l).tsum_eq)⟩ ⟨s2, rfl⟩
    exact (r1.2 y k l).tsum_eq.trans (s1.2 y k l).tsum_eq.symm
  have g := fun ζ => eval_coeffwise_operator_eq_operator_eval o (F := F ζ) (fun r u v => by
    obtain ⟨δ, d, w⟩ := (rp.2 p Y Unit n _ (f ζ)).1 r u v
    exact ⟨‖a‖, δ, d, fun I => by simp only [e]; exact hasAugmentationDecay_smul a (w k l I)⟩) y
  exact ⟨t y, fun ζ => (g ζ).1, fun η ζ u h => by rw [(g _).2 u h, (g _).2 _ (norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) h)]; simp only [fun y => (t y).2 η ζ u h]⟩
theorem smul_mem_integral_series {c : ℂ_[p]} (h : ‖c‖ ≤ 1) {f} (m : f ∈ s3O p Unit) : c • f ∈ s3O p Unit := fun I => by
  rw [map_smul, norm_smul]; exact mul_le_one₀ h (norm_nonneg _) (m I)
def tlN (c : rootsOfUnity p ℂ_[p] → Y.Q → PS p Unit) : Prop := (∀ ζ I, Continuous fun y => c ζ y I) ∧ ∀ i, (∀ ζ, c ζ (Y.z i) ∈ s3O p Unit) ∧ isRootOfUnityGermFamily fun ζ => c ζ (Y.z i)
theorem tlN.C {a : ℂ_[p]} (h : ‖a‖ ≤ 1) : tlN (Y := Y) fun _ _ => C a := ⟨fun _ _ => continuous_const, fun _ => ⟨fun _ => by simpa [smul_eq_C_mul] using smul_mem_integral_series h (one_mem _), isRootOfUnityGermFamily.C a⟩⟩
theorem tlN.sm {a : ℂ_[p]} (h : ‖a‖ ≤ 1) {c} (n : tlN (Y := Y) c) : tlN fun ζ y => a • c ζ y := ⟨fun ζ I => (n.1 ζ I).const_smul a, fun i => ⟨fun ζ => smul_mem_integral_series h ((n.2 i).1 ζ), (n.2 i).2.sm a⟩⟩
theorem isRootOfUnityGermFamily_triangular_entries (rp : FamiliesFromGenerators₂) (o : EvOp T) {a b : rootsOfUnity p ℂ_[p] → Y.Q →* PS p Unit} {m c d : _ → Y.Q → PS p Unit}
    (na : tlN fun ζ => a ζ) (nb : tlN fun ζ => b ζ) (nm : tlN m) (nc : tlN c) (nd : tlN d) (a0 : ∀ ζ i, ‖constantCoeff (a ζ (Y.z i)) - 1‖ < 1) (b0 : ∀ ζ i, ‖constantCoeff (b ζ (Y.z i)) - 1‖ < 1)
    (lm : ∀ ζ x y, m ζ (x * y) = a ζ x * m ζ y + m ζ x * b ζ y) (lc : ∀ ζ x y, c ζ (x * y) = c ζ x + b ζ x * c ζ y)
    (ld : ∀ ζ x y, d ζ (x * y) = d ζ x + a ζ x * d ζ y + m ζ x * c ζ y) (y) : (isRootOfUnityGermFamily fun ζ => b ζ y) ∧ (isRootOfUnityGermFamily fun ζ => cf T (c ζ) y) ∧ isRootOfUnityGermFamily fun ζ => cf T (d ζ) y := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  generalize (p : ℂ_[p]) = π at p0 p1
  have m1 : ∀ ζ, m ζ 1 = 0 := fun ζ => by simpa using lm ζ 1 1
  have c1 : ∀ ζ, c ζ 1 = 0 := fun ζ => by simpa using lc ζ 1 1
  have d1 : ∀ ζ, d ζ 1 = 0 := fun ζ => by simpa [c1] using ld ζ 1 1
  obtain ⟨ρ, r⟩ : ∃ ρ : _ → Y.Q →* Matrix (Fin 3) (Fin 3) (PS p Unit), ∀ ζ y, ρ ζ y = !![a ζ y, π • m ζ y, π • π • d ζ y; 0, b ζ y, π • c ζ y; 0, 0, 1] :=
    ⟨fun ζ => ⟨⟨fun y => !![a ζ y, π • m ζ y, π • π • d ζ y; 0, b ζ y, π • c ζ y; 0, 0, 1], by simp [m1, c1, d1, one_fin_three]⟩, fun x y => by
      simp [lm, lc, ld, add_comm, add_left_comm, add_assoc]⟩, fun _ _ => rfl⟩
  have z : tlN (Y := Y) fun _ _ => 0 := by simpa using tlN.C (Y := Y) (a := 0) (by simp)
  have u : tlN (Y := Y) fun _ _ => 1 := by simpa using tlN.C (Y := Y) (a := 1) (by simp)
  have n : ∀ k l, tlN fun ζ y => ρ ζ y k l := fun k l => by
    simp only [r]
    fin_cases k <;> fin_cases l
    exacts [na, nm.sm p1.le, (nd.sm p1.le).sm p1.le, z, nb, nc.sm p1.le, z, z, u]
  have s : ∀ {f}, tlN f → ∀ ζ i, ‖π‖ * ‖constantCoeff (f ζ (Y.z i))‖ < 1 := fun h ζ i => mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) p1 ((h.2 i).1 ζ 0)
  have K := integralGerm_key rp o ρ (fun ζ k l => (n k l).1 ζ) (fun ζ i k l I => ⟨((n k l).2 i).1 ζ I, show ‖constantCoeff ((ρ ζ (Y.z i) - 1) k l)‖ < 1 by
    have : ‖π‖ * (‖π‖ * ‖constantCoeff (d ζ (Y.z i))‖) < 1 := by simpa using s (nd.sm p1.le) ζ i
    rw [r]
    fin_cases k <;> fin_cases l <;> simp [a0, b0, s nm, s nc, this]⟩) fun i k l => ((n k l).2 i).2
  exact ⟨(K 1 1 1 (F := fun ζ => b ζ) (by simp [r]) y).1, (K 1 2 π⁻¹ (by simp [r, p0]) y).2, (K 0 2 (π⁻¹ * π⁻¹) (by simp [r, p0, mul_smul]) y).2⟩
theorem integralGerms_of_AN_K0_RP (an : LogarithmConvergenceBounds₂) (_ : K0) (rp : FamiliesFromGenerators₂) : CentreChange := by
  intro p _ Y M o L
  obtain ⟨τ, t⟩ := exists_action_rootOfUnityGermSubalgebra (p := p)
  refine ⟨_, τ, fun R r y w => ?_⟩
  replace t : ∀ {f}, isRootOfUnityGermFamily f → R f := fun h => (r _).2 (t _ h)
  have z : tlN (Y := Y) fun _ _ => 0 := by simpa using tlN.C (Y := Y) (a := 0) (by simp)
  have u : tlN (Y := Y) fun _ _ => 1 := by simpa using tlN.C (Y := Y) (a := 1) (by simp)
  have v : ∀ ζ i, L.ch ζ (Y.z (M.e i)) = _ := fun ζ i => (L.val ζ i).1
  have v' : ∀ ζ k i, L.c ζ k (Y.z (M.e i)) = _ := fun ζ k i => (L.val ζ i).2 k
  have nb : tlN fun ζ => L.ch ζ := ⟨fun ζ I => (L.con ζ I).1, M.e.surjective.forall.2 fun i => by
    simp only [v]
    split_ifs
    exacts [⟨fun ζ => smul_mem_integral_series (by simpa using (IsUltrametricDist.norm_add_le_max (ζ.1 - 1 : ℂ_[p]) 1).trans (max_le (norm_rootOfUnity_sub_one_lt_one ζ).le norm_one.le)) (add_mem (one_mem _) (s3_X _)), isRootOfUnityGermFamily_smul_one_add_X⟩, u.2 (M.e i)]⟩
  have nc : ∀ k, tlN fun ζ => L.c ζ k := fun k => ⟨fun ζ I => (L.con ζ I).2 k, M.e.surjective.forall.2 fun i => by
    simp only [v']
    split_ifs
    exacts [u.2 (M.e i), z.2 (M.e i)]⟩
  have b0 : ∀ ζ i, ‖constantCoeff (L.ch ζ (Y.z i)) - 1‖ < 1 := fun ζ => M.e.surjective.forall.2 fun i => by
    rw [v]; split_ifs <;> simp [norm_rootOfUnity_sub_one_lt_one]
  have K := fun k => isRootOfUnityGermFamily_triangular_entries rp (ev_ev an w) nb nb z (nc k) z b0 b0 (by simp) (L.cocycleIdentity₂ · k) (by simp) y
  refine ⟨t (K ⟨.inr o, by simp⟩).1, fun k => t (K k).2.1, fun ε k l d h => ?_⟩
  have e : ∀ ζ x, L.ch (ε * ζ) x = constantCoeff (L.ch ε x) • L.ch ζ x := fun ζ => mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{x | L.ch (ε * ζ) x = constantCoeff (L.ch ε x) • L.ch ζ x}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul, map_mul, map_mul, map_mul, s, t, smul_mul_smul_comm]⟩, by simp⟩
    (mk_cl (fun I => (L.con _ I).1) fun I => (L.con ε 0).1.mul (L.con ζ I).1) (M.e.surjective.forall.2 fun i => show _ = _ by simp only [v]; split_ifs <;> simp [mul_smul])
  refine t (isRootOfUnityGermFamily_triangular_entries rp (ev_ev an w) (a := fun ζ => L.ch (ε * ζ)) (m := fun ζ x => constantCoeff (L.c ε l x) • L.ch ζ x) ⟨fun ζ => nb.1 _, fun i => ⟨fun ζ => (nb.2 i).1 _, (nb.2 i).2.sh ε⟩⟩ nb
    ⟨fun ζ I => ((L.con ε 0).2 l).mul (L.con ζ I).1, fun i => (nb.sm (((nc l).2 i).1 ε 0)).2 i⟩ (nc k) ⟨fun ζ => (h ζ).1, M.e.surjective.forall.2 fun i => ?_⟩ (fun _ => b0 _) b0
    (fun ζ x y => ?_) (L.cocycleIdentity₂ · k) (fun ζ x y => ?_) y).2.2
  · simp only [show ∀ ζ, d ζ (Y.z (M.e i)) = 0 from fun ζ => (h ζ).2.1 i]; exact z.2 (M.e i)
  · simp only [L.cocycleIdentity₂, e, map_add, map_mul, smul_eq_C_mul]; ring
  · rw [(h ζ).2.2, smul_mul_assoc]; rfl
end ProPGrothendieck.SurfaceGroupOuterActions.K
