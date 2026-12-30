import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part03

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Filter Topology MulAut
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {G A : Type} [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace A] {X : Subgroup G} [X.Normal]
abbrev closedZpowers (d : G) : Subgroup G := (Subgroup.zpowers d).topologicalClosure
theorem mem_closedZpowers_self (d : G) : d ∈ closedZpowers d := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers d)
theorem closedZpowers_le {d : G} {P : Subgroup G} (c : IsClosed (P : Set G)) (m : d ∈ P) : closedZpowers d ≤ P := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 m) c
theorem continuous_conjNormal₆ : Continuous fun z : G × X => conjNormal z.1 z.2 := .subtype_mk (show Continuous fun z : G × X => z.1 * z.2.1 * z.1⁻¹ by fun_prop) _
theorem conjNormal_invariant_of_mem_closedZpowers [T2Space A] {f : X → A} (c : Continuous f) {d : G} (h : ∀ x, f (conjNormal d x) = f x) : ∀ g ∈ closedZpowers d, ∀ x, f (conjNormal g x) = f x :=
  closedZpowers_le (P := ⟨⟨⟨{g | ∀ x, f (conjNormal g x) = f x}, fun a b x => by rw [map_mul, mul_apply, a, b]⟩, fun x => by simp⟩, fun a x => by rw [← a]; simp⟩)
    ((congrArg IsClosed (Set.ofPred_forall _)).mpr (isClosed_iInter fun x => isClosed_eq (c.comp (continuous_conjNormal₆.comp (.prodMk_left x))) continuous_const)) h
theorem exists_pow_eq_mem_closedZpowers (l : G →* Multiplicative ℂ_[p]) (c : Continuous l) {d y : G} (h : l d ≠ 1) (m : y ∈ closedZpowers d) (z : l y = 1) : ∃ x ∈ closedZpowers d, x ^ p = y ∧ l x = 1 := by
  have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have k : IsClosed (closedZpowers d : Set G) := Subgroup.isClosed_topologicalClosure _
  obtain ⟨i, ⟨i0, i1⟩, x, u, rfl⟩ := Set.mem_iUnion₂.1 (closure_minimal (t := ⋃ i ∈ Set.Ico (0 : ℤ) p, (fun x => d ^ i * x ^ p) '' closedZpowers d) (by
    rintro _ ⟨n, rfl⟩
    exact Set.mem_biUnion ⟨Int.emod_nonneg n p0, Int.emod_lt_of_pos n (by positivity)⟩ ⟨d ^ (n / p), zpow_mem (mem_closedZpowers_self d) _, by
      simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, Int.emod_add_ediv_mul]⟩) ((Set.finite_Ico _ _).isClosed_biUnion fun i _ => (k.isCompact.image (by fun_prop)).isClosed) m)
  have b : ‖(l x).toAdd‖ ≤ ‖(l d).toAdd‖ := closure_minimal (t := {x | ‖(l x).toAdd‖ ≤ _}) (by rintro _ ⟨n, rfl⟩; exact (congrArg (‖toAdd ·‖) (map_zpow l d n)).trans_le (IsUltrametricDist.norm_zsmul_le _ n))
    (isClosed_le (by fun_prop) continuous_const) u
  have e : (i : ℂ_[p]) * (l d).toAdd = -(p * (l x).toAdd) := by simpa [eq_neg_iff_add_eq_zero] using congrArg toAdd z
  have n : ∀ j : ℤ, ‖(j : ℂ_[p])‖ < 1 ↔ (p : ℤ) ∣ j := fun j => by rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_intCast_lt_one_iff]
  obtain rfl : i = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt i0 i1 ((n i).1 (lt_of_mul_lt_mul_right (by
    rw [← norm_mul, e, norm_neg, norm_mul]
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right ((n p).2 dvd_rfl) (norm_pos_iff.2 h))) (norm_nonneg (l d).toAdd)))
  exact ⟨x, u, by simp, by simpa [(Fact.out : p.Prime).ne_zero] using e⟩
theorem exists_extension_of_conjNormal_invariant [Group A] {C V : Subgroup G} (a : IsClosed (X : Set G)) (b : IsClosed (C : Set G)) (v : ∀ g : V, ∃ c ∈ C, g * c⁻¹ ∈ X) (φ : X →ₜ* A)
    (i : ∀ g ∈ C, ∀ x, φ (conjNormal g x) = φ x) (o : ∀ x : X, x.1 ∈ C → φ x = 1) : ∃ Φ : V →ₜ* A, ∀ (g : V) (x : X), g.1 = x → Φ g = φ x := by
  choose s s1 s2 using v
  have k : ∀ (g : V) (x : X), ∀ c ∈ C, x * c = g → φ ⟨_, s2 g⟩ = φ x := fun g x c m e => by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact o _ (by simpa [← e, mul_assoc] using mul_mem (s1 g) (inv_mem m))
  have := isCompact_iff_compactSpace.1 a.isCompact
  refine ⟨⟨.mk' (fun g => φ ⟨_, s2 g⟩) fun g h => (k _ (⟨_, s2 g⟩ * conjNormal (s g) ⟨_, s2 h⟩) _ (mul_mem (s1 g) (s1 h)) (by simp [mul_assoc])).trans (by rw [map_mul, i _ (s1 g)]),
    continuous_iff_isClosed.2 fun t u => ?_⟩, fun g x e => k g x 1 (one_mem _) (by simp [e])⟩
  convert (((u.preimage φ.continuous).isCompact.prod b.isCompact).image (f := fun z : X × G => z.1 * z.2) (by fun_prop)).isClosed.preimage continuous_subtype_val with g
  exact Set.ext fun g => ⟨fun m => ⟨(⟨_, s2 g⟩, s g), ⟨m, s1 g⟩, by simp⟩, fun ⟨z, m, e⟩ => (congrArg (· ∈ t) (k g _ _ m.2 e)).mpr m.1⟩
theorem exists_openSubgroup_closedZpowers_mul_ker (χ : G →* ℤ_[p]ˣ) (c : Continuous χ) (U : OpenNormalSubgroup G) {d : G} (m : d ∈ U) (h : ¬ IsOfFinOrder (χ d)) :
    ∃ V : OpenSubgroup G, U.toSubgroup ⊓ χ.ker ≤ V ∧ ∀ g : V, ∃ c ∈ closedZpowers d, g * c⁻¹ ∈ U.toSubgroup ⊓ χ.ker := by
  obtain ⟨M, M0, e⟩ := exists_character_eq_pow_of_isClosed χ c (closedZpowers d) (Subgroup.isClosed_topologicalClosure _) ⟨d, mem_closedZpowers_self d, h⟩
  refine ⟨⟨U.toSubgroup ⊓ ((closedZpowers d).map χ).comap χ, U.isOpen.inter ((Subgroup.isOpen_of_mem_nhds ((closedZpowers d).map χ) (g := 1) (mem_of_superset ((isOpen_lt (f := fun u : ℤ_[p]ˣ => ‖1 - u.1‖)
    (by fun_prop) (continuous_const (y := ‖(M : ℤ_[p])‖ ^ 2))).mem_nhds (by simpa using pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 M0.ne')) 2)) fun u n => ?_)).preimage c)⟩, fun g n => ⟨n.1, 1, one_mem _, (map_one χ).trans n.2.symm⟩,
    fun g => g.2.2.imp fun y b => ⟨b.1, U.toSubgroup.mul_mem g.2.1 (inv_mem (closedZpowers_le U.isClosed m b.1)), (map_mul_inv χ _ _).trans (mul_inv_eq_one.2 b.2.symm)⟩⟩
  obtain ⟨z, r, -⟩ := hensels_lemma (p := p) (F := Polynomial.X ^ M - Polynomial.C u.1) (a := 1) (by simpa [Polynomial.derivative_X_pow] using n)
  replace r : z ^ M = u := by simpa [sub_eq_zero] using r
  obtain ⟨z, rfl⟩ := (isUnit_pow_iff M0.ne').1 (r ▸ u.isUnit)
  exact (Units.ext r : z ^ M = u) ▸ e z
theorem exists_conjNormal_pow_congr_conj (l : G →* Multiplicative ℂ_[p]) (c : Continuous l) (a : IsClosed (X : Set G)) {d : G} (h : ∀ y ∈ closedZpowers d, l y = 1 → y ∈ X) (W : OpenNormalSubgroup X) :
    ∃ k, ∀ x, ∃ y, conjNormal (d ^ p ^ k) x * (y * x * y⁻¹)⁻¹ ∈ W := by
  have := isCompact_iff_compactSpace.1 a.isCompact
  obtain ⟨y, m, u⟩ := (Subgroup.isClosed_topologicalClosure (.zpowers d)).isCompact.exists_mapClusterPt (f := atTop) (u := fun k : ℕ => d ^ p ^ k)
    (tendsto_principal.2 (.of_forall fun k => pow_mem (mem_closedZpowers_self d) _))
  have t : Tendsto (fun k : ℕ => (l (d ^ p ^ k)).toAdd) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p])) (by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)).mul_const (l d).toAdd
  obtain ⟨y, rfl⟩ : ∃ x : X, x = y := ⟨⟨y, h y m (eq_of_nhds_neBot (X := ℂ_[p]) ((u.continuousAt_comp (continuous_toAdd.comp c).continuousAt).clusterPt.mono t))⟩, rfl⟩
  exact (u.frequently (isCompact_univ.eventually_forall_of_forall_eventually (P := fun g x => conjNormal g x * (y * x * y⁻¹)⁻¹ ∈ W) fun x _ =>
    (W.isOpen.preimage (continuous_conjNormal₆.mul (by fun_prop))).mem_nhds (by simp [conjNormal_val, one_mem]))).exists.imp fun k e x => ⟨y, e x trivial⟩
end ProPGrothendieck.KummerCharacters₂.E
