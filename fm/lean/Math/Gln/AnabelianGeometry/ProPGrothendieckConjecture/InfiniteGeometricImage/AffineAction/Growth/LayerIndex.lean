import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NormBound

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.P ProPGrothendieck.SurfaceGroupOuterActions.A Filter Topology
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem gr_z {A : Type} [AddGroup A] [TopologicalSpace A] {V : Subgroup Y.Q} {f : Y.Q → A} (h : IsZeroExtendedHom V f) : f 1 = 0 := by simpa using h.2.2 1 V.one_mem 1 V.one_mem
def depthLayer (V : Subgroup Y.Q) (n : ℕ) : Subgroup Y.Q where
  carrier := {y | y ∈ V ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom V l → (p : ℤ_[p]) ^ n ∣ l y}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun l o => o.2.2 _ a.1 _ b.1 ▸ (a.2 l o).add (b.2 l o)⟩
  one_mem' := ⟨one_mem _, fun l o => gr_z o ▸ dvd_zero _⟩
  inv_mem' {y} a := ⟨inv_mem a.1, fun l o => by rw [eq_neg_of_add_eq_zero_left ((o.2.2 _ (inv_mem a.1) _ a.1).symm.trans ((congrArg l (inv_mul_cancel y)).trans (gr_z o)))]; exact (a.2 l o).neg_right⟩
variable {V : Subgroup Y.Q} {n : ℕ}
theorem gr_le : depthLayer V n ≤ V := fun _ a => a.1
theorem characteristic_depthLayer (cr : IsOpenCharacteristicSubgroup V) (n : ℕ) : IsOpenCharacteristicSubgroup (depthLayer V n) := by
  classical
  obtain ⟨h, x, l, -, B⟩ := exists_surface_generators_dual_basis Y cr.1
  exact ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    filter_upwards [cr.1.mem_nhds V.one_mem, eventually_all.2 fun i => (B.1 i).1.1.continuousAt.eventually (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 hp.1.pos : (0 : ℝ) < p) (-n : ℤ)))] with y a b
    refine ⟨a, fun f o => ?_⟩
    rw [B.z o y]
    exact Finset.dvd_sum fun i _ => (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (by simpa [gr_z (B.1 i).1] using b i))).mul_right _),
    fun k ck y a => ⟨cr.2 k ck y a.1, fun f o => a.2 _ (isForm_comp_of_isOpenInvariant o ck (Ke_of_Cr cr ck))⟩⟩
theorem pow_prime_pow_mem_depthLayer {y} (a : y ∈ V) : y ^ p ^ n ∈ depthLayer V n := ⟨pow_mem a _, fun f o => by rw [Ho_apply_pow o a]; exact ⟨_, by push_cast; rfl⟩⟩
theorem gr_cm {u v} (a : u ∈ V) (b : v ∈ V) : (u * v)⁻¹ * (v * u) ∈ depthLayer V n := ⟨mul_mem (inv_mem (mul_mem a b)) (mul_mem b a), fun f o => by
  obtain ⟨F, hF⟩ := exists_monoidHom_eq_form o
  have e : F ((⟨u, a⟩ * ⟨v, b⟩)⁻¹ * (⟨v, b⟩ * ⟨u, a⟩)) = 1 := by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (F ⟨v, b⟩), inv_mul_cancel]
  rw [show (u * v)⁻¹ * (v * u) = (((⟨u, a⟩ * ⟨v, b⟩)⁻¹ * (⟨v, b⟩ * ⟨u, a⟩) : V) : Y.Q) from rfl, hF, e]
  exact dvd_zero _⟩
theorem hom_on_subgroup_map_pow {U : Subgroup Y.Q} {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) {y} (m : y ∈ U) (n : ℕ) : l (y ^ n) = n * l y := by
  induction n with
  | zero => simpa using gr_z h
  | succ n i => rw [pow_succ, h.2.2 _ (pow_mem m n) _ m, i]; push_cast; ring
theorem norm_sum_quotient_le_norm_relIndex_mul {Γ : Type} [Group Γ] {s t : Subgroup Γ} (le : s ≤ t) [Fintype (Γ ⧸ s)] (Φ : Γ → ℂ_[p]) (inv : ∀ u, ∀ b ∈ t, Φ (u * b) = Φ u) {R : ℝ} (R0 : 0 ≤ R) (bd : ∀ u, ‖Φ u‖ ≤ R) :
    ‖∑ q : Γ ⧸ s, Φ q.out‖ ≤ ‖(s.relIndex t : ℂ_[p])‖ * R := by
  classical
  have := Subgroup.finiteIndex_of_finite_quotient (H := s)
  have := Subgroup.finiteIndex_of_le le
  have := Fintype.ofFinite (Γ ⧸ t)
  have := Fintype.ofFinite (t ⧸ s.subgroupOf t)
  let e := Subgroup.quotientEquivProdOfLE le
  have k (q : Γ ⧸ s) : Φ q.out = Φ (e q).1.out := by
    have a : (e q).1 = (q.out : Γ ⧸ t) := by
      conv_lhs => rw [← q.out_eq']
      rfl
    have b := QuotientGroup.eq.1 (a.symm.trans (e q).1.out_eq'.symm)
    rw [← inv _ _ b, mul_inv_cancel_left]
  rw [Finset.sum_congr rfl fun q _ => k q, Equiv.sum_comp e fun x => Φ x.1.out, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← Finset.mul_sum]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg R0 fun r _ => bd _) (norm_nonneg _)
theorem index_sup_depthLayer_le (cr : IsOpenCharacteristicSubgroup V) (n : ℕ) (N P : Subgroup Y.Q) [nN : N.Normal] (hP : V ⊔ (N ⊔ depthLayer V n) = P) {h : ℕ} {x : Fin h ⊕ Fin h → P} (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) : ((N ⊔ depthLayer V n).subgroupOf V).index ≤ (p ^ n) ^ (2 * h) := by
  classical
  subst hP
  have co := characteristic_depthLayer cr n
  have := normal_of_Cr co
  generalize hM : N ⊔ depthLayer V n = M at *
  have nM : M.Normal := hM ▸ inferInstance
  have le : depthLayer V n ≤ M := hM ▸ le_sup_right
  have oM : IsOpen (M : Set Y.Q) := Subgroup.isOpen_mono le co.1
  have oP : IsOpen ((V ⊔ M : Subgroup Y.Q) : Set Y.Q) := Subgroup.isOpen_mono le_sup_right oM
  have := M.quotient_finite_of_isOpen oM
  have := M.finiteIndex_of_finite_quotient
  let _ : CommGroup (V ⧸ M.subgroupOf V) := { (inferInstance : Group (V ⧸ M.subgroupOf V)) with
    mul_comm := by rintro ⟨u⟩ ⟨v⟩; exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (le (gr_cm u.2 v.2))) }
  have ex : ∀ a : V ⧸ M.subgroupOf V, a ^ p ^ n = 1 := by rintro ⟨u⟩; exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (le (pow_prime_pow_mem_depthLayer u.2)))
  have d := card_dvd_exponent_pow_rank' (V ⧸ M.subgroupOf V) ex
  have r : Group.rank (V ⧸ M.subgroupOf V) ≤ 2 * h := by
    rw [Group.rank_congr (QuotientGroup.quotientInfEquivProdNormalQuotient V M)]
    refine (Group.rank_le (S := Finset.univ.image fun i => (x i : _ ⧸ M.subgroupOf (V ⊔ M))) (top_le_iff.1 ?_)).trans (Finset.card_image_le.trans (by simp; omega))
    rintro ⟨y⟩ -
    refine mem_closed_subgroup_of_generators_mem₃ oP sf ((Subgroup.closure _).comap (QuotientGroup.mk' (M.subgroupOf (V ⊔ M)))) (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (H₁ := M.subgroupOf (V ⊔ M)) (fun z m => ?_) (oM.preimage continuous_subtype_val))) (fun i => ?_) y
    · rw [Subgroup.mem_comap, show (QuotientGroup.mk' (M.subgroupOf (V ⊔ M))) z = 1 from (QuotientGroup.eq_one_iff z).2 m]; exact one_mem _
    · exact Subgroup.subset_closure (by simp)
  exact (Nat.le_of_dvd (by have := hp.1.pos; positivity) d).trans (Nat.pow_le_pow_right (by have := hp.1.pos; positivity) r)
theorem norm_relIndex_depthLayer_le {I : Type} [Fintype I] [DecidableEq I] {m : I → Y.Q → ℤ_[p]} {z : I → Y.Q} (B : IsDualBasisOfForms V m z) (cr : IsOpenCharacteristicSubgroup V) (n : ℕ) (N P : Subgroup Y.Q) [nN : N.Normal] (hP : V ⊔ (N ⊔ depthLayer V n) = P) {h : ℕ} {x : Fin h ⊕ Fin h → P} (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) :
    ‖(((depthLayer V n).subgroupOf V).relIndex ((N ⊔ depthLayer V n).subgroupOf V) : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹ ^ n) ^ Fintype.card I * ((p : ℝ) ^ n) ^ (2 * h) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.1.pos
  have c := index_sup_depthLayer_le cr n N P hP sf
  have co := characteristic_depthLayer cr n
  have := normal_of_Cr co
  obtain ⟨a, ha⟩ := Y.pro ⟨N ⊔ depthLayer V n, Subgroup.isOpen_mono le_sup_right co.1⟩
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp.1).1 (ha ▸ Subgroup.relIndex_dvd_index_of_normal (N ⊔ depthLayer V n) V)
  obtain ⟨r, hr⟩ := pow_card_dvd_relIndex_of_dual_basis B (O := depthLayer V n) (n := n) fun y a i => a.2 _ (B.1 i).1
  have k := congrArg (fun j : ℕ => ‖(j : ℂ_[p])‖) (Subgroup.relIndex_mul_index (Subgroup.subgroupOf_mono V (le_sup_right : depthLayer V n ≤ N ⊔ depthLayer V n)))
  rw [show ((N ⊔ depthLayer V n).subgroupOf V).index = p ^ e from he] at k c
  rw [show ((depthLayer V n).subgroupOf V).index = (p ^ n) ^ Fintype.card I * r from hr] at k
  simp only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_prime_padicComplex₁₀] at k
  have r1 : ‖(r : ℂ_[p])‖ ≤ 1 := by simpa using gr_z1 (p := p) r
  have c' : (p : ℝ) ^ e ≤ ((p : ℝ) ^ n) ^ (2 * h) := by exact_mod_cast c
  calc _ = ((p : ℝ)⁻¹ ^ n) ^ Fintype.card I * ‖(r : ℂ_[p])‖ * (p : ℝ) ^ e := by rw [← k, inv_pow (p : ℝ) e]; field_simp
    _ ≤ _ := mul_le_mul (mul_le_of_le_one_right (by positivity) r1) c' (by positivity) (by positivity)
end ProPGrothendieck.SO.A
