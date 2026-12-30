import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Group
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]
variable {s s' : ℝ} {Ψ Ψ' : Option J → K → ℂ_[p]} {A : Set K} {ι : Type} [Finite ι]

theorem contour_comp {Ψ : ι → Option J → K → ℂ_[p]} (h : ∀ k, IsContour s (Ψ k)) (f : (ι → ℂ_[p]) → ℂ_[p]) (z : f 0 = 0) : IsContour s fun a u => f (Ψ · a u) where
  smooth a := (IsLocallyConstant.iff_eventually_eq _).2 fun u => (eventually_all.2 fun k => ((h k).smooth a).eventually_eq u).mono fun _ e => congrArg f (funext e)
  small a u l := congrArg f (funext fun k => (h k).small a u l)
  large a u l := (congrArg f (funext fun k => (h k).large a u l)).trans z
  root u v e := congrArg f (funext fun k => (h k).root u v e)
theorem contour_map₂ (h : IsContour s Ψ) (h' : IsContour s Ψ') (f : ℂ_[p] → ℂ_[p] → ℂ_[p]) (z : f 0 0 = 0) : IsContour s fun a u => f (Ψ a u) (Ψ' a u) :=
  contour_comp (Ψ := ![Ψ, Ψ']) (Fin.forall_fin_two.2 ⟨h, h'⟩) (fun v => f (v 0) (v 1)) z
theorem contour_mono (h : IsContour s Ψ) (l : s' ∈ Set.Ioo 0 s) : IsContour s' Ψ :=
  ⟨h.smooth, fun a u k => h.small a u (k.trans l.2.le), fun a u k => h.large a u ((inv_anti₀ l.1 l.2.le).trans k), h.root⟩
theorem contour_le (h : IsContour s Ψ) {a u} (n : Ψ a u ≠ 0) : ‖u‖ ≤ s⁻¹ := le_of_not_ge (mt (h.large a u) n)
theorem contour_compact (h : IsContour s Ψ) (a) : IsCompact (Ψ a).support :=
  (isCompact_closedBall 0 s⁻¹).of_isClosed_subset ((h.smooth a).isOpen_fiber 0).isClosed_compl fun _ n => mem_closedBall_zero_iff.2 (contour_le h n)
theorem contour_finite (h : IsContour s Ψ) : (⋃ a, Set.range (Ψ a)).Finite := Set.finite_iUnion fun a => by
  have := isCompact_iff_compactSpace.1 (contour_compact h a)
  exact (((h.smooth a).comp_continuous (continuous_subtype_val (p := (· ∈ (Ψ a).support)))).range_finite.insert 0).subset
    (Set.range_subset_iff.2 fun u => or_iff_not_imp_left.2 fun n => ⟨⟨u, n⟩, rfl⟩)

def pullbackContours (γ : J → Kˣ) (Ψ : J → Option J → K → ℂ_[p]) (j : J) (a : Option J) (u : K) : ℂ_[p] := Ψ j a ((γ j / a.elim 1 γ : Kˣ) * u)
theorem contour_act (s0 : 0 < s) (γ : J → Kˣ) : ∃ s' > 0, ∀ Ψ : J → Option J → K → ℂ_[p], ∀ j, IsContour s (Ψ j) → IsContour s' (pullbackContours γ Ψ j) := by
  have (v : Kˣ) : ∀ᶠ t in 𝓝 (0 : ℝ), t < s / ‖(v : K)‖ ∧ t < s * ‖(v : K)‖ := (eventually_lt_nhds (div_pos s0 v.norm_pos)).and (eventually_lt_nhds (mul_pos s0 v.norm_pos))
  obtain ⟨t, t0, H⟩ := (eventually_all.2 fun j => eventually_all.2 fun a : Option J => this (γ j / a.elim 1 γ)).exists_gt
  refine ⟨t, t0, fun Ψ j h => ⟨fun a => (h.smooth a).comp_continuous (continuous_const_mul _), fun a u l => ?_, fun a u l => h.large _ _ ?_, fun u v e => h.root _ _ (by rw [norm_mul, e, norm_mul])⟩⟩
  · rw [pullbackContours, pullbackContours, mul_zero, h.small]; rw [norm_mul]; exact (le_div_iff₀' (Units.norm_pos _)).1 (l.trans (H j a).1.le)
  · rw [norm_mul, ← mul_inv_le_iff₀' (Units.norm_pos _), ← mul_inv]; exact (inv_anti₀ t0 (H j a).2.le).trans l

variable (s A Ψ) in
def IsContourOn : Prop := IsContour s Ψ ∧ ∀ a u, Ψ a u ≠ 0 → u ∈ A
variable (s A Ψ) in
def IsInd : Prop := IsContourOn s Ψ A ∧ ∀ a u, Ψ a u = 0 ∨ Ψ a u = 1
theorem IsInd.le (h : IsInd s Ψ A) (a u) : ‖Ψ a u‖ ≤ 1 := by rcases h.2 a u with e | e <;> simp [e]

theorem exists_pure {Ψ : ι → Option J → K → ℂ_[p]} (h : ∀ k, IsContourOn s (Ψ k) A) : ∃ (T : Type) (_ : Fintype T) (b : T → Option J → K → ℂ_[p]) (c : T → ι → ℂ_[p]),
    (∀ t, IsInd s (b t) A) ∧ (∀ t a u, b t a u ≠ 0 → ∀ k, Ψ k a u = c t k) ∧ ∀ k, Ψ k = ∑ t, c t k • b t := by
  classical
  let T := (Set.Finite.pi' fun k => contour_finite (h k).1).toFinset.erase 0
  refine ⟨T, inferInstance, fun t a u => if (Ψ · a u) = t.1 then 1 else 0, Subtype.val, fun t => ⟨⟨?_, fun a u n => ?_⟩, fun _ _ => (ite_eq_or_eq _ _ _).symm⟩,
    fun t a u n => congrFun (ite_ne_right_iff.1 n).1, fun k => funext₂ fun a u => ?_⟩
  · exact contour_comp (fun k => (h k).1) (fun v => if v = t.1 then 1 else 0) (if_neg (Finset.ne_of_mem_erase t.2).symm)
  · obtain ⟨k, n⟩ := Function.ne_iff.1 ((ite_ne_right_iff.1 n).1.trans_ne (Finset.ne_of_mem_erase t.2))
    exact (h k).2 a u n
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_coe_sort T fun t => if (Ψ · a u) = t then t k else 0, Finset.sum_ite_eq]
    exact left_eq_ite_iff.2 (not_imp_comm.1 fun n => Finset.mem_erase.2 ⟨fun e => n (congrFun e k), (Set.Finite.mem_toFinset _).2 fun _ => Set.mem_iUnion.2 ⟨a, u, rfl⟩⟩)

theorem IsInd.eq (h : IsInd s Ψ A) (h' : IsInd s' Ψ' A) {a u} (e : Ψ a u ≠ 0 ↔ Ψ' a u ≠ 0) : Ψ a u = Ψ' a u := by
  rcases h.2 a u with k | k <;> rcases h'.2 a u with l | l <;> simp [k, l] at e ⊢
theorem countable_pure : {Ψ : Option J → K → ℂ_[p] | ∃ s, IsInd s Ψ .univ}.Countable := by
  obtain ⟨B, c, -, hB⟩ := TopologicalSpace.exists_countable_basis K
  have := c.to_subtype
  choose! f hf using fun (Ψ : Option J → K → ℂ_[p]) (h : ∃ s, IsInd s Ψ .univ) a => eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open B hB _
    (contour_compact h.choose_spec.1.1 a) ((h.choose_spec.1.1.smooth a).isClosed_fiber 0).isOpen_compl
  exact (Set.mapsTo_univ f _).countable_of_injOn (fun Ψ h Ψ' h' e => funext₂ fun a u => h.choose_spec.eq h'.choose_spec
    (Set.ext_iff.1 (show (Ψ a).support = (Ψ' a).support by rw [hf Ψ h, hf Ψ' h', e]) u)) Set.countable_univ

variable (s Ψ) in
def root (a : Option J) (u : K) : ℂ_[p] := if a = none ∨ ‖u‖ ≤ s then Ψ none u else 0
theorem contour_root (s0 : 0 < s) (h : IsContour s Ψ) : IsContour s (root s Ψ) where
  smooth a := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
    filter_upwards [(h.smooth none).eventually_eq u, Metric.closedBall_mem_nhds u s0] with v e m
    have : ‖v‖ ≤ s ↔ ‖u‖ ≤ s := by simpa using Set.ext_iff.1 (IsUltrametricDist.closedBall_eq_of_mem m).symm 0
    simp only [root, e, this]
  small a u l := by rw [root, if_pos (.inr l), root, if_pos (.inl rfl), h.small _ _ l]
  large a u l := by rw [root, h.large _ _ l, ite_self]
  root u v e := by simpa [root] using h.root u v e
theorem sub_root (h : IsContour s Ψ) (a u) : Ψ a u - root s Ψ a u = if a = none ∨ ‖u‖ ≤ s then 0 else Ψ a u := by
  unfold root; split_ifs with k
  · rcases k with rfl | k
    exacts [sub_self _, by rw [h.small _ _ k, h.small _ _ k, sub_self]]
  · exact sub_zero _
theorem isCompact_shell (a b : ℝ) : IsCompact {u : K | ‖u‖ ∈ Set.Icc a b} :=
  (isCompact_closedBall 0 b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ h => mem_closedBall_zero_iff.2 h.2
theorem finite_root (s0 : 0 < s) : (root s '' {Ψ : Option J → K → ℂ_[p] | IsInd s Ψ .univ}).Finite := by
  classical
  obtain ⟨T, -, H⟩ := (isCompact_shell (K := K) s s⁻¹).elim_nhds_subcover (fun u => Metric.sphere 0 ‖u‖) fun u m =>
    (IsUltrametricDist.isOpen_sphere _ (s0.trans_le m.1).ne').mem_nhds (by simp)
  refine .of_finite_image (f := fun Ψ (u : ↥(insert 0 T)) => Ψ none u.1 ≠ 0) (Set.toFinite _) ?_
  rintro _ ⟨Ψ, h, rfl⟩ _ ⟨Ψ', h', rfl⟩ e
  have E (u) (m : u ∈ insert 0 T) : Ψ none u = Ψ' none u := IsInd.eq h h' (by simpa only [root, true_or, if_true, eq_iff_iff] using congrFun e ⟨u, m⟩)
  refine funext₂ fun a u => if_congr .rfl ?_ rfl
  rcases le_total ‖u‖ s with l | l
  · rw [h.1.1.small _ _ l, h'.1.1.small _ _ l, E 0 (by simp)]
  rcases le_total s⁻¹ ‖u‖ with k | k
  · rw [h.1.1.large _ _ k, h'.1.1.large _ _ k]
  obtain ⟨v, m, q⟩ := Set.mem_iUnion₂.1 (H ⟨l, k⟩)
  rw [mem_sphere_zero_iff_norm] at q
  rw [h.1.1.root _ _ q, h'.1.1.root _ _ q, E v (by simp [m])]

variable (K) in
def uc : (Option J → ℂ_[p]) →ₗ[ℂ_[p]] Option J → K → ℂ_[p] where
  toFun c a u := if ‖u‖ = 1 then c a else 0
  map_add' _ _ := funext₂ fun _ _ => ite_add_zero
  map_smul' _ _ := funext₂ fun _ _ => (mul_ite_zero _ _ _).symm
theorem unitCircle_apply (c : Option J → ℂ_[p]) (a u) : uc K c a u = if ‖u‖ = 1 then c a else 0 := rfl
theorem on_unitCircle (h : s ∈ Set.Ioo 0 1) (c : Option J → ℂ_[p]) : IsContourOn s (uc K c) {u | ‖u‖ = 1} := by
  refine ⟨⟨fun a => (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_, fun a u l => (if_neg (l.trans_lt h.2).ne).trans (if_neg (by simp)).symm,
    fun a u l => if_neg (((one_lt_inv₀ h.1).2 h.2).trans_le l).ne', fun u v e => by simp only [unitCircle_apply, e]⟩, fun a u n => (ite_ne_right_iff.1 n).1⟩
  by_cases e : ‖u‖ = 1
  · filter_upwards [(IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).mem_nhds (mem_sphere_zero_iff_norm.2 e)] with v m
    simp only [unitCircle_apply, e, mem_sphere_zero_iff_norm.1 m]
  · filter_upwards [continuous_norm.continuousAt.eventually_ne e] with v m using (if_neg m).trans (if_neg e).symm
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
