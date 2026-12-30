import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CongruenceSubgroups
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.DeterminantCongruence

noncomputable section
open Matrix Filter Topology
namespace PadicSections.G.BoundedFunctionalLimit
open FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory MatrixCongruenceSubgroups
variable {l : ℕ} [Fact l.Prime] {d : ℕ} {G : Type} [Group G]

theorem app [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (F : G →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) (hF : Continuous F) :
    ∃ U : OpenNormalSubgroup G, (∀ g ∈ U, ∀ b ∈ (F g).charpoly.roots, ‖b - 1‖ < 1) ∧ ∀ e : ℝ, 0 < e →
      ∃ (n : ℕ) (k : Fin n → ℕ) (τ : ∀ i, G →* Matrix (Fin (k i)) (Fin (k i)) (PadicAlgClosure₃ l)) (c : Fin n → PadicAlgClosure₃ l)
        (N : OpenNormalSubgroup G), (∀ g, F g = 1 → g ∈ N) ∧
        (∀ i, (∀ g ∈ N, τ i g = 1) ∧ (Set.range (τ i)).Finite ∧ ∀ g ∈ U, ∀ b ∈ (τ i g).charpoly.roots, ‖b - 1‖ < 1) ∧
        ∀ g, ‖(F g).trace - ∑ i, c i * (τ i g).trace‖ ≤ e := by
  have h0 : 0 < ‖(l : PadicAlgClosure₃ l)‖ := FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_ell_pos
  have h1 : ‖(l : PadicAlgClosure₃ l)‖ < 1 := FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_ell_lt_one
  obtain ⟨U, hU⟩ := core F hF h0 h1.le
  refine ⟨U, fun g hg b hb => (MatrixEntriesNormLe₃.root (by simpa using ((hU g).1 hg 1).1) hb h0.le).trans_lt h1, fun e he => ?_⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ g, MatrixEntriesNormLe₃ M (F g) := by
    have hc : Continuous fun (g : G) (i j : Fin d) => F g i j := hF
    obtain ⟨M, hM, h⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
    exact ⟨M, hM, fun g i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => F g i j) i)).trans (h _ ⟨g, rfl⟩)⟩
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos he hM0) h1
  obtain ⟨N, hN⟩ := core F hF (pow_pos h0 (j + 1)) (pow_le_one₀ h0.le h1.le)
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨n, k, τ, hτ⟩ := TraceCharacterCongruence.chars (K := PadicAlgClosure₃ l) (G := G ⧸ N.toSubgroup)
  obtain ⟨c, hc⟩ := hτ (fun a => (F (ConjClasses.mk a).out.out).trace) fun a b => by
    rw [ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨b, show b * (a * b) * b⁻¹ = b * a by group⟩)]
  have hk : ∀ i, ∀ g ∈ N, ((Units.coeHom _).comp ((τ i).comp (QuotientGroup.mk' _))) g = 1 := fun i g hg => by
    simp [(QuotientGroup.eq_one_iff (N := N.toSubgroup) g).2 hg]
  refine ⟨n, k, fun i => (Units.coeHom _).comp ((τ i).comp (QuotientGroup.mk' _)), c, N, fun g hg => (hN g).2 fun h => ?_,
    fun i => ⟨hk i, ?_, fun g hg b hb => unityM (j := j) ?_ hb⟩, fun g => ?_⟩
  · have a : g ∈ F.ker := hg
    rw [F.mem_ker.1 (F.normal_ker.conj_mem _ a h), F.mem_ker.1 (F.normal_ker.conj_mem _ (inv_mem a) h), and_self]
    intro i j; simp
  · exact (Set.finite_range fun a => (τ i a).val).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩)
  · rw [← map_pow]
    refine hk i _ ((hN _).2 fun h => ?_)
    rw [← inv_pow, ← conj_pow, ← conj_pow, map_pow, map_pow]
    exact ⟨((hU g).1 hg h).1.lp j, ((hU g).1 hg h).2.lp j⟩
  · have e1 := hc (g : G ⧸ N.toSubgroup)
    obtain ⟨β, hβ⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1
      (show ConjClasses.mk (g : G ⧸ N.toSubgroup) = ConjClasses.mk (ConjClasses.mk (g : G ⧸ N.toSubgroup)).out from
        (Quotient.out_eq _).symm))
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective β
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup (h * g * h⁻¹)
    rw [← hβ, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hu] at e1
    show ‖_ - ∑ i, c i * (τ i (g : G ⧸ N.toSubgroup)).val.trace‖ ≤ _
    have e2 : (F g).trace = (F (h * g * h⁻¹)).trace := by
      rw [map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
    rw [← e1, e2, norm_sub_rev, ← Matrix.trace_sub, map_mul F _ u.1, ← mul_sub_one]
    have a : MatrixEntriesNormLe₃ (‖(l : PadicAlgClosure₃ l)‖ ^ (j + 1)) (F u - 1) := by simpa using ((hN u).1 u.2 1).1
    refine (((hM _).mul a).tr (by positivity)).trans ?_
    rw [← le_div_iff₀' hM0]
    exact (pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ j)).trans hj.le

def Nice (H : Subgroup G) (T : (G → PadicAlgClosure₃ l) → PadicAlgClosure₃ l) : Prop := IsLinearMap (PadicAlgClosure₃ l) T ∧
  ∀ (y : G → PadicAlgClosure₃ l) (e : ℝ), 0 ≤ e → (∀ g ∈ H, ‖y g‖ ≤ e) → ‖T y‖ ≤ e

variable {H : Subgroup G} {T T' : (G → PadicAlgClosure₃ l) → PadicAlgClosure₃ l}
theorem Nice.ev {g : G} (hg : g ∈ H) : Nice H fun y : G → PadicAlgClosure₃ l => y g := ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ h => h g hg⟩
theorem Nice.zero : Nice H fun _ : G → PadicAlgClosure₃ l => 0 := ⟨⟨by simp, by simp⟩, fun _ _ h _ => by simpa using h⟩
theorem Nice.mul (h : Nice H T) {c : PadicAlgClosure₃ l} (hc : ‖c‖ ≤ 1) : Nice H fun y => c * T y :=
  ⟨⟨fun x y => by rw [h.1.1, mul_add], fun a x => by rw [h.1.2, smul_eq_mul, smul_eq_mul]; ring⟩, fun y e he hy => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.2 y e he hy)⟩
theorem Nice.add (h : Nice H T) (h' : Nice H T') : Nice H fun y => T y + T' y :=
  ⟨⟨fun x y => by rw [h.1.1, h'.1.1]; ring, fun a x => by rw [h.1.2, h'.1.2, smul_add]⟩, fun y e he hy =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.2 y e he hy) (h'.2 y e he hy))⟩
theorem Nice.sub (h : Nice H T) (h' : Nice H T') : Nice H fun y => T y - T' y := by
  simpa [sub_eq_add_neg] using h.add (h'.mul (c := -1) (by simp))
theorem Nice.sum {ι : Type} (S : Finset ι) {T : ι → (G → PadicAlgClosure₃ l) → PadicAlgClosure₃ l} (h : ∀ i ∈ S, Nice H (T i)) :
    Nice H fun y => ∑ i ∈ S, T i y := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Nice.zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem Nice.inv (h : Nice H T) : Nice H fun y => T fun g => y g⁻¹ :=
  ⟨⟨fun _ _ => h.1.1 _ _, fun a x => h.1.2 a fun g => x g⁻¹⟩, fun _ e he hy => h.2 _ e he fun _ hg => hy _ (H.inv_mem hg)⟩

theorem lim {T : ℕ → (G → PadicAlgClosure₃ l) → PadicAlgClosure₃ l} (hT : ∀ᶠ N in atTop, Nice H (T N)) {y : G → PadicAlgClosure₃ l}
    (h : ∀ e : ℝ, 0 < e → ∃ (n : ℕ) (c : Fin n → PadicAlgClosure₃ l) (z : Fin n → G → PadicAlgClosure₃ l),
      (∀ i, Tendsto (fun N => T N (z i)) atTop (𝓝 0)) ∧ ∀ g ∈ H, ‖y g - ∑ i, c i * z i g‖ ≤ e) :
    Tendsto (fun N => T N y) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨n, c, z, h1, h2⟩ := h (e / 2) (by positivity)
  have h3 := tendsto_finsetSum Finset.univ fun i _ => (h1 i).const_mul (c i)
  simp only [mul_zero, Finset.sum_const_zero] at h3
  filter_upwards [hT, Metric.tendsto_nhds.1 h3 (e / 2) (by positivity)] with N hN h4
  have h5 := hN.2 (y - ∑ i, c i • z i) (e / 2) (by positivity) fun g hg => by simpa using h2 g hg
  have h6 : T N (y - ∑ i, c i • z i) = T N y - ∑ i, c i * T N (z i) := by
    show hN.1.mk' _ _ = _
    rw [map_sub, map_sum]; simp
  rw [h6, ← dist_eq_norm] at h5
  exact (dist_triangle _ _ _).trans_lt (by linarith [add_lt_add_of_le_of_lt h5 h4])

end PadicSections.G.BoundedFunctionalLimit
