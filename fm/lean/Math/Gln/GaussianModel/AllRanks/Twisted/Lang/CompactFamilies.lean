import Gln.GaussianModel.MaassForms.Curve.Divisor

namespace Grand.Twisted
open Maass MeasureTheory Filter Topology

variable {G : HaarGroup} {X : Type} [TopologicalSpace X] {f b : G → ℝ} {σ : X → G → ℝ} {M δ : ℝ}

theorem exists_profile_le (c : Continuous f) (i : Integrable f) (l : M < ∫ ξ, f ξ) : ∃ ψ : Profile G, ψ.mass = max M 0 ∧ ∀ ξ, ψ ξ ≤ max (f ξ) 0 := by
  obtain z | z := le_or_gt M 0
  · exact ⟨0, by simp [z]⟩
  obtain ⟨k, h⟩ := ((tendsto_setIntegral_of_monotone (fun k => (isCompact_compactCovering G k).measurableSet) (compactCovering_subset G)
    i.pos_part.integrableOn).eventually_const_lt (u := M) (by simpa [iUnion_compactCovering] using l.trans_le (integral_mono i i.pos_part fun _ => le_max_left ..))).exists
  obtain ⟨χ, one, -, s, m⟩ := exists_continuous_one_zero_of_isCompact (isCompact_compactCovering G k) isClosed_empty (by simp)
  let ψ : Profile G := .ofFun (fun ξ => χ ξ * max (f ξ) 0) (fun ξ => mul_nonneg (m ξ).1 (by simp)) (by fun_prop) s.mul_right
  have : M < ψ.mass := h.trans_le <| by
    grw [ψ.mass_eq_integral, ← setIntegral_le_integral (s := compactCovering G k) ψ.integrable (.of_forall ψ.nonneg)]
    exact (setIntegral_congr_fun (isCompact_compactCovering G k).measurableSet fun ξ h => by simp [ψ, one h]).le
  have p := z.trans this
  exact ⟨(M / ψ.mass) • ψ, by simp [z.le, div_nonneg, p.ne'], fun ξ => (mul_le_of_le_one_left (ψ.nonneg ξ) (max_le ((div_le_one p).2 this.le) zero_le_one)).trans
    (mul_le_of_le_one_left (by simp) (m ξ).2)⟩

theorem exists_small_parts (cb : Continuous b) (ib : Integrable b) (z : ∀ ξ, 0 ≤ b ξ) (c : Continuous ↿σ) (le : ∀ x ξ, |σ x ξ| ≤ b ξ) {Z : Set X} (k : IsCompact Z)
    (ne : Z.Nonempty) (mean : ∀ x ∈ Z, ∫ ξ, σ x ξ = 0) (p : 0 < δ) :
    ∃ (I : Type) (_ : Fintype I) (part : X → I) (ψ : I → Profile G) (ψ' : Profile G) (e : I → G → ℝ), (∀ ξ, ψ' ξ ≤ b ξ) ∧ (∫ ξ, b ξ) - ψ'.mass ∈ Set.Icc 0 (4 * δ) ∧
      (∀ i, (ψ i).mass = ψ'.mass ∧ (∀ ξ, |ψ i ξ - ψ' ξ| ≤ 2 * b ξ) ∧ Integrable (e i) ∧ ∫ ξ, e i ξ ≤ 11 * δ) ∧
        ∀ x ∈ Z, ∀ ξ, ψ (part x) ξ ≤ b ξ + σ x ξ ∧ |ψ (part x) ξ - ψ' ξ - σ x ξ| ≤ e (part x) ξ := by
  obtain ⟨D, cD, iD, lD, near⟩ : ∃ D : G → ℝ, Continuous D ∧ Integrable D ∧ ∫ ξ, D ξ ≤ 3 * δ ∧ ∀ x, ∀ᶠ y in 𝓝 x, ∀ ξ, |σ y ξ - σ x ξ| ≤ D ξ := by
    obtain ⟨ψ, m, l⟩ := exists_profile_le cb ib (sub_lt_self _ p)
    obtain ⟨χ, one, -, s, r⟩ := exists_continuous_one_zero_of_isCompact ψ.hasCompactSupport isClosed_empty (by simp)
    obtain ⟨η, q, lt⟩ := exists_pos_mul_lt p (∫ ξ, χ ξ)
    have i := (ib.sub ψ.integrable).const_mul 2
    have j := (χ.continuous.integrable_of_hasCompactSupport (μ := volume) s).mul_const η
    refine ⟨_, ?_, i.add j, ?_, fun x => ?_⟩
    · fun_prop
    · rw [integral_add' i j, integral_const_mul, integral_mul_const, integral_sub' ib ψ.integrable, ← ψ.mass_eq_integral, m]; grind
    filter_upwards [ψ.hasCompactSupport.eventually_forall_of_forall_eventually (x₀ := x) (P := fun y ξ => |σ y ξ - σ x ξ| < η) fun ξ _ =>
      ((c.sub (c.comp ((continuous_const (y := x)).prodMk continuous_snd))).abs.tendsto' (x, ξ) 0 (by simp)).eventually_lt_const q] with y h ξ
    have := l ξ; have := z ξ; have := le x ξ; have := le y ξ; have := mul_nonneg (r ξ).1 q.le
    by_cases a : ξ ∈ tsupport ψ
    exacts [by have := h ξ a; simp [one a]; grind, by
      dsimp; rw [image_eq_zero_of_notMem_tsupport a]; linarith [abs_sub (σ y ξ) (σ x ξ)]]
  have cσ x : Continuous (σ x) := c.comp (.prodMk_right x)
  have iσ x : Integrable (σ x) := ib.mono' (cσ x).aestronglyMeasurable (.of_forall (le x))
  obtain ⟨ψ', m', l'⟩ := exists_profile_le (M := (∫ ξ, b ξ) - 4 * δ) cb ib (by linarith)
  choose ψ m l using fun x : Z => exists_profile_le (M := (∫ ξ, b ξ) - 4 * δ) ((cb.add (cσ x)).sub cD) ((ib.add (iσ x)).sub iD)
    (by rw [integral_sub' (ib.add (iσ x)) iD, integral_add' ib (iσ x), mean x x.2]; linarith)
  obtain ⟨I, cover⟩ := k.elim_nhds_subcover' _ fun x _ => near x
  have this y (h : y ∈ Z) : ∃ i : I, ∀ ξ, |σ y ξ - σ i ξ| ≤ D ξ := let ⟨x, m, h⟩ := Set.mem_iUnion₂.1 (cover h); ⟨⟨x, m⟩, h⟩
  have _ := (this _ ne.some_mem).nonempty
  choose! part h using this
  have b0 := integral_nonneg (μ := volume) (f := b) z
  have j (x : Z) := (ib.add (iσ x)).sub (ψ x).integrable
  have j' := ib.sub ψ'.integrable
  replace l' ξ := (l' ξ).trans_eq (max_eq_left (z ξ))
  have up (x : Z) y ξ (h : |σ y ξ - σ x ξ| ≤ D ξ) : ψ x ξ ≤ b ξ + σ y ξ := (l x ξ).trans (by have := le y ξ; simp; clear * - this h; grind)
  have self (x : Z) ξ := up x x ξ ((near x).self_of_nhds ξ)
  refine ⟨I, inferInstance, part, (ψ ·), ψ', fun x => b + σ x - ψ x + (b - ψ') + D, l', by rw [m', Set.mem_Icc]; grind, fun x => ⟨(m x).trans m'.symm, fun ξ => ?_,
    ((j x).add j').add iD, ?_⟩, fun y m ξ => ⟨up _ y ξ (h y m ξ), ?_⟩⟩
  · rw [abs_le]; constructor <;> linarith [self x ξ, l' ξ, (ψ x).nonneg ξ, ψ'.nonneg ξ, abs_le.1 (le x ξ)]
  · rw [integral_add' ((j x).add j') iD, integral_add' (j x) j', integral_sub' (ib.add (iσ x)) (ψ x).integrable, integral_sub' ib ψ'.integrable, integral_add' ib (iσ x),
      mean _ x.1.2, ← ψ'.mass_eq_integral, ← (ψ x).mass_eq_integral, m, m']
    linarith [le_max_left ((∫ ξ, b ξ) - 4 * δ) 0]
  dsimp; rw [abs_le]; constructor <;> linarith [self (part y) ξ, l' ξ, abs_le.1 (h y m ξ)]

end Grand.Twisted
