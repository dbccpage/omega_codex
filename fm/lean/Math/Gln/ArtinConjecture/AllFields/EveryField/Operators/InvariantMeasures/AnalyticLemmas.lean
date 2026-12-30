import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedVanishing
set_option linter.unusedSectionVars false
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.InvariantMeasures₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Chars
variable {p : ℕ} [Fact p.Prime] {ι κ G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem laurent_zero {δ : Chars G ℂ_[p]} {f : Chars G ℂ_[p] → ℂ_[p]} {b : ℤ → ℂ_[p]} {M : ℝ} (hM : ∀ m, ‖b m‖ ≤ M)
    (hs : ∀ᶠ χ in E.near ℂ_[p], (∀ g, E.ℓ g = 1 → χ g = δ g) → HasSum (fun m => b m * E.t χ ^ m) (f χ))
    (h : ∃ᶠ n in atTop, ∀ ζ, f (E.θ ζ n * δ) = 0) (m) : b m = 0 := by
  obtain ⟨z⟩ : Nonempty (Roots p ℂ_[p]) := inferInstance
  obtain ⟨c, hc⟩ := (E.eventually_near'.1 (((E.tendsto_norm_t ℂ_[p]).eventually_const_lt (E.norm_t_lt δ)).and ((E.tendsto_mul δ).eventually hs))).exists
  have p0 := Pow.inv_p_pos p
  have ev := (E.tendsto_θ z).eventually (E.eventually_nearSet ℂ_[p] (c + 1))
  have nr {χ} (k : χ ∈ E.nearSet ℂ_[p] (c + 1)) := E.norm_t_mul (hc χ k).1
  have sum {ζ n} (k : E.θ ζ n ∈ E.nearSet ℂ_[p] (c + 1)) : HasSum (fun m => b m * E.t (E.θ ζ n * δ) ^ m) (f (E.θ ζ n * δ)) := by
    rw [mul_comm]; exact (hc _ k).2 fun g e => mul_eq_left.2 (E.θ_eq_one ζ n e)
  have key (M : ℝ) (M0 : 0 < M) (hM : ∀ m, ‖b m‖ ≤ M) (m) : ‖b m‖ ≤ M * (p : ℝ)⁻¹ := by
    obtain ⟨n₀, h0⟩ := ev.exists
    obtain ⟨lo, l0, hlo⟩ := ((eventually_le_atBot 0).and (eventually_forall_le_atBot.2 (NormedAddGroup.tendsto_nhds_zero.1
      ((sum h0).summable.tendsto_cofinite_zero.mono_left atBot_le_cofinite) _ (mul_pos M0 p0)))).exists
    have l := (E.tendsto_norm_t ℂ_[p]).comp (E.tendsto_θ z)
    have l' (a : ℝ) (m : ℤ) : Tendsto (fun n => a * ‖E.t (E.θ z n)‖ ^ m) atTop (𝓝 a) := by simpa using (l.zpow₀ m (by simp)).const_mul a
    refine le_of_tendsto_of_tendsto_of_frequently (l' _ m) (l' _ lo) (h.mp ?_)
    filter_upwards [ev, l.eventually_const_le (E.norm_t_lt (E.θ z n₀))] with n hn (le : _ ≤ ‖_‖) h
    have r0 := norm_pos_iff.2 (E.t_ne_zero hn)
    have r1 := (E.norm_t_lt (E.θ z n)).le
    have et (ζ : Roots p ℂ_[p]) : E.t (E.θ ζ n) = ζ.e (.ofAdd ((E.ℓ E.γ).toAdd / (p : ℚ_[p]) ^ n)) - 1 := by rw [Edge.t, E.θ_apply]
    obtain ⟨s, s1, s2⟩ := BoundedVanishing.conjugates z _ (sub_ne_zero.1 (et z ▸ E.t_ne_zero hn))
    rw [← et] at s1 s2
    refine BoundedVanishing.strassmann_circle s (a := b) (x := fun w => w * δ E.γ - 1) r0.ne' (by positivity) lo (fun _ _ => by simp) (fun w k => ?_) ?_ m
    · obtain ⟨e, ζ, rfl⟩ := s2 w k
      rw [← et] at e
      have m : E.θ ζ n ∈ E.nearSet ℂ_[p] (c + 1) := ⟨e ▸ hn.1, fun d _ k => by simp [E.θ_eq_one _ _ k]⟩
      have q (χ : Chars G ℂ_[p]) : (χ E.γ : ℂ_[p]) * δ E.γ - 1 = E.t (χ * δ) := rfl
      rw [← E.θ_apply, q]
      exact ⟨(nr m).trans e, h ζ ▸ sum m⟩
    rintro j (k | k)
    · refine (le_trans ?_ (hlo j k.le).le).trans (le_mul_of_one_le_right (by positivity) (one_le_zpow_of_nonpos₀ r0 r1 l0))
      obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat (k.le.trans l0)
      have := norm_pos_iff.2 (E.t_ne_zero h0)
      simp only [zpow_neg, zpow_natCast, norm_mul, norm_inv, norm_pow, nr h0]; gcongr
    · grw [hM, zpow_le_zpow_right_of_le_one₀ r0 r1 k, zpow_add₀ r0.ne', zpow_natCast, s1]; linarith
  have this (n : ℕ) : ∀ m, ‖b m‖ ≤ max M 1 * (p : ℝ)⁻¹ ^ n := by
    induction n with
    | zero => simp [hM]
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact key _ (by positivity) ih
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one p0.le (Pow.inv_p_lt p)).const_mul _) (this · m)

section
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal S) S]
  {I : Ideal R} {T : R} {j : S →+* R} (K : Bdry.Coord I T j) {c : ℕ} {e : R → ℂ_[p]} {t : ℂ_[p]} (h : Bdry.Conv I T (c + 1) e t)
include h

theorem norm_term {x : Bdry I T} {i : ℕ} (hx : Bdry.Over c 0 (Bdry.inv I T ^ i * x)) (n : ℤ) : ‖e (j (K.coeff n x)) * t ^ n‖ ≤ ‖t‖ ^ i := by
  have ex : ∃ k : ℕ, (i : ℤ) ≤ ((c + 1) * k : ℕ) + n := ⟨(i - n).toNat, by rw [Nat.succ_mul]; omega⟩
  have m : K.coeff n x ∈ maximalIdeal S ^ Nat.find ex := by
    rcases q : Nat.find ex with _ | k
    · simp
    have := Nat.find_min ex (m := k) (by omega)
    rw [Nat.succ_mul] at this
    simpa [K.coeff_inv_pow_mul] using K.over_iff.1 hx k (n - i) (by omega)
  replace m := Ideal.mem_map_of_mem j m
  rw [Ideal.map_pow, ← K.I_eq] at m
  grw [norm_mul, h.norm_e_le m, norm_zpow, ← zpow_natCast, ← zpow_add₀ h.pos.ne', zpow_le_zpow_right_of_le_one₀ h.pos h.norm_lt.le (Nat.find_spec ex),
    zpow_natCast]

theorem null_terms {x : ι → Bdry I T} (hx : Bdry.Null c x) : Tendsto (fun q : ι × ℤ => e (j (K.coeff q.2 (x q.1))) * t ^ q.2) cofinite (𝓝 0) :=
  NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hε h.norm_lt
    obtain ⟨m, hm⟩ := hx.bdd
    exact eventually_cofinite.2 <| ((eventually_cofinite.1 (hx.null i)).biUnion fun α _ => (Set.finite_singleton α).prod (eventually_cofinite.1
      (NormedAddGroup.tendsto_nhds_zero.1 (K.hasSum h (hm α)).summable.tendsto_cofinite_zero ε hε))).subset fun q hq =>
      Set.mem_biUnion (x := q.1) (fun k => hq ((norm_term K h k _).trans_lt hi)) ⟨rfl, fun k => hq (by rwa [mul_comm])⟩

theorem hasSum_row {x : ι → Bdry I T} (hx : Bdry.Null c x) {r : ι → ℂ_[p]} {C : ℝ} (hr : ∀ i, ‖r i‖ ≤ C) :
    (∀ n, Summable fun i => r i * e (j (K.coeff n (x i)))) ∧
    HasSum (fun n : ℤ => (∑' i, r i * e (j (K.coeff n (x i)))) * t ^ n) (∑' i, r i * Bdry.val e t (x i)) := by
  obtain ⟨m, hm⟩ := hx.bdd
  have a i := (K.hasSum h (hm i)).mul_left (r i)
  have b := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (isBoundedUnder_le_mul_tendsto_zero (f := fun q : ι × ℤ => r q.1) (isBoundedUnder_of ⟨C, fun q => hr q.1⟩) (null_terms K h hx))
  simp only [smul_eq_mul, mul_comm (t ^ (_ : ℤ)), ← mul_assoc] at a b
  obtain ⟨σ, b⟩ := b
  have b' := (Equiv.prodComm _ _).hasSum_iff.2 b
  have s n : Summable fun i => r i * e (j (K.coeff n (x i))) := (summable_mul_right_iff (zpow_ne_zero n h.ne_zero)).1 (b'.summable.prod_factor n :)
  rw [(b.prod_fiberwise a).tsum_eq]
  exact ⟨s, b'.prod_fiberwise fun n => ((s n).hasSum.mul_right (t ^ n) :)⟩
end

theorem tendsto_of_chars {μ : ι → C(G, ℂ_[p]) →L[ℂ_[p]] ℂ_[p]} {l : Filter ι} (b : ∃ C, ∀ i f, ‖μ i f‖ ≤ C * ‖f‖) (δ : Chars G ℂ_[p])
    (h : ∀ ξ, IsOfFinOrder ξ → Tendsto (μ · (toFn (δ * ξ))) l (𝓝 0)) (f) : Tendsto (μ · f) l (𝓝 0) := by
  obtain ⟨f, rfl⟩ := ((Group.isUnit δ).map toFn).dvd (a := f)
  have e : Equicontinuous (DFunLike.coe ∘ μ) := ((NormedSpace.equicontinuous_TFAE μ).out 4 2).1 b
  have c := (e.isClosed_setOf_tendsto (l := l) (continuous_const (y := 0))).preimage (continuous_const_mul (toFn δ))
  let S := (CommMonoid.torsion (Chars G ℂ_[p])).map toFn
  refine closure_minimal (fun f m => ?_) c (kaplansky (Algebra.adjoin ℂ_[p] (S : Set C(G, ℂ_[p]))) (fun x y k => ?_) f)
  · rw [SetLike.mem_coe, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, S.closure_eq] at m
    change Tendsto (μ · (toFn δ * f)) l (𝓝 0)
    induction m using Submodule.span_induction with
    | mem x m => obtain ⟨ξ, k, rfl⟩ := m; exact h ξ k
    | zero => simp [tendsto_const_nhds]
    | add x y _ _ a b => simpa [mul_add] using a.add b
    | smul c x _ a => simpa using a.const_mul c
  obtain ⟨ξ, h, k⟩ := Chars.exists_ne_one ℂ_[p] (p := p) (div_ne_one.2 k)
  exact ⟨_, Algebra.subset_adjoin ⟨ξ, h, rfl⟩, fun e => k (by rw [map_div, div_eq_one]; exact Units.ext e)⟩

end ArtinAllFields.EF.Op.InvariantMeasures₂
