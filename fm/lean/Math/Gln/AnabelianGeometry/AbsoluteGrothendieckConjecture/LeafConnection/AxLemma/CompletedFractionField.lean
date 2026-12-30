import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AxLemma.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AxLemma.GroupOnConstants

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m) (Y : Gal G B.H0)
  {r : Fin (m + 1) → ℝ} {ν : PS m G.CC → ℝ}

def exponentialSumSubring (hr : Gen B.β r) : Subring (PS m G.CC) := characterSumSubring₂ (fun i => (hr i).1.le) (ax_add B) ⊤

theorem ax_R_iff (hr : Gen B.β r) (f : PS m G.CC) : f ∈ exponentialSumSubring B hr ↔ f ∈ CharacterSumFunctions B.β Set.univ r := Iff.rfl

theorem mem_exponentialSumSubring_of_mem_groupRing (hr : Gen B.β r) {F : Set G.CC} {A : Set (Fin B.h → ℤ_[p])} {f : PS m G.CC}
    (hf : f ∈ GroupRingImage₂ B.β F A) : f ∈ exponentialSumSubring B hr :=
  groupRing_le_characterSumSubring (fun i => (hr i).1.le) (ax_add B) ⊤ F (groupRing_mono B subset_rfl (Set.subset_univ A) hf)

theorem ax_C_R (hr : Gen B.β r) (c : G.CC) : C c ∈ exponentialSumSubring B hr :=
  mem_exponentialSumSubring_of_mem_groupRing B hr (ax_C_mem B (A := Set.univ) (Set.mem_univ c))

theorem ax_nu_C (hN : IsNormProperties p) (hr : Gen B.β r) (hν : IsMultiplicativeSpectralNorm B.β r ν) (c : G.CC) : ν (C c) = ‖c‖ := by
  have hle : ∀ c : G.CC, ν (C c) ≤ ‖c‖ := fun c =>
    hν.2.1 _ _ (norm_nonneg c) (DLe_of_Le_of_zero_mem (additiveForm_apply_zero (ax_add B)) (Set.mem_univ _) (gaussLe_C c))
  have h1 : ν 1 = 1 := leafCharacter_zero B ▸ (hN G.CC G.io m B.h B.β r ν (ax_Lin B) hr hν).2.2.1 0
  refine le_antisymm (hle c) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [norm_zero]; exact (hν.1 _ (ax_C_R B hr 0)).1
  have h2 := ((hν.1 _ (ax_C_R B hr c)).2 _ (ax_C_R B hr c⁻¹)).1
  rw [← map_mul, mul_inv_cancel₀ hc, map_one, h1] at h2
  have h3 := mul_le_mul_of_nonneg_left (hle c⁻¹) (hν.1 _ (ax_C_R B hr c)).1
  rw [← h2, norm_inv, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hc)] at h3
  exact h3

theorem ax_T_iso (hN : IsNormProperties p) (hr : Gen B.β r) (hν : IsMultiplicativeSpectralNorm B.β r ν) (σ : Y.Γ) {f : PS m G.CC}
    (hf : f ∈ exponentialSumSubring B hr) : axT B Y σ f ∈ exponentialSumSubring B hr ∧ ν (axT B Y σ f) = ν f :=
  (hN G.CC G.io m B.h B.β r ν (ax_Lin B) hr hν).2.2.2.2.1 (MulSemiringAction.toRingEquiv Y.Γ G.CC σ)
    (fun i => Y.ch σ (B.wt i)) (B.ρ ⟨Y.res σ, Y.res_mem σ⟩).toEquiv (Y.isom σ) (fun _ => norm_character_eq_one B Y σ _)
    (fun i a => ax_twist B Y σ i a) f hf

structure axE (hr : Gen B.β r) (ν : PS m G.CC → ℝ) where
  E : Type
  [i1 : NontriviallyNormedField E]
  [i2 : IsUltrametricDist E]
  [i3 : CompleteSpace E]
  J : PS m G.CC → E
  κ : G.CC →+* E
  ψ : Y.Γ → E →+* E
  J_add : ∀ {f f'}, f ∈ exponentialSumSubring B hr → f' ∈ exponentialSumSubring B hr → J (f + f') = J f + J f'
  J_mul : ∀ {f f'}, f ∈ exponentialSumSubring B hr → f' ∈ exponentialSumSubring B hr → J (f * f') = J f * J f'
  J_neg : ∀ {f}, f ∈ exponentialSumSubring B hr → J (-f) = -J f
  J_C : ∀ c, J (C c) = κ c
  J_norm : ∀ {f}, f ∈ exponentialSumSubring B hr → ‖J f‖ = ν f
  J_ne : ∀ {f}, f ∈ exponentialSumSubring B hr → f ≠ 0 → J f ≠ 0
  κ_norm : ∀ c, ‖κ c‖ = ‖c‖
  ψ_norm : ∀ σ z, ‖ψ σ z‖ = ‖z‖
  T_mem : ∀ σ {f}, f ∈ exponentialSumSubring B hr → axT B Y σ f ∈ exponentialSumSubring B hr
  ψ_J : ∀ σ {f}, f ∈ exponentialSumSubring B hr → ψ σ (J f) = J (axT B Y σ f)
  dense : ∀ W : Subfield E, IsClosed (W : Set E) → (∀ f ∈ GroupRingImage₂ B.β Set.univ Set.univ, J f ∈ W) → ∀ z, z ∈ W

attribute [instance] axE.i1 axE.i2 axE.i3

theorem nonempty_completedFractionField (hN : IsNormProperties p) (hP : FractionFieldNormCompletion) (hr : Gen B.β r) (hν : IsMultiplicativeSpectralNorm B.β r ν) :
    Nonempty (axE B Y hr ν) := by
  classical
  have hI := hN G.CC G.io m B.h B.β r ν (ax_Lin B) hr hν
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hz : ∀ f : exponentialSumSubring B hr, ν f = 0 ↔ f = 0 := fun f => ⟨fun h => Subtype.ext (hI.2.2.2.1 f f.2 h), by
    rintro rfl
    simpa using ax_nu_C B hN hr hν 0⟩
  obtain ⟨E, i1, i2, i3, j, hj, hd, he⟩ := hP (exponentialSumSubring B hr) (fun f => ν f)
    (fun f f' => ((hν.1 f f.2).2 f' f'.2).1) (fun f f' => ((hν.1 f f.2).2 f' f'.2).2)
    (fun f => (hν.1 f f.2).1) hz ⟨⟨C (p : G.CC), ax_C_R B hr _⟩, by
      simp only [ax_nu_C B hN hr hν, G.norm_p]
      exact ⟨by positivity, (inv_lt_one_of_one_lt₀ hp1).ne⟩⟩
  choose ψ hψ1 hψ2 using fun σ : Y.Γ => he ((axT B Y σ).restrict (exponentialSumSubring B hr) (exponentialSumSubring B hr)
    fun f hf => (ax_T_iso B Y hN hr hν σ hf).1) fun f => (ax_T_iso B Y hN hr hν σ f.2).2
  let J : PS m G.CC → E := fun f => if h : f ∈ exponentialSumSubring B hr then j ⟨f, h⟩ else 0
  have hJ : ∀ {f} (h : f ∈ exponentialSumSubring B hr), J f = j ⟨f, h⟩ := fun h => dif_pos h
  have hsub : ∀ {f f'}, f ∈ exponentialSumSubring B hr → f' ∈ exponentialSumSubring B hr → ‖J f - J f'‖ = ν (f - f') := fun h h' => by
    rw [hJ h, hJ h', ← map_sub, hj]; rfl
  refine ⟨{ E := E, J := J, κ := j.comp ((C : G.CC →+* PS m G.CC).codRestrict _ (ax_C_R B hr)), ψ := ψ
            J_add := fun h h' => by rw [hJ h, hJ h', hJ (add_mem h h'), ← map_add]; rfl
            J_mul := fun h h' => by rw [hJ h, hJ h', hJ (mul_mem h h'), ← map_mul]; rfl
            J_neg := fun h => by rw [hJ h, hJ (neg_mem h), ← map_neg]; rfl
            J_C := fun c => hJ (ax_C_R B hr c)
            J_norm := fun h => by rw [hJ h, hj]
            J_ne := fun h h0 h1 => h0 (congrArg Subtype.val ((hz ⟨_, h⟩).1 (by rw [← hj, ← hJ h, h1, norm_zero])))
            κ_norm := fun c => (hj _).trans (ax_nu_C B hN hr hν c)
            ψ_norm := hψ1
            T_mem := fun σ _ h => (ax_T_iso B Y hN hr hν σ h).1
            ψ_J := fun σ _ h => by rw [hJ h, hψ2, hJ (ax_T_iso B Y hN hr hν σ h).1]; rfl
            dense := fun W hW hG z => ?_ }⟩
  have h1 : ∀ f : exponentialSumSubring B hr, j f ∈ W := fun f => by
    refine hW.closure_subset (Metric.mem_closure_iff.2 fun η hη => ?_)
    obtain ⟨x, hx, hx'⟩ := hI.2.2.2.2.2.2 (linearIndependent_leaf_forms B) ⊤ 0 (fun _ _ => trivial) f f.2 (η / 2) (half_pos hη)
    refine ⟨J x, hG x hx, ?_⟩
    rw [dist_eq_norm, ← hJ f.2, hsub f.2 (mem_exponentialSumSubring_of_mem_groupRing B hr hx)]
    linarith
  refine hW.closure_subset (Metric.mem_closure_iff.2 fun η hη => ?_)
  obtain ⟨f, f', -, h⟩ := hd z η hη
  exact ⟨_, div_mem (h1 f) (h1 f'), by rwa [dist_eq_norm]⟩

namespace axE
variable {B Y} {hr : Gen B.β r} (X : axE B Y hr ν)

theorem J_one : X.J 1 = 1 := by rw [← map_one (C : G.CC →+* PS m G.CC), X.J_C, map_one]
theorem J_zero : X.J 0 = 0 := by rw [← map_zero (C : G.CC →+* PS m G.CC), X.J_C, map_zero]
theorem J_sub {f f' : PS m G.CC} (h : f ∈ exponentialSumSubring B hr) (h' : f' ∈ exponentialSumSubring B hr) : X.J (f - f') = X.J f - X.J f' := by
  rw [sub_eq_add_neg, X.J_add h (neg_mem h'), X.J_neg h', sub_eq_add_neg]
theorem J_pow {f : PS m G.CC} (h : f ∈ exponentialSumSubring B hr) (n : ℕ) : X.J (f ^ n) = X.J f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, X.J_one]
  | succ n ih => rw [pow_succ, pow_succ, X.J_mul (pow_mem h n) h, ih]
theorem ψ_κ (σ : Y.Γ) (c : G.CC) : X.ψ σ (X.κ c) = X.κ (σ • c) := by
  rw [← X.J_C, X.ψ_J σ (ax_C_R B hr c), ax_T_C, X.J_C]
theorem norm_p : ‖(p : X.E)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast X.κ, X.κ_norm, G.norm_p]

def im (S : Subring (PS m G.CC)) (hS : S ≤ exponentialSumSubring B hr) : Subring X.E where
  carrier := X.J '' S
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, S.mul_mem ha hb, X.J_mul (hS ha) (hS hb)⟩
  one_mem' := ⟨1, S.one_mem, X.J_one⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, S.add_mem ha hb, X.J_add (hS ha) (hS hb)⟩
  zero_mem' := ⟨0, S.zero_mem, X.J_zero⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, S.neg_mem ha, X.J_neg (hS ha)⟩

theorem frac {x y u v : PS m G.CC} (hx : x ∈ exponentialSumSubring B hr) (hy : y ∈ exponentialSumSubring B hr) (hu : u ∈ exponentialSumSubring B hr)
    (hv : v ∈ exponentialSumSubring B hr) (hy0 : y ≠ 0) (hv0 : v ≠ 0) :
    ν (x * v - y * u) = ‖X.J x / X.J y - X.J u / X.J v‖ * ν y * ν v := by
  have h1 := X.J_ne hy hy0
  have h2 := X.J_ne hv hv0
  rw [← X.J_norm (sub_mem (mul_mem hx hv) (mul_mem hy hu)), X.J_sub (mul_mem hx hv) (mul_mem hy hu),
    X.J_mul hx hv, X.J_mul hy hu, ← X.J_norm hy, ← X.J_norm hv, ← norm_mul, ← norm_mul]
  congr 1
  field_simp

theorem move (σ : Y.Γ) {x y : PS m G.CC} (hx : x ∈ exponentialSumSubring B hr) (hy : y ∈ exponentialSumSubring B hr) (hy0 : y ≠ 0) :
    ν (axT B Y σ x * y - x * axT B Y σ y) = ‖X.ψ σ (X.J x / X.J y) - X.J x / X.J y‖ * ν y ^ 2 := by
  have h1 : ν (axT B Y σ y) = ν y := by
    rw [← X.J_norm (X.T_mem σ hy), ← X.ψ_J σ hy, X.ψ_norm, X.J_norm hy]
  have h0 : axT B Y σ y ≠ 0 := fun h => X.J_ne hy hy0 (by
    rw [← norm_eq_zero, ← X.ψ_norm σ, X.ψ_J σ hy, h, X.J_zero, norm_zero])
  rw [mul_comm x, X.frac (X.T_mem σ hx) (X.T_mem σ hy) hx hy h0 hy0, map_div₀, X.ψ_J σ hx, X.ψ_J σ hy, h1]
  ring

end axE
end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
