import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.StandardCoverPoints
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
open C.Rec
open P.Phase (frobeniusZPow frobenius_frobenius frobeniusIterate_zero frobeniusIterate_natCast frobenius_pow_prime_pow norm_frobeniusIterate pw)
open Tower₄ (TiltCp co)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z : Set (Pt p R)}
open Per

variable (U Z) in
def tilt : Subring (∀ ξ : GeometricPointOver Z, (ut U ξ.Ω).T) where
  carrier := {t | ∃ g : ℤ → R, ∀ ξ l, CongruentModP₂ (frobeniusZPow p l (t ξ)) (ξ.φ (g l))}
  zero_mem' := ⟨0, by simp [CongruentModP₂]⟩
  one_mem' := ⟨1, by simp [CongruentModP₂]⟩
  add_mem' := fun ⟨f, a⟩ ⟨g, b⟩ => ⟨f + g, fun ξ l => by simpa using (a ξ l).add (b ξ l)⟩
  mul_mem' := fun ⟨f, a⟩ ⟨g, b⟩ => ⟨f * g, fun ξ l => by simpa using (a ξ l).mul (b ξ l)⟩
  neg_mem' := fun ⟨f, a⟩ => ⟨-f, fun ξ l => by simpa using (a ξ l).neg⟩

instance : Small.{0} (tilt U Z) := by
  choose g h using fun t : tilt U Z => t.2
  exact small_of_injective (f := g) fun a b e => Subtype.ext (funext fun ξ => CongruentModP₂.ext (fun _ => h a ξ _) fun _ => by rw [e]; exact h b ξ _)

variable (U) in
def toTilt (y : Hol D →ₐ[ℂ_[p]] R) (m : Set.MapsTo (Pt.comap y) Z (spec D)) : ring K D →+* tilt U Z :=
  (RingHom.pi fun ξ : GeometricPointOver Z => hom U (φ := ξ.φ.comp y) (m ξ.mem)).codRestrict _ fun t =>
    ⟨fun l => y (sh D l t.1), fun ξ => cg_flat (φ := ξ.φ.comp y) (m ξ.mem) (hol t)⟩

variable (U Z) in
theorem tilt_src : IsSrc (U := U) (Ω := GeometricPointOver.Ω) fun ξ : GeometricPointOver Z => (Pi.evalRingHom _ ξ).comp (tilt U Z).subtype := by
  refine ⟨fun ξ ⟨_, _, h⟩ => (h ξ 0).1, Subtype.ext (funext fun ξ => CharP.cast_eq_zero (ut U ξ.Ω).T p), fun ⟨t, g, h⟩ =>
    ⟨⟨fun ξ => frobeniusZPow p (-1) (t ξ), fun l => g (l + -1), by simp [h]⟩, Subtype.ext (funext fun ξ => by simpa using frobenius_pow_prime_pow (p := p) (-1) 1 (t ξ))⟩, ?_⟩
  obtain ⟨r, h⟩ := exists_rho U (Tower₄.std p Unit)
  obtain ⟨x⟩ := (Tower₄.std p Unit).nonempty
  have m : Set.MapsTo (Pt.comap ((Algebra.ofId _ R).comp (Hol.ev _ x))) Z (spec (Tower₄.std p Unit)) := fun z _ =>
    Set.mem_of_eq_of_mem (Pt.ext fun _ => z.const _) (cpt_mem _ x)
  exact ⟨(toTilt U _ m).comp r, fun ξ => h ξ.Ω (ξ.φ.comp ((Algebra.ofId _ R).comp (Hol.ev _ x))) (m ξ.mem)⟩

theorem abs_le_of {u v : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (e : 0 < ε) (h : ∀ δ ≥ ε, u ≤ δ ↔ v ≤ δ) : |u - v| ≤ ε :=
  abs_sub_le_iff.2 ⟨by linarith [(h (ε + v) (by linarith)).2 (by linarith)], by linarith [(h (ε + u) (by linarith)).1 (by linarith)]⟩

theorem tilt_near (t : tilt U Z) (n : ℕ) (e : 0 < ε) : ∃ a, ∀ ξ : GeometricPointOver Z, ∀ δ ≥ ε, ‖ξ.φ a‖ ^ p ^ n ≤ δ ↔ ‖t.1 ξ‖ ≤ δ := by
  obtain ⟨g, h⟩ := t.2
  obtain ⟨m, l⟩ := (((Tower₄.small p).comp (tendsto_add_atTop_nat n)).eventually_le_const e).exists
  refine ⟨g (-(m + n : ℕ)) ^ p ^ m, fun ξ δ d => ?_⟩
  have N := NeZero.ne (p ^ (m + n))
  obtain ⟨δ, d0, rfl⟩ : ∃ r ≥ 0, r ^ p ^ (m + n) = δ := ⟨_, Real.rpow_nonneg (e.le.trans d) _, Real.rpow_inv_natCast_pow (e.le.trans d) N⟩
  rw [map_pow, norm_pow, ← pow_mul, ← pow_add, pow_le_pow_iff_left₀ (norm_nonneg _) d0 N, ← (h ξ _).le_iff (le_of_pow_le_pow_left₀ N d0 (l.trans d)),
    ← pow_le_pow_iff_left₀ (norm_nonneg _) d0 N, ← norm_pow, frobenius_pow_prime_pow, add_neg_cancel, frobeniusIterate_zero]

def down (F : ∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → ℝ) (z : Pt p R) : ℝ := F _ z.exists_geo.choose_spec.choose

variable {F : ∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → ℝ}

theorem down_le {m : Pt p R → ℝ} (h : ∀ ξ : GeometricPointOver Z, |m (.of ξ.φ) - F _ ξ.φ| ≤ ε) (z) (i : z ∈ Z) : |m z - down F z| ≤ ε := by
  have e := z.exists_geo.choose_spec.choose_spec
  exact le_of_eq_of_le (congrArg (|m · - down F z|) e.symm) (h ⟨_, _, Set.mem_of_eq_of_mem e i⟩)

theorem down_eq (h : ∀ ε > 0, ∃ m : Pt p R → ℝ, ∀ ξ : GeometricPointOver Z, |m (.of ξ.φ) - F _ ξ.φ| ≤ ε) (ξ : GeometricPointOver Z) : down F (.of ξ.φ) = F _ ξ.φ :=
  eq_of_forall_dist_le fun ε e => let ⟨m, h⟩ := h _ (half_pos e)
    (dist_triangle_left _ _ (m (.of ξ.φ))).trans ((add_le_add (down_le h _ ξ.mem) (h ξ)).trans_eq (add_halves ε))

variable (U Z) in
def locallyDigitFamilies : Subalgebra K (∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → (ut U Ω).P.B) where
  carrier := {w | ∀ C ⊆ Z, IsCompact C → ∀ᶠ V in (𝓝ˢ C ⊓ 𝓟 Z).smallSets, (fun ξ : GeometricPointOver V => w _ ξ.φ) ∈ good _ (tilt_src U V).le}
  algebraMap_mem' k _ _ _ := .of_forall fun _ => Subalgebra.algebraMap_mem _ k
  add_mem' a b C s c := ((a C s c).and (b C s c)).mono fun _ h => add_mem h.1 h.2
  mul_mem' a b C s c := ((a C s c).and (b C s c)).mono fun _ h => mul_mem h.1 h.2

theorem sec_coord_mem_families {j : ℕ} {E : Disc p (Fin j) Y} {ψ} (h : D.IsMor E (CompletedUnramifiedIntegers p K) ψ) (y : Hol D →ₐ[ℂ_[p]] R) (m : Set.MapsTo (Pt.comap y) Z (spec D)) :
    (fun _ φ => sec (tiltCoordinates U E ψ (φ.comp y))) ∈ locallyDigitFamilies U Z := fun C s cp => by
  have H := Tower₄.isMor_iff.1 h
  have (c : Fin j) : ∃ ρ < 1, ∀ᶠ z : Pt p R in 𝓝ˢ C, z (y (sh D 0 fun x => co E (ψ x) c)) < ρ := by
    obtain ⟨a, l, b⟩ := cp.exists_forall_le' (Pt.continuous_val (y (sh D 0 fun x => co E (ψ x) c))).neg.continuousOn (a := -1) fun z i => by
      obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
      exact neg_lt_neg ((norm_flat (U := U) (φ := φ.comp y) (H c)).symm.trans_lt (flat_lt (m (s i)) (H c) fun _ => Tower₄.co_lt _ _ _))
    obtain ⟨ρ, l, l'⟩ := exists_between (neg_lt.1 l)
    exact ⟨ρ, l', (isOpen_lt (Pt.continuous_val _) continuous_const).mem_nhdsSet.2 fun z i => (le_neg.1 (b z i)).trans_lt l⟩
  choose ρ l b using this
  filter_upwards [eventually_smallSets_subset.2 (inter_mem_inf (eventually_all.2 b) (mem_principal_self Z))] with V s
  exact (tilt_src U V).sec (fun c => toTilt U y (fun _ i => m (s i).2) ⟨_, H c⟩) fun c =>
    ⟨_, l c, fun ξ => (norm_flat (φ := ξ.φ.comp y) (H c)).trans_le ((s ξ.mem).1 c).le⟩

theorem aeval_mem_families {I : Type} {w : ∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → I → (ut U Ω).P.B} (h : ∀ i, (w · · i) ∈ locallyDigitFamilies U Z) (P : MvPolynomial I K) :
    (fun Ω φ => MvPolynomial.aeval (w Ω φ) P) ∈ locallyDigitFamilies U Z := by
  induction P using MvPolynomial.induction_on <;> simp only [MvPolynomial.aeval_C, map_add, map_mul, MvPolynomial.aeval_X]
  next k => exact Subalgebra.algebraMap_mem _ k
  next a b => exact add_mem a b
  next i a => exact mul_mem a (h i)

theorem cont {w} (h : w ∈ locallyDigitFamilies U Z) : ∃ n : Pt p R → ℝ, ContinuousOn n Z ∧ ∀ (Ω : Geo p) φ, .of φ ∈ Z → n (.of φ) = (ut U Ω).P.N 0 (w Ω φ) := by
  let F (Ω φ) := (ut U Ω).P.N 0 (w Ω φ)
  have A (z) (i : z ∈ Z) : ∃ V ∈ 𝓝[Z] z, ∀ ε > 0, ∃ m : Pt p R → ℝ, Continuous m ∧ ∀ ξ : GeometricPointOver V, |m (.of ξ.φ) - F _ ξ.φ| ≤ ε := by
    obtain ⟨V, m, h⟩ := (h {z} (by simpa) isCompact_singleton).exists_mem_of_smallSets
    refine ⟨V, by rwa [nhdsSet_singleton] at m, fun ε e => ?_⟩
    obtain ⟨s, c, H⟩ := (tilt_src U V).digits h 0 e
    have π0 := zpow_pos (pi_pos U)
    choose a ha using fun i => tilt_near (c i) 0 (div_pos e (π0 i))
    refine ⟨fun z => ‖fun i : s => ‖U.π‖ ^ i.1 * z (a i)‖, by fun_prop, fun ξ => abs_le_of (norm_nonneg _) (apply_nonneg _ _) e fun δ d => ?_⟩
    have H := (H ξ 0 le_rfl).trans d
    have (i : ℤ) : ‖‖U.π‖ ^ i * Pt.of ξ.φ (a i)‖ ≤ δ ↔ (ut U ξ.Ω).P.N 0 (U.π ^ i • (ut U ξ.Ω).P.tm ((c i).1 ξ)) ≤ δ := by
      simpa [le_div_iff₀' (π0 i), N_smul, NormTeichmuller] using ha i ξ (δ / ‖U.π‖ ^ i) (by gcongr)
    simp only [pi_norm_le_iff_of_nonneg (e.le.trans d), this, Subtype.forall]
    exact ⟨fun k => nle H (gaussNorm_sum_le₂ (e.le.trans d) k), fun k i m => (orth _ _ s (fun i => (c i).1 ξ) i m).trans (nle (gaussNorm_sub_le_symm H) k)⟩
  refine ⟨down F, continuousOn_of_locally_uniform_approx_of_continuousWithinAt fun z i u hu => ?_, fun Ω φ i => ?_⟩ <;> obtain ⟨V, m, H⟩ := A _ i
  · obtain ⟨ε, e, s⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 hu
    obtain ⟨g, c, H⟩ := H ε e
    exact ⟨V, m, g, c.continuousWithinAt, fun y i => s ((abs_sub_comm _ _).trans_le (down_le H y i))⟩
  · exact down_eq (F := F) (fun ε e => (H ε e).imp fun _ h => h.2) ⟨Ω, φ, mem_of_mem_nhdsWithin i m⟩

end ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
