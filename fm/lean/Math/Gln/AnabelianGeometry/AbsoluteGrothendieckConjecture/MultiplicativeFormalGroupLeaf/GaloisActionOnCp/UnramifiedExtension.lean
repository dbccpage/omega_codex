import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.GaloisData

noncomputable section

open Filter Topology

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

def padicPrimeToPRootsOfUnity : Set (PadicAlgCl p) := {a | ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ a ^ m = 1}

def maxUnramified : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p)

def padicInertiaSubgroup : Subgroup (padicAbsGaloisGroup p) := (maxUnramified p).fixingSubgroup

def completedMaxUnramified : Subfield ℂ_[p] :=
  ((maxUnramified p).toSubfield.map (algebraMap (PadicAlgCl p) ℂ_[p])).topologicalClosure

theorem padicInertiaSubgroup_closed : IsClosed (padicInertiaSubgroup p : Set (padicAbsGaloisGroup p)) :=
  InfiniteGalois.fixingSubgroup_isClosed _

instance padicInertiaSubgroup_compact : CompactSpace (padicInertiaSubgroup p) :=
  compactSpace_padicAbsGalois_subgroup_of_isClosed _ (padicInertiaSubgroup_closed p)

theorem completedMaxUnramified_closed : IsClosed (completedMaxUnramified p : Set ℂ_[p]) :=
  Subfield.isClosed_topologicalClosure _

variable {p}

theorem padicInertiaSubgroup_fix_K0 (h : padicInertiaSubgroup p) (a : PadicAlgCl p) (ha : a ∈ maxUnramified p) :
    (h : padicAbsGaloisGroup p) a = a :=
  h.2 ⟨a, ha⟩

theorem completedMaxUnramified_fix (h : padicInertiaSubgroup p) (x : ℂ_[p]) (hx : x ∈ completedMaxUnramified p) : h • x = x := by
  have hcl : IsClosed {y : ℂ_[p] | h • y = y} :=
    isClosed_eq (galoisExtendCompletion_continuous (h : padicAbsGaloisGroup p)) continuous_id
  have hsub : (((maxUnramified p).toSubfield.map (algebraMap (PadicAlgCl p) ℂ_[p]) : Subfield ℂ_[p]) :
      Set ℂ_[p]) ⊆ {y : ℂ_[p] | h • y = y} := by
    rintro y ⟨a, ha, rfl⟩
    show (h : padicAbsGaloisGroup p) • ((a : PadicAlgCl p) : ℂ_[p]) = (a : ℂ_[p])
    rw [padicAbsGalois_smul_coe, padicInertiaSubgroup_fix_K0 h a ha]
  exact closure_minimal hsub hcl hx

theorem algebraMap_mem_completedMaxUnramified (q : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] q ∈ completedMaxUnramified p := by
  apply Subfield.le_topologicalClosure
  refine Subfield.mem_map.2 ⟨algebraMap ℚ_[p] (PadicAlgCl p) q,
    IntermediateField.algebraMap_mem _ q, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]

def padicToCompletedUnramified : ℚ_[p] →+* completedMaxUnramified p :=
  (algebraMap ℚ_[p] ℂ_[p]).codRestrict (completedMaxUnramified p) algebraMap_mem_completedMaxUnramified

theorem isAlgebraic_completedMaxUnramified_coe (a : PadicAlgCl p) : IsAlgebraic (completedMaxUnramified p) (a : ℂ_[p]) := by
  obtain ⟨f, hf0, hf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a
  refine ⟨f.map padicToCompletedUnramified, (Polynomial.map_ne_zero_iff padicToCompletedUnramified.injective).2 hf0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : (algebraMap (completedMaxUnramified p) ℂ_[p]).comp padicToCompletedUnramified = algebraMap ℚ_[p] ℂ_[p] := by
    ext q; rfl
  rw [hc, ← Polynomial.aeval_def, PadicComplex.coe_eq, Polynomial.aeval_algebraMap_apply, hf,
    map_zero]

theorem completedMaxUnramified_dense (x : ℂ_[p]) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℂ_[p], IsAlgebraic (completedMaxUnramified p) y ∧ ‖x - y‖ < ε := by
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hε
  exact ⟨a, isAlgebraic_completedMaxUnramified_coe a, by rwa [← dist_eq_norm]⟩

variable (p)

def inertiaCyclotomicChar : padicInertiaSubgroup p →* ℤ_[p]ˣ := (padicCyclotomicChar).comp (padicInertiaSubgroup p).subtype

variable {p}

theorem inertiaCyclotomicChar_cont : Continuous fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) :=
  padicCyclotomicChar_cont.comp continuous_subtype_val

theorem inertiaCyclotomicChar_cyc (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) (σ : padicInertiaSubgroup p) :
    σ • ζ = ζ ^ ((PadicInt.toZModPow n (inertiaCyclotomicChar p σ : ℤ_[p])).val) :=
  padicCyclotomicChar_cyc n ζ hζ (σ : padicAbsGaloisGroup p)

theorem inertiaCyclotomicChar_triv (σ : padicInertiaSubgroup p) (hσ : ∀ x : ℂ_[p], σ • x = x) : inertiaCyclotomicChar p σ = 1 :=
  padicCyclotomicChar_triv (σ : padicAbsGaloisGroup p) hσ

variable (p)

structure completedUnramifiedProps : Prop where
  K'_discrete : ∃ π ∈ completedMaxUnramified p, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧
    ∀ x ∈ completedMaxUnramified p, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n
  K'_res : ∀ P : Polynomial (completedMaxUnramified p), P.Monic → 0 < P.natDegree →
    (∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ 1) →
    ∃ x ∈ completedMaxUnramified p, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1
  KPrimeExtensionsTotallyRamified : ∀ E : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) E →
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ completedMaxUnramified p, ‖π‖ = ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E) ∧
      (∀ x ∈ completedMaxUnramified p, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank (completedMaxUnramified p) E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank (completedMaxUnramified p) E) → ℂ_[p], (∀ i, a i ∈ completedMaxUnramified p) ∧
        z = ∑ i, a i * vp ^ (i : ℕ))
  galK : ∀ (L : IntermediateField (completedMaxUnramified p) ℂ_[p]), FiniteDimensional (completedMaxUnramified p) L →
    IsGalois (completedMaxUnramified p) L →
    ∀ e : L ≃ₐ[completedMaxUnramified p] L, ∃ σ : padicInertiaSubgroup p, ∀ y : L, σ • (y : ℂ_[p]) = (e y : ℂ_[p])

variable {p}

def galoisDataOfCompletedProps (T : completedUnramifiedProps p) : AbsoluteGrothendieck.LeafBundles.LeafBundleExample.discreteValuedGaloisData p ℂ_[p] (padicInertiaSubgroup p) where
  norm_p := padicComplex_norm_prime₄
  isom σ x := sub_isom _ σ x
  G_compact := padicInertiaSubgroup_compact p
  orbit_cont x := sub_orbit_cont _ x
  ιq := algebraMap ℚ_[p] ℂ_[p]
  ιq_norm := padicComplex_norm_algebraMap
  ιq_fix σ q := padicAbsGalois_subgroup_smul_algebraMap _ σ q
  chi := inertiaCyclotomicChar p
  chi_cont := inertiaCyclotomicChar_cont
  chi_cyc := inertiaCyclotomicChar_cyc
  chi_triv := inertiaCyclotomicChar_triv
  K' := completedMaxUnramified p
  K'_closed := completedMaxUnramified_closed p
  K'_fix σ x hx := completedMaxUnramified_fix σ x hx
  K'_discrete := T.K'_discrete
  K'_res := T.K'_res
  KPrimeExtensionsTotallyRamified := T.KPrimeExtensionsTotallyRamified
  K'_dense := completedMaxUnramified_dense
  galK := T.galK

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
