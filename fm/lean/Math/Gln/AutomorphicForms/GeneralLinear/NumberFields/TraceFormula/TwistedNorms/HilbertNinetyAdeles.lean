import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.FundamentalLemmaAlgebra
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.AdeleComponents

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top GeneralLinearForms.TwistedTrace.TwistedTraceAlgebra
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)
variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] {m : ℕ}

namespace TwistedTraceAlgebra
theorem hilbertNinety_map_of_twistedNorm_eq_one {O S : Type} [CommRing O] [CommRing S] {r : ℕ} (j : O →+* S) (s : S →+* S) (σ : O →+* O) (hj : Function.Injective j) (hσ : Cyc σ m r)
    (hc : ∀ x, j (σ x) = s (j x)) (t : GL (Fin m) O) (ht : nrm (mp s) (mp j t) r = 1) :
    ∃ y, mp j t * mp s (mp j y) = mp j y ∧ ∀ c, (∀ i, Commute c (nrm (mp s) (mp j t) i)) → Commute c (mp j y) := by
  have hc' : ∀ x : GL (Fin m) O, mp j (mp σ x) = mp s (mp j x) := fun x => by ext a b; exact hc _
  simp only [← nrm_map _ _ _ hc'] at ht ⊢
  obtain ⟨_, sp, ⟨y, rfl⟩, hy⟩ := matrix_hilbert_ninety O σ m r t.val hσ (by rw [← nrm_val, mp_inj hj (ht.trans (map_one _).symm)]; rfl)
  refine ⟨y, by rw [← hc', ← map_mul]; exact congrArg _ (Units.ext hy), fun c h => Commute.units_of_val ?_⟩
  change Commute c.val (j.mapMatrix y.val)
  clear hy
  generalize y.val = z at sp
  induction sp using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [← nrm_val]; exact (h i).units_val
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact a.add_right b
  | smul a x _ b => exact (show j.mapMatrix (a • x) = j a • j.mapMatrix x by ext; simp) ▸ b.smul_right _
end TwistedTraceAlgebra

theorem adelicHilbertNinety_holds (X : CyclicTwistData k K) : AdelicHilbertNinety X := by
  intro m t ht
  obtain ⟨-, cE, cv, co⟩ := X.cyc m
  have nE := nrm_map glInfiniteComponent _ _ X.ginf_mp_s t
  have nv := fun v => nrm_map (mp (ProjectionToCompletionsAbove v)) _ _ (X.mPv_s v) t
  obtain ⟨e, e1, e2⟩ := hilbertNinety_map_of_twistedNorm_eq_one (RingHom.id _) _ _ Function.injective_id cE (fun _ => rfl) (glInfiniteComponent t) ((nE _).symm.trans (by rw [ht, map_one]))
  have : ∀ v : Pl k, ∃ y, (mp (ProjectionToCompletionsAbove v) t * mp (X.sv v) y = y ∧ ∀ c, (∀ i, Commute c (nrm (mp (X.sv v)) (mp (ProjectionToCompletionsAbove v) t) i)) → Commute c y) ∧
      (Cyc (X.so v) m (finrank k K) ∧ mp (ProjectionToCompletionsAbove v) t ∈ IntegralGLAbove K v m → y ∈ IntegralGLAbove K v m) := fun v => by
    have n : nrm (mp (X.sv v)) (mp (ProjectionToCompletionsAbove v) t) (finrank k K) = 1 := (nv v _).symm.trans (by rw [ht, map_one])
    by_cases h : Cyc (X.so v) m (finrank k K) ∧ mp (ProjectionToCompletionsAbove v) t ∈ IntegralGLAbove K v m
    · obtain ⟨t₀, e⟩ := mem_integralGLAbove_iff_exists_map.1 h.2
      rw [← e] at n ⊢
      obtain ⟨y, hy⟩ := hilbertNinety_map_of_twistedNorm_eq_one (IntegersAbove K v).subtype _ _ Subtype.val_injective h.1 (X.cmp.2.2.2 v) t₀ n
      exact ⟨_, hy, fun _ => mem_integralGLAbove_iff_exists_map.2 ⟨y, rfl⟩⟩
    · obtain ⟨y, hy⟩ := hilbertNinety_map_of_twistedNorm_eq_one (RingHom.id _) _ _ Function.injective_id (cv v) (fun _ => rfl) (mp (ProjectionToCompletionsAbove v) t) n
      exact ⟨y, hy, fun h' => (h h').elim⟩
  choose f f1 f2 using this
  obtain ⟨y, rfl, hy⟩ := mPv_ex e f ((co.and (mPv_ae t)).mono f2)
  refine ⟨y, mPv_ext (k := k) (by rw [map_mul, X.ginf_mp_s]; exact e1) fun v => by rw [map_mul, X.mPv_s, hy, (f1 v).1], fun c h => mPv_ext (k := k) ?_ fun v => ?_⟩
  · rw [map_mul, map_mul]; exact e2 _ fun i => (congrArg (Commute _) (nE i)).mp ((h i).map glInfiniteComponent)
  · rw [map_mul, map_mul, hy]; exact (f1 v).2 _ fun i => nv v i ▸ (h i).map _

end GeneralLinearForms.TwistedTrace
