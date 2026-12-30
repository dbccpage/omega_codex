import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_ends
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem par {k : Type} [Field k] [NumberField k] (f : Form k) (h : Eigen f) : ∃ S a, Par f S a := by
  have hf : {v | ¬ ∃ a, Sat v f.φ a}.Finite := h
  have ha : ∀ v, ∃ a, v ∉ hf.toFinset → Sat v f.φ a := fun v => by
    by_cases h : ∃ a, Sat v f.φ a
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (hf.mem_toFinset.2 h) h'⟩
  choose a ha using ha
  exact ⟨_, a, ha⟩

theorem wpr {k : Type} [Field k] [NumberField k] (h : ∀ S : Finset (Pl k), ∃ S' ⊇ S, ProductsExactOff S') : WPr k := by
  intro c d hc hd
  obtain ⟨S, a, ha⟩ := par c hc
  obtain ⟨T, b, hb⟩ := par d hd
  obtain ⟨U, hU, hP⟩ := h (S ∪ T)
  have ha' : Par c U a := fun v hv => ha v fun e => hv (hU (Finset.mem_union_left _ e))
  have hb' : Par d U b := fun v hv => hb v fun e => hv (hU (Finset.mem_union_right _ e))
  obtain ⟨Y, hY⟩ := hP c d a b ha' hb'
  exact ⟨Y, U.eventually_cofinite_notMem.mono fun v hv => ⟨_, _, ha' v hv, hb' v hv, hY v hv⟩⟩

theorem sets (hc : WhittakerExponentBound.St_cS) (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (B : Finset (Pl k)) (B' : Finset (Pl K)) :
    ∃ N S S', B ⊆ S ∧ B' ⊆ S' ∧ Over S S' ∧ FieldsBelow.OvN N S ∧ FieldsBelow.OvN N S' := by
  obtain ⟨M, N, V, T, V', T', fd, fd', -, -, -, -, -, hBk, hBK, hO, hN, hdk, hdK, hSk, hSK⟩ := hc k K 2 B B' Nat.prime_two
  exact ⟨N, _, _, hBk, hBK, hO, ⟨hN, hdk, hSk⟩, hN, hdK, hSK⟩

theorem bij (k L : Type) [Field k] [Field L] [Algebra k L] (h : Module.finrank k L = 1) : Function.Bijective (algebraMap k L) :=
  ⟨(algebraMap k L).injective, Algebra.surjective_algebraMap_iff.2 (Subalgebra.bot_eq_top_of_finrank_eq_one h).symm⟩

theorem mainI : WhittakerExponentBound.St_t10 → TemperedEverywhere.ExponentBoundOfWeakInduction → GlobalArchimedeanVectors.TemperedAtInfinityOfWeakInduction → TemperedEverywhere.UnitModuliPassAlongExtensions → TemperedEverywhere.St_ev → TemperedEverywhere.St_EvI := by
  intro t10 t1 ti fl ev h0 hT k K _ _ _ _ _ _ hw hi
  have e : TemperedOfAlmostEverywhereTempered K := ev K hw (t1 k K hi fun v f δ α => t10 h0 k v f δ α) (ti k K hi (hT k))
  exact ⟨e, fun h f => e.2 f ((fl k K).1 hi h _)⟩

theorem mainA : WhittakerExponentBound.St_cS → ProductsFromTransfers.St_Ev → SatakeUniqueness.SatakeParametersUnique₂ → TemperedEverywhere.UnitModuliPassAlongExtensions → TemperedEverywhere.St_EvI → TemperedEverywhere.St_EvA := by
  intro cS Ev sU fl evI h0 hT hE
  have tow := Ev h0 (fun _ _ _ => True) ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩ hE
  have hw : ∀ (K : Type) [Field K] [NumberField K], WPr K := fun K _ _ => wpr fun S => by
    obtain ⟨N, S₁, _, h1, -, -, h2, -⟩ := sets cS K K S ∅
    exact ⟨S₁, h1, tow.2.1 K trivial N S₁ h2⟩
  have hi : ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K := fun K _ _ f S b hb => by
    obtain ⟨N, S₁, S₂, -, h1, -, h2, h3⟩ := sets cS ℚ K ∅ S
    obtain ⟨Y, hY⟩ := (hE ℚ K trivial trivial N S₁ S₂ h2 h3).2 f b fun v hv => hb v fun e => hv (h1 e)
    exact ⟨Y, S₁.eventually_cofinite_notMem.mono hY⟩
  have hl : ∀ (K : Type) [Field K] [NumberField K], WeakBaseChange ℚ K := fun K _ _ f hf => by
    obtain ⟨S, a, ha⟩ := par f hf
    obtain ⟨N, S₁, S₂, h1, -, hO, h2, h3⟩ := sets cS ℚ K S ∅
    have ha' : Par f S₁ a := fun v hv => ha v fun e => hv (h1 e)
    obtain ⟨Y, hY⟩ := (hE ℚ K trivial trivial N S₁ S₂ h2 h3).1 f a ha'
    refine ⟨Y, S₂.eventually_cofinite_notMem.mono fun w hw a' h' => ?_⟩
    rw [sU ℚ f _ _ _ h' (ha' _ fun e => hw ((hO w).2 e))]
    exact hY w hw
  exact ⟨fun K _ _ => (evI h0 hT ℚ K (hw K) (hi K)).1, fun k _ _ h K _ _ => (evI h0 hT ℚ K (hw K) (hi K)).2 ((fl ℚ k).2 (hl k) h)⟩

end GeneralLinearForms.Proofs₂.TemperedEverywhere_ends
