import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace DataLc
variable {n : ℕ} {π : Irr v n} {l : List (Piece v)} {whole : Prop}
omit [AdeleTopologyProperties K] in
theorem tempered (h : π.LanglandsData whole l) : ∀ d ∈ l, d.τ.Tempered := by
  induction h with
  | one π τ x c => simpa using c
  | cons _ _ _ _ _ _ _ _ _ _ _ i j => simpa using ⟨by simpa using i, j⟩
theorem slopes_iff (H : Ctx L R a ε par) (h : ∀ d ∈ l, d.τ.Tempered) (S) : Slopes (l.map fun d => nu d.x * par d.τ).sum S ↔ ∀ d ∈ l, d.x ∈ S := by
  induction l generalizing S with
  | nil => simpa using ParameterSlopeDecomposition.slopes_zero
  | cons d l i =>
    rw [List.forall_mem_cons] at h
    have c := H.built.byLimits.eff h.1
    have u := (i h.2 Set.univ).2 fun _ _ => trivial
    have s : Slopes _ {d.x} := ParameterSlopeDecomposition.slopes_single rfl c
    rw [List.forall_mem_cons, ← i h.2, List.map_cons, List.sum_cons]
    refine ⟨fun k => ⟨?_, SeparatedSlopesInduction.slopes_summand (s_slopes H.set.place) s u k⟩, fun k => ParameterSlopeDecomposition.slopes_add (ParameterSlopeDecomposition.slopes_single k.1 c) k.2⟩
    obtain ⟨_, rfl, j⟩ := ParameterBijection.slopes_meet (s_slopes H.set.place) s u k fun e => H.built.byLimits.ne_zero h.1 (by rw [← BoundedParameterInverseRoots.nu_neg_mul d.x (par _), e, mul_zero])
    exact j
theorem par_eq (H : Ctx L R a ε par) (h : π.LanglandsData whole l) : par π = (l.map fun d => nu d.x * par d.τ).sum := by
  induction h with
  | one π τ x _ c => simpa using H.built.bijection.twist _ _ _ c
  | cons h π σ π' d l b b' c e _ i j =>
    rw [(H.built.bijection.langlands h π σ π' d.x (i ▸ (slopes_iff H (tempered b) _).2 (by simp)) (j ▸ (slopes_iff H (tempered b') _).2 c)).1 e, i, j]
    simp
theorem pure {x} (h : π.Pure L x) : ∃ τ, π.LanglandsData whole [⟨n, τ, x⟩] :=
  (π.exists_twist (-x)).imp fun σ b => .one π σ x (((s_decay L).tempered n σ).2 (by simpa using ParameterBijection.pure_twist b h)) (by simpa using b.absPow_neg)
end DataLc

open DataLc in
theorem c_data (H : Ctx L R a ε par) : GivesData par := fun n π => by
  refine ⟨?_, fun _ _ => par_eq H⟩
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨x, c | ⟨m, m', h, τ, τ', c⟩⟩ := (s_langlands L).datum n π
  · exact (pure c).elim fun _ d => ⟨_, d⟩
  · obtain ⟨σ, d⟩ := pure (whole := False) c.1
    obtain ⟨l, e⟩ := ih m' (h ▸ Nat.lt_add_of_pos_left τ.pos) τ'
    exact ⟨_, .cons h π τ τ' _ l d e ((slopes_iff H (tempered e) _).1 (par_eq H e ▸ (BijectionDeterminantsTwists.datum H.built c).2.1)) c.2.2 False.elim⟩

end GeneralLinearForms.LocalBijection
