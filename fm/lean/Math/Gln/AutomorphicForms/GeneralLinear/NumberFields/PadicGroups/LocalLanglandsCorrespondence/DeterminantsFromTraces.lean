import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Bijection
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)
open GeneralLinearForms.Cuspidal (Eff)
open GeneralLinearForms.Deligne (Weil IsArtinMap)

namespace BijectionDeterminantsTwists
def IsDet (s : ℕ → ℂ) (d : ℂ) : Prop := ∃ β : Multiset ℂ, (∀ j, (β.map (· ^ j)).sum = s j) ∧ β.prod = d
section
variable {s s' : ℕ → ℂ} {d d' : ℂ} {n : ℕ}
theorem isDet_matrix (A : Matrix (Fin n) (Fin n) ℂ) (h : ∀ j, (A ^ j).trace = s j) : IsDet s A.det :=
  ⟨_, fun j => by rw [← h, GaussianFoundations.Motives.Induction.trace_pow], (det_eq_prod_roots_charpoly A).symm⟩
theorem IsDet.unique : IsDet s d → IsDet s d' → d = d' := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => by rw [← b, ← b', Rules.ps_inj fun j => (a j).trans (a' j).symm]
theorem IsDet.add : IsDet s d → IsDet s' d' → IsDet (s + s') (d * d') := fun ⟨β, a, b⟩ ⟨β', a', b'⟩ => ⟨β + β', by simp [a, a'], by simp [b, b']⟩
theorem IsDet.mul (c : ℂ) (h : s 0 = n) : IsDet s d → IsDet (fun j => c ^ j * s j) (c ^ n * d) := fun ⟨β, a, b⟩ =>
  ⟨β.map (c * ·), by simp [mul_pow, Multiset.sum_map_mul_left, a], by
    rw [Multiset.prod_map_mul, ← b, ← show β.card = n by simpa [h] using a 0]; simp⟩
theorem isDet_limit {ι : Type} (U : Ultrafilter ι) (A : ι → unitaryGroup (Fin n) ℂ) (h : ∀ j, Tendsto (fun i => ((A i).val ^ j).trace) U (𝓝 (s j))) :
    ∃ d, IsDet s d ∧ Tendsto (fun i => (A i).val.det) U (𝓝 d) := by
  obtain ⟨B : Matrix (Fin n) (Fin n) ℂ, -, a⟩ := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' (U.map fun i => (A i).val)
    (Ultrafilter.mem_map.2 (univ_mem' fun i j _ k _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary (A i).2 j k)))
  exact ⟨_, isDet_matrix B fun j => tendsto_nhds_unique (((continuous_pow j).matrix_trace.tendsto B).comp a) (h j), (continuous_id.matrix_det.tendsto B).comp a⟩
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {φ : CompletionLanglandsSubgroup t → ℂ} {S : Set ℝ}
omit [NumberField K] in
theorem slopes_induction {P : (CompletionLanglandsSubgroup t → ℂ) → Prop} (h : Slopes φ S) (zero : P 0) (single : ∀ x ∈ S, ∀ θ, Eff θ → P (nu x * θ)) (add : ∀ φ ψ, P φ → P ψ → P (φ + ψ)) : P φ :=
  have ⟨_, a, b, c⟩ := h; c ▸ Finset.sum_induction _ P add zero fun x e => single x (a e) _ (b x)
omit [NumberField K] in
theorem slopes_mul {ξ : CompletionLanglandsSubgroup t → ℂ} (a : Automorphic.IsChar 1 ξ) (h : Slopes φ S) : Slopes (ξ * φ) S := slopes_induction (P := fun φ => Slopes (ξ * φ) S) h
  (by simpa using ParameterSlopeDecomposition.slopes_zero) (fun x b θ ⟨_, c⟩ => mul_left_comm _ ξ θ ▸ ParameterSlopeDecomposition.slopes_single b ⟨_, a.mul c⟩) fun _ _ b c => mul_add ξ _ _ ▸ ParameterSlopeDecomposition.slopes_add b c
theorem quasi (χ : (kv v)ˣ →ₜ* ℂ) : ∃ (ξ : (kv v)ˣ →ₜ* Circle) (x : ℝ), ⇑χ = (fun z => (ξ z : ℂ)) * absPow x := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  let η : (kv v)ˣ →* ℂ := χ.toMonoidHom * absHom (-order v (χ ϖ))
  have c : Continuous η := χ.continuous.mul (continuous_absHom _)
  obtain ⟨C, b⟩ := (Pairs.isCompact_integralGL₇ (v := v) (n := 1)).exists_bound_of_continuousOn (c.comp GeneralLinearGroup.continuous_det).continuousOn
  have le : ∀ κ ∈ KO v 1, ‖η κ.det‖ ≤ 1 := fun κ a => not_lt.1 fun d => (pow_unbounded_of_one_lt C d).elim fun j e => e.not_ge (by simpa using b _ (pow_mem a j))
  have eq : ∀ κ ∈ KO v 1, ‖η κ.det‖ = 1 := fun κ a => (le κ a).antisymm ((inv_le_one₀ (norm_pos_iff.2 (char_ne_zero η _))).1 (by simpa using le _ (inv_mem a)))
  have un : ‖η ϖ‖ = 1 := by
    rw [norm_eq_order (v := v) (char_ne_zero η ϖ), show η ϖ = χ ϖ * absPow _ ϖ from rfl, order_mul (c := χ ϖ) (char_ne_zero χ.toMonoidHom ϖ) (absPow_ne_zero _ _), order_absPow hϖ]
    simp
  have all z : η z ∈ Submonoid.unitSphere ℂ := by
    obtain ⟨l, -, κ, a, κ', a', e⟩ := cartan hϖ (blockScalarDiagonal 1 z : GLv v 1)
    rw [← pow_one z, ← det_partialScalar le_rfl, e]
    simp [Submonoid.unitSphere, eq _ a, eq _ a', det_diagPow, un]
  exact ⟨⟨η.codRestrict _ all, c.subtype_mk _⟩, order v (χ ϖ), funext fun z => show _ = χ z * absPow _ z * absPow _ z by rw [absPow_neg, inv_mul_cancel_right₀ (absPow_ne_zero _ _)]⟩
theorem absPow_artin [Footing] {a : Weil t →ₜ* (kv v)ˣ} (ha : IsArtinMap t v a) (s : ℂ) (g : CompletionLanglandsSubgroup t) : absPow s (a (toWeil g)) = nu s g := by
  rw [absPow, (((Deligne.endClassOf.2 K).1 p t v ha.1).2 a ha).2.1, Real.log_zpow, nu]
  congr 1; push_cast; simp only [toWeil]; ring

variable [AdeleTopologyProperties K] {L : Place v}
variable (L) in
theorem induction {P : ∀ n, Irr v n → Prop} (tempered : ∀ n (π : Irr v n), π.Tempered → P n π) (twist : ∀ n (π π' : Irr v n) (x : ℝ), π.Twist π' (absPow x) → P n π → P n π')
    (datum : ∀ n m m' (h : m + m' = n) (π : Irr v n) x τ τ', π.HasDatum L h x τ τ' → P m τ → P m' τ' → P n π) (n) (π : Irr v n) : P n π := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨x, a | ⟨m, m', h, τ, τ', a⟩⟩ := (s_langlands L).datum n π
  · obtain ⟨σ, b⟩ := π.exists_twist (-x)
    exact twist n σ π x (by simpa using b.absPow_neg) (tempered n σ (((s_decay L).tempered n σ).2 (by simpa using ParameterBijection.pure_twist b a)))
  · exact datum n m m' h π x τ τ' a (ih m (h ▸ Nat.lt_add_of_pos_right τ'.pos) τ) (ih m' (h ▸ Nat.lt_add_of_pos_left τ.pos) τ')
theorem datum {R : Family} {par : Map v t} (hpar : Built L R par) {n m m'} {h : m + m' = n} {π : Irr v n} {x τ τ'} (a : π.HasDatum L h x τ τ') :
    Slopes (par τ) {x} ∧ Slopes (par τ') (Set.Ioi x) ∧ par π = par τ + par τ' :=
  have b := (hpar.slopes m τ x).1.1 a.1; have c := (hpar.slopes m' τ' x).2.1 a.2.1; ⟨b, c, (hpar.bijection.langlands h π τ τ' x b c).1 a.2.2⟩
end BijectionDeterminantsTwists
end GeneralLinearForms.LocalBijection
