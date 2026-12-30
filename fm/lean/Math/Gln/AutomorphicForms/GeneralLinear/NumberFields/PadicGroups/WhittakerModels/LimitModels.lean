import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.FittingRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.BoundedParameterLimits
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.SpaceDeterminesParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.LimitSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.LimitFunctionalEquation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {n m : ℕ} {ι : Type}

namespace Lim
variable {κ : Type} {U : Ultrafilter ι} {V : Ultrafilter κ} {f : κ → ι} {S : ∀ n, Set (Model t L n)} {M : ι → Model t L n} {M₀ : Model t L n}

theorem limits_comp (hf : Tendsto f V U) (A : ι → Space L n) : limits U A ⊆ limits V fun k => A (f k) := fun _ ⟨e, x, a, b⟩ => ⟨e, x ∘ f, fun k => a (f k), b.comp hf⟩
theorem isLimit_comp (hf : Tendsto f V U) (h : IsLimit U M M₀) : IsLimit V (M ∘ f) M₀ := ⟨h.1.trans (limits_comp hf _), h.2.1.comp hf, hf.eventually h.2.2⟩
theorem derived_pair {M' : Model t L m} (h : M₀ ∈ derived S n) (h' : M' ∈ derived S m) :
    ∃ (ι : Type) (U : Ultrafilter ι) (N : ι → Model t L n) (N' : ι → Model t L m), (∀ i, N i ∈ S n ∧ N' i ∈ S m) ∧ IsLimit U N M₀ ∧ IsLimit U N' M' :=
  have ⟨ι, U, N, a, b⟩ := h; have ⟨κ, V, N', a', b'⟩ := h'
  ⟨ι × κ, .of (U ×ˢ V), N ∘ Prod.fst, N' ∘ Prod.snd, fun i => ⟨a i.1, a' i.2⟩, isLimit_comp (tendsto_fst.mono_left (Ultrafilter.of_le _)) b,
    isLimit_comp (tendsto_snd.mono_left (Ultrafilter.of_le _)) b'⟩
theorem le_derived : S ≤ derived S := fun _ N h => ⟨Unit, pure (), fun _ => N, fun _ => h,
  fun w hw => (exists_level hw).imp fun _ e => ⟨fun _ => w, fun _ => ⟨hw, e⟩, tendsto_const_nhds⟩, tendsto_const_nhds, .of_forall fun _ _ _ => rfl⟩
theorem limits_map {T : (GLv v n → ℂ) → GLv v n → ℂ} (c : Continuous T) (l : ∀ e w, IsCongruenceRightInvariant v e w → IsCongruenceRightInvariant v e (T w)) {A B : ι → Space L n} (h : ∀ i, Set.MapsTo T (A i).W (B i).W) :
    Set.MapsTo T (limits U A) (limits U B) := fun w ⟨e, x, a, b⟩ => ⟨e, T ∘ x, fun i => ⟨h i (a i).1, l _ _ (a i).2⟩, (c.tendsto w).comp b⟩
theorem coherent_derived (hS : Coherent S) : Coherent (derived S) := fun n m le A hA B hB => by
  obtain ⟨ι, U, N, N', a, b, b'⟩ := derived_pair hA hB
  choose β w c r e using fun i => hS n m le _ (a i).1 _ (a i).2
  obtain ⟨d, z, z', w', c', e', lz, -, k⟩ := s_limitEquation L n m le ι U _ _ β w c _ _ e b.1 b'.1
  refine ⟨_, w', c', roots_limit (fun i => (N i).char.mul (N' i).char.star) (A.char.mul B.char.star) (b.2.1.mul b'.2.1.star) lz ?_ (k.mono fun i h => ⟨h.2.1 ▸ r i, h.2.2⟩), e'⟩
  filter_upwards [b.2.2, b'.2.2] with i h h' g hg
  simp [h hg, h' hg]

variable (hp : PlaceOf t v) (hS : Coherent S)
include hp hS
theorem exists_limit (hM : ∀ i, M i ∈ S n) (ne : ∃ w ∈ limits U fun i => (M i).toSpace, w ≠ 0) : ∃ M', IsLimit U M M' ∧ ↑M'.W = limits U fun i => (M i).toSpace := by
  obtain ⟨A, hA⟩ := s_limitSpace L n ι U _ (fun i => regular hS (hM i)) ne
  choose β w c r e using fun i j => hS n n le_rfl _ (hM i) _ (hM j)
  let V : Ultrafilter (ι × ι) := U.bind fun i => U.map (i, ·)
  let f (a : Bool) (x : ι × ι) := cond a x.2 x.1
  have hf a : Tendsto (f a) V U := by
    cases a
    exacts [tendsto_fst.mono_left curry_le_prod, tendsto_snd.mono_left curry_le_prod]
  have k a b : ∃ β' w' c', A.Equation A le_rfl β' w' c' ∧ ∀ᶠ x in V, (β (f a x) (f b x)).map (‖·‖) = β'.map (‖·‖) := by
    obtain ⟨d, z, z', w', c', e', -, -, k⟩ := s_limitEquation L n n le_rfl _ V _ _ _ _ _ A A (fun x => e (f a x) (f b x)) (hA ▸ limits_comp (hf a) _) (hA ▸ limits_comp (hf b) _)
    exact ⟨_, w', c', e', k.mono fun x h => by simp [h.2.1, List.map_ofFn, Function.comp_def, h.2.2]⟩
  obtain ⟨β₀, w₀, c₀, e₀, -⟩ := k true true
  have k' : ∀ᶠ x in V, ∀ a b, (β (f a x) (f b x)).map (‖·‖) = β₀.map (‖·‖) := eventually_all.2 fun a => eventually_all.2 fun b => by
    obtain ⟨_, _, _, e', h⟩ := k a b
    cases (s_same L hp).1 n n le_rfl A A _ _ _ _ _ _ e' e₀
    exact h
  have z : ∀ᶠ x : ι × ι in V, (degreeZero t).EqOn (M x.2).φ (M x.1).φ := k'.mono fun x h => eqOn_of_moduli hp (φ := fun a => (M (f a x)).φ) (fun _ => (M _).char) fun a b => ⟨_, r _ _, h a b⟩
  obtain ⟨i, hi⟩ := (eventually_curry_iff.1 z).exists
  obtain ⟨χ, a, b⟩ := exists_char (fun i => (M i).char) (M i).char degreeZero_mem hi
  exact ⟨⟨A, χ, a⟩, ⟨hA.le, b⟩, hA⟩
theorem limit_eq (hM : ∀ i, M i ∈ S n) (h : IsLimit U M M₀) : ↑M₀.W = limits U fun i => (M i).toSpace := by
  obtain ⟨w, a, b⟩ := M₀.W.exists_mem_ne_zero_of_ne_bot M₀.ne
  obtain ⟨M', c, d⟩ := exists_limit hp hS hM ⟨w, h.1 a, b⟩
  rw [space_eq_of_le (regular (coherent_derived hS) ⟨ι, U, M, hM, c⟩) (h.1.trans d.ge), d]
theorem symmetry {T T' : (GLv v n → ℂ) → GLv v n → ℂ} {P : (CompletionLanglandsSubgroup t → ℂ) → CompletionLanglandsSubgroup t → ℂ} (c : Continuous T) (c' : Continuous T') (cP : Continuous P) (l : ∀ e w, IsCongruenceRightInvariant v e w → IsCongruenceRightInvariant v e (T w))
    (l' : ∀ e w, IsCongruenceRightInvariant v e w → IsCongruenceRightInvariant v e (T' w)) (i : ∀ w, T' (T w) = w) (i' : ∀ w, T (T' w) = w) (z : T' 0 = 0) (h : ∀ N ∈ S n, ∃ N' ∈ S n, N'.φ = P N.φ ∧ ↑N'.W = T '' (N.W : Set (GLv v n → ℂ)))
    (h₀ : M₀ ∈ derived S n) : ∃ N' ∈ derived S n, N'.φ = P M₀.φ ∧ ↑N'.W = T '' (M₀.W : Set (GLv v n → ℂ)) := by
  obtain ⟨ι, U, M, hM, h₀⟩ := h₀
  choose N hN a b using fun i => h _ (hM i)
  have m := limits_map (U := U) c l (A := fun i => (M i).toSpace) (B := fun i => (N i).toSpace) fun i => b i ▸ Set.mapsTo_image _ _
  have m' := limits_map (U := U) c' l' (A := fun i => (N i).toSpace) (B := fun i => (M i).toSpace) fun j => b j ▸ by rintro _ ⟨w, hw, rfl⟩; rwa [i]
  obtain ⟨w, d, e⟩ := M₀.W.exists_mem_ne_zero_of_ne_bot M₀.ne
  obtain ⟨N₀, k, k'⟩ := exists_limit hp hS hN ⟨T w, m (h₀.1 d), fun x => e (by rw [← i w, x, z])⟩
  refine ⟨N₀, ⟨ι, U, N, hN, k⟩, tendsto_nhds_unique k.2.1 (by simp only [a]; exact (cP.tendsto _).comp h₀.2.1), ?_⟩
  rw [k', limit_eq hp hS hM h₀]
  exact Set.Subset.antisymm (fun x hx => ⟨_, m' hx, i' x⟩) m.image_subset
theorem symmetric_derived (h : Symmetric S) : Symmetric (derived S) := fun n M₀ h₀ => by
  have cb : Continuous (bar : (GLv v n → ℂ) → _) := by unfold bar; fun_prop
  have lb e (w : GLv v n → ℂ) (a : IsCongruenceRightInvariant v e w) : IsCongruenceRightInvariant v e (bar w) := fun k b c g => by rw [bar, ← mul_assoc, a k b c]; rfl
  have ct s : Continuous (Pairs.twist (absPow s) : (GLv v n → ℂ) → _) := by unfold Pairs.twist; fun_prop
  have lt s e (w : GLv v n → ℂ) (a : IsCongruenceRightInvariant v e w) : IsCongruenceRightInvariant v e (Pairs.twist (absPow s) w) := fun k b c g => by simp [Pairs.twist, absPow, a k b c, (Pairs.mem_integralGL_iff_norm_det_eq_one.1 b).2]
  have it s (w : GLv v n → ℂ) : Pairs.twist (absPow (-s)) (Pairs.twist (absPow s) w) = w := funext fun g => by simp [Pairs.twist, absPow, mul_assoc, ← Complex.exp_add]
  exact ⟨symmetry hp hS cb cb continuous_star lb lb bar_bar bar_bar (funext fun _ => map_zero _) (fun N a => (h n N a).1) h₀, fun y =>
    symmetry hp hS (ct _) (ct _) (continuous_const_mul _) (lt _) (lt _) (it _) (by simpa using it (-(y * I))) (funext fun _ => zero_mul _) (fun N a => (h n N a).2 y) h₀⟩
end Lim

theorem s_limit {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} (L : Pairs.Place v) (hp : PlaceOf t v) : St_limit t L := fun _ hS =>
  ⟨Lim.le_derived, Lim.coherent_derived hS, Lim.symmetric_derived hp hS, fun _ _ _ _ => Lim.exists_limit hp hS⟩

end GeneralLinearForms.LocalBijection
