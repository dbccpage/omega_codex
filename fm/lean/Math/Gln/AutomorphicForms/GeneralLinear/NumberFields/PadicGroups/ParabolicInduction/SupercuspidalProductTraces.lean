import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.EntireFamilies
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace ThetaLc
open BoundedParameterInverseRoots
variable {n : ℕ} {X X' : Adm v n} {S S' : Multiset (Σ d, Irr v d)}
theorem unitary [Footing] (H : Ctx L R a ε par) (h : X.Product S) (u : ∀ ρ ∈ S, ρ.2.Tempered) : ∃ π : Irr v n, π.toAdm = X ∧ π.Tempered ∧ par π = (S.map fun ρ => par ρ.2).sum := by
  induction h with
  | leaf ρ => exact ⟨ρ, rfl, u _ (Multiset.mem_singleton_self _), by simp⟩
  | node h J J₁ J₂ ℓ S₁ S₂ A _ _ i j =>
    obtain ⟨τ, rfl, b, c⟩ := i fun ρ r => u ρ (Multiset.mem_add.2 (.inl r))
    obtain ⟨τ', rfl, b', c'⟩ := j fun ρ r => u ρ (Multiset.mem_add.2 (.inr r))
    obtain ⟨⟨π, e⟩, k⟩ := (s_tempered H.set).2 _ _ _ h τ τ' b b'
    obtain ⟨w, ℓ', A'⟩ := k π e
    obtain ⟨D, d⟩ := unique ((Adm.induced_iff ..).2 A') A
    have := D.symm.nontrivial
    let σ := J.toIrr π.pos (isIrreducible_of_surjective π.irr D.toLinearMap (fun g x => (d g trivial x).symm) D.surjective)
    have o : π.Iso σ := Irr.iso_iff.2 ⟨D, fun g x => (d g trivial x).symm⟩
    exact ⟨σ, rfl, H.set.tempered_iso w o, by
      rw [← (H.built.bijection.injective ..).2 o, (H.built.bijection.sum h π τ τ' b b').1 e, c, c', Multiset.map_add, Multiset.sum_add]⟩
theorem family (H : Ctx L R a ε par) (J : St_induce v) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} (ρ : ι → Σ d, Irr v d) {f : ι → E → ℂ} (hf : ∀ i, Differentiable ℂ (f i))
    (h : X.Product S) (T : Multiset ι) (e : T.map ρ = S) :
    ∃ P, Deforms X P {s | ∀ i, f i s = 0} ∧ ∀ s, ∃ S', (P s).Product S' ∧ (S'.map fun σ => par σ.2) = T.map fun i => nu (f i s) * par (ρ i).2 := by
  induction h generalizing T with
  | leaf σ c =>
    obtain ⟨i, rfl, o⟩ := Multiset.map_eq_singleton.1 e
    choose P hP using fun s => σ.exists_twist (f i s)
    exact ⟨_, (deforms_twist (hf i) hP).mono fun s z => z i, fun s => ⟨_, .leaf _ (ParameterBijection.supercuspidal_twist L (hP s) c), by
      simp only [Multiset.map_singleton, H.built.bijection.twist _ _ _ (hP s)]; rw [o]⟩⟩
  | node h Y J₁ J₂ ℓ S₁ S₂ A _ _ i j =>
    obtain ⟨T₁, T₂, b, b', rfl⟩ := Multiset.rel_add_right.1 (Multiset.rel_map_left.1 (Multiset.rel_eq.2 e))
    obtain ⟨Q, c, d⟩ := i T₁ (Multiset.rel_eq.1 (Multiset.rel_map_left.2 b))
    obtain ⟨Q', c', d'⟩ := j T₂ (Multiset.rel_eq.1 (Multiset.rel_map_left.2 b'))
    choose P ℓ' A' using fun s => J.ex _ _ _ h (Q s) (Q' s)
    refine ⟨P, (c.induced c' A A').mono fun s z => ⟨z, z⟩, fun s => ?_⟩
    obtain ⟨U, u, w⟩ := d s
    obtain ⟨U', u', w'⟩ := d' s
    exact ⟨_, .node h _ _ _ _ U U' (A' s) u u', by rw [Multiset.map_add, Multiset.map_add, w, w']⟩
omit [AdeleTopologyProperties K] in
theorem exists_graded {ι : Type*} (x : ι → ℝ) (φ : ι → CompletionLanglandsSubgroup t → ℂ) (T : Multiset ι) (h : ∀ i ∈ T, Eff (φ i)) :
    ∃ θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ), (∀ y, Eff (θ y)) ∧ ∀ z : ℂ, (θ.sum fun y f => nu (y * z) * f) = (T.map fun i => nu (x i * z) * φ i).sum := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨0, fun _ => Cuspidal.eff_zero, by simp⟩
  | cons i T k =>
    obtain ⟨θ, b, c⟩ := k fun j r => h j (Multiset.mem_cons_of_mem r)
    refine ⟨.single (x i) (φ i) + θ, fun y => .add ?_ (b y), fun z => ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      exacts [h i (Multiset.mem_cons_self ..), Cuspidal.eff_zero]
    · rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), c, Finsupp.sum_single_index (by simp), Multiset.map_cons, Multiset.sum_cons]
variable {e : Level v} {ν : GLv v n →₀ ℂ}
theorem line [Footing] (H : Ctx L R a ε par) (J : St_induce v) (k : Adm.Keeps e ν) (h : X.Product S) : ∃ (θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) (F : ℂ → ℂ), Graded (S.map fun ρ => par ρ.2).sum θ ∧ Differentiable ℂ F ∧
    F 1 = X.trace k ∧ ∀ y : ℝ, ∃ π : Irr v n, par π = (θ.sum fun x f => nu (x * (y * I)) * f) ∧ F (y * I) = π.trace k := by
  have c := ((J.product S n).1 ⟨X, h⟩).2.1
  choose! x hx using fun ρ r => ((H.built.bijection.supercuspidal _).1 (c ρ r)).2
  obtain ⟨θ, b, d⟩ := exists_graded (fun ρ => -x ρ) (fun ρ => nu (x ρ) * par ρ.2) S fun ρ r => (hx ρ r).1
  obtain ⟨P, i, j⟩ := family H J id (f := fun ρ (z : ℂ) => (-x ρ : ℝ) * z + x ρ) (by fun_prop) h S S.map_id
  simp only [nu_add, mul_assoc, id] at j
  refine ⟨θ, _, ⟨b, by simpa [nu_neg_mul] using (d 1).symm⟩, (i.trace k).1, (i.trace k).2 1 (by simp), fun y => ?_⟩
  obtain ⟨U, u, w⟩ := j (y * I)
  obtain ⟨π, o, -, r⟩ := unitary H u fun σ s => by
    obtain ⟨ρ, r, q⟩ := Multiset.mem_map.1 (Multiset.mem_of_le w.le (Multiset.mem_map_of_mem _ s))
    rw [H.built.bijection.tempered, ← q, ← mul_assoc _ _ I, ← ofReal_mul]
    exact eff_twist _ (hx ρ r).1
  exact ⟨π, by rw [r, w, d], by rw [o]⟩
theorem trace_eq [Footing] (H : Ctx L R a ε par) (J : St_induce v) (k : Adm.Keeps e ν) (h : X.Product S) (h' : X'.Product S') (c : (S.map fun ρ => par ρ.2).sum = (S'.map fun ρ => par ρ.2).sum) :
    X.trace k = X'.trace k := by
  obtain ⟨θ, F, g, d, i, j⟩ := line H J k h
  obtain ⟨θ', F', g', d', i', j'⟩ := line H J k h'
  obtain rfl : θ = θ' := (s_slopes H.set.place).2 g.1 g'.1 (g.2.symm.trans (c.trans g'.2))
  have l : Tendsto (fun y : ℝ => y * I) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℝ => y * I).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y => by simp⟩
  rw [← i, ← i', (analyticOnNhd_univ_iff_differentiable.2 d).eq_of_frequently_eq (analyticOnNhd_univ_iff_differentiable.2 d') (l.frequently (.of_forall fun y => ?_))]
  obtain ⟨π, b, u⟩ := j y
  obtain ⟨π', b', u'⟩ := j' y
  obtain ⟨D, w⟩ := Irr.iso_iff.1 ((H.built.bijection.injective ..).1 (b'.trans b.symm))
  exact u.trans ((Commutes.trace_eq (D := D) (fun g _ x => (w g x).symm) k).trans u'.symm)
end ThetaLc
open ThetaLc

theorem c_theta [Footing] (H : Ctx L R a ε par) (J : St_induce v) : St_theta par := by
  refine ⟨fun _ _ _ => ThetaLc.unitary H, fun n e ν k => ?_⟩
  have c (φ : CompletionLanglandsSubgroup t → ℂ) : ∃ z, ∀ (X : Adm v n) S, X.Product S → (S.map fun ρ => par ρ.2).sum = φ → X.trace k = z := by
    by_cases h : ∃ (X : Adm v n) (S : _), X.Product S ∧ (S.map fun ρ => par ρ.2).sum = φ
    · obtain ⟨X, S, h, rfl⟩ := h
      exact ⟨_, fun _ _ b => trace_eq H J k b h⟩
    · exact ⟨0, fun X S b d => (h ⟨X, S, b, d⟩).elim⟩
  choose Θ hΘ using c
  refine ⟨Θ, fun X S h => hΘ _ X S h rfl, fun ι _ ρ u w => ?_⟩
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨X, h⟩ := (J.product (Finset.univ.val.map ρ) n).2 ⟨by simpa using Finset.univ_nonempty.ne_empty, by simpa using u, by rw [Multiset.map_map]; exact w⟩
  obtain ⟨P, i, j⟩ := family H J ρ (f := fun i (s : ι → ℂ) => s i) (by fun_prop) h _ rfl
  refine (congrArg _ (funext fun s => ?_)).mpr (i.trace k).1
  obtain ⟨U, b, d⟩ := j s
  exact (hΘ _ _ U b (congrArg _ d)).symm

end GeneralLinearForms.LocalBijection
