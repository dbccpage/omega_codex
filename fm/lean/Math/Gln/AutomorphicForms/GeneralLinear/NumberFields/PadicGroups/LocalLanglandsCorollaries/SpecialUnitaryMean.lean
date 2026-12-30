import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricPowerParameters

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar haarOn)
open GaussianFoundations.Lie (S3)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Cuspidal BoundedParameterInverseRoots
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Weil Constants)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace PartsLc
variable {K : Type} [Field K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {f f' φ τ : CompletionLanglandsSubgroup t → ℂ} {σ σ' : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)}
attribute [local instance] QuaternionForms.Spin.isClosed_top

theorem isChar_sym (k : ℕ) : Automorphic.IsChar (k + 1) (sym (t := t) k) := by
  obtain ⟨T, -, e, -⟩ := ClassicalNewforms.Pow.exists_sym k
  let q : S3 →* unitaryGroup (Fin 2) ℂ := (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup).comp S3.equivSU2.toMonoidHom
  have c : Continuous q := (continuous_subtype_val.comp S3.equivSU2.continuous).subtype_mk _
  refine ((isChar_traceCharacter T).comp (q.comp ((MonoidHom.snd _ _).comp (CompletionLanglandsSubgroup t).subtype)) (c.comp (continuous_snd.comp continuous_subtype_val))).of_eq rfl fun g => ?_
  have : (q g.1.2).1.trace = 1 * spinChar 1 g.1.2 := by
    change (GaussianFoundations.Lie.pauli g.1.2.1).trace = _
    apply Complex.ext <;> simp [GaussianFoundations.Lie.pauli, spinChar, two_mul]
  have := (e (q g.1.2) (S3.equivSU2 g.1.2).2.2).trans (by rw [this, ClassicalNewforms.Cheb.spin (one_pow 2), one_pow, one_mul])
  exact this
theorem eff_sym (k : ℕ) : Eff (sym (t := t) k) := ⟨_, isChar_sym k⟩
theorem star_sym (k : ℕ) : star (sym (t := t) k) = sym k := funext fun _ => conj_ofReal _
theorem cont (h : Eff φ) : Continuous φ := h.choose_spec.continuous
theorem cont_par {d} : IsParameter d φ → Continuous φ := fun ⟨_, c, e⟩ => funext e ▸ c.matrix_trace

def avg (f : CompletionLanglandsSubgroup t → ℂ) (g : CompletionLanglandsSubgroup t) : ℂ := ∫ c, f (g * spin c) ∂haarOn ⊤
theorem int (h : Continuous f) (g : CompletionLanglandsSubgroup t) : Integrable (fun c => f (g * spin c)) (haarOn ⊤) := QuaternionForms.integrable_haarOn (h.comp (continuous_const.mul continuous_spin))
theorem avg_zero : avg (0 : CompletionLanglandsSubgroup t → ℂ) = 0 := funext fun _ => by simp [avg]
theorem avg_add (h : Continuous f) (h' : Continuous f') : avg (f + f') = avg f + avg f' := funext fun g => integral_add (int h g) (int h' g)
theorem avg_mul (h : NoMonodromy τ) : avg (τ * f) = τ * avg f := funext fun g => by
  simp only [avg, Pi.mul_apply, fun c => h (g * spin c) g (mul_one _), integral_const_mul]
theorem avg_self (h : NoMonodromy τ) : avg τ = τ := funext fun g => by simp [avg, fun c => h (g * spin c) g (mul_one _)]
theorem avg_sym (j k : ℕ) : avg (sym (t := t) j * sym k) = if j = k then 1 else 0 := funext fun g => by
  refine (QuaternionForms.integral_haarOn_mul_left (Subgroup.mem_top g.1.2) fun c => (spinChar j c * spinChar k c : ℂ)).trans ?_
  simp only [← ofReal_mul, integral_complex_ofReal, QuaternionForms.integral_spinChar_mul]
  split_ifs <;> simp
theorem avg_mean {m : ℂ} (h : Continuous f) : Mean f m → Mean (avg f) m := fun ⟨ι, s, c, g, a, b⟩ => ⟨ι, s, c, g, a, fun x y => by
  simp only [avg, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (int h _).const_mul _]
  simp [mul_assoc (x * _), b]⟩
theorem avg_irred (h : Irred φ) : avg φ = 0 ∨ NoMonodromy φ := by
  obtain ⟨_, ρ, rfl⟩ := h.1.rep
  obtain ⟨P, e⟩ := exists_mean_matrix (haarOn ⊤) (R := fun c => (ρ (spin c)).val) (continuous_subtype_val.comp (ρ.continuous.comp continuous_spin))
  obtain ⟨a, rfl⟩ := ((UnitaryCharacterTheory.irred_schur ρ).1 h).2 P fun g => ext_iff_trace_mul_left.2 fun A => by
    rw [← mul_assoc, ← mul_assoc, trace_mul_cycle, ← e, ← e, ← QuaternionForms.integral_haarOn_mul_left (Subgroup.mem_top g.1.2), ← QuaternionForms.integral_haarOn_mul_right (Subgroup.mem_top g.1.2⁻¹)]
    refine congrArg _ (funext fun c => ?_)
    have : spin (g.1.2 * (c * g.1.2⁻¹)) * g = g * spin c := Subtype.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) (by simp [spin, mul_assoc]))
    rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul, this]
  by_cases z : a = 0
  · exact .inl (funext fun g => by simpa [avg, trc, z] using e (ρ g).val)
  refine .inr fun g g' k => ?_
  have := QuaternionForms.integral_haarOn_mul_left (Subgroup.mem_top (g'.1.2⁻¹ * g.1.2)) fun c => ((ρ g').val * (ρ (spin c)).val).trace
  have u : g' * spin (g'.1.2⁻¹ * g.1.2) = g := Subtype.ext (Prod.ext ((mul_one _).trans k.symm) (by simp [spin]))
  simp only [map_mul spin (g'.1.2⁻¹ * g.1.2), map_mul ρ, Submonoid.coe_mul, ← mul_assoc] at this
  rw [e, e, ← Submonoid.coe_mul, ← map_mul, u] at this
  simpa [z, trc] using this
theorem avg_split (h : Eff φ) : ∃ s : Multiset (CompletionLanglandsSubgroup t → ℂ), (∀ τ ∈ s, Irred τ ∧ NoMonodromy τ) ∧ avg φ = s.sum := by
  obtain ⟨s, i, rfl⟩ := UnitaryCharacterTheory.split h
  clear h
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, avg_zero⟩
  | cons ψ s ih =>
    rw [Multiset.forall_mem_cons] at i
    obtain ⟨r, a, b⟩ := ih i.2
    rw [Multiset.sum_cons, avg_add (cont i.1.1) (cont (eff_sum fun _ m => (i.2 _ m).1)), b]
    rcases avg_irred i.1 with z | z
    · exact ⟨r, a, by rw [z, zero_add]⟩
    · exact ⟨ψ ::ₘ r, Multiset.forall_mem_cons.2 ⟨⟨i.1, z⟩, a⟩, by rw [avg_self z, Multiset.sum_cons]⟩
theorem avg_eff (h : Eff φ) : Eff (avg φ) := have ⟨_, a, b⟩ := avg_split h; b ▸ eff_sum fun _ m => (a _ m).1.1

theorem characterInner_avg_mul_sym (h : Eff φ) (a : Eff τ) (b : NoMonodromy τ) (k : ℕ) : ip (avg (φ * sym k)) τ = ip φ (τ * sym k) := by
  have E := a.mul (eff_sym k)
  have := avg_mean (cont (h.mul E.star)) (UnitaryCharacterTheory.mean_mul_star_ip h E)
  rw [star_mul', star_sym, mul_left_comm, avg_mul (τ := star τ) fun g g' e => congrArg star (b g g' e), mul_comm] at this
  exact UnitaryCharacterTheory.innerProduct_eq_of_mean this
theorem avg_part (b : NoMonodromy τ) (j k : ℕ) : avg (τ * sym j * sym k) = if j = k then τ else 0 := by
  rw [mul_assoc, avg_mul b, avg_sym]; split_ifs <;> simp
theorem irred_mul (a : Irred τ) (b : NoMonodromy τ) (k : ℕ) : Irred (τ * sym k) :=
  UnitaryCharacterTheory.irred_iff.2 ⟨a.1.mul (eff_sym k), by rw [← characterInner_avg_mul_sym (a.1.mul (eff_sym k)) a.1 b, avg_part b, ite_eq_left rfl, UnitaryCharacterTheory.innerProduct_self_of_irred a]⟩
theorem of_irred (h : Irred φ) : ∃ τ k, Irred τ ∧ NoMonodromy τ ∧ φ = τ * sym k := by
  obtain ⟨k, z⟩ : ∃ k, avg (φ * sym k) ≠ 0 := by
    by_contra! z
    have c := (cont h.1).comp continuous_spin
    have := QuaternionForms.Spin.eq_zero_of_orthogonal (continuous_re.comp c) fun k => by
      have := congrArg re (congrFun (z k) 1)
      rw [avg, ← RCLike.re_to_complex, ← integral_re (int (cont (h.1.mul (eff_sym k))) 1)] at this
      simpa [sym, spin, mul_comm] using this
    obtain ⟨d, e⟩ := h.1
    obtain rfl : d = 0 := by simpa [e.map_one] using this
    exact UnitaryCharacterTheory.ne_zero h (eq_zero_of_isChar e)
  obtain ⟨s, a, b⟩ := avg_split (h.1.mul (eff_sym k))
  obtain ⟨τ, m⟩ := Multiset.exists_mem_of_ne_zero (s := s) fun e => z (by rw [b, e, Multiset.sum_zero])
  obtain ⟨i, n⟩ := a τ m
  refine ⟨τ, k, i, n, UnitaryCharacterTheory.eq_of_innerProduct_ne_zero h (irred_mul i n k) ?_⟩
  rw [← characterInner_avg_mul_sym h.1 i.1 n, UnitaryCharacterTheory.innerProduct_comm₃ (avg_eff (h.1.mul (eff_sym k))) i.1, b, UnitaryCharacterTheory.ip_sum_eq_count i fun _ m => (a _ m).1]
  exact Multiset.count_ne_zero.2 m

theorem part_eq (h : Parts φ σ) (k : ℕ) : avg (φ * sym k) = σ k := by
  have (s : Finset ℕ) : avg ((∑ j ∈ s, σ j * sym j) * sym k) = if k ∈ s then σ k else 0 := by
    funext g
    simp only [avg, Finset.sum_mul, Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => int (((cont_par (h.1 j).2.choose_spec).mul (cont (eff_sym j))).mul (cont (eff_sym k))) g, ← Finset.sum_ite_eq', Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => congrFun (avg_part (h.1 j).1 j k) g
  rw [h.2, Finsupp.sum, this]
  split_ifs with m
  exacts [rfl, (Finsupp.notMem_support_iff.1 m).symm]
theorem unique (h : Parts φ σ) (h' : Parts φ σ') : σ = σ' := Finsupp.ext fun k => (part_eq h k).symm.trans (part_eq h' k)
theorem parts_zero : Parts (0 : CompletionLanglandsSubgroup t → ℂ) 0 := ⟨fun _ => ⟨fun _ _ _ => rfl, eff_zero.imp fun _ => ParameterSlopeDecomposition.param_of_isChar⟩, by simp⟩
theorem parts_add (h : Parts f σ) (h' : Parts f' σ') : Parts (f + f') (σ + σ') :=
  ⟨fun k => ⟨fun g g' e => congrArg₂ (· + ·) ((h.1 k).1 g g' e) ((h'.1 k).1 g g' e), _, ParameterSlopeDecomposition.param_add (h.1 k).2.choose_spec (h'.1 k).2.choose_spec⟩,
    by rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), ← h.2, ← h'.2]⟩
theorem parts_single {d} (a : IsParameter d τ) (b : NoMonodromy τ) (k : ℕ) : Parts (τ * sym k) (.single k τ) :=
  ⟨fun j => by rw [Finsupp.single_apply]; split_ifs; exacts [⟨b, d, a⟩, parts_zero.1 0], by simp⟩
theorem noMonodromy_nu (s : ℂ) (b : NoMonodromy τ) : NoMonodromy (nu s * τ) := fun g g' e => by simp only [Pi.mul_apply, nu, e, b g g' e]
theorem induction {M : (CompletionLanglandsSubgroup t → ℂ) → (ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)) → Prop} {S} (h : Slopes φ S) (zero : M 0 0) (add : ∀ f σ f' σ', M f σ → M f' σ' → M (f + f') (σ + σ'))
    (single : ∀ (x : ℝ) k τ, Irred τ → NoMonodromy τ → M (nu x * τ * sym k) (.single k (nu x * τ))) : ∃ σ, Parts φ σ ∧ M φ σ := by
  have A f f' : (∃ σ, Parts f σ ∧ M f σ) → (∃ σ, Parts f' σ ∧ M f' σ) → ∃ σ, Parts (f + f') σ ∧ M (f + f') σ :=
    fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, parts_add a a', add _ _ _ _ b b'⟩
  obtain ⟨a, -, e, rfl⟩ := h
  refine Finset.sum_induction _ (fun f => ∃ σ, Parts f σ ∧ M f σ) A ⟨0, parts_zero, zero⟩ fun x _ => ?_
  obtain ⟨s, i, b⟩ := UnitaryCharacterTheory.split (e x)
  simp only [← b]
  rw [← s.map_id', ← Multiset.sum_map_mul_left]
  refine Multiset.sum_induction (fun f => ∃ σ, Parts f σ ∧ M f σ) _ A ⟨0, parts_zero, zero⟩ (Multiset.forall_mem_map_iff.2 fun ψ m => ?_)
  obtain ⟨τ, k, c, d, rfl⟩ := of_irred (i ψ m)
  rw [← mul_assoc]
  exact ⟨_, parts_single (ParameterSlopeDecomposition.param_twist _ (ParameterSlopeDecomposition.param_of_isChar c.1.choose_spec)) (noMonodromy_nu _ d) k, single x k τ c d⟩

end PartsLc
end GeneralLinearForms.LocalBijection
