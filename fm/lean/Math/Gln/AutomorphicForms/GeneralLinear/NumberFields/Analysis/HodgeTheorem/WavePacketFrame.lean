import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.WavePacketsInChart

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext Topology
open Complex (I)
open scoped ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Frame
open VolumeStokes
variable {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {M : Kahler n X}

theorem mono_mem {r} {w : X → Fin r → Cov n} (h : ∀ i, (fun x => ι (w x i)) ∈ M.Ω) : (fun x => mono (w x)) ∈ M.Ω := by
  have := M.Ω.list_prod_mem (L := List.ofFn fun i x => ι (w x i)) (by simpa using h)
  convert this using 1
  ext x
  simp [mono, Pi.list_prod_apply, Function.comp_def]

theorem exists_tight (S : ExteriorInnerProductProperties n) : ∃ (κ : Type) (_ : Fintype κ) (e : κ → M.Ω), ∀ x b b', ∑ l, ip b ((e l).1 x) * ip ((e l).1 x) b' = ip b b' := by
  obtain ⟨N, w, tight, hw⟩ := M.frame
  have (l : Σ r : Fin (2 * n + 1), Fin r → Fin N) : ∃ e : M.Ω, ∀ x, e.1 x = (((√(l.1.1.factorial))⁻¹ : ℝ) : ℂ) • mono (w x ∘ l.2) :=
    ⟨⟨_, M.Ω.smul_mem (mono_mem (w := fun x => w x ∘ l.2) fun i => hw (l.2 i)) _⟩, fun _ => rfl⟩
  choose e he using this
  refine ⟨_, inferInstance, e, fun x b b' => ?_⟩
  rw [S.tight _ (tight x) b b', Fintype.sum_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (((√(r.1.factorial))⁻¹ : ℝ) : ℂ) ^ 2 = (r.1.factorial : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by positivity)]; simp
  rw [he, formInner_smul_right, formInner_smul_left, Complex.conj_ofReal, ← this]; ring

end Frame
open VolumeStokes _root_.GeneralLinearForms.KahlerHodge.Frame

theorem s_frame : St_frame := fun n X _ _ _ _ _ M S _ L O μ Q V P => by
  have := V.finite
  let a (o : X) (j) : ℝ := (realCoordinateEquiv₂ n).symm ((M.chart o).y o) j - 1 / 2
  obtain ⟨s, χ, hχ, one⟩ := L.unity (fun o => (M.chart o).y.source ∩ {x | (realCoordinateEquiv₂ n).symm ((M.chart o).y x) ∈ cube (a o)}) fun o => by
    refine inter_mem ((M.chart o).y.open_source.mem_nhds (M.mem o)) ?_
    refine ((realCoordinateEquiv₂ n).symm.continuous.continuousAt.comp ((M.chart o).y.continuousAt (M.mem o))).eventually (p := (· ∈ cube (a o))) ?_
    refine eventually_all.2 fun j => ((continuous_apply j).tendsto _).eventually (p := (· ∈ Ioc (a o j) (a o j + 1))) (Ioc_mem_nhds ?_ ?_) <;>
      simp only [a, Function.comp] <;> linarith
  obtain ⟨κ, _, e, he⟩ := exists_tight (M := M) S
  choose W h1 h2 h3 using fun k : s × κ =>
    piece L O V P (hχ k.1 k.1.2).1 ((hχ k.1 k.1.2).2.trans inter_subset_left) (fun x hx => ((hχ k.1 k.1.2).2 hx).2) (e k.2)
  have ci (b b' : M.Ω) : Continuous fun x => ip (b.1 x) (b'.1 x) := L.cont (O.innerProductMem b b')
  refine ⟨(s × κ) × (RealCoordinateIndex n → ℤ), fun i => W i.1 i.2, fun i => size i.2, fun i => one_le_size _, ?_, fun b b' => ?_, fun c hc => ?_, fun r => ?_⟩
  · obtain ⟨r, h⟩ := summable_size (n := n)
    exact ⟨r, (hasSum_fin (f := fun i : (s × κ) × (RealCoordinateIndex n → ℤ) => (size i.2 ^ r)⁻¹) fun _ => h.hasSum).summable⟩
  · convert hasSum_fin (f := fun i => M.inn μ b (W i.1 i.2) * M.inn μ (W i.1 i.2) b') fun k => h1 k b b' using 1
    rw [← integral_finsetSum _ fun k _ => (((L.cont (hχ k.1 k.1.2).1).fun_pow 2).fun_mul ((ci _ _).fun_mul (ci _ _))).integrable_of_hasCompactSupport (.of_compactSpace _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, he, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort s fun o => (χ o x : ℂ) ^ 2, show ∑ o ∈ s, (χ o x : ℂ) ^ 2 = 1 by exact_mod_cast one x, one_mul]
  · choose u hu using fun k => h2 k (fun m => c (k, m)) fun r => (hc r).imp fun C h m => h (k, m)
    refine ⟨∑ k, u k, fun b => ?_⟩
    convert hasSum_fin (f := fun i => M.inn μ b (W i.1 i.2) * c i) fun k => hu k b using 1
    unfold Kahler.inn
    rw [← integral_finsetSum _ fun k _ => (ci _ _).integrable_of_hasCompactSupport (.of_compactSpace _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact map_sum (ipL _) _ _
  · choose C hC using fun k => h3 k r
    obtain ⟨D, hD⟩ := (finite_range C).bddAbove
    refine ⟨D, fun i => ?_⟩
    obtain ⟨b, b', p, q, t⟩ := hC i.1 i.2
    exact ⟨b, b', p.trans (hD ⟨_, rfl⟩), q.trans (hD ⟨_, rfl⟩), t⟩

end GeneralLinearForms.KahlerHodge
