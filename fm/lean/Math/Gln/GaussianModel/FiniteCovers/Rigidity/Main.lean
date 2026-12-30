import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.FrobeniusClasses
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.PurityTheorem

namespace FiniteCoverTheory.Stage
open GaussianFoundations GaussianFoundations.Motives Rigid Rigid.Purity Filter
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {S : Stage L Z} {q : Onto Z Z'} {Λ : Local Z'} {R : Rep Z'}

theorem HasClasses.hasRoots (h : S.HasClasses q Λ) (real : R.IsReal) (r : R.IsRational Λ) (i : R.IsIntegral Λ) (b : R.IsBounded Λ) :
    ∃ E, HasRoots S ((hom R real.mem).comp q.hom) E fun p => (R.Θ (Λ.cls p)).charpoly.roots := by
  obtain ⟨F, _, r⟩ := r
  obtain ⟨C, b⟩ := b
  have one (p) : Λ.IsPower p (Λ.cls p) := ⟨1, one_pos, by rw [pow_one]⟩
  let ι : F.comap Complex.ofRealHom →+* F := Complex.ofRealHom.restrict _ _ fun _ => id
  have := Module.Finite.of_injective ι.toRatAlgHom.toLinearMap ι.injective
  refine ⟨F.comap Complex.ofRealHom, ⟨_, fun t => (congrArg R.Θ (h.real t)).trans (theta_real R t)⟩, {}, by simp [IsAlgClosed.card_roots_eq_natDegree],
    Λ.eventually_good.mono fun p g => (ae_isConj h g).mono fun v c => ?_, Λ.eventually_good.mono fun p g k => ?_,
    Λ.eventually_good.mono fun p g => i p g _ (one p), ⌈C⌉₊, ?_⟩
  · obtain ⟨u, e⟩ := isConj_iff.1 c
    change (hom R real.mem (q _)).charpoly.roots = (hom R real.mem _).charpoly.roots
    rw [← e, map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]
  · have e (z) : Complex.ofRealHom (R.tr z).re = R.tr z := Complex.ext rfl (real.im z).symm
    refine ⟨_, Subfield.mem_comap.2 ?_, (e _).trans (Join.tr_pow R (real.mem _) k)⟩
    rw [e]
    exact k.eq_zero_or_pos.elim (by simp +contextual [Join.tr_one]) fun l => r p g _ ⟨k, l, .refl _⟩
  · filter_upwards [b, Λ.eventually_good] with p b g σ α m
    grw [b _ (one p) α m _ (map_mem_aroots (i p g _ (one p) α m) σ), Λ.pos_cls]
    conv_rhs => rw [← Real.exp_log (x := p) (mod_cast p.2.pos), ← Real.exp_nat_mul]
    gcongr
    exact Nat.le_ceil C

theorem HasClasses.isPure (h : S.HasClasses q Λ) (real : R.IsReal) (r : R.IsRational Λ) (i : R.IsIntegral Λ) (b : R.IsBounded Λ)
    (n : R.NotIsolated Λ) : R.IsPure Λ := by
  obtain ⟨E, k⟩ := h.hasRoots real r i b
  filter_upwards [k.pure (a := R.a / 2) (fun p α m => by simp [Join.norm_root R (real.mem _) m, Join.size, Λ.pos_cls, div_mul_eq_mul_div])
    (by simpa only [Rep.NotIsolated, Join.tr_pow R (real.mem _), LanglandsGroupTheory.Forms.powerSum] using n)] with p k z ⟨j, pos, c⟩ α m α' m'
  obtain ⟨σ, rfl⟩ := SlidingFunctions.Relations.exists_automorphism_root m'
  obtain ⟨u, rfl⟩ := isConj_iff.1 c
  have mem {A : Matrix (Fin R.d) (Fin R.d) ℂ} {α} : α ∈ A.charpoly.roots ↔ α ∈ spectrum ℂ A := by
    rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Matrix.mem_spectrum_iff_isRoot_charpoly]
  change α ∈ (hom R real.mem _).charpoly.roots at m
  rw [map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left, map_pow, mem, spectrum.map_pow_of_pos _ pos] at m
  obtain ⟨α, m, rfl⟩ := m
  simpa using congrArg (· ^ j) (k α (mem.2 m) σ)

theorem HasClasses.finite_range (h : S.HasClasses q Λ) (w : R.IsWeil Λ) (a : R.a = 0) : (Set.range R.ρ).Finite := by
  obtain ⟨F, _, r⟩ := w.rational
  have f := (NumberField.Embeddings.finite_of_norm_le F ℂ R.d).image F.subtype
  refine finite_range_of_tr R a (f.subset (Set.range_subset_iff.2 (q.surjective.forall.2 fun z => ?_)))
  have e (x : ℂ) : ∏ y ∈ f.toFinset, (x - y) = 0 ↔ x ∈ f.toFinset := by simp only [Finset.prod_eq_zero_iff, sub_eq_zero, exists_eq_right']
  simp only [f.mem_toFinset] at e
  have := continuous_tr R
  refine (e _).1 (eq_zero_of_ae S.T (f := fun z => ∏ y ∈ f.toFinset, (R.tr (q z) - y)) (by fun_prop)
    (fun t z => by simp only [map_mul, h.real, tr_real_mul R a]) ?_ z)
  filter_upwards [Λ.eventually_good, w.pure] with p g pure
  filter_upwards [ae_isConj h g] with v c
  generalize q (S.T.θ (p, v)) = z at c
  have c : Λ.IsPower p z := ⟨1, one_pos, by rwa [pow_one]⟩
  have i := w.integral p g z c
  have t : R.tr z = _ := Matrix.trace_eq_sum_roots_charpoly _
  have m := r p g z c
  rw [t] at m
  refine (e _).2 ⟨⟨_, m⟩, ⟨(isIntegral_algHom_iff F.subtype.toIntAlgHom Subtype.val_injective).1 (.multiset_sum i), fun φ => ?_⟩, t.symm⟩
  obtain ⟨τ, k⟩ := exists_aut F.subtype φ
  rw [← k]
  refine (norm_map_sum_le (σ := τ) (B := 1) fun α m => (pure z c α m _ (map_mem_aroots (i α m) _)).trans_le ?_).trans
    (by simp [IsAlgClosed.card_roots_eq_natDegree])
  by_cases n : z ∈ R.H
  · simp [Join.norm_root R n m, Join.size, a]
  · simp [Join.root_of_notMem R n m]

end FiniteCoverTheory.Stage
