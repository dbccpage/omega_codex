import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.BoundaryValues
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.ExponentialFunctoriality
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.CharacterExtensions
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}
  {U V : Type} [AddCommGroup U] [Module (Qp p) U] [AddCommGroup V] [Module (Qp p) V] {ρ : Γ p → Module.End (Qp p) U} {ρ' : Γ p → Module.End (Qp p) V}

theorem compLeft_mem_cocycles (F : U →ₗ[Qp p] V) (k : ∀ g ∈ H, ∀ u, ρ' g (F u) = F (ρ g u)) {c} (h : c ∈ P.Z1 H ρ) : F.compLeft _ c ∈ P.Z1 H ρ' :=
  ⟨fun a m b n => by simp [h.1 a m b n, k a m], fun φ => h.2 (φ ∘ₗ F)⟩
theorem B1_map (F : U →ₗ[Qp p] V) (k : ∀ g ∈ H, ∀ u, ρ' g (F u) = F (ρ g u)) {c} : c ∈ P.B1 H ρ → F.compLeft _ c ∈ P.B1 H ρ' :=
  fun ⟨u, h⟩ => ⟨F u, fun g m => by simp [h g m, k g m]⟩

theorem graded_map (e : U ≃ₗ[Qp p] V) (k : ∀ g ∈ H, ∀ u, ρ' g (e u) = e (ρ g u)) {n} {κ : _ →ₗ[Qp p] ZMod f → Fin r → Qp p} (h : IsGraded H ρ' n κ) :
    IsGraded H ρ n (κ ∘ₗ e.toLinearMap.compLeft _) := by
  have k' (g) (m : g ∈ H) (v) : ρ g (e.symm v) = e.symm (ρ' g v) := e.injective (by simp [← k g m])
  have z {c} := compLeft_mem_cocycles e.toLinearMap k (c := c)
  refine ⟨fun v => ?_, fun c m => (h.ker _ (z m)).trans ⟨fun b => ?_, B1_map e.toLinearMap k⟩,
    fun c m ν i => h.exp _ (z m) ν (Fn.mem_hodge_of_map (b := false) i e.toLinearMap fun g m => ⟨m, k g m, rfl⟩),
    fun c m ν i => Fn.mem_hodge_of_map (b := true) (h.expStar _ (z m) ν i) e.symm.toLinearMap fun g m => ⟨m, k' g m, by simp⟩⟩
  · obtain ⟨c, m, rfl⟩ := h.surj v
    exact ⟨_, compLeft_mem_cocycles e.symm.toLinearMap k' m, congrArg κ (by ext; simp)⟩
  · convert B1_map e.symm.toLinearMap k' b; ext; simp

open ArtinSoluble.C in
theorem hasExps [NeZero f] (h2 : p ≠ 2) (hf : IsExt f H) (hr : f * r = H.index * d) {μ : Fin d → Γ p → (Qp p)ˣ} (h : ∀ j, P.IsChar H (μ j))
    (w : ∀ j s, P.wt (μ j) s = 1) (no : ∀ j, ¬ HasBePeriod H (P.ofChar (μ j))) {ρ : Γ p → Module.End (Qp p) (Fin d → Qp p)}
    (e : ∀ g ∈ H, ∀ v j, ρ g v j = P.ofChar (μ j) g (v j)) (ν : ZMod f) : HasExps H ρ ν r := by
  obtain ⟨z⟩ := Roots.nonempty (p := p)
  obtain ⟨m, em, embs⟩ := hf.exists_embeddings_over
  obtain ⟨ε⟩ : Nonempty (Fin r ≃ Fin m × Fin d) := Fintype.card_eq.1 (mul_left_cancel₀ (NeZero.ne f) (by simp [hr, ← em, mul_assoc]))
  obtain ⟨s, s1, s2, -⟩ := embs ν
  have hw (j s) : ∃ k : ℕ, P.wt (μ j) s = k + 1 := ⟨0, by simp [w]⟩
  choose y Ω hy using fun j i => (hw j (s i)).elim fun _ => exists_isExpAt z h2 hf.1 (h j)
  let F := LinearMap.single (Qp p) fun _ : Fin d => Qp p
  have k (j g) (m : g ∈ H) (u) : ρ g (F j u) = F j (P.ofChar (μ j) g u) := funext fun l => by rw [e g m]; by_cases x : l = j <;> simp [F, x]
  refine ⟨fun i => (F (ε i).2).compLeft _ (y (ε i).2 (ε i).1), fun i => ⟨compLeft_mem_cocycles _ (k _) ((hy _ _).mem z h2 hf.1 (h _)), Fn.mem_hodge_of_map (b := false)
    ((imExp_iff z h2 hf.1 (h _) (NeZero.pos f) hf fun s _ => hw _ s).2 (Submodule.subset_span ⟨_, _, s1 _, hy (ε i).2 (ε i).1⟩)) (F (ε i).2) fun g m => ⟨m, k _ g m, rfl⟩⟩,
    fun a b => funext (ε.symm.surjective.forall.2 fun ⟨i, j⟩ => ?_)⟩
  have : ∑ i, a (ε.symm (i, j)) • y j i ∈ P.B1 H (P.ofChar (μ j)) := by
    convert B1_map (ρ' := P.ofChar (μ j)) (LinearMap.proj j) (fun g m v => (e g m v j).symm) b
    rw [← ε.symm.sum_comp]; ext g; simp [F, Fintype.sum_prod_type, Pi.single_apply]
  exact congrFun (exp_independent z h2 hf.1 (h j) s2 (no j ·.1) (hy j) this) i

def mat (h : P.IsRep H ρ) (b : Module.Basis (Fin d) (Qp p) U) : H →* Matrix (Fin d) (Fin d) (Qp p) :=
  ⟨⟨fun g => LinearMap.toMatrix b b (ρ g), by simp [h.one]⟩, fun x y => by simp [h.mul _ x.2 _ y.2, LinearMap.toMatrix_mul]⟩

variable (h : P.IsRep H ρ) (b : Module.Basis (Fin d) (Qp p) U)
theorem mat_apply (g i j) : mat h b g i j = b.repr (ρ g (b j)) i := LinearMap.toMatrix_apply ..
theorem mat_cont (i j) : Continuous (mat h b · i j) := by simp only [mat_apply]; exact (h.cont (b.coord i) _).restrict

def entry {A : Type} [CommRing A] (M : H →* Matrix (Fin d) (Fin d) A) (t : ∀ g i j, j < i → M g i j = 0) (i : Fin d) : H →* A :=
  ⟨⟨(M · i i), by simp⟩, fun x y => by
    simp only [map_mul, Matrix.mul_apply]; exact Fintype.sum_eq_single i fun j n => by obtain l | l := n.lt_or_gt <;> simp [t _ _ _ l]⟩

variable [CompactSpace H]

theorem char_le (η : H →* Qp p) (c : Continuous η) (g) : ‖η g‖ ≤ 1 := not_lt.1 fun l => by
  obtain ⟨B, h⟩ := (isCompact_range c.norm).bddAbove
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt B l
  exact k.not_ge (h ⟨g ^ n, by simp⟩)

theorem exists_small (t : ∀ g i j, j < i → mat h b g i j = 0) : ∃ b : Module.Basis (Fin d) (Qp p) U,
    (∀ g i j, j < i → mat h b g i j = 0) ∧ ∀ g i j, i ≠ j → ‖mat h b g i j‖ < 1 := by
  have (i j : Fin d) : ∀ᶠ B in atTop, ∀ g, ‖mat h b g i j‖ ≤ B := (isCompact_range (mat_cont h b i j).norm).bddAbove.elim fun B k =>
    (eventually_ge_atTop B).mono fun _ l g => (k ⟨g, rfl⟩).trans l
  obtain ⟨B, pos, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 (this i))).exists
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt (Qp p) (lt_min one_pos (one_div_pos.2 pos))
  rw [lt_min_iff, lt_div_iff₀ pos] at c1
  let u (i : Fin d) := Units.mk0 c (norm_pos_iff.1 c0) ^ i.1
  have e (g i j) : mat h (b.unitsSMul u) g i j = c ^ j.1 * (c ^ i.1)⁻¹ * mat h b g i j := by
    simp [mat_apply, Module.Basis.unitsSMul_apply, Units.smul_def, u]; ring
  refine ⟨b.unitsSMul u, fun g i j l => by simp [e, t g i j l], fun g i j n => n.lt_or_gt.elim (fun l => lt_of_le_of_lt ?_ c1.2) fun l => by simp [e, t g i j l]⟩
  rw [e, ← pow_sub₀ c (norm_pos_iff.1 c0) l.le]
  exact norm_mul_le_of_le ((norm_pow _ _).trans_le (pow_le_of_le_one c0.le c1.1.le (by omega))) (le i j g)

theorem exists_field (M : H →* Matrix (Fin d) (Fin d) (Qp p)) (c : ∀ i j, Continuous (M · i j)) (ω : Qp p) :
    ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ω ∈ E ∧ ∀ g i j, M g i j ∈ E := by
  obtain ⟨N, ⟨s, rfl⟩, mem, -⟩ := isCont_cocycle (fun g => LinearMap.mulLeft (Qp p) (M g)) (c := (M · - 1)) (by simp [mul_sub]) fun φ => by
    have (m : Matrix (Fin d) (Fin d) (Qp p)) : φ m = ∑ i, ∑ j, m i j • φ (.single i j 1) := by
      simp only [← map_smul, ← map_sum]; exact congrArg φ (by simpa using m.matrix_eq_sum_single)
    simp only [map_sub, this (M _)]; fun_prop
  let v : Option (s × Fin d × Fin d) → Qp p := (·.elim ω fun x => x.1.1 x.2.1 x.2.2)
  have sub := IntermediateField.subset_adjoin ℚ_[p] (Set.range v)
  refine ⟨_, IntermediateField.finiteDimensional_adjoin (S := Set.range v) fun x _ => Algebra.IsIntegral.isIntegral x, sub ⟨none, rfl⟩, fun g i j => ?_⟩
  generalize IntermediateField.adjoin ℚ_[p] (Set.range v) = E at sub
  have := Submodule.span_induction (p := fun m _ => m i j ∈ E) (fun m k => sub ⟨some (⟨m, k⟩, i, j), rfl⟩) E.zero_mem (fun _ _ _ _ => E.add_mem)
    (fun a m _ k => by rw [Matrix.smul_apply, Algebra.smul_def]; exact E.mul_mem (E.algebraMap_mem a) k) (mem g)
  simpa [Matrix.one_apply] using E.add_mem this (natCast_mem E (if i = j then 1 else 0))

end ArtinSoluble.X.CohomologyInFamilies.CharacterExtensions
