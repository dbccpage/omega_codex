import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.SuccessiveApproximation
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CocycleSurjectivity
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01 SuccessiveApproximation₃
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
def ActsTriviallyModulo₂ {D M : Type} [Group D] [CommGroup M] (σ : D →* MulAut M) (J : Subgroup M) (hJ : ∀ g, ∀ m ∈ J, σ g m ∈ J) : Subgroup D where
  carrier := {u | ∀ m, m⁻¹ * σ u m ∈ J}
  one_mem' m := by simp
  mul_mem' {a b} ha hb m := by simpa [mul_assoc] using mul_mem (hb m) (ha (σ b m))
  inv_mem' {a} ha m := by simpa using inv_mem (ha (σ a⁻¹ m))
theorem uj_normal {D M : Type} [Group D] [CommGroup M] (σ : D →* MulAut M) (J : Subgroup M) (hJ : ∀ g, ∀ m ∈ J, σ g m ∈ J) : (ActsTriviallyModulo₂ σ J hJ).Normal :=
  ⟨fun a ha g m => by simpa using hJ g _ (ha (σ g⁻¹ m))⟩
def IntegralVectorsOver (E : IntermediateField ℚ_[l] (PadicAlgClosure₃ l)) (d : ℕ) : AddSubgroup (Fin d → PadicAlgClosure₃ l) where
  carrier := {v | (∀ i, v i ∈ E) ∧ ‖v‖ ≤ 1}
  zero_mem' := ⟨fun _ => zero_mem _, by simp⟩
  add_mem' ha hb := ⟨fun i => add_mem (ha.1 i) (hb.1 i), (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  neg_mem' ha := ⟨fun i => neg_mem (ha.1 i), by rw [norm_neg]; exact ha.2⟩
theorem isCompact_mb (E : IntermediateField ℚ_[l] (PadicAlgClosure₃ l)) [h : FiniteDimensional ℚ_[l] E] : IsCompact (IntegralVectorsOver E d : Set (Fin d → PadicAlgClosure₃ l)) := by
  have : FiniteDimensional ℚ_[l] E.toSubmodule := h
  have := FiniteDimensional.proper ℚ_[l] E.toSubmodule
  convert isCompact_univ_pi fun _ : Fin d => (isCompact_closedBall (0 : E.toSubmodule) 1).image continuous_subtype_val
  ext v
  refine ⟨fun h i _ => ⟨⟨_, h.1 i⟩, mem_closedBall_zero_iff.2 ((norm_le_pi_norm v i).trans h.2), rfl⟩,
    fun h => ⟨fun i => ?_, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩⟩ <;> obtain ⟨x, a, b⟩ := h i trivial <;> rw [← b]
  exacts [x.2, mem_closedBall_zero_iff.1 a]
def IntegralVectorBall (E : IntermediateField ℚ_[l] (PadicAlgClosure₃ l)) (d c : ℕ) : Subgroup (Multiplicative (IntegralVectorsOver E d)) where
  carrier := {v | ‖v.toAdd.1‖ ≤ ‖(l : PadicAlgClosure₃ l)‖ ^ c}
  one_mem' := by simp
  mul_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  inv_mem' {a} ha := (norm_neg a.toAdd.1).trans_le ha
theorem onto (hH : IsOpenGaloisSubgroup₂ H) (hR : IsEllAdicRepUnramifiedOff H Z f) (h1 : ∀ g ∈ H, ∀ i j, ‖f g i j‖ ≤ 1) (h2 : ∀ g ∈ GeometricGaloisSubgroup₇ p H, ∀ i j, ‖(f g - 1) i j‖ < 1) (τ : Fin n → GeometricGaloisSubgroup₇ p H)
    (hL : HasLiftingAlongFiniteLGroups l {g | g.1 ∈ InertiaOff₂ Z} τ) (i₀ : Fin n) (k₀ : Fin d) : ∃ z ∈ GeometricCocycles₂ p H Z f, ∀ i, z (τ i) = (Pi.single i₀ (Pi.single k₀ 1) : Fin n → Fin d → PadicAlgClosure₃ l) i := by
  have := cpt (p := p) hH
  obtain ⟨E, _, hE⟩ := hR.2.2.1
  have l1 : ‖(l : PadicAlgClosure₃ l)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), norm_algebraMap']; exact Padic.norm_p_lt_one
  have l0 : 0 < ‖(l : PadicAlgClosure₃ l)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have m : ∀ (a : GeometricGaloisSubgroup₇ p H) v, ‖du f a *ᵥ v‖ ≤ ‖v‖ := fun a v => (mv zero_le_one (fun i j => h1 _ (inv_mem a.2.1) j i) v).trans_eq (one_mul _)
  have : CompactSpace (Multiplicative (IntegralVectorsOver E d)) := isCompact_iff_compactSpace.1 (isCompact_mb E)
  let _ : MulDistribMulAction (GeometricGaloisSubgroup₇ p H) (Multiplicative (IntegralVectorsOver E d)) :=
    { smul := fun g v => .ofAdd ⟨du f g *ᵥ v.toAdd.1, fun i => by rw [mulVec, dotProduct]; exact sum_mem fun j _ => mul_mem (hE _ (inv_mem g.2.1) j i) (v.toAdd.2.1 j), (m g _).trans v.toAdd.2.2⟩
      one_smul := fun v => Subtype.ext (show du f 1 *ᵥ _ = _ by rw [dualRep_map_one hR.1, one_mulVec]; rfl)
      mul_smul := fun a b v => Subtype.ext (dualRep_mulVec_dualRep_mulVec hR.1 a.2.1 b.2.1 _).symm
      smul_mul := fun a v w => Subtype.ext (mulVec_add (du f a) v.toAdd.1 w.toAdd.1)
      smul_one := fun a => Subtype.ext (mulVec_zero (du f a)) }
  let σ := MulDistribMulAction.toMulAut (GeometricGaloisSubgroup₇ p H) (Multiplicative (IntegralVectorsOver E d))
  have hJ : ∀ c g, ∀ v ∈ IntegralVectorBall E d c, σ g v ∈ IntegralVectorBall E d c := fun c g v hv => (m g _).trans hv
  have : ∀ c, Finite (_ ⧸ IntegralVectorBall E d c) := fun c => Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset ((isOpen_lt (continuous_subtype_val.comp continuous_toAdd).norm continuous_const).mem_nhds
      (show ‖(0 : Fin d → PadicAlgClosure₃ l)‖ < _ by rw [norm_zero]; exact pow_pos l0 c)) fun v hv => show ‖v.toAdd.1‖ ≤ _ from le_of_lt hv))
  have mU : ∀ c (u : GeometricGaloisSubgroup₇ p H), (∀ i j, ‖(du f u - 1) i j‖ < ‖(l : PadicAlgClosure₃ l)‖ ^ c) → u ∈ ActsTriviallyModulo₂ σ _ (hJ c) := fun c u hu v => by
    show ‖-v.toAdd.1 + du f u *ᵥ v.toAdd.1‖ ≤ _
    have := mv (pow_pos l0 c).le (fun i j => (hu i j).le) v.toAdd.1
    rw [sub_mulVec, one_mulVec, sub_eq_neg_add] at this
    exact this.trans (mul_le_of_le_one_right (pow_pos l0 c).le v.toAdd.2.2)
  have dc : Continuous fun g : GeometricGaloisSubgroup₇ p H => du f g := (dualRep_continuousOn hR).comp_continuous continuous_subtype_val fun g : GeometricGaloisSubgroup₇ p H => g.2.1
  have ho : ∀ c, IsOpen (ActsTriviallyModulo₂ σ _ (hJ c) : Set (GeometricGaloisSubgroup₇ p H)) := fun c => Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.Eventually.mono
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (isOpen_lt ((dc.sub continuous_const).matrix_elem i j).norm continuous_const).mem_nhds
      (by simpa [dualRep_map_one hR.1] using pow_pos l0 c)) (mU c))
  have := fun c => uj_normal σ _ (hJ c)
  have := fun c => Subgroup.quotient_finite_of_isOpen _ (ho c)
  obtain ⟨D, hD⟩ := cob (p := p) hR
  have hp : ∀ c g, ∃ e, g ^ l ^ e ∈ ActsTriviallyModulo₂ σ _ (hJ c) := fun c g => by
    choose e he using fun j : Fin d => small hH hR h2 (D (Pi.single j 1)).2 (pow_pos l0 c)
    refine ⟨∑ j, e j, mU c _ fun i j => ?_⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    have := (norm_le_pi_norm _ i).trans_lt (he j _ (g ^ l ^ r).2)
    rw [← Subgroup.coe_pow, hD, ← pow_mul, ← pow_add, ← hr] at this
    simpa [one_apply, Pi.single_apply] using this
  obtain ⟨y, hy⟩ := chain (σ := σ) (fun i => .ofAdd ⟨(Pi.single i₀ (Pi.single k₀ 1) : Fin n → Fin d → PadicAlgClosure₃ l) i, by
      by_cases e : i = i₀
      · subst e; rw [Pi.single_eq_same]
        exact ⟨fun j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by rw [Pi.norm_single, norm_one]⟩
      · rw [Pi.single_eq_of_ne e]; exact zero_mem _⟩) hL (IntegralVectorBall E d) (fun c => ActsTriviallyModulo₂ σ _ (hJ c)) hJ
    (fun c v hv => le_trans hv (pow_le_pow_of_le_one l0.le l1.le c.le_succ)) (fun v => v.toAdd.2.2.trans_eq (pow_zero _).symm) ho
    (fun c g hg => mU c g (by simpa [dualRep_eq_one_of_inertiaOff hR g.2.1 hg] using fun _ _ => pow_pos l0 c)) (fun c u hu => hu) (fun c v => ⟨c, by
      show ‖l ^ c • v.toAdd.1‖ ≤ _
      rw [← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), norm_smul, Nat.cast_pow, norm_pow]
      exact mul_le_of_le_one_right (pow_pos l0 c).le v.toAdd.2.2⟩) hp
  let Y : ℕ → GeometricGaloisSubgroup₇ p H → Fin d → PadicAlgClosure₃ l := fun c g => (y c g).toAdd.1
  have cs : ∀ g c, dist (Y c g) (Y (c + 1) g) ≤ 1 * ‖(l : PadicAlgClosure₃ l)‖ ^ c := fun g c => by
    rw [dist_eq_norm, one_mul, sub_eq_neg_add]; exact (hy c).2 g
  choose z _ hz using fun g => cauchySeq_tendsto_of_isComplete (isCompact_mb E).isComplete (fun c => (y c g).toAdd.2) (cauchySeq_of_le_geometric _ 1 l1 (cs g))
  have t0 := tendsto_pow_atTop_nhds_zero_of_lt_one l0.le l1
  have lim : ∀ (u : ℕ → Fin d → PadicAlgClosure₃ l) v, Filter.Tendsto u Filter.atTop (nhds v) → (∀ c, ‖u c‖ ≤ ‖(l : PadicAlgClosure₃ l)‖ ^ c) → v = 0 := fun u v a b =>
    tendsto_nhds_unique a (squeeze_zero_norm b t0)
  have co : ∀ g h, z (g * h) = z g + du f g *ᵥ z h := fun g h => neg_add_eq_zero.1 (lim _ _ ((hz _).neg.add ((hz g).add
    (((continuous_const.matrix_mulVec continuous_id).tendsto _).comp (hz h)))) fun c => (hy c).1.1 g h)
  have c1 : Filter.Tendsto z (nhds 1) (nhds 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => by
    have := ((t0.const_mul 1).div_const (1 - ‖(l : PadicAlgClosure₃ l)‖)).add t0
    rw [mul_zero, zero_div, zero_add] at this
    obtain ⟨c, hc⟩ := (this.eventually (gt_mem_nhds hε)).exists
    refine (hy c).1.2.1.mono fun g hg => lt_of_le_of_lt ?_ hc
    rw [← sub_add_cancel (z g) (Y c g)]
    refine (norm_add_le _ _).trans (add_le_add ?_ hg)
    rw [← dist_eq_norm']; exact dist_le_of_le_geometric_of_tendsto _ 1 l1 (cs g) (hz g) c
  refine ⟨_, extend_zero_mem_geometricCocycles z (continuous_iff_continuousAt.2 fun g => ?_) (fun g hg => lim _ _ (hz g) fun c => (hy c).1.2.2.1 g hg) co, fun i =>
    (dif_pos (τ i).2).trans (neg_add_eq_zero.1 (lim _ _ ((hz _).const_add _) fun c => (hy c).1.2.2.2 i)).symm⟩
  have := (((continuous_const (y := du f g)).matrix_mulVec continuous_id).tendsto 0 |>.comp (c1.comp ((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)))).const_add (z g)
  rw [id, mulVec_zero, add_zero] at this
  exact this.congr fun x => by simp [← co]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CocycleSurjectivity
