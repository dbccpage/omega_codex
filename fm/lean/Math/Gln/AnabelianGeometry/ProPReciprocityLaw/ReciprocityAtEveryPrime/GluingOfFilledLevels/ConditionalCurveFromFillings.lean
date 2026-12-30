import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Models
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Schemes
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.ComparisonWithPuncturedCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.InertiaGroupsOfRamifiedCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.GermOfGaloisActionOnFilledLevel
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.DirectLimitOfRamifiedRealizations
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.OrbifoldOfFilledLevel
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.CurveFromFillingsStatement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Filter Topology MulAction Forms.Rigidity Descent Cusps

open AnabelianReciprocityLaw (Extension)

open scoped Pointwise

variable {p : ℕ} {K k k' : Type} [Field K] [Field k] [Field k'] {X : Extension K} {N M : OpenNormalSubgroup X.E}

abbrev fillingKernel (N : OpenNormalSubgroup X.E) : Subgroup X.Δ := (cuspidalPart N).subgroupOf X.Δ

theorem isClosed_fillingKernel : IsClosed (fillingKernel N : Set X.Δ) := isClosed_closure.preimage continuous_subtype_val

def ofPunctured (Y : PuncturedCover p X k) : RamifiedCover p k X.Δ :=
  ⟨Y.E, Y.isOpen, Y.trdeg, fun U => IntermediateField.essFiniteType_iff.1
    ((isFunctionField_iff k _).1 (Y.isFunctionField_level U)).1, fun f h => Y.exists_root f fun w _ => h w⟩

theorem mem_fillingKernel (Y : PuncturedCover p X k) {γ : X.Δ} (h : γ ∈ (ofPunctured Y).ramified) (hN : γ.1 ∈ N) :
    γ ∈ fillingKernel N := by
  obtain rfl | ne := eq_or_ne γ 1
  exacts [one_mem _, h.elim fun _ h => mem_cuspidalPart (Y.mem_cuspidal h ne) hN]

theorem mem_fillingKernel_of_mul (le : M ≤ N) (Y : PuncturedCover p X k) {γ : X.Δ}
    (h : ∃ δ ∈ fillingKernel M, γ * δ ∈ (ofPunctured Y).ramified) (hN : γ.1 ∈ N) : γ ∈ fillingKernel N :=
  have ⟨_, hδ, h⟩ := h
  ((fillingKernel N).mul_mem_cancel_right (cuspidalPart_mono le hδ)).1 <|
    mem_fillingKernel Y h (N.mul_mem hN (le (cuspidalPart_le_self hδ)))

variable [Fact p.Prime] [IsAlgClosed k] [IsAlgClosed k'] (hX : IsProHyperbolic p X)

include hX

theorem exists_isFilled {k' : Type} [Field k'] (Y : PuncturedCover p X k') {Z : RamifiedCover p k X.Δ}
    (le : (ofPunctured Y).ramified ⊆ Z.ramified) (free : ∀ γ ∈ Z.ramified, γ.1 ∈ N → γ ∈ fillingKernel N) :
    ∃ (Z' : RamifiedCover p k X.Δ) (φ : Z'.E →ₐ[k] Z.E), IsLevel (fillingKernel N) φ ∧ Z'.IsFilled N := by
  have := normal_cuspidalPart hX N
  obtain ⟨Z', φ, h⟩ := Z.exists_isLevel (fillingKernel N) fun U h γ hγ => by
    refine (Subgroup.mem_map_iff_mem X.Δ.subtype_injective).1 <| cuspidalPart_le (H := U.toSubgroup.map X.Δ.subtype)
      (U.isClosed.isCompact.image continuous_subtype_val).isClosed (fun x hx hN => ?_) hγ
    obtain ⟨γ, w, hw, rfl⟩ := Y.exists_place_of_mem_cuspidal hx
    exact ⟨γ, h γ (mem_cuspidalPart hx hN) (le ⟨w, hw⟩), rfl⟩
  refine ⟨Z', φ, h, fun _ hγ => h.smul_eq hγ, fun γ hγ hN => ?_⟩
  obtain ⟨δ, hδ, fix⟩ := (h.mem_ramified_iff isClosed_fillingKernel).1 hγ
  exact ((fillingKernel N).mul_mem_cancel_right hδ).1 (free _ fix (N.mul_mem hN (cuspidalPart_le_self hδ)))

variable [CharZero k] [CharZero k'] (divisible : JacobiansAreDivisible k) (divisible' : JacobiansAreDivisible k')

include divisible in
theorem RamifiedCover.IsFilled.mem_ramified_iff_pow {Z : RamifiedCover p k X.Δ} (h : Z.IsFilled N) {γ : X.Δ} :
    γ ∈ Z.ramified ↔ γ ^ N.toSubgroup.index ∈ fillingKernel N :=
  ⟨fun ⟨w, hw⟩ => h.mem_cuspidalPart _ ⟨w, (stabilizer X.Δ w.ring).pow_mem hw _⟩ (N.toSubgroup.pow_index_mem γ.1),
    fun mem => Z.mem_ramified_of_pow divisible hX.isProPGroup (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (h.smul_eq _ mem)⟩

include divisible divisible' in
theorem RamifiedCover.IsFilled.mem_ramified_iff {Z : RamifiedCover p k X.Δ} (h : Z.IsFilled N) (Y : PuncturedCover p X k')
    {γ : X.Δ} : γ ∈ Z.ramified ↔ ∃ δ ∈ fillingKernel N, γ * δ ∈ (ofPunctured Y).ramified := by
  obtain ⟨Z', φ, level, h'⟩ := exists_isFilled (N := N) hX Y subset_rfl fun _ => mem_fillingKernel Y
  rw [h.mem_ramified_iff_pow hX divisible, ← h'.mem_ramified_iff_pow hX divisible',
    level.mem_ramified_iff isClosed_fillingKernel]

variable [RiemannExistence] [NumberField K] (Y : PuncturedCover p X k) (own : JacobiansAreDivisible (AlgebraicClosure K))

include divisible own

theorem exists_ramifiedRealization (H : ∀ᶠ N in atBot, ∃ R : RamifiedRealization p X, R.IsFilled N) :
    ∃ S : RamifiedRealization p X, FaithfulSMul X.Δ S.E ∧ S.ramified = (ofPunctured Y).ramified := by
  have := hX.isCountablyGenerated_nhds
  have sequence {P : OpenNormalSubgroup X.E → Prop} (h : ∀ᶠ N in atBot, P N) :
      ∃ N : ℕ → OpenNormalSubgroup X.E, (∀ i, P (N i)) ∧ (𝓝 (1 : X.E)).HasAntitoneBasis fun i => N i := by
    refine HasBasis.exists_antitone_subbasis (s := fun N : OpenNormalSubgroup X.E => (N : Set X.E))
      ⟨fun U => ⟨fun hU => ?_, fun ⟨N, _, h⟩ => mem_of_superset N.mem_nhds_one h⟩⟩
    obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
      (mem_interior_iff_mem_nhds.2 hU)
    exact (h.and ((eventually_le_atBot M).mono fun N le _ hx => interior_subset (hM (le hx)))).exists
  obtain ⟨N, deep, basis⟩ := sequence (H.and ((Y.eventually_exists_filling hX).and (eventually_mem_of_commutator Y hX)))
  have antitone : Antitone N := fun _ _ le _ h => basis.antitone le h
  have small {U : Set X.Δ} (hU : U ∈ 𝓝 1) : ∃ i, ∀ γ ∈ fillingKernel (N i), γ ∈ U :=
    have ⟨V, hV, le⟩ := (mem_nhds_subtype ..).1 hU
    (basis.mem_iff.1 hV).imp fun _ h _ hγ => le (h (cuspidalPart_le_self hγ))
  have limit {T : Set X.Δ} (closed : IsClosed T) {γ} : γ ∈ T ↔ ∀ i, ∃ δ ∈ fillingKernel (N i), γ * δ ∈ T := by
    refine ⟨fun h _ => ⟨1, one_mem _, by simpa⟩, fun h => by_contra fun out => ?_⟩
    obtain ⟨i, hi⟩ := small ((closed.isOpen_compl.preimage (continuous_const_mul γ)).mem_nhds (by simpa))
    exact (h i).elim fun δ h => hi δ h.1 h.2
  choose R filled using fun i => (deep i).1
  have ramified (i) {γ} := (filled i).mem_ramified_iff hX own divisible Y (γ := γ)
  obtain ⟨S, hS⟩ := RamifiedRealization.exists_limit (R := R) (H := fun i => fillingKernel (N i))
    (fun _ _ le _ h => cuspidalPart_mono (antitone le) h) (fun U => small U.mem_nhds_one) fun i => by
      obtain ⟨Z, φ, level, h⟩ := exists_isFilled (N := N i) hX Y (fun γ h => (ramified (i + 1)).2 ⟨1, one_mem _, by simpa⟩)
        fun γ h => mem_fillingKernel_of_mul (antitone i.le_succ) Y ((ramified _).1 h)
      obtain ⟨R', rfl, below⟩ := (R (i + 1)).exists_isLevelOf (normal_cuspidalPart hX _) level
      obtain ⟨A, g, hg, hP⟩ := (deep i).2.1
      exact (exists_equiv_of_isFilled A hg hP (filled i) h).elim below.congr
  choose ψ level _ using hS
  refine ⟨S, faithfulSMul_iff.2 fun γ trivial => (limit isClosed_singleton).2 fun i => ?_, Set.ext fun γ => ?_⟩
  · refine ⟨γ⁻¹, inv_mem ((deep i).2.2 γ fun x hx => (filled i).mem_cuspidalPart _ ?_ ?_), mul_inv_cancel γ⟩
    · refine (R i).mem_ramified_of_pow own hX.isProPGroup one_pos fun y => (level i).smul_eq_iff.2 ?_
      rw [pow_one, mul_smul, mul_smul, mul_smul, trivial, inv_smul_eq_iff.2 (trivial _).symm, smul_inv_smul]
    · exact (N i).mul_mem ((N i).isNormal'.conj_mem _ hx γ) (inv_mem hx)
  · rw [limit S.isClosed_ramified, limit (ofPunctured Y).isClosed_ramified]
    exact forall_congr' fun i => ((level i).mem_ramified_iff isClosed_fillingKernel).symm.trans (ramified i)

theorem nonempty_puncturedRealization (S : RamifiedRealization p X) [FaithfulSMul X.Δ S.E]
    (same : S.ramified = (ofPunctured Y).ramified) : Nonempty (PuncturedRealization p X) := by
  have infinite {γ} (h : γ ∈ (ofPunctured Y).ramified) (ne : γ ≠ 1) : ¬IsOfFinOrder γ := fun finite =>
    h.elim fun _ h => ne (eq_one_of_isOfFinOrder hX (Y.mem_cuspidal h ne) finite)
  have : FaithfulSMul X.Δ (ofPunctured Y).E := Y.faithful
  have eq {γ : X.Δ} (ne : γ ≠ 1) {v : Place k Y.E} (hv : γ • v.ring = v.ring) {w : Place (AlgebraicClosure K) S.E}
      (hw : γ • w.ring = w.ring) : stabilizer X.Δ v.ring = stabilizer X.Δ w.ring :=
    ((ofPunctured Y).stabilizer_eq_centralizer divisible hX.isProPGroup (exists_not_commute Y hX) (w := v) hv
      (infinite ⟨v, hv⟩ ne)).trans
        (S.stabilizer_eq_centralizer own hX.isProPGroup (exists_not_commute Y hX) hw (infinite ⟨v, hv⟩ ne)).symm
  have nontrivial {J : Subgroup X.Δ} (h : J.map X.Δ.subtype ≠ ⊥) : ∃ γ ∈ J, γ ≠ 1 :=
    J.bot_or_exists_ne_one.resolve_left fun bot => h (by simp [bot])
  refine ⟨⟨S.E, S.isOpen, S.trdeg, ?_, fun I => (Y.mem_cuspGroups I).trans (and_congr_right fun ne => ⟨?_, ?_⟩),
    fun f hf => S.exists_root f fun w => ?_⟩, S.act, S.act_coe, S.act_algebraMap, S.eventually_act_eq⟩
  · convert S.fg ⊤ using 1
    ext
    simp
  · rintro ⟨v, rfl⟩
    obtain ⟨γ, hv, ne⟩ := nontrivial ne
    exact Exists.imp (fun w hw => by rw [eq ne hv hw]) ((Set.ext_iff.1 same γ).2 ⟨v, hv⟩)
  · rintro ⟨w, rfl⟩
    obtain ⟨γ, hw, ne⟩ := nontrivial ne
    obtain ⟨v, hv⟩ := (Set.ext_iff.1 same γ).1 ⟨w, hw⟩
    exact ⟨v, congrArg _ (eq ne (v := v) hv hw)⟩
  · obtain bot | ⟨γ, hw, ne⟩ := (stabilizer X.Δ w.ring).bot_or_exists_ne_one
    exacts [hf w bot, S.exists_valuation_eq_pow hX.isProPGroup hw (infinite (same.le ⟨w, hw⟩) ne) f]

omit hX divisible own in
theorem puncturedCurveOfCurveFillings_of_jacobiansAreDivisible (examples : ProfiniteExamples)
    (divisible : ∀ (K : Type) [Field K] [NumberField K], JacobiansAreDivisible (AlgebraicClosure K)) : PuncturedCurveOfCurveFillings p := by
  intro K _ _ X hX H
  obtain ⟨K', _, _, ⟨Y⟩⟩ := exists_puncturedCover examples hX
  obtain ⟨S, _, same⟩ := exists_ramifiedRealization hX (divisible K') Y (divisible K) <|
    (Y.eventually_exists_filling hX).mono fun N ⟨A, g, hg, hP⟩ =>
      (exists_hasGermOfActionOnFilledLevel H A hg hP).elim fun _ h => h.exists_realization hg hP
  obtain ⟨R⟩ := nonempty_puncturedRealization hX (divisible K') Y (divisible K) S same
  exact isPuncturedCurve_iff.2 (R.nonempty_model hX)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
