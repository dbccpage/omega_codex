import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Chain
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.IndexEmbeddings

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open JetTheory (NameSampleSpace Ren variableMap₂ pair FZ)
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {c n} (g : GrW S c n) {ι κ : ExponentialSizeIndexSets b}
theorem grw_op {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (x y) : dist (g.D.red (S.op θ x)) (g.D.red (S.op θ y)) = dist (g.D.red x) (g.D.red y) := by
  have q' : g.S'.AsymptoticMatrixCondition θ := by simpa only [UltrafilterModuleSystem.AsymptoticMatrixCondition, g.rk] using q
  have := ((gradingProjectionStatement_holds g.D).op ι κ θ q').2
  exact (congrArg₂ dist (this x) (this y)).trans (((moduleSystemLawsStatement_holds _ _ _ g.S').op_iso θ q').1.dist_eq _ _)
theorem parts_lemma83 {d} {ρ : Rg G ι} (f : IsConstantOnFibres d ρ) (s : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, ρ j a ∈ S.familyStabilizer₂ c j) {x y} (hx : S.gr d 1 x = x) (hy : S.gr d 1 y = y) :
    dist (g.D.red (S.gr d ρ x)) (g.D.red (S.gr d ρ y)) = dist (g.D.red x) (g.D.red y) := by
  let ρ' : Rg (fun j => S.familyStabilizer₂ c j) ι := fun j a => if h : ρ j a ∈ S.familyStabilizer₂ c j then ⟨_, h⟩ else 1
  have f' : IsConstantOnFibres d ρ' := fun j a a' e => by simp only [ρ', f j a a' e]
  have o : ∀ {x}, S.gr d 1 x = x → g.S'.gr d 1 (g.D.red x) = g.D.red x := fun h =>
    ((gradingProjectionStatement_holds g.D).tw ι d 1 _ (fun _ _ _ _ => rfl) h).symm.trans (congrArg _ h)
  rw [(moduleSystemLawsStatement_holds _ _ _ S).gr_congr d d ρ (fun j a => (S.familyStabilizer₂ c j).subtype (ρ' j a)) (s.mono fun j h => ⟨fun _ _ => .rfl, funext fun a => by
    simp only [ρ', dif_pos (h a)]; rfl⟩) f fun j a a' e => congrArg _ (f' j a a' e), (gradingProjectionStatement_holds g.D).tw ι d ρ' x f' hx, (gradingProjectionStatement_holds g.D).tw ι d ρ' y f' hy]
  exact ((moduleSystemLawsStatement_holds _ _ _ g.S').gr_tw d ρ' f').2.dist_eq (o hx) (o hy)
end
theorem Gr_blk {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} {b : Base}
    {L : StableSubobjectLattices W rp b} (h : L.Laws) (c : Chain) {ι : ExponentialSizeIndexSets b} {z z' : ∀ j, ι.ι j → (W j).M.F} (t : Tight W z) (t' : Tight W z')
    (e : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ a, PeriodBoundGradedLattices.dG (PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j)) (2 * c.n j) (z j a) (z' j a) ≤ ε) :
    dist ((L.ChainGrading c ι).f (L.par z)) ((L.ChainGrading c ι).f (L.par z')) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε p => le_of_tendsto (L.tendsto_gradedDistance c ι _ _ (h.partition_uniformIntegrable z t) (h.partition_uniformIntegrable z' t')) ((e ε p).mono fun j a => ?_)) dist_nonneg
  have k := PeriodBoundGradedLattices.Gd.isChain_filtrationChain ((W j).F (c.x j)) _ (c.pos j)
  refine (PeriodBoundGradedLattices.Gd.gradedDist_map (e := L.dsV ι j) L.directSum_preserves_inf (c := fun i _ => PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j) i)
    ⟨fun _ _ l _ => k.1 l, funext fun _ => k.2.1, funext fun _ => k.2.2⟩ _ _).trans_le (abs_le_of_sq_le_sq' ?_ (by linarith)).2
  rw [PeriodBoundGradedLattices.Gd.gradedDist_sq_weightedFamily fun _ => k, zero_add]
  refine (inv_mul_le_iff₀ (ι.pos j)).2 ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun q _ => pow_le_pow_left₀ (PeriodBoundGradedLattices.Gd.chainDist_nonneg₂ _ _ _ _) (a q) 2
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r} (w : FixedPlaceWindow m o) {ι κ : ExponentialSizeIndexSets b}
theorem FixedPlaceWindow.stb (c : Chain) {j g} (h : A.mv g (A.F (c.x j)) = A.F (c.x j)) : g ∈ w.S.familyStabilizer₂ (fun j i => w.D.r j Unit (m.chn c j i)) j := fun i =>
  (w.D.r_act j Unit g _).symm.trans (congrArg _ ((limitLawsStatement_holds m).stb c j g h i))
theorem FixedPlaceWindow.gr_par {d} {ρ : RenamingFamily ι} (f : IsConstantOnFibres d ρ) {z} (t : Tight (fun _ => A.toLeveledPartitionPartyModel) (ι := ι) z) :
    w.S.gr d ρ (w.D.red (W.S.par z)) = w.D.red (W.S.par fun j a => A.mv (ρ j a) (z j a)) :=
  ((gradingProjectionStatement_holds w.D).tw ι d ρ _ f ((W.h.gr_par d 1 z (fun _ _ _ _ => rfl) t).trans (congrArg _ (funext₂ fun _ _ => A.mv_one _)))).symm.trans
    (congrArg _ (W.h.gr_par d ρ z f t))
theorem FixedPlaceWindow.op_par {θ : Mat o.O κ ι} (q : w.S.AsymptoticMatrixCondition θ) {z : ℕ → A.M.F} (t : ∀ ι : ExponentialSizeIndexSets b, Tight (fun _ => A.toLeveledPartitionPartyModel) (ι := ι) fun j _ => z j) :
    w.S.op θ (w.D.red (W.S.par fun j _ => z j)) = w.D.red (W.S.par fun j _ => z j) := by
  have i := (gradingProjectionStatement_holds w.D).into ι κ _ _ _ ((limitLawsStatement_holds m).into ι κ z z (fun _ => {1}) (t _) (t _) fun c ε e => .of_forall fun j => by
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, rn, A.act.one]
    exact (ValLat.rel_of_le ((z j).anti (by linarith))).trans_le e.le)
  have k : ∀ ι κ : ExponentialSizeIndexSets b, Fil.mean (W.L.par (ι := ι.mul κ) fun j _ => z j) = Fil.mean (W.L.par (ι := ι) fun j _ => z j) := fun ι κ => by
    have := W.h.partition_copy (ν := κ) 1 _ (t ι)
    simp only [Pi.one_apply, A.mv_one] at this
    rw [← this]; exact mean_map_filtration _ _
  have s : m.ms.AsymptoticMatrixCondition (ι := ι.mul κ) (κ := κ.mul ι) _ := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv fun _ => .prodComm _ _
  have := ((mapsIntoStatement_holds _ _ _ w.S).mono _ (fun j => {(1, θ j)}) _ _ i (.of_forall ?_)).eq (g := 1) (.of_forall fun _ => rfl) q ?_
  · rwa [(moduleSystemLawsStatement_holds _ _ _ w.S).rename_one₂ 1 (.of_forall fun _ => rfl)] at this
  · rintro j _ rfl
    change θ j ∈ Submodule.span _ _
    rw [matrix_eq_sum_single (θ j)]
    refine sum_mem fun a _ => sum_mem fun a' _ => ?_
    rw [← mul_one (θ j a a'), ← smul_eq_mul, ← smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, single a a' 1, rfl, by simp⟩)
  · refine ((mean_map_filtration _ _).trans (Eq.trans ?_ (mean_map_filtration _ _).symm)).le
    rw [← k κ ι, ← k ι κ, ← W.h.par_op _ _ _ s (t _) (t _) (.of_forall fun _ _ _ _ => rfl), W.L.op_eq s]
    exact mean_map_filtration _ _

end TranscendenceDegreeOne.E
