import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.RamificationSlopes
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
namespace ArtinSoluble.X.A12.Deep
open LocalCorrespondence LocalCorrespondence.LF Slope

namespace ArtinMapUnits
open WeilDeligneDictionary (closureAbs ramGroup ramFix Through IsCond)
open Matrix
variable {x y : LF} {L : IntermediateField x.K x.Kb}

theorem transport (e : Ext x y) (unr : ∀ w, deg w = 0 → ∃ w', e.Im w' w) {N : IntermediateField y.K y.Kb} [FiniteDimensional x.K L] [IsGalois x.K L]
    [FiniteDimensional y.K N] [IsGalois y.K N] (mem : ∀ z, e.b z ∈ N ↔ z ∈ L) :
    (∀ i, wt N i = wt L i) ∧ ∀ i w', w' ∈ ram N i ↔ ∃ w, e.Im w' w ∧ w ∈ ram L i := by
  obtain ⟨k, q, im⟩ := im_ex e
  have k0 : k ≠ 0 := fun h => (one_lt_q y).ne' (by simp [q, h])
  choose φ im dg using im
  have act : ∀ (w : y.W) z, w.1.1 (e.b z) = e.b ((φ w).1.1 z) := fun w z => (im w z).symm
  have d0 : ∀ w, deg (φ w) = 0 ↔ deg w = 0 := by simp [dg, k0]
  have onto : ∀ w, deg w = 0 → w ∈ Set.range φ := fun w d => (unr w d).imp fun u h => by
    have : (φ u).1.1 = w.1.1 := AlgEquiv.ext fun z => e.b.injective ((im u z).trans (h z).symm)
    obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
    exact M.θ.injective (Subtype.ext (AlgEquiv.ext fun z => M.ι.injective (by rw [M.eq, M.eq, this])))
  have le : ∀ z u, closureAbs y (e.b z) ≤ closureAbs y (e.b u) ↔ closureAbs x z ≤ closureAbs x u := fun z u => by simpa only [pow_one] using abs_map e z u 1
  have le1 : ∀ z, closureAbs y (e.b z) ≤ 1 ↔ closureAbs x z ≤ 1 := fun z => abs_map e z z 0
  have lt1 : ∀ z, closureAbs y (e.b z) < 1 ↔ closureAbs x z < 1 := fun z => by simpa [closureAbs, spectralNorm_one] using (le 1 z).not
  have pre : ∀ i w, w ∈ ram N i ↔ φ w ∈ ram L i := fun i w => by
    simp only [ram, Set.mem_setOf_eq, e.b.surjective.forall, mem, act, ← map_sub e.b, le, le1, lt1, abs_map, d0]
  have rm : ∀ i, φ '' ram N i = ram L i := fun i => by
    rw [show ram N i = φ ⁻¹' ram L i from Set.ext (pre i), Set.image_preimage_eq_of_subset fun w h => onto w h.1]
  have cr : ∀ i, Nat.card (ramGroup N i) = Nat.card (ramGroup L i) := fun i => by
    rw [image_ram, image_ram]
    exact card_image φ (rm i) fun a b => by simp only [res_eq, e.b.surjective.forall, mem, act, e.b.injective.eq_iff]
  exact ⟨fun i => by simp only [wt, cr], fun i w => (pre i w).trans
    ⟨fun h => ⟨_, im w, h⟩, fun ⟨u, a, b⟩ => by rwa [(LocalCorrespondence.exIm LocalCorrespondence.exAll' x y e w).unique (im w) a]⟩⟩

noncomputable def wd (χ : x.W →* ℂ) (o : IsOpen {w | χ w = 1}) : WD x 1 where
  ρ := (algebraMap ℂ (Mat 1)).toMonoidHom.comp χ
  N := 0
  smooth := by simpa using o
  nil := .zero
  rel := by simp
  ss w := by simpa [Algebra.algebraMap_eq_smul_one] using Module.End.IsSemisimple_smul (χ w) (Module.End.isSemisimple_id (R := ℂ) (M := Fin 1 → ℂ))

variable {χ : x.W →* ℂ} {o : IsOpen {w | χ w = 1}} {f k j : ℕ}

theorem wd_ρ (w) : (wd χ o).ρ w = χ w • 1 := Algebra.algebraMap_eq_smul_one (A := Mat 1) (χ w)

theorem le_iff_ram (c : IsCond (wd χ o) f) (t : Through (wd χ o) L) (hj : ∑ i ∈ Finset.range j, wt L (i + 1) = k) :
    f ≤ k ↔ ∀ w ∈ ram L j, χ w = 1 := by
  have ⟨_, _, _⟩ := t
  obtain ⟨b, e, le⟩ := ((formula c t).and (Filter.eventually_ge_atTop j)).exists
  have w0 : wt L 0 = 1 := div_self (card_pos L 0).ne'
  replace e : f = ∑ i ∈ Finset.range (b + 1), wt L i * cd (ramFix (wd χ o) L i) := by
    rw [e, Finset.sum_range_succ', w0, one_mul, add_comm]; congr 2; ext
    simp only [Slope.mem_inertiaInvariants_ker_monodromy, mem_ramFix, ram_zero, show (wd χ o).N = 0 from rfl, zero_mulVec, and_true]
  rw [← Nat.lt_succ_iff, ← Nat.cast_lt (α := ℚ), e, show (k.succ : ℚ) = ∑ i ∈ Finset.range (j + 1), wt L i by
    rw [Finset.sum_range_succ', hj, w0, Nat.cast_succ]]
  refine ⟨fun h w m => by_contra fun n => h.not_ge ?_, fun h => ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i l => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ le))
      fun i _ _ => mul_nonneg (wt_pos L i).le (codim_nonneg₂ _))
    rw [(Submodule.eq_bot_iff (ramFix (wd χ o) L i)).2 fun v h => by_contra fun v0 => n (smul_left_injective ℂ v0 (by
      simpa [wd_ρ, smul_mulVec] using mem_ramFix.1 h w (ram_anti (Finset.mem_range_succ_iff.1 l) m)))]
    simp [cd]
  · rw [← Finset.sum_subset (Finset.range_mono (le.trans b.le_succ)), Finset.sum_range_succ]
    · exact lt_add_of_le_of_pos (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (wt_pos L i).le (by simp [cd])) (wt_pos L j)
    intro i _ l
    rw [(Submodule.eq_top_iff' (p := ramFix (wd χ o) L i)).2 fun v => mem_ramFix.2 fun w m => by simp [wd_ρ, h w (ram_anti (by simpa using l) m)]]
    simp [cd]

theorem le_iff_units {a ε r} (hL : IsLocalLanglandsData a ε r) (c : IsCond (wd χ o) f) (k0 : 0 < k) :
    f ≤ k ↔ ∀ w, ‖(a x w : x.K) - 1‖ ≤ (x.q : ℝ) ^ (-k : ℤ) → χ w = 1 := by
  obtain ⟨L, t⟩ := c.1
  obtain ⟨M, N, G⟩ := WeilDeligneDictionary.kMod x L t.1 t.2.1
  obtain ⟨fac, e, -⟩ := WeilDeligneDictionary.kSum' x M N L 1 _ G t
  have art := (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL x M).1
  have ch : WeilDeligneTheory.IsCh M.pt.k M.pt.P 1 (M.ch (wd χ o).tr) := ⟨_, (M.sm _ _).1 (wd χ o).smooth, rfl⟩
  obtain ⟨μ, cμ, eμ⟩ : ∃ μ : M.pt.Kˣ →* ℂˣ, Continuous μ ∧ M.ch (wd χ o).tr = WeilDeligneTheory.chQ M.pt μ := (WeilDeligneTheory.F.ch1 ClassFieldsTheory.classFieldTheory_of_reciprocity _ _).1 ch
  have val : ∀ w, χ w = μ (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)) := fun w => by simpa [LocalFieldModel.ch, WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, WD.tr, wd_ρ] using congrFun eμ (M.θ w)
  have : WeilDeligneDictionary.ramSum (wd χ o) L = f := by
    rw [← c.2 L t, WeilDeligneDictionary.artinCond, show (wd χ o).inertiaInvariantsKerMonodromy = (wd χ o).inv by simp [WD.inertiaInvariantsKerMonodromy, show (wd χ o).N = 0 from rfl], sub_self, add_zero, WeilDeligneDictionary.ramSum]
  rw [eμ] at fac e
  rw [this, (open WeilDeligneDictionary.EpsilonArtinConductor in chrOf epsF ramificationGroupProperties_holds (quotOf ramificationGroupProperties_holds) (aIndOf ramificationGroupProperties_holds hilb)) _ N μ G.lev cμ fac, Rat.cast_natCast, Nat.cast_inj] at e
  have nm : ∀ w, ‖(a x w : x.K) - 1‖ ≤ (x.q : ℝ) ^ (-k : ℤ) ↔ Valued.v ((WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)).1 - 1) ≤ WithZero.exp (-k : ℤ) := fun w => by
    rw [art, ← map_one M.c, ← map_sub]
    generalize (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)).1 - 1 = z
    rw [M.tp.nrm, ← M.q, ← AutomorphicRepresentationsGL.Lc.q_eq]
    exact LocalCoefficients.Loc.k z _
  rw [← e, ← ClassFieldsTheory.H.tr_iff cμ]
  simp only [nm, val, Units.val_eq_one]
  refine ⟨fun h w l => h _ ?_ l, fun h u _ => ?_⟩
  · simpa using Valued.v.map_one_add_of_lt (l.trans_lt (WithZero.exp_lt_exp (b := 0) |>.2 (by omega)))
  · obtain ⟨w, e⟩ := (hL.1 x).1 (Units.map M.c.toMonoidHom u)
    obtain rfl : WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w) = u := Units.ext (M.c.injective ((art w).symm.trans (congrArg Units.val e)))
    exact h w

end ArtinMapUnits

theorem triv_iff (hLLC : LLC) (hA : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) {a ε r} (hL : IsLocalLanglandsData a ε r) {x y : LF} (e : Ext x y) (d : 0 < e.deg) (unr : ∀ w, deg w = 0 → ∃ w', e.Im w' w)
    (χ : y.W →* ℂ) (o : IsOpen {w | χ w = 1}) {k : ℕ} (k0 : 0 < k) : ∀ᶠ L : FiniteGaloisIntermediateField x.K x.Kb in .atTop,
    ∀ j, ∑ i ∈ Finset.range j, wt L.1 (i + 1) = k →
      ((∀ w' w, e.Im w' w → w ∈ ram L.1 j → χ w' = 1) ↔ ∀ w', ‖(a y w' : y.K) - 1‖ ≤ (y.q : ℝ) ^ (-k : ℤ) → χ w' = 1) := by
  obtain ⟨N₀, t₀⟩ := WeilDeligneDictionary.inertiaThroughFiniteExtension_holds y 1 (ArtinMapUnits.wd χ o)
  have ⟨_, _, _⟩ := t₀
  obtain ⟨s, hs⟩ : N₀.FG := IntermediateField.essFiniteType_iff.1 inferInstance
  filter_upwards [(letI := e.f.toAlgebra; haveI : FiniteDimensional x.K y.K := Module.finite_of_finrank_pos d;
    Slope.exists_field (k := x.K) (K := y.K) e.b e.comm), Filter.eventually_ge_atTop (FiniteGaloisIntermediateField.adjoin x.K (e.b.symm '' s))]
  rintro L ⟨N, _, _, mem⟩ le j hj
  have le : N₀ ≤ N := hs.ge.trans (IntermediateField.adjoin_le_iff.2 fun z m =>
    e.b.apply_symm_apply z ▸ (mem _).2 (le (FiniteGaloisIntermediateField.subset_adjoin x.K _ ⟨z, m, rfl⟩)))
  have c := (hA a ε r hL y 1 (ArtinMapUnits.wd χ o)).1
  rw [← ArtinMapUnits.le_iff_units hL c k0, ArtinMapUnits.le_iff_ram (L := N) (j := j) c ⟨‹_›, ‹_›, fun w d h => t₀.2.2 w d fun z m => h z (le m)⟩
    (by simpa only [(ArtinMapUnits.transport e unr mem).1] using hj)]
  simp only [(ArtinMapUnits.transport e unr mem).2, forall_exists_index, and_imp]

end ArtinSoluble.X.A12.Deep
