import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.HullPositivityLemmas
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.Square.ShapesAndCones
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part09

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetTheory.FiniteVariables X HadamardCones Si
namespace Ep
theorem rename_spread_one {b : Base} {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem b R CoverAuxTypeFamily} {ι ν : ExponentialSizeIndexSets b} (r) (y : S.X ((one b).mul ν)) : S.ren r (renamedCopies S (ι := ι) 1 y) = renamedCopies S 1 (S.ren r y) := rename_spread_of_intertwine _ _ fun _ => .of_forall fun _ => by simp
variable {e : BoxSides c.b c.V} {N : c.PartialDegreeName c.V c.σU} {h : HullContext c.toRc c.V} {I : ℕ → Finset Name}
theorem induced_one {y : c.S.X (c.O e)} (d : c.DisjointNames I (Base (c := c))) (p : ∀ r, c.KeepsNames I r → c.S.ren r y = y) : wid c.S e y = renamedCopies c.S (ι := c.F₁.mul c.β) 1 y := by
  rw [widen_eq_spread]; exact congrArg _ (TX.copies_eq_of_renaming_eq fun q => (p _ (pi_preserves d _)).trans (renaming_one_apply₂ y).symm)
theorem induced_keeps (M : c.Nms c.V) {y : c.S.X (c.O e)} (p : ∀ r, c.KeepsNames (Base (c := c)) r → c.S.ren r y = y) {r} (a : c.KeepsNames (Base (c := c)) r) :
    c.S.ren r (wid c.S e y) = wid c.S e y := by
  have b := (lw c.S).rename_copies_rename₂ (ν := c.F₁.mul c.β) (fun j x => ρF c j x.1) r 1 y
  rw [renaming_one_apply₂] at b
  rw [widen_eq_spread, renamedCopies, rename_operator_comm, b]
  refine congrArg _ (TX.copies_eq_of_renaming_eq fun q => ?_)
  have := p _ (M.conj _ r (fun j => ρF c j (q j).1) (π_rn.mono fun j a => a _) a).1
  conv_rhs => rw [← this, ← (lw _).ren_mul]
  exact congrArg (c.S.ren · y) (funext fun j => by simp [mul_assoc])
theorem fz (M : c.Nms c.V) (G : c.cov.Good e) (N') : c.S.Mod e (FZ' e N') ∧ ∀ r, c.KeepsNames (Base (c := c)) r → c.S.ren r (FZ' e N') = FZ' e N' := by
  have s : Si.Sm c fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω := by
    have := (Ca.rowForm_through_coordinateVector (c := c) (N := N') (ρ := fun j (α : c.σU) => (Uz δ).at _ α) (h := 1)).2
    simp only [Ca.transformedResidue_one] at this
    exact this
  rw [FZ', partitionPoint_eq_widen_copiedPoint s]
  refine ⟨(family_widen G (modular_copiedPoint s)).2.1, fun r a => induced_keeps M (fun r a => (Ca.ren_pt (S := c.K.S) s r).trans (Ca.pt_congr (s.vm r) ?_)) a⟩
  refine (TE.rename_eq_of_keeps a (R := fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) (.of_forall fun j ω ω' z => funext fun α => ?_)).mono fun j z => ?_
  · simp only [letterCount₂, LetterResidueMap]; rw [TN.co_eq (z _ (by simp [Cx.Base]))]
  · exact ⟨fun ω ω' w => (congrFun z ω).trans (w.trans (congrFun z ω').symm), fun ω ω' w => (congrFun z ω).symm.trans (w.trans (congrFun z ω'))⟩
theorem ex_up (T : TE.HullAuxiliaryLaws h) (s : Sid e c.Q₀) : ∃ U : h.X → c.S.X (c.O e), Iso U ∧ (∀ r x, c.S.ren r (U x) = U (c.S.ren r x)) ∧
    ∀ (σ : Type) [Fintype σ] (M : c.PartialDegreeName c.V σ) d y, HullContext.DepthCondition k d → IsG (dp false d) M.G e y → y = U (h.hp false d M.G) := by
  obtain ⟨r, q⟩ := exists_tiling_of_much_less (a := h.e) (a' := e) fun u => ((side s).2.1 u).mono (h.e_eq.mono fun _ a => (a u).le) (.of_forall fun _ => le_rfl)
  have l := ((side s).2.2.and c.Q₀_le).mono fun _ a u => (a.1 u).trans a.2
  have q' := up_iff (S := c.S) (ι := one c.b).2 q
  exact ⟨fun x => c.S.op _ (c.S.cp 1 x), ((lw _).op_iso _ q').1.comp ((lw _).cp_iso 1), fun r x => by rw [rename_operator_comm, rename_copy_eq], fun σ _ M d y a i =>
    i.rq.eq ((T.H.ex false _ _ a (TE.gd_G T.M M)).2 e r q' l).rq l (.of_forall fun _ _ => rfl)⟩
theorem perp (P : h.Prd) (s : ∀ᶠ j in c.UU, ∀ u, e.e j u * c.τ j ^ 5 ≤ c.Q j) {σ : Type} [Fintype σ] {M : c.PartialDegreeName c.V σ} {d x} (a : HullContext.DepthCondition k d) (o : c.DisjointNames M.I I)
    (i : IsG (dp false d) M.G e x) {ι : ExponentialSizeIndexSets c.b} {y : c.S.X (ι.mul e.ix)} (m : c.S.Mod e y) (p : ∀ r, c.KeepsNames I r → c.S.ren r y = y) : ip y (renamedCopies c.S 1 x) = 0 := by
  let E : IndexEquiv₂ ι ((one c.b).mul ι) := fun _ => (Equiv.punitProd _).symm
  let E' : IndexEquiv₂ (ι.mul e.ix) (((one c.b).mul ι).mul e.ix) := fun j => (E j).prodCongr (.refl _)
  rw [← (reindex_isometry_surjective (S := c.S) E').1.cone_inner_map_map, spread_eq_reindex_copy, reindex_reindex_trans]
  refine P.perp M false d ι e x I _ a o i s ?_ fun r b => (rename_operator_comm (S := c.S) r _ y).trans (congrArg _ (p r b))
  have := (Lf.modular_op_kroneckerOne_iff (Si.HT c) (.equiv E)).2 m
  rwa [show Lf.k1 (fun j => mx _ (E j)) e.ix = fun j => mx _ (E' j) from funext fun _ => Si.matrixOfMap_kronecker_one _] at this

theorem pos (T : TE.HullAuxiliaryLaws h) (P : h.Prd) (ok : Nok N 8) (s : Sid e c.Q₀) (q : ∀ᶠ j in c.UU, c.Q₀ j ^ 18 ≤ c.Q j) {N' S y} {u : X₁ e} (t : Nst N' N S y u)
    (fx : ∀ z, Fam e z → (∀ t, rightProductMap e t z = z) → (∀ R, c.Fr N.I R → c.S.ren (N.add R) z = z) → z ∈ S.Fix N true 0 1 e)
    (ku : ∀ r, c.KeepsNames N.I r → c.KeepsNames (Base (c := c)) r → c.S.ren r u = u) {σ : Type} [Fintype σ] {M : c.PartialDegreeName c.V σ} {d y'} (o : c.DisjointNames M.I N.I) (o' : c.DisjointNames M.I (Base (c := c)))
    (a : HullContext.DepthCondition k d) (i : IsG (dp false d) M.G e y') : 0 ≤ ip u (wid c.S e y') ∧
      ∀ t : NameMap₂ c.V _ σ, (∀ x, d x = 2 * k) → c.toRc.Lo N.K (t.ap M.G) → c.S.ren (N.add (t.ap M.G)) (u ⊞₂ wid c.S e y') = u ⊞₂ wid c.S e y' := by
  obtain ⟨U, iU, rU, eU⟩ := ex_up T s
  have G := (side s).1
  have e₀ := eU _ N _ y (fun _ => le_rfl) t.pw.2
  have e₁ := eU _ M _ y' a i
  have k₀ : ∀ r, c.KeepsNames N.I r → c.S.ren r y = y := fun r b => by
    rw [e₀, rU]; exact congrArg U ((TE.mem_fix_keeps_iff T.X.id).1 (TE.hb_mem T.X.id T fun _ => le_rfl) r b)
  have k₁ : ∀ r, c.KeepsNames M.I r → c.S.ren r y' = y' := fun r b => by
    rw [e₁, rU]; exact congrArg U ((TE.mem_fix_keeps_iff T.X.id).1 (TE.hb_mem T.X.id T a) r b)
  have w₀ := induced_one ok.1 k₀
  have w₁ := induced_one o' k₁
  have sz : ∀ᶠ j in c.UU, ∀ u, e.e j u * c.τ j ^ 5 ≤ c.Q j := by
    filter_upwards [q, (side s).2.2, (c.κτ_Q₀ 5 (r := 0) (by have := c.E_pos; omega)).lt] with j a b d u
    have d' : c.τ j ^ 5 < c.Q₀ j := by simpa using d
    exact (Nat.mul_le_mul (b u) d'.le).trans (le_trans (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by omega)) a)
  have pp : ∀ z : X₁ e, c.S.Mod e z ∧ (∀ r, c.KeepsNames (N.I ⊔ Base (c := c)) r → c.S.ren r z = z) → ip (wid c.S e y') z = 0 := fun z m => by
    rw [coneInner_comm, w₁]; exact perp P sz a (TE.namesDisjoint_sup_right.2 ⟨o, o'⟩) i m.1 m.2
  obtain ⟨cl, cn, mu, le⟩ := t.cn 0
  have uh : ip u (wid c.S e y') = 0 := (coneInner_comm _ _).trans (pp u ⟨mu.1.2.1, fun r b => ku r (TE.keepsNames_mono b TE.sub_l) (TE.keepsNames_mono b TE.sub_r)⟩)
  refine ⟨uh.ge, fun θ hd lo => ?_⟩
  have f := TE.fr_ap (TE.fr_G T.M o) θ
  have L := ((Lf.vw (Si.HT c) c.S c.V).cn (c.F₁.mul c.β) e).1
  refine near cl cn mu (fx _ (family_widen G i.2.1) (fun τ => by rw [rightProductMap_widen, k₁ _ (pi_preserves o' _)]) fun R b => by
      rw [w₁, rename_spread_one, k₁ _ (TE.keeps_of_on_of_disjoint (TE.add_on T.M b) (TE.namesDisjoint_symm o))]) le (t.eq.1.trans (widen_iso.nrm_eq y).symm) t.eq.2.1 t.eq.2.2 uh
    (perp_singleton_of_subset_cone (C := {z | c.S.Mod e z ∧ ∀ r, c.KeepsNames (N.I ⊔ Base (c := c)) r → c.S.ren r z = z}) ⟨⟨L.zero, fun r _ => ((lw _).rename_iso r).zero⟩,
      fun r x b => ⟨L.smul r b.1, fun r' b' => by rw [((lw _).rename_iso r').smul, b.2 r' b']⟩,
      fun x b x' b' => ⟨L.box b.1 b'.1, fun r' w => by rw [((lw _).rename_iso r').box, b.2 r' w, b'.2 r' w]⟩⟩ pp ?_)
    ((lw _).rename_iso _) (fun z => hull_point_rename_fixed T.M ok.1 f) ((fz T.M G N').2 _ (TE.keeps_of_on_of_disjoint (TE.add_on T.M f) ok.1)) ?_
  · rintro _ (rfl | rfl)
    · exact ⟨(family_widen G t.pw.2.2.1).2.1, fun r b => by rw [w₀, rename_spread_one, k₀ r (TE.keepsNames_mono b TE.sub_l)]⟩
    · exact ⟨(fz T.M G N').1, fun r b => (fz T.M G N').2 r (TE.keepsNames_mono b TE.sub_r)⟩
  · rw [w₀, w₁, ← (spread_isometry 1).box, rename_spread_one, e₀, e₁, ← iU.box, rU]
    exact congrArg (renamedCopies c.S 1 <| U ·) (P.arr N M θ _ d _ (fun _ => le_rfl) a (TE.namesDisjoint_symm o) lo (.of_forall fun j p p' z => by simp [hd] at z) rfl)
end Ep
theorem hull_positivity_of_fixedFamiliesOfMove (F : FixedFamiliesOfMove) : TieOverFieldPositivityStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [F k A dg 𝒮 𝒮₁, hullPointLaws_holds k A dg 𝒮 𝒮₁] with _ F H _ _ _ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ _ _ N e dc ok s q N' S y u t ku σ _ M d y' o o' a i
  obtain ⟨h, -⟩ := parts_lemma85 _ _ _ _ _ c.toRc c.V dc (by have := sixtyFour_le_exponent ok; omega)
  obtain ⟨m, -, hu, x, p, -⟩ := H _ _ _ c.toRc a₁ a₂ a₃ a₄ c.V h
  exact Ep.pos ⟨m, hu, x⟩ p ok s (q.mono fun _ q => q.2) t (fun z f b b' => ⟨f, fun i x hx => ((F _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ N e dc ok s q _ _ _ _ (S.r i) (true, x, 1) _ rfl
    ⟨u, (t.cn 0).2.2.1.1, (t.cn 0).2.2.1.2 i x hx⟩).2.2.2 z f (fun t _ => b t) b').2⟩) ku o o' a i

end TranscendenceDegreeOne.E
