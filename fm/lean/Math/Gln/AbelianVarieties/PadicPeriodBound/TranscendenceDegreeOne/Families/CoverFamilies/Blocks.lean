import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.PiecesOfValues
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Main

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {b : Base} {R G : ℕ → Type} [∀ j, Field (R j)] [∀ j, CharZero (R j)] [∀ j, Group (G j)] {V : Type} [Fintype V] [DecidableEq V] {ι κ β ν ν' μ : ExponentialSizeIndexSets b}
  {c : Cov R V β} {S : UltrafilterModuleSystem b R G} {e e' r : BoxSides b V} {Ψ : c.CoverModuleFamily ν} {Ψ' : c.CoverModuleFamily ν'} {a a' : S.N ((ι.mul β).mul e.ix)} {F F' : c.FamiliesOverIndex S ι} {s s' : S.N (ι.mul ν)}
  {u u' : S.X ((ι.mul β).mul e.ix)} {z z' : S.X (ι.mul ν)} {t : ℝ}
namespace Cov
theorem Good.nice (hD : CoverFamilyValuesStatement) (g : c.Good e) : c.Nice := fun j => let ⟨d, _, t, i, s⟩ := g.2 j; ⟨@hD _ _ _ _ _ _ _ d _ _ _ _ _ t i s, i⟩
theorem convex_coverFamilies (L : S.ValLaws V) (g : c.Good e) : IsClosedUnderAddSmul {u | c.Fam S (ι := ι) e u} ∧ IsClosed {u | c.Fam S (ι := ι) e u} :=
  have m := L.cn (ι.mul β) e
  ⟨⟨⟨g, m.1.1, into_iff.2 fun t => by rw [Fil.zero_step]; split_ifs; exacts [in_top, in_bot]⟩, fun a _ h => ⟨g, m.1.2.1 a _ h.2.1, (h.2.2.box a h.2.2).2⟩,
    fun _ h _ h' => ⟨g, m.1.2.2 _ h.2.1 _ h'.2.1, (h.2.2.box 1 h'.2.2).1⟩⟩,
    isClosed_const.inter (m.2.inter ((into_closed _).preimage (continuous_id.prodMk continuous_id)))⟩
theorem mod_op_permMatrix_copies (hL : S.Laws) (L : S.ValLaws V) (ρ : Rg G μ) (m : S.Mod e u) : S.Mod e (S.op (pM R ι β μ e) (S.cp ρ u)) := by
  have q : S.AsymptoticMatrixCondition (ι := ((ι.mul β).mul μ).mul e.ix) (κ := ((ι.mul μ).mul β).mul e.ix) fun j => swM R ι β μ j ⊗ₖ 1 := hL.quasiIso_kronecker _ _ quasiIso_swap₂ UltrafilterModuleSystem.AsymptoticMatrixCondition.one
  have := (L.op e (fun j => (swM R ι β μ j).map C) _ _ (fun ε z => .of_forall fun j _ _ v => by simp; positivity) (fun j => (evalAtModule_map_C (ψ := Vl.J _ _) _).symm) q).1.2
    (L.cp (ν := e.ix) e (fun j => Vl.J _ _) ρ u m).1
  rw [← hL.op_mul _ _ q quasiIso_swap₂] at this
  convert this using 3 with j
  ext ⟨y, a⟩ x; rw [swM, swM, mul_functionMatrix]; by_cases h : a = x.1.2 <;> simp [mx, one_apply, h]
variable (c S) in
def blk (hD : CoverFamilyValuesStatement) (hN : SmallSpreadSmallDefect) (hB : FamiliesDeterminedByFullModule) (H : Tendsto b.H₀ b.U atTop) : Blk c S :=
  have hL := moduleSystemLawsStatement_holds _ _ _ S
  have L := valLaws V hL (module_systems_all_laws_hold _ _ _ S) (piecesStatement_holds _ _ _ S) H
  have cst : ∀ {e : BoxSides b V} {ι ν : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (x : S.X ι), c.Good e → Val (e := e) Ψ (S.cp 1 (S.cp 1 x)) (S.cp 1 x) := fun {e _ _} Ψ x g =>
    val_of (g.nice hD) g (L.const (ν := e.ix) e (fun _ => Vl.J _ _) _).1 fun _ => triangular_const x
  { Val := Val
    cn := fun _ _ => convex_coverFamilies L
    fam := fun Ψ w u z g q m p =>
      have v : c.Fam S _ u → Val Ψ u z := fun f => ⟨f, fun t => let ⟨_, k⟩ := hN c S H _ _ _ f t; p ▸ k.full q⟩
      ⟨⟨fun f => (v f).hom (g.nice hD) (v f), (hB c S H _ _ u g m).1 _ _ Ψ w z q p⟩, v⟩
    into := fun _ _ _ h => ⟨h.1, h.into, law_eq fun t => (h.2 t).1⟩
    lip := fun _ _ _ _ _ h h' => have N := h.1.1.nice hD
      ⟨h.lip N h', fun d _ k => box_eq h.nrm h'.nrm k.nrm d (h.lip N k) (h'.lip N k)⟩
    ren := fun {e ι ν} Ψ u z g r h => ⟨val_of (h.1.1.nice hD) h.1.1 (L.ren (ν := e.ix) e (fun _ => Vl.J _ _) g u h.1.2.1).1 fun t => (h.fl t).related_step_rename g, by
      rcases eq_or_ne r 0 with rfl | n
      · have := cst (ι := ι) Ψ 0 h.1.1
        rwa [(hL.cp_iso _).zero, (hL.cp_iso _).zero, (hL.cp_iso _).zero, ← HCone.zero_smul u, ← HCone.zero_smul z] at this
      · exact ⟨(convex_coverFamilies L h.1.1).1.2.1 r u h.1, fun t => by rw [Fil.smul_step n, Fil.smul_step n]; exact h.2 _⟩⟩
    op := fun {e _ _ _} Ψ T θ s u z g d h q =>
      have N := g.nice hD
      have Q := quasiInvertible_mulCoeff_of_nice d h q N
      have m := (L.op e θ _ u d (fun _ => rfl) Q).1
      ⟨Q, ⟨fun f => (CoverFamilyCondition.of_op d h q N Q (hN c S H _ _ _ f)).fam N Ψ g (m.1 f.2.1), fun f =>
        CoverFamilyCondition.fam N Ψ (fun t => let ⟨_, k⟩ := hN c S H _ _ _ f t; ⟨_, k.op d h q Q⟩) g (m.2 f.2.1)⟩, fun v => val_of N g (m.2 v.1.2.1) fun t => (v.fl t).op d h q Q⟩
    hom := fun _ _ _ _ _ h h' => h.hom (h.1.1.nice hD) h'
    part := fun _ _ _ _ _ h => h.part (h.1.1.nice hD)
    pc := fun _ _ _ _ h f => f.pc (f.1.1.nice hD) (piecesStatement_holds _ _ _ S) h
    tri := fun _ _ _ _ _ h f => f.tri (f.1.1.nice hD) h
    gen := fun v _ _ f f' => val_gen (f.1.nice hD) v f f' (hN c S H _ _ _ f) (hN c S H _ _ _ f')
    up := fun {e e' r _ _} Ψ u z g g' q =>
      have N := g.nice hD
      have v := fun t => (val_op (c := t) q).trans (UltrafilterModuleSystem.value_step_copy (x := u) 1)
      ⟨fun h => val_of N g' (L.up (ν := e.ix) e' e r (fun _ => Vl.J _ _) u q h.1.2.1).1 fun t => let ⟨a, F, k, p⟩ := h.fl t; ⟨a.trans (v t).symm, F, k.up q, p⟩,
        fun h => have f := (hB c S H _ _ u g (L.of_up e' e r u q h.1.2.1)).2 e' r q h.1
          ⟨f, fun t => let ⟨a, _, k', p⟩ := h.fl t; let ⟨_, k⟩ := hN c S H _ _ _ f t
            (k.of ((k.up q).two N k') ((congrArg val (sup_idem _)).trans (v t))).fl (p.ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall fun _ => le_sup_right))) (a.trans (v t)).ge⟩⟩
    const := cst
    cp := fun _ ρ _ _ h => val_of (h.1.1.nice hD) h.1.1 (mod_op_permMatrix_copies hL L ρ h.1.2.1) fun t => (h.fl t).cp ρ
    dup := fun _ _ _ _ h f => ⟨f.1, fun t => (f.fl t).dup h⟩ }
end Cov
theorem blk_of (hD : CoverFamilyValuesStatement) (hN : SmallSpreadSmallDefect) (hB : FamiliesDeterminedByFullModule) : FamilyBlocksStatement := fun _ _ _ _ _ m _ H _ _ _ _ c => ⟨c.blk m.ms hD hN hB H⟩

end TranscendenceDegreeOne.E
