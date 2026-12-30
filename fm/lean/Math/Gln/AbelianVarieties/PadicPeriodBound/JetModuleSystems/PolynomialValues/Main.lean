import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.FullFamilies
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.ModularDescent
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.ModularToGeneric

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP MvPolynomial Vl
namespace UltrafilterModuleSystem
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {V : Type} [Fintype V] [DecidableEq V]
  {ι κ ν ν' μ : ExponentialSizeIndexSets b} {e e' r n : BoxSides b V} {ψ : PolynomialModuleFamily R V ν} {ψ' : PolynomialModuleFamily R V ν'} {c : ℝ}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem cone_modular_points (hL : S.Laws) (hG : S.GenLaws) (H : Tendsto b.H₀ b.U atTop) : IsClosedUnderAddSmul {u | S.Mod (ι := ι) e u} ∧ IsClosed {u | S.Mod (ι := ι) e u} := by
  obtain ⟨r, t⟩ := ex_long (V := V) H
  have h : ∀ j v, (r.mul e).e j v = r.e j v * e.e j v := fun _ _ => rfl
  have i := fun p : {p : (ℕ → ℕ) × V // ∀ j, p.1 j ≤ e.e j p.2} => (hL.op_iso _ (quasiInvertible_shiftMatrix (ι := ι) h t p.2)).1
  have q := (hL.op_iso _ (quasiInvertible_blockFamily (ι := ι) h)).1
  have p := hL.cp_iso (ι := ι.mul e.ix) (1 : Rg G r.ix)
  have c := isCone_fixedPoints i
  rw [show {u | S.Mod (ι := ι) e u} = (fun u => S.op (bM R ι (r.mul e) e r) (S.cp 1 u)) ⁻¹' {x | ∀ p : {p : (ℕ → ℕ) × V // ∀ j, p.1 j ≤ e.e j p.2},
    S.op (sM R ι (r.mul e) p.1.2 p.1.1) x = x} from Set.ext fun u => ⟨fun m p => (Mod.gm hL hG m).fix h t _ _ p.2, fun m => ⟨r, _, h, t, fun a v l => m ⟨(a, v), l⟩⟩⟩]
  refine ⟨⟨?_, fun a x m => ?_, fun x m y m' => ?_⟩, IsClosed.preimage (q.1.comp p.1).continuous ?_⟩
  · rw [Set.mem_preimage, p.zero, q.zero]; exact c.1
  · rw [Set.mem_preimage, p.2.1, q.2.1]; exact c.2.1 _ _ m
  · rw [Set.mem_preimage, p.2.2, q.2.2]; exact c.2.2 _ m _ m'
  · rw [Set.setOf_forall]; exact isClosed_iInter fun p => isClosed_eq (i p).1.continuous continuous_id
variable {u : S.X (ι.mul e.ix)}
theorem FamilyClassCondition.to {u' : S.X (κ.mul e'.ix)} {y : S.X (κ.mul ν')} (h : FamilyClassCondition e u) (v : ∀ c, val (u'.step c) ≤ val (y.step c))
    (k : ∀ c F, Gd e (u.step c) F → ∃ F', Gd e' (u'.step c) F' ∧ ∀ P : S.SubobjectSequence (ι.mul ν), (∀ᶠ j in (b.U : Filter ℕ), (F j).IsLeadingTermSubmodule (e.e j) (ψ j) (P j)) →
      cl _ P = (S.vl e ψ u).step c → ∃ P', y.step c ≤ cl _ P' ∧ ∀ᶠ j in (b.U : Filter ℕ), ∃ m, (F' j).IsLeadingTermSubmodule m (ψ' j) (P' j)) : FamilyClassCondition e' u' ∧ S.vl e' ψ' u' = y :=
  have g : FamilyClassCondition e' u' := fun c => let ⟨F, g⟩ := h c; (k c F g).imp fun _ => And.left
  ⟨g, g.eq fun c => ⟨v c, let ⟨F, a⟩ := h c; let ⟨F', a', l⟩ := k c F a; let ⟨P, p, q⟩ := h.ex a ψ; let ⟨P', l⟩ := l P p q; ⟨F', P', a', l⟩⟩⟩
variable (V) in
def valLaws (hL : S.Laws) (hG : S.GenLaws) (hP : S.DirectSumLaws) (H : Tendsto b.H₀ b.U atTop) : S.ValLaws V where
  cn _ _ := cone_modular_points hL hG H
  const e ψ x :=
    have g : FamilyClassCondition e (S.cp 1 x) := fun c => let ⟨_, h⟩ := cl_surj (x.step c); ⟨_, good_constant_family h⟩
    ⟨g.mod H, g.eq fun c => ⟨((UltrafilterModuleSystem.value_step_copy _).trans (UltrafilterModuleSystem.value_step_copy _).symm).le, let ⟨_, h⟩ := cl_surj (x.step c);
      ⟨_, _, good_constant_family h, (class_copy_eq_step h).ge, .of_forall fun _ => ⟨0, Fm.familyRelation_self⟩⟩⟩⟩
  up e' e r ψ u q m := ((m.gm hL hG).to (ψ := ψ) (fun _ => ((val_op q).trans ((UltrafilterModuleSystem.value_step_copy _).trans (m.gm hL hG).vv.symm)).le)
    fun _ F g => ⟨F, g.up q, fun P l p => ⟨P, p.ge, l.mono fun _ l => ⟨_, l⟩⟩⟩).imp_left (FamilyClassCondition.mod H)
  of_up _ _ _ _ q m := mod_of_up H q (m.gm hL hG)
  down _ _ m := (m.gm hL hG).down.mono fun _ h e₀ r l q _ => h e₀ r l q
  fr _ _ _ _ q m := FamilyClassCondition.mod H fun c => let ⟨_, g⟩ := m.gm hL hG c; ⟨_, g.fr q⟩
  isVal {ι ν} e ψ u m := by
    have i := fun u (m : S.Mod (ι := ι) e u) => (m.gm hL hG).isVal (ψ := ψ)
    have p := hL.cp_iso (ι := ι.mul e.ix) (1 : Rg G ν)
    have p' := hL.cp_iso (ι := ι.mul ν) (1 : Rg G e.ix)
    have q := (hL.op_iso _ (quasiInvertible_tau (ι := ι) (e := e) (ψ := ψ))).1
    have g := hL.gr_lip (ι := (ι.mul ν).mul e.ix) (fun _ a => lex a.2) 1
    unfold IsVal at i
    refine ⟨i u m, ?_, by rw [← p'.nrm_eq, ← i u m, g.2.1, q.nrm_eq, p.nrm_eq], fun c => p'.1.injective (by
      rw [p'.2.1, ← i u m, ← i _ ((cone_modular_points hL hG H).1.2.1 c u m), p.2.1, q.2.1, g.2.2]), fun u' m' => ?_⟩
    · refine (Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) _).symm.trans ((congrArg Fil.law (i u m)).symm.trans ((Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) _).trans ?_))
      rw [S.op_eq quasiInvertible_tau]; exact (Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) _).trans (Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) _)
    · rw [← p'.1.dist_eq, ← i u m, ← i u' m', ← p.1.dist_eq u, ← q.1.dist_eq]
      simpa using g.1.dist_le_mul _ _
  qi _ _ _ := quasiIso_mul_matrix
  op e θ t u s h q := by
    obtain rfl := _root_.funext h
    exact ⟨⟨fun m => mod_of_op H s q (m.gm hL hG), fun m => FamilyClassCondition.mod H fun c => let ⟨_, g⟩ := m.gm hL hG c; ⟨_, g.op s q⟩⟩, fun ψ m q' =>
      ((m.gm hL hG).to (ψ := ψ) (fun _ => ((val_op q).trans ((val_op q').trans (m.gm hL hG).vv).symm).le)
        fun _ F g => ⟨_, g.op s q, fun P l p => ⟨_, (cl_op q' p).ge, l.mono fun _ l => ⟨_, l.map _⟩⟩⟩).2⟩
  ren e ψ γ u m := ((m.gm hL hG).to (ψ := ψ) (fun _ => ((LengthPreservingMonotoneMap.hv _ _).trans ((LengthPreservingMonotoneMap.hv _ _).trans (m.gm hL hG).vv).symm).le)
    fun _ F g => ⟨_, g.family_step_rename γ, fun P l p => ⟨_, (cl_rn γ p).ge, l.mono fun _ l => ⟨_, l.rn _⟩⟩⟩).imp_left (FamilyClassCondition.mod H)
  cp e ψ ρ u m := ((m.gm hL hG).to (ψ := ψ) (fun _ => by rw [val_op quasiIso_swap₂, val_op quasiIso_swap₂, UltrafilterModuleSystem.value_step_copy, UltrafilterModuleSystem.value_step_copy, (m.gm hL hG).vv])
    fun _ F g => ⟨_, g.cp ρ, fun P l p => ⟨_, (cl_op quasiIso_swap₂ (class_pi_translate_eq_step_copies ρ p)).ge, l.mono fun j l => ⟨_, (Fm.familyRelation_iSup fun a =>
      ((l.rn (α := S.a j) (ρ j a)).map ((mx _ fun i => (i, a)).map C)).mono (by rw [evalAtModule_map_C]) fun _ _ _ χ =>
        le_iSup (fun m => (((F j).rn (S.a j) (ρ j m)).map ((mx _ fun i => (i, m)).map C)).Φ χ) a).mono pi_map_swap_le_iSup .rfl⟩⟩⟩).imp_left (FamilyClassCondition.mod H)
  gr e ψ d ρ u f m := by
    have h := m.gm hL hG
    have g : FamilyClassCondition e _ := fun c => let ⟨_, g⟩ := h c; let ⟨_, a, g⟩ := g.own; ⟨_, g.gr a f⟩
    refine ⟨g.mod H, fun z => g.eq fun c => ⟨((LengthPreservingMonotoneMap.hv _ _).trans ((LengthPreservingMonotoneMap.hv _ _).trans h.vv).symm).le, ?_⟩⟩
    obtain ⟨w, a, k⟩ := (h c).choose_spec.own
    obtain ⟨P, l, p⟩ := h.ex ((congrArg (Fil.step · (c : ℝ)) z) ▸ k.gr a (d := d) (ρ := 1) fun _ _ _ _ => rfl) ψ
    exact ⟨_, _, k.gr a f, (cl_gr (fun j _ _ => f j _ _) p).ge, l.mono fun j l => haveI : Nonempty (ExponentBox₅ (e.e j)) := e.ix.ne j; ⟨_, familyRelation_grading l⟩⟩
  into e ψ u m := into_iff.2 fun c => by
    obtain ⟨w, a, g⟩ := (m.gm hL hG c).choose_spec.own
    refine ⟨_, _, a.ge, (m.gm hL hG).le g (.of_forall fun _ => ⟨0, Fm.familyRelation_self⟩), .of_forall ?_⟩
    rintro j ⟨_, _⟩ ⟨rfl, t, rfl⟩
    rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, rnR, (S.a j).one]
    exact (le_pi_map (S := fun _ => w j) _ ()).trans (cyc_val t)
  hom e ψ ψ' u m := into_iff.2 fun c => by
    obtain ⟨F, g⟩ := m.gm hL hG c
    obtain ⟨P, l, p⟩ := (m.gm hL hG).ex g ψ
    refine ⟨_, _, p.ge, (m.gm hL hG).le g (l.mono fun j l => ⟨_, Fm.familyRelation_iSup fun t : {t // ∀ p, t * ψ j p = ψ' j p * t} => l.hom t.2⟩), .of_forall ?_⟩
    rintro j ⟨_, _⟩ ⟨rfl, t, i, rfl⟩
    rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, rnR, (S.a j).one]
    exact le_iSup_of_le ⟨t, i⟩ le_rfl
  full e ψ w t u h q m := by
    obtain rfl := _root_.funext h
    exact (m.gm hL hG).eq fun c => ⟨((val_op q).trans (UltrafilterModuleSystem.value_step_copy _)).ge, let ⟨F, g⟩ := m.gm hL hG c; ⟨F, _, g, (g.full q).le, .of_forall fun _ => ⟨0, Fm.familyRelation_self⟩⟩⟩
  pc e ψ Ψ u h m := pieces_of_steps hP fun c => by
    obtain ⟨F, g⟩ := m.gm hL hG c
    obtain ⟨P, l, a, k⟩ := (m.gm hL hG).all g ψ
    obtain ⟨P', l', p⟩ := (m.gm hL hG).ex g Ψ
    have l' := l'.mono fun j l q => l.hom (bd_hom (h j) q)
    have z := (cl_op quasiInvertible_associator p).ge.trans (cl_mono (.of_forall fun _ => as_le))
    have v := (val_op quasiInvertible_associator).trans ((m.gm hL hG).vv (ψ := Ψ) (c := c))
    exact ⟨P, (ValLat.eq_of_le_of_val_le (z.trans (g.pi_le l l' a)) ((g.pi_val l).trans v.ge)).symm, k⟩
  Fu e ψ u := Fu e ψ u
  full_of_quasiIso e ψ w u q m := (m.gm hL hG).fu fun c => let ⟨F, g⟩ := m.gm hL hG c; ⟨F, g, by rw [← g.full q, val_op q, UltrafilterModuleSystem.value_step_copy]⟩
  full_directSum {ι ν μ} e ψ Ψ u h f := by
    refine (eventually_countable_forall.2 fun c : ℚ => ?_).mono fun q => f.1.fu
    obtain ⟨F, g, p⟩ := f.2 c
    obtain ⟨P, l, -, k⟩ := f.1.all g ψ
    have z := g.pi_le (.of_forall fun _ _ => Fm.familyRelation_self) l (((val_op quasiInvertible_associator).trans f.1.vv).ge.trans (ValLat.val_mono ((cl_op quasiInvertible_associator p).ge.trans
      (cl_mono (.of_forall fun j => as_le.trans (Sub.pi_mono fun q => (F j).hom _ _ _ (bd_hom (h j) q)))))))
    rw [class_pi_eq_productClass (ι := ι.mul ν), class_pi_eq_productClass (ι := ι.mul ν)] at z
    exact (productClass_le_iff.1 z).mono fun q z => ⟨F, g, f.1.vv.ge.trans (ValLat.val_mono ((k q).ge.trans z))⟩
  full_triangular {ι ν} e ψ ψ₀ d u h f := by
    have a : ∀ c : ℚ, ∃ F, Gd e (u.step c) F ∧ (cl (ι.mul ν) fun j => (F j).Φ (ψ j)) = (S.vl e ψ u).step c ∧
        (cl (ι.mul ν) fun j => (F j).Φ (ψ₀ j)) = (S.vl e ψ₀ u).step c := fun c => let ⟨F, g, p⟩ := f.2 c
      ⟨F, g, ValLat.eq_of_le_of_val_le (f.1.le g (.of_forall fun _ => ⟨0, Fm.familyRelation_self⟩)) (f.1.vv.trans_le (f.1.vv.ge.trans ((congrArg val p).ge.trans <|
        le_of_tendsto_of_tendsto' (cl_val _) (cl_val _) fun j => div_le_div_of_nonneg_right
          ((sub_length_mono ((F j).le_gr (S.a j) (h j))).trans_eq (length_graded_over_ring fun _ _ _ => rfl)) (Nat.cast_nonneg _)))), p⟩
    refine ⟨⟨f.1, fun c => (a c).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fil_rat fun c => ?_⟩
    obtain ⟨F, -, p, p₀⟩ := a c
    exact (ValLat.eq_of_le_of_val_le (p₀.ge.trans ((cl_mono (.of_forall fun j => (F j).le_gr (S.a j) (h j))).trans_eq (cl_gr (fun _ _ _ _ => rfl) p)))
      ((LengthPreservingMonotoneMap.hv _ _).trans (f.1.vv.trans f.1.vv.symm)).le).symm
  full_frobenius e' e r ψ ψ' u q h f := by
    obtain rfl : ψ' = fun j => (ψ j).comp (ex _ (r.e j)) := _root_.funext fun j => algHom_ext fun v => by rw [h, AlgHom.comp_apply, ex, aeval_X, map_pow]
    have g : FamilyClassCondition e' _ := fun c => let ⟨_, g⟩ := f.1 c; ⟨_, g.fr q⟩
    have v := fun c => ((val_op q).trans ((UltrafilterModuleSystem.value_step_copy (1 : Rg G r.ix)).trans (f.1.vv (c := c) (ψ := fun j => (ψ j).comp (ex _ (r.e j)))).symm)).le
    exact ⟨g.fu fun c => let ⟨_, a, p⟩ := f.2 c; ⟨_, a.fr q, (v c).trans_eq (congrArg _ p.symm)⟩,
      g.eq fun c => ⟨v c, let ⟨_, a, p⟩ := f.2 c; ⟨_, _, a.fr q, p.ge, .of_forall fun _ => ⟨0, Fm.familyRelation_self⟩⟩⟩⟩
end UltrafilterModuleSystem
theorem valueStatement_holds (hL : ModuleSystemLawsStatement) (hG : GenericModularStatement) (hP : DirectSumPiecesStatement) : ValStmt := fun b R G _ _ S H V _ _ =>
  ⟨UltrafilterModuleSystem.valLaws V (hL b R G S) (hG b R G S) (hP b R G S) H⟩

end JetModuleSystems
