import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.SignSplitting

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Sy
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx Rc Lf TE
open NodeJetData (cols nC cols_on form_eq inv_op adm0 mod_red)
open JetTheory (NameSampleSpace Ren nm)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {e : BoxSides c.b c.V} {v : Win c.F} {T : Mat (fun _ => ℤ) c.Fx c.Fx} {r : ℕ → Ren} {N : c.PartialDegreeName c.V c.σU} {N' : ℕ → ℕ}
theorem rw_inj : ∀ᶠ j in c.UU, Function.Injective (Cx.rw (c := c) 0 j) :=
  (c.J_top.eventually_gt_atTop (Finset.univ.sup fun x : c.V → Fin (2 * k) => lex x)).mono fun j h x y z => by
    have b : ∀ x : c.V → Fin (2 * k), lex x % c.J j = lex x := fun x => Nat.mod_eq_of_lt ((Finset.le_sup (f := fun x : c.V → Fin (2 * k) => lex x) (Finset.mem_univ x)).trans_lt h)
    have := congrArg (fun w => (w.2 : ℕ)) z
    simp only [Cx.rw, zero_mul, zero_add, Fin.val_ofNat, b] at this
    exact Prod.ext (Subtype.ext (congrArg Prod.fst z)) (Vl.lex_inj.1 this)
theorem column_names_subset_base (j) : nC c.toRc j ⊆ c.Base j := Finset.subset_union_right
theorem eventually_rename_columns_eq (h : c.KeepsNames (nC c.toRc) r) : ∀ᶠ j in c.UU, vm r (cols c.toRc) j = cols c.toRc j := rename_eq_of_keeps h (.of_forall fun _ => cols_on)
theorem ae_kp (h : c.KeepsNames N.I r) : c.AlmostEverywhereEqual (vm r N.G) N.G := ae_eq ((rename_eq_of_keeps h (.of_forall N.dep)).mono fun j z => ⟨z ▸ ⟨_, N.dep j⟩, z⟩)
theorem pi_preserves (d : c.DisjointNames N.I (Base (c := c))) (h : ∀ j, (c.AffineMapsAtLevel j)ˣ) : c.KeepsNames N.I (fun j => c.π j (h j)) ∧ c.KeepsNames (nC c.toRc) fun j => c.π j (h j) :=
  ⟨d.mono fun j d ω a m => (c.π_eq j _ ω).2 a fun y z => Finset.disjoint_left.1 d m (z ▸ Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ y)))), .of_forall fun j ω a m => (c.π_eq j _ ω).2 a fun y z =>
      let ⟨_, _, w⟩ := Finset.mem_image.1 m; c.nl_ne_nc j _ _ (congrArg Prod.snd (w.trans z)).symm⟩
theorem rename_vectorPoint_eq_self {ι : ExponentialSizeIndexSets c.b} {τ : Type} [Fintype τ] {D : τ → ℕ} {W : ∀ j, ι.ι j → τ → NameSampleSpace → ℤ} (I : c.WindowInRange v) (h : Rc.IntegerFamilyCondition v W)
    (b : ∀ᶠ j in c.UU, ∀ s x, JetTheory.variableMap₂ (r j) (W j s x) = W j s x) : (c.pl v).S.ren r (zp v D W) = zp v D W :=
  rename_integerPoint_eq_of_nearlyEq I h h r (.refl _) (fun α _ => ⟨α, rfl⟩) (nearlyEq_of_prob_ne_small I fun x ε p => by
    filter_upwards [h, U.ae_lev b] with y ⟨_, h⟩ a
    exact ⟨(h.2 x).1.variableMap₅ _, (h.2 x).1, (JetTheory.FiniteVariables.prob_eq_zero_of_forall_not fun ω => not_not.2 (congrFun (a y.2 x) ω)).trans_le p.le⟩)
theorem rename_fixes_point {ρ a a₀ q x} (P : NodeJetData.Pt v ρ N a a₀ q x) (o) (b : ∀ᶠ j in c.UU, vm r (cols c.toRc) j = cols c.toRc j) : (NodeModuleSystem v).ren r (XX v ρ a o) = XX v ρ a o := by
  obtain ⟨η, p, t⟩ := inv_op (c.pl v).S P.jq
  have f := rename_vectorPoint_eq_self (r := r) (D := dw k o) (ι := WindowMonomialIndex v) (W := fun j s α => Rc.form j (Rc.node v j s) (c.sg ρ j α) + (0 : ℕ → TaylorIndex₂ k c.V c.σU → NameSampleSpace → ℤ) j α) P.I (P.R _ adm0).hat
    (b.mono fun j a s x => funext fun ω => congrArg (· + (0 : ℤ)) (form_eq (congrFun a ω) _ _))
  have : (c.pl v).S.ren r (nz v (dw k o) (c.sg ρ) 0) = nz v (dw k o) (c.sg ρ) 0 := by rw [NodeJetData.nz_eq, NodeJetData.nodeValuePoint, NodeJetData.jetBlockAux, t, Sys.rename_operator_comm _ _ _ p, f]
  exact (renaming_copy_lift (S := NodeModuleSystem v) _ _).trans (congrArg _ this)
theorem fix_co {κ : ThinCarrierChartShear N' v} (t : κ.ThinCarrierOverSide e) {x} (P : NodeJetData.Pt v (Cx.rw 0) N t.a e t.q x) (d : c.DisjointNames N.I (Base (c := c))) (u : IntegralMatrixCondition T) (a : c.AlmostEverywhereEqual (vm r N.G) N.G)
    (b : c.KeepsNames (Base (c := c)) r) (f : sy _ _ T r (NodeModuleSystem v) (dq v t.a κ.T t.x) = dq v t.a κ.T t.x) : ∀ z ∈ t.co N, sy _ _ T r (NodeModuleSystem v) z = z := by
  have b := eventually_rename_columns_eq (b.mono fun j b ω a m => b ω a (column_names_subset_base j m))
  have s : ∀ i y, sy _ _ T r (NodeModuleSystem v) y = y → sy _ _ T r (NodeModuleSystem v) (sw v t.a i y) = sw v t.a i y := fun i y h => (u.op (fun j => ⟨_ ⊗ₖ (1 ⊗ₖ 1), fun y x => by
    simp only [kroneckerMap_apply, one_apply (i := y.1.1.1), ite_mul, one_mul, zero_mul, mul_assoc]; rfl⟩) y).trans (congrArg _ h)
  have i := u.iso (S := NodeModuleSystem v) (M := Cx.P v) (e := t.a) (r := r)
  refine HadamardCones.co_le (K := {z | sy _ _ T r (NodeModuleSystem v) z = z}) (isClosed_eq i.1.continuous continuous_id)
    ⟨i.zero, fun _ _ h => (i.smul _ _).trans (congrArg _ h), fun _ h _ h' => (i.box _ _).trans (congrArg₂ _ h h')⟩ ?_
  rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
  · exact s m _ ((i.box _ _).trans (congrArg₂ _ f ((u.gt (fun _ => rfl) t.ch.2.1 _).trans (congrArg _
      (u.wid (fun h => rename_fixes_point P _ (eventually_rename_columns_eq (pi_preserves d h).2)) (rename_fixes_point P _ b))))))
  · exact s m _ (u.wid (fun h => P.rename_nodes_eq_self (ae_kp (pi_preserves d h).1) (eventually_rename_columns_eq (pi_preserves d h).2)) (P.rename_nodes_eq_self a b))
theorem ex_inj {M : ExponentialSizeIndexSets c.b} : Function.Injective (Cx.ex (NodeModuleSystem v) e M) := (op_inj (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := NodeModuleSystem v) (ι := (c.SideAuxiliaryType (one c.b) e).mul M) (κ := c.SideAuxiliaryType M e)
  fun _ => exE _ _ _ _)).comp ((lw _).cp_iso _).1.injective
theorem r1 {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ι} (y : S.X ι) : S.ren 1 y = y := (lw _).rename_one₂ _ (.of_forall fun _ => rfl) _
theorem symmetry_permutation_eq {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {M} (h : ∀ j, c.AffineMapsAtLevel j) (y) : sy M e (fun j => c.pm ℤ (h j)) 1 S y =
    o₂ S e (ι := c.Fx.mul M) (κ := c.Fx.mul M) (fun j => c.pm (R j) (h j) ⊗ₖ (1 : Matrix (M.ι j) (M.ι j) (R j))) y := by
  have := fun j => permutationMatrix_map (Int.castRingHom (R j)) (h j)
  simp only [Int.coe_castRingHom] at this
  simp only [sy, r1, k1, this]
theorem reduction_symmetry_eq_of_lift_fixed {a q u} (L : Lift v a e q) (p : IntegralMatrixCondition T) (F : sy _ _ T r (NodeModuleSystem v) (lf v a e q u) = lf v a e q u) : c.red v (sy _ _ T r c.S u) = c.red v u := by
  obtain ⟨i, b, d, -⟩ := L.iso (FrameProductIndex v)
  refine ex_inj (M := Cx.P v) (i.1.injective ?_)
  rw [p.red, p.ex, sy, d _ _ _ (qi1 (S := NodeModuleSystem v) p.q _), b]
  exact F
theorem low (z : ∀ᶠ j in c.UU, c.Q₀ j ^ 18 ≤ c.Q j) : c.most ≤ Most c.b c.F (c.hb (c.Q₀ ^ 2 * c.τ ^ 4)) := placeFilter_le_most_bound 1 (.of_forall fun _ => le_rfl) (by
  filter_upwards [z, c.apart 5, c.num] with j z a b
  have := a.2.1.trans ((Nat.le_self_pow (by have := c.E_pos; omega) _).trans b.2.2.1.1)
  refine le_trans ?_ (z.trans_eq (one_mul _).symm)
  calc _ = c.Q₀ j ^ 2 * c.τ j ^ 5 := by simp only [Pi.mul_apply, Pi.pow_apply]; ring
    _ ≤ c.Q₀ j ^ 3 := Nat.mul_le_mul_left _ this
    _ ≤ _ := (Nat.le_self_pow (n := 6) (by omega) _).trans_eq (by ring))
def AtV (N : c.PartialDegreeName c.V c.σU) (N' : ℕ → ℕ) (e : BoxSides c.b c.V) : Prop := AtQ (c := c) N' e fun {v κ} t => Deep v t.a (Uz δ) κ.T (dq v t.a κ.T t.x) ∧ CarrierChartLaws t (dq v t.a κ.T t.x) ∧ Lift v t.a e t.q ∧
  ∃ x, NodeJetData.Pt v (Cx.rw 0) N t.a e t.q x
theorem key {u : X₁ e} (G : c.Deg) (z : ∀ᶠ j in c.UU, c.Q₀ j ^ 18 ≤ c.Q j) (o : c.DisjointNames N.I (Base (c := c))) (X : AtV N N' e) (q : IsLowInTestPointCone N' N u) (p : IntegralMatrixCondition T) (a : c.AlmostEverywhereEqual (vm r N.G) N.G)
    (b : c.KeepsNames (Base (c := c)) r) (f : ∀ v (κ : ThinCarrierChartShear N' v) (t : κ.ThinCarrierOverSide e) d, Spl (NodeModuleSystem v) t.a d → CarrierChartLaws t d → sy _ _ T 1 (NodeModuleSystem v) d = d) : sy _ _ T r c.S u = u := by
  have m : u ∈ c.BoundedElements₂ (c.Q₀ ^ 2 * c.τ ^ 4) (c.SideAuxiliaryType (one c.b) e) := q.1.2
  obtain ⟨v, dv, ⟨X, q⟩, s⟩ := (Frequently.and_eventually G ((Eventually.and X q.2).and (red_iso (low z) (p.mem (M := one c.b) (e := e) (r := r) m) m))).exists
  obtain ⟨κ, t, q⟩ := q dv
  obtain ⟨D, X, L, x, P⟩ := X dv κ t
  have F : sy _ _ T r (NodeModuleSystem v) (dq v t.a κ.T t.x) = dq v t.a κ.T t.x := (congrArg (o₂ _ _ _) ((D.st.2.2 r b).trans (r1 _).symm)).trans (f v κ t _ D.st.2.1 X)
  exact dist_eq_zero.1 (s.symm.trans (dist_eq_zero.2 (reduction_symmetry_eq_of_lift_fixed L p (fix_co t P o p a b F _ q))))
theorem _root_.TranscendenceDegreeOne.E.local_symmetry_of_regular_deep_lift (hR : RegisterStatement) (hD : DeepLevelStatement) (hL : NodeLiftStatement) : TieOverFieldSymmetryStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [hR k A dg 𝒮 𝒮₁, hD k A dg 𝒮 𝒮₁, hL k A dg 𝒮 𝒮₁] with C hR hD hL K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e G o _ z N' y u I X q
  have M : c.Nms c.V := Rc.nms
  have X : AtV N N' e := by
    filter_upwards [(hR _ _ _ c.toRc e₁ e₂ e₃ e₄).2, hD _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅, (hL _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅).1, most_in, I.2.2, X] with v R D L i w X dv κ t
    exact ⟨D dv _ _ _ _ _ _ _ (Uz δ) _ _ _ t.hi.1 ⟨Nat.le_succ _, Nat.le_mul_of_pos_left _ two_pos⟩ κ.ok.1 κ.ok.2.1 κ.ok.2.2.1 κ.ok.2.2.2.1 κ.ok.2.2.2.2 t.hi.2 t.ch.1,
      X dv κ t, L dv _ _ _ t.hi.1, c.red v y, ⟨i, t.hi.1, (R _ _ 0 rw_inj adm0).qi⟩, M, rw_inj,
      o.1.mono fun j o s m => Finset.disjoint_left.1 o m (column_names_subset_base j (Finset.mem_image_of_mem _ (Finset.mem_univ s))), fun f => R _ _ f rw_inj, mod_red (c.g.r.D v) I.2.1, w⟩
  have key := fun T r => key (T := T) (r := r) G (z.mono fun _ => And.right) o.1 X q
  have k1 : ∀ I, c.KeepsNames I 1 := fun _ => .of_forall fun _ _ _ _ => rfl
  refine ⟨spl_of fun s => key _ _ (sign_matrix_unimodular s) (ae_kp (k1 _)) (k1 _) fun _ _ _ _ D _ => sign_symmetry_splitting _ (sign_matrix_unimodular s).b D,
    fun h a => (symmetry_permutation_eq _ _).symm.trans (key _ _ (permutation_matrix_unimodular fun j => (h j).1) (ae_kp (k1 _)) (k1 _) fun v _ _ _ _ D => (symmetry_permutation_eq _ _).trans (D.kk h a)),
    fun r a b => (symmetry_one_eq_rename _).symm.trans (key _ _ integralMatrixCondition_one (ae_kp a) b fun _ _ _ _ _ _ => (symmetry_one_eq_rename _).trans (r1 _)), fun R f a => (symmetry_one_eq_rename _).symm.trans (key _ _ integralMatrixCondition_one
      (ae_of a ((M.wr N R f).mono fun j w => ?_)) (keeps_of_on_of_disjoint (M.add N R R f f).1 o.1) fun _ _ _ _ _ _ => (symmetry_one_eq_rename _).trans (r1 _))⟩
  exact have l : JetTheory.Loc _ := ⟨_, N.dep j⟩; ⟨l.variableMap₅ _, l, w⟩

end TranscendenceDegreeOne.E.Sy
