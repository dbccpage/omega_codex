import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.SmallPolynomials
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ReadingsOnGrid
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShearsOfJets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.NodeJetData
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical JetModuleSystems.S Rc MumfordTateTateForms.AW Vl
open MvPolynomial hiding funext funext_iff map
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc Indep CoordinateRestriction₂)
open MumfordTateTateForms.AS (hd)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V σ : Type} [Fintype V] [Fintype σ]
  {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {j : ℕ}
open U (Hat IntegerVariableFamily IsUniformHatOf ae_all ae_lev)
open TE
section
variable {m : ℕ} [NeZero m] {t : ℝ} {E : σ → NameSampleSpace → ZMod m} {X Y : σ → NameSampleSpace → ℤ} {I I' : Finset Name} (h : Hat t E X)
include h
theorem hat_off (a : ∀ α, DependsOn (X α) (I : Set Name)) (d : Disjoint I I') :
    ∃ (E' : σ → NameSampleSpace → ZMod m) (U : Finset Name), Disjoint U I' ∧ DependsOn (fun ω α => E' α ω) (U : Set Name) ∧ Hat t E' X := by
  obtain ⟨U, u⟩ := h.1.1
  obtain ⟨g, J, o, x⟩ := JetTheory.exists_exchange_disjoint I' (U ∪ I)
  simp only [Finset.disjoint_union_right] at o
  refine ⟨fun α => variableMap₂ g (E α), U \ I' ∪ J, Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, o.1⟩, x.dependsOn (J := U \ I') (Finset.disjoint_union_right.2
    ⟨Finset.sdiff_disjoint, o.2.1.symm.mono_left Finset.sdiff_subset⟩) (u.mono (Finset.coe_subset.2 (by
      rw [Finset.sdiff_union_self_eq_union]; exact Finset.subset_union_left))), h.1.variableMap₃ g, fun α => ⟨(h.2 α).1, le_of_eq_of_le ?_ (h.2 α).2⟩⟩
  have e := JetTheory.Renaming.varMove_eq_of_disjoint x.renaming.1 (Finset.disjoint_union_left.2 ⟨d.symm, o.2.2⟩) (a α)
  rw [← JetModuleSystems.U.parts_lemma122 g (JetModuleSystems.U.JointlyUniform.row h.1 α).1 (Y := JetTheory.rs m (X α)) ((h.2 α).1.comp _), show variableMap₂ g (JetTheory.rs m (X α)) = JetTheory.rs m (variableMap₂ g (X α)) from rfl, e]
theorem hat_sub (a : DependsOn (fun ω α => E α ω) (I : Set Name)) (b : ∀ α, DependsOn (Y α) (I' : Set Name)) (d : Disjoint I I') :
    Hat t (fun α ω => (Y α ω : ZMod m) - E α ω) (fun α => Y α - X α) ∧ Indep (fun ω α => (Y α ω : ZMod m) - E α ω) (CoordinateRestriction₂ I') := by
  have := (JetTheory.indep_of_disjoint a (JetTheory.FiniteVariables.dependsOn_coordinateRestriction₃ I') d).shear h.1 fun z => Equiv.subLeft fun α => (Y α (extend I' z) : ZMod m)
  simp only [JetTheory.FiniteVariables.apply_extend_coordinateRestriction (b _)] at this
  exact ⟨⟨this.1, fun α => ⟨JetTheory.Vars.loc₂ ⟨_, b α⟩ (h.2 α).1 (· - ·), le_trans (JetTheory.Vars.prob_mono₄ fun ω => mt fun e => by simp [JetTheory.rs, e]) (h.2 α).2⟩⟩, this.2⟩
omit h in
theorem dep_inter {Γ : Type} {Z : NameSampleSpace → Γ} (a : DependsOn Z (I : Set Name)) (b : DependsOn Z (I' : Set Name)) : DependsOn Z ((I ∩ I' : Finset Name) : Set Name) := fun ω ω' e =>
  (a (y := fun n => if n ∈ I then ω n else ω' n) fun _ m => (if_pos m).symm).trans (b fun n m => by
    split_ifs with r; exacts [e n (Finset.mem_inter.2 ⟨r, m⟩), rfl])
end
variable (c) in
abbrev cols (j : ℕ) (ω : NameSampleSpace) (s : c.Co j) := c.ξ j s ω
variable (c) in
def nC (j : ℕ) : Finset Name := Finset.univ.image fun s : c.Co j => nm (c.μ s.1 j) (c.nc j s)
theorem cols_on : DependsOn (cols c j) (nC c j : Set Name) := fun _ _ h => funext fun s => by
  simp only [cols, Rc.ξ, iv, coord, h _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))]
theorem form_eq {ω ω'} (h : cols c j ω = cols c j ω') (u e) : Rc.form (c := c) j u e ω = Rc.form j u e ω' := Finset.sum_congr rfl fun y _ => congrArg _ (congrFun h y.2)
theorem taylorInt_congr {G G' : NameSampleSpace → σ → PolynomialsIn V} {ω ω'} (h : G ω = G' ω') (s x) : taylorCoeffAt₂ (k := k) G s x ω = taylorCoeffAt₂ G' s x ω' := by simp only [taylorCoeffAt₂, h]
variable {ι : ExponentialSizeIndexSets c.b} {G G' R : Nam V σ} {J : ℕ → Finset Name} (I : c.WindowInRange v)
abbrev Uu (ι : ExponentialSizeIndexSets c.b) := ∀ j, ι.ι j → c.LevelEntryIndex j → ℤ
abbrev JetSumCoefficients (ι : ExponentialSizeIndexSets c.b) (τ : Type) := ∀ j, ι.ι j → τ → c.LevelRowIndex j → ℤ
abbrev ColumnJetVector {τ : Type} (u : Uu ι) (e : JetSumCoefficients ι τ) : IntegerVariableFamily ι τ := fun j r x => Rc.form j (u j r) (e j r x)
abbrev NameJetVector (u : Uu ι) (e : JetSumCoefficients ι (TaylorIndex₂ k V σ)) (G : Nam V σ) (s : IntegerPointFamily V ι) : IntegerVariableFamily ι (TaylorIndex₂ k V σ) := fun j r x => Rc.form j (u j r) (e j r x) - taylorCoeffAt₂ (G j) (s j r) x
include I
theorem newG (g : c.Gd G) (p : Dep c J G) : ∀ᶠ j in c.UU, ∀ s 𝓘, Disjoint (J j) 𝓘 → (∃ E : _ → _ → ZMod (pw v (2 * k) j), Hat (c.lg j) E (taylorCoeffAt₂ (k := k) (G j) s) ∧
    Indep (fun ω α => E α ω) (CoordinateRestriction₂ 𝓘)) ∧ ∀ Y : _ → NameSampleSpace → ℤ, (∀ α, DependsOn (Y α) (𝓘 : Set Name)) → ∃ E : _ → _ → ZMod (pw v (2 * k) j),
      Hat (c.lg j) E (fun α => Y α - taylorCoeffAt₂ (k := k) (G j) s α) ∧ Indep (fun ω α => E α ω) (CoordinateRestriction₂ 𝓘) := by
  filter_upwards [(g.1 v I).hat I, p] with j h p s 𝓘 d
  obtain ⟨E, h⟩ := h s
  obtain ⟨E, U, d, o, h⟩ := hat_off h (fun α _ _ e => taylorInt_congr (p e) _ _) d
  exact ⟨⟨E, h, JetTheory.indep_of_disjoint o (JetTheory.FiniteVariables.dependsOn_coordinateRestriction₃ _) d⟩, fun Y y => ⟨_, hat_sub h o y d⟩⟩
theorem newX (g : c.Gd G) (p : Dep c J G) (f : c.Fr J (cols c)) (r : c.Fr J R) : ∀ᶠ j in c.UU, ∀ u (e : _ → _) s 𝓘, Disjoint (J j) 𝓘 → ∃ E : _ → _ → ZMod (pw v (2 * k) j),
    Hat (c.lg j) E (fun x => Rc.form (c := c) j u (e x) - taylorCoeffAt₂ (k := k) ((G + R) j) s x) ∧ Indep (fun ω α => E α ω) (CoordinateRestriction₂ 𝓘) := by
  filter_upwards [newG I g p, fr_two f r fun _ => Prod.mk] with j h ⟨U, o, d⟩ u e s 𝓘 d'
  obtain ⟨E, a, b⟩ := (h s (𝓘 ∪ U) (Finset.disjoint_union_right.2 ⟨d', d.symm⟩)).2 (fun x => Rc.form j u (e x) - taylorCoeffAt₂ (R j) s x) fun x _ _ z =>
    have z := o fun n m => z n (Finset.mem_union_right _ m)
    congrArg₂ (· - ·) (form_eq (congrArg Prod.fst z) _ _) (taylorInt_congr (congrArg Prod.snd z) _ _)
  refine ⟨E, ?_, b.mono (fun _ _ => id) fun _ _ z => funext fun n => congrFun z ⟨n, Finset.mem_union_left _ n.2⟩⟩
  convert a using 2 with x
  exact funext fun ω => by simp only [Pi.sub_apply, Pi.add_apply G R j, taylorCoeff_add]; ring
theorem hqX (g : c.Gd G) (p : Dep c J G) (f : c.Fr J (cols c)) (r : c.Fr J R) (u : Uu ι) (e s) : IntegerFamilyCondition v (NameJetVector u e (G + R) s) :=
  ae_all ((newX I g p f r).mono fun _ h _ => (h _ _ _ ∅ (by simp)).imp fun _ => And.left)
variable {τ : Type} [Fintype τ] {D D' : τ → ℕ} {X X' : IntegerVariableFamily ι τ}
theorem jetSum_neg (l : ∀ α, D α ≤ 2 * k) (h : IntegerFamilyCondition v X) (h' : IntegerFamilyCondition v X') (e : ∀ᶠ j in c.UU, ∀ r α ω, X' j r α ω = -X j r α ω) : zp v D X' = zp v D X := by
  obtain ⟨E, w⟩ := h.wh I
  have f : ∀ᶠ a in U.ae ι, U.JointlyUniform ((-E) a.1 a.2) ∧ zl D (-E) a.1 a.2 = zl D E a.1 a.2 := by
    filter_upwards [w.1, p7 I] with a g p
    have := (U.depthJetSum_laws (a := c.a₀ a.1) (b := c.sc 4 a.1) (c.𝒮 _ p).1).tri D _ 0 (-1) 0 g l fun _ _ n => (n rfl).elim
    simp only [Pi.neg_apply, Pi.one_apply, Units.val_neg, Units.val_one, neg_one_mul, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at this
    exact ⟨this.1, (U.scaledJetSum_eq_smul_comb p this.1).trans ((congrArg _ this.2).trans (U.scaledJetSum_eq_smul_comb p g).symm)⟩
  rw [integerPoint_eq_residuePoint I h w, integerPoint_eq_residuePoint I h' (E := -E) ⟨f.mono fun _ f => f.1, fun α => (w.2 α).two (w.2 α) (fun _ _ x _ => -x) (ae_all (e.mono fun j e r ω => by
    simp only [e, Pi.neg_apply, Int.cast_neg]; ring))⟩]
  exact jetPointAtPlace_eq_of_eventually_eq I (f.mono fun _ f _ => f.2)
theorem inner_eq_zero_of_indep (h : ∀ᶠ j in c.UU, ∀ r, ∃ E : (τ → NameSampleSpace → ZMod (pw v (2 * k) j)) × (τ → NameSampleSpace → ZMod (pw v (2 * k) j)), Hat (c.lg j) E.1 (X j r) ∧ Hat (c.lg j) E.2 (X' j r) ∧
    Indep (fun ω α => E.1 α ω) fun ω α => E.2 α ω) : ip (zp v D X) (zp v D' X') = 0 := by
  obtain ⟨E, e⟩ := ae_choose (Γ := fun j => (τ → NameSampleSpace → ZMod (pw v (2 * k) j)) × (τ → NameSampleSpace → ZMod (pw v (2 * k) j))) (P := fun a E => Hat (c.lg a.1) E.1 (X a.1 a.2) ∧
    Hat (c.lg a.1) E.2 (X' a.1 a.2) ∧ Indep (fun ω α => E.1 α ω) fun ω α => E.2 α ω) (ae_all h)
  rw [integerPoint_eq_residuePoint I (e.mono fun _ e => ⟨_, e.1⟩) (E := fun j r => (E j r).1) (.of I.sc (e.mono fun _ e => e.1)),
    integerPoint_eq_residuePoint I (e.mono fun _ e => ⟨_, e.2.1⟩) (E := fun j r => (E j r).2) (.of I.sc (e.mono fun _ e => e.2.1))]
  exact orth (Z := tup fun j r => (E j r).2) (e.mono fun _ e => e.2.2) _ (jetPoint_mem_firstJetSet I) _ (subset_of_funOf (fun _ _ _ _ => id) (jetPoint_mem_firstJetSet I))
variable {u : Uu ι} {e : JetSumCoefficients ι (TaylorIndex₂ k V σ)} {s : IntegerPointFamily V ι} {δ : TaylorIndex₂ k V σ → ℕ}
theorem rename_jetSum_eq (h : IntegerFamilyCondition v (NameJetVector u e G s)) (h' : IntegerFamilyCondition v (NameJetVector u e G' s)) {g} (a : c.AlmostEverywhereEqual (vm g G) G') (b : ∀ᶠ j in c.UU, vm g (cols c) j = cols c j) :
    (c.pl v).S.ren g (zp v δ (NameJetVector u e G s)) = zp v δ (NameJetVector u e G' s) := rename_integerPoint_eq_of_nearlyEq I h h' g (.refl _) (fun α _ => ⟨α, rfl⟩) (nearlyEq_of_prob_ne_small I fun x ε p => by
  filter_upwards [h, h', ae_lev ((a ε p).and b)] with y ⟨_, h⟩ ⟨_, h'⟩ a
  exact ⟨(h.2 x).1.variableMap₅ _, (h'.2 x).1, le_trans (JetTheory.Vars.prob_mono₄ fun ω => mt fun z => congrArg₂ (· - ·) (form_eq (congrFun a.2 ω) _ _) (taylorInt_congr z _ _)) a.1.2.2⟩)
theorem jetSum_box_identities (l : ∀ x, δ x ≤ 2 * k) (g : c.Gd G) (p : Dep c J G) (f : c.Fr J (cols c)) (h : IntegerFamilyCondition v (ColumnJetVector u e)) :
    zp v δ (NameJetVector u e G s) ⊞₂ zp v δ (ColumnJetVector u e) = zp v δ (Vsn G s) ⊞₂ zp v δ (ColumnJetVector u e) ∧ zp v δ (NameJetVector u e G s) ⊞₂ zp v δ (Vsn G s) = zp v δ (ColumnJetVector u e) ⊞₂ zp v δ (Vsn G s) := by
  have x : ∀ e, IntegerFamilyCondition v (NameJetVector u e G s) := fun e => add_zero G ▸ hqX I g p f (R := 0) (.of_forall fun _ => ⟨∅, fun _ _ _ => rfl, by simp⟩) u e s
  have z : ∀ j r α ω, NameJetVector u 0 G s j r α ω = -Vsn G s j r α ω := fun _ _ _ _ => by simp [Rc.form]
  have i : ∀ᶠ a in U.ae ι, Indep (fun ω α => ColumnJetVector u e a.1 a.2 α ω) fun ω α => Vsn G s a.1 a.2 α ω := ae_all ((p.and f).mono fun j ⟨p, _, o, d⟩ r =>
    JetTheory.indep_of_disjoint (fun _ _ z => funext fun _ => form_eq (o z) _ _) (fun _ _ z => funext fun _ => taylorInt_congr (p z) _ _) d)
  have o : ∀ {R : Type} [Ring R] (α γ : TaylorIndex₂ k V σ), (1 : Matrix _ _ R) α γ ≠ 0 → δ α ≤ δ γ := fun α γ n => (congrArg δ (of_not_not fun r => n (one_apply_ne r))).le
  refine ⟨?_, To.integerPoint_box_shear I h (g.hq I s) (x e) (Sum.forall.2 ⟨l, l⟩) (i.mono fun _ i => i.symm) (fun _ _ => -1) (.of_forall fun _ α =>
    ⟨fun γ n => o α γ (neg_ne_zero.1 n), fun _ ω => by simp [one_apply, sub_eq_add_neg]⟩)⟩
  rw [← jetSum_neg I l (g.hq I s) (x 0) (.of_forall z)]
  exact To.integerPoint_box_shear I (x 0) h (x e) (Sum.forall.2 ⟨l, l⟩) (i.mono fun _ i => i.mono (fun _ _ => id) fun _ _ r => funext fun α => by rw [z, z]; exact congrArg _ (congrFun r α)) (fun _ _ => 1)
    (.of_forall fun _ α => ⟨o α, fun _ ω => by rw [z]; simp [one_apply, sub_eq_neg_add]⟩)
theorem offX {G'' : Nam V σ} (h : ∀ᶠ j in c.UU, ∀ r, ∃ E : _ → _ → ZMod (pw v (2 * k) j), Hat (c.lg j) E (NameJetVector u e (G + G'') s j r)) (g : c.Gd G') (p : Dep c J G')
    (f : c.Fr J (cols c)) (a : c.Fr J G) (b : c.Fr J G'') : ip (zp v δ (NameJetVector u e (G + G') s)) (zp v δ (NameJetVector u e (G + G'') s)) = 0 := inner_eq_zero_of_indep I (by
  filter_upwards [h, newX I g p f a, fr_two f (fr_two a b fun _ => (· + ·)) fun _ => Prod.mk] with j h n ⟨U, o, d⟩ r
  obtain ⟨E, h⟩ := h r
  obtain ⟨E, U', d, o, h⟩ := hat_off h (fun x _ _ z => congrArg₂ (· - ·) (form_eq (congrArg Prod.fst (o z)) _ _) (taylorInt_congr (congrArg Prod.snd (o z)) _ _)) d
  obtain ⟨E', h', i⟩ := n (u j r) (e j r) (s j r) U' d.symm
  exact ⟨(E', E), add_comm G' G ▸ h', h, i.mono (fun _ _ => id) (JetTheory.FreshCopies.funOf_coordinateRestriction₂ o)⟩)

end TranscendenceDegreeOne.E.NodeJetData
