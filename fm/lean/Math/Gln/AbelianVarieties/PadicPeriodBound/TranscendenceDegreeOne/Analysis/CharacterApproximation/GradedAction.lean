import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.Defs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG E.Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F}
variable {s D : ℕ → ℕ} {e : BoxSides c.b c.V}
theorem I_mem_range_algebraMap (c : Cx A Φ K l k δ Ax) : Complex.I ∈ (algebraMap K ℂ).range := ⟨⟨_, K.pow_mem c.std.2.2.2.1 (4 * l : ℕ)⟩, by
  have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.std.1.ne_zero
  change MumfordTateTateForms.ee _ ^ ((4 * l : ℕ) : ℤ) = _
  rw [zpow_natCast, MumfordTateTateForms.ee, ← Complex.exp_nat_mul]; refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I; push_cast; field_simp; ring⟩
theorem kronecker_one_apply_eq_jetMatrix {ι Γ S : Type} [CommRing S] {e : Fin n → ℕ} [DecidableEq Γ] {_ : DecidableEq (Γ × ExponentBox₅ e)} (t : Matrix ι ι S) (a σ a' σ' y w) :
    (t ⊗ₖ (1 : Matrix (Γ × ExponentBox₅ e) (Γ × ExponentBox₅ e) S)) (a, σ, y) (a', σ', w) = jm e (.C (t a a' * (1 : Matrix Γ Γ S) σ σ')) y w := by
  rw [show jm _ _ = _ from jetHom_C _ _]; by_cases p : σ = σ' <;> by_cases q : y = w <;> simp [one_apply, p, q]
theorem characterJet_op_value_eq {z : Φ.T} (d : JD c z 0) {o : BoxSides c.b (Fin n)} {ι : ExponentialSizeIndexSets c.b} {y : c.S.X ((ι.mul c.β).mul e.ix)} {w} (V : c.bk.Val (d.mo o) y w) (a) : c.S.op (uJ ι o a) w = w := by
  have := (mapsIntoStatement_holds _ _ _ c.S).eq _ _ _ 1 (uJ ι o a) (c.bk.hom _ _ _ _ _ V V) (.of_forall fun j => ⟨rfl, _, ?_, rfl⟩) nearlyInvertible_characterJet le_rfl
  · rwa [(moduleSystemLawsStatement_holds _ _ _ c.S).rename_one₂ 1 (.of_forall fun _ => rfl)] at this
  intro f
  change _ * via (jH (o.e j)) (d.Λ j f) = via (jH (o.e j)) (d.Λ j f) * _
  rw [show jm _ _ = jH _ _ from rfl, ← via_smul, ← via_mul, ← via_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem und_key (J : c.Jets) {z : Φ.T} (hz : z ∈ c.Z) (d : JD c z 0) (x : OrderAndTileCount c.b) (t : Fil e (x.O n)) {ι : ExponentialSizeIndexSets c.b} {y : c.S.X ((ι.mul c.β).mul e.ix)} {w}
    (V : c.bk.Val (d.mo (x.O n)) y w) {T₀ T : Mat c.cov.S ι ι} (r₀ : ∃ θ, Rep e T₀ θ) (r : ∃ θ, Rep e T θ) (p : @Function.invFun _ _ ⟨0⟩ (mv e T₀) (mv e T y) = y)
    (a : ℕ → Fin n → ℕ) (k : c.S.AsymptoticMatrixCondition (ι := x.I₀ n ι c.Gx) (κ := x.I₀ n ι c.Gx) fun j => onM (d.mo _) T j * uJ _ _ a j) :
    o₁ c.S (ι := x.I₀ n ι c.Gx) (κ := x.I₀ n ι c.Gx) (x.q n).ix (fun j => onM (d.mo _) T j * uJ _ _ a j) (x.gz c.S w) = x.gz c.S (c.S.op (onM (d.mo _) T₀) w) := by
  have L := moduleSystemLawsStatement_holds _ _ _ c.S
  have jt := (J.jet d (x.O n)).1
  obtain ⟨θ, r⟩ := r
  have r₀ := epsilon_spec r₀
  have e₁ : mv e T₀ y = mv e T y := (congrArg _ p.symm).trans (@Function.invFun_eq _ _ ⟨0⟩ _ _ ((L.op_iso _ r₀.2.1).2 _))
  have e₂ := dist_le_zero.1 ((c.bk.lip _ _ _ _ _ ((J.rep z hz _ e _ _ jt t _ _ r₀).2 _ _ V).2 ((J.rep z hz _ e _ _ jt t _ _ r).2 _ _ V).2).1.trans_eq (dist_eq_zero.2 e₁))
  have k : c.S.AsymptoticMatrixCondition (onM (d.mo (x.o n)) T) := (L.quasiIso_of_mul _ _ (ExponentialSizeIndexSets.Sim.refl _) k).1
  have s₁ := OrderAndTileCount.tileMap_op (t := x) (θ := onM (d.mo (x.O n)) T) (fun j a σ a' σ' => ⟨d.Λ j (T j a a') σ σ', fun _ _ => rfl, fun _ _ => rfl⟩) k w
  have s₂ := OrderAndTileCount.tileMap_op (t := x) (θ := uJ ι (x.O n) a) (θ₀ := uJ ι (x.o n) a) (fun j b σ b' σ' => ⟨.C ((1 : Matrix _ _ K) b b' * (1 : Matrix _ _ K) σ σ') *
    ∏ i, (1 + MvPowerSeries.X i) ^ a j i, fun _ _ => by simp [uJ, jm, mul_assoc], fun _ _ => by simp [uJ, jm, mul_assoc]⟩) nearlyInvertible_characterJet w
  rw [characterJet_op_value_eq d V a] at s₂
  refine Eq.trans ?_ (((L.op_mul _ _ (k.kron1 _) (nearlyInvertible_characterJet.kron1 _) _).trans (congrArg _ s₂.symm)).trans (s₁.symm.trans (congrArg _ e₂.symm)))
  simp only [← mul_kronecker_mul, mul_one, o₁]
theorem underlying_act_fixes (J : c.Jets) {z : Φ.T} (hz : z ∈ c.Z) (d : JD c z 0) (x : OrderAndTileCount c.b) (t : Fil e (x.O n)) {ι : ExponentialSizeIndexSets c.b} {y : c.S.X ((ι.mul c.β).mul e.ix)} {w}
    (V : c.bk.Val (d.mo (x.O n)) y w) {κ : Type} [Fintype κ] {T : (ℕ → κ → ℕ) → Mat c.cov.S ι ι} (i : ∀ a j, T (fun _ => a j) j = T a j)
    (rp : ∀ a, (∀ j k, a j k ≤ D j) → (∃ θ, Rep e (T a) θ) ∧ @Function.invFun _ _ ⟨0⟩ (mv e (T 0)) (mv e (T a) y) = y) {et r} (E : ScalePairCondition (c := c) et r) (o : Bud c.b et)
    {R s : ComplexMatrixFamily (x.I₀ n ι c.Gx) (x.I₀ n ι c.Gx)} (X : QuotientPolynomialApproximation (algebraMap K ℂ) et r R s (τ := κ ⊕ Fin n) D
      fun j a => onM (d.mo _) (T fun _ => a ∘ .inl) j * uJ _ _ (fun _ => a ∘ .inr) j) (tR : Tame et R) (ts : Tame et s) {u}
    (hu : u = E.act (ι := x.I₁ n ι c.Gx) (κ := x.I₁ n ι c.Gx) (fun j => R j ⊗ₖ (1 : Matrix ((x.q n).ix.ι j) ((x.q n).ix.ι j) ℂ)) (E.red (x.gz c.S w))) :
    E.act (ι := x.I₁ n ι c.Gx) (κ := x.I₁ n ι c.Gx) (fun j => s j ⊗ₖ (1 : Matrix ((x.q n).ix.ι j) ((x.q n).ix.ι j) ℂ)) u = u := by
  have key := fun (a : ℕ → κ ⊕ Fin n → ℕ) (b : ∀ j k, a j k ≤ D j) => und_key J hz d x t V (T := fun j => T (fun _ => a j ∘ .inl) j) (rp 0 fun _ _ => Nat.zero_le _).1
    (funext (i fun j => a j ∘ .inl) ▸ (rp _ fun j _ => b j _).1) (funext (i fun j => a j ∘ .inl) ▸ (rp _ fun j _ => b j _).2) (fun j => a j ∘ .inr) (X.qi b)
  rw [hu]
  exact (X.kron _).fix E (fun j => (one_le_pow₀ (c.b.ge j)).trans (o j)) (tR.kron _) (ts.kron _) _ fun a b => (key a b).trans (key (fun _ => 0) fun _ _ => Nat.zero_le _).symm
theorem shear_unimodular_of_scale (x : Scl v s D) {m : SignedMove} (o : m.IsAdmissibleMove δ) {μ : ℕ → ℕ} (l : Le' (c := c) 4 (μ ·) (D ·)) (s) : IntegralMapPairCondition (c := c) (shE m fun j => Φ.E⁻¹ *ᵥ Pi.single s (μ j : ℤ)) := by
  convert shear_unimodular_of_eventually_le (c := c) o (Φ.E⁻¹ *ᵥ Pi.single s 1) (μ := μ) ((l.and x.num).mono fun j a =>
    ((Nat.le_mul_of_pos_right _ (pow_pos a.2.2.2.2.2.1 4)).trans (by have := a.1; beta_reduce at this; exact_mod_cast this)).trans a.2.2.2.2.1) using 3
  rw [← mulVec_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
theorem und (J : c.Jets) (H : c.Chr) (i : c.WindowInRange v) (t : Thin v e s) (T : SideOperationFacts v e s 0) (x : Scl v s D) (h' : Le' (c := c) 4 (D ·) (s ·)) : Nonempty (Und v e D) := by
  obtain ⟨z, hz⟩ := c.Z_finite_nonempty_le.2.1
  obtain ⟨d⟩ := J.ex z hz 0
  obtain ⟨E⟩ : Nonempty (ScalePairCondition (c := c) x.et x.r) := one_complex_place _ _ _ _ _ c.g.m c.g.hK _ _ _ (I_mem_range_algebraMap c) x.ok.1 x.ok.2.1 x.ok.2.2
  have L := moduleSystemLawsStatement_holds _ _ _ c.S
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := x.nums
  let ν := c.Gx.mul (x.t.o n).ix
  let q := (x.t.q n).ix
  have jt := (J.jet d (x.t.O n)).1
  have tr := (J.tame v i z hz _ _ _ n₁ n₂ (n₃ 1 (by omega)) x.ok.1).2.2.1
  have tR := tr.kron q
  let vl : c.S.X (c.SideAuxiliaryType (P v) e) → c.S.X (x.t.I n (FrameProductIndex v) c.Gx) := fun y => @epsilon _ ⟨0⟩ (c.bk.Val (d.mo _) y)
  have V : ∀ {y}, Fam e y → c.bk.Val (d.mo _) y (vl y) := fun {y} f => let ⟨_, _, a, _⟩ := J.val z hz _ e _ _ jt (x.fil t) y y f f; epsilon_spec ⟨_, a⟩
  have U : ∀ {y w w'}, c.bk.Val (ι := FrameProductIndex v) (e := e) (d.mo (x.t.O n)) y w → c.bk.Val (d.mo _) y w' → w = w' := fun a b =>
    dist_le_zero.1 ((c.bk.lip _ _ _ _ _ a b).1.trans_eq (dist_self _))
  have U' : ∀ {y w}, c.bk.Val (d.mo _) y w → vl y = w := fun a => U (V (c.bk.into _ _ _ a).1) a
  let F := fun w : c.S.X (x.t.I n (FrameProductIndex v) c.Gx) => E.act (ι := x.t.I₁ n (FrameProductIndex v) c.Gx) (κ := x.t.I₁ n (FrameProductIndex v) c.Gx)
    (fun j => rd v z _ j ⊗ₖ (1 : Matrix (q.ι j) (q.ι j) ℂ)) (E.red (x.t.gz c.S w))
  have sF : JetModuleSystems.Sh F := (JetModuleSystems.Sh.of (E.act_iso _ tR).1).comp (JetModuleSystems.Sh.comp ⟨(E.red_lip _).1, fun w => ((E.red_lip _).2 w).1, fun a w => ((E.red_lip _).2 w).2 a⟩ OrderAndTileCount.tileGrid_shift_property)
  let B : c.IntegralMapPair → ComplexMatrixFamily (x.t.I₁ n (FrameProductIndex v) c.Gx) (x.t.I₁ n (FrameProductIndex v) c.Gx) := fun h j => (both v ℂ h j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ)) ⊗ₖ (1 : Matrix (q.ι j) (q.ι j) ℂ)
  have tB : ∀ {h}, IntegralMapPairCondition h → Tame x.et (B h) := fun u => ((J.both v i _ u).2.1 _ _ E ν (n₃ 3 le_rfl) n₄).kron q
  have aB : ∀ {h}, IntegralMapPairCondition h → ∀ w, E.act (B h) (E.red w) = E.red (o₁ c.S (ι := (FrameProductIndex v).mul ν) (κ := (FrameProductIndex v).mul ν) q (fun j => both v K h j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) K)) w) :=
    fun u => (E.act_red (tB u) (.of_up (.of_forall fun j => by
      rw [kronecker_one_map_complex, kronecker_one_map_complex, both_map_algebraMap, sub_self]; simpa using Rel.of_rank (0 : Matrix ((x.t.I₁ n (FrameProductIndex v) c.Gx).ι j) _ ℂ) 1 _))).2
  have cp : ∀ {ι ν : ExponentialSizeIndexSets c.b} {θ : Mat (fun _ => K) ι ι} w, c.S.AsymptoticMatrixCondition θ → o₁ c.S ν θ (c.S.cp 1 w) = c.S.cp 1 (c.S.op θ w) := fun w a =>
    L.copies_operator_compat 1 1 _ _ a PeriodBoundConeSystems.IsQuasiIsomorphism₂.one (.of_forall fun _ _ _ _ => rfl) w
  have cr : ∀ {ι ν : ExponentialSizeIndexSets c.b} r (w : c.S.X ι), c.S.ren r (c.S.cp (ν := ν) 1 w) = c.S.cp 1 (c.S.ren r w) := fun {ι ν} r w => by
    have a := L.rename_copies_rename₂ (ν := ν) 1 r 1 w
    have b := L.rename_copies_rename₂ (ν := ν) 1 1 r w
    rw [L.rename_one₂ 1 (.of_forall fun _ => rfl)] at a b
    rw [a, b]; simp
  have mem : ∀ w ∈ c.BoundedElements₂ (fun j => c.wt (Rc.pw v 1) j * c.τ j ^ 2) (FrameProductIndex v), c.S.cp (ν := q) 1 (c.S.cp (ν := ν) 1 w) ∈ c.g.K.K x.et _ := fun w a =>
    c.g.hK.cp_mem _ _ _ _ x.ok.1 _ (c.g.hK.cp_mem _ _ _ _ x.ok.1 _ (Rc.boundCone_subset x.ok.1 1 ((n₃ 2 (by omega)).mono fun j a => by simpa using a) _ a))
  have ic := (L.cp_iso (ν := q) 1).comp (L.cp_iso (ι := FrameProductIndex v) (ν := ν) 1)
  exact ⟨{
    Y := E.Y (x.t.I₁ n (FrameProductIndex v) c.Gx), f := fun y => F (vl y), pl := fun w => E.red (c.S.cp 1 (c.S.cp 1 w)), act := fun h => E.act (B h), ren := E.ren
    lip := fun y y' r f f' => ⟨(sF.2.1 _).trans (by
        have o := (c.bk.ren _ _ _ 1 0 (V f)).2
        obtain ⟨w, w', a, a', b⟩ := J.val z hz _ e _ _ jt (x.fil t) y _ f (c.bk.into _ _ _ o).1
        rwa [U a (V f), U a' o, HCone.zero_smul, HCone.zero_smul] at b), by rw [U' (c.bk.ren _ _ _ 1 r (V f)).2, sF.2.2],
      ((sF.1.dist_le_mul _ _).trans_eq (one_mul _)).trans (c.bk.lip _ _ _ _ _ (V f) (V f')).1⟩
    iso := ⟨fun a w m => (congrArg E.red (ic.smul a w)).trans ((E.red_iso _).1 a _ (mem w m)), fun w m w' m' =>
      ⟨((E.red_iso _).2 _ (mem w m) _ (mem w' m')).1.trans (ic.dist_eq _ _), (congrArg E.red (ic.box w w')).trans ((E.red_iso _).2 _ (mem w m) _ (mem w' m')).2⟩⟩
    act_isometry_compatible := fun h u => have k := (J.both v i _ u).1
      ⟨(E.act_iso _ (tB u)).1, fun w => (aB u _).trans (congrArg E.red ((cp _ (k.kron1 ν)).trans (congrArg _ (cp w k)))), fun h' y u' _ => by
        obtain ⟨a, b⟩ := E.act_mul _ _ (tB u') (tB u)
        rw [← b, E.congr (t' := B (h * h')) a ((both_mul_eventually (v := v) ℂ u u').mono fun j e => by simp only [B, e, ← mul_kronecker_mul, mul_one])], fun C y f => by
        obtain ⟨a, b⟩ := E.act_mul _ _ tR (tB u)
        rw [U' ((J.cst e _ _ y f.1 k).2 _ (V f))]
        refine (congrArg (fun w => E.act _ (E.red w)) (OrderAndTileCount.tileMap_op (fun j a σ a' σ' => ⟨_, kronecker_one_apply_eq_jetMatrix _ a σ a' σ', kronecker_one_apply_eq_jetMatrix _ a σ a' σ'⟩) (k.kron1 ν) _)).trans ?_
        refine (congrArg _ (aB u _).symm).trans ((b _).symm.trans (Eq.trans (congrFun (E.congr a (((J.both v i _ u).2.2 C z (x.t.o n)).mono fun j e => ?_)).symm _)
          ((E.act_mul _ _ (tB u) tR).2 _)))
        simp only [B, ← mul_kronecker_mul]; rw [e.eq]⟩
    rename_isometry_compatible := fun r => ⟨(E.rename_iso _ r 1).1, fun w => ((E.rename_iso _ r 1).2.2 _).trans (congrArg E.red ((cr r _).trans (congrArg _ (cr r w)))), fun y f => by
      rw [U' (c.bk.ren _ _ _ r 1 (V f)).1]
      exact (congrArg _ ((congrArg E.red (OrderAndTileCount.tileMap_rename r _)).trans ((E.rename_iso _ r 1).2.2 _).symm)).trans (E.rename_action_comm _ _ _ tR).symm⟩
    car := fun e₀ s₀ w y₀ y t₀ l a ⟨f, r, k, u⟩ => by
      let α : At (c := c) s₀ D := ⟨z, hz, _, x.t.m, d.mo (x.t.o n), _, _, E, .of_forall fun _ _ => rfl, (J.jet d _).1, (l.and x.num).mono fun j ⟨l, a, _, _, _, p, _⟩ => by
        beta_reduce at l ⊢; rw [a]; norm_cast at l ⊢
        exact (Nat.le_div_iff_mul_le (pow_pos p _)).2 ((mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ ((pow_add _ _ _).ge.trans
          (Nat.pow_le_pow_right p (by omega)))).trans l)), n₂, x.ok.2.2, n₅, x.ok.1, x.ok.2.1⟩
      obtain ⟨b₁, -, -, b₂, -⟩ := J.at' v i e₀ s₀ D t₀ (x.num.mono fun j a => by rw [pow_zero, mul_one]; beta_reduce; exact_mod_cast a.2.2.2.1) α
      obtain ⟨w₀, -, v₀, -⟩ := J.val z hz _ e₀ _ _ α.ok.2.1 b₁ y₀ y₀ f f
      have v₁ := u ▸ (c.bk.up _ _ _ f.1 (x.fil t).1 k).1 v₀
      have := OrderAndTileCount.tileMap_value_eq_copy c.bk (fun j f σ σ' => ⟨d.Λ j f σ σ', fun _ _ => rfl, fun _ _ => rfl⟩) (V (c.bk.into _ _ _ v₁).1) v₁
      refine (congrArg (fun w => E.act _ (E.red w)) this).trans ?_
      refine (congrArg _ ((E.cp_iso _ q 1).2 w₀).symm).trans ((E.cp_act 1 _ _ tr).symm.trans ?_)
      exact (congrArg _ ((b₂ _ _ v₀).symm.trans (a.2 α))).trans ((E.cp_iso _ q 1).2 _)
    fix := fun m y μ s o f p l => by
      obtain ⟨X⟩ := H v i z hz d _ D x m μ s o l
      have rp := (T.hat m D o (x.num.mono fun j a => by
        rw [pow_zero, mul_one]; beta_reduce; exact_mod_cast (Nat.le_mul_of_pos_right _ (pow_pos a.2.2.2.2.1 _)).trans a.2.2.2.2.2.2.1) h').1
      exact underlying_act_fixes J hz d x.t (x.fil t) (V f) (T := moveMonomialMatrix v m (c.τ * D)) (fun _ _ => rfl) (fun a b => ⟨rp a b, p _ ⟨a, b, rfl⟩⟩) E x.ok.1 X tr
        ((J.both v i _ (shear_unimodular_of_scale x o l s)).2.1 _ _ E ν (n₃ 3 le_rfl) n₄) rfl }⟩
theorem gradedAction_of_jets_of_characterApproximation (J : JetProperty) (H : CharacterApproximationStatement) (T : BasicLawsStatement) : MovesAndCarriersStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [J k A dg 𝒮 𝒮₁, H k A dg 𝒮 𝒮₁, T k A dg 𝒮 𝒮₁] with C J H T K₀ n g Φ K _ l δ Ax _ _ c a₁ a₂ a₃ a₄ a₅ v i e s D t h h'
  exact und (J _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅) (H _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅) i t (T _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v i e s 0 t
    (.of_forall fun j => by simp)) (scale₃ i (a₄ ▸ a₅) t h h').some h'

end TranscendenceDegreeOne.E
