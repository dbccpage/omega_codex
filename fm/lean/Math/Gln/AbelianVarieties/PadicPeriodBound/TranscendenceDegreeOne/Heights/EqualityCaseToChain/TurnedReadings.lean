import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.BlockSums
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.LetterPermutations

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Fsp
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical De
open MumfordTateTateForms.N (mx)
open JetModuleSystems.S MumfordTateTateForms.LG Rc Cx Cx.Pt TN
open JetTheory (NameSampleSpace Ren nm)
open HadamardCones (IsometryFamily)
theorem tw_shift {b : PeriodBoundConeSystems.Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι o ν : ExponentialSizeIndexSets b} {y} (m : y ∈ D S ι o ν) {e₁ e₂ : BlockPermutations ι ν} (e₃ : BlockPermutations ι ν)
    {ρ τ : Rg G (ι.mul ν)} {r} (f : S.ren r (tw S ρ (pm S e₁ y)) = tw S ρ (pm S e₁ y)) (a : ∀ j x, τ j x * ρ j x = ρ j (e₂ j x.2 x.1, x.2))
    (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, e₂ j q * e₁ j q = e₁ j q * e₃ j q) :
    pm S e₂ (tw S (fun j x => τ j x * r j) (tw S ρ (pm S e₁ y))) = tw S ρ (pm S e₁ (pm S e₃ y)) := by
  rw [← twist_rename, f, tw_tw, tw_congr (ρ := τ * ρ) (.of_forall a), ← twist_permute_comm (block_perm_mem m), block_perm_block_perm, block_perm_block_perm, block_perm_congr (e := e₂ * e₁) (e' := e₁ * e₃) h]
theorem far {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {x z : X} (q : nrm z ^ 2 ≤ ip x z) : dist z x ≤ √(nrm x ^ 2 - nrm z ^ 2) :=
  Real.le_sqrt_of_sq_le (by rw [dist_comm, dist_sq_eq]; linarith)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {s : Bse c p} (χ : s.Cut)
abbrev DD : Set χ.Λ.Y := D s.π.w.S c.F₁ χ.Λ.o.ix χ.Λ.B
abbrev pv : RenamingFamily (c.F₁.mul χ.Λ.B) := fun j x => (c.π j (c.eF j x.1.1))⁻¹
abbrev sheetRenaming : RenamingFamily (c.F₁.mul χ.Λ.B) := fun j x => χ.sh 0 j (x.2.2 ·)
abbrev pE (h : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) : BlockPermutations c.F₁ χ.Λ.B := fun j q => rtE (h j (χ.Λ.sh j q.1))
theorem sheetwise_right_product_eq_perm (h) : χ.Λ.sheetwiseRightProduct h = pm s.π.w.S (pE χ h) := rfl
variable {w : X₁ s.e} {y : χ.Λ.Y}
theorem inj1 (j) : Function.Injective fun x : c.F₁.ι j => (equivFin _ x.1 : ℕ) := fun _ _ h => Prod.ext ((Equiv.injective _) (Fin.val_injective h)) rfl
theorem bar_mem (f : Fam s.e w) (h : Spl c.S s.e w) : χ.Λ.bar w ∈ DD χ :=
  have B := s.bar _ χ.ex.1
  let ⟨_, a⟩ := (B.1.val _ w f).2.2.1
  mem_of a inj1 (B.2.2.2 c.F₁ _ 1 w w inj1 f h h.symm).2.symm
theorem family_untwist_and_bar_untwist_eq_twist (f : Fam s.e w) (h : Spl c.S s.e w) : Fam s.e (unt s.e w) ∧ χ.Λ.bar (unt s.e w) = tw _ (pv χ) (χ.Λ.bar w) :=
  ((s.bar _ χ.ex.1).2.2.2 c.F₁ _ (fun j x => (c.π j (c.eF j x.1))⁻¹) w _ inj1 f h rfl).imp_right fun e => e.trans
    (gr_eq (bar_mem χ f h) (pv χ) (fun _ x => equivFin _ x.1.1) fun j _ _ h => congrArg (fun x : c.F₁.ι j => (c.π j (c.eF j x.1))⁻¹) (inj1 j h))
theorem o₂_one {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ι κ ν : ExponentialSizeIndexSets c.b} (x : S.X ((ι.mul κ).mul ν)) :
    o₁ S (ι := ι.mul κ) (κ := ι.mul κ) ν (fun j => (1 : Matrix (ι.ι j) (ι.ι j) ℤ).map (Int.cast : ℤ → R j) ⊗ₖ (1 : Matrix (κ.ι j) (κ.ι j) (R j))) x = x := by
  simp only [o₁, Matrix.map_one _ Int.cast_zero Int.cast_one, one_kronecker_one]; exact lw.op_one x
theorem bar_rename (f : Fam s.e w) (r) : χ.Λ.bar (c.S.ren r w) = s.π.w.S.ren r (χ.Λ.bar w) :=
  (congrArg _ (o₂_one _).symm).trans ((((s.bar _ χ.ex.1).1.val _ w f).2.2.2 _ r (fun _ => 1) (fun _ => 1) fun _ => ⟨mul_one _, mul_one _⟩).trans (o₂_one _))
theorem bar_le {w' : X₁ s.e} (f : Fam s.e w) (f' : Fam s.e w') (h) {a : ℝ}
    (H : ∀ σ : ∀ j, (c.X j).G, dist w (o₂ c.S s.e (fun j => mx _ (rtE (h j (σ j)))) w') ≤ a) : dist (χ.Λ.bar w) (pm _ (pE χ h) (χ.Λ.bar w')) ≤ a := by
  have B := (s.bar _ χ.ex.1).1
  obtain ⟨y, u⟩ := (B.val _ w f).2.2.1
  obtain ⟨y', u'⟩ := (B.val _ w' f').2.2.1
  refine (pl.le _ _ _ _ a u (block_perm_pieces u')).1 ((B.blk _ w f w' f' y y' u u').mono fun q e => ?_)
  have := e (fun _ => 1) fun j => pE χ h j (q j)
  rw [renaming_one_apply, renaming_one_apply] at this
  exact this.trans (H _)
theorem u_mem : χ.Λ.bar s.T.u ∈ DD χ := bar_mem χ s.T.mem.1.1 s.T.mem.2
theorem gr_blk (m : y ∈ DD χ) (ρ : RenamingFamily χ.Λ.B) : s.π.w.S.gr (ι := χ.Λ.I c.F₁) (fun _ x => equivFin _ x.2) (fun j x => ρ j x.2) y = tw _ (fun j x => ρ j x.2) y :=
  gr_eq m _ (fun _ x => equivFin _ x.2) fun j _ _ h => congrArg (ρ j) ((Equiv.injective _) (Fin.val_injective h))
theorem unit_mean_eq_average_twist : χ.um χ.Λ = (χ.E _).av (tw _ (sheetRenaming χ) (χ.Λ.bar s.T.u)) := congrArg _ (gr_blk χ (u_mem χ) fun j x => χ.sh 0 j (x.2 ·))
theorem unit_mean_mem_domain : χ.um χ.Λ ∈ DD χ := unit_mean_eq_average_twist χ ▸ P3 (.of D_cl blockSet_isCone) (tw_mem _) (by rintro _ ⟨q, rfl⟩ y m; exact rename_mem₂ _ m)
theorem eventually_swap_commute_renaming (i i') : ∀ᶠ j in c.UU, ∀ r : Ren, Renaming r.1 (c.Base j) → Commute (χ.ξ.sw i i' j) r := by
  filter_upwards [s.hul.1.sw χ.ξ i i', χ.off.2.1 i, χ.off.2.1 i'] with j a d d' r b using rn_comm a.1 b (Finset.disjoint_union_left.2 ⟨d, d'⟩)
theorem inv_action_right_translate {j} (h : c.AffineMapsAtLevel j) (x) : (c.π j (c.eF j (rtE h x).1))⁻¹ = (c.π j (PeriodBoundGradedLattices.unitOrOne₂ h))⁻¹ * (c.π j (c.eF j x.1))⁻¹ := by rw [right_translate_eq_mul, map_mul, _root_.mul_inv_rev]
theorem add_congr {σ : Type} [Fintype σ] (N : c.PartialDegreeName c.V σ) {R R' : Nam c.V σ} {j} (e : R j = R' j) : N.add R j = N.add R' j := by simp only [PartialDegreeName.add, e]
theorem sh_comm : ∀ᶠ j in c.UU, ∀ a, ∀ r : Ren, Renaming r.1 (c.Base j) → Commute r (χ.sh 0 j a) := by
  refine ev_all (A := fun _ => Ax → ℕ) (P := fun j a => ∀ r : Ren, Renaming r.1 (c.Base j) → Commute r (χ.sh 0 j a)) fun a => ?_
  have d : ∀ j, DependsOn (NameMap₂.ap (fun j => (χ.S j).map (auxiliaryTransform (a j))) (χ.ξ.x c.V 1 0) j) (χ.ξ.I 0 j : Set Name) := fun j ω ω' z => by
    have m : ∀ x, nm (χ.ξ.m j) (χ.ξ.e j (0, x)) ∈ χ.ξ.I 0 j := fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have : χ.ξ.x c.V 1 0 j ω = χ.ξ.x c.V 1 0 j ω' := funext fun x => by simp only [BoxesWithCopies.x, JetTheory.iv, co_eq (z _ (m x))]
    simp only [NameMap₂.ap, this]
  have f : c.Fr s.N.I (NameMap₂.ap (fun j => (χ.S j).map (auxiliaryTransform (a j))) (χ.ξ.x c.V 1 0)) := (χ.off.1 0).mono fun j e => ⟨_, d j, e⟩
  filter_upwards [(s.hul.1.add s.N _ _ f f).2, χ.off.2.1 0, s.dj] with j e d₁ d₂ r b
  rw [show χ.sh 0 j (a j) = s.N.add (NameMap₂.ap (fun j => (χ.S j).map (auxiliaryTransform (a j))) (χ.ξ.x c.V 1 0)) j by
    rw [Bse.Cut.sh]; apply add_congr; funext ω; simp only [NameMap₂.ap]]
  exact (rn_comm (e.2 _ (d j)) b (Finset.disjoint_union_left.2 ⟨d₂, d₁⟩)).symm
variable [Fact l.Prime] {ϱ : ℕ} (T : Trn s.π s.lam ϱ) (a : Option (Fin ϱ))
theorem reading_eq_twist (ρ) (m : y ∈ DD χ) : T.rd χ.Λ a ρ y = tw _ (ι := c.F₁) (ν := χ.Λ.B) (fun j x => ρ j (x.1, x.2.2)) (pm _ (pE χ (T.θ a)) y) :=
  gr_eq (block_perm_mem (e := pE χ (T.θ a)) m) (fun j x => ρ j (x.1, x.2.2)) (fun j x => equivFin ((c.F₁.mul χ.Λ.a.ix).ι j) (x.1, x.2.2)) fun j _ _ h => congrArg (ρ j) ((Equiv.injective _) (Fin.val_injective h))
abbrev tt (y : χ.Λ.Y) : χ.Λ.Y := tw _ (pv χ) (pm _ (pE χ (T.θ a)) y)
theorem tw_eq (m : y ∈ DD χ) : T.tw χ.Λ a y = tt χ T a y := reading_eq_twist χ T a _ m
theorem turnedReading_property : See (DD χ) (tt χ T a) :=
  ⟨D_cl, blockSet_isCone, fun x _ => ((lw.gr_lip _ _).2.1 _).trans ((isometry_blockPermute _).nrm_eq x), fun x m y m' => ((tw_iso _).2 _ (block_perm_mem m) _ (block_perm_mem m')).1.trans ((isometry_blockPermute _).dist_eq x y)⟩
theorem turnedReading_eq_mean_twist_permute : tt χ T a (χ.um χ.Λ) = (χ.E _).av (tw _ (pv χ * sheetRenaming χ) (pm _ (pE χ (T.θ a)) (χ.Λ.bar s.T.u))) := by
  have k : ∀ (q : ℕ × ℕ) y, tt χ T a (s.π.w.S.ren (χ.ξ.sw q.1 q.2) y) = s.π.w.S.ren (χ.ξ.sw q.1 q.2) (tt χ T a y) := fun q y => by
    rw [tt, ← rename_blockPermute, tw_comm (((eventually_swap_commute_renaming χ _ _).and π_base).mono fun j e x => (e.1 _ (e.2 _)).inv_right)]
  rw [unit_mean_eq_average_twist, ((turnedReading_property χ T a).av (E' := χ.E _) (tw_mem _) (by rintro _ ⟨q, rfl⟩ y m; exact ⟨rename_mem₂ _ m, _, ⟨q, rfl⟩, k q y⟩)
    (by rintro _ ⟨q, rfl⟩ y m; exact ⟨_, ⟨q, rfl⟩, k q y⟩)).2.1, ← tw_tw, twist_permute_comm (ρ := sheetRenaming χ) (u_mem χ)]
theorem spt : T.Spt χ := ⟨DD χ, D_cl, blockSet_isCone, fun _ m => bar_mem χ m.1, unit_mean_mem_domain χ, fun h _ m => block_perm_mem (e := pE χ h) m, fun _ => exists_pieces_of_mem, fun a => by
  have i := (turnedReading_property χ T a).isoOn
  refine ⟨⟨fun r x m => ?_, fun x m y m' => ?_⟩, fun y m => tw_eq χ T a m ▸ tw_mem _, ?_⟩
  · rw [tw_eq χ T a m, tw_eq χ T a (blockSet_isCone.smul r m)]; exact i.1 r x m
  · rw [tw_eq χ T a m, tw_eq χ T a m', tw_eq χ T a (blockSet_isCone.box m m')]; exact i.2 x m y m'
  · rw [tw_eq χ T a (unit_mean_mem_domain χ), turnedReading_eq_mean_twist_permute, reading_eq_twist χ T a _ (u_mem χ)]; rfl⟩
theorem rename_turnedReading_eq (f : Fam s.e w) (h : Spl c.S s.e w) {r : ℕ → Ren} (k : ∀ᶠ j in c.UU, ∀ r' : Ren, Renaming r'.1 (c.Bas j) → Commute (r j) r')
    (e : s.π.w.S.ren r (χ.Λ.bar (unt s.e w)) = χ.Λ.bar (unt s.e w)) : s.π.w.S.ren r (tt χ T a (χ.Λ.bar w)) = tt χ T a (χ.Λ.bar w) := by
  have z : tt χ T a (χ.Λ.bar w) = pm _ (pE χ (T.θ a)) (tw _ (ι := c.F₁) (ν := χ.Λ.B) (fun j x => (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (T.θ a j (χ.Λ.sh j x.2.1))))⁻¹) (χ.Λ.bar (unt s.e w))) := by
    rw [tt, twist_permute_comm (bar_mem χ f h), (family_untwist_and_bar_untwist_eq_twist χ f h).2, tw_tw]
    exact congrArg _ (tw_congr (.of_forall fun j x => inv_action_right_translate _ _) _)
  rw [z, rename_blockPermute, tw_comm ((k.and π_θ).mono fun j e x => by exact (e.1 _ (e.2 _)).inv_right), e]
theorem mv_fix (F : s.Kf) {r : ℕ → Ren} {y₀ : ∀ j, Fin (c.J j)} (H : ∀ᶠ j in c.UU, Renaming (r j).1 {nm (c.μ' j) (c.nl j (.inr (y₀ j)))} ∧ True) :
    s.π.w.S.ren r (tt χ T a (((χ.um χ.Λ) ⊞₂ χ.Λ.bar s.lo) ⊞₂ (χ.Λ.bar (s.hw s.N.G) ⊞₂ χ.Λ.bar s.lo))) = tt χ T a (((χ.um χ.Λ) ⊞₂ χ.Λ.bar s.lo) ⊞₂ (χ.Λ.bar (s.hw s.N.G) ⊞₂ χ.Λ.bar s.lo)) := by
  have W := F.hw _ s.N s.dj
  have L := F.par _ _ (smallness_lemma s.T.n₁ fun _ => id)
  have mW := bar_mem χ W.1.1 W.2.1
  have mL : χ.Λ.bar s.lo ∈ DD χ := bar_mem χ L.1.1 L.2.1
  have m₁ := blockSet_isCone.box (unit_mean_mem_domain χ) mL
  have m₂ := blockSet_isCone.box mW mL
  have kp : ∀ I : ℕ → Finset Name, (∀ᶠ j in c.UU, ∀ y, nm (c.μ' j) (c.nl j (.inr y)) ∉ I j) → c.KeepsNames I r := fun I h =>
    (H.and h).mono fun j e ω x u => (rn_iff.1 e.1.1).1 ω x fun z => e.2 _ (Finset.mem_singleton.1 z ▸ u)
  have kN := kp _ (s.dj.mono fun j d y u => Finset.disjoint_left.1 d u (shortName_mem_base y))
  have kB := kp _ (.of_forall fun j => short_name_notMem_base (c := c))
  have k : ∀ᶠ j in c.UU, ∀ r' : Ren, Renaming r'.1 (c.Bas j) → Commute (r j) r' := H.mono fun j e _ b => rn_comm e.1 b (Finset.disjoint_singleton_left.2 (short_name_notMem_base _))
  have rb : ∀ᶠ j in c.UU, Renaming (r j).1 (c.Base j) := H.mono fun j e => rn_iff.2 ⟨fun ω x u => (rn_iff.1 e.1).1 ω x fun z => u (Finset.mem_singleton.1 z ▸ shortName_mem_base _),
    fun ω ω' z x u => if q : x ∈ _ then (rn_iff.1 e.1).2 ω ω' (fun x q => z x (Finset.mem_singleton.1 q ▸ shortName_mem_base _)) x q else by
      rw [(rn_iff.1 e.1).1 ω x q, (rn_iff.1 e.1).1 ω' x q, z x u]⟩
  have eU := rename_turnedReading_eq χ T a s.T.mem.1.1 s.T.mem.2 k (by rw [← bar_rename χ (family_untwist_and_bar_untwist_eq_twist χ s.T.mem.1.1 s.T.mem.2).1, s.T.ren r kN kB])
  have eW := rename_turnedReading_eq χ T a W.1.1 W.2.1 k (by rw [W.2.2.2.2.1, ← bar_rename χ W.1.1, W.2.2.2.2.2.1 r kN])
  have eL : s.π.w.S.ren r (tt χ T a (χ.Λ.bar s.lo)) = tt χ T a (χ.Λ.bar s.lo) := rename_turnedReading_eq χ T a L.1.1 L.2.1 k (by
    have z : ∀ᶠ j in c.UU, vm r (fun j ω α => letterCount₂ (c := c) s.T.n₁ (Uz δ) j α ω) j = fun ω α => letterCount₂ (c := c) s.T.n₁ (Uz δ) j α ω :=
      kB.mono fun j e => funext fun ω => levelMap_dependsOn _ fun x u => off_symm.2 e ω x u
    have L' := F.par (vm r fun j ω α => letterCount₂ (c := c) s.T.n₁ (Uz δ) j α ω) _ ((z.and (smallness_lemma s.T.n₁ fun _ => id)).mono fun j e => e.1 ▸ e.2)
    have q := lw.grading_rename_compat (S := s.π.w.S) 0 1 r (fun _ => 1) (χ.Λ.bar (unt s.e s.lo)) (fb1 _)
    rw [renaming_one_apply, lw.gr_zero] at q
    refine q.trans ((congrArg _ (L.2.2.2.2.2.2.1 _ χ.ex.1)).trans ((L.2.2.2.2.2.2.2 _ _ _ _ _ r q1 (fun _ _ _ _ => rfl) (.of_forall fun _ _ => by simp)).2.trans ?_))
    exact (L'.2.2.2.2.2.2.1 _ χ.ex.1).symm.trans (congrArg (fun x => χ.Λ.bar (unt s.e x)) (L.2.2.2.2.1 _ z)))
  have eM : s.π.w.S.ren r (tt χ T a (χ.um χ.Λ)) = tt χ T a (χ.um χ.Λ) := by
    rw [turnedReading_eq_mean_twist_permute, tw_congr (ρ' := sheetRenaming χ * pv χ) (((sh_comm χ).and π_base).mono fun j e x => by exact (e.1 _ _ (e.2 _)).inv_left), ← tw_tw]
    refine IsometryFamily.Comm.fix ?_ (lw.rename_iso _) (by rw [tw_comm (((sh_comm χ).and rb).mono fun j e x => by exact e.1 _ _ e.2)]; exact congrArg _ eU)
    rintro _ ⟨q, rfl⟩ x
    rw [← lw.ren_mul, ← lw.rename_one₂ ((r * χ.ξ.sw q.1 q.2)⁻¹ * (χ.ξ.sw q.1 q.2 * r)) (((eventually_swap_commute_renaming χ q.1 q.2).and rb).mono fun j e =>
      inv_mul_eq_one.2 (e.1 _ e.2).symm) x, ← lw.ren_mul, mul_inv_cancel_left, lw.ren_mul, lw.rename_one₂ ((r * χ.ξ.sw q.1 q.2)⁻¹ * (χ.ξ.sw q.1 q.2 * r))
      (((eventually_swap_commute_renaming χ q.1 q.2).and rb).mono fun j e => inv_mul_eq_one.2 (e.1 _ e.2).symm) x]
  have i' := (turnedReading_property χ T a).isoOn
  rw [(i'.2 _ m₁ _ m₂).2, (i'.2 _ (unit_mean_mem_domain χ) _ mL).2, (i'.2 _ mW _ mL).2, (lw.rename_iso r).box, (lw.rename_iso r).box, (lw.rename_iso r).box, eM, eL, eW]
omit [Fact l.Prime] in
theorem rightMul_translation_swap {j i} {σ : (c.X j).G} {v h} (e : h = trs i σ v) : rtE (trs i 1 v) * rtE (th σ) = rtE (th σ) * rtE h := letter_perm_ext fun x => by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, right_translate_eq_mul, right_translate_eq_mul, right_translate_eq_mul, right_translate_eq_mul, mul_assoc, mul_assoc, e, translation_mul_comm_conj]
omit [Fact l.Prime] in
theorem perm_bar_eq_self (f : Fam s.e w) (h) (H : ∀ σ : ∀ j, (c.X j).G, o₂ c.S s.e (fun j => mx _ (rtE (h j (σ j)))) w = w) : pm _ (pE χ h) (χ.Λ.bar w) = χ.Λ.bar w :=
  (dist_le_zero.1 (bar_le χ f f h fun σ => dist_le_zero.2 (H σ).symm)).symm
omit [Fact l.Prime] in
theorem mv_near (F : s.Kf) (N : χ.Nea χ.Λ) (i) : dist (pm _ (pE χ fun j σ => trs i σ (s.T.n₁ j • s.lam j)) (((χ.um χ.Λ) ⊞₂ χ.Λ.bar s.lo) ⊞₂ (χ.Λ.bar (s.hw s.N.G) ⊞₂ χ.Λ.bar s.lo))) (((χ.um χ.Λ) ⊞₂ χ.Λ.bar s.lo) ⊞₂ (χ.Λ.bar (s.hw s.N.G) ⊞₂ χ.Λ.bar s.lo)) ≤ s.η := by
  have W := F.hw _ s.N s.dj
  have L := F.par _ _ (smallness_lemma s.T.n₁ fun _ => id)
  have pL := perm_bar_eq_self χ (w := s.lo) L.1.1 (fun j σ => trs i σ (s.T.n₁ j • s.lam j)) fun σ => by
    refine (L.2.2.2.2.2.1 fun j => trs i (σ j) (s.T.n₁ j • s.lam j)).trans (L.2.2.2.2.1 _ (s.T.dvd.mono fun j d => ?_))
    funext ω α
    exact levelMap_translation (dvd_of_mul_right_dvd d) i (σ j) (s.lam j) ω α
  have pW := perm_bar_eq_self χ W.1.1 (fun j σ => trs i σ (s.T.n₁ j • s.lam j)) fun σ => W.2.2.2.2.2.2 fun j => rtE (trs i (σ j) (s.T.n₁ j • s.lam j))
  have := N.2 i
  rw [sheetwise_right_product_eq_perm] at this
  rw [(isometry_blockPermute _).box, (isometry_blockPermute _).box, (isometry_blockPermute _).box, pL, pW]
  exact (dist_box_left _ _ _).trans ((dist_box_left _ _ _).trans this)
theorem mv (F : s.Kf) (N : χ.Nea χ.Λ) : T.ChangesOneShortColumn χ := by
  rintro a i r v y H hy
  have W := F.hw _ s.N s.dj
  have L := F.par _ _ (smallness_lemma s.T.n₁ fun _ => id)
  have mL : χ.Λ.bar s.lo ∈ DD χ := bar_mem χ L.1.1 L.2.1
  have m := blockSet_isCone.box (blockSet_isCone.box (unit_mean_mem_domain χ) mL) (blockSet_isCone.box (bar_mem χ W.1.1 W.2.1) mL)
  have z := tw_shift m (e₂ := pE χ fun j σ => trs i 1 (v j σ)) (pE χ fun j σ => trs i σ (s.T.n₁ j • s.lam j))
    (τ := fun j x => (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (trs i 1 (v j (χ.Λ.sh j x.2.1)))))⁻¹) (mv_fix χ T a F (H.mono fun _ h => ⟨h.1, trivial⟩))
    (fun j x => (inv_action_right_translate (trs i 1 (v j (χ.Λ.sh j x.2.1))) x.1).symm) (H.mono fun j h q => rightMul_translation_swap (h.2 (χ.Λ.sh j q.1)))
  rw [Trn.M, tw_eq χ T a m] at hy
  have my : y ∈ DD χ := by rw [hy]; exact tw_mem _
  rw [gr_blk χ my fun j q => (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (trs i 1 (v j (χ.Λ.sh j q.1)))))⁻¹ * r j, sheetwise_right_product_eq_perm, hy]
  exact (congrArg (dist · _) z).trans_le (((turnedReading_property χ T a).iso _ (block_perm_mem m) _ m).trans_le (mv_near χ F N i))
theorem low (F : s.Kf) : T.Low χ := by
  rintro Γ t _ rfl
  have W := F.hw _ s.N s.dj
  have L := F.par _ _ (smallness_lemma s.T.n₁ fun _ => id)
  have Z := F.par _ _ (smallness_lemma (s.T.n₁ * c.μ') t)
  have I₀ := (s.bar _ χ.ex.1).2.1 c.F₁
  have I := And.intro I₀ fun x (a : x ∈ s.L) => show nrm (χ.Λ.bar x) = nrm x by
    have := (I₀.2 x a 0 F.cn.zero).1
    rwa [I₀.zero F.cn] at this
  have mL : s.lo ∈ s.L := L.1
  have m₁ := F.cn.box s.T.mem.1 mL
  have m₂ := F.cn.box W.1 mL
  have m := F.cn.box m₁ m₂
  have dL : χ.Λ.bar s.lo ∈ DD χ := bar_mem χ L.1.1 L.2.1
  have d := blockSet_isCone.box (blockSet_isCone.box (u_mem χ) dL) (blockSet_isCone.box (bar_mem χ W.1.1 W.2.1) dL)
  rw [Trn.M, tw_eq χ T _ d, ← Z.2.2.2.2.2.2.1 _ χ.ex.1, (family_untwist_and_bar_untwist_eq_twist χ Z.1.1 Z.2.1).2, tt, (tw_iso _).cone_inner_map_map_of_mem blockSet_isCone (block_perm_mem d) (bar_mem χ Z.1.1 Z.2.1), tw, (lw.gr_lip _ _).2.1,
    ← (I.1.2 _ s.T.mem.1 _ mL).2, ← (I.1.2 _ W.1 _ mL).2, ← (I.1.2 _ m₁ _ m₂).2]
  have q : _ ≤ ip ((s.T.u ⊞₂ s.lo) ⊞₂ (s.hw s.N.G ⊞₂ s.lo)) _ := s.T.sq t s.lo _ rfl rfl
  have b := bar_le χ Z.1.1 m.1 (T.θ none) (a := √(nrm ((s.T.u ⊞₂ s.lo) ⊞₂ (s.hw s.N.G ⊞₂ s.lo)) ^ 2 -
      nrm (par s.e fun j ω => t j fun α => letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ω) ^ 2)) fun σ => by
    let σ' := fun j => T.d j (T.s none (T.cl j (σ j))) * T.rep j (σ j)
    have i : ∀ h : ∀ j, c.AffineMapsAtLevel j, c.S.AsymptoticMatrixCondition (k1 s.e.ix (k1 c.β fun j => mx K (rtE (h j)) : Mat _ (c.F₁.mul c.β) (c.F₁.mul c.β))) := fun h => qk (qk (quasiInvertible_of_equiv _))
    have j' := (lw.op_iso _ (i fun j => th (σ' j)⁻¹)).1
    let t' : ∀ j, _ → Γ j := fun j x => if h : ∃ ω, (fun α => letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ω) = x then
      t j fun α => letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ((c.π j (PeriodBoundGradedLattices.unitOrOne₂ (th (σ' j)⁻¹))).1 h.choose) else t j x
    have e := (Z.2.2.2.2.2.1 fun j => th (σ' j)⁻¹).trans ((F.par _ _ (smallness_lemma (s.T.n₁ * c.μ') t')).2.2.2.2.1 _ (s.T.dvd.mono fun j d => funext fun ω => by
      have h : ∃ ω', (fun α => letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ω') = fun α => letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ω := ⟨ω, rfl⟩
      refine Eq.trans ?_ (dif_pos h).symm
      exact congrArg (t j) (funext (levelMap_theta_congr (N := s.T.n₁ * c.μ') d _ (congrFun h.choose_spec.symm)))))
    have q := s.T.sq t' _ _ rfl e
    have z : ∀ x, c.S.op (k1 s.e.ix (k1 c.β fun j => mx K (rtE (th (σ' j)⁻¹)) : Mat _ (c.F₁.mul c.β) (c.F₁.mul c.β)))
        (o₂ c.S s.e (fun j => mx _ (rtE (T.θ none j (σ j)))) x) = x := fun x => by
      refine (lw.op_mul _ _ (i _) (i _) x).symm.trans (Eq.trans (congrArg (c.S.op · x) (funext fun j => ?_)) (lw.op_one x))
      have : rtE (th (σ' j)⁻¹) * rtE (T.θ none j (σ j)) = 1 := letter_perm_ext fun x => by
        rw [Equiv.Perm.mul_apply, right_translate_eq_mul, right_translate_eq_mul, mul_assoc]; exact (congrArg _ (th_inv _)).trans (mul_one _)
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, JetModuleSystems.S.functionMatrix_mul, ← Equiv.Perm.coe_mul, this, mul_one, mul_one]
      exact (congrArg (· ⊗ₖ _ ⊗ₖ _) functionMatrix_id₂).trans (by rw [one_kronecker_one, one_kronecker_one])
    rw [← j'.dist_eq, z, ← j'.nrm_eq (par _ _)]
    exact far q
  have b := pow_le_pow_left₀ dist_nonneg b 2
  rw [Real.sq_sqrt (sub_nonneg.2 (sq_le q le_rfl)), dist_sq_eq, (isometry_blockPermute _).nrm_eq, I.2 _ m, I.2 _ Z.1, coneInner_comm] at b
  rw [I.2 _ Z.1]; linarith
end Fsp
theorem turnedReadingsStatement_holds : TurnedReadingsStatement := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T χ _ => Fsp.spt χ T
theorem turned_reading_moves : ShortColumnMoveLemma := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T χ F _ => Fsp.mv χ T F
theorem turned_reading_lower_bound : TieToChainLowerBoundStatement := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T χ F _ => Fsp.low χ T F

end TranscendenceDegreeOne.E
