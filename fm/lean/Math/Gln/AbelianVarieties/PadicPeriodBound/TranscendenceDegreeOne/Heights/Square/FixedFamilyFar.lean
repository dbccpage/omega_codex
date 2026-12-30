import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.Square.SymmetricPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily co)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetTheory (Loc FunOf variableMap₂)
open JetTheory.FiniteVariables X HadamardCones
namespace Si
variable {e : BoxSides c.b c.V} {N : c.PartialDegreeName c.V c.σU} {n₁ : ℕ → ℕ} {π : c.Pt p} {Λ : π.Loc}
theorem mv_fix {y ys t x F} (h : π.w.S.IsDirectSumOfPieces (ι := c.F₁.mul Λ.o.ix) y ys) (f : dist (Λ.mv N t x F y) y ≤ 0) : ∀ᶠ q in JetModuleSystems.most Λ.B, o₁ π.w.S Λ.o.ix
    (fun j => mx _ (rE (fun j => t j (Λ.sh j (q j).1)) j)) (π.w.S.ren (N.add fun j ω α => x j ω • auxiliaryTransform ((q j).2 ·) (F j α)) (ys q)) = ys q :=
  ((X.pl _).congr _ _ _ (pieces_move h t x F)).1 (by rw [dist_le_zero.1 f]; exact h)
theorem fixedFamily_off_of_disjoint_base (o : c.DisjointNames N.I (Base (c := c))) {ξ : c.BoxesWithCopies c.σU} (em : ξ.m = c.μ') (ee : ∀ i, ∀ᶠ j in c.UU, ∀ α, ξ.e j (i, α) = pl' c i j α) : ξ.Off N.I ∧ ξ.Off (Ca.nms c) := by
  refine ⟨fun i => ((ee i).and o).mono fun j u => Finset.disjoint_left.2 fun x v v' => ?_, fun i => (ee i).mono fun j u => Finset.disjoint_left.2 fun x v v' => ?_⟩ <;>
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 v
  · rw [em, u.1] at v'
    exact Finset.disjoint_left.1 u.2 v' (by simp [Cx.Base])
  · obtain ⟨y, -, z⟩ := Finset.mem_image.1 v'
    exact Sum.inl_ne_inr ((c.nl j).injective ((congrArg Prod.snd z).trans (u α)))
theorem num4 {x y z : ℕ} (u : x ^ 8 ≤ y) (v : y ^ 8 ≤ z) (w : 2 ≤ x) : y ^ 4 ≤ z ∧ x ^ 9 ≤ y ^ 4 := by
  have a : 0 < x := by omega
  have b := Nat.pow_le_pow_left u 4
  rw [← pow_mul] at b
  exact ⟨le_trans (Nat.pow_le_pow_right ((pow_pos a 8).trans_le u) (by omega)) v, le_trans (Nat.pow_le_pow_right a (by omega)) b⟩
theorem fixedFamily_sub_of_isPowerInCellRange (d : IsPowerInCellRange (c := c) (n₁ * c.μ')) (μ : ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j) : HullContext.ShortBoxesTimesUnit c.toRc (2 * k) c.μ' (n₁ ·) := by
  obtain ⟨_, pr⟩ := c.prQ
  refine ⟨le_rfl, 3 * c.lam, ?_⟩
  filter_upwards [μ, c.ν_eq, d, pr, c.Q_top.eventually_gt_atTop l] with j u v d p o
  have d' : n₁ j ∣ l ^ c.ν j := (dvd_mul_right _ _).trans d
  refine ⟨u, (Nat.le_of_dvd (NeZero.pos _) v.2.2.2).trans v.2.1, ?_, fun q m z => (o.trans_le (p.1 q m).1).ne' ((Nat.prime_dvd_prime_iff_eq q.2 c.std.1).1
    (q.2.dvd_of_dvd_pow ((Int.natCast_dvd_natCast.1 z).trans d')))⟩
  rw [Nat.abs_cast, ← Nat.cast_pow]
  exact Nat.cast_le.2 ((Nat.le_of_dvd (NeZero.pos _) d').trans v.2.1)
theorem one_dec {V σ : Type} [Fintype σ] {P : NameMap₂ V σ σ → Prop} {F : NameMap₂ V σ σ} : (∃ _ : DecidableEq σ, P (F - 1)) → P (F - 1) := by
  rintro ⟨i, h⟩
  obtain rfl : i = fun _ _ => propDecidable _ := Subsingleton.elim _ _
  exact h
theorem blk₀ {h : HullContext c.toRc c.V} {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y} (B : h.Br act β) (T : TE.HullAuxiliaryLaws h)
    (P : h.Prd) (Sh : h.Sho) (o : Nok N 8) (d : IsPowerInCellRange (c := c) (n₁ * c.μ')) (μ : ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j) {F F' : NameMap₂ c.V c.σU c.σU}
    (lF : c.IsLowMap N.K F) (lF' : c.IsLowMap N.K F') {ξ : c.BoxesWithCopies c.σU} (em : ξ.m = c.μ') (of : ξ.Off N.I ∧ ξ.Off (Ca.nms c))
    (nu : ∀ N' : c.PartialDegreeName c.V c.σU, (∀ᶠ j in c.UU, c.κ j ^ 9 ≤ N'.K j) → B.Nul false (fun _ => 2 * k) N' (F' * F - 1)) {a} {D : ℝ}
    (f : ∀ i, dist a (act (N.add (F.ap (ξ.x c.V (n₁ ·) i))) (β (h.hp false (fun _ => 2 * k) N.G) ⊞₂ β (pq h.e (tl c n₁)))) ≤ D) : card c.σU * (2 * k * h.s2) ≤ D ^ 2 := by
  have dn : c.DisjointNames N.I (Ca.nms c) := TE.namesDisjoint_mono o.1 names_subset_base
  have k2 := (o.2.and (c.κ_top.eventually_ge_atTop 2)).mono fun _ u => num4 u.1.1 u.1.2 u.2
  have sb := fixedFamily_sub_of_isPowerInCellRange d μ
  rw [← em] at sb
  have ps := pos_pt (n₁ := n₁) B T P
  have ft : N.Fit (F.ap (ξ.x c.V (n₁ ·) 0)) := ⟨TE.fr_ap (TE.fr_of (TE.dep_x _ _ _) (of.1 0)) _,
    TE.lo_ap (TE.big N) lF (TE.lo_x (TE.big N) ξ (sb.2.choose_spec.mono fun _ u => ⟨u.2.1, u.2.2.1⟩) 0)⟩
  obtain ⟨z, fz, dz⟩ := sym B T (d := fun _ => 2 * k) (fun _ => le_rfl) dn of.1 of.2 ps.1 ft f
  have := TE.var B T P Sh _ N ξ F F' _ _ _ _ sb dn of.1 ps lF lF' (k2.mono fun j u => u.1) (fun N' eK =>
    one_dec (P := B.Nul false (fun _ => 2 * k) N') ⟨inferInstance, nu N' (k2.mono fun j u => by rw [eK, Pi.pow_apply]; exact u.2)⟩) z fz
  rw [Nat.cast_mul, Nat.cast_two, mul_assoc] at this
  exact this.trans (pow_le_pow_left₀ dist_nonneg dz 2)
theorem blk {h : HullContext c.toRc c.V} {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ν : ExponentialSizeIndexSets c.b} {β : h.X → S.X ((one c.b).mul ν)} (B : h.Br S.ren β) (T : TE.HullAuxiliaryLaws h)
    (P : h.Prd) (Sh : h.Sho) (o : Nok N 8) (d : IsPowerInCellRange (c := c) (n₁ * c.μ')) (μ : ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j) {F F' : NameMap₂ c.V c.σU c.σU}
    (lF : c.IsLowMap N.K F) (lF' : c.IsLowMap N.K F') (nu : ∀ N' : c.PartialDegreeName c.V c.σU, (∀ᶠ j in c.UU, c.κ j ^ 9 ≤ N'.K j) → B.Nul false (fun _ => 2 * k) N' (F' * F - 1)) {𝒯}
    (m₁ : h.hp false (fun _ => 2 * k) N.G ∈ h.Eqv 𝒯) (m₂ : pq h.e (tl c n₁) ∈ h.Eqv 𝒯) {y : S.X (c.F₁.mul ν)}
    (f : ∀ x β, S.ren (N.add fun j ω α => col (c := c) (false, x, n₁) j ω • F j α β) y = y) :
    card c.σU * (2 * k * h.s2) ≤ dist y (renamedCopies S (ρF c) (β (h.hp false (fun _ => 2 * k) N.G ⊞₂ pq h.e (tl c n₁)))) ^ 2 := by
  have Bq := spread_preserves_renaming_condition (ι := c.F₁) B
  obtain ⟨ξ, em, ee⟩ := exists_with_prescribed_size (μ2 μ)
  have of := fixedFamily_off_of_disjoint_base o.1 em ee
  refine blk₀ Bq T P Sh o d μ lF lF' em of (a := S.gr (ι := c.F₁.mul ν) (fun _ x => equivFin _ x.1) (fun j x => (ρF c j x.1)⁻¹) y) (fun N' u R f dR => ?_) fun i => ?_
  · beta_reduce
    rw [rename_spread_of_intertwine (ρ' := 1) _ _ fun _ => .of_forall fun _ => (mul_one _).trans (one_mul _).symm, nu N' u R f dR]
  · have g : TE.Dep c.toRc (ξ.I i) (F.ap (ξ.x c.V (n₁ ·) i)) := (TE.dep_x ξ (V := c.V) (n₁ ·) i).comp fun j x => F j *ᵥ x
    have f' : S.ren (N.add (F.ap (ξ.x c.V (n₁ ·) i))) y = y := fix_ap Bq T o.1 em (ee i) fun β => f (ix c i β) β
    beta_reduce
    rw [← (spread_isometry _).box, ← ((B.eqv 𝒯).2 _ m₁ _ m₂).2]
    exact near T.M o.1 (TE.fr_of g (of.1 i)) g (of.2 i) f'
theorem fixed_family_far_of (Ce : CommonCentreStatement) (Pa : NodeToDiscPassage) (Ov : ExistsPointOverDiscCentre) (Lc : LocalDataExist₂) (Wl : WholeJetsIsometricOnLow) (Bg : SmallJetsStatement) (As : AtomsStatement) (G : ScaleDataExist) (H : AllH fun h => TE.HullAuxiliaryLaws h ∧ h.Prd ∧ h.Sho ∧ h.Star) :
    FixedFamilyFar := fun n B => by
  obtain ⟨w, Ce⟩ := Ce n B
  refine ⟨w + ((n + 2) * (2 * B + 1) + 3), fun k A dg 𝒮 𝒮₁ => ?_⟩
  filter_upwards [Ce k A dg 𝒮 𝒮₁, Pa k A dg 𝒮 𝒮₁, Ov k A dg 𝒮 𝒮₁, Lc k A dg 𝒮 𝒮₁, Wl k A dg 𝒮 𝒮₁, Bg k A dg 𝒮 𝒮₁, H k A dg 𝒮 𝒮₁] with _ Ce Pa Ov Lc Wl Bg H _ _ _ _ K _ l δ Ax _ _ c a₁ a₂ a₃ a₄ a₅ _ _ N e
    dG o s q hn hB S W y n₁ a s₀ hW i d μ hs m fx
  subst hB; obtain rfl := hn.symm; have E := sixtyFour_le_exponent o
  obtain ⟨h, h2, -⟩ := G _ _ _ _ _ c.toRc c.V dG (by omega)
  obtain ⟨T, P, Sh, St⟩ := H _ _ _ c.toRc a₁ a₂ a₃ a₄ _ h
  obtain rfl := tendsto_nhds_unique h2 hs
  obtain ⟨r, Q, ey⟩ := exists_block_parameter_eq T s i
  have s1 := (c.sc_top (i := 1) (by omega)).eventually_ge_atTop 1
  have l4 : Le' (c := c) 4 (c.sc 1 ·) (rr c.toRc ·) := much_less_intermediateScale.lt.mono fun j u => by beta_reduce; exact_mod_cast u.le
  obtain ⟨π, Λ₀, t, πr, πφ, x₀, ov⟩ := Ov _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ N e dG o s q _ _ S (rr c.toRc) (fun _ => Nat.succ_pos _) l4
  have io := (ov (ne_J S).some).1.2.2.1
  obtain ⟨I⟩ := Ce _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ N e dG o s q rfl rfl S ((Fin.castAddEmb _).trans W) π (fun _ _ => hW _ _) io (.of_forall πφ)
  have ae : ∀ᶠ j in c.UU, (∀ u, Λ₀.a.e j u = c.sc 1 j) ∧ ∀ i, Λ₀.o.e j i = c.Q₀ j := (x₀.2.and s).mono fun j u =>
    ⟨fun v => (u.1.1 v).trans (u.2 _), fun v => (u.1.2 v).trans ((if_neg id).trans (u.2 _))⟩
  have lr : ∀ {f : ℕ → ℝ} (f' : ℕ → ℕ), (∀ᶠ j in c.UU, f j = f' j ∧ f' j ≤ c.sc 1 j * c.τ j ^ 4) → Lil c.b f (π.r ·) := fun _ u => πr ▸ littleO_intermediateScale_of_le u
  obtain ⟨ψ₀, e₀, Λ, eΛ⟩ := Lc _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ _ π e Λ₀.Sh Λ₀.sh Λ₀.o Λ₀.a I.ω (c.τ · ^ 3) Λ₀.share (fun u => lr (fun j => (c.τ j ^ 3 + 1) * c.sc 1 j)
    ((ae.and (c.τ_top.eventually_ge_atTop 2)).mono fun j v => ⟨by rw [v.1.1]; norm_cast, (mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (pw 3 v.2))⟩)) (I.ok.mono fun _ u => u.2.1)
  have x : Λ.SidesAgreeExceptOrderOne e fun _ => False := eΛ ▸ x₀
  have at' : ∀ i, (S.r i).At Λ := fun i => eΛ ▸ ⟨(ov i).2.1.1, (ov i).2.1.2.1, ((ov i).2.1.2.2.and I.ok).mono fun _ u => ⟨u.1.1, u.2.1 i⟩⟩
  replace ae : ∀ᶠ j in c.UU, (∀ u, Λ.a.e j u = c.sc 1 j) ∧ ∀ i, Λ.o.e j i = c.Q₀ j := eΛ ▸ ae
  have eN : Λ.N = (c.τ · ^ 3) := by rw [eΛ]
  have ok := (I.ok.and (ae.and c.Q₀_le)).mono fun j u (q : Λ.B.ι j) => u.1.2.2 (q.2 ·) (Λ.ctr j q) _
    (fun v => ((q.2 v).2.le.trans_eq (u.2.1.1 v)).trans ((Nat.div_le_self _ _).trans u.2.2)) (by subst eΛ; rfl) rfl
  clear eΛ; rw [← πr] at l4
  have l1 : Le' (c := c) 4 1 (π.r ·) := (l4.and s1).mono fun j u => le_trans (mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 u.2) (by positivity)) u.1
  have Ba := (Wl _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ _ π e Λ x.localData_fits_of_exact l1).1
  have At := As _ n _ _ _ _ _ _ c.toRc _ _ _ π.w h T.M T.H T.X St
  have dp := At.dp (lr _ (by
    filter_upwards [c.bd_eq (c.sc 1), (c.τ_sc (2 * c.h) (i := 1) (by omega)).lt, c.τ_pos] with j u v v'
    exact ⟨u, (max_le v.le le_rfl).trans (Nat.le_mul_of_pos_right _ (pow_pos v' _))⟩))
  obtain ⟨⟨ψ, J⟩, ea⟩ := At.ex Λ.o
  choose! b hb using fun j (q : Λ.B.ι j) => ea j (c.τ j ^ 3) (Λ.ctr j q)
  have cn := ok.mono fun j u q => And.intro (u q).1 (hb j q (u q).1)
  have l3 : Lil c.b (fun j => (c.τ j ^ 3 : ℕ) * c.sc 2 j) (π.r ·) := lr (fun j => c.τ j ^ 3 * c.sc 2 j) ((l8 E).mono fun j u => ⟨by norm_cast,
    le_trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))) u⟩)
  have dn : c.DisjointNames N.I (Ca.nms c) := TE.namesDisjoint_mono o.1 names_subset_base
  obtain ⟨𝒯, sf, rn⟩ := T.M.tw N
  have m₁ := T.H.eqv false (fun _ => 2 * k) _ 𝒯 (fun _ => le_rfl) (TE.gd_G T.M N) sf
  have m₂ : pq h.e (tl c n₁) ∈ h.Eqv 𝒯 := copy_point_eq_copiedPoint (e := h.e) (small_tailDigits (M := n₁)) ▸ (T.X.cn 𝒯).2.2 _ (Rc.pt_low (fun j => (Ca.coordinateVector_isLocal j).funOf (funOf_tailDigits j))
    (small_tailDigits.choose_spec.mono fun _ u => u.2)).2.1 fun _ => rename_point_eq_of_depends_of_keeps small_tailDigits tailDigits_depends_on_names (TE.keeps_of_on_of_disjoint (TE.on_of_renaming T.M (.of_forall fun _ => rn _ _)) dn)
  have f₁ := family_widen x.1 (((Lf.vw (HT c) c.S c.V).cn _ e).1.box i.2.1 (modular_copiedPoint (small_tailDigits (M := n₁))))
  have pc := Bg _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ _ π e l1 h Λ T.X dp _ ψ b r c.F₁ (ρF c) 𝒯 _ x J (eN ▸ l3) (eN ▸ cn) Q _ ((T.X.cn 𝒯).1.box m₁ m₂) ((widen_eq_spread _).trans (congrArg _ (by
    refine Eq.trans ?_ ((((X.lw c.S).op_iso _ Q).1.comp ((X.lw c.S).cp_iso 1)).box _ _).symm
    exact congrArg₂ (· ⊞₂ ·) ey (op_copy_copiedPoint_eq Q).symm))) f₁ (Ba.val _ _ f₁).1
  obtain ⟨ya, pa⟩ := (Ba.val _ _ m.1).2.2.1
  have mv := fun u : Fin S.J × ℕ => mv_fix pa (Pa _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ N e dG o s q _ π _ _ _ _ _ _ _ _ (S.r u.1) Λ _ a 0
    (ov u.1).1 (by rw [show π.io = S.j.comp (algebraMap K ℂ) from RingHom.ext io]; exact (S.int u.1).1) (ae.mono fun _ u => u.1) (by rw [πr]; exact intermediateScale_much_less_initial.lim) l4 x.localData_fits_of_exact (at' _)
    (m.2 u.1 u.2 (Nat.zero_le _)))
  obtain ⟨z, ⟨mv, b₀⟩, b₁⟩ := (((eventually_countable_forall.2 mv).and (Ba.blk _ _ m.1 _ m.1 _ _ pa pa)).and (Ba.blk _ _ m.1 _ f₁ _ _ pa pc)).exists
  replace b₁ := b₁ 1 1
  simp only [renaming_one_apply₂, o₂, o₁, Pi.one_apply, Equiv.Perm.coe_one, MumfordTateTateForms.N.functionMatrix_id, one_kronecker_one, (X.lw _).op_one] at b₁
  rw [FZ', partitionPoint_eq_widen_copiedPoint small_tailDigits, ← widen_iso.box]
  refine le_trans (blk (At.br dp _ ψ _ _ (fun j => b j (z j)) J l3 (cn.mono fun j u => u (z j))).1 T P Sh o d μ
    (F := fun j => Matrix.of fun α β => auxiliaryTransform ((z j).2 ·) ((S.r (I.i β)).F j α)) (F' := fun j => (I.F' j).map (auxiliaryTransform ((z j).2 ·)))
    (isLowMap_of_eventually_low ((ok.and o.2).mono fun j u => ⟨fun α β => ((u.1 (z j)).2 α β).1, u.2.1⟩)) (isLowMap_of_eventually_low ((ok.and o.2).mono fun j u => ⟨fun α β => ((u.1 (z j)).2 α β).2.1, u.2.1⟩))
    (fun N' k9 R f dR => small_jets_null At dp J πr E (q.mono fun _ u => u.2) (((Fin.natAddEmb w).trans W).trans .inr) (w := fun j => Λ.ctr j (z j)) f dR ?_) m₁ m₂ fun i β => ?_)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)
  · filter_upwards [cn, ok, ae, k9] with j cn ok ae u
    refine ⟨cn _, ae.2, u, fun α β => (((ok (z j)).2 α β).2.2 _ rfl).imp_right (.imp_left fun g i => g _ ?_ fun _ => hW _ _)⟩
    rintro ⟨x, z⟩
    have := congrArg Fin.val (W.injective z)
    simp at this; omega
  · have := b₀ 1 (rE fun j => (S.s (I.i β)).tr (false, i, n₁) j ((c.eG j).symm (t (I.i β) j * Λ.sh j (z j).1)))
    rw [renaming_one_apply₂, renaming_one_apply₂, ← rightProductMap_eq, fx _ (isTranslationByMultiples_short _ _ _), dist_self] at this
    simp only [Matrix.of_apply]
    exact Lf.op_inj (Lf.qi1 (.equiv _) _) ((mv (I.i β, i)).trans (dist_le_zero.1 this))
end Si

end TranscendenceDegreeOne.E
