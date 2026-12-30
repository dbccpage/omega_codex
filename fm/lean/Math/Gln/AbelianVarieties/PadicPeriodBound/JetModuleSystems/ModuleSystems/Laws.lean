import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NormalisedLength
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LawStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gd
section
variable {R G ι κ ν ν' : Type} [CommRing R] [Group G] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ν'] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M}
theorem act_permMatrix_apply (e : ι ≃ κ) (x : ι → M.W) (y) : act M.W (mx R e) x y = x (e.symm y) := by
  rw [act_apply, Finset.sum_eq_single (e.symm y) (fun c _ n => by rw [mx, if_neg fun k => n (by rw [k, e.symm_apply_apply]), zero_smul]) (by simp)]
  simp [mx]
theorem pi_kron {S : ν → M.Sub ι} {Y : ν' → M.Sub κ} (t : Matrix κ ι R) (c : Matrix ν' ν R) (h : ∀ q' q, c q' q ≠ 0 → (S q).map t ≤ Y q') :
    (Sub.pi S).map (t ⊗ₖ c) ≤ Sub.pi Y := pi_map_pi fun q' q => by
  rw [show (of fun a' a => (t ⊗ₖ c) (a', q') (a, q)) = c q' q • t from by ext; simp [mul_comm]]
  by_cases z : c q' q = 0
  · rw [z, zero_smul, Sub.map_zero_matrix]; exact bot_le
  · exact (sub_map_smul_le _ _ _).trans (h _ _ z)
theorem pi_bd [DecidableEq ν] (S : ν → M.Sub ι) (t : ν → Matrix κ ι R) : (Sub.pi S).map (blockDiagonal t) = Sub.pi fun q => (S q).map (t q) := by
  have e : ∀ x q, (fun a => act M.W (blockDiagonal t) x (a, q)) = act M.W (t q) fun a => x (a, q) := fun x q => by
    ext a; simp [act_apply, Fintype.sum_prod_type, blockDiagonal_apply, ite_smul]
  refine Sub.ext fun y => ⟨fun ⟨x, hx, k⟩ => Sub.mem_pi.2 fun q => ⟨_, Sub.mem_pi.1 hx q, k ▸ (e x q).symm⟩, fun h => ?_⟩
  choose x hx k using Sub.mem_pi.1 h
  exact ⟨fun p => x p.2 p.1, Sub.mem_pi.2 hx, funext fun p => (congrFun (e _ p.2) p.1).trans (congrFun (k p.2) p.1)⟩
theorem pi_translate_gradedTranslateSubmodule_le {d : ι → ℕ} {d' : ι × ν → ℕ} {ρ : ι → G} {ρ' : ι × ν → G} {s s' : ν → G} (f' : ∀ a a', d' a = d' a' → ρ' a = ρ' a')
    (o : ∀ q a a', d' (a, q) ≤ d' (a', q) ↔ d a ≤ d a') (r : ∀ a q, ρ' (a, q) * s q = s' q * ρ a) (S : M.Sub ι) :
    (Sub.pi fun q => rnR α (s' q) (gradedTranslateSubmodule α d ρ S)) ≤ gradedTranslateSubmodule α d' ρ' (Sub.pi fun q => rnR α (s q) S) := by
  refine (Sub.map_one _).ge.trans (pi_map_le fun q => ?_)
  have e : rnR α (s' q) (gradedTranslateSubmodule α d ρ S) = gradedTranslateSubmodule α (fun p => d' (p, q)) (fun p => ρ' (p, q)) (rnR α (s q) S) := by
    have a := rn_grR (α := α) (d := d) (ρ := ρ) (S := S) (s' q) 1
    have c := rn_grR (α := α) (d := d) (ρ := fun p => ρ' (p, q)) (S := S) 1 (s q)
    simp only [one_mul, mul_one, r, α.one] at a c
    exact (a.trans c.symm).trans (grR_congr (o q)).symm
  rw [e]
  refine (map_gradedTranslateSubmodule_le_of_triangular (t := of fun a' a => (1 : Matrix _ _ R) a' (a, q)) (fun _ _ => f' _ _) (fun a c => ?_) fun a c n => ?_).trans
    (gradedTranslateSubmodule_mono (map_le_pi fun q' => ?_))
  · by_cases e : a = (c, q) <;> simp [e, one_apply]
  · rw [(by_contra fun e => n (one_apply_ne e) : a = (c, q))]
  · by_cases e : q' = q
    · subst e
      exact (Eq.trans (congrArg (Sub.map · _) (by ext a c; simp [one_apply])) (Sub.map_one _)).le
    · exact (Eq.trans (congrArg (Sub.map · _) (by ext a c; simp [one_apply, e])) (Sub.map_zero_matrix _)).le.trans bot_le
theorem gradedTranslateSubmodule_le_of_finer {d d' : ι → ℕ} (h : ∀ a a', d a < d a' → d' a < d' a') (S : M.Sub ι) : gradedTranslateSubmodule α d' 1 S ≤ gradedTranslateSubmodule α d' 1 (gradedTranslateSubmodule α d 1 S) :=
  iSup_mono fun a => Hom.mono _ fun y hy => by
    obtain ⟨x, hx, z, e⟩ := mem_gradedPiece_iff.1 hy
    refine mem_gradedPiece_iff.2 ⟨fun i => if d i = d a then x i else 0, le_grR (ρ := 1) a ?_, fun i l => by simp [z i l], fun i => ?_⟩
    · rw [Pi.one_apply, rnR, α.one]; exact mem_gradedPiece_iff.2 ⟨x, hx, fun i l => z i (h _ _ l), fun _ => rfl⟩
    · rw [e]
      refine if_ctx_congr Iff.rfl (fun u => (if_pos (by_contra fun v => ?_)).symm) fun _ => rfl
      exact (lt_or_gt_of_ne v).elim (fun l => (h _ _ l).ne u) fun l => (h _ _ l).ne' u
end
namespace UltrafilterModuleSystem
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) {ι κ μ ν ν' : ExponentialSizeIndexSets b} {j : ℕ}
theorem operator_class_eq_class_map {θ : Mat R κ ι} (h : S.AsymptoticMatrixCondition θ) (x) : (S.opV θ h).f ((S.U ι).cls x) = (S.U κ).cls fun j => S.mp (θ j) (x j) := S.op_cls θ h x
theorem rk_bd {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν] (t : ν → Matrix κ ι (R j)) :
    S.rk (blockDiagonal t) = ∑ q, S.rk (t q) := by simp only [S.rk_eq, ← length_pi₂, ← pi_bd, Sub.pi_top]
theorem rk_tri {ι κ : Type} [Fintype ι] [Fintype κ] {d d'} {t t₀ : Matrix κ ι (R j)} (h : Tri d' d t t₀) : S.rk t₀ ≤ S.rk t := by
  have := sub_length_mono (map_gradedTranslateSubmodule_le_of_triangular (α := S.a j) (ρ := 1) (ρ' := 1) (S := ⊤) (fun _ _ _ => rfl) h fun _ _ _ => rfl)
  rwa [length_graded_over_ring fun _ _ _ => rfl, RkLat.eq_top_of_val (L := (S.M j).Sub ι) (length_graded_over_ring (α := S.a j) (d := d) (ρ := 1) (S := ⊤) fun _ _ _ => rfl).ge,
    ← S.rk_eq, ← S.rk_eq] at this
variable {S} {θ : Mat R κ ι}
theorem AsymptoticMatrixCondition.tri {d : ∀ j, ι.ι j → ℕ} {d' : ∀ j, κ.ι j → ℕ} {θ'} (h : S.AsymptoticMatrixCondition θ) (t : ∀ᶠ j in (b.U : Filter ℕ), Tri (d' j) (d j) (θ' j) (θ j)) :
    S.AsymptoticMatrixCondition θ' := h.of_rk (t.mono fun _ => S.rk_tri)
theorem AsymptoticMatrixCondition.kron1 (h : S.AsymptoticMatrixCondition θ) (ν : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν) fun j => θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _) :=
  (ExponentialSizeIndexSets.Lil.mul h ν).1.congr fun j => by
    beta_reduce
    rw [show θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _) = blockDiagonal fun _ => θ j from by
      ext x y; simp [blockDiagonal_apply, one_apply], S.rk_bd]
    simp only [card_prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]; ring
theorem AsymptoticMatrixCondition.kron {c : Mat R ν' ν} (h : S.AsymptoticMatrixCondition θ) (h' : S.AsymptoticMatrixCondition c) : S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν') fun j => θ j ⊗ₖ c j :=
  ((((AsymptoticMatrixCondition.equiv (ι := ν'.mul κ) (κ := κ.mul ν') fun _ => .prodComm _ _).mul (h'.kron1 κ)).mul
    (AsymptoticMatrixCondition.equiv (ι := κ.mul ν) (κ := ν.mul κ) fun _ => .prodComm _ _)).mul (h.kron1 ν)).nr (.of_eq (.of_forall fun j => by
      ext ⟨x, x'⟩ ⟨y, y'⟩
      simp [mul_apply, MumfordTateTateForms.N.mx, Fintype.sum_prod_type, one_apply, ite_and, mul_comm]))
theorem operator_surjective (h : S.AsymptoticMatrixCondition θ) : Function.Surjective (S.opV θ h).f := (S.U κ).surj.forall.2 fun y =>
  ⟨(S.U ι).cls fun j => S.e.symm ((S.e (y j)).comap (θ j)), by
    rw [S.operator_class_eq_class_map]
    have e : ∀ j, S.e (S.mp (θ j) (S.e.symm ((S.e (y j)).comap (θ j)))) = Sub.map (θ j) ⊤ ⊓ S.e (y j) := fun j => by
      rw [S.e_mp, OrderIso.apply_symm_apply, Sub.map_comap]
    refine le_antisymm (S.cls_le (.of_forall fun j => (e j).trans_le inf_le_right)) (S.cls_le_iff.2 ((h.sim.symm.isNegligibleSize h).of_le
      (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono le_sup_right), ?_⟩)))
    rw [e, sup_eq_left.2 inf_le_right]
    have := length_modular₂ (Sub.map (θ j) ⊤ : (S.M j).Sub _) (S.e (y j))
    linarith [sub_length_le_card (S.mass j) (Sub.map (θ j) ⊤ ⊔ S.e (y j)), S.rk_eq (θ j), (S.rk_le (θ j)).1]⟩
theorem _root_.JetModuleSystems.fil_surj {N N' : Type*} [RkLat N] [RkLat N'] {f : LengthPreservingMonotoneMap N N'} (i : f.Inf) (s : Function.Surjective f.f) :
    Function.Surjective f.fil := fun y => by
  choose g hg using s
  exact ⟨LengthPreservingMonotoneMap.fil ⟨⟨g, fun a c l => inf_eq_left.1 (inj_of_inf i (by rw [i, hg, hg, inf_eq_left.2 l]))⟩, fun a => by
    rw [← f.hv]; exact congrArg _ (hg a), inj_of_inf i ((hg _).trans f.ht.symm)⟩ y, Fil.ext (funext fun _ => hg _)⟩
variable (S)
theorem gr_gr' (d d') (ρ ρ' : Rg G ι) (f : IsConstantOnFibres d ρ) (f' : IsConstantOnFibres d' ρ') (h : ∀ j a a', d j a = d j a' → d' j a = d' j a') (x) :
    S.gr d' ρ' (S.gr d ρ x) = S.gr d (ρ' * ρ) x := (fil_eq (S.U _) _ (LengthPreservingMonotoneMap.comp _ _) (fun x => by
    change _ ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    refine S.cls_le (.of_forall fun j => ?_)
    rw [S.e_gr _ _ _ (f' j), S.e_gr _ _ _ (f j), S.e_gr _ ((ρ' * ρ) j) _ fun a a' e => congrArg₂ (· * ·) (f' j a a' (h j a a' e)) (f j a a' e)]
    exact gradedTranslateSubmodule_mul_le_comp (h j)) x).symm
theorem laws (bd : ∀ {ι κ ν : ExponentialSizeIndexSets b} (θ : ∀ j, ν.ι j → Matrix (κ.ι j) (ι.ι j) (R j)), S.AsymptoticMatrixCondition (blockDiagonalFamily θ) ↔ ∀ᶠ q in most ν, S.AsymptoticMatrixCondition fun j => θ j (q j)) :
    S.Laws where
  quasiIso_of_unit θ θ' h := AsymptoticMatrixCondition.left (ExponentialSizeIndexSets.Lil.zero.abs_le (h.mono fun j a => by
    have c := (S.rk_mul (θ j) (θ' j)).1; have c' := (S.rk_mul (θ' j) (θ j)).1
    rw [a.2, S.rk_one] at c; rw [a.1, S.rk_one] at c'
    rw [le_antisymm (c.trans (S.rk_le _).1) (c'.trans (S.rk_le _).1), sub_self])) (h.mono fun j a => ⟨_, a.2⟩)
  qi_mul _ _ := AsymptoticMatrixCondition.mul
  quasiIso_of_mul _ _ s h := h.of_mul s
  quasiIso_of_near _ _ := AsymptoticMatrixCondition.nr
  quasiIso_kronecker _ _ := AsymptoticMatrixCondition.kron
  quasiIso_triangular _ _ _ _ := AsymptoticMatrixCondition.tri
  qi_bd := bd
  op_iso θ h := S.op_eq h ▸ ⟨LengthPreservingMonotoneMap.iso (S.op_inf θ h), fil_surj (S.op_inf θ h) (operator_surjective h)⟩
  op_one x := S.op_eq AsymptoticMatrixCondition.one ▸ fil_eq (S.U _) _ (identityValuationMap _) (fun x => (S.op_cls _ _ _).trans_le (S.cls_le (.of_forall fun j => by
    rw [S.e_mp, Sub.map_one]))) x
  op_mul θ' θ h' h x := by
    rw [S.op_eq h, S.op_eq h', S.op_eq (h'.mul h)]
    refine fil_eq (S.U _) _ ((S.opV _ h').comp (S.opV _ h)) (fun x => ?_) x
    change _ ≤ (S.opV _ h').f ((S.opV _ h).f _)
    simp only [S.operator_class_eq_class_map]
    exact S.cls_le (.of_forall fun j => by simp only [S.e_mp, Sub.map_map, le_refl])
  op_nr θ θ' h n := by
    rw [S.op_eq h, S.op_eq (h.nr n)]
    exact funext fun x => (fil_eq (S.U _) _ _ (fun x => by rw [S.operator_class_eq_class_map, S.operator_class_eq_class_map]; exact mp_nr h.sim n x) x).symm
  op_smul c θ h := by
    have h' : S.AsymptoticMatrixCondition θ := h.of_rk (.of_forall fun j => S.rk_smul _ _)
    rw [S.op_eq h, S.op_eq h']
    exact ⟨h', funext (fil_eq (S.U _) _ _ fun x => by
      rw [S.operator_class_eq_class_map, S.operator_class_eq_class_map]; exact S.cls_le (.of_forall fun j => by rw [S.e_mp, S.e_mp]; exact sub_map_smul_le _ _ _))⟩
  law θ g ρ d ρ' x := ⟨fun h => S.op_eq h ▸ Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) _, Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) _,
    Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) _, Fil.law_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) _⟩
  copies_operator_compat ρ ρ' θ c h h' s := by
    rw [S.op_eq h, S.op_eq (h.kron h')]
    refine fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) fun x => ?_
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class, S.operator_class_eq_class_map]
    refine S.cls_le (s.mono fun j s => ?_)
    simp only [S.copies_apply_eq_pi, S.e_mp]
    exact pi_kron _ _ fun q' q n => by rw [s _ _ n]; exact (Hom.app_map _ _ _).ge
  cp_cp {ι ν ν'} ρ ρ' := by
    have h : S.AsymptoticMatrixCondition (ι := (ι.mul ν).mul ν') (κ := ι.mul (ν.mul ν')) fun _ => mx _ fun a => (a.1.1, a.1.2, a.2) :=
      AsymptoticMatrixCondition.equiv (ι := (ι.mul ν).mul ν') (κ := ι.mul (ν.mul ν')) fun _ => Equiv.prodAssoc _ _ _
    rw [S.op_eq h]
    refine fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) _ fun x => ?_
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ _
    simp only [ultraproductMap_class, S.operator_class_eq_class_map]
    refine S.cls_le (.of_forall fun j => ?_)
    simp only [S.copies_apply_eq_pi, S.e_mp, Hom.app_pi, (S.a j).mul]
    rintro _ ⟨y, hy, rfl⟩
    refine Sub.mem_pi.2 fun q => ?_
    convert Sub.mem_pi.1 (Sub.mem_pi.1 hy q.2) q.1 using 2 with p
    exact act_permMatrix_apply (Equiv.prodAssoc _ _ _) y _
  cp_one {ι ν} ρ q x c := by
    have h : S.AsymptoticMatrixCondition (ι := ι) (κ := ι.mul ν) fun j => mx _ fun a => (a, q j) :=
      AsymptoticMatrixCondition.mx (.of_forall fun _ => Prod.mk_left_injective _) (.of_eq (c.mono fun j c => by rw [card_prod, c, mul_one]))
    rw [S.op_eq h]
    refine (fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ _) _ (fun x => ?_) x).symm
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ _
    simp only [ultraproductMap_class, S.operator_class_eq_class_map]
    refine S.cls_le (c.mono fun j c => ?_)
    rw [S.copies_apply_eq_pi, S.e_mp, S.e_rn]
    refine map_le_pi fun q' => ?_
    rw [card_le_one_iff.1 c.le q' (q j)]
    exact (Eq.trans (congrArg (Sub.map · _) (by ext a c; simp [one_apply, MumfordTateTateForms.N.mx])) (Sub.map_one _)).le
  gr_lip d ρ := ⟨LengthPreservingMonotoneMap.lip _, fun x => (Fil.inner_le_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) x x).2, LengthPreservingMonotoneMap.smul _⟩
  gr_tw d ρ f := by
    have l : ∀ ρ, LipschitzWith 1 (S.gr d ρ) := fun _ => LengthPreservingMonotoneMap.lip _
    have s : ∀ ρ (c : ℝ≥0) x, S.gr d ρ (c • x) = c • S.gr d ρ x := fun _ => LengthPreservingMonotoneMap.smul _
    refine ⟨⟨Fil.mapVal_zero _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _), fun c x h => (s _ _ _).trans (congrArg _ h), fun x h y h' =>
      (map_box (l 1) (s 1) (congrArg₂ _ h h')).trans (congrArg₂ _ h h')⟩, fun c x _ => s _ _ _, fun x h y h' => ?_⟩
    have e : ∀ x, S.gr d 1 x = x → S.gr d ρ⁻¹ (S.gr d ρ x) = x := fun x h => by
      rw [S.gr_gr' d d ρ ρ⁻¹ f (fun j a a' e => congrArg (·⁻¹) (f j a a' e)) fun _ _ _ => id, inv_mul_cancel, h]
    have k := (l ρ⁻¹).dist_le_mul (S.gr d ρ x) (S.gr d ρ y)
    rw [e x h, e y h', NNReal.coe_one, one_mul] at k
    have := le_antisymm (by simpa using (l ρ).dist_le_mul x y) k
    exact ⟨this, map_box (l ρ) (s ρ) this⟩
  gr_congr d d' ρ ρ' h f f' := funext (fil_eq (S.U _) _ _ fun x => by
    rw [ultraproductMap_class, ultraproductMap_class]; exact S.cls_le (h.mono fun j a => by rw [S.e_gr _ _ _ (f j), S.e_gr _ _ _ (f' j), a.2, grR_congr a.1]))
  gr_op d d' ρ ρ' θ θ₀ f f' h₀ s x := by
    rw [S.op_eq (h₀.tri (s.mono fun _ s => s.1)), S.op_eq h₀]
    refine (fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) (fun x => ?_) x).symm
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class, S.operator_class_eq_class_map]
    refine S.cls_le (s.mono fun j s => ?_)
    rw [S.e_mp, S.e_gr _ _ _ (f j), S.e_gr _ _ _ (f' j), S.e_mp]
    exact map_gradedTranslateSubmodule_le_of_triangular (f j) s.1 s.2
  gr_gr := S.gr_gr'
  gr_fine {ι} d d' h x := (fil_eq (S.U _) _ (LengthPreservingMonotoneMap.comp _ _) (fun x => by
    change _ ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    refine S.cls_le (.of_forall fun j => ?_)
    simp only [S.e_gr _ ((1 : Rg G ι) j) _ fun _ _ _ => rfl]
    exact gradedTranslateSubmodule_le_of_finer (h j) _) x).symm
  rename_iso g := LengthPreservingMonotoneMap.iso (ultraproductMap_inf _ _ _ fun j => S.rn_inf _)
  rename_one₂ g h := fil_eq (S.U _) _ (identityValuationMap _) fun x => (ultraproductMap_class _ _ _ _).trans_le (S.cls_le (h.mono fun j a => by
    rw [S.e_rn, a]; exact ((S.a j).one _ _).le))
  ren_mul g g' := fil_eq (S.U _) _ (LengthPreservingMonotoneMap.comp _ _) fun x => by
    change _ ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    exact S.cls_le (.of_forall fun j => by simp only [S.e_rn]; exact ((S.a j).mul _ _ _ _).le)
  rename_operator_comm g θ h := by
    rw [S.op_eq h]
    refine fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) fun x => ?_
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class, S.operator_class_eq_class_map]
    exact S.cls_le (.of_forall fun j => by simp only [S.e_rn, S.e_mp]; exact (Hom.app_map _ _ _).le)
  cp_iso ρ := LengthPreservingMonotoneMap.iso (ultraproductMap_inf _ _ _ fun j => S.copy_inf₂ _)
  rename_copies_rename₂ ρ g g' := fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) _ fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ _
    simp only [ultraproductMap_class]
    exact S.cls_le (.of_forall fun j => by simp only [S.e_rn, S.copies_apply_eq_pi, Hom.app_pi, (S.a j).mul, le_refl])
  grading_rename_compat d ρ g g' x f := fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) _ (fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ _
    simp only [ultraproductMap_class]
    exact S.cls_le (.of_forall fun j => by
      rw [S.e_rn, S.e_gr _ _ _ (f j), S.e_rn, S.e_gr _ _ _ fun a a' e => by rw [f j a a' e]]
      exact (rn_grR _ _).le)) x
  grading_copies_compat d d' ρ ρ' s s' f f' o r x := (fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) (fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    refine S.cls_le (.of_forall fun j => ?_)
    rw [S.e_gr _ _ _ (f' j), S.copies_apply_eq_pi, S.copies_apply_eq_pi, S.e_gr _ _ _ (f j)]
    exact pi_translate_gradedTranslateSubmodule_le (f' j) (o j) (r j) _) x).symm
  gr_zero {ι} x := (fil_eq (S.U _) (identityValuationMap _) _ (fun x => (S.cls_le (.of_forall fun j => by
    rw [S.e_gr ((0 : ∀ j, ι.ι j → ℕ) j) ((1 : Rg G ι) j) _ fun _ _ _ => rfl]
    exact le_trans ((le_gradedPiece le_rfl fun _ _ => mem_vanishingOnSubmodule.2 fun _ n => (n rfl).elim).trans ((S.a j).one _ _).ge)
      (le_grR (d := fun _ => 0) (ρ := fun _ => 1) (Classical.arbitrary _)))).trans_eq (ultraproductMap_class _ _ _ _).symm) x).symm
end UltrafilterModuleSystem
theorem moduleSystemStatement_holds : ModuleSystemStatement := fun b _ _ _ _ _ a m => ⟨.of b a m, rfl, .rfl⟩

end JetModuleSystems
