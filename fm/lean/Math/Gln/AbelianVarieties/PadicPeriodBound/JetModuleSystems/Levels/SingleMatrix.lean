import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsInto
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Laws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open MumfordTateTateForms.N (mx Tri)
open PP ValLat Classical PeriodBoundGradedLattices.Gd
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false

section
variable {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] {M : FiniteLengthSystem.{0} R} (t : Matrix κ ι R)
theorem rel_map (s s' : M.Sub ι) : lg (s.map t ⊔ s'.map t : M.Sub κ) - lg (s'.map t : M.Sub κ) ≤ lg (s ⊔ s') - lg s' := by
  have a := length_eq_map_add_ker t (s ⊔ s'); have c := length_eq_map_add_ker t s'
  rw [Sub.map_sup] at a
  linarith [sub_length_mono (inf_le_inf_right (Sub.comap t ⊥) (le_sup_right (a := s) (b := s')))]
theorem rel_comap (s : M.Sub ι) (u : M.Sub κ) : lg s - lg (s ⊓ u.comap t) ≤ lg (s.map t ⊔ u : M.Sub κ) - lg u := by
  have a := length_eq_map_add_ker t s; have c := length_eq_map_add_ker t (s ⊓ u.comap t)
  rw [Sub.map_inf_comap] at c
  have : s ⊓ Sub.comap t ⊥ ≤ s ⊓ u.comap t ⊓ Sub.comap t ⊥ := le_inf (inf_le_inf_left _ (Sub.comap_mono _ bot_le)) inf_le_right
  linarith [sub_length_mono this, length_modular₂ (s.map t : M.Sub κ) u]
end
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {ι κ μ ν ι' κ' : ExponentialSizeIndexSets b}
def SmallnessTransfers₂ (ι κ : ExponentialSizeIndexSets b) : Prop := ∀ f, ι.Lil f → κ.Lil f
theorem SmallnessTransfers₂.rfl : SmallnessTransfers₂ ι ι := fun _ => id
theorem SmallnessTransfers₂.sim (h : κ.Sim ι) : SmallnessTransfers₂ ι κ := fun _ => h.isNegligibleSize
theorem SmallnessTransfers₂.of (c : ℝ) (p : 0 < c) (h : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ c * card (κ.ι j)) : SmallnessTransfers₂ ι κ := fun f a =>
  a.of_abs c p (h.mono fun j h => by nlinarith [abs_nonneg (f j)])
namespace UltrafilterModuleSystem
variable (S : UltrafilterModuleSystem b R G)
def MatrixCarriesInto (t : Mat R κ ι) (x : S.X ι) (y : S.X κ) : Prop := S.Into (RenamingMatrixPairSets.of fun j => {t j}) x y
variable {S} {t t' : Mat R κ ι} {x : S.X ι} {y : S.X κ} {𝒜 𝒜' : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))}
theorem of_iff : S.Into (RenamingMatrixPairSets.of 𝒜) x y ↔ ∀ c, ∃ s s', x.step c ≤ (S.U ι).cls s ∧ (S.U κ).cls s' ≤ y.step c ∧
    ∀ᶠ j in (b.U : Filter ℕ), ∀ t ∈ 𝒜 j, (S.e (s j)).map t ≤ S.e (s' j) :=
  into_iff.trans (forall_congr' fun _ => exists₂_congr fun _ _ => and_congr_right fun _ => and_congr_right fun _ => eventually_congr (.of_forall fun j =>
    ⟨fun a t m => (congrArg (Sub.map t) ((S.a j).one _ _)).ge.trans (a (1, t) ⟨rfl, m⟩), fun a p m => by rw [m.1, rnR, (S.a j).one]; exact a _ m.2⟩))
theorem Into.span (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) (s : ∀ᶠ j in (b.U : Filter ℕ), 𝒜' j ⊆ Submodule.span (R j) (𝒜 j)) : S.Into (RenamingMatrixPairSets.of 𝒜') x y :=
  h.sp (s.mono fun _ a _ m => Submodule.span_mono (by intro _ k; exact ⟨m.1, k⟩) (a m.2))
theorem Into.one (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) (s : ∀ᶠ j in (b.U : Filter ℕ), t j ∈ Submodule.span (R j) (𝒜 j)) : S.MatrixCarriesInto t x y :=
  h.span (s.mono fun _ a _ m => m ▸ a)
theorem Into.union (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) (h' : S.Into (RenamingMatrixPairSets.of 𝒜') x y) : S.Into (RenamingMatrixPairSets.of fun j => 𝒜 j ∪ 𝒜' j) x y :=
  (h.sup h').sp (.of_forall fun _ _ m => Submodule.subset_span (m.2.imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)))
theorem mp_mono (c : SmallnessTransfers₂ ι κ) (t : Mat R κ ι) {s s'} (h : (S.U ι).cls s ≤ (S.U ι).cls s') :
    (S.U κ).cls (fun j => S.mp (t j) (s j)) ≤ (S.U κ).cls fun j => S.mp (t j) (s' j) :=
  S.cls_le_iff.2 ((c _ (S.cls_le_iff.1 h)).of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono le_sup_right), by rw [S.e_mp, S.e_mp]; exact rel_map _ _ _⟩))
theorem le_of_rep (h : ∀ c, ∃ s, x.step c ≤ (S.U ι).cls s ∧ (S.U κ).cls (fun j => S.mp (t j) (s j)) ≤ y.step c) : S.MatrixCarriesInto t x y :=
  of_iff.2 fun c => let ⟨s, p, q⟩ := h c; ⟨s, _, p, q, .of_forall fun _ _ m => m ▸ (S.e_mp _ _).ge⟩
theorem MatrixCarriesInto.rep (h : S.MatrixCarriesInto t x y) (m : SmallnessTransfers₂ ι κ) {c s} (e : (S.U ι).cls s ≤ x.step c) : (S.U κ).cls (fun j => S.mp (t j) (s j)) ≤ y.step c :=
  let ⟨_, _, p, q, r⟩ := of_iff.1 h c
  (mp_mono m t (e.trans p)).trans ((S.cls_le (r.mono fun _ a => (S.e_mp _ _).trans_le (a _ rfl))).trans q)
theorem Into.post (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) {B : Mat R κ' κ} {y'} (h' : S.MatrixCarriesInto B y y') (m : SmallnessTransfers₂ κ κ') :
    S.Into (RenamingMatrixPairSets.of fun j => (B j * ·) '' 𝒜 j) x y' := of_iff.2 fun c =>
  let ⟨s, _, p, q, r⟩ := of_iff.1 h c
  ⟨s, _, p, h'.rep m q, r.mono fun j a _ ⟨t, k, e⟩ => by rw [← e, S.e_mp, ← Sub.map_map]; exact Sub.map_mono _ (a t k)⟩
theorem Into.pre (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) {A : Mat R ι ι'} {x'} (h' : S.MatrixCarriesInto A x' x) (m : SmallnessTransfers₂ ι ι') :
    S.Into (RenamingMatrixPairSets.of fun j => (· * A j) '' 𝒜 j) x' y := of_iff.2 fun c => by
  obtain ⟨s, s', p, q, r⟩ := of_iff.1 h c
  obtain ⟨u, u', p', q', r'⟩ := of_iff.1 h' c
  refine ⟨fun j => u j ⊓ S.e.symm ((S.e (s j)).comap (A j)), s', p'.trans (S.cls_le_iff.2 ((m _ (S.cls_le_iff.1 (q'.trans p))).of_le
    (r'.mono fun j a => ⟨sub_nonneg.2 (sub_length_mono le_sup_right), ?_⟩))), q, r.mono fun j a _ ⟨t, k, e⟩ => ?_⟩
  · rw [OrderIso.map_inf, OrderIso.apply_symm_apply, sup_eq_left.2 inf_le_left]
    exact (rel_comap _ _ _).trans (sub_le_sub_right (sub_length_mono (sup_le_sup_right (a _ rfl) _)) _)
  · rw [← e, ← Sub.map_map, OrderIso.map_inf, OrderIso.apply_symm_apply, Sub.map_inf_comap]
    exact (Sub.map_mono _ inf_le_right).trans (a t k)
namespace MatrixCarriesInto
theorem congr (h : S.MatrixCarriesInto t x y) (e : ∀ᶠ j in (b.U : Filter ℕ), t' j = t j) : S.MatrixCarriesInto t' x y := Into.one h (e.mono fun _ a => Submodule.subset_span a)
theorem mul {B : Mat R κ' κ} {y'} (h' : S.MatrixCarriesInto B y y') (h : S.MatrixCarriesInto t x y) (m : SmallnessTransfers₂ κ κ') : S.MatrixCarriesInto (fun j => B j * t j) x y' :=
  (Into.post h h' m).one (.of_forall fun _ => Submodule.subset_span ⟨_, rfl, rfl⟩)
theorem add (h : S.MatrixCarriesInto t x y) (h' : S.MatrixCarriesInto t' x y) : S.MatrixCarriesInto (fun j => t j + t' j) x y :=
  (Into.union h h').one (.of_forall fun _ => add_mem (Submodule.subset_span (.inl rfl)) (Submodule.subset_span (.inr rfl)))
theorem smul (h : S.MatrixCarriesInto t x y) (c : ∀ j, R j) : S.MatrixCarriesInto (fun j => c j • t j) x y :=
  Into.one h (.of_forall fun _ => Submodule.smul_mem _ _ (Submodule.subset_span rfl))
theorem zero : S.MatrixCarriesInto (fun _ => 0) x y := of_iff.2 fun _ => ⟨⊤, ⊥, le_top.trans (S.U ι).cls_top.ge, (S.U κ).cls_bot.le.trans bot_le,
  .of_forall fun _ _ m => by rw [m, Sub.map_zero_matrix]; exact bot_le⟩
theorem sum {I : Type} (s : Finset I) {t : I → Mat R κ ι} (h : ∀ i ∈ s, S.MatrixCarriesInto (t i) x y) : S.MatrixCarriesInto (fun j => ∑ i ∈ s, t i j) x y := by
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert a s n i => simpa only [Finset.sum_insert n] using (h a (by simp)).add (i fun _ m => h _ (by simp [m]))
theorem op (q : S.AsymptoticMatrixCondition t) (x) : S.MatrixCarriesInto t x (S.op t x) := le_of_rep fun c => let ⟨s, e⟩ := (S.U ι).surj (x.step c); ⟨s, e.ge, (S.op_step q x e).ge⟩
theorem eq (h : S.MatrixCarriesInto t x y) (q : S.AsymptoticMatrixCondition t) (l : y.mean ≤ x.mean) : S.op t x = y :=
  (congrArg _ (rename_eq_self_of_forall_eq_one (g := 1) (fun _ => rfl) x)).symm.trans (Into.eq h (.of_forall fun _ => ⟨rfl, rfl⟩) q l)
theorem nr (h : S.MatrixCarriesInto t x y) (s : ι.Sim κ) (n : S.AreNearMatrices t' t) : S.MatrixCarriesInto t' x y := le_of_rep fun c =>
  let ⟨u, e⟩ := (S.U ι).surj (x.step c); ⟨u, e.ge, (mp_nr s n u).trans (h.rep (.sim s.symm) e.le)⟩
end MatrixCarriesInto
theorem Into.blk {ν' : ExponentialSizeIndexSets b} (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) {𝒜' : ∀ j, Set (Matrix ((κ.mul ν').ι j) ((ι.mul ν).ι j) (R j))} (s : ∀ᶠ j in (b.U : Filter ℕ), ∀ T ∈ 𝒜' j, ∀ q' q,
    (Matrix.of fun a' a => T (a', q') (a, q)) ∈ Submodule.span (R j) (𝒜 j)) : S.Into (RenamingMatrixPairSets.of 𝒜') (S.cp 1 x) (S.cp 1 y) :=
  (h.tn 1 1).sp (s.mono fun _ a _ m => Submodule.subset_span ⟨m.1, fun q' q => Submodule.span_mono (by intro _ k; exact ⟨by simp, k⟩) (a _ m.2 q' q)⟩)
theorem MatrixCarriesInto.tn {ν' : ExponentialSizeIndexSets b} (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) {T : Mat R (κ.mul ν') (ι.mul ν)} (s : ∀ᶠ j in (b.U : Filter ℕ), ∀ q' q,
    (Matrix.of fun a' a => T j (a', q') (a, q)) ∈ Submodule.span (R j) (𝒜 j)) : S.MatrixCarriesInto T (S.cp 1 x) (S.cp 1 y) := h.blk (s.mono fun _ a _ m => m ▸ a)
theorem MatrixCarriesInto.carriesInto_aux_transfer (h : S.MatrixCarriesInto (ι := ι.mul ν) (κ := κ.mul ν) (fun j => t j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) (S.cp 1 x) (S.cp 1 y)) (m : SmallnessTransfers₂ (ι.mul ν) (κ.mul ν)) :
    S.MatrixCarriesInto t x y := le_of_rep fun c => by
  obtain ⟨s, e⟩ := (S.U ι).surj (x.step c)
  refine ⟨s, e.ge, le_of_map_le_map_of_inf cpN_inf (le_trans ?_ (h.rep m (S.step_copies_eq_class 1 x e).ge))⟩
  rw [ultraproductMap_class]
  refine S.cls_le (.of_forall fun j => ?_)
  rw [S.e_mp, S.embed_copies_one_eq_pi, S.embed_copies_one_eq_pi, S.e_mp, ← pi_bd]
  exact (congrArg (Sub.map · _) (by ext; simp [blockDiagonal_apply, one_apply])).le
theorem op_mean (q : S.AsymptoticMatrixCondition t) (x) : (S.op t x).mean = x.mean := by rw [S.op_eq q, mean_map_filtration]
theorem op_one' (x : S.X ι) : S.op (fun _ => 1) x = x := MatrixCarriesInto.eq (le_of_rep fun c => let ⟨s, e⟩ := (S.U ι).surj (x.step c)
  ⟨s, e.ge, (S.cls_le (.of_forall fun _ => ((S.e_mp _ _).trans (Sub.map_one _)).le)).trans e.le⟩) AsymptoticMatrixCondition.one le_rfl
theorem le_bd {θ : ∀ j, ν.ι j → Matrix (κ.ι j) (ι.ι j) (R j)} (Q : S.AsymptoticMatrixCondition (blockDiagonalFamily θ)) (q : ∀ j, ν.ι j) (Q' : S.AsymptoticMatrixCondition fun j => θ j (q j)) (x : S.X ι) :
    S.MatrixCarriesInto (κ := κ.mul ν) (fun j => mx _ (·, q j)) (S.op (fun j => θ j (q j)) x) (S.op (blockDiagonalFamily θ) (S.cp 1 x)) ∧
    S.MatrixCarriesInto (ι := κ.mul ν) (fun j => (mx _ (·, q j))ᵀ) (S.op (blockDiagonalFamily θ) (S.cp 1 x)) (S.op (fun j => θ j (q j)) x) := by
  constructor <;> refine of_iff.2 fun c => ?_ <;> obtain ⟨s, e⟩ := (S.U ι).surj (x.step c) <;>
    have p := S.op_step Q' x e <;> have p' := S.op_step Q _ (S.step_copies_eq_class 1 x e).symm
  · refine ⟨_, _, p.le, p'.ge, .of_forall fun j _ m => ?_⟩
    rw [m, S.e_mp, S.e_mp, S.embed_copies_one_eq_pi, pi_bd]
    refine map_le_pi fun q' => ?_
    by_cases h : q' = q j
    · exact ((congrArg (Sub.map · _) (by ext; simp [mx, h, one_apply])).trans (Sub.map_one _)).le.trans_eq (by rw [h])
    · exact ((congrArg (Sub.map · _) (by ext; simp [mx, h])).trans (Sub.map_zero_matrix _)).le.trans bot_le
  · refine ⟨_, _, p'.le, p.ge, .of_forall fun j _ m => ?_⟩
    rw [m, S.e_mp, S.e_mp, S.embed_copies_one_eq_pi, pi_bd]
    refine pi_map_le fun q' => ?_
    by_cases h : q' = q j
    · exact ((congrArg (Sub.map · _) (by ext; simp [mx, h, one_apply, eq_comm])).trans (Sub.map_one _)).le.trans_eq (by rw [h])
    · exact ((congrArg (Sub.map · _) (by ext; simp [mx, h])).trans (Sub.map_zero_matrix _)).le.trans bot_le
abbrev two (b : Base) : ExponentialSizeIndexSets b := { ι := fun _ => Bool, small := ⟨1, .of_forall fun j => by
  have := Real.log_two_lt_d9; have := b.ge j; simp only [card_bool, Nat.cast_ofNat]; linarith⟩ }
theorem all (𝒜 : ∀ j, Submodule (R j) (Matrix (ι.ι j) (ι.ι j) (R j))) (Γ : ∀ j, Subgroup (Matrix (ι.ι j) (ι.ι j) (R j))ˣ) {θ : Mat R ι ι} (q : S.AsymptoticMatrixCondition θ)
    (c : ∀ j, ∀ γ ∈ Γ j, Commute γ.1 (θ j) ∧ ∀ t ∈ 𝒜 j, Commute γ.1 t) (f : ∀ γ : ∀ j, Γ j, S.op (fun j => (γ j).1.1) x = x)
    (h : ∀ t : ∀ j, 𝒜 j, S.MatrixCarriesInto (fun j => (t j).1) x (S.op θ x)) : S.Into (RenamingMatrixPairSets.of fun j => {s | ∃ t ∈ 𝒜 j, ∃ γ ∈ Γ j, s = t * γ.1}) x (S.op θ x) := by
  have Q : S.AsymptoticMatrixCondition (blockDiagonalFamily (ν := two b) fun j i => cond i (θ j) 1) := ExponentialSizeIndexSets.Lil.congr (SmallnessTransfers₂.of (κ := ι.mul (two b)) 1 one_pos (.of_forall fun j => by
    simp only [card_prod, card_bool]; push_cast; linarith [ι.pos j]) _ q) fun j => by
      rw [S.rk_bd]; simp only [card_prod, card_bool, Fintype.sum_bool, cond, S.rk_one]; push_cast; ring
  obtain ⟨i₁, p₁⟩ := le_bd Q (fun _ => true) q x
  obtain ⟨i₀, p₀⟩ := le_bd Q (fun _ => false) AsymptoticMatrixCondition.one x
  simp only [cond, op_one'] at i₀ p₀ i₁ p₁
  have m : SmallnessTransfers₂ ι (ι.mul (two b)) := .of 1 one_pos (.of_forall fun j => by simp only [card_prod, card_bool]; push_cast; linarith [ι.pos j])
  have m' : SmallnessTransfers₂ (ι.mul (two b)) ι := .of 2 two_pos (.of_forall fun j => by simp [mul_comm])
  have e : ∀ j (i i' : Bool) (t : Matrix (ι.ι j) (ι.ι j) (R j)), mx (R j) (fun a : ι.ι j => (a, i)) * (t * (mx (R j) fun a : ι.ι j => (a, i'))ᵀ : Matrix (ι.ι j) (ι.ι j × Bool) _) = blE i t i' := fun j i i' t => by
    ext y z; simp [mul_apply, mx, blE, Prod.ext_iff, ite_and]; split_ifs <;> rfl
  let F : ∀ j, Multiplicative (𝒜 j) × Γ j →* Matrix (ι.ι j × Bool) (ι.ι j × Bool) (R j) := fun j =>
    { toFun := fun g => blE true g.2.1.1 true + blE false g.2.1.1 false + blE true (g.1.toAdd.1 * g.2.1.1) false
      map_one' := by ext ⟨a, i⟩ ⟨a', i'⟩; cases i <;> cases i' <;> simp [blE, one_apply]
      map_mul' := fun g g' => by
        have z : (g * g').1.toAdd.1 * (g * g').2.1.1 = g.2.1.1 * (g'.1.toAdd.1 * g'.2.1.1) + g.1.toAdd.1 * g.2.1.1 * g'.2.1.1 := by
          rw [← mul_assoc, ((c j _ g.2.2).2 _ g'.1.toAdd.2).eq]; simp [add_mul, mul_assoc, add_comm]
        simp only [z, add_mul, mul_add, blockElementary_mul]
        ext ⟨a, i⟩ ⟨a', i'⟩; cases i <;> cases i' <;> simp [blE, add_comm] }
  have k := into_stab (S := S) (ι := ι.mul (two b)) (fun j => ((1 : _ →* G j).prod (F j).toHomUnits).range) (x := S.op _ (S.cp 1 x)) fun γ => by
    choose g hg using fun j => (γ j).2
    rw [rename_eq_self_of_forall_eq_one fun j => by rw [← hg]; rfl]
    have u : S.AsymptoticMatrixCondition fun j => (g j).2.1.1 := .left (.refl _) (.of_forall fun j => ⟨_, (g j).2.1.inv_mul⟩)
    have a : S.MatrixCarriesInto (fun j => (g j).2.1.1) x x := by
      have := MatrixCarriesInto.op u x; rwa [f fun j => (g j).2] at this
    have a' : S.MatrixCarriesInto (fun j => (g j).2.1.1) (S.op θ x) (S.op θ x) := le_of_rep fun r => by
      obtain ⟨s, e⟩ := (S.U ι).surj (x.step r)
      refine ⟨_, (S.op_step q x e).le, le_trans (S.cls_le (.of_forall fun j => ?_)) (((MatrixCarriesInto.op q x).mul a .rfl).rep .rfl e.le)⟩
      rw [S.e_mp, S.e_mp, S.e_mp, Sub.map_map, (c j _ (g j).2.2).1.eq]
    refine MatrixCarriesInto.eq ((((i₁.mul (a'.mul p₁ .rfl) m).add (i₀.mul (a.mul p₀ .rfl) m)).add
      (i₁.mul (((h fun j => (g j).1.toAdd).mul a .rfl).mul p₀ .rfl) m)).congr (.of_forall fun j => ?_))
      (.left (.refl _) (.of_forall fun j => ⟨_, (γ j).1.2.inv_mul⟩)) le_rfl
    rw [e, e, e, ← hg]; rfl
  refine (((k.sp (𝒱' := RenamingMatrixPairSets.of fun j => Set.range (F j)) (.of_forall fun j p ⟨a, g, a'⟩ => Submodule.subset_span
    ⟨_, ⟨g, rfl⟩, Prod.ext a a'.symm⟩)).pre i₀ m').post p₁ m').span (.of_forall fun j _ ⟨t, a, γ, a', z⟩ =>
      Submodule.subset_span ⟨_, ⟨_, ⟨(.ofAdd ⟨t, a⟩, ⟨γ, a'⟩), rfl⟩, rfl⟩, ?_⟩)
  rw [z]; ext y w; simp [F, mul_apply (N := mx _ _), mul_apply (M := (mx _ _)ᵀ), mx, blE]
end UltrafilterModuleSystem

end JetModuleSystems
