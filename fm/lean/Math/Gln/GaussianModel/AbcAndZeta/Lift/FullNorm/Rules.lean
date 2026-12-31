import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Main
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField ModP ModP.DigitProfile Module
  LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

section Covers

variable {κ : Type} {a b : κ → DigitProfile} {θ : DigitProfile} {p m n w : ℕ} {lo hi : ℝ}

inductive IsWindowSum (p : ℕ) : ℕ → DigitProfile → Prop
  | mk {r g} (prime : p.Prime) (stack : IsIndicatorSum p r g) :
      IsWindowSum p (p ^ r) (ofCount g stack.measurable)

def HasWindowModulus (p m : ℕ) (a : κ → DigitProfile) : Prop :=
  ∃ θ, IsWindowSum p m θ ∧ EqOneOnSupport θ a

theorem isWindowSum_window (hp : p.Prime) (hlo : 0 < lo) (n w) :
    IsWindowSum p (p ^ (n * w)) (window n lo (p ^ w * lo)) :=
  window_eq_ofCount ▸ .mk hp ((IsIndicatorSum.indicator (mod_cast hp.one_le) hlo w).nsmul n)

theorem IsWindowSum.logMass_eq (h : IsWindowSum p m θ) : logMass θ = Real.log m := by
  obtain ⟨prime, stack⟩ := h
  simp [stack.logMass_ofCount_eq_mul_log (mod_cast prime.one_le)]

theorem IsWindowSum.isIndicator (h : IsWindowSum p m θ) : IsIndicator fun _ : κ => θ := by
  cases h
  grind [IsIndicator, ofCount_apply]

theorem IsWindowSum.isCompactlySupported (h : IsWindowSum p m θ) : θ.IsCompactlySupported :=
  h.rec fun _ stack => stack.isCompactlySupported_ofCount

theorem IsWindowSum.hasWindowModulus (h : IsWindowSum p m θ) :
    HasWindowModulus p m fun _ : κ => θ :=
  ⟨θ, h, fun k j μ => (h.isIndicator k j μ).resolve_left⟩

theorem HasWindowModulus.of_le (h : HasWindowModulus p m b) (le : a ≤ b) : HasWindowModulus p m a :=
  h.imp fun _ => .imp_right (·.of_le le)

theorem _root_.IsIndicatorSum.hasWindowModulus {r : ℕ} {g : ℝ → ℕ} (h : IsIndicatorSum p r g)
    (hp : p.Prime) (le : r ≤ n) :
    HasWindowModulus p (p ^ n) fun _ : κ => ofCount g h.measurable := by
  have filled : IsIndicatorSum p n (g + (n - r) • (Set.Ioc (1 : ℝ) (p * 1)).indicator 1) := by
    simpa [le] using h.add ((IsIndicatorSum.zero.succ one_pos).nsmul (n - r))
  exact ⟨_, .mk hp filled, fun _ j μ => by grind [ofCount_apply, Pi.add_apply]⟩

theorem HasWindowModulus.smul (h : HasWindowModulus p m a) (s : ℝ≥0) :
    HasWindowModulus p m (s • a) :=
  h.imp fun _ => .imp_right fun full k j μ ne => full k j μ (right_ne_zero_of_mul ne)

theorem HasWindowModulus.left_of_add (h : HasWindowModulus p m (a + b)) : HasWindowModulus p m a :=
  h.of_le (by simp)

theorem HasWindowModulus.right (h : HasWindowModulus p m (a + b)) : HasWindowModulus p m b :=
  h.of_le (by simp)

theorem HasWindowModulus.isCompactlySupported (h : HasWindowModulus p m a) (k : κ) :
    (a k).IsCompactlySupported := by
  obtain ⟨_, sum, full⟩ := h
  obtain ⟨_, _, pos, _, inside⟩ := sum.isCompactlySupported
  exact ⟨_, _, pos, _, fun j μ ne => inside ((full k j μ ne).trans_ne one_ne_zero)⟩

theorem IsWindowSum.profileInner_self_le [Fintype κ] {s : ℝ≥0} (h : IsWindowSum p m θ)
    (le : a ≤ s • fun _ => θ) :
    profileInner a a ≤ s ^ 2 * (Fintype.card κ * Real.log m) :=
  have compact (k : κ) : ((s • fun _ => θ : κ → _) k).IsCompactlySupported :=
    h.isCompactlySupported.smul s
  calc _ ≤ profileInner (s • fun _ => θ) (s • fun _ => θ) := profileInner_mono compact le le
    _ = _ := by
        rw [profileInner_smul_right, profileInner_comm, profileInner_smul_right,
          h.isIndicator.profileInner_self]
        simp [profileMass, h.logMass_eq, sq, mul_assoc]

theorem hasWindowModulus_of_isSupportedIn (hp : p.Prime) (hlo : 0 < lo) (hw : hi ≤ p ^ w * lo)
    (inside : ∀ k, (a k).IsSupportedIn n lo hi) : HasWindowModulus p (p ^ (n * w)) a :=
  ⟨_, isWindowSum_window hp hlo n w, eqOneOnSupport_window (inside · |>.mono le_rfl le_rfl hw)⟩

end Covers

variable {L : Type} [Field L] [NumberField L] {κ κ' ι α β : Type} [Fintype κ] [Fintype κ']
  {a b : κ → DigitProfile} {a' : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 L}
  {U : SampleSpace → κ' → 𝓞 L} {Z : SampleSpace → α} {Z' : SampleSpace → β} {ϱ : ℝ≥0}
  {X : FiltrationCone L}

namespace HasFullNorm

theorem inner_digitPoint_of_le (h : HasFullNorm X a V) {c} (le : b ≤ a) (le' : c ≤ a) :
    ⟪X.digitPoint b V, X.digitPoint c V⟫ = profileInner b c := by
  classical
  rw [← X.isConeEmbedding_reduce.map_inner, (h.of_le le).reduce_digitPoint,
    (h.of_le le').reduce_digitPoint, h.inner_limitDigitFiltration le le']

theorem norm_sq_eq (h : HasFullNorm X a V) : ‖X.digitPoint a V‖ ^ 2 = profileInner a a :=
  (inner_self _).symm.trans (h.inner_digitPoint_of_le le_rfl le_rfl)

theorem absorbsTranslation [DecidableEq κ] (h : HasFullNorm X a V) :
    X.AbsorbsTranslation a V (X.reduce (X.digitPoint a V)) :=
  h.reduce_digitPoint ▸ X.absorbsTranslation_limitDigitFiltration h.isCompactlySupported h.isLocal

theorem digitPoint_eq_info_of_entropy_eq_profileMass (h : HasFullNorm X a V)
    (indicator : IsIndicator a) (flat : Uniform Z)
    (hV : V.FactorsThrough Z) (entropy_eq : entropy Z = profileMass a) :
    digitPoint a V = info X Z := by
  have norm_sq : ‖X.digitPoint a V‖ ^ 2 = profileMass a :=
    h.norm_sq_eq.trans indicator.profileInner_self
  have seen : ⟪digitPoint a V, info X Z⟫ = profileMass a := h.inner_digitPoint_info flat hV
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    (by linarith [norm_info_sq (X := X) flat.isLocal])

theorem digitPoint_add_coneAdd_of_absorbsTranslation [DecidableEq κ] (h : HasFullNorm X a V) {y : X}
    (absorbs : X.AbsorbsTranslation a V' (X.reduce y)) (hV' : IsLocal V')
    (obtuse : ⟪X.digitPoint a V, y⟫ ≤ 0) :
    X.digitPoint a (V + V') ∔ y = X.digitPoint a V ∔ y := by
  have embeds := X.isConeEmbedding_reduce
  have eq : X.limitDigitFiltration a (V + V') ∔ X.reduce y =
      X.limitDigitFiltration a V ∔ X.reduce y :=
    h.limitDigitFiltration_add_coneAdd absorbs hV'
      (by rwa [← h.reduce_digitPoint, embeds.map_inner])
  have sum : HasFullNorm X a (V + V') := ⟨h.isCompactlySupported, h.isLocal.add hV', by
    rw [← dist_coneAdd_self, eq, dist_coneAdd_self, h.norm_limitDigitFiltration_sq]⟩
  refine embeds.isometry.injective ?_
  rw [embeds.map_coneAdd, embeds.map_coneAdd, sum.reduce_digitPoint, h.reduce_digitPoint, eq]

theorem digitPoint_add_coneAdd_info (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) (le : a ≤ ϱ • 1) :
    X.digitPoint a (V + V') ∔ ϱ • info X Z = X.digitPoint a V ∔ ϱ • info X Z := by
  classical
  exact h.digitPoint_add_coneAdd_of_absorbsTranslation
    (X.absorbsTranslation_info indep.right hV' le)
    (indep.right.of_factorsThrough hV')
    (indep.inner_nonpos dependsOnVar_digitPoint ((dependsOnVar_info indep.right).nnreal_smul ϱ))

theorem add_of_independent (h : HasFullNorm X a V) (indep : Independent V V') :
    HasFullNorm X a (V + V') := by
  classical
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  refine (hasFullNorm_and_reduce_eq h.isCompactlySupported (h.isLocal.add indep.right) ?_).1
  rw [← dist_coneAdd_self _ (ϱ • info X V'), h.digitPoint_add_coneAdd_info indep .rfl le,
    dist_coneAdd_self, h.norm_sq_eq]

theorem inner_digitPoint_add_nonpos (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) {x : X} (hx : DependsOnVar x Z) :
    ⟪x, digitPoint a (V + V')⟫ ≤ 0 := by
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  have on_Z := (dependsOnVar_info (X := X) indep.right).nnreal_smul ϱ
  set f := ϱ • info X Z
  rw [← add_le_iff_nonpos_left (b := ⟪x, f⟫)]
  calc ⟪x, digitPoint a (V + V')⟫ + ⟪x, f⟫ ≤ ⟪x, digitPoint a V ∔ f⟫ := by
        grw [inner_add_inner_le, h.digitPoint_add_coneAdd_info indep hV' le]
    _ ≤ ⟪x, f⟫ := by
        simpa only [inner_comm x] using indep.inner_coneAdd_le dependsOnVar_digitPoint on_Z hx

theorem digitPoint_sub_coneAdd_digitPoint (h : HasFullNorm X a V) (h' : HasFullNorm X b V')
    (le : a ≤ b) (obtuse : ⟪X.digitPoint a V, digitPoint b V'⟫ ≤ 0) :
    X.digitPoint a (V' - V) ∔ digitPoint b V' = digitPoint a V ∔ digitPoint b V' := by
  classical
  have sign : X.digitPoint a (V + (-1 : 𝓞 L) • V') = digitPoint a (V' - V) := by
    simpa [sub_eq_add_neg,
      add_comm V] using digitPoint_smul_right (h'.isLocal.sub h.isLocal) (r := -1)
  rw [← sign,
    h.digitPoint_add_coneAdd_of_absorbsTranslation (h'.absorbsTranslation.smul_of_le le (-1))
    (h'.isLocal.comp ((-1 : 𝓞 L) • ·)) obtuse]

theorem of_digitPoint_eq (h : HasFullNorm X a V) (hV' : IsLocal V')
    (eq : X.digitPoint a V' = digitPoint a V) :
    HasFullNorm X a V' := by
  classical
  exact (hasFullNorm_and_reduce_eq h.isCompactlySupported hV' (by rw [eq, h.norm_sq_eq])).1

theorem linearMap {γ : DigitProfile} (h : HasFullNorm X (fun _ => γ) V)
    {T : (κ → 𝓞 L) →ₗ[𝓞 L] κ → 𝓞 L} (hT : T.det ≠ 0) : HasFullNorm X (fun _ => γ) (T ∘ V) := by
  classical
  exact h.of_digitPoint_eq (h.isLocal.comp T) (X.digitPoint_linearMap h.isLocal hT (by simp))

theorem inner_digitPoint (h : HasFullNorm X (a + b) V) :
    ⟪X.digitPoint a V, digitPoint b V⟫ = profileInner a b :=
  h.inner_digitPoint_of_le (by simp) (by simp)

theorem digitPoint_add (h : HasFullNorm X (a + b) V) :
    X.digitPoint (a + b) V = digitPoint a V ∔ digitPoint b V := by
  classical
  apply digitPoint_eq_of_reduce_eq
  rw [X.isConeEmbedding_reduce.map_coneAdd, h.limitDigitFiltration_add,
    (h.of_le (by simp)).reduce_digitPoint, (h.of_le (by simp)).reduce_digitPoint]

theorem digitPoint_sumElim (h : HasFullNorm X (Sum.elim a a') (concat V U)) :
    X.digitPoint (Sum.elim a a') (concat V U) = digitPoint a V ∔ digitPoint a' U := by
  have split : Sum.elim a a' = Sum.elim a (0 : κ' → _) + Sum.elim (0 : κ → _) a' := by
    simp [← Sum.elim_add_add]
  rw [split] at h ⊢
  rw [h.digitPoint_add, ← X.digitPoint_comp .inl h.isLocal (by simp),
    ← X.digitPoint_comp .inr h.isLocal (by simp)]
  rfl

theorem digitPoint_sum {I : Finset ι} {a : ι → κ → DigitProfile}
    (h : HasFullNorm X (∑ i ∈ I, a i) V) :
    X.digitPoint (∑ i ∈ I, a i) V = coneSum I fun i => digitPoint (a i) V := by
  symm
  refine coneSum_induction_on
    (P := fun J x => HasFullNorm X (∑ i ∈ J, a i) V → x = digitPoint (∑ i ∈ J, a i) V) I
    (fun _ => X.digitPoint_zero.symm) (fun i _ J hi x ih full => ?_) h
  rw [Finset.sum_cons] at full ⊢
  rw [ih (full.of_le (by simp)), full.digitPoint_add]

theorem condProj_digitPoint_add_coneAdd_info (h : HasFullNorm X a V') (indep : Independent Z Z')
    (hV : V.FactorsThrough Z) (hV' : V'.FactorsThrough Z') (le : a ≤ ϱ • 1) :
    condProj Z' (digitPoint a (V + V') ∔ ϱ • info X Z) = digitPoint a V' := by
  have on_Z' : DependsOnVar (X.digitPoint a V') Z' := dependsOnVar_digitPoint.mono hV'
  rw [add_comm, h.digitPoint_add_coneAdd_info (indep.symm.mono hV' .rfl) hV le, coneAdd_comm,
    indep.condProj_coneAdd ((dependsOnVar_info indep.left).nnreal_smul ϱ) on_Z' .rfl,
    on_Z'.condProj_eq_self]

theorem inner_digitPoint_nonneg (h : HasFullNorm X a V) {x : X} [IsCentered x]
    (hx : IsFinitelySupported x) : 0 ≤ ⟪x, digitPoint a V⟫ := by
  classical
  obtain ⟨I, hI⟩ := hx
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  obtain ⟨d, ω⟩ : Σ d, Basis (Fin d) ℤ (κ → 𝓞 L) := ⟨_, finBasis ..⟩
  obtain ⟨B, short⟩ := exists_coordLE ω h.isLocal.finite_range
  suffices near : ∀ K : ℕ, 1 ≤ K → 0 ≤ ⟪x, digitPoint a V⟫ + 4 * ϱ * (2 * √d / K) * ‖x‖ by
    have limit :=
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * √d)).const_mul (4 * ϱ : ℝ)).mul_const ‖x‖
    simpa using ge_of_tendsto (limit.const_add _) (Filter.eventually_atTop.2 ⟨1, near⟩)
  intro K one_le
  obtain ⟨E, hE, apart⟩ :=
    ((isLocal_pattern I).prodMk h.isLocal).exists_uniform_independent (Fin d → ZMod (K ^ 4 * B + 1))
  let D := boxRep ω ∘ E
  have fresh : Independent D (pair (pattern I) V) := apart.comp_left _
  let f := ϱ • info X D
  have on_D : DependsOnVar f D := (dependsOnVar_info fresh.left).nnreal_smul ϱ
  replace hI : DependsOnVar x (pair (pattern I) V) := hI.pair_left V
  have absorbed := calc ⟪x, digitPoint a (D + V)⟫
    _ = ⟪x, digitPoint a (V + D)⟫ + ⟪x, f⟫ := by
        rw [fresh.symm.inner_eq_zero hI on_D, add_zero, add_comm V]
    _ ≤ ⟪x, digitPoint a V ∔ f⟫ := by
        grw [inner_add_inner_le,
          h.digitPoint_add_coneAdd_info fresh.of_pair_right.symm .rfl bounded]
    _ = ⟪x, digitPoint a V⟫ := by
        rw [inner_comm, coneAdd_comm, inner_comm x,
          fresh.inner_coneAdd_left on_D (dependsOnVar_digitPoint.pair_right _) hI]
  let S := boxRep ω ∘ (E + coordMod ω _ ∘ V)
  have indep : Independent S (pair (pattern I) V) :=
    (hE.add_comp_and_independent apart (coordMod ω _ ·.2)).2.comp_left _
  have near : dist (X.digitPoint a (D + V)) (digitPoint a S) ≤ 4 * ϱ * (2 * √d / K) := by
    grw [X.dist_digitPoint_le_mul_sqrt_entropy (fresh.left.add h.isLocal) indep.left bounded,
      (short V (⟨·, rfl⟩)).sqrt_entropy_carry_le hE apart.of_pair_right (K := K)
        (mod_cast one_le) (by simp), Fintype.card_fin]
  calc 0 = ⟪digitPoint a S, x⟫ := (indep.inner_eq_zero dependsOnVar_digitPoint hI).symm
    _ ≤ _ := by grw [inner_le_inner_add_of_dist_le near x, inner_comm, absorbed]

end HasFullNorm

variable {Λ : Type} [CommRing Λ] {C : SplittingHoms L Λ κ} {U V T : SampleSpace → Λ} {p m q : ℕ}
    {s : ℝ≥0}

theorem SplittingHoms.digitPoint_add_smul_coneAdd_info (h : HasFullNorm X a (C.hom ∘ V))
    (indep : Independent V Z) (hT : T.FactorsThrough Z) (hq : q ≠ 0) (le : a ≤ s • 1) :
    C.digitPoint X a (T + q • V) ∔ s • info X Z = C.digitPoint X a V ∔ s • info X Z := by
  let W := (q : 𝓞 L) • C.hom ∘ V
  have apart : Independent W Z := indep.comp_left ((q : 𝓞 L) • C.hom ·)
  have same : X.digitPoint a W = C.digitPoint X a V := digitPoint_smul_right h.isLocal (mod_cast hq)
  have image : C.hom ∘ (T + q • V) = W + C.hom ∘ T := by simp [W, funext_iff, add_comm]
  rw [← same, SplittingHoms.digitPoint, image]
  exact (h.of_digitPoint_eq apart.left same).digitPoint_add_coneAdd_info apart (hT.comp_left _) le

variable [DecidableEq κ] {ω : Basis κ ℤ Λ}

namespace IsWindowSum

variable {θ : DigitProfile}

theorem reducedDigitPoint_digitPoint {Φ : LocalFrame X Λ κ κ} (h : IsWindowSum Φ.p m θ)
    (hV : UniformMod Φ.basis m V Z) :
    Φ.reducedDigitPoint (fun _ => θ) V = Φ.reducedInfo (coordMod Φ.basis m ∘ V) := by
  obtain @⟨r, g, -, stack⟩ := h
  exact Φ.reducedDigitPoint_ofCount_eq_reducedInfo (ρ := fun j => coordMod Φ.basis (Φ.p ^ j))
    (by simp) Φ.isResidueStep_coordMod stack hV.isLocal hV.uniform

variable (h : IsWindowSum p m θ)
include h

theorem hasFullNorm_hom (hV : UniformMod ω m V Z) : HasFullNorm X (fun _ => θ) (C.hom ∘ V) := by
  obtain ⟨P, rfl⟩ := ResiduePoint.exists_p_eq L (h.rec fun prime _ => prime)
  let Φ : LocalFrame X Λ κ κ := ⟨C, P, ω⟩
  refine (hasFullNorm_and_reduce_eq (fun _ => h.isCompactlySupported) (hV.isLocal.comp _)
    (ge_of_eq ?_)).1
  calc ‖C.digitPoint X _ V‖ ^ 2 = ‖Φ.reducedInfo (coordMod ω m ∘ V)‖ ^ 2 := by
        rw [← h.reducedDigitPoint_digitPoint (Φ := Φ) hV, Φ.norm_red]
    _ = entropy (coordMod ω m ∘ V) := by rw [Φ.norm_red, norm_info_sq hV.uniform.isLocal]
    _ = _ := by
        simp [entropy_eq_card_mul_log hV.uniform, h.isIndicator.profileInner_self,
          profileMass, h.logMass_eq]

variable (ω) in
theorem digitPoint_eq_info {E : SampleSpace → κ → ZMod m} (hE : Uniform E) :
    C.digitPoint X (fun _ => θ) (boxRep ω ∘ E) = info X E :=
  (h.hasFullNorm_hom
    (uniformMod_boxRep ω hE
      hE.isLocal.independent_unit)).digitPoint_eq_info_of_entropy_eq_profileMass
    h.isIndicator hE (.comp_left .rfl (C.hom ∘ boxRep ω))
      (by simp [entropy_eq_card_mul_log hE, profileMass, h.logMass_eq])

end IsWindowSum

theorem hasFullNorm_window_val (hp : p.Prime) {l : ℝ} (pos : 0 < l) {n w : ℕ}
    {E : SampleSpace → κ → ZMod (p ^ (n * w))} (hE : Uniform E) :
    HasFullNorm X (fun _ => window n l (p ^ w * l)) fun o k => (E o k).val := by
  have := Fact.mk hp
  convert (isWindowSum_window hp pos n w).hasFullNorm_hom (C := .intCoordinates L κ)
    (uniformMod_boxRep (Pi.basisFun ℤ κ) hE hE.isLocal.independent_unit)
  simp [boxRep, SplittingHoms.intCoordinates]

namespace HasWindowModulus

theorem hasFullNorm_hom (h : HasWindowModulus p m a) (hV : UniformMod ω m V Z) :
    HasFullNorm X a (C.hom ∘ V) :=
  let ⟨_, sum, full⟩ := h
  (sum.hasFullNorm_hom hV).of_le_smul (full.le_smul (exists_le_smul_one a).choose_spec)

theorem hasFullNorm_intCast (h : HasWindowModulus p m a) {Y : SampleSpace → κ → ℤ}
    (hY : UniformMod (Pi.basisFun ℤ κ) m Y Z) :
    HasFullNorm X a fun o k => Y o k :=
  h.hasFullNorm_hom (C := .intCoordinates L κ) hY

theorem digitPoint_add (h : HasWindowModulus p m (a + b)) (hV : UniformMod ω m V Z) :
    C.digitPoint X (a + b) V = C.digitPoint X a V ∔ C.digitPoint X b V :=
  (h.hasFullNorm_hom hV).digitPoint_add

theorem inner_digitPoint_eq_profileInner (h : HasWindowModulus p m (a + b))
    (hV : UniformMod ω m V Z) :
    ⟪C.digitPoint X a V, C.digitPoint X b V⟫ = profileInner a b :=
  (h.hasFullNorm_hom hV).inner_digitPoint

variable {Φ : LocalFrame X Λ κ κ} (h : HasWindowModulus Φ.p m a) (le : b ≤ a)
  (uniform : UniformMod (Φ.basis.prod Φ.basis) m (pair V U))
include h le uniform

theorem digitPoint_pairSheetImages : X.digitPoint (Sum.elim a b) (Φ.pairSheetImages V U) =
    Φ.digitPoint X a V ∔ Φ.digitPoint X b U :=
  have covers : HasWindowModulus Φ.p m (Sum.elim a b) :=
    h.imp fun _ => .imp_right fun full => Sum.rec full (full.of_le le)
  HasFullNorm.digitPoint_sumElim (covers.hasFullNorm_hom (C := Φ.prod) uniform)

theorem coneAdd_digitPoint_add_smul (r : Λ) :
    Φ.digitPoint X a V ∔ Φ.digitPoint X b (U + r • V) =
      Φ.digitPoint X a V ∔ Φ.digitPoint X b U := by
  let T := Matrix.toLin' (m := κ ⊕ κ) (n := κ ⊕ κ) (.fromBlocks 1 0 (.diagonal (Φ.hom r)) 1)
  have sheared : Φ.pairSheetImages V (U + r • V) = T ∘ Φ.pairSheetImages V U := funext fun o => by
    simp [T, Matrix.fromBlocks_mulVec, funext_iff, Matrix.mulVec_diagonal, add_comm]
  rw [← h.digitPoint_pairSheetImages le (uniform.swap.pair_add_smul r).swap,
    ← h.digitPoint_pairSheetImages le uniform, sheared]
  exact X.digitPoint_linearMap (Φ.isLocal_pairSheetImages uniform.fst.isLocal uniform.snd.isLocal)
    (by simp [T]) (by simp +contextual [T, Matrix.one_apply, Matrix.diagonal_apply, le _])

end HasWindowModulus

end FiltrationCone
