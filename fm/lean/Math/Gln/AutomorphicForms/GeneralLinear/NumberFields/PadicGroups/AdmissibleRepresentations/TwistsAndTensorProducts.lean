import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Subquotients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.LeviRepresentation

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ}

theorem eq_one_of_pow {z : ℂ} (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1 / 2) : z = 1 := by
  have key (j : ℕ) : (3 / 2) ^ j * ‖z - 1‖ ≤ ‖z ^ 2 ^ j - 1‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a : 3 / 2 ≤ ‖z ^ 2 ^ j + 1‖ := by
        have := norm_sub_le (z ^ 2 ^ j + 1) (z ^ 2 ^ j - 1)
        rw [show z ^ 2 ^ j + 1 - (z ^ 2 ^ j - 1) = 2 by ring, Complex.norm_two] at this
        linarith [h (2 ^ j)]
      rw [show z ^ 2 ^ (j + 1) - 1 = (z ^ 2 ^ j + 1) * (z ^ 2 ^ j - 1) by ring, norm_mul, pow_succ', mul_assoc]
      gcongr
  by_contra c
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / 2 / ‖z - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 c))] at hj
  linarith [key j, h (2 ^ j)]
theorem exists_level_hom {χ : GLv v n →* ℂ} (h : Continuous χ) : ∃ e : Level v, ∀ κ ∈ e.grp n, χ κ = 1 :=
  (Level.exists_grp_subset (h.tendsto' 1 1 χ.map_one (Metric.ball_mem_nhds 1 one_half_pos))).imp fun e a κ b => eq_one_of_pow fun k => by
    simpa [dist_eq_norm] using a ((e.sub n).pow_mem b k)
theorem exists_level_char {χ : (kv v)ˣ →* ℂ} (h : Continuous χ) (n : ℕ) : ∃ e : Level v, ∀ κ ∈ e.grp n, χ (GeneralLinearGroup.det κ) = 1 := exists_level_hom (χ := χ.comp GeneralLinearGroup.det) (h.comp GeneralLinearGroup.continuous_det)
theorem continuous_absHom (s : ℂ) : Continuous (absHom s : (kv v)ˣ →* ℂ) := continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp (Units.continuous_val.norm.log fun z => norm_ne_zero_iff.2 z.ne_zero)))
theorem char_ne_zero (χ : (kv v)ˣ →* ℂ) (z : (kv v)ˣ) : χ z ≠ 0 := ((Group.isUnit z).map χ).ne_zero
def twistRep {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLv v n) V) (χ : (kv v)ˣ →* ℂ) : Representation ℂ (GLv v n) V where
  toFun g := χ (GeneralLinearGroup.det g) • ρ g
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, smul_mul_smul_comm]
@[simp] theorem twistRep_apply {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLv v n) V) (χ : (kv v)ˣ →* ℂ) (g x) : twistRep ρ χ g x = χ (GeneralLinearGroup.det g) • ρ g x := rfl
theorem Adm.admissible_twist (π : Adm v n) {χ : (kv v)ˣ →* ℂ} (h : Continuous χ) : IsAdmissible (twistRep π.ρ χ) := by
  obtain ⟨e, he⟩ := exists_level_char h n
  refine isAdmissible_iff.2 ⟨smooth_iff.2 fun x => ?_, fun e' => ?_⟩
  · filter_upwards [smooth_iff.1 π.smooth x, e.mem_nhds n] with g a b
    rw [twistRep_apply, a, he g b, one_smul]
  · obtain ⟨d, a, b⟩ := e.exists_le e'
    exact Submodule.finiteDimensional_of_le (S₂ := π.fixed d) fun x hx κ c => by simpa [he κ (Level.mono a c)] using hx κ (Level.mono b c)
theorem Irr.irreducible_twist (π : Irr v n) (χ : (kv v)ˣ →* ℂ) : (twistRep π.ρ χ).IsIrreducible := isIrreducible_iff.2 ⟨inferInstance, fun S hS =>
  have ⟨_, a, b⟩ := sub_ne_bot.1 hS; Subrepresentation.toSubmodule_injective (π.submodule_eq_top b fun g => (S.toSubmodule.smul_mem_iff (char_ne_zero χ _)).1 (S.apply_mem_toSubmodule g a))⟩
abbrev Adm.twist (π : Adm v n) (χ : (kv v)ˣ →* ℂ) (h : Continuous χ) : Adm v n := ⟨π.V, twistRep π.ρ χ, π.admissible_twist h⟩
namespace Irr
abbrev twist (π : Irr v n) (χ : (kv v)ˣ →* ℂ) (h : Continuous χ) : Irr v n := ⟨π.toAdm.twist χ h, π.pos, π.irreducible_twist χ⟩
variable {π π' π'' σ σ' : Irr v n} {χ χ' : (kv v)ˣ → ℂ}
theorem twist_twist (π : Irr v n) (χ : (kv v)ˣ →* ℂ) (h : Continuous χ) : π.Twist (π.twist χ h) χ := ⟨.refl _ _, fun _ _ => rfl⟩
theorem exists_twist (π : Irr v n) (s : ℂ) : ∃ π', π.Twist π' (absPow s) := ⟨_, π.twist_twist (absHom s) (continuous_absHom s)⟩
theorem twist_one : π.Twist π' 1 ↔ π.Iso π' := by simp only [Twist, iso_iff, Pi.one_apply, one_smul, eq_comm]
theorem Twist.trans (h : π.Twist π' χ) (h' : π'.Twist π'' χ') : π.Twist π'' (χ * χ') := have ⟨f, a⟩ := h; have ⟨f', b⟩ := h'
  ⟨f.trans f', fun g x => by rw [LinearEquiv.trans_apply, b, a, map_smul, smul_smul, mul_comm]; rfl⟩
theorem Twist.ne_zero (h : π.Twist π' χ) (g : GLv v n) : χ (GeneralLinearGroup.det g) ≠ 0 := fun c =>
  have ⟨f, a⟩ := h; have ⟨x, b⟩ := exists_ne (0 : π.V); rep_ne_zero g (f.map_ne_zero_iff.2 b) (by rw [a, c, zero_smul])
theorem Twist.of_eq (h : π.Twist π' χ) (e : ∀ g : GLv v n, χ (GeneralLinearGroup.det g) = χ' (GeneralLinearGroup.det g)) : π.Twist π' χ' := h.imp fun _ a g x => e g ▸ a g x
theorem Twist.symm (h : π.Twist π' χ) : π'.Twist π χ⁻¹ := have ⟨f, a⟩ := h
  ⟨f.symm, fun g => f.surjective.forall.2 fun x => by simp [a, smul_smul, h.ne_zero g]⟩
theorem Twist.congr (h : π.Twist π' χ) (a : π.Iso σ) (b : π'.Iso σ') : σ.Twist σ' χ := by simpa using ((twist_one.2 a.symm).trans h).trans (twist_one.2 b)
theorem Twist.iso_iff (h : π.Twist π' χ) (h' : σ.Twist σ' χ) : π.Iso σ ↔ π'.Iso σ' := 
  ⟨fun a => twist_one.1 ((h.symm.trans (h'.congr a.symm (.refl _))).of_eq fun g => inv_mul_cancel₀ (h.ne_zero g)),
    fun a => twist_one.1 ((h.trans (h'.congr (.refl _) a.symm).symm).of_eq fun g => mul_inv_cancel₀ (h.ne_zero g))⟩
theorem Twist.absPow_add {s s' : ℂ} (h : π.Twist π' (absPow s)) (h' : π'.Twist π'' (absPow s')) : π.Twist π'' (absPow (s + s')) := (h.trans h').of_eq fun _ => (LocalBijection.absPow_add ..).symm
theorem Twist.absPow_neg {s : ℂ} (h : π.Twist π' (absPow s)) : π'.Twist π (absPow (-s)) := h.symm.of_eq fun _ => (LocalBijection.absPow_neg ..).symm
theorem twist_zero : π.Twist π' (absPow 0) ↔ π.Iso π' := by rw [← twist_one, show absPow 0 = (1 : (kv v)ˣ → ℂ) from funext absPow_zero]
theorem Twist.central (h : π.Twist π' χ) (z : (kv v)ˣ) : π'.central z = χ (z ^ n) * π.central z := have ⟨f, a⟩ := h
  π'.scalar_unique <| f.surjective.forall.2 fun x => by rw [← scalarMatrix_action_eq_central_smul, a, scalarMatrix_action_eq_central_smul, det_partialScalar le_rfl, map_smul, smul_smul]
theorem Twist.mem_coeffs {χ : (kv v)ˣ →* ℂ} (h : π.Twist π' χ) (hχ : Continuous χ) {c} : c ∈ coeffs π'.ρ ↔ ∃ c' ∈ coeffs π.ρ, c = Pairs.twist χ c' := by
  obtain ⟨f, a⟩ := h
  obtain ⟨e, he⟩ := exists_level_char hχ n
  have key (l : Module.Dual ℂ π'.V) : SmoothVector π'.ρ.dual l ↔ SmoothVector π.ρ.dual (l ∘ₗ f.toLinearMap) := by
    refine smooth_dual_iff.trans (Iff.trans ⟨?_, ?_⟩ smooth_dual_iff.symm) <;> rintro ⟨e', b⟩ <;> obtain ⟨d, i, j⟩ := e.exists_le e' <;> refine ⟨d, fun κ c => ?_⟩
    · exact fun x => by simpa [a, he κ (Level.mono i c)] using b κ (Level.mono j c) (f x)
    · exact f.surjective.forall.2 fun x => by simpa [a, he κ (Level.mono i c)] using b κ (Level.mono j c) x
  refine ⟨fun ⟨y, l, b, c⟩ => ?_, fun ⟨_, ⟨x, l, b, rfl⟩, c⟩ => ⟨f x, l ∘ₗ f.symm.toLinearMap, (key _).2 (by simpa [LinearMap.comp_assoc] using b), c.trans (funext fun g => by simp [Pairs.twist, a, mul_comm])⟩⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  exact ⟨_, ⟨x, _, (key l).1 b, rfl⟩, c.trans (funext fun g => by simp [Pairs.twist, a, mul_comm])⟩
theorem Twist.supercuspidal {χ : (kv v)ˣ →* ℂ} (h : π.Twist π' χ) (hχ : Continuous χ) : π.Supercuspidal ↔ π'.Supercuspidal := 
  ⟨fun a _ hc => have ⟨c', b, e⟩ := (h.mem_coeffs hχ).1 hc; (a c' b).imp fun _ d => ⟨d.1, fun g i => d.2 g fun j => i (by simp [e, Pairs.twist, j])⟩,
    fun a c hc => (a _ ((h.mem_coeffs hχ).2 ⟨c, hc, rfl⟩)).imp fun _ d => ⟨d.1, fun g i => d.2 g (mul_ne_zero i (char_ne_zero χ _))⟩⟩
theorem Embeds.twist {χ : (kv v)ˣ →* ℂ} {h : m + m' = n} {τ σ : Irr v m} {τ' σ' : Irr v m'} (a : π.Embeds h τ τ') (b : π.Twist π' χ) (c : τ.Twist σ χ) (d : τ'.Twist σ' χ) : π'.Embeds h σ σ' := by
  obtain ⟨ℓ, l0, a⟩ := a
  obtain ⟨f, b⟩ := b
  obtain ⟨f₁, c⟩ := c
  obtain ⟨f₂, d⟩ := d
  refine ⟨(TensorProduct.congr f₁ f₂).toLinearMap ∘ₗ ℓ ∘ₗ f.symm.toLinearMap, fun e => l0 (LinearMap.ext fun x => (TensorProduct.congr f₁ f₂).map_eq_zero_iff.1 ((congrArg _ (congrArg ℓ (f.symm_apply_apply x).symm)).trans (LinearMap.congr_fun e (f x)))), fun g y y' => f.surjective.forall.2 fun x H => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, b, map_smul, f.symm_apply_apply, a g y y' x H, H.det', map_mul]
  induction ℓ x with
  | tmul z z' => simp only [levi_tmul, map_smul, TensorProduct.congr_tmul, c, d, TensorProduct.smul_tmul_smul]; rw [smul_comm]
  | add z z' i j => simp only [map_add, smul_add, i, j]
theorem Embeds.congr {h : m + m' = n} {τ σ : Irr v m} {τ' σ' : Irr v m'} (a : π.Embeds h τ τ') (b : π.Iso π') (c : τ.Iso σ) (d : τ'.Iso σ') : π'.Embeds h σ σ' :=
  a.twist (χ := 1) (twist_one.2 b) (twist_one.2 c) (twist_one.2 d)
theorem HasDatum.congr {L : Place v} {h : m + m' = n} {x} {τ σ : Irr v m} {τ' σ' : Irr v m'} (a : π.HasDatum L h x τ τ') (b : π.Iso π') (c : τ.Iso σ) (d : τ'.Iso σ') : π'.HasDatum L h x σ σ' :=
  ⟨c.pure.1 a.1, d.above.1 a.2.1, a.2.2.congr b c d⟩
theorem Embeds.central {h : m + m' = n} {τ : Irr v m} {τ' : Irr v m'} (a : π.Embeds h τ τ') (z : (kv v)ˣ) : π.central z = τ.central z * τ'.central z := by
  obtain ⟨ℓ, l0, a⟩ := a
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 l0
  subst h
  refine smul_left_injective ℂ hx ?_
  have s : sqrtDelta (blockScalarDiagonal m z : GLv v m) (blockScalarDiagonal m' z : GLv v m') = 1 := by
    rw [sqrtDelta, ← GeneralLinearGroup.val_det_apply, ← GeneralLinearGroup.val_det_apply, det_partialScalar le_rfl, det_partialScalar le_rfl]
    simp [← pow_mul, mul_comm]
  simp only
  rw [← map_smul, ← scalarMatrix_action_eq_central_smul, a _ _ _ x (dia_eq_blockDiagonal_right rfl m' z ▸ blocks_bd rfl _ _)]
  induction ℓ x with
  | tmul y y' => rw [levi_tmul, s, one_smul, scalarMatrix_action_eq_central_smul, scalarMatrix_action_eq_central_smul, TensorProduct.smul_tmul_smul]
  | add y y' i j => simp only [map_add, smul_add, i, j]
theorem continuous_central (π : Irr v n) : Continuous π.central := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π.V)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  have : Continuous fun z : (kv v)ˣ => (blockScalarDiagonal n z : GLv v n) := by
    simp only [Pairs.scalarUnit_eq_diagonal_const]
    exact Units.continuous_iff.2 ⟨(continuous_pi fun _ => Units.continuous_val).matrix_diagonal, (continuous_pi fun _ => Units.continuous_coe_inv).matrix_diagonal⟩
  refine (((π.smooth.locallyConstant x).comp l).continuous.comp this).congr fun z => ?_
  simp [scalarMatrix_action_eq_central_smul, hl]
variable (v) in
abbrev one (pos : 0 < n) : Irr v n where
  V := ℂ
  ρ := 1
  adm := ⟨fun _ => isOpen_stab (.of_forall fun _ => rfl), fun _ => inferInstance⟩
  pos := pos
  irr := isIrreducible_iff_comb.2 ⟨inferInstance, fun x hx y => ⟨Finsupp.single 1 (y / x), by simp [hx]⟩⟩
end Irr

variable (τ : Irr v m) (τ' : Irr v m') {a : GLv v m} {b : GLv v m'}
theorem tensor_eq_top {S : Submodule ℂ (τ.V ⊗[ℂ] τ'.V)} {y} (hy : y ≠ 0) (h : ∀ a b, levi τ τ' a b y ∈ S) : S = ⊤ := by
  have k (ν ν') : TensorProduct.map (comb τ.ρ ν) (comb τ'.ρ ν') y ∈ S := by
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add _ _ i j => rw [comb_add, TensorProduct.map_add_left]; exact add_mem i j
    | single a c => induction ν' using Finsupp.induction_linear with
      | zero => simp
      | add _ _ i j => rw [comb_add, TensorProduct.map_add_right]; exact add_mem i j
      | single b c' =>
        rw [comb_single, comb_single, TensorProduct.map_smul_left, TensorProduct.map_smul_right]
        exact S.smul_mem _ (S.smul_mem _ ((S.smul_mem_iff (sqrtDelta_ne_zero a b)).1 (h a b)))
  obtain ⟨l, l', e⟩ := exists_dual_tensor hy
  refine top_unique (TensorProduct.span_tmul_eq_top ℂ τ.V τ'.V ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨x, x', rfl⟩
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset y
  obtain ⟨ν, a⟩ := τ.density (l.smulRight x) (T.image Prod.fst)
  obtain ⟨ν', b⟩ := τ'.density (l'.smulRight x') (T.image Prod.snd)
  refine Set.mem_of_eq_of_mem ?_ (k ν ν')
  rw [← one_smul ℂ (x ⊗ₜ x'), ← e, ← map_smulRight, hT, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [TensorProduct.map_tmul, TensorProduct.map_tmul, a _ (Finset.mem_image_of_mem _ hp), b _ (Finset.mem_image_of_mem _ hp)]
theorem nontrivial_tensor : Nontrivial (τ.V ⊗[ℂ] τ'.V) := have ⟨_, a⟩ := exists_ne (0 : τ.V); have ⟨_, b⟩ := exists_ne (0 : τ'.V); nontrivial_of_ne _ 0 (tmul_ne_zero a b)
theorem irreducible_leviRep : (leviRep τ τ').IsIrreducible := isIrreducible_iff.2 ⟨nontrivial_tensor τ τ', fun S hS =>
  have ⟨_, a, b⟩ := sub_ne_bot.1 hS; Subrepresentation.toSubmodule_injective (tensor_eq_top τ τ' b fun g g' => S.apply_mem_toSubmodule (g, g') a)⟩
theorem exists_level_levi (e : Level v) (y : τ.V ⊗[ℂ] τ'.V) : ∃ d : Level v, ‖d.1‖ ≤ ‖e.1‖ ∧ ∀ a ∈ d.grp m, ∀ b ∈ d.grp m', levi τ τ' a b y = y := by
  induction y generalizing e with
  | tmul x x' =>
    obtain ⟨d, i, j⟩ := τ.exists_level_le e (Set.finite_singleton x)
    obtain ⟨d', i', j'⟩ := τ'.exists_level_le d (Set.finite_singleton x')
    exact ⟨d', i'.trans i, fun a ha b hb => by rw [levi_tmul, sqrtDelta_unit (Level.norm_det ha) (Level.norm_det hb), one_smul, j x rfl a (Level.mono i' ha), j' x' rfl b hb]⟩
  | add x x' p p' =>
    obtain ⟨d, i, j⟩ := p e
    obtain ⟨d', i', j'⟩ := p' d
    exact ⟨d', i'.trans i, fun a ha b hb => by rw [map_add, j a (Level.mono i' ha) b (Level.mono i' hb), j' a ha b hb]⟩
theorem smooth_leviRep : Smooth (leviRep τ τ') := smooth_iff.2 fun y => (Level.nonempty v).elim fun e => have ⟨d, _, h⟩ := exists_level_levi τ τ' e y
  mem_of_superset (prod_mem_nhds (d.mem_nhds m) (d.mem_nhds m')) fun g c => h g.1 c.1 g.2 c.2
theorem mean_leviRep {A : Subgroup (GLv v m)} {B : Subgroup (GLv v m')} (hA : IsCompact (A : Set (GLv v m))) (hB : IsCompact (B : Set (GLv v m'))) (a : A ≤ KO v m) (b : B ≤ KO v m') :
    mean (leviRep τ τ') (A.prod B) = TensorProduct.map (τ.mean A) (τ'.mean B) := TensorProduct.ext' fun x x' => by
  have hC : IsCompact (A.prod B : Set (GLv v m × GLv v m')) := hA.prod hB
  have s := smooth_leviRep τ τ'
  have k {g g'} (i : g ∈ A) (j : g' ∈ B) (y y') : leviRep τ τ' (g, g') (y ⊗ₜ y') = τ.ρ g y ⊗ₜ τ'.ρ g' y' := by
    rw [leviRep_apply, levi_tmul, sqrtDelta_unit (Pairs.mem_integralGL_iff_norm_det_eq_one.1 (a i)).2 (Pairs.mem_integralGL_iff_norm_det_eq_one.1 (b j)).2, one_smul]
  rw [TensorProduct.map_tmul, ← mean_of_fixed s hC (x := τ.mean A x ⊗ₜ τ'.mean B x') fun g c => by rw [k c.1 c.2, mean_fixed τ.smooth hA x _ c.1, mean_fixed τ'.smooth hB x' _ c.2]]
  refine (apply_mean_const τ'.smooth hB (mean (leviRep τ τ') (A.prod B) ∘ₗ TensorProduct.mk ℂ _ _ (τ.mean A x)) fun g' j => ?_).symm
  refine apply_mean_const τ.smooth hA (mean (leviRep τ τ') (A.prod B) ∘ₗ (TensorProduct.mk ℂ _ _).flip (τ'.ρ g' x')) fun g i => ?_
  exact (congrArg _ (k i j x x').symm).trans (mean_move s hC ⟨i, j⟩ _)
def leviFixed (e : Level v) : Submodule ℂ (τ.V ⊗[ℂ] τ'.V) := fixedBy (leviRep τ τ') ((e.sub m).prod (e.sub m') : Subgroup _)
theorem mem_leviFixed {e : Level v} {y} : y ∈ leviFixed τ τ' e ↔ ∀ a ∈ e.grp m, ∀ b ∈ e.grp m', levi τ τ' a b y = y := ⟨fun h a c b d => h (a, b) ⟨c, d⟩, fun h g c => h _ c.1 _ c.2⟩
theorem leviFixed_eq (e : Level v) : leviFixed τ τ' e = LinearMap.range (TensorProduct.mapIncl (τ.fixed e) (τ'.fixed e)) := by
  rw [leviFixed, ← range_mean (smooth_leviRep τ τ') ((e.compact m).prod (e.compact m')), mean_leviRep τ τ' (e.compact m) (e.compact m') e.level_le_maximalCompact e.level_le_maximalCompact,
    TensorProduct.range_mapIncl, TensorProduct.range_map, τ.range_avg, τ'.range_avg]
instance finite_leviFixed (e : Level v) : FiniteDimensional ℂ (leviFixed τ τ' e) := by rw [leviFixed_eq]; infer_instance
variable {τ τ'} in
theorem Adm.IsJacquet.surjective {h : m + m' = n} {π : Adm v n} {ℓ} (a : π.IsJacquet h τ τ' ℓ) (b : ℓ ≠ 0) : Function.Surjective ℓ :=
  have ⟨x, hx⟩ := DFunLike.ne_iff.1 b; LinearMap.range_eq_top.1 (tensor_eq_top τ τ' hx fun g g' => ⟨_, a _ g g' x (blocks_bd h g g')⟩)

end GeneralLinearForms.LocalBijection
