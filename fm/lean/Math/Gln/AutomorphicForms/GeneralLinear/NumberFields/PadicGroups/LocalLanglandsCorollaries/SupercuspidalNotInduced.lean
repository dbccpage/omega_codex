import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.FrobeniusReciprocity

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection.CuspidalLc
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} {e : Level v}

theorem dual_supercuspidal {ρ : Irr v n} (a : ρ.Supercuspidal) : ρ.dual.Supercuspidal := by
  rintro _ ⟨l, μ, b, rfl⟩
  let f : ρ.V →ₗ[ℂ] ρ.dual.dual.V := ρ.pairing.codRestrict _ fun y => smooth_dual_iff.2 ((ρ.exists_level y).imp fun e a κ c x => congrArg x.1 (a _ (Level.inv_mem c)))
  obtain ⟨x, c⟩ := ρ.dual.dual.surjective (σ := ρ.ρ) (f := f) (fun g y => Subtype.ext (LinearMap.ext fun x => congrArg (fun g => x.1 (ρ.ρ g y)) (inv_inv g).symm))
    (fun c => ρ.pairing_ne_zero (LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun c x))) ⟨μ, b⟩
  obtain rfl : ρ.pairing x = μ := congrArg Subtype.val c
  obtain ⟨Ω, i, j⟩ := a _ ⟨x, l.1, l.2, rfl⟩
  refine ⟨Ω⁻¹, i.inv, fun g d => ?_⟩
  obtain ⟨z, d⟩ := j g⁻¹ d
  exact ⟨z⁻¹, by rwa [Set.mem_inv, partialScalar_inv, _root_.mul_inv_rev, inv_inv, ← Pairs.scalarUnit_commute]⟩
theorem functional_zero (L : Place v) (π : Adm v n) (hk : k ≤ n) (a : ∀ c, ¬ π.Exponent L k c) (Λ : Module.Dual ℂ π.V) (b : ∀ u ∈ upper k, ∀ x, Λ (π.ρ u x) = Λ x) (x) : Λ x = 0 := by
  obtain ⟨e, hx⟩ := π.exists_level x
  obtain ⟨j, c⟩ := CasselmanCriteria.nilpotent (T := π.HeckeOnFixed e L k) fun c d => by_contra fun z => a c ⟨hk, e, Adm.exists_eigenvector_iff.2 ⟨z, d⟩⟩
  replace c : (π.HeckeOnFixed e L k ^ j) ⟨x, hx⟩ = 0 := by rw [c]; rfl
  induction j generalizing Λ x with
  | zero => rw [show x = 0 from congrArg Subtype.val c, map_zero]
  | succ j ih =>
    have p := inv_mem (mem_diagBlocks.1 (dia_mem_diagBlocks_all (n := n) k k L.ϖ)).1
    have b' : ∀ u ∈ upper k, ∀ x, (Λ ∘ₗ π.ρ (blockScalarDiagonal k L.ϖ)⁻¹) (π.ρ u x) = (Λ ∘ₗ π.ρ (blockScalarDiagonal k L.ϖ)⁻¹) x := fun u hu x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← b _ (upper_conj p hu) (π.ρ _ x), ← rep_mul, ← rep_mul, inv_mul_cancel_right]
    have := ih _ b' _ (π.HeckeOnFixed e L k ⟨x, hx⟩).2 (by rwa [pow_succ] at c)
    rw [Adm.coe_heckeOnFixed, ParabolicInducedRepresentation.T_upper hx, map_smul, ParabolicInducedRepresentation.apply_mean_upper _ fun z _ => b' _ (uni_mem_upper z) _, LinearMap.comp_apply, π.ρ.inv_self_apply] at this
    exact (smul_eq_zero.1 this).resolve_left half_ne_zero

def orb (π : Adm v n) (x : π.fixed e) : GLv v n ⧸ e.sub n → π.V := Quotient.lift (π.ρ · x) fun g g' c => by
  rw [← x.2 _ (QuotientGroup.leftRel_apply.1 c), ← rep_mul, mul_inv_cancel_left, x.2 _ (QuotientGroup.leftRel_apply.1 c)]
theorem orb_smul (π : Adm v n) (x : π.fixed e) (g : GLv v n) (c) : orb π x (g • c) = π.ρ g (orb π x c) := Quotient.inductionOn c fun g' => rep_mul g g' x.1
def nd : GLv v n ⧸ e.sub n → ℝ := Quotient.lift (fun g => ‖g.val.det‖) fun g g' c => by
  rw [← mul_inv_cancel_left g g', Units.val_mul, det_mul, norm_mul, Level.norm_det (QuotientGroup.leftRel_apply.1 c), mul_one]
theorem normDet_smul₂ (g : GLv v n) (c : GLv v n ⧸ e.sub n) : nd (g • c) = ‖g.val.det‖ * nd c := Quotient.inductionOn c fun g' => by
  change ‖(g * g').val.det‖ = _ * ‖g'.val.det‖
  rw [Units.val_mul, det_mul, norm_mul]
theorem finite_support {ρ : Irr v n} (a : ρ.Supercuspidal) (y : ρ.fixed e) (l : ρ.dual.V) : {c | nd c = 1 ∧ l.1 (orb _ y c) ≠ 0}.Finite := by
  have : DiscreteTopology (GLv v n ⧸ e.sub n) := QuotientGroup.discreteTopology (e.isOpen n)
  obtain ⟨Ω, i, j⟩ := a _ ⟨y, l.1, l.2, rfl⟩
  refine ((i.image QuotientGroup.continuous_mk).finite_of_discrete.biUnion (t := fun a => {c | nd c = 1 ∧ ∃ z, (blockScalarDiagonal n z : GLv v n) • c = a}) fun a _ => ?_).subset ?_
  · obtain d | ⟨c₀, d, z₀, rfl⟩ := Set.eq_empty_or_nonempty {c | nd c = 1 ∧ ∃ z, (blockScalarDiagonal n z : GLv v n) • c = a}
    · exact d ▸ Set.finite_empty
    refine ((Pairs.isCompact_integralGL₇ (n := n)).image (f := (· • c₀)) (Quotient.inductionOn c₀ fun g => QuotientGroup.continuous_mk.comp (continuous_mul_const g))).finite_of_discrete.subset ?_
    rintro c ⟨d', z, b⟩
    have b : (blockScalarDiagonal n (z⁻¹ * z₀) : GLv v n) • c₀ = c := by rw [partialScalar_mul, mul_smul, ← b, partialScalar_inv, inv_smul_smul]
    refine ⟨_, partialScalar_mem_maximalCompact n ?_, b⟩
    rw [← b, normDet_smul₂, d, mul_one, ← GeneralLinearGroup.val_det_apply, det_partialScalar le_rfl, Units.val_pow_eq_pow_val, norm_pow] at d'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) ρ.pos.ne').1 d'
  · rintro ⟨g⟩ ⟨b, c⟩
    obtain ⟨z, d⟩ := j g c
    exact Set.mem_biUnion (Set.mem_image_of_mem _ d) ⟨b, z, rfl⟩

variable {ρ : Irr v n} (a : ρ.Supercuspidal) (y : ρ.fixed e) {σ : Adm v n} (x : σ.fixed e)
def wt (l : ρ.dual.V) (c : GLv v n ⧸ e.sub n) : ℂ := if nd c = 1 then conj (l.1 (orb _ y c)) else 0
include a
theorem finite_wt (l) {W : Type} [AddCommGroup W] [Module ℂ W] (f : _ → W) : (fun c => wt y l c • f c).HasFiniteSupport :=
  (finite_support a y l).subset fun c b => by simpa [wt] using left_ne_zero_of_smul b
def lift : ρ.dual.V →ₛₗ[starRingEnd ℂ] σ.V where
  toFun l := ∑ᶠ c, wt y l c • orb σ x c
  map_add' l l' := by
    rw [← finsum_add_distrib (finite_wt a y l _) (finite_wt a y l' _)]
    refine finsum_congr fun c => ?_
    rw [← add_smul]; unfold wt; split_ifs <;> simp
  map_smul' r l := by
    rw [smul_finsum]
    refine finsum_congr fun c => ?_
    rw [smul_smul]; unfold wt; split_ifs <;> simp
theorem map_lift (l) {W : Type} [AddCommGroup W] [Module ℂ W] (f : σ.V →ₗ[ℂ] W) : f (lift a y x l) = ∑ᶠ c, wt y l c • f (orb σ x c) :=
  (map_finsum f (finite_wt a y l _)).trans (finsum_congr fun _ => map_smul ..)
theorem lift_move {g : GLv v n} (hg : ‖g.val.det‖ = 1) (l) : lift a y x (ρ.dual.ρ g l) = σ.ρ g (lift a y x l) := by
  rw [map_lift]
  refine (finsum_comp_equiv (MulAction.toPerm g)).symm.trans (finsum_congr fun c => ?_)
  simp only [MulAction.toPerm_apply, wt, normDet_smul₂, hg, one_mul, orb_smul]
  rw [Adm.dual_ρ, Representation.inv_self_apply]
theorem lift_ne_zero (f : σ.ρ.IntertwiningMap ρ.ρ) (hf : f x = y) {l : ρ.dual.V} (hl : l.1 y ≠ 0) : lift a y x l ≠ 0 := fun z => by
  have t := map_lift a y x l (l.1 ∘ₗ f.toLinearMap)
  have o c : f.toLinearMap (orb σ x c) = orb _ y c := Quotient.inductionOn c fun g => (f.isIntertwining _ _ g x).trans (congrArg _ hf)
  simp only [z, map_zero, LinearMap.comp_apply, o] at t
  have s := finite_wt a y l fun c => l.1 (orb _ y c)
  have r c : (wt y l c • l.1 (orb _ y c)).re = if nd c = 1 then normSq (l.1 (orb _ y c)) else 0 := by
    unfold wt; split_ifs
    · rw [smul_eq_mul, ← normSq_eq_conj_mul_self, ofReal_re]
    · simp
  have u := congrArg re t
  rw [finsum_eq_sum_of_support_subset _ (s := insert ((1 : GLv v n) : GLv v n ⧸ e.sub n) (Set.Finite.toFinset s)) (fun c b => Finset.mem_coe.2 (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset s).2 b))), re_sum, zero_re, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun c _ => by rw [r]; split_ifs; exacts [normSq_nonneg _, le_rfl]] at u
  have w := u _ (Finset.mem_insert_self ..)
  rw [r, ite_eq_left (show nd ((1 : GLv v n) : GLv v n ⧸ e.sub n) = 1 from show ‖(1 : GLv v n).val.det‖ = 1 by simp), normSq_eq_zero] at w
  exact hl (by simpa using show l.1 (ρ.ρ 1 y) = 0 from w)
omit y x in
theorem exists_zero [AdeleTopologyProperties K] (L : Place v) (h0 : 0 < k) (hk : k < n) (f : σ.ρ.IntertwiningMap ρ.ρ) (hf : Function.Surjective f) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ℓ : σ.V →ₗ[ℂ] Y)
    (b : ∀ u ∈ upper k, ∀ x, ℓ (σ.ρ u x) = ℓ x) : ∃ z ≠ 0, ∀ κ ∈ KO v n, ℓ (σ.ρ κ z) = 0 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.V)
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨e, hx⟩ := σ.exists_level x
  obtain ⟨l, i, j⟩ := ρ.exists_smooth_functional hy
  let y : ρ.fixed e := ⟨f x, hx.map f.toLinearMap (f.isIntertwining _ _)⟩
  refine ⟨_, lift_ne_zero a y ⟨x, hx⟩ f rfl (l := ⟨l, i⟩) (j.trans_ne one_ne_zero), fun κ c => ?_⟩
  rw [← lift_move a y _ (Pairs.mem_integralGL_iff_norm_det_eq_one.1 c).2]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun μ => (map_eq_zero (starRingEnd ℂ)).1 ?_
  refine functional_zero L ρ.dual.toAdm hk.le (fun c => ((s_decay L).supercuspidal n _).1 (dual_supercuspidal a) k c h0 hk)
    ⟨⟨fun l => conj (μ (ℓ (lift a y ⟨x, hx⟩ l))), by simp⟩, by simp [LinearMap.map_smulₛₗ]⟩ (fun u hu l => ?_) _
  change conj (μ (ℓ (lift a y ⟨x, hx⟩ _))) = conj (μ (ℓ (lift a y ⟨x, hx⟩ l)))
  rw [lift_move a y _ _, b u hu]
  rw [Pairs.uni_det (uni_of_upper hu), norm_one]

end GeneralLinearForms.LocalBijection.CuspidalLc
