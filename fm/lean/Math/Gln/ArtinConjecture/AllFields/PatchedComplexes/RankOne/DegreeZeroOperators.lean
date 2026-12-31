import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.BarDomination
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Operators
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.LatticeCoefficients
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.Pat.RankOne₂
open Ch ArtinAllFields.Cx Zeta Zeta.RankOneChains Lc
variable {p : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S T : Set (Pl K)}
  {χ ψ : (Af K)ˣ →* Rˣ} {𝔞 : Ideal R}

theorem ord_one (S) (δ : Fin 1 → (Af K)ˣ →* Rˣ) (A) : X.ord S δ A R = X.one S (δ 0) := by
  have this (A) (s : List (SubspaceFlagVertex K 1)) : X.alive A s = .univ := Set.eq_univ_of_forall fun _ F _ =>
    ((is_simple_module_of_finrank_eq_one (A := K) (Module.finrank_fin_fun K (n := 1))).eq_bot_or_eq_top F).imp_right .inl
  rw [Side.one, show (fun _ => δ 0) = δ from funext fun _ => congrArg δ (Subsingleton.elim _ _)]
  simp only [Side.ord, Side.sys, this]

theorem isOrd (le : S ⊆ T) (lev : IsLev p T) (χ : (Af K)ˣ →* Rˣ) : X.IsOrd T (X.one S χ) :=
  Side.IsPair.mono (.sys _ .univ fun _ _ _ _ => trivial) le lev.finite isLv_congruence_group

theorem cls_comp {Y Y' Z : Type} {a : (Af K)ˣ → Y} {b : (Af K)ˣ → Y'} (h : IsClassFn S a) (k : IsClassFn S b) (f : Y → Y' → Z) :
    IsClassFn S fun x => f (a x) (b x) :=
  ⟨h.smooth.comp₂ k.smooth f, fun _ _ => by rw [h.princ, k.princ], fun _ _ u => by rw [h.unram _ _ u, k.unram _ _ u]⟩

theorem cls_mono {Y : Type} {a : (Af K)ˣ → Y} (h : IsClassFn S a) (le : S ⊆ T) : IsClassFn T a := ⟨h.smooth, h.princ, fun x u e => by
  have := h.unram x (part Tᶜ u) fun v _ => by rw [valuation_part]; split_ifs with m; exacts [e v m, rfl]
  rwa [part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 le)] at this⟩

variable (κ : X.KroneckerData R) (ok : Ok p S χ) (cl : IsClassFn S ψ) (eq : ∀ x, (χ (part S x) - ψ (part S x) : R) ∈ 𝔞)
include ok cl eq

theorem exists_triv : ∃ (κ' : X.KroneckerData (R ⧸ 𝔞)) (w : (X.one S χ).Ch →ₛₗ[Ideal.Quotient.mk 𝔞] (X.one S (1 : (Af K)ˣ →* (R ⧸ 𝔞)ˣ)).Ch),
    Ok p S (1 : (Af K)ˣ →* (R ⧸ 𝔞)ˣ) ∧ (∀ s U, kernel κ' 1 1 s U = Ideal.Quotient.mk 𝔞 (kernel κ 1 1 s U)) ∧ (∀ x, d (w x) = w (d x)) ∧
    (∀ ℓ s, w (gen X S χ ℓ s) = Ideal.Quotient.mk 𝔞 (ψ (part Sᶜ (X.cls ℓ))) • gen X S 1 ℓ s) ∧
    ∀ T, S ⊆ T → IsLev p T → ∀ la, IsClassFn T la → ∀ x,
      w (X.zeta T (kernel κ 1 1) la _ x) = X.zeta T (kernel κ' 1 1) (fun x => Ideal.Quotient.mk 𝔞 (la x * ψ x)) _ (w x) := by
  obtain ⟨κ', hκ⟩ := exists_kernel_eq_map κ (Ideal.Quotient.mkₐ ℤ_[p] 𝔞)
  let ψ' := (Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom).comp ψ
  have e (x) : Ideal.Quotient.mk 𝔞 (χ (part S x)) = ψ' (part S x) := Ideal.Quotient.eq.2 (eq x)
  have ok' := RankOneChains.LatticeCoefficients.isRankOneCharacter_map ok e
  have cl' : IsClassFn S ψ' := cls_comp cl cl fun _ => Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom
  have m : (X.one S ψ').IsMap (X.one S 1) id id (X.twist fun x => (ψ' x).1) := by
    simpa only [one_mul] using X.isMap_twist (δ := fun _ : Fin 1 => 1) (A := .univ) (W := R ⧸ 𝔞) cl'
  refine ⟨κ', ((X.one S ψ').map _ id (X.twist fun x => (ψ' x).1)).comp (chg X S χ (Ideal.Quotient.mk 𝔞) ψ'), ⟨ok.lev, ok'.nil, fun _ => .const 1⟩, hκ 1 1,
    ((m.isHom X.valid_sys X.valid_sys).comp (isHom_chg X ok e)).comm, fun ℓ s => ?_, fun T le lev la c x => ?_⟩
  · rw [LinearMap.comp_apply, chg_gen X ok e, gen, m.map_of (RankOneChains.LatticeCoefficients.delta_mem X ok' ℓ), gen, List.map_id,
      ← ((X.one S 1).isCo_of.lin s).smul _ _ (RankOneChains.LatticeCoefficients.delta_mem X (χ := 1) ⟨ok.lev, ok'.nil, fun _ => .const 1⟩ ℓ)]
    refine congrArg _ (funext fun a => ?_)
    obtain ⟨u, rfl⟩ := mul_left_surjective ℓ a
    simp only [Side.twist, delta, Pi.smul_apply, inv_mul_cancel_left, smul_eq_mul]
    split_ifs with k
    swap; simp only [mul_zero]
    have := cl'.unram (part Sᶜ (X.cls ℓ)) _ (isSUnit_cls X S (Subgroup.mem_comap.1 k))
    rw [cls_part, part_part, Set.inter_self, ← map_mul, ← map_mul] at this
    refine Eq.trans ?_ ((congrArg Units.val this).trans (mul_one _).symm)
    rw [MonoidHom.inv_apply, Units.mul_inv_eq_iff_eq_mul, ← Units.val_mul, ← map_mul, mul_comm (part _ _), part_mul_compl]
  have a := (X.isStdZ lev ok.nil (isKernel κ 1 1) c).change (isOrd X le lev χ) (isOrd X le lev ψ') (RankOneChains.LatticeCoefficients.isChange X ok e) (RankOneChains.LatticeCoefficients.isChange X ok e) x
  rw [show Ideal.Quotient.mk 𝔞 ∘ (stdTest : Mat K 1 1 → R) = stdTest from funext fun _ => by simp [stdTest],
    show (Ideal.Quotient.mk 𝔞 ∘ kernel κ 1 1 ·) = kernel κ' 1 1 from (funext₂ (hκ 1 1)).symm] at a
  have b := X.zeta_twist (χ := (Units.coeHom _).comp ψ') (X.isStdZ lev ok'.nil (isKernel κ' 1 1) (cls_comp c c fun _ => Ideal.Quotient.mk 𝔞))
    (isOrd X le lev 1) (isOrd X le lev ψ') (cls_mono (cls_comp cl' cl' fun _ => Units.val) le) m
  exact ((LinearMap.congr_fun b _).trans (congrArg ((X.one S ψ').map _ id _) a)).symm

omit cl eq in
theorem exists_sum [Fintype (Pic X S)] (h : IsDifferentialGraded R (X.one S χ).Ch) (y : h.cx.X 0) :
    ∃ (r : Pic X S → R) (z : _), h.val 0 y = ∑ c, r c • gen X S χ c.out [default] + d z := by
  rw [← h.part_self (h.val_mem y)]
  generalize h.val 0 y = x
  revert x
  refine gen_ind X ok (fun a c s => ?_) fun x y ⟨r, z, a⟩ ⟨r', z', b⟩ => ⟨r + r', z + z', ?_⟩
  · rw [map_smul, h.part_apply _ (i := s.length - 1) (x := gen X S χ _ s) (Sys.of_mem (by omega))]
    split_ifs with l
    swap; exact ⟨0, 0, by simp⟩
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (show s.length = 1 by omega)
    exact ⟨Pi.single c a, a • gen X S χ c.out [default, v], by simp [Pi.single_apply, d_gen X ok, ArtinSoluble.Z.K.cob_cons, smul_sub]⟩
  simp only [map_add, a, b, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

set_option maxHeartbeats 600000 in
theorem exists_mass {Ψ} (e : Ψ = X.one S χ) (h : IsDifferentialGraded R (Sys.Ch Ψ)) {k} (hk : kernel κ 1 1 = k) : ∃ m : h.cx.X 0 →ₗ[R] R ⧸ 𝔞,
    (∀ y, m (CyclicPatchedModules.dif h.cx (0 - 1) 0 y) = 0) ∧ (∃ y, m y = 1) ∧
    (∀ T, S ⊆ T → IsLev p T → ∀ la, IsClassFn T la → ∀ y, m ((h.toHom h (X.zeta T k la Ψ)).f 0 y) = zetaOne κ T (fun x => la (1 * x) * ψ x) • m y) ∧
    (∀ v ∉ S, ∀ y, m ((h.toHom h (hecke v 1 Ψ)).f 0 y) = (-ψ (unif v) : R) • m y) ∧
    ∀ (𝔟 : Ideal R) la, (∃ m, ¬ p ∣ m ∧ ∀ x : (Af K)ˣ, ∃ a, IsSUnit S (x ^ m * princ a)) → (p : R) ∈ 𝔟 →
      IsClassFn S la → IsPolar p S (fun x => Ideal.Quotient.mk 𝔟 (la x * ψ x)) → ∀ y, m y = 0 →
      (h.toHom h (X.zeta S k la Ψ)).f 0 y ∈ CyclicPatchedModules.boundary₂ h.cx (𝔟 ⊔ 𝔞) 0 := by
  subst e hk
  obtain ⟨κ', w, o, hκ, wd, wg, wz⟩ := exists_triv X κ ok cl eq
  obtain ⟨m, hm⟩ : ∃ m : (X.one S χ).Ch →ₗ[R] R ⧸ 𝔞, ∀ x, m x = mass _ X S (w x) :=
    ⟨⟨((mass (R ⧸ 𝔞) X S).comp w).toAddHom, ((mass (R ⧸ 𝔞) X S).comp w).map_smulₛₗ⟩, fun _ => rfl⟩
  have mg (ℓ s) : m (gen X S χ ℓ s) = Ideal.Quotient.mk 𝔞 (ψ (part Sᶜ (X.cls ℓ))) * if s.length = 1 then 1 else 0 := by
    rw [hm, wg, map_smul, mass_gen X o, smul_eq_mul]
  have Z {T la} (le : S ⊆ T) (lev : IsLev p T) (c : IsClassFn T la) := h.val_toHom h (i := 0) ((X.isStdZ lev ok.nil (isKernel κ 1 1) c).isHom (isOrd X le lev χ))
  refine ⟨m ∘ₗ h.val 0, fun y => ?_, ⟨pr h 0 (gen X S χ 1 [default]), ?_⟩, fun T le lev la c y => (congrArg m (Z le lev c y)).trans ?_,
    fun v hv y => ?_, fun 𝔟 la pic hp c po y z => ?_⟩
  · rw [LinearMap.comp_apply, val_dif h (by omega), hm, ← wd, mass_d X o]
  · rw [LinearMap.comp_apply, val_proj_eq_part, h.part_self (x := gen X S χ 1 _) (Sys.of_mem rfl), mg]; simp
  · simp only [LinearMap.comp_apply, hm, one_mul]
    rw [← Side.zeta, wz T le lev la c, mass_zeta X o κ' lev le (cls_comp c (cls_mono cl le) fun a b => Ideal.Quotient.mk 𝔞 (a * b)), Algebra.smul_def]
    exact congrArg (· * _) (zetaOne_map κ lev ok.nil (Ideal.Quotient.mkₐ ℤ_[p] 𝔞) hκ (cls_comp c (cls_mono cl le) fun a b => a * b))
  · rw [hecke_eq X ok hv, if_neg one_ne_zero, if_pos rfl]
    refine (congrArg m (h.val_toHom h (f := -tr X S χ _) (isHom_tr X ok _).neg y)).trans ?_
    have : part Sᶜ (X.cls (Cx.diag fun _ : Fin 1 => (unif v)⁻¹)⁻¹) = unif v := by
      rw [← cls_part, ← map_inv, part_diag, BorelIwasawa.cls_tri X (t := fun _ => unif v) fun i j _ => ?_, Fin.prod_univ_one]
      have : v ∉ X.P := fun m => hv (ok.lev.wild (by obtain ⟨_, _, -, -, e⟩ := X.quad; exact (e.le m).1))
      rw [nat_diag]
      exact congrArg (fun t => (Cx.diag t).val i j) (funext fun _ => idele_ext fun u => by by_cases e : u = v <;> simp [unif, mix_eq, e, hv, this])
    rw [LinearMap.comp_apply]
    generalize h.val 0 y = x
    revert x
    refine gen_ind X ok (fun a c s => ?_) fun x y a b => by simp only [map_add, a, b, smul_add]
    simp only [map_smul, LinearMap.neg_apply, tr_gen X ok, map_neg, mg, map_mul, this, Units.val_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]; ring
  clear hm wd wg wz hκ o
  obtain ⟨κ', w, o, -, wd, wg, wz⟩ := exists_triv X κ ok cl fun x => Ideal.mem_sup_right (S := 𝔟) (eq x)
  have hm : ∀ x, mass _ X S (w x) = Ideal.Quotient.factor (le_sup_right (a := 𝔟)) (m x) := gen_ind X ok
    (fun a c s => by by_cases l : s.length = 1 <;> simp [wg, mg, mass_gen X o, l, Algebra.smul_def]) fun x y a b => by simp only [map_add, a, b]
  let f := Ideal.Quotient.factor (le_sup_left (a := 𝔟) (b := 𝔞))
  obtain ⟨a, ha⟩ := massAt_zeta X o κ' (la := fun x => Ideal.Quotient.mk _ (la x * ψ x))
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left hp)) pic ⟨cls_comp c po.cls fun _ => f, fun x y => by
      have := congrArg f (po.kills x y)
      simpa only [finsum_mem_eq_finite_toFinset_sum _ ok.lev.finite.powerset, map_sum, map_zsmul, map_zero, f, Ideal.Quotient.factor_mk] using this,
    po.pro.imp fun _ e x y => congrArg f (e x y)⟩
  have := @Fintype.ofFinite _ (finite_pic X S)
  have Z : h.val 0 ((h.toHom h (X.zeta S (kernel κ 1 1) la _)).f 0 y) = X.zeta S (kernel κ 1 1) la _ _ := Z le_rfl ok.lev c y
  generalize (h.toHom h (X.zeta S (kernel κ 1 1) la _)).f 0 y = y' at Z
  obtain ⟨r, t, e⟩ := exists_sum X ok h y'
  rw [← proj_val_eq_self h y', e, map_add, map_sum]
  refine add_mem (sum_mem fun i _ => ?_) (Submodule.mem_sup_left ⟨_, differential_proj h rfl t⟩)
  have md : ∀ x, massAt (R ⧸ 𝔟 ⊔ 𝔞) X S i (d x) = 0 := gen_ind X o (fun a c s => by
    simp only [Sys.d_smul, map_smul, d_gen X o, ArtinSoluble.Z.K.map_cob, massAt_gen X o]
    rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, s⟩⟩⟩ <;> simp [ArtinSoluble.Z.K.cob_cons]) fun x y a b => by simp only [map_add, a, b, add_zero]
  have := ha i (w (h.val 0 y))
  rw [hm, show m _ = 0 from z, ← wz S le_rfl ok.lev la c, ← Z, e] at this
  rw [map_smul]
  refine CyclicPatchedModules.smul_mem_boundaries ((Ideal.mul_unit_mem_iff_mem _ (ψ (part Sᶜ (X.cls i.out))).isUnit).1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)) _
  simpa [← wd, md, wg, massAt_gen X o] using this

end ArtinAllFields.Pat.RankOne₂
