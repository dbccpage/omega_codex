import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.RankOneKoszul.TwistedKoszulCochains
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RankOneKoszulBockstein
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Zeta ArtinAllFields.Zeta.RankOneChains
open scoped ArtinAllFields.Zeta.RankOneChains.RankOneCoordinates

variable {p q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {S : Set (Pl K)}

theorem exists_ev {χ : (Af K)ˣ →* Rˣ} (ok : Ok p S χ) (lev : IsLev p S) (f : List (SubspaceFlagVertex K 1) → R) (f0 : f [] = 0)
    (fi : ∀ u ∈ S.unit K, ∀ s, f (s.map (u • ·)) * (χ (part S (princ u)) : R) = f s) :
    ∃ E : (X.one S χ).Ch →ₗ[R] R, ∀ (c : Pic X S) s (a : R), E (a • gen X S χ c.out s) = a * f s := by
  obtain ⟨F, hF⟩ := gen_lift X ok (W := R) (fun _ s => AddMonoidHom.mulRight (f s)) (fun c => by ext; simp [f0]) fun γ hγ c s a => by
    obtain ⟨u, rfl⟩ := RankOneCoordinates.exists_scalar γ
    have hu := (RankOneCoordinates.emb_mem X lev).1 hγ
    rw [RankOneCoordinates.det_scalar]
    simp only [AddMonoidHom.mulRight_apply, RankOneCoordinates.scalar_smul]
    rw [← fi u hu s]; ring
  refine ⟨{ toFun := F, map_add' := F.map_add, map_smul' := fun a x => ?_ }, fun c s a => hF c s a⟩
  refine gen_ind X ok (P := fun x => F (a • x) = a • F x) (fun b c s => ?_) (fun x y hx hy => ?_) x
  · simp only [smul_smul, hF, smul_eq_mul, AddMonoidHom.mulRight_apply, mul_assoc]
  · simp only [smul_add, map_add, hx, hy]

theorem ev_deg {χ : (Af K)ˣ →* Rˣ} (ok : Ok p S χ) {E : (X.one S χ).Ch →ₗ[R] R} {f : List (SubspaceFlagVertex K 1) → R}
    (hE : ∀ (c : Pic X S) s (a : R), E (a • gen X S χ c.out s) = a * f s) (n : ℕ) (fl : ∀ s : List (SubspaceFlagVertex K 1), s.length ≠ n + 1 → f s = 0) :
    ∀ (i : ℤ), i ≠ n → ∀ x ∈ DifferentialGrading.X i, E x = 0 := by
  intro i hi x m
  rw [← (RankOneCoordinates.isDifferentialGraded_one X).part_self m]; clear m; revert x
  refine gen_ind X ok (fun a c s => ?_) (fun x y hx hy => by rw [map_add, map_add, hx, hy, add_zero])
  rw [map_smul, (RankOneCoordinates.isDifferentialGraded_one X).part_apply i (i := s.length - 1) (x := gen X S χ _ s) (Sys.of_mem (by omega))]
  split_ifs with h
  · rw [hE, fl s (by omega), mul_zero]
  · simp

theorem cupZeroCochain_zero (F : SubspaceFlagVertex K 1 → R) (s : List (SubspaceFlagVertex K 1)) : cupZeroCochain₂ F (0 : List (SubspaceFlagVertex K 1) → R) s = 0 := by
  cases s <;> simp [cupZeroCochain₂]

theorem cap_step [Algebra (ZMod p) R] (lev : IsLev p S) {τ : Chr q K} (sm : IsLocallyConstant (τ ∘ part S)) (cy : IsCyc R q)
    (ρ : ZMod q →+ R) (ρ1 : ρ 1 = 1) {κ : Module.End R (X.one S 1).Ch} (b : IsCap X S 1 τ 1 κ)
    (F : SubspaceFlagVertex K 1 → R) (hF : ∀ u ∈ S.unit K, ∀ v, F (u • v) = F v + ρ (τ (part S (princ u))).toAdd)
    (f : List (SubspaceFlagVertex K 1) → R) (f0 : f [] = 0) (fi : ∀ u ∈ S.unit K, ∀ s, f (s.map (u • ·)) = f s) (fd : Wang.δ f = 0)
    (n : ℕ) (fl : ∀ s : List (SubspaceFlagVertex K 1), s.length ≠ n + 1 → f s = 0)
    (E E' : (X.one S 1).Ch →ₗ[R] R) (hE : ∀ (c : Pic X S) s (a : R), E (a • gen X S 1 c.out s) = a * f s)
    (hE' : ∀ (c : Pic X S) s (a : R), E' (a • gen X S 1 c.out s) = a * cupOneCochain (fun v w => F w - F v) f s) :
    ∃ h : (X.one S 1).Ch →ₗ[R] R, ∀ y, E' y = (-1) ^ n * E (κ y) + h (d y) := by
  have ok := RankOneCoordinates.admissible_trivialCharacter R lev
  have hκ := RankOneCoordinates.isHom_cap X ok cy sm b
  obtain ⟨χ', e, σ, -, s0, s1, hσ⟩ := b
  have ok' := RankOneCoordinates.ok_of_eq_single_of_isLocallyConstant ok sm e
  have g2 : ∀ g (a : R) ℓ s, chg X S χ' (Cyc.aug R q).toRingHom 1 ((MonoidAlgebra.single g a : Cyc R q) • gen X S χ' ℓ s) = a • gen X S 1 ℓ s := by
    intro g a ℓ s
    have := chg_gen X ok' (φ := (Cyc.aug R q).toRingHom) (χ' := (1 : (Af K)ˣ →* Rˣ)) (by intro x; simp [e, RankOneCoordinates.aug_single]) ℓ s
    rw [LinearMap.map_smulₛₗ, this]; simp [RankOneCoordinates.aug_single]
  let C : Multiplicative (ZMod q) → List (SubspaceFlagVertex K 1) → R := fun g s => cupZeroCochain₂ F f s - ρ g.toAdd * f s
  have hC : ∀ u ∈ S.unit K, ∀ g s, C (τ (part S (princ u)) * g) (s.map (u • ·)) = C g s := by
    intro u hu g s
    cases s with
    | nil => simp [C, cupZeroCochain₂, f0]
    | cons v s =>
      have := fi u hu (v :: s)
      simp only [List.map_cons] at this
      simp only [C, cupZeroCochain₂, List.map_cons, hF u hu, this, toAdd_mul, map_add]; ring
  choose θ hθ using fun (c : Pic X S) s => RankOneCoordinates.exists_addHom (R := R) (W := R) fun g => AddMonoidHom.mulRight (C g s)
  obtain ⟨Fh, hFh⟩ := gen_lift X ok' θ (fun c => MonoidAlgebra.addMonoidHom_ext fun g a => by simp [hθ, C, cupZeroCochain₂, f0]) fun γ hγ c s B => by
    obtain ⟨u, rfl⟩ := RankOneCoordinates.exists_scalar γ
    have hu := (RankOneCoordinates.emb_mem X lev).1 hγ
    rw [RankOneCoordinates.det_scalar]
    simp only [RankOneCoordinates.scalar_smul]
    induction B using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | single g b =>
      rw [show ((χ' (part S (princ u)) : Cyc R q)) * MonoidAlgebra.single g b = MonoidAlgebra.single (τ (part S (princ u)) * g) b by
        rw [e, MonoidAlgebra.single_mul_single]; simp]
      rw [hθ, hθ, AddMonoidHom.mulRight_apply, AddMonoidHom.mulRight_apply, hC u hu]
  have hCd : ∀ g s, ArtinSoluble.Z.K.cob (C g) s = cupOneCochain (fun v w => F w - F v) f s := by
    intro g s
    have h1 : C g = fun s => cupZeroCochain₂ F f s + (-(ρ g.toAdd)) * f s := by funext s; simp only [C]; ring
    rw [← δ_def, h1, δ_add, δ_mul, coboundary_cupZeroCochain F f f0, fd]
    simp [cupZeroCochain_zero]
  have Fd : ∀ y, Fh (d y) = E' (chg X S χ' (Cyc.aug R q).toRingHom 1 y) := RankOneCoordinates.cyc_ind X ok' (fun g a c s => by
      rw [Sys.d_smul, d_gen X ok', g2, hE', ← ArtinSoluble.Z.K.cob_smul, Wang.map_cob]
      simp only [hFh, hθ, AddMonoidHom.mulRight_apply]
      rw [← δ_def, show (fun s => a * C g s) = fun s => a * C g s from rfl, δ_mul, δ_def, hCd]) (fun x y hx hy => by simp only [map_add, hx, hy])
  have Fs : ∀ y, Fh (per R q 0 • y) = -E (chg X S χ' (Cyc.aug R q).toRingHom 1 y) := RankOneCoordinates.cyc_ind X ok' (fun g a c s => by
      rw [g2, hE, smul_smul]
      have : per R q 0 * MonoidAlgebra.single g a = MonoidAlgebra.single (Multiplicative.ofAdd 1 * g) a - MonoidAlgebra.single g a := by
        simp [per, sub_mul, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
      rw [this, sub_smul, map_sub, hFh, hFh, hθ, hθ]
      simp only [AddMonoidHom.mulRight_apply, C, toAdd_mul, toAdd_ofAdd, map_add, ρ1]; ring) (fun x y hx hy => by simp only [smul_add, map_add, hx, hy, neg_add])
  have Fsmul : ∀ (a : R) y, Fh (algebraMap R (Cyc R q) a • y) = a * Fh y := fun a => RankOneCoordinates.cyc_ind X ok' (fun g b c s => by
      rw [smul_smul, MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.single_mul_single, one_mul, hFh, hFh, hθ, hθ]
      simp only [AddMonoidHom.mulRight_apply]
      show a * b * C g s = a * (b * C g s)
      ring) (fun x y hx hy => by simp only [smul_add, map_add, hx, hy, mul_add])
  have main : ∀ x ∈ DifferentialGrading.X ((n + 1 : ℕ) : ℤ), E' x = Fh (σ 0 (d x)) + (-1) ^ n * E (κ x) := by
    intro x hx
    have h := congrArg Fh (hσ 0 (n + 1) x hx)
    rw [map_sub, Fd, map_zsmul, Fs, show chg X S χ' (Cyc.aug R q).toRingHom 1 (σ 0 x) = x from congrFun s0 x,
      show chg X S χ' (Cyc.aug R q).toRingHom 1 (σ (0 + 1) x) = κ x from congrFun s1 x] at h
    rw [zsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  have E'deg := ev_deg X ok hE' (n + 1) (fun s hs => by
    match s with
    | [] => simp [cupOneCochain]
    | [_] => simp [cupOneCochain]
    | v :: w :: s => simp only [cupOneCochain]; rw [fl (w :: s) (by simp at hs ⊢; omega), mul_zero])
  have Edeg := ev_deg X ok hE n fl
  have hdg := RankOneCoordinates.isDifferentialGraded_one X (R := R) (S := S) (χ := 1)
  refine ⟨{ toFun := fun z => Fh (σ 0 (hdg.part n z)), map_add' := ?_, map_smul' := ?_ }, fun y => ?_⟩
  · intro z z'; simp only [map_add]
  · intro a z; simp only [map_smul, LinearMap.map_smulₛₗ, Fsmul, RingHom.id_apply, smul_eq_mul]
  · have e1 : E' y = E' (hdg.part ((n + 1 : ℕ) : ℤ) y) :=
      (apply_part hdg E'.toAddMonoidHom (fun i z hz hne => E'deg i (Ne.symm hne) z hz) y).symm
    have e2 : E (κ y) = E (κ (hdg.part ((n + 1 : ℕ) : ℤ) y)) :=
      (apply_part hdg (E.toAddMonoidHom.comp κ.toAddMonoidHom) (fun i z hz hne => Edeg (i + -((1 : ℕ) : ℤ)) (by push_cast at hne ⊢; omega) (κ z) (hκ.deg hz)) y).symm
    have e3 : d (hdg.part ((n + 1 : ℕ) : ℤ) y) = hdg.part n (d y) := by rw [hdg.d_part]; congr 2; push_cast; ring
    rw [e1, e2, main _ (hdg.part_mem _ y), e3]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]; ring

end ArtinAllFieldsProofs.RankOneKoszulBockstein
