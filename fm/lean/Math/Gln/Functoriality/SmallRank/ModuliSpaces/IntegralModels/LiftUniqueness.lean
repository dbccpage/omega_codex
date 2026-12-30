import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianInfinitesimalPointsTorsion
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

theorem inf_kill {O T κ : Type} [CommRing O] [CommRing T] [Field κ] [Algebra O T] [Algebra O κ] [IsArtinianRing T]
    [IsLocalRing T] {g : ℕ} (X : AbS O g) (F : T →ₐ[O] κ) (hF : Function.Surjective F) {p : ℕ} (hp : (p : κ) = 0) :
    ∃ n : ℕ, ∀ x : X.P T, P.map X F x = 0 → p ^ n • x = 0 := by
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal T).1 inferInstance
  have h1 : RingHom.ker F.toRingHom ^ (n + 1) = ⊥ := le_bot_iff.1
    ((Ideal.pow_right_mono (le_maximalIdeal (RingHom.ker_ne_top _)) _).trans (by rw [pow_succ, hn]; simp))
  have h2 : ((p ^ (n + 1) : ℕ) : T) = 0 := by
    rw [← Ideal.mem_bot, ← h1, Nat.cast_pow]
    exact Ideal.pow_mem_pow ((map_natCast F.toRingHom p).trans hp) _
  refine ⟨(n + 1) * n, fun x hx => ?_⟩
  rw [pow_mul]
  exact RelativeGroupLaw.nsmul_pow_eq_one_of_isInfinitesimal_of_smooth X.L X.comm X.bundle.smooth _ h2 _ n h1 x
    ((UnitaryShimuraModels.Lie.map_mk_iff F hF _ (fun _ => Iff.rfl) x).2 hx)
variable {c : Ctx} {B : c.B} {p p' : c.P} {M : c.M B p} {M' : c.M B p'} {θ : Hom M.v.X M'.v.X}
theorem p_res : (c.l.p : c.κ) = 0 := by
  have := (residue_eq_zero_iff _).2 (c.ov _ c.l.p_mem)
  rwa [map_natCast, map_natCast] at this
theorem map_ofId_eq_eK_sp {y} {z : M.u.X.P B.O} (h : P.map _ (Algebra.ofId B.O c.Ω) z = eO M (p.μ.η y)) :
    P.map _ (Algebra.ofId B.O c.κ) z = eK M (M.sp y) := by
  rw [← map_red_eq_of_map_gen_eq M (z := P.map _ (Algebra.ofId B.O c.𝒪) z) (by
    rw [UnitaryShimuraModels.Lie.map_map, ← h, Subsingleton.elim ((gen B).comp _) (Algebra.ofId B.O c.Ω)]), UnitaryShimuraModels.Lie.map_map,
    Subsingleton.elim ((red B).comp _) (Algebra.ofId B.O c.κ)]
variable (M) in
def Rat : Prop := ∀ Y : LocalMatrixAlgebra c.D c.w, HasZeroFirstRow Y →
  ∃ z : M.u.X.P B.O, P.map _ (Algebra.ofId B.O c.Ω) z = eO M (p.μ.η (c.l.ι Y))
theorem visible_local_embedding (Y : LocalMatrixAlgebra c.D c.w) : c.l.HasTrivialConjugateComponent (c.l.ι Y) := LocalAnnihilatorLattice.vis_of_pow_smul_mem c.l (ex_pow c.l Y)
theorem agree (hr : Rat M) (hr' : Rat M') (hθ : M.Match M' c.l.HasTrivialConjugateComponent θ) {S : Type} [CommRing S] {σ : B.O →+* S}
    (hσ : Function.Surjective σ) {u u' g g' h θ₀} (H : ObjectLiftData M M' θ σ u u' g g' h θ₀) {T : Type} [CommRing T]
    [IsArtinianRing T] [IsLocalRing T] [Algebra B.O T] [Algebra S T] (hh : (algebraMap S T).comp σ = algebraMap B.O T)
    (F : T →ₐ[B.O] c.κ) (hF : Function.Surjective F) {Y : LocalMatrixAlgebra c.D c.w} (h0 : HasZeroFirstRow Y) {z z'}
    (hz : P.map _ (Algebra.ofId B.O c.Ω) z = eO M (p.μ.η (c.l.ι Y)))
    (hz' : P.map _ (Algebra.ofId B.O c.Ω) z' = eO M' (p'.μ.η (c.l.ι Y))) (x : u.X.P T)
    (hx : pa H.b.1 hh x = P.map _ (Algebra.ofId B.O T) z) :
    pa H.b'.1 hh (Hom.app θ₀ _ x) = P.map _ (Algebra.ofId B.O T) z' := by
  obtain ⟨n, hn⟩ := inf_kill M'.u.X F hF (p_res (c := c))
  have hp : ((c.l.p ^ n : ℕ) : Kw c.w) ≠ 0 := by
    rw [← map_natCast (algebraMap c.k (Kw c.w))]
    exact (map_ne_zero _).2 (by exact_mod_cast (pow_pos c.l.prime.pos n).ne')
  obtain ⟨Y₁, rfl⟩ : ∃ Y₁, Y = ((c.l.p ^ n : ℕ) : Kw c.w) • Y₁ := ⟨_, (smul_inv_smul₀ hp Y).symm⟩
  have h1 : HasZeroFirstRow Y₁ := fun j => (mul_eq_zero.1 (h0 j)).resolve_left hp
  obtain ⟨z₁, e₁⟩ := hr Y₁ h1
  obtain ⟨z₁', e₁'⟩ := hr' Y₁ h1
  obtain rfl : z = c.l.p ^ n • z₁ := map_inj (Algebra.ofId B.O c.Ω) Subtype.val_injective (by
    rw [hz, map_nsmul, e₁, ← ip, map_nsmul, map_nsmul])
  obtain rfl : z' = c.l.p ^ n • z₁' := map_inj (Algebra.ofId B.O c.Ω) Subtype.val_injective (by
    rw [hz', map_nsmul, e₁', ← ip, map_nsmul, map_nsmul])
  obtain ⟨x₁, e⟩ := pa_surjective H.b.1 hh (P.map _ (Algebra.ofId B.O T) z₁)
  obtain rfl : x = c.l.p ^ n • x₁ := pa_injective H.b.1 hh (by rw [hx, map_nsmul, map_nsmul, e])
  rw [map_nsmul, map_nsmul, map_nsmul, ← sub_eq_zero, ← smul_sub]
  refine hn _ ?_
  have f1 : F.comp (Algebra.ofId B.O T) = Algebra.ofId B.O c.κ := Subsingleton.elim _ _
  rw [map_sub, sub_eq_zero, UnitaryShimuraModels.Lie.map_map, f1, map_ofId_eq_eK_sp e₁', ← hθ.2 _ (visible_local_embedding Y₁)]
  have k := congrArg (P.map _ F) e
  rw [UnitaryShimuraModels.Lie.map_map, f1, map_ofId_eq_eK_sp e₁] at k
  replace k := congrArg Subtype.val k
  have := mono_baseChange_of_surjective H.b.1 hσ
  have k' : spm F.toRingHom ≫ x₁.1 = (M.sp (c.l.ι Y₁)).1 ≫ h := by
    rw [← cancel_mono g, Category.assoc, Category.assoc, H.e]; exact k
  apply Subtype.ext
  rw [UnitaryShimuraModels.Lie.map_val, point_along_baseChange_val, Hom.app_val, eK, point_along_baseChange_val, Hom.app_val, Category.assoc, reassoc_of% k', H.w, Category.assoc]
theorem uniq_step (ws : SpecialisationMapProperties) (zo : OrdinaryInvariantVanishing) (zl : IsoLiftsOfInvariantVanishes) (hB : B.IsStrictlyHenselianSubring) (s1 : M.Std c.l) (hr : Rat M) (hr' : Rat M')
    (hθ : M.Match M' c.l.HasTrivialConjugateComponent θ) {R : Type} [CommRing R] [IsArtinianRing R]
    [IsLocalRing R] [Algebra B.O R] (hμ : Function.Surjective (algebraMap B.O R)) (I : Ideal R) (hI : I ≠ ⊤)
    (hI' : maximalIdeal R * I = ⊥) {ρ : R →+* c.κ} (hρ : ρ.comp (algebraMap B.O R) = rho B) (hρ₁ : ∀ r ∈ I, ρ r = 0)
    (H : HasObjectLift M M' θ ((Ideal.Quotient.mk I).comp (algebraMap B.O R))) : HasObjectLift M M' θ (algebraMap B.O R) := by
  obtain ⟨u, u', g, g', h, θ₀, H⟩ := H
  refine lf_algebraMap_of_lift zo zl ws s1 hμ I hI hI' hρ hB H fun xb hxb => ?_
  obtain ⟨y, Y, hy, rfl⟩ := exists_sp_eq_of_tor M ws xb hxb
  rw [tor_sp_iff ws s1 hy] at hxb
  obtain ⟨Z, hZ⟩ := c.l.ι_range y ⟨1, hxb.1.1, hxb.2.1⟩
  have k1 := (locAlg_holds _ _ _ c.l).2.1 y (-Z) hy (by rwa [map_neg, ← sub_eq_add_neg])
  let Y₀ : LocalMatrixAlgebra c.D c.w := Matrix.of fun i j => if i = 0 then 0 else Y i j
  have h0 : HasZeroFirstRow Y₀ := fun j => by simp [Y₀]
  have k2 : M.sp (y + c.l.ι Y) = M.sp (c.l.ι Y₀) := by
    rw [← sub_eq_zero, ← map_sub, add_sub_assoc, ← map_sub, sp_add_iota_eq_zero_iff M ws s1 hy]
    exact ⟨k1, fun i hi j => by simp [Y₀, hi]⟩
  have k3 : ∀ x : Kw c.w, HasIntegralLowerRows (x • Y) → IsIntegralMatrix₅ (x • Y₀) := fun x hx i j => by
    by_cases hi : i = 0
    · simp [Y₀, hi]
    · simpa [Y₀, hi] using hx i hi j
  have k4 : (c.l.b₀ : c.D.O) ^ 1 • c.l.ι Y₀ ∈ c.D.Λ ∧ c.l.p ^ 1 • c.l.ι Y₀ ∈ c.D.Λ :=
    ⟨by rw [ib, c.l.ι_mem]; exact k3 _ hxb.1.2, by rw [ip, c.l.ι_mem]; exact k3 _ hxb.2.2⟩
  obtain ⟨z, hz⟩ := hr Y₀ h0
  obtain ⟨z', hz'⟩ := hr' Y₀ h0
  have tz : ∀ {q : c.P} (N : c.M B q) z, P.map _ (Algebra.ofId B.O c.Ω) z = eO N (q.μ.η (c.l.ι Y₀)) →
      Loc.Tor c.l N.u.i 1 z := fun N z hz => by
    have := (tor_eta N _).2 k4
    rw [← hz] at this
    exact ⟨map_inj (Algebra.ofId B.O c.Ω) Subtype.val_injective
      ((UnitaryShimuraModels.Lie.app_map _ _ z).symm.trans (this.1.trans (map_zero _).symm)),
      map_inj (Algebra.ofId B.O c.Ω) Subtype.val_injective (by rw [map_nsmul, this.2, map_zero])⟩
  have hσ : Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap B.O R)) := by
    rw [RingHom.coe_comp]; exact Ideal.Quotient.mk_surjective.comp hμ
  have hT : (algebraMap R R).comp (algebraMap B.O R) = algebraMap B.O R := rfl
  obtain ⟨_, hh⟩ := quot_alg hT I
  have hJ : I.map (algebraMap R R) = I := Ideal.map_id I
  have := Ideal.Quotient.nontrivial_iff.2 (hJ.symm ▸ hI)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (I.map (algebraMap R R))) Ideal.Quotient.mk_surjective
  let ρ' : R →ₐ[B.O] c.κ := { ρ with commutes' := fun r => congrArg (fun f : B.O →+* c.κ => f r) hρ }
  let F := Ideal.Quotient.liftₐ (I.map (algebraMap R R)) ρ' fun r hr => hρ₁ r (hJ ▸ hr)
  obtain ⟨x₀, k5⟩ := pa_surjective H.b.1 hh (P.map _ (Algebra.ofId B.O _) z)
  have k6 := agree hr hr' hθ hσ H hh F
    (fun a => by obtain ⟨b, rfl⟩ := hB.2 a; exact ⟨algebraMap B.O _ b, F.commutes b⟩) h0 hz hz' x₀ k5
  have f1 : (Ideal.Quotient.mkₐ B.O (I.map (algebraMap R R))).comp (Algebra.ofId B.O R) = Algebra.ofId B.O _ :=
    Subsingleton.elim _ _
  rw [← f1, ← UnitaryShimuraModels.Lie.map_map] at k5 k6
  have k7 := map_ofId_eq_eK_sp hz
  rw [← k2, ← Subsingleton.elim (ρ'.comp (Algebra.ofId B.O R)) (Algebra.ofId B.O c.κ), ← UnitaryShimuraModels.Lie.map_map] at k7
  refine ⟨R, inferInstance, inferInstance, inferInstance, hT, inferInstance, ρ, P.map _ (Algebra.ofId B.O R) z,
    P.map _ (Algebra.ofId B.O R) z', x₀.1, rfl, congrArg Subtype.val k7, tor_map _ (tz M z hz),
    congrArg Subtype.val k5, (Category.assoc _ _ _).symm.trans (congrArg Subtype.val k6), ?_⟩
  have := (tor_map (Algebra.ofId B.O R) (tz M' z' hz')).1
  rw [pow_one] at this
  rw [Loc.b, mul_comm, Subring.coe_mul, IsogenyPointLifting.orderActionOnPoints_mul, this, IsogenyPointLifting.orderActionOnPoints_zero_right]
theorem hasObjectLift_maximalIdeal_pow (ws : SpecialisationMapProperties) (zo : OrdinaryInvariantVanishing) (zl : IsoLiftsOfInvariantVanishes) (hB : B.IsStrictlyHenselianSubring) (s1 : M.Std c.l) (hr : Rat M) (hr' : Rat M')
    (hθ : M.Match M' c.l.HasTrivialConjugateComponent θ) (j : ℕ) : HasObjectLift M M' θ (algebraMap B.O (MaximalIdealSuccPowQuotient B j)) := by
  induction j with
  | zero =>
    have H : HasObjectLift M M' θ (rho B) := ⟨_, _, _, _, 𝟙 _, θ, M.bcv, M'.bcv, Category.id_comp _, hθ.1, Category.id_comp _⟩
    let e := RingEquiv.ofBijective (rj B 0) ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      rw [← Ideal.mem_bot, ← maximalIdeal_succPowQuotient_pow_eq_bot]; exact (pow_one (maximalIdeal (MaximalIdealSuccPowQuotient B 0))).ge (rj_eq_zero_iff.1 hx),
      Function.Surjective.of_comp (g := algebraMap B.O _) (by rw [← RingHom.coe_comp, rj_comp_algebraMap]; exact hB.2)⟩
    have h : e.symm.toRingHom.comp (rho B) = algebraMap B.O _ := RingHom.ext fun r => e.symm_apply_eq.2 rfl
    rw [← h]
    exact H.bc hB.2 _ (ρ := rj B 0) (by rw [h, rj_comp_algebraMap])
  | succ j ih =>
    exact uniq_step ws zo zl hB s1 hr hr' hθ (R := MaximalIdealSuccPowQuotient B (j + 1)) Ideal.Quotient.mk_surjective (MaximalIdealPowGradedPiece B j) (Ij_ne_top j)
      (maximalIdeal_mul_Ij_eq_bot j) (rj_comp_algebraMap _) (fun r hr => rj_eq_zero_iff.2 (Ideal.pow_le_self j.succ_ne_zero hr)) ih.next
theorem lift_O (ws : SpecialisationMapProperties) (zo : OrdinaryInvariantVanishing) (zl : IsoLiftsOfInvariantVanishes) (hB : B.IsStrictlyHenselianSubring) (s1 : M.Std c.l) (hr : Rat M) (hr' : Rat M')
    (hθ : M.Match M' c.l.HasTrivialConjugateComponent θ) : ∃ Θ : Hom M.u.X M'.u.X, M.gv ≫ Hom.m Θ = Hom.m θ ≫ M'.gv := by
  have := hB.1
  refine hom_glue res_zero hB.2 M.u.inv M'.u.inv M.va M'.va M.bcv.1 M'.bcv.1 θ fun j => ?_
  obtain ⟨u, u', g, g', h, θ₀, H⟩ := hasObjectLift_maximalIdeal_pow ws zo zl hB s1 hr hr' hθ j
  exact ⟨rj B j, u.X, u'.X, g, g', h, θ₀, rj_comp_algebraMap j, H.b.1, H.b'.1, H.e, H.w⟩
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {t : ℕ} {R : Type} [CommRing R]
theorem iso_inv {u v : PObj D t R} {θ} (h : u.IsIsoBy v θ) :
    ∃ ψ, v.IsIsoBy u ψ ∧ Hom.m θ ≫ Hom.m ψ = 𝟙 _ ∧ Hom.m ψ ≫ Hom.m θ = 𝟙 _ := by
  have := h.1
  obtain ⟨ψ, e⟩ := Lvc.exists_inv θ
  refine ⟨ψ, ⟨by rw [e]; infer_instance, Lvc.isOrderLinearHom_iff.2 fun b => ?_, (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u.inv v.inv).2 ?_⟩, by simp [e],
    by simp [e]⟩
  · rw [e, IsIso.comp_inv_eq, Category.assoc, Lvc.isOrderLinearHom_iff.1 h.2.1 b, IsIso.inv_hom_id_assoc]
  have h2 := neg_mem (picPullback_mem_loc_of_mem_loc v.X.f (Hom.m ψ) (𝟙 _) (by simp [Hom.over]) ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ v.inv u.inv).1 h.2.2))
  rwa [map_sub, picPullback_comp, e, IsIso.inv_hom_id, picPullback_id, neg_sub, ← e] at h2
open Lvc in
theorem iso_rel {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω} {p p' : InfiniteLevelPoint₂ D s}
    {α : Hom p.X p'.X} (h : p.toPObj.IsIsoBy p'.toPObj α) : ∃ δ : D.G, (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ Rel δ p p' ∧
      ∀ y, Hom.app α _ (p.μ.η (δ • y)) = p'.μ.η y := by
  obtain ⟨hα, l, q⟩ := h
  replace q := (lIso_pb_iff_pbc_cl_eq p'.inv p.inv).1 q
  have q' : cl _ (invertible_tensorPower p.inv 1) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) 1) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm one_pos ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have d3 : ∀ y, Hom.app α _ (p.μ.η (δ • y)) = p'.μ.η y := fun y => (hA _ _).1 (d2 y).symm
  refine ⟨δ, d1, ⟨1, 1, 1, α, one_pos, one_pos, one_pos, l, ?_, fun y => by rw [one_smul, d3]⟩, d3⟩
  rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
end
variable {c : Ctx} {B : c.B} {p p' : c.P} {M : c.M B p} {M' : c.M B p'} {θ : Hom M.v.X M'.v.X}
theorem red_eq (ws : SpecialisationMapProperties) {u v : Hom M.u.X M'.u.X} (h : M.gv ≫ Hom.m u = M.gv ≫ Hom.m v) : u = v := by
  obtain ⟨u', e⟩ := exists_hom_baseChange₂ M.bc M'.bc u
  obtain ⟨v', e'⟩ := exists_hom_baseChange₂ M.bc M'.bc v
  obtain ⟨ℓ, h1, h2⟩ := Nat.exists_infinite_primes (c.l.p + 1)
  have h3 : ∀ n, ¬ c.l.p ∣ ℓ ^ n := fun n hd => by
    have := (Nat.prime_dvd_prime_iff_eq c.l.prime h2).1 (c.l.prime.dvd_of_dvd_pow hd); omega
  have : u' - v' = 0 := rigid_holds₂.2.1 c.Ω _ _ _ _ _ ℓ h2 (Nat.cast_ne_zero.2 h2.ne_zero) fun n x hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x _ (pow_pos h2.pos n) hx
    obtain ⟨y', hy'⟩ := p'.μ.surj (Hom.app (u' - v') _ (p.μ.η y)) _ (pow_pos h2.pos n)
      (by rw [← map_nsmul, hx, map_zero])
    have h4 : ℓ ^ n • y' ∈ c.D.Λ := by rw [← p'.μ.ker, map_nsmul, hy', ← map_nsmul, hx, map_zero]
    have h5 : Hom.app (u - v) _ (eO M (p.μ.η y)) = eO M' (p'.μ.η y') := by
      rw [hy', HeckeRelationCalculus.app_sub, HeckeRelationCalculus.app_sub, map_sub, eO, eO, pa_hom_app _ _ _ e, pa_hom_app _ _ _ e']
    have h6 := app_eK_sp M M' h5
    rw [HeckeRelationCalculus.app_sub, show Hom.app u _ (eK M (M.sp y)) = Hom.app v _ (eK M (M.sp y)) from Subtype.ext (by
      simp only [Hom.app_val, eK, point_along_baseChange_val, Category.assoc, h]), sub_self, eq_comm, eK, pa_eq_zero_iff] at h6
    rw [← hy', p'.μ.ker]
    exact (((ws c B p' M').2.2.2.1 y' 0 ⟨(ℓ ^ n : ℕ), LocalAnnihilatorLattice.etaleCentral_natCast c.l (h3 n), LocalAnnihilatorLattice.ann_nat.2 h4⟩).1
      (by rwa [map_zero, add_zero])).1
  exact desc_eq M.bc (Or.inr Subtype.val_injective) (by rw [← e, ← e', sub_eq_zero.1 this])
theorem uniq_core (db : ModelUniquenessDescent) (ws : SpecialisationMapProperties) (rc : RelCalc) (f0 : IsogenyDeterminedByVisibleKernel) (od : OrdCalc) (zo : OrdinaryInvariantVanishing) (zl : IsoLiftsOfInvariantVanishes)
    (hB : B.IsStrictlyHenselianSubring) (hp : c.Split p) (hp' : c.Split p') (s1 : M.Std c.l) (s2 : M'.Std c.l) (hθ : M.Match M' c.l.HasTrivialConjugateComponent θ) :
    ∃ a, Rel a p p' ∧ (∀ y, a • y ∈ c.D.Λ ↔ y ∈ c.D.Λ) ∧ c.l.InP a ∧ (∀ y, c.l.Et y → a • y - y ∈ c.D.Λ) ∧
      ∀ i j, i ≠ 0 → j ≠ 0 → c.l.cw a i j = if i = j then 1 else 0 := by
  have hr : Rat M := fun _ => rat_eta M db rc od ws hB s1 hp
  have hr' : Rat M' := fun _ => rat_eta M' db rc od ws hB s2 hp'
  obtain ⟨ψ, i1, i2, i3⟩ := iso_inv hθ.1
  obtain ⟨Θ, e⟩ := lift_O ws zo zl hB s1 hr hr' hθ
  obtain ⟨Ψ, e'⟩ := lift_O (θ := ψ) ws zo zl hB s2 hr' hr ⟨i1, fun y hy => Subtype.ext (by
    rw [← hθ.2 y hy, Hom.app_val, Hom.app_val, Category.assoc, i2, Category.comp_id])⟩
  have c1 : Hom.comp Ψ Θ = Hom.id _ := red_eq ws (by simp [reassoc_of% e, e', reassoc_of% i2])
  have lin : IsOrderLinearHom M.u.i M'.u.i Θ := fun b => red_eq ws (by
    simp only [Hom.comp_m]
    rw [← reassoc_of% M.bcv.2.1, e, reassoc_of% e, ← M'.bcv.2.1, reassoc_of% Lvc.isOrderLinearHom_iff.1 hθ.1.2.1 b])
  have c2 : mum (1 • pbc (Hom.m Θ) (cl M'.u.L M'.u.inv)) = mum (1 • cl M.u.L M.u.inv) :=
    mum_eq_of_mum_pbc_eq_of_ker_le_maximalIdeal M.bcv.1 (fun r hr => (res_zero r).1 hr) (by
      rw [mum_pbc_nsmul_pbc_hom M'.bcv.1.pb.w e.symm ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M'.u.inv M'.v.inv).1 M'.bcv.2.2),
        mum_pbc_nsmul ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M.u.inv M.v.inv).1 M.bcv.2.2), one_smul, one_smul]
      exact mum_eq_of_sub_mem_Loc ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M'.v.inv M.v.inv).1 hθ.1.2.2))
  obtain ⟨α, ea⟩ := exists_hom_baseChange₂ M.bc M'.bc Θ
  have c3 := mum_pbc_eq_of_mum_eq M.bc c2
  rw [mum_pbc_nsmul_pbc_hom M'.bc.pb.w ea (pol_loc M'), mum_pbc_nsmul (pol_loc M), one_smul, one_smul, map_nsmul] at c3
  have la : IsOrderLinearHom p.i p'.i α := fun b => hom_ext_of_baseChange₂ M'.bc (by
    simp only [Hom.comp_m, Category.assoc]
    rw [ea, reassoc_of% M.lin, M'.lin, reassoc_of% ea, Lvc.isOrderLinearHom_iff.1 lin b])
  obtain ⟨β, eb⟩ := exists_hom_baseChange₂ M'.bc M.bc Ψ
  have c4 : Hom.comp β α = Hom.id _ := hom_ext_of_baseChange₂ M.bc (by
    rw [Hom.comp_m, Category.assoc, eb, reassoc_of% ea, ← Hom.comp_m, c1]; simp)
  have ht : 0 < c.t := Nat.pos_of_ne_zero fun h => c.ht (h ▸ dvd_zero _)
  obtain ⟨α', i4, i5⟩ := f0 _ _ _ c.l 1 c.Ω p.toPObj p.toPObj p'.toPObj (Hom.id _) α c.t c.t
    (fun h => c.l.prime.one_lt.ne' (Nat.dvd_one.1 h)) ht ht (HeckeRelationCalculus.oLinear_id _) la
    ⟨Hom.id _, 1, one_pos, by rw [one_smul, Hom.comp_id]⟩ ⟨β, 1, one_pos, by rw [one_smul, c4]⟩
    ((sc_iff _ p.inv p.inv _ _).2 (by rw [Hom.m_id, picPullback_id])) ((sc_iff _ p'.inv p.inv _ _).2 c3) fun T _ _ x _ => by
      rw [HeckeRelationCalculus.hom_app_id]
      exact ⟨fun h => by rw [h, map_zero], fun h => by
        rw [← HeckeRelationCalculus.hom_app_id _ x, ← c4, Hom.comp_app, h, map_zero]⟩
  rw [Hom.comp_id] at i5
  subst i5
  obtain ⟨δ, d1, d2, d3⟩ := iso_rel i4
  have key : ∀ y, c.l.HasTrivialConjugateComponent y → M.sp (δ • y - y) = 0 := fun y hy => by
    have h1 := app_eK_sp M M' (φ := Θ) (y := δ • y) (y' := y) (by rw [← d3]; exact (pa_hom_app _ _ _ ea _).symm)
    rw [← hθ.2 y hy, eK, eK, ← pa_hom_app _ _ M'.bcv.1 e.symm, (pa_injective _ _).eq_iff] at h1
    have := hθ.1.1
    rw [map_sub, Lvc.app_inj θ _ h1, sub_self]
  have tri : Tri (c.l.cw δ) := fun i hi j => by
    by_contra hc
    have h0 : (c.l.cw δ - 1) i j ≠ 0 := by rwa [Matrix.sub_apply, Matrix.one_apply, sub_ne_zero]
    have h1 := key _ (visible_local_embedding ((be c.l * (c.l.cw δ - 1) i j)⁻¹ • 1))
    rw [c.l.smul_embedding_eq_localMatrix_mul, ← map_sub, ← zero_add (c.l.ι _), sp_add_iota_eq_zero_iff M ws s1 (et_zero _), mul_smul_comm, mul_one,
      ← smul_sub] at h1
    have h2 := h1.2 i hi j
    rw [Matrix.smul_apply, smul_eq_mul, mul_inv, mul_assoc, inv_mul_cancel₀ h0, mul_one, map_inv₀, be, c.l.b₀_val,
      ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
    omega
  refine ⟨δ, d2, d1, fun i hi => by rw [tri i hi, if_neg hi], fun y hy => ?_, fun i j hi _ => tri i hi j⟩
  have h1 : c.l.Et (δ • y) := by
    obtain ⟨z, hz, h⟩ := hy
    exact ⟨z, hz, by rw [← c.D.G_lin, d1]; exact h⟩
  exact ((sp_add_iota_eq_zero_iff M ws s1 (et_sub _ h1 hy) 0).1 (by rw [map_zero, add_zero]; exact key y (LocalAnnihilatorLattice.visible_of_etale _ hy))).1
end UnitaryShimuraModels.IntegralPointsContraction
open UnitaryShimuraModels.IntegralPointsContraction in
theorem UnitaryShimuraModels.liftUniq_of_igusaCalculus_of_zLift (db : UnitaryShimuraModels.ModelUniquenessDescent) (ws : UnitaryShimuraModels.SpecialisationMapProperties) (ig : UnitaryShimuraModels.IgusaCalculus) (rc : UnitaryShimuraModels.RelCalc) (f0 : UnitaryShimuraModels.IsogenyDeterminedByVisibleKernel)
    (od : UnitaryShimuraModels.OrdCalc) (zo : UnitaryShimuraModels.OrdinaryInvariantVanishing) (zl : UnitaryShimuraModels.IsoLiftsOfInvariantVanishes) : UnitaryShimuraModels.LiftUniq := by
  intro c B B' p p' M M' hp hp' s1 s2 h
  obtain ⟨C, hC, l1, l2, -⟩ := (db c).1 B B' ∅
  obtain ⟨N, -⟩ := (db c).2.1 B C p M l1
  obtain ⟨N', -⟩ := (db c).2.1 B' C p' M' l2
  have r := (rc c.k c.D c.Ω (c.𝒪.subtype.comp c.s)).1
  have st : ∀ {B₁ : c.B} {q} (A : c.M B₁ q) (A' : c.M C q), A.Std c.l → A'.Std c.l := fun {B₁ q} A A' hA => by
    rw [UnitaryShimuraModels.IntegralPointModel.Std, (ig c).1 B₁ C q q A A' 1 (r q), map_one, Matrix.mulVecLin_one, Submodule.comap_id]; exact hA
  obtain ⟨θ, hθ⟩ := (ig c).2.2.2 B B' C C p p' p p' M M' N N' 1 (r p) (r p') s1 s2
    (fun i hi => by rw [map_one, Matrix.one_apply, if_neg hi]) h
  exact uniq_core db ws rc f0 od zo zl hC hp hp' (st M N s1) (st M' N' s2) hθ
end
end
