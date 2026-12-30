import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CauchySeriesUnit
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical ArtinAllFields.EF.MC
namespace ArtinAllFields.EF.Op.BoundaryOperators
open Filter _root_.ArtinAllFields.Cx
open MC (LaurentRing₃ FieldChoices GlobalChoices₂)
open MC.Th (idelicThetaOperator Adm)
open MC.MainConjecturePropagation.ThetaPropagation (lmap)
open scoped ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open Sh (Oper)
open ArtinSoluble.L.Loc (Z2)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (a a' : ℕ) {L M : Set (Pl 𝔫.K)}
  {A R G : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [Algebra (Witt p) R] [CommGroup G] [Finite G] {cl : (Af 𝔫.K)ˣ →* G}

theorem push_push {C D : Type} [CommRing C] [Algebra ℤ_[p] C] [CommRing D] [Algebra ℤ_[p] D] {U} (h : Adm 𝔬 L M U) (nil : IsNilpotent (p : A)) (ι : A →+* C) (ψ : C →+* D) (n ℓ) :
    ((idelicThetaOperator 𝔬 A n L M U ℓ).push ι L).push ψ L = (idelicThetaOperator 𝔬 A n L M U ℓ).push (ψ.comp ι) L := by
  have z := h.isZeta nil (𝔬.nonempty_cyc A nil).some n
  rw [MC.Th.gop_eq_zop_ker nil, MC.Th.push_zop_eq_zop_comp z h.le _ _ le_rfl, MC.Th.push_zop_eq_zop_comp z h.le _ _ le_rfl, MC.Th.push_zop_eq_zop_comp z h.le _ _ le_rfl]; rfl

set_option maxHeartbeats 800000 in
theorem whole_theta' : ∃ w : (Witt p)ˣ, ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (nil : IsNilpotent (p : A)) b, ∃ u : ℤ_[p]ˣ,
    ∀ {R A₁ A₂ G : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing A₁] [Algebra ℤ_[p] A₁] [Algebra (Witt p) A₁] [CommRing A₂] [Algebra ℤ_[p] A₂] [Algebra (Witt p) A₂]
    [CommGroup G] [Finite G] (φ : A →+* R) (φ₁ : A₁ →+* R) (φ₂ : A₂ →+* R) (n₁ : IsNilpotent (p : A₁)) (n₂ : IsNilpotent (p : A₂)),
    φ₁.comp (algebraMap _ _) = φ.comp (algebraMap (Witt p) _) → φ₂.comp (algebraMap _ _) = φ.comp (algebraMap (Witt p) _) →
    ∀ {C : Type} [CommRing C] [Algebra ℤ_[p] C] [Algebra (Witt p) C] (σ : 𝔬.Cyc C) (ι : A →+* C) (ψ : C →+* R), ι.comp (algebraMap (Witt p) A) = algebraMap _ C →
    (∀ x, ψ (ι x) = φ x) → ∀ {L M U} {cl : (Af 𝔫.K)ˣ →* G} {χ₁ χ₂ : (cen 𝔬).range →* Cˣ} {𝒵₁ 𝒵₂ : Set ((Af 𝔫.K)ˣ × R)}, Adm 𝔬 L M U → IsClassFn M cl → IsLocallyConstant χ₁ →
    IsLocallyConstant χ₂ → (∀ z, (z.1, ψ (χ₁ z)) ∈ 𝒵₁) → (∀ z, (z.1, ψ (χ₂ z)) ∈ 𝒵₂) → letI := (φ.comp (algebraMap (Witt p) A)).toAlgebra; ∃ v : LaurentMonoidAlgebra R G,
    Sh.Oper.HasBd (n := a + 1) (n' := a' + 1) b (Prod.map id (algebraMap R _) '' 𝒵₁) (Prod.map id (algebraMap R _) '' 𝒵₂)
      (whole 𝔫.X L M (tame 𝔫 R) cl (lmap φ ∘ MC.Th.ker (𝔬.nonempty_cyc A nil).some (a + 1 + a') ·)) 1
      (fun _ => v • whole 𝔫.X L M (tame 𝔫 R) cl (lmap φ₁ ∘ MC.Th.ker (𝔬.nonempty_cyc A₁ n₁).some a ·))
      (fun _ => whole 𝔫.X L M (tame 𝔫 R) cl (lmap φ₂ ∘ MC.Th.ker (𝔬.nonempty_cyc A₂ n₂).some a' ·)) ∧ ∀ x, cf x v = ψ (ι (algebraMap _ A u.1 * algebraMap _ A w.1) *
        wv (cauchyKappaDistribution a a' σ) (fun y => (both 𝔬 χ₁ χ₂ y).1) (fun y => cl (spot 𝔬 a a' y)) x.1 x.2) := by
  refine (exists_rule 𝔬 a a').imp fun w H A _ _ _ nil b => (H A (𝔬.nonempty_cyc A nil).some b nil).imp ?_
  rintro u ⟨c, ec, H⟩ R A₁ A₂ G _ _ _ _ _ _ _ _ _ _ φ φ₁ φ₂ n₁ n₂ w₁ w₂ C _ _ _ σ ι ψ wι eφ L M U cl χ₁ χ₂ 𝒵₁ 𝒵₂ h hc l₁ l₂ m₁ m₂
  let := (φ.comp (algebraMap (Witt p) A)).toAlgebra
  have w₀ : φ.comp (algebraMap (Witt p) A) = algebraMap _ R := rfl
  have nR : IsNilpotent (p : R) := by simpa using nil.map φ
  obtain ⟨τ'⟩ := 𝔬.nonempty_cyc R nR
  generalize (𝔬.nonempty_cyc A nil).some = τ, (𝔬.nonempty_cyc A₁ n₁).some = τ₁, (𝔬.nonempty_cyc A₂ n₂).some = τ₂, algebraMap _ A u.1 * algebraMap _ A w.1 = r at ec H ⊢
  have k := lmap_ker τ τ' w₀ h nil
  have k₁ := lmap_ker τ₁ τ' w₁ h n₁ a
  have k₂ := lmap_ker τ₂ τ' w₂ h n₂ a'
  have ext (χ : (cen 𝔬).range →* Cˣ) (l : IsLocallyConstant χ) : ∃ ω : (Af 𝔫.K)ˣ → (LaurentMonoidAlgebra R G)ˣ, IsLocallyConstant (ω ∘ cen 𝔬) ∧
      ∀ z, ω (cen 𝔬 z) = (χ ((cen 𝔬).rangeRestrict z))⁻¹.map ((algebraMap R (LaurentMonoidAlgebra R G)).comp ψ).toMonoidHom := by
    obtain ⟨ω, e⟩ := Subtype.val_injective.surjective_comp_right fun z => (χ z)⁻¹.map ((algebraMap R (LaurentMonoidAlgebra R G)).comp ψ).toMonoidHom
    exact ⟨ω, ((congrArg IsLocallyConstant e).mpr (l.inv.comp _)).comp_continuous (f := (cen 𝔬).rangeRestrict) ((continuous_cen 𝔬).subtype_mk _),
      fun z => congrFun e ((cen 𝔬).rangeRestrict z)⟩
  obtain ⟨ω₁, s₁, e₁⟩ := ext χ₁ l₁
  obtain ⟨ω₂, s₂, e₂⟩ := ext χ₂ l₂
  have lq := hc.smooth.comp_continuous (continuous_spot 𝔬 a a')
  have lχ := (lc_both 𝔬 l₁ l₂).comp Units.val
  let f (y) : LaurentMonoidAlgebra R G := .single (cl (spot 𝔬 a a' y)) (lC (ψ (both 𝔬 χ₁ χ₂ y)))
  have lf : IsLocallyConstant f := lq.comp₂ lχ fun q r => MonoidAlgebra.single q (lC (ψ r))
  have d := (isUnitDist_kappaDist a a' τ).dist
  have d' : Kron.IsDist .univ fun V => (up G).comp (lmap φ) (cauchyKappaDistribution a a' τ V) := d.map ((up G).comp (lmap φ)).toAddMonoidHom
  have co := MC.Th.cls_comp hc (MonoidAlgebra.of (LaurentRing₃ R) G)
  have al (r : R) : algebraMap R (LaurentMonoidAlgebra R G) r = .single 1 (lC r) := rfl
  replace H := H (LaurentMonoidAlgebra R G) ((up G).comp (lmap φ)) h L h.le ω₁ ω₂ (Prod.map id (algebraMap R _) '' 𝒵₁) (Prod.map id (algebraMap R _) '' 𝒵₂) s₁ s₂
    (fun z => by rw [e₁, e₂]; exact ⟨⟨_, m₁ ((cen 𝔬).rangeRestrict z), rfl⟩, _, m₂ ((cen 𝔬).rangeRestrict z), rfl⟩) _ 1 _ _ co (fun _ => ⟨co, co⟩)
    (integ (fun V => (up G).comp (lmap φ) (cauchyKappaDistribution a a' τ V)) f) fun x y => by
      rw [Finset.sum_range_one, mul_comm (integ _ f), ← smul_eq_mul _ (integ _ f), ← Lc.integ_smul d' (isSchwartz_of_isLocallyConstant lf)]
      refine congrArg _ (funext fun z => ?_)
      simp only [e₁, e₂, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.comp_apply, al, f, smul_eq_mul, MonoidAlgebra.of_apply,
        MonoidAlgebra.single_mul_single, one_mul, mul_one, ← map_mul]
      rw [div_mul_div_comm, div_eq_mul_inv, both_apply 𝔬 χ₁, mul_inv (χ₁ _)]
      simp only [spot, both_apply, powMonoidHom_apply, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_pow, MonoidHom.coe_rangeRestrict, Units.val_mul]
  simp only [show c (a + 1 + (a' + 1)) = _ from ec (a + 1 + a'), ec, RingHom.comp_apply, show ∀ x, lmap φ (tame 𝔫 A x) = _ from congrFun (lmap_tame w₀)] at H
  have nl {n c} (k' : _ ∧ _) : (whole 𝔫.X L M (tame 𝔫 R) cl (lmap φ ∘ MC.Th.ker τ n ·) - whole 𝔫.X L M (tame 𝔫 R) cl c).Null :=
    null_via (whole_congr hc h.le (k n).1 (zeta_tame τ' h nR n) (k n).2) (whole_congr hc h.le k'.1 (zeta_tame τ' h nR n) k'.2)
  refine ⟨_, hasBd_congr H (null_smul (nl k₁) _) (nl k₂), fun x => ?_⟩
  rw [show up G (lmap φ (lC r)) = algebraMap R _ (φ r) from congrArg (up G) (HahnSeries.map_C r φ), ← Algebra.smul_def, map_smul, map_mul, eφ]
  have d := (isUnitDist_kappaDist a a' σ).dist
  refine congrArg (φ r * ·) (.trans (integ_rel (cf x).toAddMonoidHom d' ((d.map (MC.LaurentRing₃.coeff x.2)).map ψ.toAddMonoidHom) lf (lc_cut lq (lχ.comp ψ) x.1) fun V o y => ?_)
    (map_fibreCoeff_eq_integ d lq lχ ψ _ _).symm)
  by_cases e : cl (spot 𝔬 a a' y) = x.1 <;> simp [f, laurentMonoidCoeff_apply, e, coeff_mul_laurentConst]
  rw [← lmap_kappaDist a a' τ σ wι o]; exact congrArg (· * _) (eφ _).symm

theorem ser_theta' : ∃ w : (Witt p)ˣ, ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (nil : IsNilpotent (p : A)) b, ∃ u : ℤ_[p]ˣ,
    ∀ {R A₁ A₂ G : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing A₁] [Algebra ℤ_[p] A₁] [Algebra (Witt p) A₁] [CommRing A₂] [Algebra ℤ_[p] A₂] [Algebra (Witt p) A₂]
    [CommGroup G] [Finite G] (φ : A →+* R) (φ₁ : A₁ →+* R) (φ₂ : A₂ →+* R), IsNilpotent (p : A₁) → IsNilpotent (p : A₂) →
    φ₁.comp (algebraMap _ _) = φ.comp (algebraMap (Witt p) _) → φ₂.comp (algebraMap _ _) = φ.comp (algebraMap (Witt p) _) →
    ∀ {C : Type} [CommRing C] [Algebra ℤ_[p] C] [Algebra (Witt p) C] (σ : 𝔬.Cyc C) (ι : A →+* C) (ψ : C →+* R), ι.comp (algebraMap (Witt p) A) = algebraMap _ C →
    (∀ x, ψ (ι x) = φ x) → ∀ {L M U} {cl : (Af 𝔫.K)ˣ →* G} {χ₁ χ₂ : (cen 𝔬).range →* Cˣ} {𝒵₁ 𝒵₂ : Set ((Af 𝔫.K)ˣ × R)}, Adm 𝔬 L M U → IsClassFn M cl → IsLocallyConstant χ₁ →
    IsLocallyConstant χ₂ → (∀ z, (z.1, ψ (χ₁ z)) ∈ 𝒵₁) → (∀ z, (z.1, ψ (χ₂ z)) ∈ 𝒵₂) → ∀ x : G × ℤ,
    DualOperator.BdSer (n := a + 1) (n' := a' + 1) b ((idelicThetaOperator 𝔬 A (a + 1 + a') L M (cl · = x.1) (MC.LaurentRing₃.coeff x.2)).push φ L) (win G)
      (fun i j => ψ (ι (algebraMap _ A u.1 * algebraMap _ A w.1) *
        wv (cauchyKappaDistribution a a' σ) (fun y => (both 𝔬 χ₁ χ₂ y).1) (fun y => cl (spot 𝔬 a a' y)) (rest x i j).1 (rest x i j).2))
      (fun x => (idelicThetaOperator 𝔬 A₁ a L M (cl · = x.1) (MC.LaurentRing₃.coeff x.2)).push φ₁ L) (fun x => (idelicThetaOperator 𝔬 A₂ a' L M (cl · = x.1) (MC.LaurentRing₃.coeff x.2)).push φ₂ L) true 𝒵₁ 𝒵₂ := by
  refine (whole_theta' 𝔬 a a').imp fun w H A _ _ _ nil b => (H A nil b).imp ?_
  intro u H R A₁ A₂ G _ _ _ _ _ _ _ _ _ _ φ φ₁ φ₂ n₁ n₂ w₁ w₂ C _ _ _ σ ι ψ wι eφ L M U cl χ₁ χ₂ 𝒵₁ 𝒵₂ h hc l₁ l₂ m₁ m₂
  obtain ⟨v, H, e⟩ := H φ φ₁ φ₂ n₁ n₂ w₁ w₂ σ ι ψ wι eφ h hc l₁ l₂ m₁ m₂
  let := (φ.comp (algebraMap (Witt p) A)).toAlgebra
  have w₀ : φ.comp (algebraMap (Witt p) A) = algebraMap _ R := rfl
  obtain ⟨τ'⟩ := 𝔬.nonempty_cyc R (by simpa using nil.map φ)
  simp only [push_gop_eq_letter w₀ h hc nil, push_gop_eq_letter w₁ h hc n₁, push_gop_eq_letter w₂ h hc n₂]
  exact (ser_whole (n := a + 1) (n' := a' + 1) hc h.le (lmap_ker _ τ' w₀ h nil (a + 1 + a')).1 (lmap_ker _ τ' w₁ h n₁ a).1 (lmap_ker _ τ' w₂ h n₂ a').1 H _ e :)

end ArtinAllFields.EF.Op.BoundaryOperators
