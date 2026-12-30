import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.GroupRingExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Zeta ArtinAllFields.Ch ArtinAllFields.Cx.Lc

variable {p n q : ℕ} [Fact p.Prime] {K A : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A]
  {X : Side p K} {T : Set (Pl K)}

theorem quo_down [NeZero q] (H : Hyp n A X T) : FrameConstruction.IsQuo (RingHom.ker (Cyc.aug A q).toRingHom) (H.augmentationCoefficientMap q) := by
  have k (x : (H.ext q).W) : x - H.upW q (H.augmentationCoefficientMap q x) ∈ RingHom.ker (Cyc.aug A q).toRingHom • (⊤ : Submodule (Cyc A q) (H.ext q).W) := by
    have ind {P : Cyc A q ⊗[A] H.W → Prop} (of : ∀ (a : Cyc A q) x, P (a • 1 ⊗ₜ x)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
      x.induction_on (by simpa using of 0 0) (by simpa [TensorProduct.smul_tmul'] using of) add
    replace ind : ∀ {P : (H.ext q).W → Prop}, (∀ (a : Cyc A q) x, P (a • H.upW q x)) → (∀ x y, P x → P y → P (x + y)) → ∀ x, P x := @ind
    revert x
    refine ind (fun a x => ?_) fun x y a b => ?_
    · rw [map_smulₛₗ, FrameConstruction.down_up, map_smulₛₗ, ← sub_smul]
      exact Submodule.smul_mem_smul (by simp [FrameConstruction.aug_single]) trivial
    · rw [map_add, map_add, add_sub_add_comm]; exact add_mem a b
  exact ⟨fun x => ⟨_, FrameConstruction.down_up x⟩, fun x e => by simpa only [e, map_zero, sub_zero] using k x⟩

variable (q) in
abbrev extChr {Hs : Subgroup (GA K n)} (ψ : Hs →* Aˣ) : Hs →* (Cyc A q)ˣ := (Units.map (algebraMap A (Cyc A q) : A →* Cyc A q)).comp ψ

section
variable [NeZero q] (H : Hyp n A X T) [Module.Projective A H.W] {Hs : Subgroup (GA K n)} {ψ : Hs →* Aˣ} (hi : IsIndAt T H.π Hs ψ)
  {V : Subgroup (GA K n)} (hV : IsOpen (V : Set (GA K n))) (cV : IsCompact (V : Set (GA K n)))
  (triv : ∀ h : Hs, (h : GA K n) ∈ V → ψ h = 1) {χ : (Af K)ˣ →* Aˣ} {θ : (Af K)ˣ →* (Cyc A q)ˣ} {τ : Chr q K}
  (ok : H.Ok χ) (df : FrameConstruction.IsDef (S := T) χ θ τ)
include hi hV cV triv ok df

theorem good_low : FrameConstruction.Good X T (H.augmentationCoefficientMap q) (H.ext q).low H.low := by
  have : Module.Projective (Cyc A q) (H.ext q).W := inferInstanceAs (Module.Projective _ (Cyc A q ⊗[A] H.W))
  refine ⟨(FrameConstruction.hom_down ok df).low, ?_⟩
  exact good_sys_of X (quo_down H) hV cV (χ := coefChr p T (extChr q ψ)) (χ' := coefChr p T ψ)
    (fun h m => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, triv _ m, map_one])
    (fun h => ((Cyc.aug A q).commutes _).symm) (mem_coef_iff (isIndAt_ext q hi)) (mem_coef_iff hi) _

end

variable (X T) in
def highChr {Hs : Subgroup (GA K n)} {Hh : Subgroup (GA K (n + 1))} (L : Hh →* Hs) (d : Hh →* GA K 1) {B : Type} [CommRing B] [Algebra ℤ_[p] B]
    (ψ : Hs →* Bˣ) (χ : (Af K)ˣ →* Bˣ) : Hh →* Bˣ :=
  ψ.comp L * (eps p X.P B).comp (X.cls.comp (Hs.subtype.comp L)) * (χ * eps p X.P B ^ n)⁻¹.comp ((part T).comp (X.cls.comp d))

variable (X T) in
def HighSpec (Hs : Subgroup (GA K n)) : Prop :=
  ∃ (Hh : Subgroup (GA K (n + 1))) (L : Hh →* Hs) (d : Hh →* GA K 1), Continuous (fun x : Hh => (L x : GA K n)) ∧ Continuous d ∧
    ∀ {B W : Type} [CommRing B] [Algebra ℤ_[p] B] [AddCommGroup W] [Module B W] (π : Submodule B (GA K n → W)) (ψ : Hs →* Bˣ)
      (χ : (Af K)ˣ →* Bˣ), IsIndAt T π Hs ψ → IsNilpotent (p : B) → IsLocallyConstant (χ ∘ part T) →
      ∀ f, f ∈ coef T (cong p K (n + 1)) (X.ind T π χ) ↔ IsInd (highChr X T L d ψ χ) f

theorem highChr_triv {Hs : Subgroup (GA K n)} {Hh : Subgroup (GA K (n + 1))} {L : Hh →* Hs} {d : Hh →* GA K 1}
    (cL : Continuous fun x : Hh => (L x : GA K n)) (cd : Continuous d) {B : Type} [CommRing B] [Algebra ℤ_[p] B]
    (ψ : Hs →* Bˣ) (χ : (Af K)ˣ →* Bˣ) (nil : IsNilpotent (p : B)) (sχ : IsLocallyConstant (χ ∘ part T))
    {V : Subgroup (GA K n)} (hV : IsOpen (V : Set (GA K n))) (triv : ∀ h : Hs, (h : GA K n) ∈ V → ψ h = 1) :
    ∃ V' : Subgroup (GA K (n + 1)), IsOpen (V' : Set (GA K (n + 1))) ∧ IsCompact (V' : Set (GA K (n + 1))) ∧
      ∀ x : Hh, (x : GA K (n + 1)) ∈ V' → highChr X T L d ψ χ x = 1 := by
  have := X.totallyComplex
  have e1 : ((L 1 : Hs) : GA K n) = 1 := by simp
  have o1 : {x : Hh | (L x : GA K n) ∈ V} ∈ nhds (1 : Hh) :=
    cL.continuousAt.preimage_mem_nhds (by rw [e1]; exact hV.mem_nhds V.one_mem)
  have l2 : IsLocallyConstant (fun x : Hh => eps p X.P B (X.cls (L x : GA K n))) :=
    (eps_smooth X.P nil).comp_continuous ((continuous_cls X).comp cL)
  have le : IsLocallyConstant (fun y : (Af K)ˣ => eps p X.P B (part T y)) := (eps_smooth X.P nil).comp_continuous (continuous_part T)
  have l3 : IsLocallyConstant (fun x : Hh => (χ (part T (X.cls (d x))) * eps p X.P B (part T (X.cls (d x))) ^ n)⁻¹) :=
    ((sχ.mul (le.comp (· ^ n))).inv).comp_continuous ((continuous_cls X).comp cd)
  have o2 := l2.eventually_eq 1
  have o3 := l3.eventually_eq 1
  obtain ⟨u, hu, sub⟩ := (mem_nhds_subtype _ _ _).1 (Filter.inter_mem o1 (Filter.inter_mem o2 o3))
  obtain ⟨k, hk⟩ := BorelIwasawa.tower.small u hu
  have : NeZero k.factorial := ⟨k.factorial_ne_zero⟩
  refine ⟨cong k.factorial K (n + 1), isOpen_cong, isCompact_cong, fun x m => ?_⟩
  obtain ⟨a1, a2, a3⟩ := sub (hk _ m)
  have t1 := triv _ a1
  simp only [highChr, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, Subgroup.coe_subtype,
    t1, one_mul]
  rw [a2, a3]
  simp

section
variable [NeZero q] (H : Hyp n A X T) [Module.Projective A H.W] {Hs : Subgroup (GA K n)} {ψ : Hs →* Aˣ} (hi : IsIndAt T H.π Hs ψ)
  {V : Subgroup (GA K n)} (hV : IsOpen (V : Set (GA K n))) (cV : IsCompact (V : Set (GA K n)))
  (triv : ∀ h : Hs, (h : GA K n) ∈ V → ψ h = 1) {χ : (Af K)ˣ →* Aˣ} {θ : (Af K)ˣ →* (Cyc A q)ˣ} {τ : Chr q K}
  (ok : H.Ok χ) (df : FrameConstruction.IsDef (S := T) χ θ τ) (hs : HighSpec X T Hs)
include hi hV triv ok df hs

theorem high_data : ∃ (Hh : Subgroup (GA K (n + 1))) (ψh : Hh →* (Cyc A q)ˣ) (ψh' : Hh →* Aˣ) (V' : Subgroup (GA K (n + 1))),
    IsOpen (V' : Set (GA K (n + 1))) ∧ IsCompact (V' : Set (GA K (n + 1))) ∧ (∀ x : Hh, (x : GA K (n + 1)) ∈ V' → ψh x = 1) ∧
    (∀ x, (ψh' x : A) = (Cyc.aug A q).toRingHom (ψh x)) ∧
    (∀ f, f ∈ coef T (cong p K (n + 1)) (X.ind T (H.ext q).π θ) ↔ IsInd ψh f) ∧
    (∀ f, f ∈ coef T (cong p K (n + 1)) (X.ind T H.π χ) ↔ IsInd ψh' f) := by
  have hd := FrameConstruction.hom_down ok df
  obtain ⟨Hh, L, d, cL, cd, spec⟩ := hs
  have nilC : IsNilpotent (p : Cyc A q) := hd.src.nil
  have sθ : IsLocallyConstant (θ ∘ part T) := hd.src.smooth 0
  let μ : (Cyc A q)ˣ →* Aˣ := Units.map ((Cyc.aug A q).toRingHom : Cyc A q →* A)
  have h1 (a : Aˣ) : μ (Units.map (algebraMap A (Cyc A q) : A →* Cyc A q) a) = a := Units.ext ((Cyc.aug A q).commutes _)
  have h2 (y) : μ (eps p X.P (Cyc A q) y) = eps p X.P A y := Units.ext (FrameConstruction.eps_map nilC (Cyc.aug A q).toRingHom X.P y)
  have h3 (y) : μ (θ y) = χ y := Units.ext (by
    change Cyc.aug A q (θ y : Cyc A q) = _
    rw [df.val y, FrameConstruction.aug_single])
  have key (x) : μ (highChr X T L d (extChr q ψ) θ x) = highChr X T L d ψ χ x := by
    simp only [highChr, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, map_mul, map_inv,
      map_pow, h1, h2, h3]
  obtain ⟨V', oV', cV', tV'⟩ := highChr_triv cL cd (extChr q ψ) θ nilC sθ hV (fun h m => by simp [extChr, triv h m])
  exact ⟨Hh, _, _, V', oV', cV', tV', fun x => congrArg Units.val (key x).symm, spec _ _ _ (isIndAt_ext q hi) nilC sθ,
    spec _ _ _ hi ok.nil (ok.smooth 0)⟩

theorem good_high (B : Set Bool) : FrameConstruction.Good X T (H.augmentationCoefficientMap q) ((H.ext q).high θ B) (H.high χ B) := by
  have : Module.Projective (Cyc A q) (H.ext q).W := inferInstanceAs (Module.Projective _ (Cyc A q ⊗[A] H.W))
  obtain ⟨Hh, ψh, ψh', V', oV', cV', tV', e, h𝒮, h𝒮'⟩ := high_data H hi hV triv ok df hs
  exact ⟨(FrameConstruction.hom_down ok df).high B, good_sys_of X (quo_down H) oV' cV' tV' e h𝒮 h𝒮' _⟩

theorem good_edge (b : Bool) : FrameConstruction.Good X T (H.augmentationCoefficientMap q) ((H.ext q).edge θ b) (H.edge χ b) := by
  have : Module.Projective (Cyc A q) (H.ext q).W := inferInstanceAs (Module.Projective _ (Cyc A q ⊗[A] H.W))
  obtain ⟨Hh, ψh, ψh', V', oV', cV', tV', e, h𝒮, h𝒮'⟩ := high_data H hi hV triv ok df hs
  exact ⟨(FrameConstruction.hom_down ok df).edge b, good_rel_of X (quo_down H) oV' cV' tV' e h𝒮 h𝒮' _ _⟩

end

theorem deforms_gen [NeZero q] (H : Hyp n A X T) [Module.Projective A H.W] {Hs : Subgroup (GA K n)} {ψ : Hs →* Aˣ}
    (hi : IsIndAt T H.π Hs ψ) {V : Subgroup (GA K n)} (hV : IsOpen (V : Set (GA K n))) (cV : IsCompact (V : Set (GA K n)))
    (triv : ∀ h : Hs, (h : GA K n) ∈ V → ψ h = 1) (hs : HighSpec X T Hs) : FrameConstruction.Deforms q H := fun _ _ _ ok df =>
  ⟨FrameConstruction.hom_down ok df, good_low H hi hV cV triv ok df, fun B => good_high H hi hV triv ok df hs B,
    fun b => good_edge H hi hV triv ok df hs b⟩

end ArtinAllFieldsProofs.FineGroupModule
