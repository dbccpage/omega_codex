import Gln.ArtinConjecture.GaloisFields.Families.TraceLimitMap.LimitMap
set_option autoImplicit false
open Filter Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8_trace
open ArtinGalois.Fam
open ArtinGalois.Fam.F8_trace (PB IsLimitMapExtension LimAt)
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

section gen
variable {A R G : Type} [CommRing A] [CommRing R] [CommGroup G] [TopologicalSpace G]

theorem evalLevel_sum (f : A →+* R) (χ : G →* Rˣ) (U : OpenSubgroup G) (h : ∀ g ∈ U, χ g = 1)
    [Fintype (G ⧸ U.toSubgroup)] (w : ArtinSoluble.Iwasawa.Level A U) :
    ArtinSoluble.Iwasawa.evalLevel f χ U h w = ∑ q : G ⧸ U.toSubgroup, f (w.coeff q) * (QuotientGroup.lift _ χ
      (fun g hg => (MonoidHom.mem_ker).2 (h g hg)) q : R) := by
  induction w using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    rw [ArtinSoluble.Iwasawa.evalLevel_single, Finset.sum_eq_single (g : G ⧸ U.toSubgroup)]
    · simp [MonoidAlgebra.coeff_single]
    · intro b _ hb
      simp [MonoidAlgebra.coeff_single, Ne.symm hb]
    · simp
  | add x y hx hy =>
    rw [map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]

theorem evalLevel_map {B' : Type} [CommRing B'] (f : A →+* B') (g : B' →+* R) (χ : G →* Rˣ) (U : OpenSubgroup G)
    (h : ∀ x ∈ U, χ x = 1) (w : ArtinSoluble.Iwasawa.Level A U) :
    ArtinSoluble.Iwasawa.evalLevel g χ U h (MonoidAlgebra.mapRingHom _ f w) = ArtinSoluble.Iwasawa.evalLevel (g.comp f) χ U h w := by
  induction w using ArtinSoluble.Iwasawa.Level.induction with
  | single x a => simp [MonoidAlgebra.mapRingHom_single]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

def botOpenSubgroup (hb : IsOpen ((⊥ : Subgroup G) : Set G)) : OpenSubgroup G := ⟨⊥, hb⟩

theorem proj_bot_inj (hb : IsOpen ((⊥ : Subgroup G) : Set G)) (y : ArtinSoluble.Iwasawa A G)
    (hy : ArtinSoluble.Iwasawa.proj (botOpenSubgroup hb) y = 0) : y = 0 := by
  refine ArtinSoluble.Iwasawa.ext fun U => ?_
  have hle : botOpenSubgroup hb ≤ U := fun x hx => by
    have : x = 1 := hx
    rw [this]; exact U.one_mem
  rw [← ArtinSoluble.Iwasawa.transition_proj hle, hy, map_zero, map_zero]

theorem hom_ext_disc (hb : IsOpen ((⊥ : Subgroup G) : Set G)) (ψ1 ψ2 : ArtinSoluble.Iwasawa A G →+* R)
    (ha : ∀ a, ψ1 (algebraMap A _ a) = ψ2 (algebraMap A _ a)) (hg : ∀ g, ψ1 (ArtinSoluble.Iwasawa.of A g) = ψ2 (ArtinSoluble.Iwasawa.of A g)) :
    ψ1 = ψ2 := by
  have key : ∀ w : ArtinSoluble.Iwasawa.Level A (botOpenSubgroup hb), ∃ z, ArtinSoluble.Iwasawa.proj (botOpenSubgroup hb) z = w ∧ ψ1 z = ψ2 z := by
    intro w
    induction w using ArtinSoluble.Iwasawa.Level.induction with
    | single g a =>
      refine ⟨algebraMap A _ a * ArtinSoluble.Iwasawa.of A g, ?_, by rw [map_mul, map_mul, ha, hg]⟩
      rw [map_mul, ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.proj_of, MonoidAlgebra.single_mul_single, mul_one]
      congr 1
      rw [QuotientGroup.mk_one, one_mul]
    | add x y hx hy =>
      obtain ⟨z1, h1, k1⟩ := hx
      obtain ⟨z2, h2, k2⟩ := hy
      exact ⟨z1 + z2, by rw [map_add, h1, h2], by rw [map_add, map_add, k1, k2]⟩
  ext y
  obtain ⟨z, hz, hψ⟩ := key (ArtinSoluble.Iwasawa.proj (botOpenSubgroup hb) y)
  have : z = y := sub_eq_zero.1 (proj_bot_inj hb _ (by rw [map_sub, hz, sub_self]))
  rw [← this, hψ]
end gen

section subs
variable {B : Base} (c : Coef B)
def coeffIntegersIncl : c.O →+* Ql B.p where
  toFun o := o.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def breveIntegersIncl : c.Br →+* ℂ_[B.p] where
  toFun o := o.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def completedUltrapowerIncl : c.WW →+* PadicComplexUltrapower B.p where
  toFun o := o.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
@[simp] theorem coeffIntegersIncl_apply (o : c.O) : coeffIntegersIncl c o = (o : Ql B.p) := rfl
@[simp] theorem bsub_apply_eq_coe (o : c.Br) : breveIntegersIncl c o = (o : ℂ_[B.p]) := rfl
@[simp] theorem wsub_apply_eq_coe (o : c.WW) : completedUltrapowerIncl c o = (o : PadicComplexUltrapower B.p) := rfl
end subs

section spec
variable {B : Base} (D : Datum B) (c : Coef B) {m : ℕ} (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p]))

def weightDiamondCharacter (χ : Arith D) : (WeightGroup D × Dg D) →* (Ql B.p)ˣ :=
  (χ.μ.comp (MonoidHom.fst _ _)) * (χ.δ.comp (MonoidHom.snd _ _))

theorem weightDiamondCharacter_apply (χ : Arith D) (g : WeightGroup D × Dg D) :
    ((weightDiamondCharacter D χ g : (Ql B.p)ˣ) : Ql B.p) = (χ.μ g.1 : Ql B.p) * χ.δ g.2 := rfl

def WeightDiamondPowSubgroup (n : ℕ) : OpenSubgroup (WeightGroup D × Dg D) := ⟨(powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range, isOpen_weightDiamondGroup_powRange e n⟩

theorem range_le {n n0 : ℕ} (h : n0 ≤ n) :
    (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ (WeightDiamondPowSubgroup D e n0).toSubgroup := by
  rintro _ ⟨g, rfl⟩
  refine ⟨g ^ (B.p ^ (n - n0)), ?_⟩
  simp only [powMonoidHom_apply, ← pow_mul, ← pow_add, Nat.sub_add_cancel h]

theorem chi_triv (χ : Arith D) (n : ℕ) (en : Sbr D c n →+* ℂ_[B.p]) (h : IsEvalByCharacter χ n en) :
    ∀ g ∈ WeightDiamondPowSubgroup D e n, weightDiamondCharacter D χ g = 1 := by
  intro g hg
  have h1 : (QuotientGroup.mk g : WeightDiamondModPow D n) = 1 := (QuotientGroup.eq_one_iff g).2 hg
  have h2 := h.2 g
  rw [h1, map_one, map_one] at h2
  apply Units.ext
  apply (algebraMap (Ql B.p) ℂ_[B.p]).injective
  rw [Units.val_one, map_one, h2, weightDiamondCharacter_apply]

include e in
theorem isOpen_bot_weightDiamondModPow (n : ℕ) : IsOpen ((⊥ : Subgroup (WeightDiamondModPow D n)) : Set (WeightDiamondModPow D n)) := by
  have ho := QuotientGroup.isOpenMap_coe (N := (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range) _
    (isOpen_weightDiamondGroup_powRange e n)
  convert ho using 1
  ext z
  constructor
  · intro hz
    have : z = 1 := hz
    exact ⟨1, Subgroup.one_mem _, by rw [this, QuotientGroup.mk_one]⟩
  · rintro ⟨g, hg, rfl⟩
    exact (QuotientGroup.eq_one_iff g).2 hg
def weightDiamondCharacterPadicComplex (χ : Arith D) : (WeightGroup D × Dg D) →* ℂ_[B.p]ˣ :=
  (Units.map (algebraMap (Ql B.p) ℂ_[B.p]).toMonoidHom).comp (weightDiamondCharacter D χ)

theorem padicComplexCharacter_eq_one_on_pow (χ : Arith D) (n0 : ℕ) (hV : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacter D χ g = 1) :
    ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacterPadicComplex D χ g = 1 := fun g hg => by
  simp only [weightDiamondCharacterPadicComplex, MonoidHom.comp_apply, hV g hg, map_one]

theorem ev_eq (χ : Arith D) {n0 n : ℕ} (hn : n0 ≤ n) (en : Sbr D c n →+* ℂ_[B.p]) (h : IsEvalByCharacter χ n en)
    (hV : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacter D χ g = 1) (y : Sbr D c n) :
    en y = ArtinSoluble.Iwasawa.evalLevel (breveIntegersIncl c) (weightDiamondCharacterPadicComplex D χ) (WeightDiamondPowSubgroup D e n0) (padicComplexCharacter_eq_one_on_pow D e χ n0 hV)
      (kap D c n (WeightDiamondPowSubgroup D e n0) y) := by
  have hk := range_le D e hn
  have hψ : en = (ArtinSoluble.Iwasawa.evalLevel (breveIntegersIncl c) (weightDiamondCharacterPadicComplex D χ) (WeightDiamondPowSubgroup D e n0)
      (padicComplexCharacter_eq_one_on_pow D e χ n0 hV)).comp (kap D c n (WeightDiamondPowSubgroup D e n0)) := by
    refine hom_ext_disc (isOpen_bot_weightDiamondModPow D e n) _ _ (fun a => ?_) (fun g => ?_)
    · refine (h.1 a).trans ?_
      rw [RingHom.comp_apply, kap_of D c n (WeightDiamondPowSubgroup D e n0) hk, ArtinSoluble.Iwasawa.proj_algebraMap,
        MonoidAlgebra.mapDomain_single]
      have h1 := ArtinSoluble.Iwasawa.evalLevel_single (breveIntegersIncl c) (weightDiamondCharacterPadicComplex D χ) (WeightDiamondPowSubgroup D e n0)
        (padicComplexCharacter_eq_one_on_pow D e χ n0 hV) 1 a
      refine Eq.trans ?_ h1.symm
      simp
    · induction g using QuotientGroup.induction_on with
      | H g =>
        refine (h.2 g).trans ?_
        have e1 : kap D c n (WeightDiamondPowSubgroup D e n0) (ArtinSoluble.Iwasawa.of c.Br (QuotientGroup.mk g : WeightDiamondModPow D n)) =
            MonoidAlgebra.single ((g : WeightGroup D × Dg D) : (WeightGroup D × Dg D) ⧸ (WeightDiamondPowSubgroup D e n0).toSubgroup) 1 :=
          (kap_of D c n (WeightDiamondPowSubgroup D e n0) hk _).trans (MonoidAlgebra.mapDomain_single)
        have h1 := ArtinSoluble.Iwasawa.evalLevel_single (breveIntegersIncl c) (weightDiamondCharacterPadicComplex D χ) (WeightDiamondPowSubgroup D e n0)
          (padicComplexCharacter_eq_one_on_pow D e χ n0 hV) g 1
        refine Eq.trans ?_ ((congrArg _ e1).trans h1).symm
        simp [weightDiamondCharacterPadicComplex, weightDiamondCharacter_apply]
  exact RingHom.congr_fun hψ y
end spec

section main
variable {B : Base} (D : Datum B) (c : Coef B) {m : ℕ} (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p]))

def weightDiamondCharacterUltrapower (χ : Arith D) : (WeightGroup D × Dg D) →* (PadicComplexUltrapower B.p)ˣ := (Units.map (cstQ B.p).toMonoidHom).comp (weightDiamondCharacter D χ)

def fS (χ : Arith D) (n0 : ℕ) (hV : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacter D χ g = 1) : WeightDiamondIwasawaAlgebra D c →+* Ql B.p :=
  (ArtinSoluble.Iwasawa.evalLevel (coeffIntegersIncl c) (weightDiamondCharacter D χ) (WeightDiamondPowSubgroup D e n0) hV).comp
    (ArtinSoluble.Iwasawa.proj (WeightDiamondPowSubgroup D e n0)).toRingHom

theorem fS_ev (χ : Arith D) (n0 : ℕ) (hV : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacter D χ g = 1) : EvSr χ (fS D c e χ n0 hV) := by
  refine ⟨fun o => ?_, fun g => ?_, fun k => ⟨WeightDiamondPowSubgroup D e n0, fun y hy => ?_⟩⟩
  · have h1 := ArtinSoluble.Iwasawa.evalLevel_single (coeffIntegersIncl c) (weightDiamondCharacter D χ) (WeightDiamondPowSubgroup D e n0) hV 1 o
    refine ((congrArg (ArtinSoluble.Iwasawa.evalLevel (coeffIntegersIncl c) (weightDiamondCharacter D χ) (WeightDiamondPowSubgroup D e n0) hV)
      (ArtinSoluble.Iwasawa.proj_algebraMap (WeightDiamondPowSubgroup D e n0) o)).trans h1).trans ?_
    simp
  · have h1 := ArtinSoluble.Iwasawa.evalLevel_single (coeffIntegersIncl c) (weightDiamondCharacter D χ) (WeightDiamondPowSubgroup D e n0) hV g 1
    refine ((congrArg (ArtinSoluble.Iwasawa.evalLevel (coeffIntegersIncl c) (weightDiamondCharacter D χ) (WeightDiamondPowSubgroup D e n0) hV)
      (ArtinSoluble.Iwasawa.proj_of (WeightDiamondPowSubgroup D e n0) g)).trans h1).trans ?_
    simp [weightDiamondCharacter_apply]
  · have : fS D c e χ n0 hV y = 0 := by
      show ArtinSoluble.Iwasawa.evalLevel _ _ _ hV (ArtinSoluble.Iwasawa.proj (WeightDiamondPowSubgroup D e n0) y) = 0
      rw [hy, map_zero]
    rw [this, norm_zero]
    positivity

def evW (χ : Arith D) (n0 : ℕ) (hU : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacterUltrapower D χ g = 1) : SrW D c →+* PadicComplexUltrapower B.p :=
  (ArtinSoluble.Iwasawa.evalLevel (completedUltrapowerIncl c) (weightDiamondCharacterUltrapower D χ) (WeightDiamondPowSubgroup D e n0) hU).comp
    (ArtinSoluble.Iwasawa.proj (WeightDiamondPowSubgroup D e n0)).toRingHom

theorem ultrapowerEvaluation_algebraMap (χ : Arith D) (n0 : ℕ) (hV : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacter D χ g = 1)
    (hU : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacterUltrapower D χ g = 1) (r : WeightDiamondIwasawaAlgebra D c) :
    evW D c e χ n0 hU (algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c) r) = cstQ B.p (fS D c e χ n0 hV r) := by
  have key : ∀ w : ArtinSoluble.Iwasawa.Level c.O (WeightDiamondPowSubgroup D e n0),
      ArtinSoluble.Iwasawa.evalLevel (completedUltrapowerIncl c) (weightDiamondCharacterUltrapower D χ) (WeightDiamondPowSubgroup D e n0) hU (MonoidAlgebra.mapRingHom _ (oW c) w) =
        cstQ B.p (ArtinSoluble.Iwasawa.evalLevel (coeffIntegersIncl c) (weightDiamondCharacter D χ) (WeightDiamondPowSubgroup D e n0) hV w) := by
    intro w
    induction w using ArtinSoluble.Iwasawa.Level.induction with
    | single g a =>
      rw [MonoidAlgebra.mapRingHom_single, ArtinSoluble.Iwasawa.evalLevel_single, ArtinSoluble.Iwasawa.evalLevel_single, map_mul]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  exact key (ArtinSoluble.Iwasawa.proj (WeightDiamondPowSubgroup D e n0) r)

theorem lift_ultrapowerCharacter_eq_algebraMap (χ : Arith D) (n0 : ℕ) (hU : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacterUltrapower D χ g = 1)
    (hC : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacterPadicComplex D χ g = 1) (q : (WeightGroup D × Dg D) ⧸ (WeightDiamondPowSubgroup D e n0).toSubgroup) :
    ((QuotientGroup.lift _ (weightDiamondCharacterUltrapower D χ) (fun g hg => (MonoidHom.mem_ker).2 (hU g hg)) q : (PadicComplexUltrapower B.p)ˣ) : PadicComplexUltrapower B.p) =
      algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p)
        ((QuotientGroup.lift _ (weightDiamondCharacterPadicComplex D χ) (fun g hg => (MonoidHom.mem_ker).2 (hC g hg)) q : ℂ_[B.p]ˣ) : ℂ_[B.p]) := by
  induction q using QuotientGroup.induction_on with
  | H g => rfl

theorem lam_at [CanP] (hS : WeightRingProperties) (h0 : UltrapowerFamilyRingProperties) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    LimAt 𝓕 (Lam D c e) := by
  intro χ x X en hCl hExt hEv s
  obtain ⟨n0, hn0⟩ := hEv.exists
  have hV : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacter D χ g = 1 := chi_triv D c e χ n0 (en n0) hn0
  have hU : ∀ g ∈ WeightDiamondPowSubgroup D e n0, weightDiamondCharacterUltrapower D χ g = 1 := fun g hg => by simp [weightDiamondCharacterUltrapower, hV g hg]
  have hC := padicComplexCharacter_eq_one_on_pow D e χ n0 hV
  have hx : x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = fS D c e χ n0 hV :=
    ((hS B D c).2.2.1 χ).1.unique hCl.2.2 (fS_ev D c e χ n0 hV)
  have hcomp : ∀ r, evW D c e χ n0 hU (algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c) r) =
      cstQ B.p (x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT r)) :=
    fun r => (ultrapowerEvaluation_algebraMap D c e χ n0 hV hU r).trans (by rw [← hx]; rfl)
  let _ : Algebra (WeightDiamondIwasawaAlgebra D c) (PadicComplexUltrapower B.p) := ((evW D c e χ n0 hU).comp (algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c))).toAlgebra
  let f : 𝓕.TT →ₐ[WeightDiamondIwasawaAlgebra D c] PadicComplexUltrapower B.p := { (cstQ B.p).comp x with commutes' := fun r => (hcomp r).symm }
  let g : SrW D c →ₐ[WeightDiamondIwasawaAlgebra D c] PadicComplexUltrapower B.p := { evW D c e χ n0 hU with commutes' := fun r => rfl }
  let X' : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p := (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).toRingHom
  have hX' : ∀ a b, X' (a ⊗ₜ b) = cstQ B.p (x a) * evW D c e χ n0 hU b := fun a b =>
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hExt' : 𝓕.Ext x X' := by
    refine ⟨fun t => ?_, fun w => ?_⟩
    · refine (hX' t 1).trans ?_
      rw [map_one, mul_one]
    · refine (hX' 1 _).trans ?_
      rw [map_one, map_one, one_mul]
      have h1 := ArtinSoluble.Iwasawa.evalLevel_single (completedUltrapowerIncl c) (weightDiamondCharacterUltrapower D χ) (WeightDiamondPowSubgroup D e n0) hU 1 w
      refine ((congrArg (ArtinSoluble.Iwasawa.evalLevel (completedUltrapowerIncl c) (weightDiamondCharacterUltrapower D χ) (WeightDiamondPowSubgroup D e n0) hU)
        (ArtinSoluble.Iwasawa.proj_algebraMap (WeightDiamondPowSubgroup D e n0) w)).trans h1).trans ?_
      simp only [map_one, Units.val_one, mul_one]
      rfl
  have hXX : X = X' := ((h0 B D c 𝔊 φ0 𝓕).2.2.2.2.1 χ x hCl).unique hExt hExt'
  rw [hXX]
  have hval : X' (𝓕.sW (Lam D c e s)) = ArtinSoluble.Iwasawa.evalLevel (completedUltrapowerIncl c) (weightDiamondCharacterUltrapower D χ) (WeightDiamondPowSubgroup D e n0) hU
      (@limQ B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _ _ (weightDiamondQuotientFintype D e (WeightDiamondPowSubgroup D e n0)) fun n => kap D c n (WeightDiamondPowSubgroup D e n0) (s n)) := by
    refine (hX' 1 _).trans ?_
    refine ((congrArg (· * evW D c e χ n0 hU (Lam D c e s)) (by rw [map_one, map_one] :
      cstQ B.p (x 1) = 1)).trans (one_mul _)).trans ?_
    exact congrArg (ArtinSoluble.Iwasawa.evalLevel (completedUltrapowerIncl c) (weightDiamondCharacterUltrapower D χ) (WeightDiamondPowSubgroup D e n0) hU)
      ((proj_Lam D c e _ s).trans (FV_eq_limQ_kap D c e _ s))
  letI := weightDiamondQuotientFintype D e (WeightDiamondPowSubgroup D e n0)
  have hs := @evalLevel_sum _ _ _ _ _ _ _ (completedUltrapowerIncl c) (weightDiamondCharacterUltrapower D χ) (WeightDiamondPowSubgroup D e n0) hU (weightDiamondQuotientFintype D e (WeightDiamondPowSubgroup D e n0))
    (@limQ B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _ _ (weightDiamondQuotientFintype D e (WeightDiamondPowSubgroup D e n0)) fun n => kap D c n (WeightDiamondPowSubgroup D e n0) (s n))
  have hlim0 : ArtinSoluble.Ultra.HasLim (fun n => ∑ q : (WeightGroup D × Dg D) ⧸ (WeightDiamondPowSubgroup D e n0).toSubgroup,
      (breveIntegersIncl c) ((kap D c n (WeightDiamondPowSubgroup D e n0) (s n)).coeff q) *
        ((QuotientGroup.lift _ (weightDiamondCharacterPadicComplex D χ) (fun g hg => (MonoidHom.mem_ker).2 (hC g hg)) q : ℂ_[B.p]ˣ) : ℂ_[B.p]))
      (∑ q : (WeightGroup D × Dg D) ⧸ (WeightDiamondPowSubgroup D e n0).toSubgroup,
        (completedUltrapowerIncl c) ((@limQ B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _ _ (weightDiamondQuotientFintype D e (WeightDiamondPowSubgroup D e n0))
          fun n => kap D c n (WeightDiamondPowSubgroup D e n0) (s n)).coeff q) *
        ((QuotientGroup.lift _ (weightDiamondCharacterUltrapower D χ) (fun g hg => (MonoidHom.mem_ker).2 (hU g hg)) q : (PadicComplexUltrapower B.p)ˣ) : PadicComplexUltrapower B.p)) := by
    refine ArtinSoluble.Ultra.HasLim.sum _ fun q _ => ArtinSoluble.Ultra.HasLim.mul ?_ ?_
    · exact (congrArg (ArtinSoluble.Ultra.HasLim _) (congrArg (completedUltrapowerIncl c)
        (@coeff_groupRingUltralimit B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _ _ (weightDiamondQuotientFintype D e (WeightDiamondPowSubgroup D e n0)) _ q))).mpr
        (hasLim_ultralimitRingHom _ _ _)
    · exact (congrArg (ArtinSoluble.Ultra.HasLim _) (lift_ultrapowerCharacter_eq_algebraMap D e χ n0 hU hC q)).mpr (ArtinSoluble.Ultra.HasLim.const _)
  have hlim := (congrArg (ArtinSoluble.Ultra.HasLim _) (hval.trans hs)).mpr hlim0
  refine hlim.congr ?_
  filter_upwards [hEv, ev_ge n0] with n hn hn'
  exact ((ev_eq D c e χ hn' (en n) hn hV (s n)).trans
    (@evalLevel_sum _ _ _ _ _ _ _ (breveIntegersIncl c) (weightDiamondCharacterPadicComplex D χ) (WeightDiamondPowSubgroup D e n0) hC (weightDiamondQuotientFintype D e (WeightDiamondPowSubgroup D e n0)) _)).symm

end main

end ArtinGaloisProofs.F8_trace
