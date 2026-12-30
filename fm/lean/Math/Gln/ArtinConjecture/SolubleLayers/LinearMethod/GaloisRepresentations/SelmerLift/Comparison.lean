import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.ProductModules
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.Sections
noncomputable section
namespace ArtinSoluble.L.Rep.SelmerComparison
open ArtinSoluble.R R.Setting R.Bounds LinearMap TensorProduct Function
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {A ℭ C : Type} [CommRing A] [CommRing ℭ] [CommRing C] [Algebra ℭ C]

theorem exists_extend (B : Type) [CommRing B] [Algebra ℭ B] [Algebra B C] [IsScalarTower ℭ B C] [Module.Free ℭ B] [Module.Finite ℭ B]
    {I : ℕ → Ideal ℭ} (q : (ℕ → ℭ) →ₐ[ℭ] C) (hq : ∀ a, (∀ n, a n ∈ I n) → q a = 0) :
    ∃ f : (ℕ → B) →ₐ[B] C, ∀ a, (∀ n, a n ∈ (I n).map (algebraMap ℭ B)) → f a = 0 := by
  let b := Module.Free.chooseBasis ℭ B
  let c i : (ℕ → B) →ₗ[ℕ → ℭ] ℕ → ℭ := ⟨⟨fun a n => b.repr (a n) i, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  obtain ⟨f, hf⟩ : ∃ f : (ℕ → B) →+ C, ∀ a, f a = ∑ i, q (c i a) * algebraMap B C (b i) :=
    ⟨.mk' (fun a => ∑ i, q (c i a) * algebraMap B C (b i)) (by simp [add_mul, Finset.sum_add_distrib]), fun _ => rfl⟩
  have sm (r : ℕ → ℭ) a : f (r • a) = q r * f a := by simp [hf, Finset.mul_sum, mul_assoc]
  have const x : f (algebraMap B _ x) = algebraMap B C x := by
    conv_rhs => rw [← b.sum_repr x, map_sum]
    exact (hf _).trans (Finset.sum_congr rfl fun i _ => by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← q.commutes]; rfl)
  have ex a : ∑ i, c i a • algebraMap B (ℕ → B) (b i) = a := funext fun n => by simp [c]
  refine ⟨{ f with map_one' := by simpa using const 1, commutes' := const, map_mul' x y := (?_ : f (x * y) = f x * f y) },
    fun a ha => (hf a).trans (Finset.sum_eq_zero fun i _ => ?_)⟩
  · rw [← ex x, ← ex y]
    simp only [map_sum, Finset.sum_mul_sum, smul_mul_smul_comm, sm]
    simp only [← (algebraMap B (ℕ → B)).map_mul, const]
    simp only [map_mul, mul_mul_mul_comm]
  · rw [hq _ fun n => ?_, zero_mul]
    simpa [c] using Submodule.smul_top_le_comap_smul_top (I n) (b.coord i) (x := a n) (by simpa using ha n)

variable [CA.IsCNL A] [Algebra A ℭ] [Algebra A C] [IsScalarTower A ℭ C] {n : ℕ} {X Y : Cplx ℭ D.GK (D.Adm n)} {loc : X.Hom Y}
  {𝔫 : Ideal ℭ} {V : MatRep D.GK (ZMod p) A} (I : Input loc 𝔫 (V.base ℭ)) {η : D.GK →* Cˣ} {L : D.Adm n}
  (hη : ∀ g ∈ L.L.sub, η g = 1) {S : Set (Place p)} (hS : D.IsModulus S) (hV : V.IsRep A S) (hL : UnramOutside D.K L.L.U S)
  (q : (ℕ → ℭ) →ₐ[ℭ] C) (hq : ∀ a, (∀ n, a n ∈ 𝔫 ^ n) → q a = 0)

variable (ℭ) in
include hη in
theorem exists_groupRing : ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℭ B) (_ : Module.Free ℭ B) (_ : Module.Finite ℭ B)
    (j : B →ₐ[ℭ] C) (χ : D.GK →* Bˣ), (∀ g ∈ L.L.sub, χ g = 1) ∧ ∀ g, j (χ g) = η g := by
  have : Finite (D.GK ⧸ L.L.sub) := inferInstanceAs (Finite L.L.Gal)
  exact ⟨MonoidAlgebra ℭ (Abelianization (D.GK ⧸ L.L.sub)), inferInstance, inferInstance, inferInstance, inferInstance,
    MonoidAlgebra.lift _ _ _ ((Units.coeHom C).comp (Abelianization.lift (QuotientGroup.lift L.L.sub η hη))),
    ((MonoidAlgebra.of ℭ _).comp Abelianization.of).toHomUnits.comp (QuotientGroup.mk' _),
    fun g hg => by simp [(QuotientGroup.eq_one_iff g).2 hg], fun g => by simp; rfl⟩

include I hη hS hV hL hq

theorem Input.exists_cocycle {T : Type} [AddCommGroup T] [Module C T] [Module ℭ T] [Module A T] [IsScalarTower ℭ C T]
    [IsScalarTower A C T] (inj : Injective ((X.d0.app L).rTensor T)) {x : X.C1.obj L ⊗[ℭ] T} (hx : (X.d1.app L).rTensor T x = 0)
    (inv : ∀ g, IsCob X L (twistedTensorAction η X.C1 g x - x)) : ∃ h ∈ ((V.base C).twist η).Z1 A S T,
    ∀ (E : Type) [AddCommGroup E] [Module C E] [Module ℭ E] [IsScalarTower ℭ C E] (φ : T →ₗ[C] E),
      ((fun g i => φ (h g i)) ∈ range (cobd (((V.base C).twist η).tensor E)) →
        ∃ (N : _) (k : L ≤ N), IsCob X N ((X.C1.res k).rTensor E (co φ x))) ∧
      (Injective ((Y.d0.app L).rTensor E) → IsCob Y L ((loc.f1.app L).rTensor E (co φ x)) →
        (fun g i => φ (h g i)) ∈ trivialOn (((V.base C).twist η).tensor E) (pPlaces p)) := by
  obtain ⟨B, _, _, _, _, j, χ, hχ, hj⟩ := exists_groupRing ℭ hη
  let := j.toRingHom.toAlgebra
  have : IsScalarTower ℭ B C := .of_algHom j
  let := ((algebraMap ℭ B).comp (algebraMap A ℭ)).toAlgebra
  have : IsScalarTower A ℭ B := .of_algebraMap_eq' rfl
  have : IsScalarTower A B C := .to₁₃₄ A ℭ B C
  let := Module.compHom T (algebraMap B C)
  have : IsScalarTower B C T := .of_algebraMap_smul fun _ _ => rfl
  have := IsScalarTower.to₁₂₄ ℭ B C T
  have := IsScalarTower.to₁₂₄ A B C T
  have hW : (((V.base ℭ).base B).twist χ).IsRep A S := ((hV.base ℭ).base B).twist
    (.of_isLocallyConstant ((IsLocallyConstant.iff_exists_open _).2 fun g =>
      ⟨{g' | g⁻¹ * g' ∈ L.L.sub}, L.L.U.isOpen.preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id)),
        by simp, fun g' hg => by rw [← mul_inv_cancel_left g g', map_mul, hχ _ hg, mul_one]⟩))
    fun g ⟨w, hw, hg⟩ => hχ g (hL w hw ⟨hg, g.2⟩)
  have same {E : Type} [AddCommGroup E] [Module C E] [Module B E] [IsScalarTower B C E] (g v) :
      (((V.base ℭ).base B).twist χ).tensor E g v = ((V.base C).twist η).tensor E g v := by
    rw [MatRep.tensor_apply, MatRep.tensor_apply, ← matVec_map_algebraMap (R' := C)]
    congr 1; ext
    simp [MatRep.base, ← IsScalarTower.algebraMap_apply, show algebraMap B C (χ g) = η g from hj g]
  obtain ⟨_, _, _, _, _, P, -⟩ := MatRep.IsRep.exists_presents_Z1 (K := D.K) hW (D.E.complex.mono D.K_le_E) ⟨hS.toIsPrimeSet, hS.pPlaces_subset⟩
  obtain ⟨f, hf⟩ := exists_extend B q hq
  obtain ⟨t, x, y, h, l, rfl⟩ := exists_linked (I := I) hχ P hf (Set.union_subset hS.pPlaces_subset hS.R_subset) hL inj hx fun g => by
    rw [twistedTensorAction, show sc ℭ T χ g = sc ℭ T η g from LinearMap.ext fun e => congrArg (· • e) (hj g)]; exact inv g
  have m := pres_map P l.mem t.π
  refine ⟨fun g i => t.π (h g i), ⟨fun g k => (m.mul g k).trans (congrArg _ (same _ _)), m.cont, m.unr⟩, fun E _ _ _ _ φ => ?_⟩
  let := Module.compHom E (algebraMap B C)
  have : IsScalarTower B C E := .of_algebraMap_smul fun _ _ => rfl
  have := IsScalarTower.to₁₂₄ ℭ B C E
  have l' : Linked (f := f) (A := A) χ I S ⟨t.M, t.kills, φ.restrictScalars B ∘ₗ t.π, fun a m => by simp [t.smul]⟩ x y h :=
    ⟨l.tw, l.zero, l.mem, l.edge⟩
  rw [show co φ (co t.π x) = _ from co_co (φ.restrictScalars B) t.π x]
  exact ⟨fun ⟨v, hv⟩ => l'.isCob hχ P hf hW ⟨v, Eq.trans (funext fun g => by rw [cobd_apply, cobd_apply, same]) hv⟩,
    fun i c v hv => (l'.trivialOn hχ P hf i c v hv).imp fun w k g hg => (k g hg).trans (by rw [same])⟩

theorem Input.realises {Z : Slice D} [Z.Principal] (W : SelmerModules Z) [Algebra (Iwasawa Z.Λ D.Γ) ℭ] [Algebra (Iwasawa Z.Λ D.Γ) C]
    [IsScalarTower (Iwasawa Z.Λ D.Γ) ℭ C] {y : D.Pt Z.toSliceRing} {Q m} (adm : L.L.Admissible Z.n) (hQ : L.L.Sufficient y Q)
    (st : Stalk loc L (W.W true) (W.W false) L.L.sub Q (denoms y)) (hm : algebraMap _ C ((Z.reduction D.Γ).u ^ m) = 0)
    (hu : ∀ t, (Z.reduction D.Γ).π t ∉ y.asIdeal → IsUnit (algebraMap _ C t)) :
    Rep.Realises A ((V.base C).twist η) S (W.rels true L.L Q m η) (W.rels false L.L Q m η) := by
  have lives (E : Type) [AddCommGroup E] [Module C E] [Module (Iwasawa Z.Λ D.Γ) E] [IsScalarTower (Iwasawa Z.Λ D.Γ) C E] :
      Bundle.Lives (algebraMap Z.Λ (Iwasawa Z.Λ D.Γ) Z.u) m (denoms y) E :=
    ⟨fun x => (algebraMap_smul C _ x).symm.trans ((congrArg (· • x) hm).trans (zero_smul _ _)),
      fun t ht => by simpa only [algebraMap_smul] using (hu t ht).smul_bijective (β := E)⟩
  have mem := W.mem_eqSec true adm hQ (lives _) hη (φ := (W.rels true L.L Q m η).mkQ) (Submodule.ker_mkQ _).ge
  generalize W.rels true L.L Q m η = N at mem ⊢
  obtain ⟨inj, -, ex⟩ := st ((Q → C) ⧸ N) m (lives _)
  obtain ⟨x, hx, inv, k⟩ := ex _ mem fun _ _ => rfl
  obtain ⟨h, hh, H⟩ := I.exists_cocycle hη hS hV hL q hq inj hx fun g => inv g _ (by
    ext (i | i) a <;> simp [Bundle.push, Bundle.act, eqSec, sc, smul_smul, mul_right_comm _ _ (η g : C)])
  refine ⟨h, hh, fun E _ _ φ => ?_⟩
  let := Module.compHom E (algebraMap ℭ C)
  have : IsScalarTower ℭ C E := .of_algebraMap_smul fun _ _ => rfl
  let := Module.compHom E (algebraMap (Iwasawa Z.Λ D.Γ) C)
  have : IsScalarTower (Iwasawa Z.Λ D.Γ) C E := .of_algebraMap_smul fun _ _ => rfl
  have := IsScalarTower.to₁₂₄ (Iwasawa Z.Λ D.Γ) ℭ C E
  have k := k E (lives E) (φ.restrictScalars ℭ)
  rw [show Bundle.push (φ.restrictScalars ℭ) (eqSec η N.mkQ) = eqSec η (φ ∘ₗ N.mkQ) by
    ext (i | i) a <;> simp [Bundle.push, eqSec]] at k
  simp only [← rTensor_comp_lTensor] at k
  refine ⟨fun c => ?_, fun c => (H E φ).2 (st E m (lives E)).2.1 (k.2 (W.mem_eqSec false adm hQ (lives E) hη c))⟩
  obtain ⟨L', l, c⟩ := (H E φ).1 c
  ext i
  simpa [eqSec, funext (Pi.single_apply i (1 : C))] using congrFun₂ (k.1 L' l c) (.inr i) 1

end ArtinSoluble.L.Rep.SelmerComparison
