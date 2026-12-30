import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.CyclotomicCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
noncomputable section
namespace ModularityOverCMFields
def ResOf : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l)
  (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → PolarisedDeformation.Lrg C l F → Tg₀ F U R → Over E (Gal F) (red R) → LocalGlobalTorsion.Res F E (red R)
end ModularityOverCMFields
end
end
section
open scoped NumberField Classical Topology Pointwise
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualCharacterComparison
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]
def padicIdeleCharacter (j : Qb →+* Ql l) (μ : IdeleGroup₄ k →* Qbˣ) : IdeleGroup₄ k →* (Ql l)ˣ := (Units.map j.toMonoidHom).comp μ
def nuPhi (j : Qb →+* Ql l) (Φ : Finset (k →+* Qb)) (μ : IdeleGroup₄ k →* Qbˣ) : IdeleGroup₄ k →* (Ql l)ˣ :=
  (∏ τ ∈ Φ, lAt (j.comp τ)) * padicIdeleCharacter j μ
variable {j : Qb →+* Ql l} {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}
lemma nuPhi_val (a : IdeleGroup₄ k) : (nuPhi j Φ μ a : Ql l) = (∏ τ ∈ Φ, (lAt (j.comp τ) a : Ql l)) * j (μ a) := by
  simp [nuPhi, padicIdeleCharacter, MonoidHom.finsetProd_apply, Units.coe_prod]
lemma nuPhi_principal_eq_one (hp : ∀ x : kˣ, (μ (principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) (x : kˣ) : nuPhi j Φ μ (principalIdele₄ k x) = 1 := by
  ext
  rw [nuPhi_val, hp, map_prod, Units.val_one]
  simp only [lAt_principal, RingHom.comp_apply, map_inv₀]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun τ _ => mul_inv_cancel₀ ((map_ne_zero _).2 ((map_ne_zero _).2 x.ne_zero))
lemma norm_tau {v : HeightOneSpectrum (𝓞 k)} {σ : k →+* Ql l} {τ : FinitePlaceCompletion v →+* Ql l} (h : ExtendsEmbeddingToCompletion σ τ) {x : FinitePlaceCompletion v}
    (hx : Valued.v x ≤ 1) : ‖τ x‖ ≤ 1 :=
  int_dense (p := {y | ‖τ y‖ ≤ 1}) (isClosed_le (continuous_norm.comp h.1) continuous_const)
    (fun a => by
      show ‖τ (algebraMap k (FinitePlaceCompletion v) (a : k))‖ ≤ 1
      rw [← RingHom.comp_apply, h.2]; exact norm_int σ a) hx
lemma norm_unit {v : HeightOneSpectrum (𝓞 k)} {σ : k →+* Ql l} {τ : FinitePlaceCompletion v →+* Ql l} (h : ExtendsEmbeddingToCompletion σ τ) {x : (FinitePlaceCompletion v)ˣ}
    (hx : Valued.v (x : FinitePlaceCompletion v) = 1) : ‖τ x‖ = 1 := by
  have e1 := norm_tau h hx.le
  have e2 := norm_tau h (x := ((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v)) (by rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one])
  have e3 : ‖τ x‖ * ‖τ ((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (τ x), norm_nonneg (τ ((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v))]
lemma lAt_norm (σ : k →+* Ql l) {a : IdeleGroup₄ k} (ha : a ∈ IdelesUnitOutside₂ ∅) : ‖(lAt σ a : Ql l)‖ = 1 := by
  obtain ⟨v, τ, h⟩ := exists_ellAdicCharacterLocal σ
  rw [h.lAt]
  exact norm_unit h (mem_idelesUnitOutside₂.1 ha v (by simp))
lemma nuPhi_norm (hC : ModularityOverCMFields.M.ClFin) {U₀ : Subgroup (IdeleGroup₄ k)} (hU₀ : IsOpen (U₀ : Set (IdeleGroup₄ k))) (h₀ : ∀ u ∈ U₀, μ u = 1)
    (hp : ∀ x : kˣ, (μ (principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) (a : IdeleGroup₄ k) : ‖(nuPhi j Φ μ a : Ql l)‖ = 1 := by
  have hO : IsOpen ((U₀ ⊓ IdelesUnitOutside₂ ∅ : Subgroup (IdeleGroup₄ k)) : Set (IdeleGroup₄ k)) := hU₀.inter (isOpen_idelesUnitOutside ∅)
  have hf := hC k _ hO
  set H := (U₀ ⊓ IdelesUnitOutside₂ ∅) ⊔ (principalIdele₄ k).range
  have hm : a ^ Nat.card (IdeleGroup₄ k ⧸ H) ∈ H := by
    have := pow_card_eq_one' (G := IdeleGroup₄ k ⧸ H) (x := (a : IdeleGroup₄ k ⧸ H))
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
  obtain ⟨y, hy, z, ⟨x, rfl⟩, e⟩ := Subgroup.mem_sup.1 hm
  have n1 : ‖(nuPhi j Φ μ y : Ql l)‖ = 1 := by
    rw [nuPhi_val, norm_mul, _root_.norm_prod, h₀ y hy.1]; simp [lAt_norm _ hy.2]
  have n2 : ‖(nuPhi j Φ μ a : Ql l)‖ ^ Nat.card (IdeleGroup₄ k ⧸ H) = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← e, map_mul, nuPhi_principal_eq_one hp, mul_one, n1]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').1 n2
def toIntegralUnits {M : Type} [Group M] (f : M →* (Ql l)ˣ) (h : ∀ a, ‖(f a : Ql l)‖ = 1) : M →* (Ol l)ˣ where
  toFun a := ⟨⟨f a, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h a).le⟩, ⟨(f a⁻¹ : Ql l), mem_padicClosureIntegers_iff_norm_le_one₂.2 (h _).le⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  map_one' := Units.ext (Subtype.ext (by simp))
  map_mul' a b := Units.ext (Subtype.ext (by simp))
lemma coe_toOU_apply {M : Type} [Group M] (f : M →* (Ql l)ˣ) (h) (a : M) : ((toIntegralUnits f h a : Ol l) : Ql l) = f a := rfl
def residueCharacter {M : Type} [Group M] (f : M →* (Ql l)ˣ) (h : ∀ a, ‖(f a : Ql l)‖ = 1) : M →* (kl l)ˣ :=
  (Units.map (IsLocalRing.residue (Ol l)).toMonoidHom).comp (toIntegralUnits f h)
lemma residueCharacter_val {M : Type} [Group M] (f : M →* (Ql l)ˣ) (h) (a : M) :
    (residueCharacter f h a : kl l) = IsLocalRing.residue (Ol l) (toIntegralUnits f h a : Ol l) := rfl
end ModularityOverCMFields.ResidualCharacterComparison
end
end
section
open scoped NumberField Classical Topology Pointwise
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualCharacterComparison
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

def residueFieldCharacter (χ : G → (ZMod l)ˣ) (h : IsHom (Gal k) χ) : Gal k →* (kl l)ˣ where
  toFun g := Units.map (ZMod.castHom (dvd_refl l) (kl l)).toMonoidHom (χ g)
  map_one' := by
    have e := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    have : χ 1 = 1 := by simpa using e
    simp [this]
  map_mul' a b := by simp [h a a.2 b b.2]
lemma residueFieldCharacter_val {χ : G → (ZMod l)ˣ} (h : IsHom (Gal k) χ) (g : Gal k) :
    (residueFieldCharacter χ h g : kl l) = ModularityOverCMFields.zk l (χ g : ZMod l) := by
  simp [residueFieldCharacter, ModularityOverCMFields.zk, ZMod.natCast_val]
lemma continuous_residueFieldCharacter {χ : G → (ZMod l)ˣ} (h : IsHom (Gal k) χ) (hz : IsOpenKernelHom (Gal k) χ) :
    @Continuous _ _ _ ⊥ (residueFieldCharacter χ h) := by
  let _ : TopologicalSpace (kl l)ˣ := ⊥
  have : DiscreteTopology (kl l)ˣ := ⟨rfl⟩
  obtain ⟨-, N, hN, h1⟩ := hz
  have := hN
  have h2 : IsOpen ((residueFieldCharacter χ h).ker : Set (Gal k)) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf (Gal k))
    (fun g hg => by
      show residueFieldCharacter χ h g = 1
      ext; simp [residueFieldCharacter, h1 g ⟨g.2, hg⟩]) ((isOpen_Gal N).preimage continuous_subtype_val)
  exact continuous_of_continuousAt_one _ (by
    rw [ContinuousAt, map_one, nhds_discrete (kl l)ˣ, tendsto_pure]
    exact h2.mem_nhds (one_mem _))

lemma zmodToResidueField_eq_castHom (a : ZMod l) : ModularityOverCMFields.zk l a = ZMod.castHom (dvd_refl l) (kl l) a := by
  simp [ModularityOverCMFields.zk, ZMod.natCast_val]
section
variable {χ : G → (ZMod l)ˣ} (h : IsHom (Gal k) χ) (hz : IsOpenKernelHom (Gal k) χ)
include hz
lemma hecke_residueFieldCharacter_principal (u : kˣ) : hecke k (residueFieldCharacter χ h) (principalIdele₄ k u) = 1 := by
  let _ : TopologicalSpace (kl l)ˣ := ⊥
  have : DiscreteTopology (kl l)ˣ := ⟨rfl⟩
  exact ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k _ (residueFieldCharacter χ h) (continuous_residueFieldCharacter h hz)).2.1 u
lemma continuous_hecke_residueFieldCharacter : @Continuous _ _ _ ⊥ (hecke k (residueFieldCharacter χ h)) := by
  let _ : TopologicalSpace (kl l)ˣ := ⊥
  have : DiscreteTopology (kl l)ˣ := ⟨rfl⟩
  exact ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k _ (residueFieldCharacter χ h) (continuous_residueFieldCharacter h hz)).1
lemma exists_mem_inertia_hecke_chiK_eq {P : Ideal Zb} {v : HeightOneSpectrum (𝓞 k)} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (b : (v.adicCompletion k)ˣ) (hb : Valued.v (b : v.adicCompletion k) = 1) :
    ∃ w : WW k P, (w : G) ∈ LocalInertiaGroup k P ∧ weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w = b ∧
      hecke k (residueFieldCharacter χ h) (atF v b) = residueFieldCharacter χ h ⟨w, (weilGroup_le_loc w.2).2⟩ := by
  let _ : TopologicalSpace (kl l)ˣ := ⊥
  have : DiscreteTopology (kl l)ˣ := ⟨rfl⟩
  obtain ⟨w, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ b
  have hd := (reciprocity_and_hecke_of_classFieldTheory ClassFieldsTheory.classFieldTheory_of_reciprocity).1.val ⟨k, inferInstance, v, P, hP, ho⟩ w
  rw [hb, ← WithZero.exp_zero] at hd
  have h0 : deg k P w = 0 := (WithZero.exp_inj.1 hd).symm
  exact ⟨w, (weil.ker _ w w.2).1.1 h0, rfl,
    hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity (continuous_residueFieldCharacter h hz) v P hP ho w _ _ rfl (localIdele_spec _ _)⟩
lemma hecke_residueFieldCharacter_local_unit {P : Ideal Zb} {v : HeightOneSpectrum (𝓞 k)} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (hI : ∀ g ∈ Ine P ⊓ Gal k, χ g = 1) (b : (v.adicCompletion k)ˣ) (hb : Valued.v (b : v.adicCompletion k) = 1) :
    hecke k (residueFieldCharacter χ h) (atF v b) = 1 := by
  obtain ⟨w, hw, -, e⟩ := exists_mem_inertia_hecke_chiK_eq h hz hP ho b hb
  rw [e]; ext; rw [residueFieldCharacter_val, hI _ hw]; simp [ModularityOverCMFields.zk]
lemma hecke_residueFieldCharacter_uniformizer {P : Ideal Zb} {v : HeightOneSpectrum (𝓞 k)} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (hI : ∀ g ∈ Ine P ⊓ Gal k, χ g = 1) {φ : G} (hφ : IsFrob k P φ) (b : (v.adicCompletion k)ˣ)
    (hb : Valued.v (b : v.adicCompletion k) = WithZero.exp (-1 : ℤ)) :
    ModularityOverCMFields.zk l (χ φ : ZMod l) * (hecke k (residueFieldCharacter χ h) (atF v b) : kl l) = 1 := by
  let _ : TopologicalSpace (kl l)ˣ := ⊥
  have : DiscreteTopology (kl l)ˣ := ⟨rfl⟩
  let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, ho⟩
  obtain ⟨w, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x b
  have hd := (reciprocity_and_hecke_of_classFieldTheory ClassFieldsTheory.classFieldTheory_of_reciprocity).1.val x w
  rw [hb] at hd
  have h1 : deg k P w = -1 := (WithZero.exp_inj.1 hd).symm
  have hφW : φ ∈ x.W := Subgroup.subset_closure hφ
  have h2 : deg k P φ = 1 := (weil.ker x φ hφW).2.2 hφ
  have hm : (w : G) * φ ∈ LocalInertiaGroup k P := (weil.ker x _ (mul_mem w.2 hφW)).1.1 (by
    rw [weil.mul x _ w.2 _ hφW]; simp only [x] at h1 h2 ⊢; omega)
  have e1 := h _ (weilGroup_le_loc w.2).2 _ hφ.1
  rw [hI _ hm] at e1
  rw [hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity (continuous_residueFieldCharacter h hz) v P hP ho w ⟨w, (weilGroup_le_loc w.2).2⟩ _ rfl (localIdele_spec _ _), residueFieldCharacter_val,
    zmodToResidueField_eq_castHom, zmodToResidueField_eq_castHom, ← map_mul, ← Units.val_mul, mul_comm, show χ ((⟨w, (weilGroup_le_loc w.2).2⟩ : Gal k) : G) = χ w from rfl, ← e1]
  simp
end
end ModularityOverCMFields.ResidualCharacterComparison
end
end
section
open scoped NumberField Classical Topology Pointwise
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualCharacterComparison
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

lemma emb_of_P {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (j : Qb →+* Ql l) :
    ∃ (j₁ : Qb →+* Ql l) (s : G), PadicHodge.Ind j₁ P ∧ j₁ = j.comp (s : Qb →+* Qb) := by
  obtain ⟨j₁, hj₁⟩ := (PadicHodge.trans l).ex P hP hl
  obtain ⟨s, hs⟩ := PadicHodge.exists_comp j j₁
  exact ⟨j₁, s, hj₁, hs⟩
lemma ind_under {P : Ideal Zb} {j₁ : Qb →+* Ql l} (h : PadicHodge.Ind j₁ P) (x : 𝓞 k) :
    x ∈ P.under (𝓞 k) ↔ ‖j₁ ((x : k) : Qb)‖ < 1 := by
  rw [Ideal.mem_comap, h]; rfl

lemma smul_coe (g : G) (z : Zb) : ((g • z : Zb) : Qb) = g (z : Qb) := rfl
lemma tau_uniq {j : Qb →+* Ql l} (hs : SplC l k) {v : HeightOneSpectrum (𝓞 k)} {P : Ideal Zb} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) {j₁ : Qb →+* Ql l} {s : G} (hj₁ : PadicHodge.Ind j₁ P)
    (hs₁ : j₁ = j.comp (s : Qb →+* Qb)) {τ' : k →+* Qb} {τv : FinitePlaceCompletion v →+* Ql l} (hτ' : ExtendsEmbeddingToCompletion (j.comp τ') τv) (a : k) :
    τ' a = s (a : Qb) := by
  obtain ⟨s', hs'⟩ := ext_G (algebraMap k Qb) τ'
  obtain ⟨P', hP', hl', hi'⟩ := (PadicHodge.trans l).ind (j.comp (s' : Qb →+* Qb))
  have ho' : P'.under (𝓞 k) = v.asIdeal := by
    refine (v.isMaximal.eq_of_le (Ideal.comap_ne_top _ hP'.ne_top) fun a ha => ?_).symm
    rw [ind_under hi']
    have := hτ'.lt ha
    rwa [RingHom.comp_apply, ← hs'] at this
  let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, ho⟩
  let y : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P', hP', ho'⟩
  obtain ⟨t1, t2⟩ := weil.mv x y le_rfl ho'
  set t := WeilDeligneTheory.mv x y
  have hu : t * s⁻¹ * s' ∈ Dec P' := by
    show (t * s⁻¹ * s') • P' = P'
    ext z
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e1 : ∀ z : Zb, z ∈ P' ↔ ‖j (s' (z : Qb))‖ < 1 := fun z => hi' z
    have e2 : ∀ z : Zb, z ∈ P' ↔ ‖j (s (t⁻¹ (z : Qb)))‖ < 1 := fun z => by
      rw [show P' = y.P from rfl, t2, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hj₁, hs₁]; rfl
    rw [e1, e2]
    simp [smul_coe, mul_inv_rev, AlgEquiv.mul_apply]
  have hg := mem_Gal.1 (hs P' hP' hl' hu) (a : Qb) a.2
  have ht := mem_Gal.1 (inv_mem t1) (a : Qb) a.2
  simp only [AlgEquiv.mul_apply] at hg
  have h1 : s⁻¹ (s' (a : Qb)) = a := by
    have := congrArg (fun z => (t⁻¹ : G) z) hg
    simp only [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at this ht ⊢
    rw [this, ht]
  rw [← hs' a]
  show s' (a : Qb) = s (a : Qb)
  calc s' (a : Qb) = s (s⁻¹ (s' (a : Qb))) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    _ = s a := by rw [h1]

section
variable {χ : G → (ZMod l)ˣ} (h : IsHom (Gal k) χ) (hz : IsOpenKernelHom (Gal k) χ) {j : Qb →+* Ql l} {Φ : Finset (k →+* Qb)}
  {μ : IdeleGroup₄ k →* Qbˣ}
include hz
lemma at_l (typ : ∀ (τ : k →+* Qb) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖j (τ (x : k))‖ < 1) → ∀ g ∈ Ine P ⊓ Gal k,
        χ g = if τ ∈ Φ then um l (ez l g) else 1)
    (hs : SplC l k) {v : HeightOneSpectrum (𝓞 k)} (hv : (l : 𝓞 k) ∈ v.asIdeal) (b : (v.adicCompletion k)ˣ)
    (hb : Valued.v (b : v.adicCompletion k) = 1) (hμ : μ (atF v b) = 1)
    (hn : ∀ a, ‖(nuPhi j Φ μ a : Ql l)‖ = 1) :
    hecke k (residueFieldCharacter χ h) (atF v b) = residueCharacter (nuPhi j Φ μ) hn (atF v b) := by
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
  have hlP : (l : Zb) ∈ P := (mem_over ho).2 hv
  obtain ⟨j₁, s, hj₁, hs₁⟩ := emb_of_P hP hlP j
  set τ : k →+* Qb := (s : Qb →+* Qb).comp (algebraMap k Qb) with hτdef
  have hτ : ∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖j (τ (x : k))‖ < 1 := fun x => by
    rw [ind_under hj₁, hs₁]; rfl
  have hχ := typ τ P hP hlP hτ
  let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, ho⟩
  obtain ⟨e, he⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.ex_emb x hj₁
  obtain ⟨w, hw, hrec, hk⟩ := exists_mem_inertia_hecke_chiK_eq h hz hP ho b hb
  have heps := LocalGlobalTorsion.T.CyclotomicInertia.eps_loc x (hs P hP hlP) he hlP w hw
  rw [hrec] at heps
  have hE : ExtendsEmbeddingToCompletion (j.comp τ) e := ⟨he.2.1, RingHom.ext fun a => by
    rw [RingHom.comp_apply, he.2.2 a, hs₁]; rfl⟩
  have hL : ∀ τ' ∈ Φ, (lAt (j.comp τ') (atF v b) : Ql l) = if τ = τ' then e b else 1 := fun τ' _ => by
    split_ifs with e1
    · subst e1; rw [hE.lAt, (localIdele_spec v b).self]
    · obtain ⟨v', τv, h'⟩ := exists_ellAdicCharacterLocal (j.comp τ')
      by_cases hvv : v' = v
      · subst hvv
        exact absurd (RingHom.ext fun a => (tau_uniq hs hP ho hj₁ hs₁ h' a).symm) e1
      · rw [h'.lAt, (localIdele_spec v b).ne hvv]; simp
  have hν : (nuPhi j Φ μ (atF v b) : Ql l) = if τ ∈ Φ then e b else 1 := by
    rw [nuPhi_val, hμ, Finset.prod_congr rfl hL, Finset.prod_ite_eq]; simp
  rw [hk]
  ext
  rw [residueFieldCharacter_val, residueCharacter_val, show (χ ((⟨w, (weilGroup_le_loc w.2).2⟩ : Gal k) : G)) = χ w from rfl, hχ w hw]
  split_ifs with hΦ
  · obtain ⟨o, o1, o2⟩ := eps_res (l := l) (w : G)
    have e3 : (toIntegralUnits (nuPhi j Φ μ) hn (atF v b) : Ol l) = o := Subtype.ext (by
      rw [coe_toOU_apply, hν, if_pos hΦ, o1, heps])
    rw [e3, o2, zmodToResidueField_eq_castHom]; rfl
  · have e3 : (toIntegralUnits (nuPhi j Φ μ) hn (atF v b) : Ol l) = 1 := Subtype.ext (by
      rw [coe_toOU_apply, hν, if_neg hΦ]; rfl)
    rw [e3]; simp [ModularityOverCMFields.zk]
end
end ModularityOverCMFields.ResidualCharacterComparison
end
end
section
open scoped NumberField Classical Topology Pointwise
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualCharacterComparison
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

def primeProd (B : Finset ℕ) : ℕ := ∏ p ∈ B.filter Nat.Prime, p
lemma primeProd_ne (B : Finset ℕ) : primeProd B ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun p hp => (Finset.mem_filter.1 hp).2.ne_zero
def placesB (k : Fld) [NumberField k] (B : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 k)) :=
  Set.Finite.toFinset (s := {v | (primeProd B : 𝓞 k) ∈ v.asIdeal}) ((Ideal.finite_factors
    (I := Ideal.span {(primeProd B : 𝓞 k)}) (by simpa using primeProd_ne B)).subset fun v hv => Ideal.dvd_span_singleton.2 hv)
lemma mem_placesB {B : Finset ℕ} {v : HeightOneSpectrum (𝓞 k)} : v ∈ placesB k B ↔ (primeProd B : 𝓞 k) ∈ v.asIdeal :=
  Set.Finite.mem_toFinset _
lemma off_placesB {B : Finset ℕ} {v : HeightOneSpectrum (𝓞 k)} (h : v ∉ placesB k B) :
    ∀ p ∈ B, p.Prime → (p : 𝓞 k) ∉ v.asIdeal := fun p hp pp hv => h (mem_placesB.2 (by
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : ℕ => q) (Finset.mem_filter.2 ⟨hp, pp⟩)
  rw [primeProd, hc, Nat.cast_mul]; exact v.asIdeal.mul_mem_right _ hv))
def powSub (v : HeightOneSpectrum (𝓞 k)) (N : ℕ) : Subgroup (FinitePlaceCompletion v)ˣ := (powMonoidHom N).range
def RealPositiveIdeles (k : Fld) [NumberField k] : Subgroup (IdeleGroup₄ k) :=
  ⨅ w, (Units.posSubgroup ℝ).comap ((Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)))
def openU (U₀ : Subgroup (IdeleGroup₄ k)) (B : Finset ℕ) (N : ℕ) : Subgroup (IdeleGroup₄ k) :=
  U₀ ⊓ IdelesUnitOutside₂ ∅ ⊓ RealPositiveIdeles k ⊓ ⨅ v ∈ placesB k B, (powSub v N).comap (evI v)
lemma mem_openU {U₀ : Subgroup (IdeleGroup₄ k)} {B : Finset ℕ} {N : ℕ} {u : IdeleGroup₄ k} : u ∈ openU U₀ B N ↔
    u ∈ U₀ ∧ u ∈ IdelesUnitOutside₂ ∅ ∧ (∀ w, 0 < ((u.1.1 w : ℝˣ) : ℝ)) ∧ ∀ v ∈ placesB k B, ∃ y, y ^ N = evI v u := by
  simp [openU, RealPositiveIdeles, powSub, Subgroup.mem_iInf, and_assoc]
lemma open_openU {U₀ : Subgroup (IdeleGroup₄ k)} (hU : IsOpen (U₀ : Set (IdeleGroup₄ k))) (B : Finset ℕ) {N : ℕ} (hN : 0 < N) :
    IsOpen (openU U₀ B N : Set (IdeleGroup₄ k)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h3 : ∀ᶠ u : IdeleGroup₄ k in 𝓝 1, ∀ w, 0 < ((u.1.1 w : ℝˣ) : ℝ) := Filter.eventually_all.2 fun w =>
    ((Units.continuous_val.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))).continuousAt
      (f := fun u : IdeleGroup₄ k => ((u.1.1 w : ℝˣ) : ℝ)) (x := 1)).eventually (lt_mem_nhds (by simp))
  have h4 : {u : IdeleGroup₄ k | ∀ v ∈ placesB k B, ∃ y, y ^ N = evI v u} ∈ 𝓝 (1 : IdeleGroup₄ k) := by
    have := (Filter.biInter_finset_mem (placesB k B)).2 fun v _ =>
      (continuous_ideleComponent₄ v).continuousAt.preimage_mem_nhds (by rw [map_one]; exact pow_nhds v hN.ne')
    filter_upwards [this] with u hu v hv
    obtain ⟨y, e⟩ := Set.mem_iInter₂.1 hu v hv
    exact ⟨y, e.symm⟩
  filter_upwards [hU.mem_nhds (one_mem _), (isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _), h3, h4] with u a b c d
  exact mem_openU.2 ⟨a, b, c, d⟩

lemma lAt_cont (σ : k →+* Ql l) : Continuous (lAt σ) :=
  (Continuous.units_map _ (exists_ellAdicCharacterLocal σ).choose_spec.choose_spec.1).comp (continuous_ideleComponent₄ _)
lemma lAt_part (σ : k →+* Ql l) (a : IdeleGroup₄ k) : lAt σ (part (PlacesOverPrime₅ k l) a) = lAt σ a := by
  have key : ∀ b : IdeleGroup₄ k, lAt σ b = ∏ v ∈ PlacesOverPrime₅ k l, lAt σ (atF v (evI v b)) := fun b =>
    prod_formula (lAt_cont σ) (PlacesOverPrime₅ k l) (lAt_inf σ _) fun v hv => embeddingCharacter_localIdele_eq_one_of_not_mem σ (mt mem_Sl.2 hv) _
  rw [key, key a]
  exact Finset.prod_congr rfl fun v hv => by rw [ideleComponent_part₂, if_pos hv]
lemma nat_under {P : Ideal Zb} (n : ℕ) : (n : 𝓞 k) ∈ P.under (𝓞 k) ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_comap, map_natCast]
lemma off_l {v : HeightOneSpectrum (𝓞 k)} (hv : (l : 𝓞 k) ∈ v.asIdeal) {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) :
    (p : 𝓞 k) ∉ v.asIdeal := fun h => by
  obtain ⟨x, y, e⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp Fact.out).2 hpl)).map (Int.castRingHom (𝓞 k))
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (by simpa using h))
    (v.asIdeal.mul_mem_left _ (by simpa using hv))))
section
variable {χ : G → (ZMod l)ˣ} (h : IsHom (Gal k) χ) (hz : IsOpenKernelHom (Gal k) χ) {W : WeierstrassCurve Qb} {N₀ : ℕ}
  {B₁ : Finset ℕ} {U₀ : Subgroup (IdeleGroup₄ k)}
include hz
lemma hecke_residueFieldCharacter_eq_prod (hN : 0 < N₀) (hgood : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → ∃ a, GoodAt k W P a)
    (unr : ∀ (P : Ideal Zb) (a : ℤ), P.IsMaximal → GoodAt k W P a → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1)
    (bad : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N₀ = 1)
    {u : IdeleGroup₄ k} (hu : u ∈ openU U₀ B₁ N₀) :
    hecke k (residueFieldCharacter χ h) u = ∏ v ∈ PlacesOverPrime₅ k l, hecke k (residueFieldCharacter χ h) (atF v (evI v u)) := by
  let _ : TopologicalSpace (kl l)ˣ := ⊥
  have : DiscreteTopology (kl l)ˣ := ⟨rfl⟩
  obtain ⟨-, hU, hpos, hpw⟩ := mem_openU.1 hu
  refine prod_formula (continuous_hecke_residueFieldCharacter h hz) (PlacesOverPrime₅ k l) (LocalGlobalTorsion.T.CyclotomicInertia.hecke_pos ClassFieldsTheory.classFieldTheory_of_reciprocity (continuous_residueFieldCharacter h hz) _ hpos) fun v hv => ?_
  have hv' := mt mem_Sl.2 hv
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
  have hlP : (l : Zb) ∉ P := fun e => hv' ((mem_over ho).1 e)
  have hc : Valued.v (evI v u : FinitePlaceCompletion v) = 1 := mem_idelesUnitOutside₂.1 hU v (by simp)
  by_cases hsb : v ∈ placesB k B₁
  · obtain ⟨y, hy⟩ := hpw v hsb
    have hy1 : Valued.v (y : FinitePlaceCompletion v) = 1 := by
      rw [← hy, Units.val_pow_eq_pow_val, map_pow] at hc
      exact (pow_eq_one_iff.1 hc).resolve_right hN.ne'
    obtain ⟨w, hw, -, e⟩ := exists_mem_inertia_hecke_chiK_eq h hz hP ho y hy1
    rw [← hy, map_pow, map_pow, e]
    show (Units.map _ (χ w)) ^ N₀ = 1
    rw [← map_pow, bad P hP hlP w hw, map_one]
  · have hoff : Off B₁ P := fun p hp pp e => off_placesB hsb p hp pp (by rw [← ho]; exact (nat_under p).2 e)
    obtain ⟨a, hG⟩ := hgood P hP hoff
    exact hecke_residueFieldCharacter_local_unit h hz hP ho (unr P a hP hG hlP) _ hc
end

lemma residueCharacter_congr {M : Type} [Group M] {f : M →* (Ql l)ˣ} {hf : ∀ a, ‖(f a : Ql l)‖ = 1} {a b : M} (e : f a = f b) :
    residueCharacter f hf a = residueCharacter f hf b := by
  ext; rw [residueCharacter_val, residueCharacter_val]
  exact congrArg _ (Subtype.ext (show ((toIntegralUnits f hf a : Ol l) : Ql l) = _ by rw [coe_toOU_apply, coe_toOU_apply, e]))
section
variable {χ : G → (ZMod l)ˣ} (h : IsHom (Gal k) χ) (hz : IsOpenKernelHom (Gal k) χ) {W : WeierstrassCurve Qb} {N₀ : ℕ}
  {B₁ : Finset ℕ} {U₀ : Subgroup (IdeleGroup₄ k)} {j : Qb →+* Ql l} {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}
include hz
lemma idelicCharacter_U (hN : 0 < N₀) (hgood : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → ∃ a, GoodAt k W P a)
    (unr : ∀ (P : Ideal Zb) (a : ℤ), P.IsMaximal → GoodAt k W P a → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1)
    (bad : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N₀ = 1)
    (typ : ∀ (τ : k →+* Qb) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖j (τ (x : k))‖ < 1) → ∀ g ∈ Ine P ⊓ Gal k,
        χ g = if τ ∈ Φ then um l (ez l g) else 1)
    (hs : SplC l k) (hU₀ : ∀ u ∈ U₀, μ u = 1)
    (hμ : ∀ v : HeightOneSpectrum (𝓞 k), (∀ p ∈ B₁, p.Prime → (p : 𝓞 k) ∉ v.asIdeal) →
      ∀ b : (v.adicCompletion k)ˣ, Valued.v (b : v.adicCompletion k) = 1 → μ (atF v b) = 1)
    (hlB : ∀ p ∈ B₁, p < l) (hn : ∀ a, ‖(nuPhi j Φ μ a : Ql l)‖ = 1) {u : IdeleGroup₄ k} (hu : u ∈ openU U₀ B₁ N₀) :
    hecke k (residueFieldCharacter χ h) u = residueCharacter (nuPhi j Φ μ) hn u := by
  obtain ⟨hu0, hU, -, -⟩ := mem_openU.1 hu
  have hvB : ∀ v ∈ PlacesOverPrime₅ k l, ∀ p ∈ B₁, p.Prime → (p : 𝓞 k) ∉ v.asIdeal := fun v hv p hp pp =>
    off_l (mem_Sl.1 hv) pp (hlB p hp).ne
  have hc : ∀ v, Valued.v (evI v u : FinitePlaceCompletion v) = 1 := fun v => mem_idelesUnitOutside₂.1 hU v (by simp)
  rw [hecke_residueFieldCharacter_eq_prod h hz hN hgood unr bad hu, Finset.prod_congr rfl fun v hv =>
    at_l h hz typ hs (mem_Sl.1 hv) _ (hc v) (hμ v (hvB v hv) _ (hc v)) hn, ← map_prod, ← part_eq]
  refine residueCharacter_congr (Units.ext ?_)
  rw [nuPhi_val, nuPhi_val, hU₀ u hu0]
  simp only [lAt_part]
  congr 1
  rw [part_eq, map_prod, Finset.prod_eq_one fun v hv => hμ v (hvB v hv) _ (hc v)]
end
end ModularityOverCMFields.ResidualCharacterComparison
end
end
section
open scoped NumberField Classical Topology Pointwise
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R Filter ModularityOverCMFields.ResidualCharacterComparison
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ResidualCharacterComparison
lemma residueCharacter_eq_one {l : ℕ} [Fact l.Prime] {M : Type} [Group M] {f : M →* (Ql l)ˣ} {hf : ∀ a, ‖(f a : Ql l)‖ = 1} {a : M}
    (e : f a = 1) : residueCharacter f hf a = 1 :=
  (residueCharacter_congr (a := a) (b := 1) (by rw [e, map_one])).trans (map_one _)
theorem omegaOf (hC : ModularityOverCMFields.M.ClFin) : ModularityOverCMFields.M.OmegaL := by
  intro k _ W Φ N₀ B₁ μ₀ _ hN hgood ⟨U₀, hU₀o, hU₀⟩ hp hunr
  refine ⟨openU U₀ B₁ N₀, B₁.sup id, open_openU hU₀o B₁ hN, fun u hu => hU₀ u (mem_openU.1 hu).1, ?_⟩
  intro l _ j χ hl hs T
  have hlB : ∀ p ∈ B₁, p < l := fun p hp => (Finset.le_sup (f := id) hp).trans_lt hl
  have hn : ∀ a, ‖(nuPhi j Φ μ₀ a : Ql l)‖ = 1 := nuPhi_norm hC hU₀o hU₀ hp
  have hz := T.fz
  refine ⟨hecke k (residueFieldCharacter χ T.hom) * (residueCharacter (nuPhi j Φ μ₀) hn)⁻¹, fun u hu => ?_, fun x => ?_, ?_, ?_⟩
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply,
      idelicCharacter_U T.hom hz hN hgood T.unr T.bad T.typ hs hU₀ hunr hlB hn hu, mul_inv_cancel]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hecke_residueFieldCharacter_principal T.hom hz, residueCharacter_eq_one (nuPhi_principal_eq_one hp x), inv_one, mul_one]
  · intro P v a b hP ho hlP hG hb
    have hlv : (l : 𝓞 k) ∉ v.asIdeal := fun e => hlP ((mem_over ho).2 e)
    refine ⟨toIntegralUnits (nuPhi j Φ μ₀) hn (atF v b), by simp [coe_toOU_apply, nuPhi_val, embeddingCharacter_localIdele_eq_one_of_not_mem _ hlv], ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hecke_residueFieldCharacter_local_unit T.hom hz hP ho (T.unr P a hP hG hlP) b hb, one_mul,
      ← residueCharacter_val, Units.inv_mul]
  · intro P v φ b hP ho hlP ⟨a, hG⟩ hφ hb
    have hlv : (l : 𝓞 k) ∉ v.asIdeal := fun e => hlP ((mem_over ho).2 e)
    refine ⟨toIntegralUnits (nuPhi j Φ μ₀) hn (atF v b), by simp [coe_toOU_apply, nuPhi_val, embeddingCharacter_localIdele_eq_one_of_not_mem _ hlv], ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, mul_assoc, ← residueCharacter_val, Units.inv_mul, mul_one]
    exact hecke_residueFieldCharacter_uniformizer T.hom hz hP ho (T.unr P a hP hG hlP) hφ b hb
end ModularityOverCMFields.ResidualCharacterComparison
namespace ModularityOverCMFields.M
theorem omegaL : ModularityOverCMFields.M.OmegaL := ModularityOverCMFields.ResidualCharacterComparison.omegaOf ModularityOverCMFields.M.clFin
end ModularityOverCMFields.M
end
end
