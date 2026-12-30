import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CharacterMultiplicities
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilGroupInclusion
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.resMult

section fourier
variable {Q : Type*} [CommGroup Q] [Fintype Q] {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem sum_char [Fintype (Q →* ℂˣ)] (q : Q) :
    ∑ χ : Q →* ℂˣ, ((χ q : ℂˣ) : ℂ) = if q = 1 then (Fintype.card Q : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ, Nat.card_eq_fintype_card]
  · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℂ h
    have h1 : (φ q : ℂ) * ∑ χ : Q →* ℂˣ, ((χ q : ℂˣ) : ℂ) = ∑ χ : Q →* ℂˣ, ((χ q : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft φ) _ _ fun χ => by simp
    have h2 : ((φ q : ℂ) - 1) * ∑ χ : Q →* ℂˣ, ((χ q : ℂˣ) : ℂ) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    refine (mul_eq_zero.1 h2).resolve_left ?_
    exact sub_ne_zero.2 fun hh => hφ (Units.ext hh)

def eig (T : Q →* Module.End ℂ W) (χ : Q →* ℂˣ) : Submodule ℂ W :=
  ⨅ q, LinearMap.ker (T q - (χ q : ℂ) • (1 : Module.End ℂ W))

theorem mem_eig (T : Q →* Module.End ℂ W) (χ : Q →* ℂˣ) (v : W) : v ∈ eig T χ ↔ ∀ q, T q v = (χ q : ℂ) • v := by
  simp [eig, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

def proj (T : Q →* Module.End ℂ W) (χ : Q →* ℂˣ) : Module.End ℂ W :=
  (Fintype.card Q : ℂ)⁻¹ • ∑ q, (χ q⁻¹ : ℂ) • T q

theorem proj_isProj (T : Q →* Module.End ℂ W) (χ : Q →* ℂˣ) : LinearMap.IsProj (eig T χ) (proj T χ) := by
  constructor
  · intro v
    rw [mem_eig]
    intro p
    simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rw [smul_comm (χ p : ℂ)]
    congr 1
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ fun q => ?_
    rw [Equiv.coe_mulLeft, smul_smul]
    congr 1
    · rw [← Units.val_mul, ← map_mul]
      congr 2
      simp
    · rw [map_mul]; rfl
  · intro v hv
    rw [mem_eig] at hv
    simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply, hv, smul_smul]
    have hc : ∀ q : Q, (χ q⁻¹ : ℂ) * (χ q : ℂ) = 1 := fun q => by
      rw [← Units.val_mul, ← map_mul]; simp
    simp only [hc, one_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem finrank_decomp [Fintype (Q →* ℂˣ)] (T : Q →* Module.End ℂ W) :
    Module.finrank ℂ W = ∑ χ : Q →* ℂˣ, Module.finrank ℂ (eig T χ) := by
  have hs : ∑ χ : Q →* ℂˣ, proj T χ = 1 := by
    simp only [proj, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_char, inv_eq_one]
    rw [Finset.sum_eq_single 1 (fun q _ hq => by simp [hq]) (by simp), if_pos rfl, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul, map_one]
  have h : (Module.finrank ℂ W : ℂ) = ((∑ χ : Q →* ℂˣ, Module.finrank ℂ (eig T χ) : ℕ) : ℂ) := by
    rw [Nat.cast_sum, ← LinearMap.trace_one, ← hs, map_sum]
    exact Finset.sum_congr rfl fun χ _ => (proj_isProj T χ).trace
  exact_mod_cast h

end fourier

variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem mem_iInf_ker_sub_smul_iff_mulVec_eq_smul (V : LocalCorrespondence.WD x n) (μ : x.W →* ℂˣ) (v : Fin n → ℂ) :
    v ∈ (⨅ w, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ)) ↔
      ∀ w, V.ρ w *ᵥ v = (μ w : ℂ) • v := by
  simp [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]

theorem mult_zero (V : LocalCorrespondence.WD x n) (μ α : x.W →* ℂˣ) (hμ : IsOpen {g | μ g = 1})
    (hα : ¬ IsOpen {g | α g = 1}) : ArtinGalois.Par.mult V (μ * α) = 0 := by
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (⨅ w, LinearMap.ker (V.ρ w - ((μ * α) w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ)))
    (fun hb => hne (by unfold ArtinGalois.Par.mult; rw [hb]; simp))
  rw [mem_iInf_ker_sub_smul_iff_mulVec_eq_smul] at hv
  refine hα (Subgroup.isOpen_mono (H₁ := MonoidHom.ker V.ρ ⊓ MonoidHom.ker μ) (H₂ := MonoidHom.ker α) ?_ ?_)
  · rintro g ⟨hg, hg'⟩
    have hg1 : V.ρ g = 1 := hg
    have hg2 : μ g = 1 := hg'
    have h := hv g
    rw [hg1, Matrix.one_mulVec, MonoidHom.mul_apply, hg2, one_mul] at h
    show α g = 1
    refine Units.ext ?_
    by_contra h1
    have h3 : ((α g : ℂ) - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact hv0 ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h1))
  · exact V.smooth.inter hμ

theorem res_mult {e : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n} (h : LocalCorrespondence.WD.IsRes e V U)
    (hc : ∀ g h : x.W, ∃ g' : y.W, e.Im g' (g * h * g⁻¹ * h⁻¹))
    (μ : x.W →* ℂˣ) (μ' : y.W →* ℂˣ) (hμ : IsOpen {g | μ g = 1}) (hμ' : ∀ g' g, e.Im g' g → μ' g' = μ g) :
    ArtinGalois.Par.mult U μ' =
      ∑ᶠ α ∈ {α : x.W →* ℂˣ | IsOpen {g | α g = 1} ∧ ∀ g' g, e.Im g' g → α g = 1}, ArtinGalois.Par.mult V (μ * α) := by
  let I : Subgroup x.W := (ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota e).range
  have hIm : ∀ g, g ∈ I ↔ ∃ g', e.Im g' g := fun g => by
    constructor
    · rintro ⟨g', rfl⟩; exact ⟨g', ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota_im e g'⟩
    · rintro ⟨g', hg⟩; exact ⟨g', (ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota_eq e hg).symm⟩
  have hcom : ∀ g k : x.W, g * k * g⁻¹ * k⁻¹ ∈ I := fun g k => (hIm _).2 (hc g k)
  haveI hN : I.Normal := ⟨fun a ha g => by
    have h1 := I.mul_mem (hcom g a) ha
    simpa [mul_assoc] using h1⟩
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨M', hM'⟩ := WeilDeligneDictionary.exists_model_extension x y e M
  haveI : I.FiniteIndex := ⟨by rw [ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.index_eq hM']; exact ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.deg_ne hM'⟩
  letI : CommGroup (x.W ⧸ I) := { (inferInstance : Group (x.W ⧸ I)) with
    mul_comm := fun a b => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      simpa [mul_assoc] using hcom k⁻¹ g⁻¹ }
  haveI : Finite (x.W ⧸ I) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (x.W ⧸ I) := Fintype.ofFinite _
  haveI : Finite ((x.W ⧸ I) →* ℂˣ) := Finite.of_equiv _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (x.W ⧸ I) ℂ).some.symm.toEquiv
  letI : Fintype ((x.W ⧸ I) →* ℂˣ) := Fintype.ofFinite _
  let r : x.W →* Module.End ℂ (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' : LocalCorrespondence.Mat n ≃ₐ[ℂ] _).toAlgHom.toRingHom.toMonoidHom.comp V.ρ
  have hr : ∀ g v, r g v = V.ρ g *ᵥ v := fun g v => by simp [r]
  let E : Submodule ℂ (Fin n → ℂ) := ⨅ g ∈ I, LinearMap.ker (r g - (μ g : ℂ) • (1 : Module.End ℂ (Fin n → ℂ)))
  have hE : ∀ v, v ∈ E ↔ ∀ g ∈ I, r g v = (μ g : ℂ) • v := fun v => by
    simp [E, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
  have hst : ∀ g v, v ∈ E → r g v ∈ E := fun g v hv => by
    rw [hE] at hv ⊢
    intro k hk
    have hk' : g⁻¹ * k * g ∈ I := by simpa using hN.conj_mem k hk g⁻¹
    have hμk : μ (g⁻¹ * k * g) = μ k := by simp [mul_comm]
    have h1 : r k (r g v) = r g (r (g⁻¹ * k * g) v) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      congr 2; group
    rw [h1, hv _ hk', hμk, map_smul]
  let T0 : x.W →* Module.End ℂ E :=
    { toFun := fun g => ((μ g⁻¹ : ℂˣ) : ℂ) • (r g).restrict (hst g)
      map_one' := by apply LinearMap.ext; intro v; apply Subtype.ext; simp
      map_mul' := fun a b => by
        apply LinearMap.ext; intro v; apply Subtype.ext
        simp [smul_smul, mul_comm] }
  have hT0 : ∀ g (v : E), ((T0 g v : E) : Fin n → ℂ) = ((μ g⁻¹ : ℂˣ) : ℂ) • r g (v : Fin n → ℂ) :=
    fun g v => rfl
  have hker : I ≤ MonoidHom.ker T0 := fun g hg => by
    apply LinearMap.ext; intro v; apply Subtype.ext
    rw [hT0, (hE _).1 v.2 g hg, smul_smul]
    simp
  let T : x.W ⧸ I →* Module.End ℂ E := QuotientGroup.lift I T0 hker
  let c : ((x.W ⧸ I) →* ℂˣ) → (x.W →* ℂˣ) := fun β => β.comp (QuotientGroup.mk' I)
  have key : ∀ β, Module.finrank ℂ (eig T β) = ArtinGalois.Par.mult V (μ * c β) := fun β => by
    unfold ArtinGalois.Par.mult
    have hle : (⨅ w, LinearMap.ker (V.ρ w - ((μ * c β) w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin :
        Submodule ℂ (Fin n → ℂ)) ≤ E := fun v hv => by
      rw [mem_iInf_ker_sub_smul_iff_mulVec_eq_smul] at hv
      rw [hE]
      intro g hg
      rw [hr, hv g]
      simp [c, (QuotientGroup.eq_one_iff g).2 hg]
    rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
    have he : eig T β = Submodule.comap E.subtype
        (⨅ w, LinearMap.ker (V.ρ w - ((μ * c β) w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin) := by
      ext v
      rw [Submodule.mem_comap, mem_iInf_ker_sub_smul_iff_mulVec_eq_smul, mem_eig, QuotientGroup.mk_surjective.forall]
      refine forall_congr' fun g => ?_
      rw [show T (g : x.W ⧸ I) = T0 g from rfl, Subtype.ext_iff, hT0, hr, Submodule.coe_smul, Submodule.coe_subtype,
        map_inv, Units.val_inv_eq_inv_val, inv_smul_eq_iff₀ (Units.ne_zero _), smul_smul]
      simp [c]
    rw [he]
  have hU : ArtinGalois.Par.mult U μ' = Module.finrank ℂ E := by
    obtain ⟨X, -, hX⟩ := h
    unfold ArtinGalois.Par.mult
    let L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearMap.GeneralLinearGroup.generalLinearEquiv _ _
      (Matrix.GeneralLinearGroup.toLin X)
    have hL : ∀ v, L v = X.val *ᵥ v := fun v => rfl
    rw [← LinearEquiv.finrank_map_eq L E]
    have he : (⨅ w, LinearMap.ker (U.ρ w - (μ' w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ)) =
        E.map (L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
      ext v
      obtain ⟨u, rfl⟩ := L.surjective v
      rw [mem_iInf_ker_sub_smul_iff_mulVec_eq_smul, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, hE]
      have h1 : ∀ g' g, e.Im g' g → (U.ρ g' *ᵥ L u = (μ' g' : ℂ) • L u ↔ r g u = (μ g : ℂ) • u) := fun g' g hg => by
        rw [hr, hμ' g' g hg, hL, Matrix.mulVec_mulVec, hX g' g hg, ← Matrix.mulVec_mulVec, ← hL, ← hL,
          ← map_smul, L.injective.eq_iff]
      constructor
      · intro hv g hg
        obtain ⟨g', hg'⟩ := (hIm g).1 hg
        exact (h1 g' g hg').1 (hv g')
      · intro hv g'
        exact (h1 g' _ (ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota_im e g')).2 (hv _ ⟨g', rfl⟩)
    rw [he]
  rw [hU, finrank_decomp T]
  have hext : ∑ᶠ α ∈ {α : x.W →* ℂˣ | IsOpen {g | α g = 1} ∧ ∀ g' g, e.Im g' g → α g = 1}, ArtinGalois.Par.mult V (μ * α) =
      ∑ᶠ α ∈ Set.range c, ArtinGalois.Par.mult V (μ * α) := by
    apply finsum_mem_inter_support_eq
    ext α
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Set.mem_range]
    constructor
    · rintro ⟨⟨-, ha⟩, hne⟩
      refine ⟨⟨QuotientGroup.lift I α fun g hg => ?_, ?_⟩, hne⟩
      · obtain ⟨g', hg'⟩ := (hIm g).1 hg
        exact ha g' g hg'
      · ext g; rfl
    · rintro ⟨⟨β, rfl⟩, hne⟩
      refine ⟨⟨not_not.1 fun ho => hne (mult_zero V μ _ hμ ho), fun g' g hg => ?_⟩, hne⟩
      simp [c, (QuotientGroup.eq_one_iff g).2 ((hIm g).2 ⟨g', hg⟩)]
  have hinj : Function.Injective c := fun a b hab => by
    ext q
    exact congrArg Units.val (DFunLike.congr_fun hab q)
  rw [hext, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun β _ => key β

end ArtinGaloisProofs.resMult

theorem ArtinGalois.CharacterMultiplicity.resMult_holds : ArtinGalois.CharacterMultiplicity.ResMult := by
  unfold ArtinGalois.CharacterMultiplicity.ResMult
  intro x y e n V U h hc μ μ' hμ hμ'
  exact ArtinGaloisProofs.resMult.res_mult h hc μ μ' hμ hμ'

end
