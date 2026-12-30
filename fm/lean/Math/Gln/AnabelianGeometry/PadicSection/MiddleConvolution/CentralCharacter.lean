import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Birman
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.ChernClass
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Gluing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {z : ValuationSubring X.Ω}

theorem exists_pointCharacter [CurveTheory] (hζ : ∃ ζ : X.k, IsPrimitiveRoot ζ p)
    (hz : X.IsRational ⊥ z) : ∃ κ : X.Galois → ZMod p,
      IsCharacterOn X.universalCover.fixingSubgroup κ ∧ (∀ σ ∈ puncturedKernel X z, κ σ = 0) ∧
      (∀ γ, ∀ σ ∈ X.universalCover.fixingSubgroup, κ (γ * σ * γ⁻¹) = κ σ) ∧
      ∃ σ, Inertial z σ ∧ κ σ ≠ 0 := by
  have hp : p ≠ 0 := NeZero.ne p
  obtain ⟨ζ, hζ⟩ := hζ
  replace hζ := hζ.map_of_injective (algebraMap X.k X.Ω).injective
  obtain ⟨u, hu, hD⟩ := exists_hasDivisorMod hz.isPlace
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (NeZero.pos p)
  have hy : y ≠ 0 := ne_zero_pow hp hD.ne_zero
  have hfibre : X.fibre X.geometric z = X.fibre ⊥ z := by simpa using hz.isGaloisFixed.fibre_eq
  have hI := le_universalCover_iff.1 (le_refl X.universalCover)
  let e : AddChar (ZMod p) X.Ω := AddChar.zmodChar p hζ.pow_eq_one
  have he : Function.Injective e := fun a b h =>
    ZMod.val_injective p (hζ.pow_inj a.val_lt b.val_lt h)
  have hfix (σ : X.Galois) (a) : σ (e a) = e a := by simp [e, AddChar.zmodChar_apply]
  let κ (σ : X.Galois) := Function.invFun e (σ y / y)
  have hκ {σ : X.Galois} {a} (h : σ y = e a * y) : κ σ = a := by
    simp only [κ, h, mul_div_cancel_right₀ _ hy, Function.leftInverse_invFun he a]
  have hσy {σ} (hσ : σ ∈ X.universalCover.fixingSubgroup) : σ y = e (κ σ) * y := by
    obtain ⟨n, -, hn⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ y / y) (by
      rw [div_pow, ← map_pow, mem_iff_forall_fixed.1 hu σ hσ, div_self hD.ne_zero])
    have : σ y = e n * y := by rw [AddChar.zmodChar_apply', hn, div_mul_cancel₀ _ hy]
    rwa [hκ this]
  have hchar : IsCharacterOn X.universalCover.fixingSubgroup κ :=
    ⟨((isLocallyConstant_apply y).comp fun x => Function.invFun e (x / y)).continuous.continuousOn,
      fun ha hb => hκ (by
        rw [AlgEquiv.mul_apply, hσy hb, map_mul, hfix, hσy ha, e.map_add_eq_mul]; ring)⟩
  refine ⟨κ, hchar, fun σ hσ => ?_, fun γ σ hσ => hκ ?_, ?_⟩
  · refine ((puncturedKernel_le_iff (hchar.isClosed_ker
      (InfiniteGalois.fixingSubgroup_isClosed _))).2 (fun w σ hw hwz hσ => ⟨hI w σ hw hσ, hκ ?_⟩) hσ).2
    obtain ⟨m, hm, -, h⟩ := hD w hw
    obtain ⟨m, rfl⟩ := h hwz
    simpa using (hm.of_pow hp).apply_eq hw hσ hp (mem_universalCover_iff.1 hu w σ hw hσ)
  · have hD' : X.HasDivisorMod p (γ⁻¹ (y ^ p)) (X.fibre X.geometric z) := by
      convert hD.smul γ⁻¹
      ext w
      rw [hfibre, inv_inv, mem_fibre_comm, ← fibre_eq_of_mem (smul_mem_fibre (σ := γ) (by simp) w)]
      exact mem_fibre_comm
    have hpow : (γ⁻¹ y / y) ^ p = γ⁻¹ (y ^ p) / y ^ p := by rw [div_pow, map_pow]
    have hmem := (mem_universalCover_iff_hasDivisorMod hp (div_ne_zero ((map_ne_zero γ⁻¹).2 hy) hy)
      (hpow ▸ div_mem (apply_mem_of_normal _ hu) hu)).2 (hpow ▸ hD'.div hD)
    have : σ (γ⁻¹ y) = e (κ σ) * γ⁻¹ y := by
      rw [← div_mul_cancel₀ (γ⁻¹ y) hy, map_mul, mem_iff_forall_fixed.1 hmem σ hσ, hσy hσ,
        mul_left_comm]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, map_mul, hfix]
    simp
  · obtain ⟨σ, hσ, h⟩ := exists_inertial_apply_eq hz.isPlace hp hζ.pow_eq_one
    obtain ⟨m, hm, hm₁, -⟩ := hD z hz.isPlace
    refine ⟨σ, hσ, fun h₀ => (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_dvd_one ?_⟩
    have := h y m (mem_universalCover_iff.1 hu z σ hz.isPlace hσ) hm
    rw [hσy (hI z σ hz.isPlace hσ), h₀, e.map_zero_eq_one, mul_left_inj' hy] at this
    exact (dvd_sub_right ((hζ.zpow_eq_one_iff_dvd m).1 this.symm)).1 (hm₁ (mem_fibre_self _ z))

namespace Square
variable (S : Square X)

def productKernel : Subgroup S.Galois :=
  X.universalCover.fixingSubgroup.comap S.fst ⊓ X.universalCover.fixingSubgroup.comap S.snd

instance normal_productKernel : S.productKernel.Normal := Subgroup.normal_inf_normal _ _

theorem isClosed_productKernel : IsClosed (S.productKernel : Set S.Galois) :=
  ((InfiniteGalois.fixingSubgroup_isClosed _).preimage S.continuous_fst).inter
    ((InfiniteGalois.fixingSubgroup_isClosed _).preimage S.continuous_snd)

theorem kernel_le_productKernel : S.kernel ≤ S.productKernel :=
  le_inf (Subgroup.map_le_iff_le_comap.1 S.map_fst_kernel.le)
    (S.swap_kernel.ge.trans (Subgroup.map_le_iff_le_comap.1 S.swap.map_fst_kernel.le))

def universalFibre : Subgroup S.Galois := S.fst.ker ⊓ S.productKernel

instance normal_universalFibre : S.universalFibre.Normal := Subgroup.normal_inf_normal _ _

theorem isClosed_universalFibre : IsClosed (S.universalFibre : Set S.Galois) :=
  (isClosed_eq S.continuous_fst continuous_const).inter S.isClosed_productKernel

variable {S} {g : S.Galois} {V : ValuationSubring S.Ω}

theorem mem_universalFibre (h₁ : S.fst g = 1) (h₂ : S.snd g ∈ X.universalCover.fixingSubgroup) :
    g ∈ S.universalFibre := ⟨h₁, Subgroup.ker_le_comap _ _ h₁, h₂⟩

theorem mem_universalFibre_of_diagonal (h : g ∈ S.diagonalInertia) : g ∈ S.universalFibre :=
  mem_universalFibre (fst_of_mem_diagonalInertia h) (snd_of_mem_diagonalInertia h ▸ one_mem _)

theorem IsGauss.exists_lift_inertial (hV : S.IsGauss z V) {w : ValuationSubring X.Ω} {σ : X.Galois}
    (hw : IsPlace X.k w) (hσ : Inertial w σ) : ∃ d ∈ S.universalFibre, d • V = V ∧ S.snd d = σ := by
  obtain ⟨d, hd, h₁, rfl⟩ := hV.exists_lift (one_smul _ z)
    (mem_fixingSubgroup_geometric.1 ((Curve.inertial_iff hw).1 hσ).2)
  exact ⟨d, mem_universalFibre h₁ (le_universalCover_iff.1 le_rfl w _ hw hσ), hd, rfl⟩

variable [CurveTheory]

theorem IsGauss.productKernel_le (hV : S.IsGauss z V) :
    S.productKernel ≤ S.kernel ⊔ MulAction.stabilizer S.Galois V ⊓ S.universalFibre := by
  intro g hg
  obtain ⟨n, hn, e⟩ := S.map_fst_kernel.ge hg.1
  obtain ⟨d, hd, h₁, hk⟩ := hV.exists_decomposition (g := n⁻¹ * g) (by simp [e])
  replace hk := S.fibreKernel_le_kernel hk
  have key {H : Subgroup S.Galois} (hH : S.kernel ≤ H) : d ∈ H ↔ g ∈ H := by
    rw [← mul_mem_cancel_right (hH hk), mul_inv_cancel_left, mul_mem_cancel_left (inv_mem (hH hn))]
  exact (key le_sup_left).1 (Subgroup.mem_sup_right ⟨hd, h₁, (key S.kernel_le_productKernel).2 hg⟩)

theorem productKernel_le {H : Subgroup S.Galois} (hH : IsClosed (H : Set S.Galois))
    (hk : S.kernel ≤ H) (hx : S.diagonalInertia ⊆ H) : S.productKernel ≤ H := by
  obtain ⟨z, hz⟩ := X.exists_isPlace
  obtain ⟨V, hV⟩ := S.exists_isGauss hz
  replace hx (x) (h : x ∈ S.diagonalInertia) : x ∈ H := hx h
  let C : ClosedSubgroup X.Galois :=
    ⟨(H ⊓ (MulAction.stabilizer S.Galois V ⊓ S.universalFibre)).map S.snd,
      S.continuous_snd.isClosedMap _
        (hH.inter ((isClosed_decomposition V).inter S.isClosed_universalFibre))⟩
  have hC : X.universalCover.fixingSubgroup ≤ C.1 := by
    rw [← InfiniteGalois.fixingSubgroup_fixedField C, ← le_iff_fixingSubgroup_le,
      le_universalCover_iff, InfiniteGalois.fixingSubgroup_fixedField C]
    intro w σ hw hσ
    obtain ⟨d, hdU, hd, rfl⟩ := hV.exists_lift_inertial hw hσ
    refine ⟨d, ⟨?_, hd, hdU⟩, rfl⟩
    by_cases hwz : w ∈ X.fibre X.geometric z
    · obtain ⟨x, hxd, h⟩ := hV.exists_diagonalInertia hwz hd hdU.1 hσ
      exact H.inv_mem_iff.1 ((mul_mem_cancel_right (hx x hxd)).1 (hk (S.fibreKernel_le_kernel h)))
    · exact hk (S.fibreKernel_le_kernel
        ((hV.mem_fibreKernel_iff hd hdU.1).2 (mem_puncturedKernel hw hwz hσ)))
  refine hV.productKernel_le.trans (sup_le hk fun d ⟨hd, h₁, hdU⟩ => ?_)
  obtain ⟨d', ⟨hd'H, hd', h₁', -⟩, e⟩ := hC hdU.2
  exact hV.eq_of_fst_snd hd' hd (Eq.trans h₁' (Eq.symm h₁)) e ▸ hd'H

variable (S)

theorem exists_centralCharacter (hζ : ∃ ζ : X.k, IsPrimitiveRoot ζ p) (hz : X.IsRational ⊥ z) :
    ∃ χ : S.Galois → ZMod p, IsCharacterOn S.productKernel χ ∧ (∀ g ∈ S.kernel, χ g = 0) ∧
      (∀ g, ∀ h ∈ S.productKernel, χ (g * h * g⁻¹) = χ h) ∧ ∃ x ∈ S.diagonalInertia, χ x ≠ 0 := by
  obtain ⟨κ, hκ, hκ₀, hκconj, σ, hσ, hκσ⟩ := exists_pointCharacter hζ hz
  obtain ⟨V, hV⟩ := S.exists_isGauss hz.isPlace
  obtain ⟨χ, hχ, hχ₀, hχκ⟩ := (IsCharacterOn.zero S.kernel).exists_sup
    (D := MulAction.stabilizer S.Galois V ⊓ S.universalFibre)
    ((hκ.comap S.continuous_snd).mono fun _ h => h.2.2.2) (Subgroup.isClosed_topologicalClosure _)
    ((isClosed_decomposition V).inter S.isClosed_universalFibre) (fun _ _ _ => rfl)
    fun d hk ⟨hd, h₁, _⟩ =>
      (hκ₀ _ ((hV.mem_fibreKernel_iff hd h₁).1 (mem_fibreKernel_of_fst hk h₁))).symm
  replace hχ := hχ.mono hV.productKernel_le
  have hfibre := S.fibreKernel_le_kernel.trans S.kernel_le_productKernel
  refine ⟨χ, hχ, hχ₀, ?_, ?_⟩
  swap
  · obtain ⟨d, hdU, hd, rfl⟩ := hV.exists_lift_inertial hz.isPlace hσ
    obtain ⟨x, hx, h⟩ := hV.exists_diagonalInertia (mem_fibre_self _ z) hd hdU.1 hσ
    refine ⟨x, hx, ?_⟩
    rwa [← mul_inv_cancel_left d x, hχ.map_mul hdU.2 (hfibre h), hχ₀ _ (S.fibreKernel_le_kernel h),
      hχκ d ⟨hd, hdU⟩, Pi.zero_apply, add_zero]
  let P (g : S.Galois) := ∀ h ∈ S.productKernel, χ (g * h * g⁻¹) = χ h
  have hmul {a b} (ha : P a) (hb : P (a⁻¹ * b)) : P b := fun h hh => by
    rw [← hb h hh, ← ha _ (S.normal_productKernel.conj_mem h hh (a⁻¹ * b))]
    congr 1
    group
  have hker (g) : S.kernel ≤ (hχ.conj_sub g).ker := fun n hn => ⟨S.kernel_le_productKernel hn,
    sub_eq_zero.2 ((hχ₀ _ (S.normal_kernel.conj_mem n hn g)).trans (hχ₀ n hn).symm)⟩
  have hP {g} (h : S.productKernel ≤ (hχ.conj_sub g).ker) : P g := fun _ hh => sub_eq_zero.1 (h hh).2
  have hdec {g} (hg : g ∈ MulAction.stabilizer S.Galois V) : P g := by
    refine hP (hV.productKernel_le.trans (sup_le (hker g) fun d hd => ⟨hd.2.2, sub_eq_zero.2 ?_⟩))
    rw [hχκ d hd, hχκ _ ⟨mul_mem (mul_mem hg hd.1) (Subgroup.inv_mem _ hg),
      S.normal_universalFibre.conj_mem d hd.2 g⟩, map_mul, map_mul, map_inv, hκconj _ _ hd.2.2.2]
  have hgen {g} (hg : S.fst g = 1) : P g := by
    obtain ⟨d, hd, -, h⟩ := hV.exists_decomposition hg
    exact hmul (hdec hd) fun _ hh => hχ.map_conj (hfibre h) hh
  intro g
  obtain ⟨δ, -, hδ, hδg⟩ := hz.exists_smul_eq (σ := S.fst g) (by simp)
  obtain ⟨d, hd, rfl, -⟩ := hV.exists_lift (γ := δ) hδ fun _ _ => rfl
  refine hmul (hdec hd) (hP (productKernel_le (IsCharacterOn.isClosed_ker _ S.isClosed_productKernel)
    (hker _) fun x hx => ?_))
  have hxP := (mem_universalFibre_of_diagonal hx).2
  obtain ⟨c, hc, hcx⟩ := exists_commute hx (δ := S.fst (d⁻¹ * g))
    (mem_fixingSubgroup_geometric.2 fun a ha => by simp [← hδg a ha])
  refine ⟨hxP, sub_eq_zero.2 ?_⟩
  rw [← hgen (g := d⁻¹ * g * c⁻¹) (by rw [map_mul, map_inv, hc, mul_inv_cancel]) x hxP,
    mul_assoc _ c⁻¹, hcx.inv_left.eq]
  congr 1
  group

end Square

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
