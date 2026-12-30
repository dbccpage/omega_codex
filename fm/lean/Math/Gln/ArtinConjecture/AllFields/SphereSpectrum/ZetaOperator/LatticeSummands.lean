import Gln.ArtinConjecture.AllFields.SphereSpectrum.CanonicalLifts
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.GaloisAction
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.SchwartzFunctions
noncomputable section
namespace ArtinAllFields.SphereSpectrum.ZetaOperator₂
open Ch ArtinAllFields.Cx Function Filter Topology
open scoped TensorProduct Classical Pointwise
variable {p N : ℕ} [Fact p.Prime] {K R W G : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [Group G] [MulSemiringAction G K]
  {X : Side p K} {S : Set (Pl K)} {π : Submodule R (GA K N → W)} {f : GA K N → W}

@[local simp] private theorem off_on (y : GA K N) : part Sᶜ (part S y) = 1 :=
  Units.ext (by simp [Lc.val_part, smul_smul, idem_mul, ← add_smul, add_comm (idem Sᶜ), idem_add_compl])

@[local simp] private theorem on_on (y : GA K N) : part S (part S y) = part S y := Units.ext (by simp [Lc.val_part, smul_smul, idem_mul])

private theorem on_mul_off (S : Set (Pl K)) (y : GA K N) : part S y * part Sᶜ y = y :=
  Units.ext (by simp [Lc.val_part, add_mul, mul_add, smul_smul, idem_mul, ← add_smul, add_comm (idem Sᶜ), idem_add_compl])

def cut (m : SmithTheory.Lat p N S) (f : GA K N → W) (a : GA K N) : W := if QuotientGroup.mk a = m then f a else 0

theorem isOpen_stab : IsOpen ((cong p K N).comap (part Sᶜ) : Set (GA K N)) := (isLv_congruence_group (p := p)).isOpen.preimage (Lc.continuous_part _)

theorem cut_mem (m : SmithTheory.Lat p N S) (h : f ∈ coef S (cong p K N) π) : cut m f ∈ coef S (cong p K N) π := by
  obtain ⟨a, b, c, C, k, z⟩ := h
  refine ⟨fun x => ?_, fun u hu x => ?_, ?_, C, k, fun x n => by simp [cut, z x n]⟩
  · have e (y : GA K N) : (QuotientGroup.mk (x * part S y) : SmithTheory.Lat p N S) = QuotientGroup.mk x := QuotientGroup.mk_mul_of_mem _ (by simp)
    simp only [cut, e]
    split_ifs
    exacts [a x, π.zero_mem]
  · rw [cut, cut, b u hu, QuotientGroup.mk_mul_of_mem _ (by simpa using (isLv_congruence_group (p := p)).part Sᶜ u hu)]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective m
  have t : Tendsto (fun x : GA K N => g⁻¹ * x * g) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [c, t ((isOpen_stab (p := p) (S := S)).mem_nhds (one_mem _))] with x e l y
  refine if_congr ?_ (e y) rfl
  rw [eq_comm, QuotientGroup.eq, eq_comm, QuotientGroup.eq, ← Subgroup.mul_mem_cancel_left _ l (y := g⁻¹ * y)]
  simp only [mul_assoc, mul_inv_cancel_left]

theorem exists_sum (h : f ∈ coef S (cong p K N) π) : ∃ s : Finset (SmithTheory.Lat p N S), ∑ m ∈ s, cut m f = f := by
  obtain ⟨C, k, z⟩ := h.2.2.2
  have : DiscreteTopology (SmithTheory.Lat p N S) := QuotientGroup.discreteTopology isOpen_stab
  have fin : (QuotientGroup.mk '' C : Set (SmithTheory.Lat p N S)).Finite := (k.image QuotientGroup.continuous_mk).finite_of_discrete
  refine ⟨fin.toFinset, funext fun a => ?_⟩
  simp only [Finset.sum_apply, cut, Finset.sum_ite_eq, Set.Finite.mem_toFinset, ite_eq_left_iff]
  exact fun n => (z a fun c => n ⟨_, c, QuotientGroup.eq.2 (by simp)⟩).symm

theorem isMean_cut [Mean p W] (m : SmithTheory.Lat p N S) : IsMean p (cut (W := W) m) := fun v => funext fun a => by
  simp only [cut, mean_apply]; split_ifs <;> simp

theorem isMean_zker_cut [Mean p W] [Algebra ℤ_[p] R] (ch : (p : R) = 0) {la : (Af K)ˣ → R} (ml : ∀ x, IsMean p fun w : W => la x • w) (m : SmithTheory.Lat p N S) :
    IsMean p fun f : GA K N → W => X.zetaKernel S (cong p K N) stdTest la (cut m f) := fun v => funext fun z => by
  obtain ⟨x, hx⟩ : ∃ x, ∀ y : GA K N ⧸ (cong p K N).map (part Sᶜ), idem S • y.out.val = idem S • (z.2 * z.1.val) → QuotientGroup.mk y.out = m → y = x := by
    by_contra! n
    obtain ⟨x, a, b, -⟩ := n default
    obtain ⟨y, c, e, ne⟩ := n x
    have : part S y.out = part S x.out := Units.ext (by simp only [Lc.val_part, mix, a, c])
    refine ne ?_
    rw [← y.out_eq', ← x.out_eq']
    refine QuotientGroup.eq.2 ⟨_, Subgroup.mem_comap.1 (QuotientGroup.eq.1 (e.trans b.symm)), ?_⟩
    conv_rhs => rw [← on_mul_off S (y.out⁻¹ * x.out)]
    simp [this]
  have e (f : GA K N → W) : X.zetaKernel S (cong p K N) stdTest la (cut m f) z = _ := finsum_eq_single _ x fun y ne =>
    ite_eq_right_iff.2 fun c => by rw [cut, if_neg fun e => ne (hx y c e), smul_zero]
  simp only [mean_apply, e, EquivariantOperator.orientation_eq_one₂ ch, mul_one, stdTest, cut]
  split_ifs <;> simp only [mul_one, mul_zero, zero_smul, smul_zero, mean_const]
  exact ml _ _

section
variable {Y Z M : Type} [Module (ZMod p) W] [AddCommGroup M] [Module (ZMod p) M] (𝒯 : Submodule (ZMod p) (Y → ZMod p))

def evT : M ⊗[ZMod p] 𝒯 →ₗ[ZMod p] Y → M := (TensorProduct.piScalarRightHom (ZMod p) (ZMod p) M Y).comp (𝒯.subtype.lTensor M)

@[simp] theorem evalTensor_tmul (a : M) (t y) : evT 𝒯 (a ⊗ₜ t) y = t.1 y • a := by simp [evT]

theorem evalTensor_injective : Injective (evT (M := M) 𝒯) := (injective_iff_map_eq_zero _).2 fun z e => by
  let b := Module.Free.chooseBasis (ZMod p) M
  have k (z : M ⊗[ZMod p] 𝒯) (i y) : (TensorProduct.equivFinsuppOfBasisLeft b z i).1 y = b.repr (evT 𝒯 z y) i := by
    induction z <;> simp_all [mul_comm]
  exact (TensorProduct.equivFinsuppOfBasisLeft b).injective (by ext i y; simp [k, e])

theorem isMean_evalTensor [Mean p M] [MeanClosed p (𝒯 : Set (Y → ZMod p))] : IsMean p (evT (M := M) 𝒯) :=
  .of_tmul _ fun v w => funext fun y => by simpa using IsMean₂.smul (fun k => (w k).1 y) v

theorem mem_range_evalTensor {g : Y → M} (fin : (Set.range g).Finite) (h : ∀ a ≠ 0, (g ⁻¹' {a}).indicator 1 ∈ 𝒯) : g ∈ (evT 𝒯).range := by
  have : g = ∑ a ∈ fin.toFinset, fun y => if g y = a then a else 0 := by ext y; simp
  rw [this]
  refine sum_mem fun a _ => ?_
  by_cases z : a = 0
  · exact ⟨0, by ext; simp [z]⟩
  · exact ⟨a ⊗ₜ ⟨_, h a z⟩, by ext; simp [Set.indicator_apply]⟩
end

end ArtinAllFields.SphereSpectrum.ZetaOperator₂
