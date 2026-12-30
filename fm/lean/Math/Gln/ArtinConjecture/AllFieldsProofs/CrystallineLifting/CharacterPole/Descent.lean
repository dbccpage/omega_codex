import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
open PadicHodge hiding io
open ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.CharacterPoleDescent
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ}

def tw (γ : Γ p) : BdRScalarExtension p →ₐ[ℤ_[p]] BdRScalarExtension p :=
  Algebra.TensorProduct.map (γ.toAlgHom.restrictScalars ℤ_[p]) (AlgHom.id ℤ_[p] (BdR p))

@[simp] theorem tw_tmul (γ : Γ p) (a : Qp p) (b : BdR p) : tw γ (a ⊗ₜ b) = γ a ⊗ₜ b := rfl

theorem tw_smul (γ : Γ p) (a : Qp p) (x : BdRScalarExtension p) : tw γ (a • x) = γ a • tw γ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u b => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem coefficientTwist_galois_comm (γ g : Γ p) (x : BdRScalarExtension p) : tw γ (ga g x) = ga g (tw γ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem component_coefficientTwist (γ t : Γ p) (x : BdRScalarExtension p) : cp t (tw γ x) = σD γ (cp (γ⁻¹ * t) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u b => rw [tw_tmul, component_tmul, component_tmul, map_mul, galois_al, ← PadicHodge.W.sD_mul, mul_inv_cancel_left]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tw_mem (γ : Γ p) {x : BdRScalarExtension p} (h : x ∈ ee p) : tw γ x ∈ ee p := by
  rw [mem_ee_iff_mem_span_frobeniusInvariants] at h ⊢
  obtain ⟨n, a, b, hb, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 h
  rw [map_sum]
  exact sum_mem fun i _ => by rw [tw_tmul]; exact tmul_mem _ (hb i)

theorem tw_cob {γ : Γ p} (g : Γ p) (h : γ (χ g : Qp p) = (χ g : Qp p)) (x : BdRScalarExtension p) :
    tw γ (cob χ g x) = cob χ g (tw γ x) := by
  rw [cob_apply, cob_apply, map_sub, tw_smul, coefficientTwist_galois_comm, h]

theorem ex_tw {γ : Γ p} {b : BdRScalarExtension p} {c : Γ p → Qp p} (h : ∀ g ∈ H, γ (χ g : Qp p) = (χ g : Qp p)) (e : IsBeCoboundary H χ b c) :
    IsBeCoboundary H χ (tw γ b) (fun g => γ (c g)) := by
  refine ex_iff.2 ⟨tw_mem γ e.1, fun g hg => ?_⟩
  rw [← tw_cob g (h g hg), ← (ex_iff.1 e).2 g hg, tw_smul, map_one]

theorem exists_coeffs (x : BdRScalarExtension p) :
    ∃ S : Set (Qp p), S.Finite ∧ x ∈ Submodule.span ℤ_[p] {z : BdRScalarExtension p | ∃ a ∈ S, ∃ b : BdR p, z = a ⊗ₜ b} := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, Set.finite_empty, zero_mem _⟩
  | tmul a b => exact ⟨{a}, Set.finite_singleton a, Submodule.subset_span ⟨a, rfl, b, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨S, fS, hS⟩ := hx
    obtain ⟨T, fT, hT⟩ := hy
    have m : ∀ {A B : Set (Qp p)}, A ⊆ B → {z : BdRScalarExtension p | ∃ a ∈ A, ∃ b : BdR p, z = a ⊗ₜ b} ⊆ {z : BdRScalarExtension p | ∃ a ∈ B, ∃ b : BdR p, z = a ⊗ₜ b} :=
      fun h z => by rintro ⟨a, ha, b, e⟩; exact ⟨a, h ha, b, e⟩
    exact ⟨S ∪ T, fS.union fT, add_mem (Submodule.span_mono (m Set.subset_union_left) hS) (Submodule.span_mono (m Set.subset_union_right) hT)⟩

theorem descend (K : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] K] (hH : H = K.fixingSubgroup)
    (hv : ∀ g ∈ H, (χ g : Qp p) ∈ K) {n : ℤ} {b : BdRScalarExtension p} {c : Γ p → Qp p} {Ω : ℂ_[p]} (P : Pole H χ 1 n b c Ω) :
    ∃ (b' : BdRScalarExtension p) (c' : Γ p → Qp p) (Ω' : ℂ_[p]), Pole H χ 1 n b' c' Ω' ∧
      b' ∈ Submodule.span ℤ_[p] {z : BdRScalarExtension p | ∃ a ∈ K, ∃ x : BdR p, z = a ⊗ₜ x} ∧ ∀ g ∈ H, c' g ∈ K := by
  classical
  subst hH
  obtain ⟨S, fS, hS⟩ := exists_coeffs b
  have := fS.to_subtype
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let L : IntermediateField ℚ_[p] (Qp p) := K ⊔ IntermediateField.adjoin ℚ_[p] S
  have SL : ∀ a ∈ S, a ∈ L := fun a ha =>
    (le_sup_right : _ ≤ L) (IntermediateField.subset_adjoin ℚ_[p] S ha)
  have le : L.fixingSubgroup ≤ K.fixingSubgroup := IntermediateField.fixingSubgroup_antitone le_sup_left
  let U : Subgroup (Γ p) := L.fixingSubgroup
  have oU : IsOpen (U : Set (Γ p)) := L.fixingSubgroup_isOpen
  have := U.quotient_finite_of_isOpen oU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let ι := K.fixingSubgroup ⧸ U.subgroupOf K.fixingSubgroup
  have : Fintype ι := Fintype.ofFinite ι
  let q : ι → Γ p := fun i => i.out.1
  have qH : ∀ i, q i ∈ K.fixingSubgroup := fun i => i.out.2
  have fixK : ∀ g ∈ K.fixingSubgroup, ∀ a ∈ K, g a = a := fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg
  have fixU : ∀ g ∈ U, ∀ a ∈ L, g a = a := fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg
  have memK : ∀ x : Qp p, (∀ g ∈ K.fixingSubgroup, g x = x) → x ∈ K := fun x h =>
    (InfiniteGalois.fixedField_fixingSubgroup K).le fun g => h g g.2
  have hv' : ∀ (i : ι) (g : Γ p), g ∈ K.fixingSubgroup → q i (χ g : Qp p) = (χ g : Qp p) :=
    fun i g hg => fixK _ (qH i) _ (hv g hg)
  have trK : ∀ a ∈ L, (∑ i, q i a) ∈ K := fun a ha => memK _ fun g hg => by
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨g, hg⟩ : K.fixingSubgroup)) _ _ fun i => ?_
    obtain ⟨j, hj⟩ : ∃ j : ι, j = (⟨g, hg⟩ : K.fixingSubgroup) • i := ⟨_, rfl⟩
    have hu : (q j)⁻¹ * (g * q i) ∈ U := by
      have : ((j.out : K.fixingSubgroup) : ι) = ((⟨g, hg⟩ * i.out : K.fixingSubgroup) : ι) := by
        rw [QuotientGroup.out_eq', hj]
        conv_lhs => rw [← QuotientGroup.out_eq' i]
        rfl
      exact (QuotientGroup.eq.1 this : _)
    have := congrArg (q j) (fixU _ hu a ha)
    rw [MulAction.toPerm_apply, ← hj]
    simpa [← AlgEquiv.mul_apply] using this
  have ld : ∀ i : ι, ∃ Θ : ℂ_[p], Θ ≠ 0 ∧ HasLeadingTerm₂ n (cp 1 (tw (q i) b)) Θ := fun i => by
    have hm : (q i)⁻¹ ∈ K.fixingSubgroup := inv_mem (qH i)
    have P' := (P.mul hm).ld
    rw [one_mul, component_smul] at P'
    have h1 := P'.smul (((χ (q i)⁻¹)⁻¹ : (Qp p)ˣ) : Qp p)
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h1
    refine ⟨_, ?_, (component_coefficientTwist (q i) 1 b).symm ▸ (mul_one ((q i)⁻¹)).symm ▸ h1.σ (q i)⟩
    refine mul_ne_zero ((map_ne_zero _).2 (zpow_ne_zero _ (Units.ne_zero _))) ((map_ne_zero _).2
      (mul_ne_zero ((map_ne_zero _).2 (Units.ne_zero _)) P.ne))
  choose Θ Θ0 hΘ using ld
  let ψ : ι → (L →* ℂ_[p]) := fun i => ((toPadicComplex₂ (p := p)).toMonoidHom.comp (q i).toAlgHom.toRingHom.toMonoidHom).comp
    (L.val.toRingHom.toMonoidHom)
  have ψinj : Function.Injective ψ := fun i j e => by
    have : (q i)⁻¹ * q j ∈ U := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => by
      have h2 : q i a = q j a := (toPadicComplex₂ (p := p)).injective (DFunLike.congr_fun e ⟨a, ha⟩)
      rw [AlgEquiv.mul_apply, ← h2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' j]
    exact QuotientGroup.eq.2 this
  obtain ⟨d, hd⟩ : ∃ d : L, (∑ i, toPadicComplex₂ (q i d.1) * Θ i) ≠ 0 := by
    by_contra! h
    have li := (linearIndependent_monoidHom L ℂ_[p]).comp ψ ψinj
    have := Fintype.linearIndependent_iff.1 li Θ (funext fun l => by
      simpa [ψ, Finset.sum_apply, mul_comm] using h l)
    exact Θ0 ((1 : K.fixingSubgroup) : ι) (this _)
  let b' : BdRScalarExtension p := ∑ i, q i d.1 • tw (q i) b
  let c' : Γ p → Qp p := ∑ i, q i d.1 • fun g => q i (c g)
  have e' : IsBeCoboundary K.fixingSubgroup χ b' c' := IsBeCoboundary.sum fun i => (ex_tw (hv' i) P.ex).smul _
  have key : ∀ x ∈ Submodule.span ℤ_[p] {z : BdRScalarExtension p | ∃ a ∈ S, ∃ y : BdR p, z = a ⊗ₜ y},
      (∑ i, q i d.1 • tw (q i) x) ∈ Submodule.span ℤ_[p] {z : BdRScalarExtension p | ∃ a ∈ K, ∃ y : BdR p, z = a ⊗ₜ y} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, y, rfl⟩ := hz
      refine Submodule.subset_span ⟨∑ i, q i (d.1 * a), trK _ (mul_mem d.2 (SL a ha)), y, ?_⟩
      simp only [tw_tmul, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, TensorProduct.sum_tmul]
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add, smul_add, Finset.sum_add_distrib] using add_mem hx hy
    | smul r x _ hx => simpa only [map_smul, smul_comm _ r, ← Finset.smul_sum] using Submodule.smul_mem _ r hx
  have bK := key b hS
  refine ⟨b', c', ∑ i, toPadicComplex₂ (q i d.1) * Θ i, ⟨e', P.neg, ?_, hd, fun t ht => ?_⟩, bK, fun g hg => memK _ fun γ hγ => ?_⟩
  · have : ∀ s : Finset ι, HasLeadingTerm₂ n (cp 1 (∑ i ∈ s, q i d.1 • tw (q i) b)) (∑ i ∈ s, toPadicComplex₂ (q i d.1) * Θ i) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using hasLeadingTerm_zero
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, component_smul]; exact ((hΘ i).smul _).add ih
    exact this _
  · rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [component_smul, component_coefficientTwist]
    refine fil_smul _ (fil_σ _ (P.only _ fun h => ht ?_))
    rw [inv_one, one_mul] at h ⊢
    exact (Subgroup.mul_mem_cancel_left _ (inv_mem (qH i))).1 h
  · have fb : ∀ x ∈ Submodule.span ℤ_[p] {z : BdRScalarExtension p | ∃ a ∈ K, ∃ y : BdR p, z = a ⊗ₜ y}, tw γ x = x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem z hz => obtain ⟨a, ha, y, rfl⟩ := hz; rw [tw_tmul, fixK γ hγ a ha]
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | smul r x _ hx => rw [map_smul, hx]
    have h1 := (ex_iff.1 e').2 g hg
    have h2 := congrArg (tw γ) h1
    rw [tw_smul, map_one, tw_cob g (fixK γ hγ _ (hv g hg)), fb b' bK, ← h1] at h2
    exact al.injective (by simpa using congrArg (cp 1) h2)

end ArtinAllFieldsProofs.CharacterPoleDescent
