import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.FoxDerivatives
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.UniversalCocycleFamily
open FoxDerivatives
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : Type} [Fintype d]
def CocyclesVanishingOn (κ : Γ → Matrix d d (PadicAlgCl l)) (I : Set Γ) : Submodule (PadicAlgCl l) (Γ → d → PadicAlgCl l) where
  carrier := {z | Continuous z ∧ (∀ g ∈ I, z g = 0) ∧ ∀ g h, z (g * h) = z g + κ g *ᵥ z h}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun g hg => by simp [ha.2.1 g hg, hb.2.1 g hg], fun g h => by
    simp only [Pi.add_apply, ha.2.2, hb.2.2, mulVec_add]; abel⟩
  smul_mem' := fun c a ha => ⟨ha.1.const_smul c, fun g hg => by simp [ha.2.1 g hg], fun g h => by
    simp only [Pi.smul_apply, ha.2.2, mulVec_smul, smul_add]⟩
variable (l) in
def Fam (O : Type) {Λ J : Type} [CommRing O] [Algebra O (PadicAlgCl l)] [Ring Λ] [Algebra O Λ] [Fintype J] (κ : Γ → Λ) (I : Set Γ) (ξ : J → Γ → Λ) (y : J → Γ) : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : Λ →ₐ[O] Matrix d d (PadicAlgCl l)), (∀ j w, (fun g => ρ (ξ j g) *ᵥ w) ∈ CocyclesVanishingOn (fun g => ρ (κ g)) I) ∧
    ∀ z ∈ CocyclesVanishingOn (fun g => ρ (κ g)) I, ∀ g, z g = ∑ j, ρ (ξ j g) *ᵥ z (y j)
variable [IsTopologicalGroup Γ] {P J : Type} [Group P] [Finite P] [Fintype J] {I : Set Γ}
theorem zero [CompactSpace Γ] [DecidableEq d] {x : J → Γ} (h : FrI l I x) (hP : IsPGroup l P) (π : Γ →* P) (ho : IsOpen (π.ker : Set Γ)) (hI : ∀ g ∈ I, π g = 1)
    (σ : P →* Matrix d d (PadicAlgCl l)) (z) (hz : z ∈ CocyclesVanishingOn (fun g => σ (π g)) I) (hx : ∀ j, z (x j) = 0) (g : Γ) : z g = 0 := by
  ext i
  rw [Pi.zero_apply, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let B : AddSubgroup (d → PadicAlgCl l) :=
    { carrier := {w | ∀ p i, ‖(σ p *ᵥ w) i‖ < ε}
      zero_mem' := fun p i => by simpa using hε
      add_mem' := fun {a b} ha hb p i => by
        rw [mulVec_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (ha p i) (hb p i))
      neg_mem' := fun {a} ha p i => by rw [mulVec_neg, Pi.neg_apply, norm_neg]; exact ha p i }
  have hB : IsOpen (B : Set (d → PadicAlgCl l)) := by
    show IsOpen {w | ∀ p i, ‖(σ p *ᵥ w) i‖ < ε}
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun i => isOpen_lt
      ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).norm continuous_const
  have := uniq h hP π ho hI (fun p => (σ p).mulVecLin.toAddMonoidHom) (by simp) B
    (fun p v hv q i => by have := hv (q * p) i; simpa using this) (fun v => ?_) z hz.2.2 (hB.preimage hz.1)
    (fun g hg => by rw [hz.2.1 g hg]; exact B.zero_mem) (fun j => by rw [hx]; exact B.zero_mem) g 1 i
  · simpa using this.le
  have h1 : ‖(l : PadicAlgCl l)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), norm_algebraMap']; exact Padic.norm_p_lt_one
  have h2 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).smul_const v
  rw [zero_smul] at h2
  obtain ⟨n, hn⟩ := (h2.eventually (hB.mem_nhds B.zero_mem)).exists
  exact ⟨n, by rw [← Nat.cast_smul_eq_nsmul (PadicAlgCl l), Nat.cast_pow]; exact hn⟩
variable {O : Type} [CommRing O] [Algebra O (PadicAlgCl l)]
theorem sm {κ : Γ → Matrix d d (PadicAlgCl l)} (c : O) {z} (h : z ∈ CocyclesVanishingOn κ I) : (fun g => c • z g) ∈ CocyclesVanishingOn κ I :=
  Submodule.smul_of_tower_mem _ c h
theorem exists_cocycle_family_of_open_ker [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [CompactSpace Γ] {x : J → Γ} (h : FrI l I x) (hP : IsPGroup l P) (π : Γ →* P)
    (ho : IsOpen (π.ker : Set Γ)) (hI : ∀ g ∈ I, π g = 1) : ∃ ξ, Fam l O (fun g => MonoidAlgebra.of O P (π g)) I ξ x := by
  have := Fintype.ofFinite P
  choose z z1 z2 z3 z4 using fun j : J => exists_continuous_fox_cocycle h hP π ho hI fun i q => if i = j ∧ q = 1 then 1 else 0
  refine ⟨fun j g => ∑ q, algebraMap ℤ_[l] O (z j g q) • MonoidAlgebra.of O P q, fun d _ _ ρ => ?_⟩
  have e : ∀ j g w, ρ (∑ q, algebraMap ℤ_[l] O (z j g q) • MonoidAlgebra.of O P q) *ᵥ w =
      ∑ q, algebraMap ℤ_[l] (PadicAlgCl l) (z j g q) • ρ (MonoidAlgebra.of O P q) *ᵥ w := fun j g w => by
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec]
    exact Finset.sum_congr rfl fun q _ => by rw [IsScalarTower.algebraMap_apply ℤ_[l] O (PadicAlgCl l), algebraMap_smul (PadicAlgCl l)]
  have hc : Continuous (algebraMap ℤ_[l] (PadicAlgCl l)) := by
    have : ⇑(algebraMap ℤ_[l] (PadicAlgCl l)) = algebraMap ℚ_[l] (PadicAlgCl l) ∘ Subtype.val := rfl
    rw [this]; exact (continuous_algebraMap _ _).comp continuous_subtype_val
  have h1 : ∀ j w, (fun g => ρ (∑ q, algebraMap ℤ_[l] O (z j g q) • MonoidAlgebra.of O P q) *ᵥ w) ∈
      CocyclesVanishingOn (fun g => ρ (MonoidAlgebra.of O P (π g))) I := fun j w => by
    simp only [e]
    refine ⟨continuous_finset_sum _ fun q _ => (hc.comp ((continuous_apply q).comp (z1 j))).smul continuous_const,
      fun g hg => by simp [z3 j g hg], fun g k => ?_⟩
    simp only [z2, map_add, add_smul, Finset.sum_add_distrib, mulVec_sum, mulVec_smul, mulVec_mulVec, ← map_mul]
    congr 1
    exact (Fintype.sum_equiv (Equiv.mulLeft (π g)) _ _ fun q => by simp).symm
  refine ⟨h1, fun a ha g => ?_⟩
  have := zero h hP π ho hI (ρ.toMonoidHom.comp (MonoidAlgebra.of O P)) _
    (Submodule.sub_mem _ ha (Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => h1 j (a (x j)))) (fun i => ?_) g
  · rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero] at this; exact this
  rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero]
  simp only [e]
  simp only [z4]
  simp [ite_and, apply_ite, ← MonoidAlgebra.one_def]
def tt (N : Subgroup Γ) [N.Normal] (g : Γ) (q : Γ ⧸ N) : N :=
  ⟨((g : Γ ⧸ N) * q).out⁻¹ * (g * q.out), QuotientGroup.eq.1 (by simp)⟩
theorem exists_cocycle_family_of_subgroup {Λ : Type} [Ring Λ] [Algebra O Λ] (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] (ho : IsOpen (N : Set Γ)) (hI : I ⊆ N)
    (hI' : ∀ g ∈ I, ∀ h, h⁻¹ * (g * h) ∈ I) (κ : Γ →* Λ) (hκ : IsLocallyConstant κ) (κI : ∀ g ∈ I, κ g = 1) (c : O) (hc : c * Fintype.card (Γ ⧸ N) = 1)
    (ξ : J → N → Λ) (x : J → N) (h : Fam l O (fun g : N => κ g) (Subtype.val ⁻¹' I) ξ x) :
    ∃ (ξ : J ⊕ (Γ ⧸ N) → Γ → Λ) (y : _), Fam l O κ I ξ y := by
  refine ⟨Sum.elim (fun j g => c • ∑ q : Γ ⧸ N, κ ((g : Γ ⧸ N) * q).out * ξ j (tt N g q)) (fun _ g => c • (1 - κ g)),
    Sum.elim (fun j => x j) (fun q => q.out), fun d _ _ ρ => ⟨?_, fun z hz g => ?_⟩⟩
  · have hl : ∀ q : Γ ⧸ N, IsLocallyConstant fun g : Γ => ((g : Γ ⧸ N) * q).out := fun q =>
      (lc (QuotientGroup.mk' N) (by rwa [QuotientGroup.ker_mk'])).comp fun a => (a * q).out
    rintro (j | q) w
    · obtain ⟨a1, a2, a3⟩ := (h d ρ).1 j w
      simp only [Sum.elim_inl, map_smul, smul_mulVec, map_sum, map_mul, sum_mulVec, ← mulVec_mulVec]
      refine sm c ⟨continuous_finsetSum _ fun q _ => ?_, fun g hg => Finset.sum_eq_zero fun q _ => ?_, fun g k => ?_⟩
      · refine ((hl q).comp fun a => ρ (κ a)).continuous.matrix_mulVec (a1.comp (Continuous.subtype_mk ?_ _))
        exact (hl q).continuous.inv.mul (by fun_prop)
      · have := a2 (tt N g q) (by
          show _ * _ ∈ I
          rw [(QuotientGroup.eq_one_iff _).2 (hI hg), one_mul]; exact hI' g hg _)
        simp only at this
        rw [this, mulVec_zero]
      · have e : ∀ q, tt N (g * k) q = tt N g (k * q) * tt N k q := fun q => Subtype.ext (by simp [tt, mul_assoc])
        simp only at a3
        simp only [e, a3, mulVec_add, Finset.sum_add_distrib, mulVec_sum]
        congr 1
        · exact Fintype.sum_equiv (Equiv.mulLeft (k : Γ ⧸ N)) _ _ fun q => by simp [mul_assoc]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [mulVec_mulVec, mulVec_mulVec _ (ρ (κ g)), ← map_mul, ← map_mul, ← map_mul, ← map_mul]
          simp [tt, mul_assoc]
    · simp only [Sum.elim_inr, map_smul, smul_mulVec]
      refine sm c ⟨(hκ.comp fun a => ρ (1 - a) *ᵥ w).continuous, fun g hg => by simp [κI g hg], fun g k => ?_⟩
      simp [sub_mulVec, mulVec_sub, mul_sub]
  · have hr := (h d ρ).2 (fun a => z a) ⟨hz.1.comp continuous_subtype_val, fun a ha => hz.2.1 _ ha, fun a b => hz.2.2 _ _⟩
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_smul, smul_mulVec, map_sum, map_mul, sum_mulVec, ← mulVec_mulVec,
      ← Finset.smul_sum, ← smul_add]
    rw [Finset.sum_comm]
    simp only [← mulVec_sum, ← hr]
    have e : ∀ q : Γ ⧸ N, ρ (κ ((g : Γ ⧸ N) * q).out) *ᵥ z (tt N g q) = z g + ρ (κ g) *ᵥ z q.out - z ((g : Γ ⧸ N) * q).out := fun q => by
      rw [eq_sub_iff_add_eq', ← hz.2.2, ← hz.2.2]; simp [tt]
    have e2 : ∑ q : Γ ⧸ N, z ((g : Γ ⧸ N) * q).out = ∑ q : Γ ⧸ N, z q.out := Fintype.sum_equiv (Equiv.mulLeft (g : Γ ⧸ N)) _ _ fun q => rfl
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, ← mulVec_sum, map_sub, map_one, sub_mulVec, one_mulVec]
    rw [sub_add_sub_cancel, add_sub_cancel_right, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul O, smul_smul, hc, one_smul]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.UniversalCocycleFamily
