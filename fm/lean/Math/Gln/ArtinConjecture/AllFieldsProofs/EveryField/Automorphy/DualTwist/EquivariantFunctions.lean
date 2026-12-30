import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.AlgebraicCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.DualTwistP4
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc Matrix

structure Ext (p N d : ℕ) {E : CharactersWithLocalConditions.Fld} [NumberField E] (T : Set (Pl E)) (J : Subgroup (GA E N)) (W : Rep.{0} ℂ J) where
  b : Module.Basis (Fin d) ℂ W
  Φ : GA E N →* Matrix (Fin d) (Fin d) ℂ
  hpart : ∀ g, Φ (part T g) = Φ g
  hj : ∀ j : J, Φ j = LinearMap.toMatrix b b (W.ρ j)
  hp : NeZero p
  hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J

variable {p N d : ℕ} {E : CharactersWithLocalConditions.Fld} [NumberField E] (X : Side p E) {T : Set (Pl E)} {J : Subgroup (GA E N)}
  {W : Rep.{0} ℂ J}

variable (p T J) in
def StabilisingGroup : Subgroup (GA E N) := J.comap (part T) ⊓ (cong p E N).comap (part Tᶜ)

theorem mem_Hs {g : GA E N} : g ∈ StabilisingGroup p T J ↔ part T g ∈ J ∧ part Tᶜ g ∈ cong p E N := Iff.rfl

theorem Hs_eq (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) : J ⊔ (cong p E N).map (part Tᶜ) = StabilisingGroup p T J := by
  refine le_antisymm (sup_le (fun j hj => ?_) ?_) fun g hg => ?_
  · refine mem_Hs.2 ⟨(hJ.at_ j hj).symm ▸ hj, ?_⟩
    have h1 : part Tᶜ j = 1 := by rw [← hJ.at_ j hj, part_part]; ext a b : 2; simp
    rw [h1]; exact one_mem _
  · rintro _ ⟨u, hu, rfl⟩
    have h1 : part T (part Tᶜ u) = 1 := by rw [part_part]; ext a b : 2; simp
    refine mem_Hs.2 ⟨h1 ▸ one_mem _, ?_⟩
    rw [part_part, Set.inter_self]
    exact part_mem_cong _ hu
  · rw [← part_mul_compl (T := T) g]
    exact mul_mem (Subgroup.mem_sup_left (mem_Hs.1 hg).1) (Subgroup.mem_sup_right ⟨_, (mem_Hs.1 hg).2, by rw [part_part, Set.inter_self]⟩)

theorem isOpen_Hs [NeZero p] (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) : IsOpen (StabilisingGroup p T J : Set (GA E N)) :=
  hJ.isOpen.inter (isOpen_cong.preimage (continuous_part _))

theorem level_eq_triv_map_levelSubgroup (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) : CohomologyComparison.dualTwistLevel X T J = ArithmeticGroupCohomology.Level.triv ℂ ((StabilisingGroup p T J).map X.nat) := by
  rw [CohomologyComparison.dualTwistLevel, Hs_eq hJ]

variable (D : Ext p N d T J W)

theorem Ext.phi_mem {h : GA E N} (hh : h ∈ StabilisingGroup p T J) :
    D.Φ h = LinearMap.toMatrix D.b D.b (W.ρ ⟨part T h, (mem_Hs.1 hh).1⟩) := by
  rw [← D.hj, D.hpart]

theorem Ext.coord {j : J} (w : W) : D.b.equivFun (W.ρ j w) = D.Φ j *ᵥ D.b.equivFun w := by
  rw [D.hj]
  exact (LinearMap.toMatrix_mulVec_repr D.b D.b (W.ρ j) w).symm

theorem Ext.law {f : GA E N → W} (hf : f ∈ compactIndMaximalTame p E N T J W) (g : GA E N) {h : GA E N} (hh : h ∈ StabilisingGroup p T J) :
    D.b.equivFun (f (g * h)) = D.Φ h⁻¹ *ᵥ D.b.equivFun (f g) := by
  have := hf.1 (h, ⟨part T h, (mem_Hs.1 hh).1⟩, 1) ⟨rfl, (mem_Hs.1 hh).2, rfl⟩ g
  rw [one_smul] at this
  conv_rhs => rw [← this, D.coord, D.hpart, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]

def Ext.cosetDeltaFun (x : GA E N) (u : Fin d → ℂ) : GA E N → W :=
  fun a => if x⁻¹ * a ∈ StabilisingGroup p T J then D.b.equivFun.symm (D.Φ (x⁻¹ * a)⁻¹ *ᵥ u) else 0

theorem Ext.cosetDeltaFun_mem_compactIndMaximalTame (x : GA E N) (u : Fin d → ℂ) : D.cosetDeltaFun x u ∈ compactIndMaximalTame p E N T J W := by
  refine ⟨?_, {x}, isCompact_singleton, fun g hg => ?_⟩
  · rintro ⟨h, j, r⟩ ⟨h1, h2, rfl⟩ g
    have hh : h ∈ StabilisingGroup p T J := mem_Hs.2 ⟨(congrArg (· ∈ J) h1).mpr j.2, h2⟩
    rw [one_smul]
    apply D.b.equivFun.injective
    rw [D.coord, show D.Φ (j : GA E N) = D.Φ h by rw [← D.hpart h]; exact congrArg D.Φ h1.symm]
    have iff : x⁻¹ * (g * h) ∈ StabilisingGroup p T J ↔ x⁻¹ * g ∈ StabilisingGroup p T J := by rw [← mul_assoc, Subgroup.mul_mem_cancel_right _ hh]
    simp only [Ext.cosetDeltaFun, iff]
    split_ifs
    · rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mulVec_mulVec, ← map_mul]
      congr 2
      group
    · simp
  · by_cases h : x⁻¹ * g ∈ StabilisingGroup p T J
    · have m := inv_mem h
      exact absurd (show g * (x⁻¹ * g)⁻¹ ∈ ({x} : Set (GA E N)) by simp)
        (hg ((x⁻¹ * g)⁻¹, ⟨part T (x⁻¹ * g)⁻¹, (mem_Hs.1 m).1⟩, 1) ⟨rfl, (mem_Hs.1 m).2, rfl⟩)
    · simp [Ext.cosetDeltaFun, h]

def Ext.dlt (x : GA E N) : (Fin d → ℂ) →ₗ[ℂ] compactIndMaximalTame p E N T J W where
  toFun u := ⟨D.cosetDeltaFun x u, D.cosetDeltaFun_mem_compactIndMaximalTame x u⟩
  map_add' u v := Subtype.ext (funext fun a => by
    show D.cosetDeltaFun x _ a = D.cosetDeltaFun x u a + D.cosetDeltaFun x v a
    simp only [Ext.cosetDeltaFun]; split_ifs <;> simp [mulVec_add, add_smul, Finset.sum_add_distrib])
  map_smul' r u := Subtype.ext (funext fun a => by
    show D.cosetDeltaFun x _ a = r • D.cosetDeltaFun x u a
    simp only [Ext.cosetDeltaFun]; split_ifs <;> simp [mulVec_smul])

theorem Ext.cosetDelta_apply (x : GA E N) (u : Fin d → ℂ) (a : GA E N) :
    (D.dlt x u : GA E N → W) a = if x⁻¹ * a ∈ StabilisingGroup p T J then D.b.equivFun.symm (D.Φ (x⁻¹ * a)⁻¹ *ᵥ u) else 0 := rfl

theorem Ext.cosetDelta_mul_of_mem (x : GA E N) {h : GA E N} (hh : h ∈ StabilisingGroup p T J) (u : Fin d → ℂ) :
    D.dlt (x * h) u = D.dlt x (D.Φ h *ᵥ u) := by
  refine Subtype.ext (funext fun a => ?_)
  have iff : (x * h)⁻¹ * a ∈ StabilisingGroup p T J ↔ x⁻¹ * a ∈ StabilisingGroup p T J := by
    rw [_root_.mul_inv_rev, mul_assoc, Subgroup.mul_mem_cancel_left _ (inv_mem hh)]
  simp only [Ext.cosetDelta_apply, iff, mulVec_mulVec, ← map_mul]
  split_ifs
  · congr 3
    group
  · rfl

theorem Ext.rho_cosetDelta (γ : GeneralLinearOver E N) (x : GA E N) (u : Fin d → ℂ) :
    (X.sys (compactIndMaximalTame p E N T J W) ∅).ρ γ (D.dlt x u : GA E N → W) = (D.dlt (X.emb γ * x) u : GA E N → W) := by
  funext a
  simp only [Side.sys_ρ, Ext.cosetDelta_apply, _root_.mul_inv_rev, mul_assoc]

abbrev Ext.TwistedContragredientOfDatum : GA E N →* Matrix (Fin d) (Fin d) ℂ := DualTwistP4.TwistedContragredient X D.Φ

def Ext.val (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) (x : GA E N) : Fin d → ℂ := fun a => c (D.dlt x (Pi.single a 1))

theorem Ext.val_dot (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) (x : GA E N) (u : Fin d → ℂ) :
    c (D.dlt x u) = D.val c x ⬝ᵥ u := by
  conv_lhs => rw [pi_eq_sum_univ' u, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem Ext.val_mul (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) (x : GA E N) {h : GA E N} (hh : h ∈ StabilisingGroup p T J) :
    D.val c (x * h) = (D.Φ h)ᵀ *ᵥ D.val c x := by
  funext a
  show c (D.dlt (x * h) _) = _
  rw [D.cosetDelta_mul_of_mem x hh, D.val_dot, mulVec_single_one, mulVec, dotProduct_comm]
  rfl

theorem pi0_nat (x : GA E N) : D.TwistedContragredientOfDatum X (X.nat x) = (D.Φ x⁻¹)ᵀ := by
  show (D.Φ (X.nat (X.nat x))⁻¹)ᵀ = _
  rw [X.nat_nat]

def Ext.toFn (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) : ArithmeticGroupCohomology.Level.sub (Fin d → ℂ) (CohomologyComparison.dualTwistLevel X T J) :=
  ⟨fun g => D.TwistedContragredientOfDatum X g *ᵥ D.val c (X.nat g), by
    rw [level_eq_triv_map_levelSubgroup X D.hJ]
    rintro ⟨_, h, hh, rfl⟩ g
    show D.TwistedContragredientOfDatum X (g * X.nat h) *ᵥ D.val c (X.nat (g * X.nat h)) = (1 : ℂ) • _
    rw [one_smul, map_mul X.nat, X.nat_nat, D.val_mul c _ hh, map_mul, pi0_nat, mulVec_mulVec, mul_assoc, ← transpose_mul,
      ← map_mul, mul_inv_cancel, map_one, transpose_one, mul_one]⟩

theorem sub_law {F : GA E N → Fin d → ℂ} (hF : F ∈ ArithmeticGroupCohomology.Level.sub (Fin d → ℂ) (CohomologyComparison.dualTwistLevel X T J)) (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J)
    (g : GA E N) {h : GA E N} (hh : h ∈ StabilisingGroup p T J) : F (g * X.nat h) = F g := by
  rw [level_eq_triv_map_levelSubgroup X hJ] at hF
  exact (hF ⟨_, h, hh, rfl⟩ g).trans (one_smul ℂ _)

def Ext.term (F : GA E N → Fin d → ℂ) (φ : GA E N → W) (x : GA E N) : ℂ :=
  ((D.Φ x)ᵀ *ᵥ F (X.nat x)) ⬝ᵥ D.b.equivFun (φ x)

include D in
theorem Ext.supp_finite {φ : GA E N → W} (hφ : φ ∈ compactIndMaximalTame p E N T J W) :
    {q : GA E N ⧸ StabilisingGroup p T J | φ q.out ≠ 0}.Finite := by
  have := D.hp
  have : DiscreteTopology (GA E N ⧸ StabilisingGroup p T J) := QuotientGroup.discreteTopology (isOpen_Hs D.hJ)
  obtain ⟨C, hC, h⟩ := hφ.2
  refine ((hC.image (continuous_quotient_mk' : Continuous (QuotientGroup.mk : GA E N → GA E N ⧸ StabilisingGroup p T J))).finite_of_discrete).subset
    fun q hq => ?_
  by_contra hn
  refine hq (h _ fun b hb hm => hn ⟨_, hm, ?_⟩)
  show ((q.out * b.1 : GA E N) : GA E N ⧸ StabilisingGroup p T J) = q
  rw [QuotientGroup.mk_mul_of_mem _ (mem_Hs.2 ⟨(congrArg (· ∈ J) hb.1).mpr b.2.1.2, hb.2.1⟩)]
  exact Quotient.out_eq q

def Ext.ofFn (F : GA E N → Fin d → ℂ) : Module.Dual ℂ (compactIndMaximalTame p E N T J W) where
  toFun φ := ∑ᶠ q : GA E N ⧸ StabilisingGroup p T J, D.term X F φ.1 q.out
  map_add' φ ψ := by
    rw [← finsum_add_distrib ((D.supp_finite φ.2).subset fun q hq h => hq (by simp [Ext.term, h]))
      ((D.supp_finite ψ.2).subset fun q hq h => hq (by simp [Ext.term, h]))]
    exact finsum_congr fun q => by simp [Ext.term, dotProduct_add]
  map_smul' r φ := by
    rw [RingHom.id_apply, smul_finsum]
    exact finsum_congr fun q => by simp [Ext.term, dotProduct_smul]

theorem Ext.toFn_ofFn (F : ArithmeticGroupCohomology.Level.sub (Fin d → ℂ) (CohomologyComparison.dualTwistLevel X T J)) : D.toFn X (D.ofFn X F.1) = F := by
  have key : ∀ x, D.val (D.ofFn X F.1) x = (D.Φ x)ᵀ *ᵥ F.1 (X.nat x) := fun x => by
    funext a
    show ∑ᶠ q : GA E N ⧸ StabilisingGroup p T J, D.term X F.1 (D.dlt x (Pi.single a 1)) q.out = _
    rw [finsum_eq_single _ (x : GA E N ⧸ StabilisingGroup p T J) fun q hq => ?_]
    · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (StabilisingGroup p T J) x
      rw [e, Ext.term, D.cosetDelta_apply, inv_mul_cancel_left, if_pos h.2, LinearEquiv.apply_symm_apply, map_mul X.nat,
        sub_law X F.2 D.hJ _ h.2, map_mul, transpose_mul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        mulVec_mulVec, ← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one, one_mulVec, dotProduct_single, mul_one]
    · rw [Ext.term, D.cosetDelta_apply, if_neg fun h => hq ((QuotientGroup.eq.2 h).trans (Quotient.out_eq q)).symm]
      simp
  refine Subtype.ext (funext fun g => ?_)
  show D.TwistedContragredientOfDatum X g *ᵥ D.val _ (X.nat g) = _
  rw [key, X.nat_nat, mulVec_mulVec]
  show ((D.Φ (X.nat g)⁻¹)ᵀ * (D.Φ (X.nat g))ᵀ) *ᵥ _ = _
  rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one, one_mulVec]

theorem Ext.eq_sum_cosetDelta (φ : compactIndMaximalTame p E N T J W) :
    φ = ∑ q ∈ (D.supp_finite φ.2).toFinset, D.dlt q.out (D.b.equivFun (φ.1 q.out)) := by
  refine Subtype.ext (funext fun a => D.b.equivFun.injective ?_)
  rw [Submodule.coe_sum, Finset.sum_apply, map_sum, Finset.sum_eq_single (a : GA E N ⧸ StabilisingGroup p T J)]
  · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (StabilisingGroup p T J) a
    have m : (a * h.1)⁻¹ * a = h.1⁻¹ := by group
    rw [e, D.cosetDelta_apply, m, if_pos (inv_mem h.2), LinearEquiv.apply_symm_apply, inv_inv, D.law φ.2 a h.2,
      mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  · intro q _ hq
    rw [D.cosetDelta_apply, if_neg fun h => hq (((Quotient.out_eq q).symm.trans (QuotientGroup.eq.2 h))), map_zero]
  · intro hq
    rw [show φ.1 (a : GA E N ⧸ StabilisingGroup p T J).out = 0 by simpa using hq]
    simp

theorem Ext.ofFn_toFn (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) : D.ofFn X (D.toFn X c).1 = c := by
  refine LinearMap.ext fun φ => ?_
  show ∑ᶠ q : GA E N ⧸ StabilisingGroup p T J, D.term X (D.toFn X c).1 φ.1 q.out = c φ
  have hs := D.supp_finite φ.2
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset) fun q hq => hs.mem_toFinset.2 fun h => hq (by simp [Ext.term, h])]
  have e : φ = ∑ q ∈ hs.toFinset, D.dlt q.out (D.b.equivFun (φ.1 q.out)) := D.eq_sum_cosetDelta φ
  conv_rhs => rw [e, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [D.val_dot, Ext.term]
  congr 1
  show (D.Φ q.out)ᵀ *ᵥ (D.TwistedContragredientOfDatum X (X.nat q.out) *ᵥ D.val c (X.nat (X.nat q.out))) = _
  rw [pi0_nat, X.nat_nat, mulVec_mulVec, ← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one, one_mulVec]

def Ext.iso : Module.Dual ℂ (compactIndMaximalTame p E N T J W) ≃+ ArithmeticGroupCohomology.Level.sub (Fin d → ℂ) (CohomologyComparison.dualTwistLevel X T J) where
  toFun := D.toFn X
  invFun F := D.ofFn X F.1
  left_inv := D.ofFn_toFn X
  right_inv := D.toFn_ofFn X
  map_add' c c' := Subtype.ext (funext fun g => mulVec_add (D.TwistedContragredientOfDatum X g) (D.val c (X.nat g)) (D.val c' (X.nat g)))

end ArtinAllFieldsProofs.EfAuto.DualTwistP4
