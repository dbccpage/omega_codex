import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.Averaging

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Multiplicative Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
theorem s2_mul (g h : G0 p) : ch (g * h) = ch g * ch h := congrArg Units.val (map_mul (cyclotomicCharacter (Qb p) p) g.toRingEquiv h.toRingEquiv)
theorem apply_eq_pow_cyclotomicCharacter (g : G0 p) {n : ℕ} {z : Qb p} (e : z ^ p ^ n = 1) : g z = z ^ (PadicInt.toZModPow n (ch g)).val := cyclotomicCharacter.spec p g.toRingEquiv z e
theorem mem_cyclotomicCharacterKernel_iff {g : G0 p} : g ∈ CyclotomicCharacterKernel p ↔ ch g = 1 := by
  refine ⟨fun h => PadicInt.ext_of_toZModPow.1 fun n => ?_, fun h => Subgroup.mem_iInf.2 fun n => (mem_fixingSubgroup_iff _).2 fun z e => ?_⟩
  · obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ n)
    have := (apply_eq_pow_cyclotomicCharacter g hζ.pow_eq_one).symm.trans ((mem_fixingSubgroup_iff _).1 (Subgroup.mem_iInf.1 h n) ζ hζ.pow_eq_one)
    refine ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (this.trans ?_))
    rw [map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_one]
  · exact (apply_eq_pow_cyclotomicCharacter g e).trans (by rw [h, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ e, pow_one])
theorem s2_cc : Continuous (ch : G0 p → ℤ_[p]) := Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qb p))
variable {G U : Subgroup (G0 p)} {l : ℕ} [NeZero l] {θ : G →* Multiplicative (ZMod l)} {κ : G → ZMod l → ℤ_[p]}
theorem s2_one (h : IsNontrivialSumZeroCocycle θ κ) : κ 1 = 0 := funext fun c => by simpa [mem_cyclotomicCharacterKernel_iff.1 (CyclotomicCharacterKernel p).one_mem] using h.2.2.1 1 1 c
theorem s2_add (h : IsNontrivialSumZeroCocycle θ κ) {x : G} (a : x.1 ∈ CyclotomicCharacterKernel p) (b : θ x = 1) (y) : κ (x * y) = κ x + κ y := funext fun c => by simpa [mem_cyclotomicCharacterKernel_iff.1 a, b] using h.2.2.1 x y c
theorem cocycle_conj_eq_cyclotomicCharacter_mul (h : IsNontrivialSumZeroCocycle θ κ) (g x : G) (a : (g * x * g⁻¹).1 ∈ CyclotomicCharacterKernel p) (b : θ x = 1) (c) : κ (g * x * g⁻¹) c = ch g.1 * κ x (c - (θ g).toAdd) := by
  have := congrFun (s2_add h a (by simp [b]) g) c
  rw [inv_mul_cancel_right, h.2.2.1, Pi.add_apply] at this
  linear_combination -this
theorem exists_closed_lattice_stable_twisted_shift (l1 : L1) (l4 : L4) (bu : BU) (hG : IsOpen (G : Set (G0 p))) (hU : U ≤ G ⊓ RootsOfUnityFixer p p) (oU : IsOpen (U : Set (G0 p))) (nU : G ≤ Subgroup.normalizer U) (hl : l.Prime) (hd : ¬ l ∣ p * (p - 1))
    (lθ : IsLocallyConstant θ) (h : IsNontrivialSumZeroCocycle θ κ) (N : Subgroup G) (hN : N = (WildInertia₂ p ⊓ ProPResidual₃ p U).subgroupOf G) : ((ProPResidual₃ p U).subgroupOf G).Normal ∧ N.Normal ∧ IsClosed (ProPResidual₃ p U : Set (G0 p)) ∧ IsClosed (N : Set G) ∧ ProPResidual₃ p U ≤ CyclotomicCharacterKernel p ∧
      N ≤ θ.ker ∧ IsUnit (l : ℤ_[p]) ∧ l.Coprime p ∧ ∃ M : Submodule ℤ_[p] (ZMod l → ℤ_[p]), (M : Set _) = κ '' N ∧ IsClosed (M : Set (ZMod l → ℤ_[p])) ∧ ∀ g : G, ∀ v ∈ M, (fun c => ch g.1 * v (c - (θ g).toAdd)) ∈ M := by
  have cU := U.isClosed_of_isOpen oU
  obtain ⟨-, cO, nO, -⟩ := bu p _ _ cU
  obtain ⟨nI, cI⟩ := (l1 p).2.2.2.2 (WildInertia₂ p) (by simp)
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  have nW : ((ProPResidual₃ p U).subgroupOf G).Normal := ⟨fun x h g => (Subgroup.mem_normalizer_iff.1 (nO (nU g.2)) _).1 h⟩
  have nN : N.Normal := hN ▸ ⟨fun x h g => ⟨nI.conj_mem _ h.1 _, nW.conj_mem x h.2 g⟩⟩
  have cN : IsClosed (N : Set G) := hN ▸ (cI.inter cO).preimage continuous_subtype_val
  have kW := proPResidual_le_cyclotomicCharacterKernel bu cU (hU.trans inf_le_right)
  have kN : ∀ n ∈ N, n.1 ∈ CyclotomicCharacterKernel p := fun n m => kW (hN ▸ m :).2
  have co : l.Coprime p := hl.coprime_iff_not_dvd.2 fun d => hd (d.mul_right _)
  have tN : N ≤ θ.ker := fun x m => by
    obtain ⟨n, e⟩ := o3_tor ((G.isClosed_of_isOpen hG).inter cI).isCompact (H := G ⊓ WildInertia₂ p) (eq_bot_iff.2 (l4 p ▸ ((bu p _ _ cI).2.2.2.2.1 _ inf_le_right).1)) (θ.comp (Subgroup.inclusion inf_le_left))
      (lθ.comp_continuous (continuous_subtype_val.subtype_mk _))
    have := pow_gcd_eq_one.2 ⟨(show θ x ^ l = 1 from toAdd.injective (by simp)), e ⟨x.1, x.2, (hN ▸ m :).1⟩⟩
    rwa [co.pow_right n, pow_one] at this
  have cM := (cN.isCompact.image h.1).isClosed
  have ad : ∀ {a b}, a ∈ κ '' N → b ∈ κ '' N → a + b ∈ κ '' N := by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    exact ⟨_, N.mul_mem a b, s2_add h (kN x a) (tN a) y⟩
  have z : 0 ∈ κ '' N := ⟨1, N.one_mem, s2_one h⟩
  refine ⟨nW, nN, cO, cN, kW, tN, PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 co.symm), co, ⟨⟨⟨κ '' N, ad⟩, z⟩, fun a v m => ?_⟩, rfl, cM, ?_⟩
  · refine PadicInt.denseRange_natCast.induction_on (p := fun a => a • v ∈ κ '' N) a (cM.preimage (by fun_prop)) fun n => ?_
    induction n with
    | zero => simpa using z
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ad ih m
  · rintro g _ ⟨x, a, rfl⟩
    exact ⟨_, nN.conj_mem x a g, funext (cocycle_conj_eq_cyclotomicCharacter_mul h g x (kN _ (nN.conj_mem x a g)) (tN a))⟩
theorem eq_one_of_trivial_on_wildInertia (tm : TM) (hG : IsOpen (G : Set (G0 p))) (oU : IsOpen (U : Set (G0 p))) (cO : IsClosed (ProPResidual₃ p U : Set (G0 p))) (lθ : IsLocallyConstant θ) {A : Type} [Group A] (f : ↥((ProPResidual₃ p U).subgroupOf G ⊓ θ.ker) →* A)
    (lf : IsLocallyConstant f) (t : ∀ h, ∃ n, f h ^ p ^ n = 1) (k : ∀ x, x.1.1 ∈ WildInertia₂ p → f x = 1) (x) : f x = 1 := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  let K := ((ProPResidual₃ p U).subgroupOf G ⊓ θ.ker).map G.subtype
  let j : K →* ↥((ProPResidual₃ p U).subgroupOf G ⊓ θ.ker) := (Subgroup.inclusion (Subgroup.map_subtype_le _)).codRestrict _ (by rintro ⟨_, y, m, rfl⟩; exact m)
  exact DFunLike.congr_fun (tm p U oU K (by rintro _ ⟨y, m, rfl⟩; exact m.1) (((cO.preimage continuous_subtype_val).inter (lθ.isClosed_fiber 1)).isCompact.image continuous_subtype_val).isClosed A (f.comp j)
    (lf.comp_continuous ((continuous_subtype_val.subtype_mk _).subtype_mk _)) (fun _ => t _) fun y m => k _ m) ⟨x.1.1, x.1, x.2, rfl⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
