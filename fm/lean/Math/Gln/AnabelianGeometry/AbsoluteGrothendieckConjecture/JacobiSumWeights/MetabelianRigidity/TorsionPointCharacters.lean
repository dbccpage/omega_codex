import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.SenStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscSubgroup

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem c_char {F : Type} [Group F] [TopologicalSpace F] {x y : F}
    (hF : isFreeProPOnPair p F x y) (m : ℕ) (ξ : Fin 2 → ℂ_[p]) (hξ : ∀ i, ξ i ^ (p ^ m) = 1) :
    ∃ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsLocallyConstant ψ ∧ (∀ v, ψ v ^ (p ^ m) = 1) ∧
      characterGeneratorValues p x y ψ = ξ := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨f, ⟨hfl, hfx, hfy⟩, -⟩ := hF.2 _ (fun u => ⟨m, Subtype.ext (by simpa using (mem_rootsOfUnity _ _).1 u.2)⟩ :
    IsPGroup p (rootsOfUnity (p ^ m) ℂ_[p]))
    (rootsOfUnity.mkOfPowEq (ξ 0) (hξ 0)) (rootsOfUnity.mkOfPowEq (ξ 1) (hξ 1))
  refine ⟨(rootsOfUnity (p ^ m) ℂ_[p]).subtype.comp (f.comp (⊤ : Subgroup F).subtype), ?_, ?_, ?_⟩
  · exact (hfl.comp_continuous continuous_subtype_val).comp (fun u : rootsOfUnity (p ^ m) ℂ_[p] => (u : ℂ_[p]ˣ))
  · intro v
    exact (mem_rootsOfUnity _ _).1 (f v).2
  · funext i
    fin_cases i
    · show ((f x : ℂ_[p]ˣ) : ℂ_[p]) = ξ 0
      rw [hfx, rootsOfUnity.coe_mkOfPowEq]
    · show ((f y : ℂ_[p]ˣ) : ℂ_[p]) = ξ 1
      rw [hfy, rootsOfUnity.coe_mkOfPowEq]

theorem c_zeta_pow {n : ℕ} {z : ℂ_[p]} (hz : IsPrimitiveRoot z (p ^ n)) (k : ℕ) :
    z ^ ((k : ZMod (p ^ n)).val) = z ^ k := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.val_natCast, hz.eq_orderOf, pow_mod_orderOf]

theorem c_zeta_add {n : ℕ} {z : ℂ_[p]} (hz : IsPrimitiveRoot z (p ^ n))
    (b c : ZMod (p ^ n)) : z ^ (b + c).val = z ^ b.val * z ^ c.val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← pow_add, ← c_zeta_pow hz (b.val + c.val), Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

theorem c_zeta_neg {n : ℕ} {z : ℂ_[p]} (hz : IsPrimitiveRoot z (p ^ n))
    (b : ZMod (p ^ n)) : z ^ (-b).val = (z ^ b.val)⁻¹ := by
  have h : z ^ (-b).val * z ^ b.val = 1 := by
    rw [← c_zeta_add hz, neg_add_cancel, ZMod.val_zero, pow_zero]
  exact eq_inv_of_mul_eq_one_left h

theorem exists_eq_primitiveRoot_pow_zmod_val {n : ℕ} {z u : ℂ_[p]} (hz : IsPrimitiveRoot z (p ^ n))
    (hu : u ^ (p ^ n) = 1) : ∃ b : ZMod (p ^ n), u = z ^ b.val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hu
  exact ⟨(i : ZMod (p ^ n)), by rw [c_zeta_pow hz, hi]⟩

theorem exists_cusp_character_eq_zeta_pow {F : Type} [Group F] {x y : F} {ζ : ℕ → ℂ_[p]} (hζ : isCompatiblePrimitiveRootSystem₂ p ζ) (m : ℕ)
    (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hpow : ∀ v, ψ v ^ (p ^ m) = 1)
    (hoff : isOffWalls p x y ψ) :
    ∃ a : Fin 3 → ZMod (p ^ m), (∀ i, a i ≠ 0) ∧
      ∀ i, ((ψ ⟨threeCusps x y i, Subgroup.mem_top _⟩ : ℂ_[p]ˣ) : ℂ_[p]) = ζ m ^ (a i).val := by
  have hz := (hζ m).1
  have hv : ∀ v, ((ψ v : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ m) = 1 := fun v => by
    rw [← Units.val_pow_eq_pow_val, hpow v, Units.val_one]
  obtain ⟨b0, hb0⟩ := exists_eq_primitiveRoot_pow_zmod_val hz (hv ⟨x, Subgroup.mem_top _⟩)
  obtain ⟨b1, hb1⟩ := exists_eq_primitiveRoot_pow_zmod_val hz (hv ⟨y, Subgroup.mem_top _⟩)
  have he : (⟨threeCusps x y 2, Subgroup.mem_top _⟩ : (⊤ : Subgroup F)) =
      (⟨x, Subgroup.mem_top _⟩ * ⟨y, Subgroup.mem_top _⟩)⁻¹ := by
    apply Subtype.ext; simp [threeCusps]
  have hval : ∀ i, ((ψ ⟨threeCusps x y i, Subgroup.mem_top _⟩ : ℂ_[p]ˣ) : ℂ_[p]) =
      ζ m ^ ((![b0, b1, -(b0 + b1)] : Fin 3 → ZMod (p ^ m)) i).val := by
    intro i
    fin_cases i
    · simpa [threeCusps] using hb0
    · simpa [threeCusps] using hb1
    · show ((ψ ⟨threeCusps x y 2, Subgroup.mem_top _⟩ : ℂ_[p]ˣ) : ℂ_[p]) = ζ m ^ (-(b0 + b1)).val
      rw [he, map_inv, map_mul, Units.val_inv_eq_inv_val, Units.val_mul, hb0, hb1,
        c_zeta_neg hz, c_zeta_add hz]
  refine ⟨![b0, b1, -(b0 + b1)], fun i hi => hoff i ?_, hval⟩
  apply Units.ext
  have h := hval i
  rw [hi, ZMod.val_zero, pow_zero] at h
  simpa [toTopSubgroup] using h

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
