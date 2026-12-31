import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Congruence
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.StableSubspace
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GroupRingCharacters
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma hk_pushforward' {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
    {U : Subgroup Γ} (D : Fac F L T a Γ U) (ι A A' : Type) [CommRing A] [CommRing A'] (w : Pl L)
    (V W : Subgroup (Gv w a)) (ψ : Gv w a → A) (g : Gv w a) (φ : A →+* A') (hfin : Finite (V ⧸ cap V W g))
    (f : Γ → ι → A) :
    pf φ (hkR (D.tr w A ι) V W ψ g f) = hkR (D.tr w A' ι) V W (fun h => φ (ψ h)) g (pf φ f) := by
  have := Fintype.ofFinite (V ⧸ cap V W g)
  simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply]
  ext x i
  simp [pf, Finset.sum_apply, Fac.tr, map_sum, map_mul]

lemma changeCoeff_smul {Γ ι A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (c : A) (f : Γ → ι → A) :
    pf φ (c • f) = φ c • pf φ f := by
  ext x i; simp [pf]

lemma changeCoeff_add {Γ ι A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (f g : Γ → ι → A) :
    pf φ (f + g) = pf φ f + pf φ g := by
  ext x i; simp [pf]

lemma changeCoeff_sub {Γ ι A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (f g : Γ → ι → A) :
    pf φ (f - g) = pf φ f - pf φ g := by
  ext x i; simp [pf]

lemma changeCoeff_sum {Γ ι A A' J : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (s : Finset J)
    (F : J → Γ → ι → A) : pf φ (∑ j ∈ s, F j) = ∑ j ∈ s, pf φ (F j) := by
  ext x i; simp [pf, Finset.sum_apply, map_sum]

lemma changeCoeff_injective {Γ ι A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (h : Function.Injective φ) :
    Function.Injective (pf (Γ := Γ) (ι := ι) φ) := fun f g e => by
  ext x i; exact h (congrFun (congrFun e x) i)

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma pushforward_vOperator {A A' : Type} [CommRing A] [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A')
    (φ : A' →+* A) (i : Fin d.q) (f : c.Γ → c.ι → A') :
    pf φ (d.Vop A' ψ' χ' i f) = d.Vop A (φ.comp ψ') (fun v j y => φ (χ' v j y)) i (pf φ f) := by
  simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
  have hfin : ∀ j, Finite (Par (d.w i) (d.bQ (d.w i)) ⧸ cap (Par (d.w i) (d.bQ (d.w i)))
      (Par (d.w i) (d.bQ (d.w i))) (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a j))) := fun j =>
    (c.finIdx c.L (d.w i) c.a _ _ _).1
  rw [changeCoeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [changeCoeff_smul, hk_pushforward' c.D c.ι A' A (d.w i) _ _ _ _ φ (hfin j) f]
  have : (fun h => φ (chB (d.w i) (d.bQ (d.w i)) (χ' (d.w i)) h)) =
      chB (d.w i) (d.bQ (d.w i)) (fun j y => φ (χ' (d.w i) j y)) := by
    ext h; simp [chB, map_prod]
  rw [this]; rfl

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma single_eq_groupRingFactorGenerator_pow (i : Fin d.q) (m : ZMod (c.l ^ d.N)) :
    (AddMonoidAlgebra.single (Pi.single i m) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = d.groupRingFactorGenerator i ^ m.val := by
  rw [groupRingFactorGenerator, AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

omit d in
lemma unram_of_iso {σ r : Rep c.a (Ol c.l)} {P : Ideal Zb} (hiso : AutomorphyLiftingStatement.Iso (Gal c.L) (gen σ) (gen r))
    (hU : Unram c.L P r) : Unram c.L P σ := by
  intro g hg
  obtain ⟨X, hX⟩ := hiso
  have h1 : gen r g = 1 := by simp [gen, hU g hg]
  have h2 := hX g hg.2
  rw [h1] at h2
  have h3 : gen σ g = 1 := by
    have := congrArg (fun M => X⁻¹ * M * X) h2
    simp only [inv_mul_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one] at this
    simpa [← mul_assoc] using this.symm
  ext i j
  have := congrArg (fun M : GL (Fin c.a) (Ql c.l) => M.val i j) h3
  simp only [gen, Matrix.GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Units.val_one] at this
  simp only [Units.val_one, Matrix.one_apply] at this ⊢
  split_ifs at this ⊢ <;> simpa using this

theorem taylorWilesForPieceCases_true (c : Ctx) (d : TaylorWilesLevelData₃ c) : TaylorWilesForPieceCases c d true := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i hi
  have hψi : ψ (d.groupRingFactorGenerator i) = 1 := hi.2 rfl
  rw [hψi]
  refine c.tw0unr c.l c.a c.L (d.Q.P i) (d.Q.φ i) (τ i) (d.Q.α i) σ (d.ok.max i) hσ.1 (d.w_frob i)
    (unram_of_iso (c := c) hiso ?_) (hτ i).1
  set Tr : Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l) :=
    hkR (c.D.tr (d.w i) (Ql c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 with hTr
  have hfin : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a _ _ 1).1
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₄ d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [TaylorWilesLevelForms, hψ] at h
    exact h
  have hchi : chB (d.w i) (d.bQ (d.w i)) (fun j y => ψ (d.χA (d.w i) j y)) = 1 := by
    ext h
    simp only [chB, Pi.one_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [χA_w]
    split_ifs
    · rw [single_eq_groupRingFactorGenerator_pow, map_pow, hψi, one_pow]
    · exact map_one ψ
  have hfI : f ∈ Iso (c.D.tr (d.w i) (Ql c.l) c.ι) (Par (d.w i) (d.bQ (d.w i))) 1 := by
    have := HeckeOperatorCongruence.S_le_Iso_at c.D (by simp [(c.𝒜 k).rep.1]) (fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h])
      hA (d.w_mem i) hfS
    rwa [hchi] at this
  refine (c.𝒜 k).sph x (d.w i) (d.Q.P i) (d.taylorWilesPlace_good i) (d.taylorWilesPlace_liesOver i) ?_ |>.1
  rw [Submodule.ne_bot_iff]
  refine ⟨Tr f, ⟨?_, hecke_trace_mem_invariants hfin hfI⟩, ?_⟩
  · exact doubleCoset_hecke_mem_of_stable _ _ (fun h m hm => (c.𝒜 k).stab x (d.w i) (d.taylorWilesPlace_good i) h m hm) _ _ _ _ hf.1
  · intro h0
    obtain ⟨ft, e, he, hft, hred0, hred⟩ := d.reduction_mem_residualLocalisedLevelForms k x hψ hf0 hf hT hV
    apply hred0
    refine ((taylorWilesResidualStep₂ c d k i _ hred).2 ?_)
    have h1 : pf (residue (Ol c.l)) (hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i)))
        1 1 ft) = hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
          (pf (residue (Ol c.l)) ft) := by
      have := hk_pushforward' c.D c.ι (Ol c.l) (kl c.l) (d.w i) _ _ 1 1 (residue (Ol c.l)) hfin ft
      simp only [Pi.one_apply, map_one] at this
      exact this
    have h2 : pf (Ol c.l).subtype (hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i)))
        1 1 ft) = Tr (pf (Ol c.l).subtype ft) := by
      have := hk_pushforward' c.D c.ι (Ol c.l) (Ql c.l) (d.w i) _ _ 1 1 (Ol c.l).subtype hfin ft
      simp only [Pi.one_apply, map_one] at this
      exact this
    have h3 : hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 ft = 0 := by
      apply changeCoeff_injective (Ol c.l).subtype Subtype.val_injective
      rw [h2, hft, map_smul, h0, smul_zero]
      ext; simp [pf]
    rw [← h1, h3]
    ext; simp [pf]

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
