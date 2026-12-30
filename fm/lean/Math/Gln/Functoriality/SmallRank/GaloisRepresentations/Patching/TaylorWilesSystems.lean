import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GroupRingCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.TraceBijection
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.LocalisedConstituents
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ChangeOfCoefficients
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Localisation
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma partialLocalisation_univ (k : c.κ) : d.LL k Finset.univ = d.LQk k := by
  rw [LL, LQk, GG, iInf_sum]
  simp only [Finset.mem_univ, iInf_pos]
  rfl
lemma nil_step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    ∀ y ∈ d.LL k (insert i B), ∀ s ∈ lastIndices c.a (d.n i), ∃ M : ℕ,
      ((hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a) (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) {s}) -
        d.αb i • 1) ^ M) y = 0 := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaces₅ := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_nil c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (ResidualOperators₂.rep_K c.D (c.𝒜 k)).1
    (ResidualOperators₂.inv_K c.D (c.𝒜 k) _ (d.taylorWilesPlace_good₂ i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWilesPlace_good₂ j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWilesPlace_good₂ i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_blockIndex_eq_twoBlock i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (ResidualOperators₂.S_fd c.D (c.𝒜 k) c.formsBaseChange (d.admissible_insert_iwahori₂ (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.translate_mem_of_index_notMem i B hi h) (d.eig k i B) (d.residue_eq_sum_mul_esymm_replicate i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← residualVOperator_eq₂]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H
theorem taylorWilesResidualStep_holds (c : Ctx) (d : TaylorWilesLevelData₄ c) : TaylorWilesResidualStep c d := by
  intro k i y hy
  have hi : i ∉ Finset.univ.erase i := Finset.notMem_erase _ _
  have e : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hy' : y ∈ d.LL k (insert i (Finset.univ.erase i)) := by rw [e, partialLocalisation_univ]; exact hy
  refine ⟨fun s hs => d.nil_step k i _ hi y hy' s hs, fun h0 => ?_⟩
  exact (d.step k i _ hi).injOn hy' (Submodule.zero_mem _) (h0.trans (map_zero _).symm)
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Fv Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io)
noncomputable section
section gen
variable {l : ℕ} [Fact l.Prime] {Γ ι : Type}
open _root_.TameTaylorWilesSystems.IntegralEigenvalues₂
end gen
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l)
lemma q4_pow (δ : Fin d.q → ZMod (c.l ^ d.N)) :
    (AddMonoidAlgebra.single δ 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ^ (c.l ^ d.N) = 1 := by
  rw [AddMonoidAlgebra.single_pow, one_pow]
  have : (c.l ^ d.N) • δ = 0 := by
    funext i
    simp
  rw [this]; rfl
lemma psi_single_mem (δ : Fin d.q → ZMod (c.l ^ d.N)) :
    ψ (AddMonoidAlgebra.single δ 1) ∈ Ol c.l := by
  have h : ψ (AddMonoidAlgebra.single δ 1) ^ (c.l ^ d.N) = 1 := by rw [← map_pow, q4_pow, map_one]
  have h1 : ‖ψ (AddMonoidAlgebra.single δ 1)‖ ^ (c.l ^ d.N) = 1 := by rw [← norm_pow, h, NormOneClass.norm_one]
  exact mem_padicClosureIntegers_iff_norm_le_one₂.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (pow_pos (Fact.out : c.l.Prime).pos _).ne').1 h1).le
variable {ψ}
lemma psi_alg (hψ : ψ.comp d.alg = io c.E) (o : OE c.E) : ψ (d.alg o) = (o : Ql c.l) :=
  RingHom.congr_fun hψ o
lemma psi_mem (hψ : ψ.comp d.alg = io c.E) (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) : ψ x ∈ Ol c.l := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single δ o =>
    have e : (AddMonoidAlgebra.single δ o : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = d.alg o * AddMonoidAlgebra.single δ 1 := by
      show _ = AddMonoidAlgebra.single 0 o * AddMonoidAlgebra.single δ 1
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [e, map_mul]
    refine mul_mem ?_ (d.psi_single_mem ψ δ)
    rw [d.psi_alg hψ]
    exact (coefficientRingInclusion₂ c.E o).2
def integralRestriction (hψ : ψ.comp d.alg = io c.E) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ol c.l :=
  ψ.codRestrict (Ol c.l) (d.psi_mem hψ)
lemma res_single (hψ : ψ.comp d.alg = io c.E) (δ : Fin d.q → ZMod (c.l ^ d.N)) :
    residue (Ol c.l) (d.integralRestriction hψ (AddMonoidAlgebra.single δ 1)) = 1 := by
  have h1 : (residue (Ol c.l) (d.integralRestriction hψ (AddMonoidAlgebra.single δ 1))) ^ (c.l ^ d.N) = 1 := by
    rw [← map_pow, ← map_pow, q4_pow, map_one, map_one]
  have h2 := sub_pow_char_pow (R := kl c.l) (p := c.l) (n := d.N)
    (x := residue (Ol c.l) (d.integralRestriction hψ (AddMonoidAlgebra.single δ 1))) (y := 1)
  rw [h1, one_pow, sub_self] at h2
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (Fact.out : c.l.Prime).pos d.N).ne' |>.1 h2)
lemma χA_single (v : Pl c.L) (j : Fin c.a) (y : Fv v) :
    ∃ δ, d.χA v j y = AddMonoidAlgebra.single δ 1 := by
  unfold χA
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
lemma res_χA (hψ : ψ.comp d.alg = io c.E) (v : Pl c.L) (j : Fin c.a) (y : Fv v) :
    residue (Ol c.l) (d.integralRestriction hψ (d.χA v j y)) = 1 := by
  obtain ⟨δ, e⟩ := d.χA_single v j y
  rw [e, res_single]
lemma chi_close (hψ : ψ.comp d.alg = io c.E) (v : Pl c.L) (j : Fin c.a) (y : Fv v) :
    ‖ψ (d.χA v j y) - 1‖ < 1 := by
  have h := (ReducedTraces.res_eq_iff (d.integralRestriction hψ (d.χA v j y)) 1).1 (by rw [res_χA, map_one])
  have h2 : ‖((d.integralRestriction hψ (d.χA v j y) : Ol c.l) : Ql c.l) - 1‖ < 1 := by simpa using h
  exact h2
lemma res_alg (hψ : ψ.comp d.alg = io c.E) :
    (residue (Ol c.l)).comp ((d.integralRestriction hψ).comp d.alg) = rs c.E := by
  ext o
  have : d.integralRestriction hψ (d.alg o) = coefficientRingInclusion₂ c.E o := Subtype.ext (d.psi_alg hψ o)
  simp only [RingHom.comp_apply, this, LocalLiftingRing.coefficientResidue_eq_residue_inclusion]
lemma op_sub (hψ : ψ.comp d.alg = io c.E) (j : d.JT ⊕ Fin d.q) (g : c.Γ → c.ι → Ol c.l) :
    pf (Ol c.l).subtype (d.OpQ (Ol c.l) ((d.integralRestriction hψ).comp d.alg) (fun v j y => d.integralRestriction hψ (d.χA v j y)) j g) =
      d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) j (pf (Ol c.l).subtype g) :=
  d.map_levelOperator₂ _ _ (Ol c.l).subtype j g
lemma op_res (hψ : ψ.comp d.alg = io c.E) (j : d.JT ⊕ Fin d.q) (g : c.Γ → c.ι → Ol c.l) :
    pf (residue (Ol c.l)) (d.OpQ (Ol c.l) ((d.integralRestriction hψ).comp d.alg) (fun v j y => d.integralRestriction hψ (d.χA v j y)) j g) =
      d.OpQ (kl c.l) (rs c.E) 1 j (pf (residue (Ol c.l)) g) := by
  have e2 : (fun (v : Pl c.L) (j : Fin c.a) (y : Fv v) => residue (Ol c.l) (d.integralRestriction hψ (d.χA v j y))) = 1 := by
    funext v j y
    exact d.res_χA hψ v j y
  rw [d.map_levelOperator₂, d.res_alg hψ, e2]
theorem exists_smul_reduction_mem_localisedForms (k : c.κ) (x : (c.𝒜 k).X) (hψ : ψ.comp d.alg = io c.E) {f : c.Γ → c.ι → Ql c.l} (hf0 : f ≠ 0)
    (hf : f ∈ (c.𝒜 k).V x ⊓ d.TaylorWilesLevelForms₂ k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)))
    (hT : ∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1)
    (hV : ∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
      ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) :
    ∃ (ft : c.Γ → c.ι → Ol c.l) (e : Ql c.l), e ≠ 0 ∧ pf (Ol c.l).subtype ft = e • f ∧
      pf (residue (Ol c.l)) ft ≠ 0 ∧ pf (residue (Ol c.l)) ft ∈ d.LQk k := by
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₅ d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [TaylorWilesLevelForms₂, hψ] at h
    exact h
  obtain ⟨ft, e, he, hft, hb0, -⟩ := ReductionIsomorphism.scale c.D c.formsBaseChange (c.𝒜 k) hA hfS hf0
  refine ⟨ft, e, he, hft, hb0, ?_, ?_⟩
  · have h2 : pf (Ol c.l).subtype ft ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₅ d.bQ
        (fun v j y => ψ (d.χA v j y)) := by
      rw [hft]; exact Submodule.smul_mem _ _ hfS
    exact ResidualLifting.red_mem c.D hA (fun v _ j y _ => d.chi_close hψ v j y) h2
  · refine (Submodule.mem_iInf _).2 fun j => ?_
    rcases j with j | i
    · let t' : Ol c.l := (((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace
      have hf1 : f ∈ (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₅ d.bQ
          (fun v j y => ψ (d.χA v j y)) := ⟨hf.1, hfS⟩
      have he1 := SphericalAtGoodPlaces.eig c.D (c.𝒜 k) hA x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec j.1.1.1) j.1.2.2.2 hf1
      have h1 : (((d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) (.inl j)) - (t' : Ql c.l) • 1 :
          Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l)) ^ 1)
          (pf (Ol c.l).subtype ft) = 0 := by
        rw [hft, map_smul, pow_one]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        rw [levelOperator_inl₂, Ctx.SphericalHeckeEnd, he1, ReducedTraces.trace_gen, sub_self, smul_zero]
      have h2 := red_pow (d.op_sub hψ (.inl j)) (d.op_res hψ (.inl j)) t' 1 h1
      have h3 : residue (Ol c.l) t' = rs c.E (d.aQ (.inl j)) := by
        rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ReducedTraces.res_eq_iff]
        have := hT j
        rw [ReducedTraces.trace_gen] at this
        exact this
      rw [h3] at h2
      exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, h2⟩
    · obtain ⟨μ, hμ, n, hn⟩ := hV i
      have hμm : μ ∈ Ol c.l := by
        have h1 : μ - (d.xv i : Ql c.l) ∈ Ol c.l := mem_padicClosureIntegers_iff_norm_le_one₂.2 hμ.le
        have h2 : (d.xv i : Ql c.l) ∈ Ol c.l := (coefficientRingInclusion₂ c.E (d.xv i)).2
        simpa using add_mem h1 h2
      let m : Ol c.l := ⟨μ, hμm⟩
      have h1 : (((d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) (.inr i)) - (m : Ql c.l) • 1 :
          Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l)) ^ n)
          (pf (Ol c.l).subtype ft) = 0 := by
        rw [hft, map_smul]
        have : ((d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) (.inr i)) - (m : Ql c.l) • 1 :
          Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l)) ^ n =
          (d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n := rfl
        rw [this, hn, smul_zero]
      have h2 := red_pow (d.op_sub hψ (.inr i)) (d.op_res hψ (.inr i)) m n h1
      have h3 : residue (Ol c.l) m = rs c.E (d.aQ (.inr i)) := by
        rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ReducedTraces.res_eq_iff]
        exact hμ
      rw [h3] at h2
      exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, h2⟩
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.Q4
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualLifting
export _root_.TameTaylorWilesSystems (Fv rc)
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {L : Fld} [NumberField L]
end
end LR.Q4
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Fv rc)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (blk)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma ℓ_surj (i : Fin d.q) (m : ZMod (c.l ^ d.N)) : ∃ y, Valued.v y = 1 ∧ d.ℓ (d.w i) y = m := by
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact this.2.2 m
lemma tame_log (i : Fin d.q) : IsTameChar (d.w i)
    (fun y => (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) := by
  obtain ⟨h1, h2⟩ := d.ℓ_spec (d.w i) ⟨i, rfl⟩
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · show (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) 1)) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = 1
    rw [h2 1 (by simp)]; simp [AddMonoidAlgebra.one_def]
  · show (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) (x * y))) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = _
    rw [h1 x y hx hy, AddMonoidAlgebra.single_mul_single, Pi.single_add, mul_one]
  · show (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) x)) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = 1
    rw [h2 x hx]; simp [AddMonoidAlgebra.one_def]
lemma χA_w (i : Fin d.q) (j : Fin c.a) (y : Fv (d.w i)) : d.χA (d.w i) j y =
    if j.val = blk c.a (d.n i) then AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1 else 1 := by
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  simp only [χA, dif_pos h, d.idx_w i h]
lemma character_blockIndex_eq_ite (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (i : Fin d.q) (j : Fin c.a) (y : Fv (d.w i)) :
    ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt i j⟩ y) = if j.val + d.n i < c.a then 1 else
      ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := by
  rw [χA_w]
  have e := d.blockIndex_taylorWilesPlace i
  by_cases hn : d.n i = c.a
  · have h0 : d.bQ (d.w i) j = 0 := by rw [e, if_pos hn]; rfl
    have hb : blk c.a (d.n i) = 0 := by simp [blk, hn]
    have h1 : ¬ j.val + d.n i < c.a := by omega
    simp only [h0, hb, if_true, if_neg h1]
  · have h0 : d.bQ (d.w i) j = b2 c.a (d.n i) j := by rw [e, if_neg hn]
    have hb : blk c.a (d.n i) = 1 := by simp [blk, hn]
    by_cases h1 : j.val + d.n i < c.a
    · simp [h0, hb, b2, h1]
    · simp [h0, hb, b2, h1]
lemma blockIndex_eq_of_add_lt_iff (i : Fin d.q) {j j' : Fin c.a} (h : j.val + d.n i < c.a ↔ j'.val + d.n i < c.a) :
    d.bQ (d.w i) j = d.bQ (d.w i) j' := by
  rw [d.blockIndex_taylorWilesPlace i]
  split_ifs
  · rfl
  · simp only [b2, h]
lemma residue_taylorWilesEigenvalue_ne_zero (i : Fin d.q) : rs c.E (d.Q.α i) ≠ 0 := by
  intro h0
  have h1 := d.ok.eig i
  rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at h1
  have h2 := Matrix.det_eq_sign_charpoly_coeff (c.ρb (d.Q.φ i)).val
  rw [h1, mul_zero] at h2
  exact (Matrix.isUnits_det_units (c.ρb (d.Q.φ i))).ne_zero h2
theorem taylorWilesForPieceCases_false (c : Ctx) (d : TaylorWilesLevelData₄ c) : TaylorWilesForPieceCases c d false := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i hne
  have hne' : ψ (d.groupRingFactorGenerator₂ i) ≠ 1 := fun e => by simpa using hne.1 e
  obtain ⟨ft, e, -, hft, hb0, hy⟩ := d.exists_smul_reduction_mem_localisedForms k x hψ hf0 hf hT hV
  have hnil := fun s hs => ((taylorWilesResidualStep_holds c d) k i _ hy).1 s hs
  obtain ⟨y₁, hy₁, hℓ⟩ := d.ℓ_surj i 1
  obtain ⟨ψ₁, hψdef⟩ : ∃ ψ₁ : Fv (d.w i) → Ql c.l,
      ψ₁ = fun y => ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := ⟨_, rfl⟩
  have hψ₁ : ψ₁ y₁ ≠ 1 := by rw [hψdef]; beta_reduce; rw [hℓ]; exact hne'
  have hT₁ : IsTameChar (d.w i) ψ₁ := by rw [hψdef]; exact GroupRingTwist.tame_map ψ (d.tame_log i)
  have hχ : ∀ j y, ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt i j⟩ y) =
      if j.val + d.n i < c.a then 1 else ψ₁ y := fun j y => by rw [hψdef]; exact d.character_blockIndex_eq_ite ψ i j y
  have hreg : ∀ j j', d.bQ (d.w i) j ≠ d.bQ (d.w i) j' → ∃ y, Valued.v y = 1 ∧
      ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt i j⟩ y) ≠
        ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j', d.blockIndex_taylorWilesPlace_lt i j'⟩ y) := by
    intro j j' hb
    refine ⟨y₁, hy₁, ?_⟩
    rw [hχ, hχ]
    by_cases h1 : j.val + d.n i < c.a <;> by_cases h2 : j'.val + d.n i < c.a
    · exact absurd (d.blockIndex_eq_of_add_lt_iff i (iff_of_true h1 h2)) hb
    · rw [if_pos h1, if_neg h2]; exact hψ₁.symm
    · rw [if_neg h1, if_pos h2]; exact hψ₁
    · exact absurd (d.blockIndex_eq_of_add_lt_iff i (iff_of_false h1 h2)) hb
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₅ d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [TaylorWilesLevelForms₂, hψ] at h
    exact h
  obtain ⟨co, hc0, hrat, hPS⟩ := ResidualLifting.ps_gen c.D c.formsBaseChange c.h1 (c.𝒜 k) (d.q2_adm ψ) (d.w_mem i) (d.blockIndex_taylorWilesPlace_lt i)
    (fun v _ j y _ => d.chi_close hψ v j y) (Or.inl (d.norm_one i)) (d.ϖ_spec i).2 x (d.taylorWilesPlace_under_prime i) hf0 hf.1 hfS hft
    hb0 (lastIndices c.a (d.n i)) (d.αb i) hnil hreg
  have hq1 : (Ideal.absNorm (d.w i).asIdeal : kl c.l) = 1 := d.norm_one i
  have hz : ∀ j : Fin c.a, ∃ z : Ol c.l, (z : Ql c.l) =
      (Ideal.absNorm (d.w i).asIdeal : Ql c.l) ^ j.val * (co j.succ : Ql c.l) / (co j.castSucc : Ql c.l) ∧
      residue (Ol c.l) z = residue (Ol c.l) (co j.succ) / residue (Ol c.l) (co j.castSucc) := fun j => by
    obtain ⟨z, h1, h2⟩ := ResidualLifting.div_O ((Ideal.absNorm (d.w i).asIdeal : Ol c.l) ^ j.val * co j.succ)
      (co j.castSucc) (hc0 _)
    refine ⟨z, ?_, ?_⟩
    · rw [h1]; push_cast; rfl
    · rw [h2, map_mul, map_pow, map_natCast, hq1, one_pow, one_mul]
  choose cO hcO hcR using hz
  have hPS2 : PSg (d.w i) (d.Q.P i) σ (d.ϖ (d.w i)) (fun j => if j.val + d.n i < c.a then 1 else ψ₁)
      fun j => (cO j : Ql c.l) := by
    have h := ResidualLifting.principalSeriesType_of_iso hPS hiso
    have e1 : (fun j : Fin c.a => (cO j : Ql c.l)) = fun j =>
        (Ideal.absNorm (d.w i).asIdeal : Ql c.l) ^ j.val * (co j.succ : Ql c.l) / (co j.castSucc : Ql c.l) :=
      funext hcO
    have e2 : (fun j : Fin c.a => if j.val + d.n i < c.a then (1 : Fv (d.w i) → Ql c.l) else ψ₁) =
        fun j y => ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt i j⟩ y) := by
      funext j y
      rw [hχ]
      split_ifs <;> rfl
    rw [e1, e2]
    exact h
  have hrc := (d.ϖ_spec i).1.symm
  have hD := ((c.galConj c.L).2 (d.Q.P i) _ _ (d.taylorWilesPlace_under_prime i).1 (d.w_frob i) (d.w_frob i)).1
  have hloc : (d.Q.φ i)⁻¹ ∈ loc c.L (d.Q.P i) := ⟨Subgroup.inv_mem _ hD, Subgroup.inv_mem _ (d.w_frob i).1⟩
  have hroots := ResidualLifting.charpoly_roots_of_principalSeriesType hσ hPS2 hloc hrc
  have hlast : ∀ s ∈ lastIndices c.a (d.n i), residue (Ol c.l) (cO s) = d.αb i := fun s hs => by
    rw [hcR]; exact hrat s hs
  have hfirst := ResidualLifting.first_not (d.n_le i) (fun j => residue (Ol c.l) (cO j)) (d.αb i)
    (by rw [← hroots]; rfl) hlast
  have hα1 : residue (Ol c.l) (coefficientRingInclusion₂ c.E (d.Q.α i)) ≠ 0 := d.residue_taylorWilesEigenvalue_ne_zero i
  obtain ⟨z, hz1, hz2⟩ := ResidualLifting.div_O 1 (coefficientRingInclusion₂ c.E (d.Q.α i)) hα1
  have hz1' : (z : Ql c.l) = (d.Q.α i : Ql c.l)⁻¹ := by
    rw [hz1]; simp; rfl
  have hz2' : residue (Ol c.l) z = d.αb i := by
    rw [hz2, map_one, one_div]; rfl
  have hα : (d.Q.α i : Ql c.l) ≠ 0 := fun h => hα1 (by
    have : coefficientRingInclusion₂ c.E (d.Q.α i) = 0 := Subtype.ext h
    rw [this, map_zero])
  have R := c.tw0ram c.l c.a c.L (d.w i) (d.Q.P i) σ (d.ϖ (d.w i)) (d.n i) ψ₁ (fun j => (cO j : Ql c.l))
    (d.Q.φ i) (τ i) (d.Q.α i) c.rc (d.taylorWilesPlace_under_prime i) hσ.1 (d.ϖ_spec i).2 hT₁ ⟨y₁, hy₁, hψ₁⟩ hPS2 (d.w_frob i) hrc hα
    (fun j hj => by
      rw [← hz1']
      exact (ReducedTraces.res_eq_iff _ _).1 ((hlast j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).trans hz2'.symm))
    (fun j hj => by
      rw [← hz1']
      exact fun h => hfirst j hj (((ReducedTraces.res_eq_iff _ _).2 h).trans hz2'))
    (hτ i).1
  have e3 : ψ₁ (rc (d.w i) (d.Q.P i) (τ i)) = ψ (d.groupRingFactorGenerator₂ i) := by
    rw [hψdef]; beta_reduce; rw [(hτ i).2]; rfl
  rw [e3] at R
  exact R
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Iso cap)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (changeCoeff_injective)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma single_eq_groupRingFactorGenerator_pow₂ (i : Fin d.q) (m : ZMod (c.l ^ d.N)) :
    (AddMonoidAlgebra.single (Pi.single i m) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = d.groupRingFactorGenerator₂ i ^ m.val := by
  rw [groupRingFactorGenerator₂, AddMonoidAlgebra.single_pow, one_pow]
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
theorem taylorWilesForPieceCases_true (c : Ctx) (d : TaylorWilesLevelData₄ c) : TaylorWilesForPieceCases c d true := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i hi
  have hψi : ψ (d.groupRingFactorGenerator₂ i) = 1 := hi.2 rfl
  rw [hψi]
  refine c.tw0unr c.l c.a c.L (d.Q.P i) (d.Q.φ i) (τ i) (d.Q.α i) σ (d.ok.max i) hσ.1 (d.w_frob i)
    (unram_of_iso (c := c) hiso ?_) (hτ i).1
  set Tr : Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l) :=
    hkR (c.D.tr (d.w i) (Ql c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 with hTr
  have hfin : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a _ _ 1).1
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₅ d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [TaylorWilesLevelForms₂, hψ] at h
    exact h
  have hchi : chB (d.w i) (d.bQ (d.w i)) (fun j y => ψ (d.χA (d.w i) j y)) = 1 := by
    ext h
    simp only [chB, Pi.one_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [χA_w]
    split_ifs
    · rw [single_eq_groupRingFactorGenerator_pow₂, map_pow, hψi, one_pow]
    · exact map_one ψ
  have hfI : f ∈ Iso (c.D.tr (d.w i) (Ql c.l) c.ι) (Par (d.w i) (d.bQ (d.w i))) 1 := by
    have := HeckeOperatorCongruence.S_le_Iso_at c.D (by simp [(c.𝒜 k).rep.1]) (fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h])
      hA (d.w_mem i) hfS
    rwa [hchi] at this
  refine (c.𝒜 k).sph x (d.w i) (d.Q.P i) (d.taylorWilesPlace_good₂ i) (d.taylorWilesPlace_under_prime i) ?_ |>.1
  rw [Submodule.ne_bot_iff]
  refine ⟨Tr f, ⟨?_, hecke_trace_mem_invariants hfin hfI⟩, ?_⟩
  · exact doubleCoset_hecke_mem_of_stable _ _ (fun h m hm => (c.𝒜 k).stab x (d.w i) (d.taylorWilesPlace_good₂ i) h m hm) _ _ _ _ hf.1
  · intro h0
    obtain ⟨ft, e, he, hft, hred0, hred⟩ := d.exists_smul_reduction_mem_localisedForms k x hψ hf0 hf hT hV
    apply hred0
    refine ((taylorWilesResidualStep_holds c d k i _ hred).2 ?_)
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
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
theorem taylorWilesSystems_of_clause (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (hQ : ∀ (c : BaseLevelHeckeModules.Ctx) (d : BaseLevelHeckeModules.TaylorWilesLevelData₄ c), BaseLevelHeckeModules.TaylorWilesLevelData₄.TaylorWilesClause c d) : T.TaylorWilesSystemsExist₃ := by
  intro l a _ E F L _ T ρb Γ _ U Δ' D ι _ _ κ _ τ 𝒜 S hres heig hcard hcong hS hex
  let c : BaseLevelHeckeModules.Ctx := ⟨l, a, E, F, L, T, ρb, Γ, U, Δ', D, ι, κ, τ, 𝒜, S, hres, heig, hcard, hcong, hS, hex, hFm, hLoc,
    ParahoricHeckeTheory.finIdx, hH1, hH2, hTW, hRc, hHM, TaylorWilesLevels.splitDense, TaylorWilesLevels.lift, TaylorWilesLevels.jointTri, TaylorWilesLevels.hkS, TaylorWilesLevels.hkC, TaylorWilesLevels.groupRingCompleteLocal_restated,
    TaylorWilesLevels.commonEig, TaylorWilesLevels.nilRed, TaylorWilesLevels.hyp, TaylorWilesLevels.tameLog, TaylorWilesLevels.tW0unr, TaylorWilesLevels.tW0ram, TaylorWilesLevels.irrGen, TaylorWilesLevels.galConj⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  refine ⟨c.dd, c.M0, ⟨BaseLevelHeckeModules.baseLevelRankPos₄ c, BaseLevelHeckeModules.m0Base c, ⟨a, fun N hN q Q hOk => ?_⟩⟩, fun k => BaseLevelHeckeModules.baseLevelOccurrence₃ c k⟩
  exact hQ c ⟨q, N, Q, hOk, BaseLevelHeckeModules.galQ, (Nat.lt_pow_self hl).le.trans (Nat.pow_le_pow_right (by omega) hN)⟩
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
theorem BaseLevelHeckeModules.TaylorWilesLevelData₄.taylorWilesForPiece_holds (c : BaseLevelHeckeModules.Ctx) (d : BaseLevelHeckeModules.TaylorWilesLevelData₄ c) : BaseLevelHeckeModules.TaylorWilesLevelData₄.TaylorWilesForPiece c d := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i
  by_cases h : ψ (d.groupRingFactorGenerator₂ i) = 1
  · exact BaseLevelHeckeModules.TaylorWilesLevelData₄.taylorWilesForPieceCases_true c d τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i ⟨fun _ => rfl, fun _ => h⟩
  · exact BaseLevelHeckeModules.TaylorWilesLevelData₄.taylorWilesForPieceCases_false c d τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i
      ⟨fun h' => absurd h' h, fun h' => absurd h' Bool.false_ne_true⟩
theorem BaseLevelHeckeModules.TaylorWilesLevelData₄.taylorWilesClause_holds (c : BaseLevelHeckeModules.Ctx) (d : BaseLevelHeckeModules.TaylorWilesLevelData₄ c) : BaseLevelHeckeModules.TaylorWilesLevelData₄.TaylorWilesClause c d :=
  BaseLevelHeckeModules.LocalisedConstituents.levelHeckeModule_of_taylorWilesForPiece (BaseLevelHeckeModules.TaylorWilesLevelData₄.taylorWilesForPiece_holds c d) (BaseLevelHeckeModules.TaylorWilesLevelData₄.tauEx c d) (BaseLevelHeckeModules.TaylorWilesLevelData₄.qLoc c d (BaseLevelHeckeModules.TaylorWilesLevelData₄.trsBij c d))
theorem taylorWilesSystems_exist (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) : T.TaylorWilesSystemsExist₃ :=
  taylorWilesSystems_of_clause hFm hLoc hH1 hH2 hTW hRc hHM BaseLevelHeckeModules.TaylorWilesLevelData₄.taylorWilesClause_holds
end
end LR
end
end RankTwoModularityLifting
end
