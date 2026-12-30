import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.CharactersSeparatePoints
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.IwahoriRestriction
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

section gen
variable {l : ℕ} [Fact l.Prime] {Γ ι : Type}
open IntegralEigenvalues₂

theorem map_pow_of_map_comm {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {P : Module.End A (Γ → ι → A)}
    {R : Module.End B (Γ → ι → B)} (h : ∀ g, pf φ (P g) = R (pf φ g)) (n : ℕ) (g : Γ → ι → A) :
    pf φ ((P ^ n) g) = (R ^ n) (pf φ g) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

theorem red_pow {AO : Module.End (Ol l) (Γ → ι → Ol l)} {AQ : Module.End (Ql l) (Γ → ι → Ql l)}
    {AK : Module.End (kl l) (Γ → ι → kl l)}
    (hQ : ∀ g, pf (Ol l).subtype (AO g) = AQ (pf (Ol l).subtype g))
    (hK : ∀ g, pf (residue (Ol l)) (AO g) = AK (pf (residue (Ol l)) g)) (m : Ol l) (n : ℕ)
    {g : Γ → ι → Ol l} (h : ((AQ - (m : Ql l) • 1) ^ n) (pf (Ol l).subtype g) = 0) :
    ((AK - residue (Ol l) m • 1) ^ n) (pf (residue (Ol l)) g) = 0 := by
  have i1 : ∀ g, pf (Ol l).subtype ((AO - m • 1) g) = (AQ - (m : Ql l) • 1) (pf (Ol l).subtype g) := fun g => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [mapCoeff_sub, hQ, pf_smul]; rfl
  have i2 : ∀ g, pf (residue (Ol l)) ((AO - m • 1) g) =
      (AK - residue (Ol l) m • 1) (pf (residue (Ol l)) g) := fun g => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [mapCoeff_sub, hK, pf_smul]
  have h1 : ((AO - m • 1) ^ n) g = 0 := mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective (by
    rw [map_pow_of_map_comm _ i1, h, mapCoeff_zero])
  rw [← map_pow_of_map_comm _ i2, h1, mapCoeff_zero]
end gen

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l)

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

def integralGroupRingCharacter (hψ : ψ.comp d.alg = io c.E) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ol c.l :=
  ψ.codRestrict (Ol c.l) (d.psi_mem hψ)

lemma integralGroupRingCharacter_val (hψ : ψ.comp d.alg = io c.E) (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    ((d.integralGroupRingCharacter hψ x : Ol c.l) : Ql c.l) = ψ x := rfl

lemma res_single (hψ : ψ.comp d.alg = io c.E) (δ : Fin d.q → ZMod (c.l ^ d.N)) :
    residue (Ol c.l) (d.integralGroupRingCharacter hψ (AddMonoidAlgebra.single δ 1)) = 1 := by
  have h1 : (residue (Ol c.l) (d.integralGroupRingCharacter hψ (AddMonoidAlgebra.single δ 1))) ^ (c.l ^ d.N) = 1 := by
    rw [← map_pow, ← map_pow, q4_pow, map_one, map_one]
  have h2 := sub_pow_char_pow (R := kl c.l) (p := c.l) (n := d.N)
    (x := residue (Ol c.l) (d.integralGroupRingCharacter hψ (AddMonoidAlgebra.single δ 1))) (y := 1)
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
    residue (Ol c.l) (d.integralGroupRingCharacter hψ (d.χA v j y)) = 1 := by
  obtain ⟨δ, e⟩ := d.χA_single v j y
  rw [e, res_single]

lemma chi_close (hψ : ψ.comp d.alg = io c.E) (v : Pl c.L) (j : Fin c.a) (y : Fv v) :
    ‖ψ (d.χA v j y) - 1‖ < 1 := by
  have h := (ReducedTraces.res_eq_iff (d.integralGroupRingCharacter hψ (d.χA v j y)) 1).1 (by rw [res_χA, map_one])
  have h2 : ‖((d.integralGroupRingCharacter hψ (d.χA v j y) : Ol c.l) : Ql c.l) - 1‖ < 1 := by simpa using h
  exact h2

lemma res_alg (hψ : ψ.comp d.alg = io c.E) :
    (residue (Ol c.l)).comp ((d.integralGroupRingCharacter hψ).comp d.alg) = rs c.E := by
  ext o
  have : d.integralGroupRingCharacter hψ (d.alg o) = coefficientRingInclusion₂ c.E o := Subtype.ext (d.psi_alg hψ o)
  simp only [RingHom.comp_apply, this, LocalLiftingRing.coefficientResidue_eq_residue_inclusion]

lemma op_sub (hψ : ψ.comp d.alg = io c.E) (j : d.JT ⊕ Fin d.q) (g : c.Γ → c.ι → Ol c.l) :
    pf (Ol c.l).subtype (d.OpQ (Ol c.l) ((d.integralGroupRingCharacter hψ).comp d.alg) (fun v j y => d.integralGroupRingCharacter hψ (d.χA v j y)) j g) =
      d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) j (pf (Ol c.l).subtype g) :=
  d.map_levelOperator _ _ (Ol c.l).subtype j g

lemma op_res (hψ : ψ.comp d.alg = io c.E) (j : d.JT ⊕ Fin d.q) (g : c.Γ → c.ι → Ol c.l) :
    pf (residue (Ol c.l)) (d.OpQ (Ol c.l) ((d.integralGroupRingCharacter hψ).comp d.alg) (fun v j y => d.integralGroupRingCharacter hψ (d.χA v j y)) j g) =
      d.OpQ (kl c.l) (rs c.E) 1 j (pf (residue (Ol c.l)) g) := by
  have e2 : (fun (v : Pl c.L) (j : Fin c.a) (y : Fv v) => residue (Ol c.l) (d.integralGroupRingCharacter hψ (d.χA v j y))) = 1 := by
    funext v j y
    exact d.res_χA hψ v j y
  rw [d.map_levelOperator, d.res_alg hψ, e2]

theorem reduction_mem_residualLocalisedLevelForms (k : c.κ) (x : (c.𝒜 k).X) (hψ : ψ.comp d.alg = io c.E) {f : c.Γ → c.ι → Ql c.l} (hf0 : f ≠ 0)
    (hf : f ∈ (c.𝒜 k).V x ⊓ d.TaylorWilesLevelForms k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)))
    (hT : ∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1)
    (hV : ∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
      ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) :
    ∃ (ft : c.Γ → c.ι → Ol c.l) (e : Ql c.l), e ≠ 0 ∧ pf (Ol c.l).subtype ft = e • f ∧
      pf (residue (Ol c.l)) ft ≠ 0 ∧ pf (residue (Ol c.l)) ft ∈ d.LQk k := by
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₄ d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [TaylorWilesLevelForms, hψ] at h
    exact h
  obtain ⟨ft, e, he, hft, hb0, -⟩ := ReductionIsomorphism.scale c.D c.formsFreeBaseChange₂ (c.𝒜 k) hA hfS hf0
  refine ⟨ft, e, he, hft, hb0, ?_, ?_⟩
  · have h2 : pf (Ol c.l).subtype ft ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₄ d.bQ
        (fun v j y => ψ (d.χA v j y)) := by
      rw [hft]; exact Submodule.smul_mem _ _ hfS
    exact ResidualLifting.red_mem c.D hA (fun v _ j y _ => d.chi_close hψ v j y) h2
  · refine (Submodule.mem_iInf _).2 fun j => ?_
    rcases j with j | i
    · let t' : Ol c.l := (((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace
      have hf1 : f ∈ (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₄ d.bQ
          (fun v j y => ψ (d.χA v j y)) := ⟨hf.1, hfS⟩
      have he1 := SphericalAtGoodPlaces.eig c.D (c.𝒜 k) hA x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec j.1.1.1) j.1.2.2.2 hf1
      have h1 : (((d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) (.inl j)) - (t' : Ql c.l) • 1 :
          Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l)) ^ 1)
          (pf (Ol c.l).subtype ft) = 0 := by
        rw [hft, map_smul, pow_one]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        rw [levelOperator_inl, Ctx.Tw, he1, ReducedTraces.trace_gen, sub_self, smul_zero]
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

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.ResidualLifting
noncomputable section
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism CommonEigenvector₂ CongruenceKernel HeckeStability TriangularCharpoly OneDimHeckeRatio ResidualOperators₂
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem iwahoriSubgroup_le_parahoric₂ {w : Pl L} {b : Fin a → ℕ} (hm : Monotone b) : IwahoriSubgroup₃ w a ≤ Par w b :=
  Subgroup.closure_mono fun g hg => ⟨hg.1, fun i j h => hg.2 i j (Fin.lt_def.1 (hm.reflect_lt h))⟩

theorem admissible_update_iwahori {A : Type} [CommRing A] {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → A} (hQ : Adm F T Q b χ) (w : Pl L) (hb : ∀ x, b w x < a) :
    Adm F T Q (Function.update b w fun x => x.val)
      (Function.update χ w fun x => χ w ⟨b w x, hb x⟩) := by
  refine ⟨fun v hv => ?_, hQ.2⟩
  by_cases e : v = w
  · subst e
    rw [Function.update_self, Function.update_self]
    exact ⟨(hQ.1 v hv).1, fun i j h => h, fun i => i.2, fun j => (hQ.1 v hv).2.2.2 _⟩
  · rw [Function.update_of_ne e, Function.update_of_ne e]
    exact hQ.1 v hv

theorem forms_le_forms_update_iwahori {A : Type} [CommRing A] {Δ : Subgroup Γ} {τ : Γ → Matrix ι ι A} {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → A} (hQ : Adm F T Q b χ) {w : Pl L} (hw : w ∈ Q)
    (hb : ∀ x, b w x < a) :
    D.S Δ τ Q b χ ≤ D.S Δ τ Q (Function.update b w fun x => x.val)
      (Function.update χ w fun x => χ w ⟨b w x, hb x⟩) := by
  intro f hf
  have hm := (hQ.1 w hw).2.1
  have hlev : ∀ g ∈ D.lev Q (Function.update b w fun x => x.val), g ∈ D.lev Q b := by
    intro g hg
    obtain ⟨h1, h2⟩ := (CgF.mem_lev D).1 hg
    refine (CgF.mem_lev D).2 ⟨h1, fun v hv => ?_⟩
    have h3 := h2 v hv
    by_cases e : v = w
    · subst e
      rw [Function.update_self] at h3
      exact iwahoriSubgroup_le_parahoric₂ hm h3
    · rwa [Function.update_of_ne e] at h3
  refine ⟨hf.1, fun u hu x => ?_⟩
  have hu' := hlev u hu
  have hi := (CgF.mem_lev D).1 (inv_mem hu)
  have e : ∏ v ∈ Q, chB v ((Function.update b w fun x => x.val) v)
      ((Function.update χ w fun x => χ w ⟨b w x, hb x⟩) v) (D.p v u⁻¹) =
      ∏ v ∈ Q, chB v (b v) (χ v) (D.p v u⁻¹) := Finset.prod_congr rfl fun v hv => by
    by_cases ev : v = w
    · subst ev
      have h3 := hi.2 v hv
      rw [Function.update_self] at h3
      rw [Function.update_self, Function.update_self]
      exact (TameTaylorWilesSystems.ParahoricCharacters.blkIw _ v a (b v) hb A (χ v) hm (hQ.1 v hv).2.2.2 _ h3).symm
    · rw [Function.update_of_ne ev, Function.update_of_ne ev]
  show ((∏ v ∈ Q, chB v ((Function.update b w fun x => x.val) v)
      ((Function.update χ w fun x => χ w ⟨b w x, hb x⟩) v) (D.p v u⁻¹)) • τ u) *ᵥ f (x * u) = f x
  rw [e]
  exact hf.2 u hu' x

theorem ps_gen {l : ℕ} [Fact l.Prime] {E : Cf l} {Δ : Subgroup Γ} (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L} (hw : w ∈ Q) (hb : ∀ x, b w x < a)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X) {P : Ideal Zb}
    (hP : Ov w P) {f : Γ → ι → Ql l} (hf0 : f ≠ 0) (hf1 : f ∈ 𝒜.V x)
    (hfS : f ∈ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b χ)
    {ft : Γ → ι → Ol l} {e : Ql l} (hft : pf (Ol l).subtype ft = e • f)
    (hb0 : pf (residue (Ol l)) ft ≠ 0) (Ls : Finset (Fin a)) (αb : kl l)
    (hnil : ∀ s ∈ Ls, ∃ M : ℕ, ((hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ {s}) - αb • 1) ^ M)
      (pf (residue (Ol l)) ft) = 0)
    (hreg : ∀ j j', b w j ≠ b w j' → ∃ y, Valued.v y = 1 ∧ χ w ⟨b w j, hb j⟩ y ≠ χ w ⟨b w j', hb j'⟩ y) :
    ∃ co : Fin (a + 1) → Ol l, (∀ j, residue (Ol l) (co j) ≠ 0) ∧
      (∀ s ∈ Ls, residue (Ol l) (co s.succ) / residue (Ol l) (co s.castSucc) = αb) ∧
      PSg w P (𝒜.r x) ϖ (fun j => χ w ⟨b w j, hb j⟩) fun j =>
        (Ideal.absNorm w.asIdeal : Ql l) ^ j.val * (co j.succ : Ql l) / (co j.castSucc : Ql l) := by
  have hA2 := admissible_update_iwahori hQ w hb
  have hS2 := forms_le_forms_update_iwahori D (Δ := Δ) (τ := fun g => (τ g).map ((↑) : OE E → Ql l)) hQ hw hb
  have hχ2 : ∀ v ∈ Q, ∀ j y, Valued.v y = 1 →
      ‖(Function.update χ w fun x => χ w ⟨b w x, hb x⟩) v j y - 1‖ < 1 := by
    intro v hv j y hy
    by_cases e : v = w
    · subst e
      rw [Function.update_self]
      exact hχ1 v hv _ y hy
    · rw [Function.update_of_ne e]
      exact hχ1 v hv j y hy
  have hft2 : pf (Ol l).subtype ft ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q
      (Function.update b w fun x => x.val) (Function.update χ w fun x => χ w ⟨b w x, hb x⟩) := by
    rw [hft]
    exact Submodule.smul_mem _ _ ⟨hf1, hS2 hfS⟩
  obtain ⟨f2, co, hf2, hf20, hco, hrat⟩ := lift_fix D hFm hH1 𝒜 hA2 hw (Function.update_self _ _ _)
    hχ2 hq hϖ x hft2 hb0 Ls αb hnil
  have h1 := (HeckeStability.rep_Q D 𝒜).1
  have hinvQ := HeckeStability.inv_Q D 𝒜
  have hI1 := HeckeOperatorCongruence.S_le_Iso_at D h1 hinvQ hQ hw hfS
  have hI2 := HeckeOperatorCongruence.S_le_Iso_at D h1 hinvQ hA2 hw hf2.2
  rw [Function.update_self, Function.update_self] at hI2
  simp only [Function.update_self] at hco
  let u : ℕ → Ql l := fun j => if h : j < a + 1 then (co ⟨j, h⟩ : Ql l) else 1
  have hu : ∀ j (h : j < a + 1), u j = co ⟨j, h⟩ := fun j h => dif_pos h
  have hco0 : ∀ i, (co i : Ql l) ≠ 0 := fun i h => (hco i).1 (by
    have : co i = 0 := Subtype.ext h
    rw [this, map_zero])
  have hps := 𝒜.ps x w P ϖ (b w) hb (χ w) u (hQ.1 w hw).1 hP hϖ (hQ.1 w hw).2.1 (hQ.1 w hw).2.2.2 hreg
    ((Submodule.ne_bot_iff _).2 ⟨f, ⟨hf1, hI1⟩, hf0⟩) f2 ⟨hf2.1, hI2⟩ hf20 (fun j hj => by
      have hj' : j < a + 1 := by omega
      rw [hu j hj']
      exact ⟨hco0 _, (hco ⟨j, hj'⟩).2⟩)
  refine ⟨co, fun j => (hco j).1, hrat, ?_⟩
  convert hps using 2
  rename_i j
  have e1 : u (j.val + 1) = co j.succ := hu _ (by omega)
  have e2 : u j.val = co j.castSucc := hu _ (by omega)
  rw [e1, e2]
end
end TameTaylorWilesSystems.ResidualLifting
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.ResidualLifting
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {L : Fld} [NumberField L]

theorem principalSeriesType_of_iso {w : Pl L} {P : Ideal Zb} {r σ : Rep a (Ol l)} {ϖ : (Fv w)ˣ} {χ : Fin a → Fv w → Ql l}
    {c : Fin a → Ql l} (h : PSg w P r ϖ χ c) (hi : AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen r)) : PSg w P σ ϖ χ c := by
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨Y, hY⟩ := hi
  have e : ∀ g ∈ Gal L, cj (X * Y) (gen σ) g = cj X (gen r) g := fun g hg => by
    simp only [cj, hY g hg, mul_inv_rev, mul_assoc]
  refine ⟨X * Y, fun g hg => ?_, fun g hg hr => ?_⟩
  · rw [e g hg.2]; exact h1 g hg
  · rw [e g hg.2]; exact h2 g hg hr

theorem charpoly_roots_of_principalSeriesType {w : Pl L} {P : Ideal Zb} {ρb : Rep a (kl l)} {σ : Rep a (Ol l)} {ϖ : (Fv w)ˣ}
    {χ : Fin a → Fv w → Ql l} {cO : Fin a → Ol l} (hσ : σ ∈ Lifts (Gal L) ρb)
    (h : PSg w P σ ϖ χ fun j => (cO j : Ql l)) {g : G} (hl : g ∈ loc L P) (hr : rc w P g = ϖ) :
    (ρb g).val.charpoly.roots = Finset.univ.val.map fun j => residue (Ol l) (cO j) := by
  obtain ⟨X, -, hX⟩ := h
  obtain ⟨htri, hdiag, -⟩ := hX g hl hr
  have hA := TriangularCharpoly.charpoly_tri (A := (σ g).val) (X := X) htri cO hdiag
  have h1 : (ρb g).val = ((σ g).val).map (residue (Ol l)) := by
    rw [← hσ.2 _ hl.2]; rfl
  have hρc : (ρb g).val.charpoly = ∏ i : Fin a, (Polynomial.X - Polynomial.C (residue (Ol l) (cO i))) := by
    rw [h1, Matrix.charpoly_map, hA, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => by simp
  rw [hρc]
  have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i : Fin a => residue (Ol l) (cO i))
  rw [Multiset.map_map] at this
  exact this

theorem first_not {K : Type} {n : ℕ} (hn : n ≤ a) (m : Fin a → K) (αb : K)
    (hc : (Finset.univ.val.map m).count αb = n) (hl : ∀ s ∈ lastIndices a n, m s = αb) (j : Fin a)
    (hj : j.val + n < a) : m j ≠ αb := by
  intro e
  rw [Multiset.count_map] at hc
  have hF : (Finset.univ.filter fun x => αb = m x).card = n := hc
  have hs : lastIndices a n ⊆ Finset.univ.filter fun x => αb = m x := fun s hs =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hl s hs).symm⟩
  have h2 := Finset.eq_of_subset_of_card_le hs (by rw [hF, ParahoricHeckeTheory.card_lastIndices hn])
  have h3 : j ∈ lastIndices a n := by rw [h2]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm⟩
  have h4 := (Finset.mem_filter.1 h3).2
  omega

theorem div_O (x y : Ol l) (hy : residue (Ol l) y ≠ 0) : ∃ z : Ol l, (z : Ql l) = (x : Ql l) / (y : Ql l) ∧
    residue (Ol l) z = residue (Ol l) x / residue (Ol l) y := by
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hy
  have hiv : ((hu.unit⁻¹ : (Ol l)ˣ) : Ol l) * y = 1 := hu.val_inv_mul
  have h1 : (((hu.unit⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) * (y : Ql l) = 1 := congrArg Subtype.val hiv
  have h2 : residue (Ol l) ((hu.unit⁻¹ : (Ol l)ˣ) : Ol l) * residue (Ol l) y = 1 := by
    rw [← map_mul, hiv, map_one]
  refine ⟨x * ((hu.unit⁻¹ : (Ol l)ˣ) : Ol l), ?_, ?_⟩
  · show (x : Ql l) * _ = _
    rw [eq_inv_of_mul_eq_one_left h1, div_eq_mul_inv]
  · rw [map_mul, eq_inv_of_mul_eq_one_left h2, div_eq_mul_inv]
end
end TameTaylorWilesSystems.ResidualLifting

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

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

lemma taylorWilesCharacter_eq_ite (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (i : Fin d.q) (j : Fin c.a) (y : Fv (d.w i)) :
    ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockType_lt i j⟩ y) = if j.val + d.n i < c.a then 1 else
      ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := by
  rw [χA_w]
  have e := d.blockType_apply_place i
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

lemma blockIndex_eq_of_iff (i : Fin d.q) {j j' : Fin c.a} (h : j.val + d.n i < c.a ↔ j'.val + d.n i < c.a) :
    d.bQ (d.w i) j = d.bQ (d.w i) j' := by
  rw [d.blockType_apply_place i]
  split_ifs
  · rfl
  · simp only [b2, h]

lemma residueMap_eigenvalue_ne_zero (i : Fin d.q) : rs c.E (d.Q.α i) ≠ 0 := by
  intro h0
  have h1 := d.ok.eig i
  rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at h1
  have h2 := Matrix.det_eq_sign_charpoly_coeff (c.ρb (d.Q.φ i)).val
  rw [h1, mul_zero] at h2
  exact (Matrix.isUnits_det_units (c.ρb (d.Q.φ i))).ne_zero h2

theorem taylorWilesForPieceCases_false (c : Ctx) (d : TaylorWilesLevelData₃ c) : TaylorWilesForPieceCases c d false := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i hne
  have hne' : ψ (d.groupRingFactorGenerator i) ≠ 1 := fun e => by simpa using hne.1 e
  obtain ⟨ft, e, -, hft, hb0, hy⟩ := d.reduction_mem_residualLocalisedLevelForms k x hψ hf0 hf hT hV
  have hnil := fun s hs => ((taylorWilesResidualStep₂ c d) k i _ hy).1 s hs
  obtain ⟨y₁, hy₁, hℓ⟩ := d.ℓ_surj i 1
  obtain ⟨ψ₁, hψdef⟩ : ∃ ψ₁ : Fv (d.w i) → Ql c.l,
      ψ₁ = fun y => ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := ⟨_, rfl⟩
  have hψ₁ : ψ₁ y₁ ≠ 1 := by rw [hψdef]; beta_reduce; rw [hℓ]; exact hne'
  have hT₁ : IsTameChar (d.w i) ψ₁ := by rw [hψdef]; exact GroupRingTwist.tame_map ψ (d.tame_log i)
  have hχ : ∀ j y, ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockType_lt i j⟩ y) =
      if j.val + d.n i < c.a then 1 else ψ₁ y := fun j y => by rw [hψdef]; exact d.taylorWilesCharacter_eq_ite ψ i j y
  have hreg : ∀ j j', d.bQ (d.w i) j ≠ d.bQ (d.w i) j' → ∃ y, Valued.v y = 1 ∧
      ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockType_lt i j⟩ y) ≠
        ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j', d.blockType_lt i j'⟩ y) := by
    intro j j' hb
    refine ⟨y₁, hy₁, ?_⟩
    rw [hχ, hχ]
    by_cases h1 : j.val + d.n i < c.a <;> by_cases h2 : j'.val + d.n i < c.a
    · exact absurd (d.blockIndex_eq_of_iff i (iff_of_true h1 h2)) hb
    · rw [if_pos h1, if_neg h2]; exact hψ₁.symm
    · rw [if_neg h1, if_pos h2]; exact hψ₁
    · exact absurd (d.blockIndex_eq_of_iff i (iff_of_false h1 h2)) hb
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaces₄ d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [TaylorWilesLevelForms, hψ] at h
    exact h
  obtain ⟨co, hc0, hrat, hPS⟩ := ResidualLifting.ps_gen c.D c.formsFreeBaseChange₂ c.h1 (c.𝒜 k) (d.q2_adm ψ) (d.w_mem i) (d.blockType_lt i)
    (fun v _ j y _ => d.chi_close hψ v j y) (Or.inl (d.norm_one i)) (d.ϖ_spec i).2 x (d.taylorWilesPlace_liesOver i) hf0 hf.1 hfS hft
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
        fun j y => ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockType_lt i j⟩ y) := by
      funext j y
      rw [hχ]
      split_ifs <;> rfl
    rw [e1, e2]
    exact h
  have hrc := (d.ϖ_spec i).1.symm
  have hD := ((c.galConj c.L).2 (d.Q.P i) _ _ (d.taylorWilesPlace_liesOver i).1 (d.w_frob i) (d.w_frob i)).1
  have hloc : (d.Q.φ i)⁻¹ ∈ loc c.L (d.Q.P i) := ⟨Subgroup.inv_mem _ hD, Subgroup.inv_mem _ (d.w_frob i).1⟩
  have hroots := ResidualLifting.charpoly_roots_of_principalSeriesType hσ hPS2 hloc hrc
  have hlast : ∀ s ∈ lastIndices c.a (d.n i), residue (Ol c.l) (cO s) = d.αb i := fun s hs => by
    rw [hcR]; exact hrat s hs
  have hfirst := ResidualLifting.first_not (d.n_le i) (fun j => residue (Ol c.l) (cO j)) (d.αb i)
    (by rw [← hroots]; rfl) hlast
  have hα1 : residue (Ol c.l) (coefficientRingInclusion₂ c.E (d.Q.α i)) ≠ 0 := d.residueMap_eigenvalue_ne_zero i
  obtain ⟨z, hz1, hz2⟩ := ResidualLifting.div_O 1 (coefficientRingInclusion₂ c.E (d.Q.α i)) hα1
  have hz1' : (z : Ql c.l) = (d.Q.α i : Ql c.l)⁻¹ := by
    rw [hz1]; simp; rfl
  have hz2' : residue (Ol c.l) z = d.αb i := by
    rw [hz2, map_one, one_div]; rfl
  have hα : (d.Q.α i : Ql c.l) ≠ 0 := fun h => hα1 (by
    have : coefficientRingInclusion₂ c.E (d.Q.α i) = 0 := Subtype.ext h
    rw [this, map_zero])
  have R := c.tw0ram c.l c.a c.L (d.w i) (d.Q.P i) σ (d.ϖ (d.w i)) (d.n i) ψ₁ (fun j => (cO j : Ql c.l))
    (d.Q.φ i) (τ i) (d.Q.α i) c.rc (d.taylorWilesPlace_liesOver i) hσ.1 (d.ϖ_spec i).2 hT₁ ⟨y₁, hy₁, hψ₁⟩ hPS2 (d.w_frob i) hrc hα
    (fun j hj => by
      rw [← hz1']
      exact (ReducedTraces.res_eq_iff _ _).1 ((hlast j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).trans hz2'.symm))
    (fun j hj => by
      rw [← hz1']
      exact fun h => hfirst j hj (((ReducedTraces.res_eq_iff _ _).2 h).trans hz2'))
    (hτ i).1
  have e3 : ψ₁ (rc (d.w i) (d.Q.P i) (τ i)) = ψ (d.groupRingFactorGenerator i) := by
    rw [hψdef]; beta_reduce; rw [(hτ i).2]; rfl
  rw [e3] at R
  exact R
end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
