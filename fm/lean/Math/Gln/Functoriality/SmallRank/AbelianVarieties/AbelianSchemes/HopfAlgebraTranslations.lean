import Mathlib
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open WithConv TensorProduct Coalgebra Bialgebra
noncomputable section
namespace UnitaryShimuraModels.HopfAlgebraTranslation

variable {κ H : Type} [Field κ] [CommRing H] [HopfAlgebra κ H]

abbrev Pt (κ H : Type) [Field κ] [CommRing H] [HopfAlgebra κ H] := WithConv (H →ₐ[κ] κ)

theorem conv_mul_apply_groupLike {B : Type} [CommRing B] [Algebra κ B] (φ ψ : WithConv (H →ₐ[κ] B)) {g : H}
    (hg : IsGroupLikeElem κ g) : (φ * ψ) g = φ g * ψ g := by
  rw [AlgHom.convMul_apply, hg.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]

def up (B : Type) [CommRing B] [Algebra κ B] (y : Pt κ H) : WithConv (H →ₐ[κ] B) :=
  toConv ((Algebra.ofId κ B).comp y.ofConv)
def convolutionId (κ H : Type) [Field κ] [CommRing H] [HopfAlgebra κ H] : WithConv (H →ₐ[κ] H) := toConv (AlgHom.id κ H)
def R (y : Pt κ H) : H →ₐ[κ] H := (convolutionId κ H * up H y).ofConv

theorem up_self (y : Pt κ H) : up κ y = y := by
  apply ofConv_injective
  ext x
  simp [up]

theorem comp_R {B : Type} [CommRing B] [Algebra κ B] (σ : H →ₐ[κ] B) (y : Pt κ H) :
    toConv (σ.comp (R y)) = toConv σ * up B y := by
  apply ofConv_injective
  refine (AlgHom.comp_convMul_distrib σ (convolutionId κ H) (up H y)).trans ?_
  have e : toConv (σ.comp (up H y).ofConv) = up B y := by
    apply ofConv_injective
    ext x
    simp [up, Algebra.ofId_apply]
  rw [e]
  rfl

theorem pt_R (z y : Pt κ H) : toConv (z.ofConv.comp (R y)) = z * y := by
  rw [comp_R, up_self]

theorem pt_R_apply (z y : Pt κ H) (f : H) : (z * y) f = z (R y f) := by
  rw [← pt_R]; rfl

theorem up_one (B : Type) [CommRing B] [Algebra κ B] : up B (1 : Pt κ H) = 1 := rfl

theorem up_mul (B : Type) [CommRing B] [Algebra κ B] (y z : Pt κ H) : up B (y * z) = up B y * up B z := by
  apply ofConv_injective
  exact AlgHom.comp_convMul_distrib (Algebra.ofId κ B) y z

theorem R_one : R (1 : Pt κ H) = AlgHom.id κ H := by
  rw [R, up_one, mul_one]; rfl

theorem R_mul (y z : Pt κ H) : R (y * z) = (R y).comp (R z) := by
  apply toConv_injective
  have e1 : toConv (R (y * z)) = convolutionId κ H * up H (y * z) := rfl
  have e2 : toConv (R y) = convolutionId κ H * up H y := rfl
  rw [comp_R, e1, e2, up_mul, mul_assoc]

theorem counit_R (y : Pt κ H) (f : H) : counit (R := κ) (R y f) = y f := by
  have := pt_R_apply 1 y f
  rw [one_mul] at this
  exact this.symm

theorem R_gl (y : Pt κ H) {g : H} (hg : IsGroupLikeElem κ g) : R y g = y g • g := by
  change (convolutionId κ H * up H y) g = _
  rw [conv_mul_apply_groupLike _ _ hg, Algebra.smul_def, mul_comm]
  rfl

theorem R_comm [IsCocomm κ H] (y z : Pt κ H) : (R y).comp (R z) = (R z).comp (R y) := by
  rw [← R_mul, ← R_mul, mul_comm]

theorem sep [IsAlgClosed κ] [Algebra.FiniteType κ H] [IsReduced H] {f : H} (hf : f ≠ 0) :
    ∃ y : H →ₐ[κ] κ, y f ≠ 0 := by
  haveI : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := κ)
  have hrad : (⊥ : Ideal H).IsRadical := fun x ⟨n, hn⟩ => by
    rw [Ideal.mem_bot] at hn ⊢; exact IsNilpotent.eq_zero ⟨n, hn⟩
  have h0 : (⊥ : Ideal H).jacobson = ⊥ := IsJacobsonRing.out ‹_› hrad
  have h1 : f ∉ (⊥ : Ideal H).jacobson := by rw [h0]; exact hf
  rw [Ideal.jacobson, Ideal.mem_sInf] at h1
  push Not at h1
  obtain ⟨m, ⟨-, hm⟩, hfm⟩ := h1
  letI := Ideal.Quotient.field m
  haveI : Module.Finite κ (H ⧸ m) := finite_of_finite_type_of_isJacobsonRing κ (H ⧸ m)
  let r : (H ⧸ m) →ₐ[κ] κ := IsAlgClosed.lift
  refine ⟨r.comp (Ideal.Quotient.mkₐ κ m), fun h => hfm ?_⟩
  have : Ideal.Quotient.mk m f = 0 := r.toRingHom.injective (by simpa using h)
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

theorem tensor_eq_zero_of_forall_points [IsAlgClosed κ] [Algebra.FiniteType κ H] [IsReduced H] (t : H ⊗[κ] H)
    (ht : ∀ y : H →ₐ[κ] κ, Algebra.TensorProduct.lift (AlgHom.id κ H) ((Algebra.ofId κ H).comp y)
      (fun _ _ => .all ..) t = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace κ H
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := H) b
  suffices e t = 0 by simpa using this
  ext i
  by_contra hne
  obtain ⟨y, hy⟩ := sep (κ := κ) hne
  have h1 := ht y
  have h2 : t = (e t).sum fun j n => b j ⊗ₜ[κ] n := by
    have h := congrArg (fun L => L (e t)) (TensorProduct.equivFinsuppOfBasisLeft_symm (N := H) b)
    simp only [LinearEquiv.coe_coe] at h
    have h' : e.symm (e t) = _ := h
    rw [LinearEquiv.symm_apply_apply] at h'
    exact h'
  rw [h2, Finsupp.sum, map_sum] at h1
  have h3 : ∑ j ∈ (e t).support, y ((e t) j) • b j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def, mul_comm]
    rfl
  have h4 := congrArg (fun v => b.repr v i) h3
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h4
  simp only [mul_ite, mul_one, mul_zero] at h4
  rw [Finset.sum_ite_eq'] at h4
  have hmem : i ∈ (e t).support := Finsupp.mem_support_iff.2 hne
  rw [if_pos hmem] at h4
  exact hy h4

theorem lf (f : H) : ∃ W : Submodule κ H, FiniteDimensional κ W ∧ f ∈ W ∧ ∀ (y : Pt κ H), ∀ w ∈ W, R y w ∈ W := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary κ f
  let S : Submodule κ H := Submodule.span κ (𝓡.left '' (𝓡.index : Set _))
  haveI : FiniteDimensional κ S := FiniteDimensional.span_of_finite κ (𝓡.index.finite_toSet.image _)
  have hRS : ∀ y : Pt κ H, R y f ∈ S := fun y => by
    change (convolutionId κ H * up H y) f ∈ S
    rw [AlgHom.convMul_apply, ← 𝓡.eq, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Algebra.TensorProduct.lift_tmul]
    have : (up H y) (𝓡.right i) = algebraMap κ H (y (𝓡.right i)) := rfl
    rw [this, ← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  let W : Submodule κ H := Submodule.span κ (Set.range fun y : Pt κ H => R y f)
  have hWS : W ≤ S := Submodule.span_le.2 (by rintro _ ⟨y, rfl⟩; exact hRS y)
  refine ⟨W, Submodule.finiteDimensional_of_le hWS, ?_, fun y w hw => ?_⟩
  · refine Submodule.subset_span ⟨1, ?_⟩
    change R 1 f = f
    rw [R_one]; rfl
  · have : W.map (R y).toLinearMap ≤ W := Submodule.map_span_le _ _ _ |>.2 (by
      rintro _ ⟨z, rfl⟩
      refine Submodule.subset_span ⟨y * z, ?_⟩
      change R (y * z) f = R y (R z f)
      rw [R_mul]; rfl)
    exact this ⟨w, hw, rfl⟩
end UnitaryShimuraModels.HopfAlgebraTranslation
end
end
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open WithConv TensorProduct Coalgebra Bialgebra Module
noncomputable section
namespace UnitaryShimuraModels.HopfAlgebraTranslation

variable {κ H : Type} [Field κ] [CommRing H] [HopfAlgebra κ H]

theorem common_eig [IsAlgClosed κ] : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module κ V] [FiniteDimensional κ V]
    [Nontrivial V] (ι : Type) (T : ι → End κ V), finrank κ V = n → (∀ i j, Commute (T i) (T j)) →
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ μ : κ, T i v = μ • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ ι T hn hc
    by_cases hall : ∀ i, ∃ μ : κ, ∀ v, T i v = μ • v
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun i => (hall i).imp fun μ h => h v⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T i)
      let E := Module.End.eigenspace (T i) μ
      have hEtop : E ≠ ⊤ := fun h => by
        obtain ⟨v, hv⟩ := hi μ
        have : v ∈ E := h ▸ Submodule.mem_top
        exact hv (Module.End.mem_eigenspace_iff.1 this)
      have hEbot : E ≠ ⊥ := hμ
      haveI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.2 hEbot
      have hst : ∀ j, ∀ x ∈ E, T j x ∈ E := fun j x hx => by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have := LinearMap.congr_fun (hc i j).eq x
        simp only [Module.End.mul_apply] at this
        rw [this, hx, map_smul]
      obtain ⟨v, hv, hv'⟩ := ih (finrank κ E) (hn ▸ Submodule.finrank_lt hEtop) E ι
        (fun j => (T j).restrict (hst j)) rfl (fun a b => by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          exact LinearMap.congr_fun (hc a b).eq x.1)
      refine ⟨v.1, fun h => hv (Subtype.ext h), fun j => ?_⟩
      obtain ⟨ν, hν⟩ := hv' j
      exact ⟨ν, congrArg Subtype.val hν⟩

theorem eig_pow {V : Type} [AddCommGroup V] [Module κ V] (T : End κ V) {v : V} {μ : κ} (c : κ) (h : T v = μ • v)
    (k : ℕ) : ((T - c • (1 : End κ V)) ^ k) v = (μ - c) ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, h, pow_succ']
    simp only [LinearMap.smul_apply, Module.End.one_apply, smul_smul, ← sub_smul, mul_comm]

variable [IsAlgClosed κ] [IsCocomm κ H] [Algebra.FiniteType κ H] [IsReduced H]

def TranslationLinearMap₂ (y : Pt κ H) : End κ H := (R y).toLinearMap

theorem commute_Rl (y z : Pt κ H) : Commute (TranslationLinearMap₂ y) (TranslationLinearMap₂ z) := by
  apply LinearMap.ext
  intro f
  exact DFunLike.congr_fun (R_comm y z) f

def GeneralisedWeightSpace (c : Pt κ H → κ) : Submodule κ H := ⨅ y, (TranslationLinearMap₂ y).maxGenEigenspace (c y)

theorem mem_generalisedWeightSpace_iff {c : Pt κ H → κ} {f : H} : f ∈ GeneralisedWeightSpace c ↔ ∀ y, ∃ k : ℕ, ((TranslationLinearMap₂ y - c y • (1 : End κ H)) ^ k) f = 0 := by
  simp only [GeneralisedWeightSpace, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]

theorem R_mem_WS (c : Pt κ H → κ) (z : Pt κ H) {f : H} (hf : f ∈ GeneralisedWeightSpace c) : R z f ∈ GeneralisedWeightSpace c := by
  simp only [GeneralisedWeightSpace, Submodule.mem_iInf] at hf ⊢
  exact fun y => Module.End.mapsTo_maxGenEigenspace_of_comm (commute_Rl y z) (c y) (hf y)

theorem char_of_eig {w : H} (hw : w ≠ 0) {c : Pt κ H → κ} (h : ∀ y, R y w = c y • w) :
    ∃ g : GroupLike κ H, ∀ y : Pt κ H, y g.val = c y := by
  have he : ∀ y : Pt κ H, y w = c y * counit (R := κ) w := fun y => by
    rw [← counit_R, h, map_smul, smul_eq_mul]
  have hε : counit (R := κ) w ≠ 0 := fun h0 => by
    obtain ⟨y, hy⟩ := sep (κ := κ) hw
    exact hy (by have := he (toConv y); rw [h0, mul_zero] at this; exact this)
  set g : H := (counit (R := κ) w)⁻¹ • w with hg
  have hyg : ∀ y : Pt κ H, y g = c y := fun y => by
    have : y g = (counit (R := κ) w)⁻¹ * y w := by
      rw [hg]; exact map_smul y.ofConv _ _
    rw [this, he]; field_simp
  have hRg : ∀ y : Pt κ H, R y g = c y • g := fun y => by
    rw [hg, map_smul, h, smul_comm]
  have hgl : IsGroupLikeElem κ g := by
    refine ⟨?_, ?_⟩
    · rw [hg, map_smul, smul_eq_mul]; field_simp
    · rw [← sub_eq_zero]
      apply tensor_eq_zero_of_forall_points (κ := κ)
      intro y
      rw [map_sub, sub_eq_zero, Algebra.TensorProduct.lift_tmul]
      have e1 := hRg (toConv y)
      have e2 := hyg (toConv y)
      have e3 : R (toConv y) g = (convolutionId κ H * up H (toConv y)) g := rfl
      rw [e3, AlgHom.convMul_apply] at e1
      refine e1.trans ?_
      change c (toConv y) • g = g * algebraMap κ H (y g)
      have e4 : y g = c (toConv y) := e2
      rw [e4, Algebra.smul_def, mul_comm]
  exact ⟨⟨g, hgl⟩, hyg⟩

theorem coe_pow_restrict {W : Submodule κ H} {A : End κ H} (hA : ∀ w ∈ W, A w ∈ W) (c : κ) (k : ℕ) (v : W) :
    (((A.restrict hA - c • (1 : End κ W)) ^ k) v : H) = ((A - c • (1 : End κ H)) ^ k) (v : H) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    rfl

theorem decomp (f : H) : f ∈ ⨆ g : GroupLike κ H, GeneralisedWeightSpace (fun y : Pt κ H => y g.val) := by
  obtain ⟨W, hfd, hf, hst⟩ := lf (κ := κ) f
  let Rw : Pt κ H → End κ W := fun y => (TranslationLinearMap₂ y).restrict (hst y)
  have hcomm : ∀ y z, Commute (Rw y) (Rw z) := fun y z => by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (commute_Rl y z).eq x.1
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute Rw
    (fun i j _ => hcomm i j) (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  have key : ∀ c : Pt κ H → κ, (⨅ y, (Rw y).maxGenEigenspace (c y)).map W.subtype ≤
      ⨆ g : GroupLike κ H, GeneralisedWeightSpace (fun y : Pt κ H => y g.val) := by
    intro c
    set V := ⨅ y, (Rw y).maxGenEigenspace (c y) with hVdef
    by_cases hV : V = ⊥
    · rw [hV, Submodule.map_bot]; exact bot_le
    haveI : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hV
    have hstable : ∀ y, ∀ v ∈ V, Rw y v ∈ V := fun y v hv => by
      simp only [hVdef, Submodule.mem_iInf] at hv ⊢
      exact fun z => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm z y) (c z) (hv z)
    obtain ⟨v, hv0, hv⟩ := common_eig _ V (Pt κ H) (fun y => (Rw y).restrict (hstable y)) rfl (fun a b => by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact LinearMap.congr_fun (hcomm a b).eq x.1)
    choose μ hμ using hv
    have hμ' : ∀ y, Rw y v.1 = μ y • v.1 := fun y => congrArg Subtype.val (hμ y)
    have hv0' : v.1 ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hμc : ∀ y, μ y = c y := fun y => by
      have hmem : v.1 ∈ (Rw y).maxGenEigenspace (c y) := (Submodule.mem_iInf _).1 v.2 y
      obtain ⟨k, hk⟩ := Module.End.mem_maxGenEigenspace _ _ _ |>.1 hmem
      rw [eig_pow _ _ (hμ' y)] at hk
      rcases smul_eq_zero.1 hk with h | h
      · exact sub_eq_zero.1 (by
          by_contra hne
          exact pow_ne_zero k hne h)
      · exact absurd h hv0'
    have hw0 : (v.1 : H) ≠ 0 := fun h => hv0' (Subtype.ext h)
    obtain ⟨g, hg⟩ := char_of_eig hw0 (c := c) (fun y => by
      have := congrArg Subtype.val (hμ' y)
      rw [hμc] at this
      exact this)
    have hcg : c = fun y : Pt κ H => y g.val := funext fun y => (hg y).symm
    refine le_trans ?_ (le_iSup _ g)
    rw [← hcg]
    rintro _ ⟨u, hu, rfl⟩
    refine mem_generalisedWeightSpace_iff.2 fun y => ?_
    have hmem : u ∈ (Rw y).maxGenEigenspace (c y) := (Submodule.mem_iInf _).1 hu y
    obtain ⟨k, hk⟩ := Module.End.mem_maxGenEigenspace _ _ _ |>.1 hmem
    refine ⟨k, ?_⟩
    have := coe_pow_restrict (A := TranslationLinearMap₂ y) (hst y) (c y) k u
    rw [← Subtype.coe_mk (u : H) u.2] at this
    change _ = ((TranslationLinearMap₂ y - c y • (1 : End κ H)) ^ k) (u : H) at this
    rw [Submodule.subtype_apply, ← this]
    have h2 : ((Rw y - c y • (1 : End κ W)) ^ k) u = 0 := hk
    exact congrArg Subtype.val h2
  have h1 : (⟨f, hf⟩ : W) ∈ ⨆ c : Pt κ H → κ, ⨅ y, (Rw y).maxGenEigenspace (c y) := htop ▸ Submodule.mem_top
  have h2 : f ∈ (⨆ c : Pt κ H → κ, ⨅ y, (Rw y).maxGenEigenspace (c y)).map W.subtype := ⟨_, h1, rfl⟩
  rw [Submodule.map_iSup] at h2
  exact iSup_le key h2
end UnitaryShimuraModels.HopfAlgebraTranslation
end
end
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open WithConv TensorProduct Coalgebra Bialgebra Module
open scoped Classical
noncomputable section
namespace UnitaryShimuraModels.HopfAlgebraTranslation

variable {κ H : Type} [Field κ] [CommRing H] [HopfAlgebra κ H]

theorem leibniz (T : H →ₐ[κ] H) (a b : κ) : ∀ (N n m : ℕ) (f g : H), n + m ≤ N →
    ((T.toLinearMap - a • (1 : End κ H)) ^ n) f = 0 → ((T.toLinearMap - b • (1 : End κ H)) ^ m) g = 0 →
    ((T.toLinearMap - (a * b) • (1 : End κ H)) ^ (n + m)) (f * g) = 0 := by
  intro N
  induction N with
  | zero =>
    intro n m f g h hf _
    obtain rfl : n = 0 := by omega
    obtain rfl : m = 0 := by omega
    simp only [pow_zero, Module.End.one_apply] at hf ⊢
    simp [hf]
  | succ N ih =>
    intro n m f g h hf hg
    rcases n with _ | n
    · simp only [pow_zero, Module.End.one_apply] at hf
      simp [hf]
    rcases m with _ | m
    · simp only [pow_zero, Module.End.one_apply] at hg
      simp [hg]
    set A := T.toLinearMap - a • (1 : End κ H) with hA
    set B := T.toLinearMap - b • (1 : End κ H) with hB
    set D := T.toLinearMap - (a * b) • (1 : End κ H) with hD
    have hTB : Commute T.toLinearMap B := by
      rw [hB]; exact (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
    have hexp : D (f * g) = A f * T g + (a • f) * B g := by
      have dA : A f = T f - a • f := by simp [hA]
      have dB : B g = T g - b • g := by simp [hB]
      have dD : D (f * g) = T (f * g) - (a * b) • (f * g) := by simp [hD]
      rw [dD, dA, dB, map_mul]
      simp only [Algebra.smul_def, map_mul]
      ring
    have e1 : (A ^ n) (A f) = 0 := by rw [← Module.End.mul_apply, ← pow_succ]; exact hf
    have e2 : (B ^ (m + 1)) (T g) = 0 := by
      have := (hTB.pow_right (m + 1)).eq
      have h2 := LinearMap.congr_fun this g
      simp only [Module.End.mul_apply] at h2
      rw [← AlgHom.toLinearMap_apply, ← h2, hg, map_zero]
    have e3 : (A ^ (n + 1)) (a • f) = 0 := by rw [map_smul, hf, smul_zero]
    have e4 : (B ^ m) (B g) = 0 := by rw [← Module.End.mul_apply, ← pow_succ]; exact hg
    have i1 := ih n (m + 1) _ _ (by omega) e1 e2
    have i2 := ih (n + 1) m _ _ (by omega) e3 e4
    have hk : n + 1 + (m + 1) = (n + (m + 1)) + 1 := by omega
    have hk2 : n + 1 + m = n + (m + 1) := by omega
    rw [hk, pow_succ, Module.End.mul_apply, hexp, map_add, i1, zero_add]
    rw [hk2] at i2
    exact i2

variable [IsAlgClosed κ] [IsCocomm κ H] [Algebra.FiniteType κ H] [IsReduced H]

variable (κ H) in
abbrev AdditiveGroupLike : Type := Additive (GroupLike κ H)

variable (κ H) in
def 𝒜 (χ : AdditiveGroupLike κ H) : Submodule κ H := GeneralisedWeightSpace (fun y : Pt κ H => y (Additive.toMul χ).val)

theorem gl_mem (g : GroupLike κ H) : g.val ∈ 𝒜 κ H (Additive.ofMul g) := by
  refine mem_generalisedWeightSpace_iff.2 fun y => ⟨1, ?_⟩
  have := R_gl y g.2
  simp only [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  exact sub_eq_zero.2 this

theorem mul_mem_𝒜 {χ χ' : AdditiveGroupLike κ H} {f f' : H} (hf : f ∈ 𝒜 κ H χ) (hf' : f' ∈ 𝒜 κ H χ') :
    f * f' ∈ 𝒜 κ H (χ + χ') := by
  refine mem_generalisedWeightSpace_iff.2 fun y => ?_
  obtain ⟨n, hn⟩ := mem_generalisedWeightSpace_iff.1 hf y
  obtain ⟨m, hm⟩ := mem_generalisedWeightSpace_iff.1 hf' y
  refine ⟨n + m, ?_⟩
  have e : y (Additive.toMul (χ + χ')).val = y (Additive.toMul χ).val * y (Additive.toMul χ').val :=
    map_mul y.ofConv _ _
  rw [e]
  exact leibniz (R y) _ _ _ n m f f' le_rfl hn hm

theorem ev_inj {g g' : GroupLike κ H} (h : ∀ y : Pt κ H, y g.val = y g'.val) : g = g' := by
  by_contra hne
  have : g.val - g'.val ≠ 0 := sub_ne_zero.2 fun e => hne (GroupLike.ext e)
  obtain ⟨y, hy⟩ := sep (κ := κ) this
  exact hy (by rw [map_sub]; exact sub_eq_zero.2 (h (toConv y)))

theorem internal : DirectSum.IsInternal (𝒜 κ H) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (TranslationLinearMap₂ (κ := κ) (H := H))
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (commute_Rl j i) φ)
    refine h.comp (f := fun χ : AdditiveGroupLike κ H => fun y : Pt κ H => y (Additive.toMul χ).val) fun χ χ' e => ?_
    exact Additive.toMul.injective (ev_inj fun y => congrFun e y)
  · rw [eq_top_iff]
    intro f _
    exact (iSup_le fun g => le_iSup (𝒜 κ H) (Additive.ofMul g)) (decomp f)

instance grAlg : GradedAlgebra (𝒜 κ H) :=
  { one_mem := gl_mem (1 : GroupLike κ H)
    mul_mem := fun _ _ _ _ hf hf' => mul_mem_𝒜 hf hf'
    toDecomposition := (internal (κ := κ) (H := H)).chooseDecomposition }

section E
variable {B : Type} [CommRing B] [Algebra κ B]

def GradedPieceHom (t : GroupLike κ H →* Bˣ) (χ : AdditiveGroupLike κ H) : 𝒜 κ H χ →ₗ[κ] B :=
  (LinearMap.toSpanSingleton κ B (t (Additive.toMul χ) : B)).comp ((counit (R := κ) (A := H)).comp (𝒜 κ H χ).subtype)

theorem Ef_gradedOne (t : GroupLike κ H →* Bˣ) : GradedPieceHom t 0 (GradedMonoid.GOne.one (A := fun χ => ↥(𝒜 κ H χ))) = 1 := by
  change counit (R := κ) (1 : H) • (t 1 : B) = 1
  simp

theorem Ef_gradedMul (t : GroupLike κ H →* Bˣ) {i j : AdditiveGroupLike κ H} (ai : 𝒜 κ H i) (aj : 𝒜 κ H j) :
    GradedPieceHom t (i + j) (GradedMonoid.GMul.mul (A := fun χ => ↥(𝒜 κ H χ)) ai aj) = GradedPieceHom t i ai * GradedPieceHom t j aj := by
  change counit (R := κ) ((ai : H) * aj) • (t (Additive.toMul (i + j)) : B) =
    (counit (R := κ) (ai : H) • (t (Additive.toMul i) : B)) * (counit (R := κ) (aj : H) • (t (Additive.toMul j) : B))
  rw [toMul_add, map_mul t, Units.val_mul, Bialgebra.counit_mul, smul_mul_smul_comm]

def E (t : GroupLike κ H →* Bˣ) : H →ₐ[κ] B :=
  (DirectSum.toAlgebra κ (fun χ => 𝒜 κ H χ) (GradedPieceHom t) (Ef_gradedOne t) (Ef_gradedMul t)).comp
    (DirectSum.decomposeAlgEquiv (𝒜 κ H)).toAlgHom

theorem E_apply (t : GroupLike κ H →* Bˣ) {χ : AdditiveGroupLike κ H} {f : H} (hf : f ∈ 𝒜 κ H χ) :
    E t f = counit (R := κ) f • (t (Additive.toMul χ) : B) := by
  change DirectSum.toAlgebra κ (fun χ => 𝒜 κ H χ) (GradedPieceHom t) (Ef_gradedOne t) (Ef_gradedMul t) (DirectSum.decompose (𝒜 κ H) f) = _
  rw [DirectSum.decompose_of_mem (𝒜 κ H) hf, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (fun i => (GradedPieceHom t i).toAddMonoidHom) (Ef_gradedOne t) (fun {i j} a b => Ef_gradedMul t a b) χ ⟨f, hf⟩

theorem top_𝒜 : ⨆ χ, 𝒜 κ H χ = ⊤ := (internal (κ := κ) (H := H)).submodule_iSup_eq_top

theorem lin_ext {M : Type} [AddCommGroup M] [Module κ M] (L L' : H →ₗ[κ] M)
    (h : ∀ χ f, f ∈ 𝒜 κ H χ → L f = L' f) : L = L' := by
  have h1 : ⊤ ≤ LinearMap.eqLocus L L' := by
    rw [← top_𝒜 (κ := κ) (H := H)]
    exact iSup_le fun χ f hf => h χ f hf
  ext f
  exact h1 Submodule.mem_top

theorem E_gl (t : GroupLike κ H →* Bˣ) (g : GroupLike κ H) : E t g.val = t g := by
  rw [E_apply t (gl_mem g), g.2.counit_eq_one, one_smul]
  rfl

theorem E_comp {B' : Type} [CommRing B'] [Algebra κ B'] (σ : B →ₐ[κ] B') (t : GroupLike κ H →* Bˣ) :
    σ.comp (E t) = E ((Units.map (σ : B →* B')).comp t) := by
  apply AlgHom.toLinearMap_injective
  apply lin_ext
  intro χ f hf
  change σ (E t f) = E _ f
  rw [E_apply _ hf, E_apply _ hf, map_smul]
  rfl
end E

variable (t t' : GroupLike κ H →* κˣ)

theorem R_E {χ : AdditiveGroupLike κ H} {f : H} (hf : f ∈ 𝒜 κ H χ) :
    R (toConv (E t)) f = (t (Additive.toMul χ) : κ) • f := by
  by_contra hne
  obtain ⟨z, hz⟩ := sep (κ := κ) (sub_ne_zero.2 hne)
  apply hz
  have h1 : (toConv z * toConv (E t)) f = z (R (toConv (E t)) f) := pt_R_apply (toConv z) _ f
  have h2 : (toConv (E t) * toConv z) f = E t (R (toConv z) f) := pt_R_apply _ _ f
  have hm : R (toConv z) f ∈ 𝒜 κ H χ := R_mem_WS _ _ hf
  rw [mul_comm, h2, E_apply t hm] at h1
  have h3 : counit (R := κ) (R (toConv z) f) = z f := counit_R _ _
  rw [h3] at h1
  rw [map_sub, map_smul, ← h1, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

theorem E_mul : toConv (E (t * t')) = toConv (E t) * toConv (E t') := by
  apply ofConv_injective
  apply AlgHom.toLinearMap_injective
  apply lin_ext
  intro χ f hf
  change E (t * t') f = (toConv (E t) * toConv (E t')) f
  rw [pt_R_apply, R_E t' hf]
  change _ = E t ((t' (Additive.toMul χ) : κ) • f)
  rw [map_smul, E_apply _ hf, E_apply _ hf, MonoidHom.mul_apply, Units.val_mul]
  simp only [smul_eq_mul]
  ring

theorem E_one : toConv (E (1 : GroupLike κ H →* κˣ)) = 1 := by
  apply ofConv_injective
  apply AlgHom.toLinearMap_injective
  apply lin_ext
  intro χ f hf
  change E 1 f = (1 : Pt κ H) f
  rw [E_apply _ hf]
  simp [AlgHom.convOne_apply]

def TorusSectionOnPoints : (GroupLike κ H →* κˣ) →* Pt κ H where
  toFun t := toConv (E t)
  map_one' := E_one
  map_mul' := E_mul
end UnitaryShimuraModels.HopfAlgebraTranslation
end
end
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open WithConv TensorProduct Coalgebra Bialgebra Module
open scoped Classical
noncomputable section
namespace UnitaryShimuraModels.HopfAlgebraTranslation

variable {κ H : Type} [Field κ] [CommRing H] [HopfAlgebra κ H]

def evL (c : κˣ) : LaurentPolynomial κ →ₐ[κ] κ :=
  AddMonoidAlgebra.lift κ κ ℤ ((Units.coeHom κ).comp (zpowersHom κˣ c))

theorem evalLaurent_T (c : κˣ) (n : ℤ) : evL c (LaurentPolynomial.T n) = ((c ^ n : κˣ) : κ) := by
  change AddMonoidAlgebra.lift κ κ ℤ _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  simp

variable [IsAlgClosed κ] [IsCocomm κ H] [Algebra.FiniteType κ H] [IsReduced H]

def CocharacterLaurentUnits (a : AdditiveGroupLike κ H →+ ℤ) : GroupLike κ H →* (LaurentPolynomial κ)ˣ where
  toFun χ := ⟨LaurentPolynomial.T (a (Additive.ofMul χ)), LaurentPolynomial.T (-a (Additive.ofMul χ)),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
  map_one' := Units.ext (by
    change LaurentPolynomial.T (a 0) = 1
    rw [map_zero, LaurentPolynomial.T_zero])
  map_mul' x y := Units.ext (by
    change LaurentPolynomial.T (a (Additive.ofMul x + Additive.ofMul y)) = _
    rw [map_add, LaurentPolynomial.T_add]
    rfl)

def tc (a : AdditiveGroupLike κ H →+ ℤ) (c : κˣ) : GroupLike κ H →* κˣ where
  toFun χ := c ^ a (Additive.ofMul χ)
  map_one' := by
    change c ^ a 0 = 1
    rw [map_zero, zpow_zero]
  map_mul' x y := by
    change c ^ a (Additive.ofMul x + Additive.ofMul y) = _
    rw [map_add, zpow_add]

theorem comp_E (a : AdditiveGroupLike κ H →+ ℤ) (c : κˣ) : (evL c).comp (E (CocharacterLaurentUnits a)) = E (tc a c) := by
  rw [E_comp]
  congr 1
  ext χ
  exact evalLaurent_T c _

theorem torus_cocharacter_one (a : AdditiveGroupLike κ H →+ ℤ) : tc a (1 : κˣ) = 1 := by
  ext χ
  simp [tc]

theorem toConv_E_tc_mem (K : Subgroup (Pt κ H))
    (hL : ∀ (lam : H →ₐ[κ] LaurentPolynomial κ) (c : κˣ), toConv ((evL 1).comp lam) = 1 →
      toConv ((evL c).comp lam) ∈ K) (a : AdditiveGroupLike κ H →+ ℤ) (c : κˣ) : toConv (E (tc a c)) ∈ K := by
  have h1 : toConv ((evL 1).comp (E (CocharacterLaurentUnits a))) = 1 := by
    rw [comp_E, torus_cocharacter_one]; exact E_one
  have := hL _ c h1
  rwa [comp_E] at this

theorem t_prod [Module.Free ℤ (AdditiveGroupLike κ H)] [Module.Finite ℤ (AdditiveGroupLike κ H)] (t : GroupLike κ H →* κˣ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → (AdditiveGroupLike κ H →+ ℤ)) (c : ι → κˣ), t = ∏ j, tc (a j) (c j) := by
  let bs := Module.Free.chooseBasis ℤ (AdditiveGroupLike κ H)
  let a : _ → (AdditiveGroupLike κ H →+ ℤ) := fun j => (bs.coord j).toAddMonoidHom
  let c : _ → κˣ := fun j => t (Additive.toMul (bs j))
  refine ⟨_, inferInstance, a, c, ?_⟩
  let P : GroupLike κ H →* κˣ := ∏ j, tc (a j) (c j)
  have hval : ∀ i, P (Additive.toMul (bs i)) = t (Additive.toMul (bs i)) := fun i => by
    change (∏ j, tc (a j) (c j)) _ = _
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i]
    · change t (Additive.toMul (bs i)) ^ (bs.coord i (bs i)) = _
      simp [Module.Basis.coord_apply]
    · intro j _ hj
      change c j ^ (bs.coord j (bs i)) = 1
      simp [Module.Basis.coord_apply, Finsupp.single_apply, hj.symm]
    · simp
  let A₁ : AdditiveGroupLike κ H →ₗ[ℤ] Additive κˣ := (MonoidHom.toAdditive t).toIntLinearMap
  let A₂ : AdditiveGroupLike κ H →ₗ[ℤ] Additive κˣ := (MonoidHom.toAdditive P).toIntLinearMap
  have hA : A₁ = A₂ := bs.ext fun i => congrArg Additive.ofMul (hval i).symm
  ext χ
  have := LinearMap.congr_fun hA (Additive.ofMul χ)
  exact congrArg (fun z : Additive κˣ => ((Additive.toMul z : κˣ) : κ)) this

theorem torus_mem [Module.Free ℤ (AdditiveGroupLike κ H)] [Module.Finite ℤ (AdditiveGroupLike κ H)] (K : Subgroup (Pt κ H))
    (hL : ∀ (lam : H →ₐ[κ] LaurentPolynomial κ) (c : κˣ), toConv ((evL 1).comp lam) = 1 →
      toConv ((evL c).comp lam) ∈ K) (t : GroupLike κ H →* κˣ) : toConv (E t) ∈ K := by
  obtain ⟨ι, _, a, c, h⟩ := t_prod t
  change TorusSectionOnPoints t ∈ K
  rw [h, map_prod]
  exact Subgroup.prod_mem _ fun j _ => toConv_E_tc_mem K hL _ _

def tx (x : Pt κ H) : GroupLike κ H →* κˣ :=
  MonoidHom.toHomUnits { toFun := fun g => x g.val, map_one' := map_one x.ofConv,
                         map_mul' := fun a b => map_mul x.ofConv _ _ }

theorem tx_val_eq_apply (x : Pt κ H) (g : GroupLike κ H) : ((tx x g : κˣ) : κ) = x g.val := rfl

theorem unip (x : Pt κ H) : ∃ u : Pt κ H, x = toConv (E (tx x)) * u ∧
    ∀ f, ∃ n : ℕ, ((TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H)) ^ n) f = 0 := by
  set τ : Pt κ H := toConv (E (tx x)) with hτ
  refine ⟨τ⁻¹ * x, by rw [mul_inv_cancel_left], ?_⟩
  set u := τ⁻¹ * x with hu
  have hτi : τ⁻¹ = toConv (E (tx x)⁻¹) := (map_inv TorusSectionOnPoints (tx x)).symm
  have hlin : ∀ χ : AdditiveGroupLike κ H, ∀ f ∈ 𝒜 κ H χ,
      R u f = (x (Additive.toMul χ).val)⁻¹ • R x f := fun χ f hf => by
    have e1 : u = x * τ⁻¹ := mul_comm _ _
    rw [e1, R_mul]
    change R x (R τ⁻¹ f) = _
    rw [hτi, R_E _ hf, map_smul]
    congr 1
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    rfl
  have hH : ∀ χ : AdditiveGroupLike κ H, ∀ f ∈ 𝒜 κ H χ, ∃ n : ℕ, ((TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H)) ^ n) f = 0 := by
    intro χ f hf
    set μ := x (Additive.toMul χ).val with hμ
    have hμ0 : μ ≠ 0 := (tx x (Additive.toMul χ)).ne_zero
    have key : ∀ (k : ℕ) (f : H), f ∈ 𝒜 κ H χ → ((TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H)) ^ k) f =
        μ⁻¹ ^ k • ((TranslationLinearMap₂ x - μ • (1 : End κ H)) ^ k) f := by
      intro k
      induction k with
      | zero => intro f _; simp
      | succ k ih =>
        intro f hf
        have h1 : (TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H)) f = μ⁻¹ • (TranslationLinearMap₂ x - μ • (1 : End κ H)) f := by
          have : TranslationLinearMap₂ u f = μ⁻¹ • TranslationLinearMap₂ x f := hlin χ f hf
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, this, one_smul, smul_sub,
            smul_smul, inv_mul_cancel₀ hμ0]
        have h2 : (TranslationLinearMap₂ x - μ • (1 : End κ H)) f ∈ 𝒜 κ H χ := by
          refine Submodule.sub_mem _ (R_mem_WS _ x hf) ?_
          exact Submodule.smul_mem _ _ hf
        have e : ((TranslationLinearMap₂ x - μ • (1 : End κ H)) ^ (k + 1)) f =
            ((TranslationLinearMap₂ x - μ • (1 : End κ H)) ^ k) ((TranslationLinearMap₂ x - μ • (1 : End κ H)) f) := by
          rw [pow_succ, Module.End.mul_apply]
        rw [pow_succ, Module.End.mul_apply, h1, map_smul, ih _ h2, smul_smul, e, ← pow_succ']
    obtain ⟨k, hk⟩ := mem_generalisedWeightSpace_iff.1 hf x
    exact ⟨k, by rw [key k f hf, hk, smul_zero]⟩
  have htop : ⊤ ≤ (TranslationLinearMap₂ u).maxGenEigenspace 1 := by
    rw [← top_𝒜 (κ := κ) (H := H)]
    exact iSup_le fun χ f hf => Module.End.mem_maxGenEigenspace _ _ _ |>.2 (hH χ f hf)
  exact fun f => Module.End.mem_maxGenEigenspace _ _ _ |>.1 (htop Submodule.mem_top)
end UnitaryShimuraModels.HopfAlgebraTranslation
end
end
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open WithConv TensorProduct Coalgebra Bialgebra Module Polynomial
open scoped Classical
noncomputable section
namespace UnitaryShimuraModels.HopfAlgebraTranslation

variable {κ H : Type} [Field κ] [CommRing H] [HopfAlgebra κ H]
  [IsAlgClosed κ] [IsCocomm κ H] [Algebra.FiniteType κ H] [IsReduced H]

theorem pow_apply_counit (u : Pt κ H) (k : ℕ) (f : H) : (u ^ k) f = counit (R := κ) (((TranslationLinearMap₂ u) ^ k) f) := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, pt_R_apply, ih, pow_succ, Module.End.mul_apply]
    rfl

theorem R_pow (u : Pt κ H) (k : ℕ) (f : H) : R (u ^ k) f = ((TranslationLinearMap₂ u) ^ k) f := by
  induction k generalizing f with
  | zero => rw [pow_zero, pow_zero, R_one]; rfl
  | succ k ih =>
    rw [pow_succ, R_mul, pow_succ, Module.End.mul_apply]
    exact ih _

section zero
variable [CharZero κ]

def binomP (j : ℕ) : κ[X] := C ((j.factorial : κ)⁻¹) * descPochhammer κ j

theorem binomP_eval (j k : ℕ) : (binomP j : κ[X]).eval (k : κ) = (k.choose j : κ) := by
  have h0 : (j.factorial : κ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [binomP, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem poly_exists (u : Pt κ H) (hu : ∀ f, ∃ n : ℕ, ((TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H)) ^ n) f = 0) (f : H) :
    ∃ P : κ[X], ∀ k : ℕ, P.eval (k : κ) = (u ^ k) f := by
  obtain ⟨n, hn⟩ := hu f
  set D := TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H) with hD
  have hU : TranslationLinearMap₂ u = D + 1 := by rw [hD]; simp
  let a : ℕ → ℕ → κ := fun k j => counit (R := κ) ((D ^ j) f) * (k.choose j : κ)
  have hz1 : ∀ j, n ≤ j → (D ^ j) f = 0 := fun j hj => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [pow_add, Module.End.mul_apply, hn, map_zero]
  refine ⟨∑ j ∈ Finset.range n, C (counit (R := κ) ((D ^ j) f)) * binomP j, fun k => ?_⟩
  rw [eval_finsetSum, pow_apply_counit, hU, (Commute.one_right D).add_pow]
  have e1 : ∑ j ∈ Finset.range n, (C (counit (R := κ) ((D ^ j) f)) * (binomP j : κ[X])).eval (k : κ) =
      ∑ j ∈ Finset.range (n + k + 1), a k j := by
    refine (Finset.sum_congr rfl fun j _ => by rw [eval_mul, eval_C, binomP_eval]).trans ?_
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj => ?_
    have : n ≤ j := by simpa using hj
    simp [hz1 j this]
  have e2 : counit (R := κ) ((∑ m ∈ Finset.range (k + 1), D ^ m * 1 ^ (k - m) * (k.choose m : End κ H)) f) =
      ∑ j ∈ Finset.range (n + k + 1), a k j := by
    have : (∑ m ∈ Finset.range (k + 1), D ^ m * 1 ^ (k - m) * (k.choose m : End κ H)) f =
        ∑ m ∈ Finset.range (k + 1), (k.choose m : κ) • (D ^ m) f := by
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [this, map_sum]
    refine (Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul, mul_comm]).trans ?_
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj => ?_
    have : k < j := by simpa using hj
    simp [Nat.choose_eq_zero_of_lt this]
  rw [e1, e2]

theorem unip_curve (u : Pt κ H) (hu : ∀ f, ∃ n : ℕ, ((TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H)) ^ n) f = 0) :
    ∃ lam : H →ₐ[κ] κ[X], ∀ (f : H) (k : ℕ), (lam f).eval (k : κ) = (u ^ k) f := by
  choose P hP using poly_exists u hu
  have uniq : ∀ Q Q' : κ[X], (∀ k : ℕ, Q.eval (k : κ) = Q'.eval (k : κ)) → Q = Q' := fun Q Q' h =>
    Polynomial.eq_of_infinite_eval_eq Q Q' ((Set.infinite_range_of_injective (Nat.cast_injective (R := κ))).mono
      (by rintro _ ⟨k, rfl⟩; exact h k))
  refine ⟨{ toFun := P, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }, hP⟩
  · exact uniq _ _ fun k => by rw [hP, eval_one]; exact map_one (u ^ k).ofConv
  · exact fun a b => uniq _ _ fun k => by rw [hP, eval_mul, hP, hP]; exact map_mul (u ^ k).ofConv _ _
  · exact uniq _ _ fun k => by rw [hP, eval_zero]; exact map_zero (u ^ k).ofConv
  · exact fun a b => uniq _ _ fun k => by rw [hP, eval_add, hP, hP]; exact map_add (u ^ k).ofConv _ _
  · exact fun r => uniq _ _ fun k => by
      rw [hP, Polynomial.algebraMap_eq, eval_C]
      exact (u ^ k).ofConv.commutes r

theorem unip_mem (K : Subgroup (Pt κ H))
    (hA : ∀ (lam : H →ₐ[κ] κ[X]) (c : κ), toConv ((Polynomial.aeval (0 : κ)).comp lam) = 1 →
      toConv ((Polynomial.aeval c).comp lam) ∈ K)
    (u : Pt κ H) (hu : ∀ f, ∃ n : ℕ, ((TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H)) ^ n) f = 0) : u ∈ K := by
  obtain ⟨lam, hl⟩ := unip_curve u hu
  have h0 : toConv ((Polynomial.aeval (0 : κ)).comp lam) = 1 := by
    apply ofConv_injective
    ext f
    have := hl f 0
    rw [pow_zero, Nat.cast_zero] at this
    simpa [Polynomial.coe_aeval_eq_eval] using this
  have h1 : toConv ((Polynomial.aeval (1 : κ)).comp lam) = u := by
    apply ofConv_injective
    ext f
    have := hl f 1
    rw [pow_one, Nat.cast_one] at this
    simpa [Polynomial.coe_aeval_eq_eval] using this
  have := hA lam 1 h0
  rwa [h1] at this

theorem all_mem [Module.Free ℤ (AdditiveGroupLike κ H)] [Module.Finite ℤ (AdditiveGroupLike κ H)] (K : Subgroup (Pt κ H))
    (hL : ∀ (lam : H →ₐ[κ] LaurentPolynomial κ) (c : κˣ), toConv ((evL 1).comp lam) = 1 →
      toConv ((evL c).comp lam) ∈ K)
    (hA : ∀ (lam : H →ₐ[κ] κ[X]) (c : κ), toConv ((Polynomial.aeval (0 : κ)).comp lam) = 1 →
      toConv ((Polynomial.aeval c).comp lam) ∈ K) (x : Pt κ H) : x ∈ K := by
  obtain ⟨u, hx, hu⟩ := unip x
  rw [hx]
  exact K.mul_mem (torus_mem K hL _) (unip_mem K hA u hu)
end zero

section char
variable {p : ℕ} [CharP κ p] (hp : p.Prime)
include hp

theorem unif : ∃ s : ℕ, ∀ u : Pt κ H, (∀ f, ∃ n : ℕ, ((TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H)) ^ n) f = 0) → u ^ p ^ s = 1 := by
  haveI := Fact.mk hp
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := κ) (A := H)
  choose Wf hfd hmem hst using fun f : H => lf (κ := κ) f
  let W : Submodule κ H := S.sup Wf
  haveI : FiniteDimensional κ W := Submodule.finiteDimensional_finset_sup _ _
  have hW : ∀ y : Pt κ H, ∀ w ∈ W, R y w ∈ W := fun y => by
    have : W ≤ W.comap (TranslationLinearMap₂ y) := Finset.sup_le fun f hf w hw =>
      (Finset.le_sup (f := Wf) hf) (hst f y w hw)
    exact fun w hw => this hw
  have hSW : ∀ f ∈ S, f ∈ W := fun f hf => (Finset.le_sup (f := Wf) hf) (hmem f)
  refine ⟨finrank κ W, fun u hu => ?_⟩
  have hlt : finrank κ W ≤ p ^ finrank κ W := (Nat.lt_pow_self hp.one_lt).le
  set D := TranslationLinearMap₂ u - (1 : κ) • (1 : End κ H) with hD
  have hU : TranslationLinearMap₂ u = D + 1 := by rw [hD]; simp
  have hnil : ∀ w ∈ W, (D ^ (p ^ finrank κ W)) w = 0 := fun w hw => by
    let T : End κ W := (TranslationLinearMap₂ u).restrict (hW u)
    have hm : (⟨w, hw⟩ : W) ∈ T.maxGenEigenspace 1 := by
      obtain ⟨n, hn⟩ := hu w
      refine Module.End.mem_maxGenEigenspace _ _ _ |>.2 ⟨n, Subtype.ext ?_⟩
      rw [coe_pow_restrict (A := TranslationLinearMap₂ u) (hW u)]
      exact hn
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat] at hm
    have h2 := congrArg Subtype.val (LinearMap.mem_ker.1 hm)
    rw [coe_pow_restrict (A := TranslationLinearMap₂ u) (hW u)] at h2
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hlt
    rw [hr, pow_add, Module.End.mul_apply, show (D ^ finrank κ W) w = 0 from h2, map_zero]
  haveI : Nontrivial H := by
    refine ⟨0, 1, fun h => ?_⟩
    have := congrArg (counit (R := κ)) h
    simp at this
  haveI : CharP (End κ H) p := charP_of_injective_algebraMap (algebraMap κ (End κ H)).injective p
  have hid : R (u ^ p ^ finrank κ W) = AlgHom.id κ H := by
    refine AlgHom.ext_of_adjoin_eq_top hS fun g hg => ?_
    rw [R_pow, hU, add_pow_char_pow_of_commute p _ (Commute.one_right D)]
    simp only [one_pow, LinearMap.add_apply, hnil g (hSW g hg), Module.End.one_apply, zero_add]
    rfl
  apply ofConv_injective
  ext f
  have h3 := counit_R (u ^ p ^ finrank κ W) f
  rw [hid] at h3
  exact h3.symm

theorem pow_mem [Module.Free ℤ (AdditiveGroupLike κ H)] [Module.Finite ℤ (AdditiveGroupLike κ H)] (K : Subgroup (Pt κ H))
    (hL : ∀ (lam : H →ₐ[κ] LaurentPolynomial κ) (c : κˣ), toConv ((evL 1).comp lam) = 1 →
      toConv ((evL c).comp lam) ∈ K) : ∃ s : ℕ, ∀ x : Pt κ H, x ^ p ^ s ∈ K := by
  obtain ⟨s, hs⟩ := unif (κ := κ) (H := H) hp
  refine ⟨s, fun x => ?_⟩
  obtain ⟨u, hx, hu⟩ := unip x
  rw [hx, mul_pow, hs u hu, mul_one]
  exact K.pow_mem (torus_mem K hL _) _
end char
end UnitaryShimuraModels.HopfAlgebraTranslation
end
end
