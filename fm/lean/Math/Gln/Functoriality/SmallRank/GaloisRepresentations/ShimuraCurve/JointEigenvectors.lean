import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.StableSubspaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.WeightedOrbitSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.VertexDistance
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.MaximumPrinciple
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.LevelDecomposition
section
open scoped Classical
open Polynomial
open UnitarySimilitudeShimura (DoubleCosetFunctions subgroupFixedVectors rt hk HFn GLw KOs HeckeIndicator₂ EigV qw trOn)
open HilbertGaloisRepresentation.StableSubspaces (IsStableUnder₃ CommuteOnSubmodule)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.JointEigenvectors

section lin
variable {V Λ : Type} [AddCommGroup V] [Module ℂ V]

theorem joint (τ : Λ → Module.End ℂ V) : ∀ (n : ℕ) (W : Submodule ℂ V) [FiniteDimensional ℂ W],
    Module.finrank ℂ W ≤ n → W ≠ ⊥ → (∀ x, IsStableUnder₃ W (τ x)) → (∀ x y, CommuteOnSubmodule W (τ x) (τ y)) →
    ∃ v ∈ W, v ≠ 0 ∧ ∀ x, ∃ a : ℂ, τ x v = a • v := by
  intro n
  induction n with
  | zero =>
    intro W _ h0 hW _ _
    exact absurd (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h0)) hW
  | succ n ih =>
    intro W _ hn hW hs hc
    by_cases hsc : ∀ x, ∃ a : ℂ, ∀ v ∈ W, τ x v = a • v
    · obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      exact ⟨v, hv, h0, fun x => (hsc x).imp fun a h => h v hv⟩
    · push Not at hsc
      obtain ⟨x₀, hx₀⟩ := hsc
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (HilbertGaloisRepresentation.StableSubspaces.res W (τ x₀))
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      let W' : Submodule ℂ V := W ⊓ Module.End.eigenspace (τ x₀) μ
      have mem' : ∀ u, u ∈ W' ↔ u ∈ W ∧ τ x₀ u = μ • u := fun u => by
        simp [W']
      have hv' : (v : V) ∈ W' := (mem' _).2 ⟨v.2, by
        rw [← HilbertGaloisRepresentation.StableSubspaces.res_coe (hs x₀), hv.apply_eq_smul]; rfl⟩
      have hv0 : (v : V) ≠ 0 := fun e => hv.2 (Subtype.ext e)
      have hlt : W' < W := by
        refine lt_of_le_of_ne inf_le_left fun e => ?_
        obtain ⟨u, hu, hne⟩ := hx₀ μ
        exact hne ((mem' u).1 (e ▸ hu)).2
      have hr : Module.finrank ℂ W' ≤ n := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      obtain ⟨u, hu, h0, he⟩ := ih W' hr (fun e => hv0 (by
        have := hv'; rw [e] at this; simpa using this))
        (fun x u hu => (mem' _).2 ⟨hs x u ((mem' u).1 hu).1, by
          rw [hc x₀ x u ((mem' u).1 hu).1, ((mem' u).1 hu).2, map_smul]⟩)
        (fun x y => (hc x y).mono inf_le_left)
      exact ⟨u, ((mem' u).1 hu).1, h0, he⟩

theorem mem_gE {τ : Λ → Module.End ℂ V} {lam : Λ → ℂ} {y : V} (h : ∀ x, τ x y = lam x • y) :
    y ∈ HilbertGaloisRepresentation.gE τ lam := by
  refine (Submodule.mem_iInf _).2 fun x => ?_
  exact Module.End.mem_maxGenEigenspace _ _ _ |>.2 ⟨1, by simp [h x]⟩

theorem eq_of_gE {τ : Λ → Module.End ℂ V} {lam : Λ → ℂ} {y : V} (hy : y ∈ HilbertGaloisRepresentation.gE τ lam) (h0 : y ≠ 0) {x : Λ} {a : ℂ}
    (h : τ x y = a • y) : a = lam x := by
  by_contra hne
  have d := Module.End.disjoint_genEigenspace (τ x) hne ⊤ ⊤
  have h1 : y ∈ (τ x).genEigenspace a ⊤ :=
    (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [h]⟩
  have h2 : y ∈ (τ x).genEigenspace (lam x) ⊤ := (Submodule.mem_iInf _).1 hy x
  exact h0 ((Submodule.mem_bot ℂ).1 (d.le_bot ⟨h1, h2⟩))
end lin

section hecke
variable {Γ H A : Type} [Group Γ] [Group H] [Group A]

theorem hk_eq {V : Type} [AddCommGroup V] [Module ℂ V] (K : Subgroup H) (ρ : H →* Module.End ℂ V) (φ : H → ℤ) :
    hk K ρ φ = complexHeckeOperator K ρ fun g => (φ g : ℂ) := by
  unfold hk complexHeckeOperator
  exact finsum_congr fun δ => (Int.cast_smul_eq_zsmul ℂ _ _).symm

theorem complex_heckeFunction_of_int {K : Subgroup H} {φ : H → ℤ} (h : HFn K φ) : IsComplexHeckeFunction K fun g => (φ g : ℂ) :=
  ⟨fun a ha g => by simp [h.1 a ha g], h.2.subset fun δ hδ e => hδ (by simp [e])⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem hkc_eq_sum {K : Subgroup H} (ρ : H →* Module.End ℂ V) {φ : H → ℂ} (h : IsComplexHeckeFunction K φ) :
    complexHeckeOperator K ρ φ = ∑ δ ∈ h.2.toFinset, φ δ.out • ρ δ.out := by
  unfold complexHeckeOperator
  refine finsum_eq_sum_of_support_subset _ fun δ hδ => ?_
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  exact fun e => hδ (by simp [e])

theorem commute_hkc {K : Subgroup H} (ρ : H →* Module.End ℂ V) {φ : H → ℂ} (h : IsComplexHeckeFunction K φ) {B : Module.End ℂ V}
    (hB : ∀ g, Commute (ρ g) B) : Commute (complexHeckeOperator K ρ φ) B := by
  rw [hkc_eq_sum ρ h]
  exact Commute.sum_left _ _ _ fun δ _ => (hB _).smul_left _

theorem hkc_mem_fixK {K : Subgroup H} {ρ : H →* Module.End ℂ V} {φ : H → ℂ} (h : IsComplexHeckeFunction K φ) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) :
    complexHeckeOperator K ρ φ x ∈ subgroupFixedVectors K ρ := by
  refine UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => ?_
  rw [TraceIdentityLemmas.complexHeckeOperator_eq_finsum_smul ρ h]
  have := UnitarySimilitudeShimura.LocalHeckeLift.fs_left (U := K) a (f := fun g => φ g • ρ g x) fun g k hk => by
    simp only [(h.1 k hk g).2, UnitarySimilitudeShimura.Hk.fix_mul hx _ hk]
  refine Eq.trans ?_ this
  refine Eq.trans ((ρ a).toAddMonoidHom.map_finsum (h.2.subset fun δ hδ h0 => hδ (by simp only [h0, zero_smul]))) ?_
  refine finsum_congr fun δ => ?_
  simp [(h.1 a ha δ.out).1]

structure IsCommutingProductLevel (m : H →* Γ) (ι : A →* Γ) (KH : Subgroup H) (K' : Subgroup A) (L : Subgroup Γ) : Prop where
  cm : ∀ h a, Commute (m h) (ι a)
  mK : ∀ h ∈ KH, m h ∈ L
  iK : ∀ a ∈ K', ι a ∈ L
  sp : ∀ l ∈ L, ∃ h ∈ KH, ∃ a ∈ K', l = m h * ι a

variable {m : H →* Γ} {ι : A →* Γ} {KH : Subgroup H} {K' : Subgroup A} {L Δ : Subgroup Γ} {φ : H → ℂ} {f : A → ℂ}

theorem IsCommutingProductLevel.swap (S : IsCommutingProductLevel m ι KH K' L) : IsCommutingProductLevel ι m K' KH L :=
  ⟨fun a h => (S.cm h a).symm, S.iK, S.mK, fun l hl => by
    obtain ⟨h, hh, a, ha, e⟩ := S.sp l hl
    exact ⟨a, ha, h, hh, by rw [e, (S.cm h a).eq]⟩⟩

theorem commute_rightTranslation (x y : Γ) (h : Commute x y) : Commute (rt Γ x) (rt Γ y) := by
  show rt Γ x * rt Γ y = rt Γ y * rt Γ x
  rw [← map_mul, ← map_mul, h.eq]

theorem commute_hecke_rightTranslation (S : IsCommutingProductLevel m ι KH K' L) (h : IsComplexHeckeFunction KH φ) (a : A) : Commute (complexHeckeOperator KH ((rt Γ).comp m) φ) (rt Γ (ι a)) :=
  commute_hkc _ h fun g => commute_rightTranslation _ _ (S.cm g a)

theorem cm_cen {c : Γ} (hc : c ∈ Subgroup.center Γ) (h : IsComplexHeckeFunction KH φ) : Commute (complexHeckeOperator KH ((rt Γ).comp m) φ) (rt Γ c) :=
  commute_hkc _ h fun _ => commute_rightTranslation _ _ (Subgroup.mem_center_iff.1 hc _)

theorem commute_complexHeckeOperator_factors (S : IsCommutingProductLevel m ι KH K' L) (h : IsComplexHeckeFunction KH φ) (h' : IsComplexHeckeFunction K' f) :
    Commute (complexHeckeOperator KH ((rt Γ).comp m) φ) (complexHeckeOperator K' ((rt Γ).comp ι) f) :=
  (commute_hkc _ h' fun g => (commute_hecke_rightTranslation S h g).symm).symm

theorem rightTranslation_automorphicForm_of_mem {x : Γ → ℂ} (hx : x ∈ DoubleCosetFunctions L Δ) {l : Γ} (hl : l ∈ L) : rt Γ l x = x :=
  UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hx.1 l hl

theorem IsCommutingProductLevel.stable_complexHeckeOperator (S : IsCommutingProductLevel m ι KH K' L) (h : IsComplexHeckeFunction KH φ) : IsStableUnder₃ (DoubleCosetFunctions L Δ) (complexHeckeOperator KH ((rt Γ).comp m) φ) := fun x hx => by
  have hfix : x ∈ subgroupFixedVectors KH ((rt Γ).comp m) := UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => rightTranslation_automorphicForm_of_mem hx (S.mK a ha)
  have hy := hkc_mem_fixK h hfix
  refine ⟨UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun l hl => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := S.sp l hl
    rw [map_mul, Module.End.mul_apply]
    have e : rt Γ (ι b) (complexHeckeOperator KH ((rt Γ).comp m) φ x) = complexHeckeOperator KH ((rt Γ).comp m) φ x := by
      have := LinearMap.congr_fun (commute_hecke_rightTranslation S h b).eq x
      simp only [Module.End.mul_apply] at this
      rw [← this, rightTranslation_automorphicForm_of_mem hx (S.iK b hb)]
    rw [e]
    exact UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hy a ha
  · intro γ hγ g
    rw [hkc_eq_sum _ h]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun δ _ => ?_
    show _ • x (γ * g * m δ.out) = _ • x (g * m δ.out)
    rw [mul_assoc, hx.2 γ hγ]

theorem automorphicForms_stable_central {c : Γ} (hc : c ∈ Subgroup.center Γ) : IsStableUnder₃ (DoubleCosetFunctions L Δ) (rt Γ c) := fun x hx => by
  refine UnitarySimilitudeShimura.AdelicSimilitudeGroup.AF_antitone (L := UnitarySimilitudeShimura.AdelicSimilitudeGroup.cg c L) (fun l hl => ?_) (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rightTranslation_mem_doubleCosetFunctions hx c)
  rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cg, mul_assoc, Subgroup.mem_center_iff.1 hc l, inv_mul_cancel_left]
  exact hl

theorem stb_AF_rt_of_normalizes {g : Γ} (hg : ∀ l ∈ L, g⁻¹ * l * g ∈ L) : IsStableUnder₃ (DoubleCosetFunctions L Δ) (rt Γ g) := fun _ hx =>
  UnitarySimilitudeShimura.AdelicSimilitudeGroup.AF_antitone (L := UnitarySimilitudeShimura.AdelicSimilitudeGroup.cg g L) (fun l hl => UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cg.2 (hg l hl)) (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rightTranslation_mem_doubleCosetFunctions hx g)
end hecke

section par
variable {E : Type} [Field E] [NumberField E] {w : AdelicSymplecticBasics.Pl E} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : GLw w 2 →* Module.End ℂ V} {y : V} {α α' : Fin 2 → ℂ}

theorem par_uniq (h : EigV w 2 ρ y α) (h' : EigV w 2 ρ y α') (h0 : y ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ a, α' a = α (σ a) := by
  obtain ⟨-, t, ht, hp⟩ := h
  obtain ⟨-, t', ht', hp'⟩ := h'
  have et : ∀ j ≤ 2, t' j = t j := fun j hj => smul_left_injective ℂ h0 ((ht' j hj).symm.trans (ht j hj))
  have hq : UnitarySimilitudeShimura.hpoly 2 (qw w) t' = UnitarySimilitudeShimura.hpoly 2 (qw w) t := by
    unfold UnitarySimilitudeShimura.hpoly
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [et j (by simpa [Nat.lt_succ_iff] using hj)]
  rw [hq] at hp'
  obtain ⟨-, a1, a2⟩ := HeckeMaximumPrinciple.hp_coeff hp
  obtain ⟨-, b1, b2⟩ := HeckeMaximumPrinciple.hp_coeff hp'
  have s1 : α' 0 + α' 1 = α 0 + α 1 := b1.symm.trans a1
  have s2 : α' 0 * α' 1 = α 0 * α 1 := b2.symm.trans a2
  have : (α' 0 - α 0) * (α' 0 - α 1) = 0 := by
    have : α' 1 = α 0 + α 1 - α' 0 := by rw [← s1]; ring
    rw [this] at s2
    linear_combination -s2
  rcases mul_eq_zero.1 this with e | e
  · have e0 : α' 0 = α 0 := sub_eq_zero.1 e
    refine ⟨1, fun a => ?_⟩
    fin_cases a
    · exact e0
    · show α' 1 = α 1
      rw [e0] at s1
      exact add_left_cancel s1
  · have e0 : α' 0 = α 1 := sub_eq_zero.1 e
    refine ⟨Equiv.swap 0 1, fun a => ?_⟩
    fin_cases a
    · simpa using e0
    · have : α' 1 = α 0 := by
        rw [e0, add_comm] at s1
        exact add_right_cancel s1
      simpa using this

theorem gen_of (h : EigV w 2 ρ y α) (h' : EigV w 2 ρ y α') (h0 : y ≠ 0) (g : ∀ a b, α a ≠ qw w * α b) (a b : Fin 2) :
    α' a ≠ qw w * α' b := by
  obtain ⟨σ, e⟩ := par_uniq h h' h0
  rw [e, e]
  exact g _ _
end par
end HilbertGaloisRepresentation.JointEigenvectors
end
end
section
open scoped Classical
open Filter
open UnitarySimilitudeShimura (DoubleCosetFunctions subgroupFixedVectors rt hk HFn GLw KOs HeckeIndicator₂ EigV qw trOn SplitE)
open HilbertGaloisRepresentation.StableSubspaces (IsStableUnder₃ CommuteOnSubmodule)
open HilbertGaloisRepresentation.A (CMQuaternionData)
open AdelicSymplecticBasics (Pl)
open AutomorphyLiftingStatement (conjPlace cPl_cPl)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.JointEigenvectors
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr) {KH : Subgroup (H2 d s)} {K' : Subgroup (GLw s 2)}

theorem decomposition_localInclusion_GL2_eq (h : GLw s 2) : t.eΓ (t.iA' h) = (1, h) := by simp [InvolutiveAlgebraData.Tr.iA']
theorem component_localInclusion (h : GLw s 2) : p2 d s (t.iA' h) = h := by rw [← t.Γ_s, decomposition_localInclusion_GL2_eq]
theorem commute_localInclusion (h : H2 d s) (a : GLw s 2) : Commute h.1 (t.iA' a) := by
  refine t.eΓ.injective ?_
  rw [map_mul, map_mul, t.Γ_H, decomposition_localInclusion_GL2_eq]
  simp
theorem lv : IsCommutingProductLevel (p2 d s).ker.subtype t.iA' KH K' (t.K₁' KH K') where
  cm := commute_localInclusion t
  mK h hh := by
    show t.eΓ h.1 ∈ KH.prod K'
    rw [t.Γ_H]
    exact ⟨hh, one_mem _⟩
  iK a ha := by
    show t.eΓ _ ∈ KH.prod K'
    rw [decomposition_localInclusion_GL2_eq]
    exact ⟨one_mem _, ha⟩
  sp l hl := by
    have hl' : t.eΓ l ∈ KH.prod K' := hl
    refine ⟨(t.eΓ l).1, hl'.1, (t.eΓ l).2, hl'.2, t.eΓ.injective ?_⟩
    rw [map_mul]
    show _ = t.eΓ (t.eΓ l).1.1 * t.eΓ _
    rw [t.Γ_H, decomposition_localInclusion_GL2_eq]
    simp

theorem productLevel_isOpen_and_isCompact (hH : IsOpen (KH : Set (H2 d s))) (hH' : IsCompact (KH : Set (H2 d s))) (hO : IsOpen (K' : Set (GLw s 2)))
    (hO' : IsCompact (K' : Set (GLw s 2))) :
    IsOpen (t.K₁' KH K' : Set (G2 d)) ∧ IsCompact (t.K₁' KH K' : Set (G2 d)) := by
  have e : (t.K₁' KH K' : Set (G2 d)) = t.eΓ ⁻¹' ((KH : Set _) ×ˢ (K' : Set _)) := rfl
  refine ⟨e ▸ (hH.prod hO).preimage t.cΓ.1, ?_⟩
  have e' : (t.K₁' KH K' : Set (G2 d)) = t.eΓ.symm '' ((KH : Set _) ×ˢ (K' : Set _)) := by
    rw [e]; exact (t.eΓ.toEquiv.image_symm_eq_preimage _).symm
  exact e' ▸ (hH'.prod hO').image t.cΓ.2

theorem u_fd (hk : SimilitudeGroupFacts d) (hH : IsOpen (KH : Set (H2 d s))) (hH' : IsCompact (KH : Set (H2 d s)))
    (hO : IsOpen (K' : Set (GLw s 2))) (hO' : IsCompact (K' : Set (GLw s 2))) :
    FiniteDimensional ℂ (DoubleCosetFunctions (t.K₁' KH K') (D2 d)) := by
  obtain ⟨h1, h2⟩ := productLevel_isOpen_and_isCompact t hH hH' hO hO'
  obtain ⟨X, hX⟩ := ((hk.fin _ h1 h2).1).f1
  exact UnitarySimilitudeShimura.D.automorphicForm_fd X hX

theorem localInclusion_scalar_mem_center (u : (DefiniteUnitaryGroup.Ew d.K s)ˣ) : t.iA' (scG s u) ∈ Subgroup.center (G2 d) := by
  refine Subgroup.mem_center_iff.2 fun g => t.eΓ.injective ?_
  rw [map_mul, map_mul, decomposition_localInclusion_GL2_eq]
  refine Prod.ext (by simp) ?_
  exact Subgroup.mem_center_iff.1 (Db.scG_mem_center u) _

variable (KH) in
theorem commute_family_rightTranslation_local (x : Option (CF KH)) (a : GLw s 2) : Commute (τD t KH x) (rt _ (t.iA' a)) := by
  cases x with
  | none =>
    refine commute_rightTranslation _ _ ?_
    exact (Subgroup.mem_center_iff.1 (localInclusion_scalar_mem_center t _) _).symm
  | some φ =>
    show Commute (hk KH (ρH d s) φ.1) _
    rw [hk_eq]
    exact commute_hecke_rightTranslation (lv t (K' := ⊤)) (complex_heckeFunction_of_int φ.2.1) a

variable (KH) in
theorem τ_cen (x : Option (CF KH)) {c : G2 d} (hc : c ∈ Subgroup.center (G2 d)) : Commute (τD t KH x) (rt _ c) := by
  cases x with
  | none => exact commute_rightTranslation _ _ (Subgroup.mem_center_iff.1 (localInclusion_scalar_mem_center t _) _).symm
  | some φ =>
    show Commute (hk KH (ρH d s) φ.1) _
    rw [hk_eq]
    exact cm_cen hc (complex_heckeFunction_of_int φ.2.1)

theorem τ_A (x : Option (CF KH)) {f' : GLw s 2 → ℂ} (hf : IsComplexHeckeFunction K' f') :
    Commute (τD t KH x) (complexHeckeOperator K' ((rt _).comp t.iA') f') :=
  (commute_hkc _ hf fun g => (commute_family_rightTranslation_local t KH x g).symm).symm

theorem stb_AF_tauD (x : Option (CF KH)) : IsStableUnder₃ (DoubleCosetFunctions (t.K₁' KH K') (D2 d)) (τD t KH x) := by
  cases x with
  | none => exact automorphicForms_stable_central (localInclusion_scalar_mem_center t _)
  | some φ =>
    show IsStableUnder₃ _ (hk KH (ρH d s) φ.1)
    rw [hk_eq]
    exact (lv t).stable_complexHeckeOperator (complex_heckeFunction_of_int φ.2.1)

theorem u_fix {x : G2 d → ℂ} (hx : x ∈ DoubleCosetFunctions (t.K₁' KH K') (D2 d)) : x ∈ subgroupFixedVectors KH (ρH d s) :=
  UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => rightTranslation_automorphicForm_of_mem hx ((lv t).mK a ha)

theorem τ_cm (x y : Option (CF KH)) : CommuteOnSubmodule (DoubleCosetFunctions (t.K₁' KH K') (D2 d)) (τD t KH x) (τD t KH y) := by
  cases x with
  | none => exact fun u _ => (LinearMap.congr_fun (commute_family_rightTranslation_local t KH y _).eq u).symm
  | some φ =>
    cases y with
    | none => exact fun u _ => LinearMap.congr_fun (commute_family_rightTranslation_local t KH (some φ) _).eq u
    | some ψ =>
      intro u hu
      show hk KH (ρH d s) φ.1 (hk KH (ρH d s) ψ.1 u) = hk KH (ρH d s) ψ.1 (hk KH (ρH d s) φ.1 u)
      rw [← UnitarySimilitudeShimura.Hk.heckeOperator_conv φ.2.1 ψ.2.1 (u_fix t hu), ← UnitarySimilitudeShimura.Hk.heckeOperator_conv ψ.2.1 φ.2.1 (u_fix t hu), φ.2.2 _ ψ.2.1]

theorem common [FiniteDimensional ℂ (DoubleCosetFunctions (t.K₁' KH K') (D2 d))] {W : Submodule ℂ (G2 d → ℂ)}
    (hW : W ≤ DoubleCosetFunctions (t.K₁' KH K') (D2 d)) (h0 : W ≠ ⊥) (hτ : ∀ x, IsStableUnder₃ W (τD t KH x))
    (hc : ∀ c ∈ Subgroup.center (G2 d), IsStableUnder₃ W (rt _ c)) :
    ∃ y ∈ W, y ≠ 0 ∧ ∃ lam : Option (CF KH) → ℂ, (∀ x, τD t KH x y = lam x • y) ∧
      ∀ c ∈ Subgroup.center (G2 d), ∃ a : ℂ, rt _ c y = a • y := by
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hW
  obtain ⟨y, hy, hy0, he⟩ := joint (Sum.elim (τD t KH) fun c : Subgroup.center (G2 d) => rt _ c.1) _ W le_rfl h0
    (fun x => by
      cases x with
      | inl x => exact hτ x
      | inr c => exact hc _ c.2)
    (fun x y => by
      cases x with
      | inl x =>
        cases y with
        | inl y => exact (τ_cm t x y).mono hW
        | inr c => exact CommuteOnSubmodule.of (τ_cen t KH x c.2)
      | inr c =>
        cases y with
        | inl y => exact CommuteOnSubmodule.of (τ_cen t KH y c.2).symm
        | inr c' => exact CommuteOnSubmodule.of (commute_rightTranslation _ _ (Subgroup.mem_center_iff.1 c.2 _).symm))
  exact ⟨y, hy, hy0, fun x => (he (Sum.inl x)).choose, fun x => (he (Sum.inl x)).choose_spec,
    fun c hc => he (Sum.inr ⟨c, hc⟩)⟩

variable {w : Pl d.K}

theorem fac {i : GLw w 2 →* G2 d} (h : w ≠ s) (h' : w ≠ conjPlace d.K s) (hi : I2 d w i) :
    ∃ a : GLw w 2 →* H2 d s, (p2 d s).ker.subtype.comp a = i :=
  ⟨i.codRestrict (p2 d s).ker fun g => (hi g).2.2 s h.symm fun e => h' (by rw [e, cPl_cPl]), by ext; rfl⟩

theorem split_at_place_of_inclusion (hk : SimilitudeGroupFacts d) (hw : conjPlace d.K w ≠ w) (hG : IsGoodSimilitudeLevel d (t.K₁' KH K') w) {a : GLw w 2 →* H2 d s}
    (hi : I2 d w ((p2 d s).ker.subtype.comp a)) : UnitarySimilitudeShimura.LocalHeckeLift.Sp (localProjection s w) a KH (KOs w 2) where
  pa g := (hi g).1
  comm g δ hδ := by
    obtain ⟨i, -, -, -, hc, hu⟩ := hk.inc w hw
    obtain rfl := hu _ hi
    exact Subtype.ext (hc g δ.1 hδ).eq
  aK g hg := by
    have h1 : t.eΓ (a g).1 ∈ KH.prod K' := hG.2.1 _ hi g hg
    rw [t.Γ_H] at h1
    exact h1.1
  pK δ hδ := hG.1 _ ((lv t).mK δ hδ)

theorem exists_heckeFunction_eq_local_hecke (hK : SimilitudeGroupFacts d) (hw : conjPlace d.K w ≠ w) (h : w ≠ s) (h' : w ≠ conjPlace d.K s) (hG : IsGoodSimilitudeLevel d (t.K₁' KH K') w)
    {i : GLw w 2 →* G2 d} (hi : I2 d w i) (j : ℕ) : ∃ φ : CF KH, ∀ x ∈ DoubleCosetFunctions (t.K₁' KH K') (D2 d),
      τD t KH (some φ) x = hk (KOs w 2) ((rt _).comp i) (HeckeIndicator₂ w 2 j) x := by
  obtain ⟨a, rfl⟩ := fac h h' hi
  have S := split_at_place_of_inclusion t hK hw hG hi
  exact ⟨⟨UnitarySimilitudeShimura.LocalHeckeLift.up (localProjection s w) a KH (HeckeIndicator₂ w 2 j), S.heckeFunction_lift (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j), fun ψ hψ =>
    S.conv_comm (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j) hψ fun D hD => UnitarySimilitudeShimura.LocalHeckeLift.conv_comm (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j) hD⟩,
    fun x hx => S.heckeOperator_lift_eq (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j) (u_fix t hx)⟩

variable (KH K') in
def HeckeEigenspaceAt (Gs : Set (Pl d.K)) (y₀ : G2 d → ℂ) : Submodule ℂ (G2 d → ℂ) where
  carrier := {y | y ∈ DoubleCosetFunctions (t.K₁' KH K') (D2 d) ∧ ∀ w ∈ Gs, ∀ i, I2 d w i → ∀ j ≤ 2, ∀ c : ℂ,
    hk (KOs w 2) ((rt _).comp i) (HeckeIndicator₂ w 2 j) y₀ = c • y₀ → hk (KOs w 2) ((rt _).comp i) (HeckeIndicator₂ w 2 j) y = c • y}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun w hw i hi j hj c hc => by
    rw [map_add, ha.2 w hw i hi j hj c hc, hb.2 w hw i hi j hj c hc, smul_add]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ _ _ _ _ => by simp⟩
  smul_mem' a _ hb := ⟨Submodule.smul_mem _ _ hb.1, fun w hw i hi j hj c hc => by
    rw [map_smul, hb.2 w hw i hi j hj c hc, smul_comm]⟩

variable {Gs : Set (Pl d.K)} {α : Pl d.K → Fin 2 → ℂ} {y₀ y : G2 d → ℂ}

theorem stb_Yt (hk : SimilitudeGroupFacts d) (hG : IsGoodPlaceSet t KH K' Gs α) {B : Module.End ℂ (G2 d → ℂ)}
    (hB : IsStableUnder₃ (DoubleCosetFunctions (t.K₁' KH K') (D2 d)) B) (hC : ∀ φ, CommuteOnSubmodule (DoubleCosetFunctions (t.K₁' KH K') (D2 d)) (τD t KH (some φ)) B) :
    IsStableUnder₃ (HeckeEigenspaceAt t KH K' Gs y₀) B := fun y hy => ⟨hB y hy.1, fun w hw i hi j hj c hc => by
  obtain ⟨h1, h2, h3, h4, -⟩ := hG.2.2.2 w hw
  obtain ⟨φ, e⟩ := exists_heckeFunction_eq_local_hecke t hk (hk.cz w 1 h3 one_ne_zero).1 h1 h2 h4 hi j
  rw [← e _ (hB y hy.1), hC φ y hy.1, e _ hy.1, hy.2 w hw i hi j hj c hc, map_smul]⟩

theorem eigAt_of_mem_Yt (hG : IsGoodPlaceSet t KH K' Gs α) (hE : EigAt t KH K' Gs α y₀) (hy : y ∈ HeckeEigenspaceAt t KH K' Gs y₀) (h0 : y ≠ 0) :
    EigAt t KH K' Gs α y := ⟨hy.1, h0, fun w hw i hi => by
  obtain ⟨-, c, hc, hp⟩ := hE.2.2 w hw i hi
  exact ⟨UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun k hk => rightTranslation_automorphicForm_of_mem hy.1 ((hG.2.2.2 w hw).2.2.2.1.2.1 i hi k hk), c,
    fun j hj => hy.2 w hw i hi j hj (c j) (hc j hj), hp⟩⟩

theorem self_mem_Yt (hE : EigAt t KH K' Gs α y₀) : y₀ ∈ HeckeEigenspaceAt t KH K' Gs y₀ := ⟨hE.1, fun _ _ _ _ _ _ _ h => h⟩

theorem gen_y (hG : IsGoodPlaceSet t KH K' Gs α) (hE : EigAt t KH K' Gs α y) :
    ∀ᶠ w in cofinite, ∀ i α', SplitE d.E₀ w → I2 d w i →
      EigV w 2 ((rt _).comp i) y α' → ∀ a b, α' a ≠ qw w * α' b :=
  hG.2.2.1.mono fun w h i α' hs hi he => gen_of (hE.2.2 w (h hs) i hi) he hE.2.1 (hG.2.2.2 w (h hs)).2.2.2.2

theorem xE (h2 : X2) {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} [FiniteDimensional ℂ U]
    {Θ Z : Module.End ℂ V} (hΘ : IsStableUnder₃ U Θ) (hZ : IsStableUnder₃ U Z) {c z : ℂ} (hc : c ≠ 0)
    (e : U ≤ Z.maxGenEigenspace z) (c₁ : CommuteOnSubmodule U Θ Z) (hi : ∀ x ∈ U, Z x = z • x → Θ (Θ x) = c • Θ x) {x : V}
    (hx : x ∈ U) (hz : Z x = z • x) (h0 : Θ x ≠ 0) : trOn U Θ ≠ 0 := by
  rw [HilbertGaloisRepresentation.StableSubspaces.trOn_res]
  refine ((h2 ℂ U).2.2.1 _ _ c z hc (HilbertGaloisRepresentation.StableSubspaces.maxGenEigenspace_restrict_eq_top hZ e) (HilbertGaloisRepresentation.StableSubspaces.res_cm hΘ hZ c₁) fun u hu => Subtype.ext ?_).2
    ⟨⟨x, hx⟩, Subtype.ext (by rw [HilbertGaloisRepresentation.StableSubspaces.res_coe hZ]; exact hz), fun e' => h0 ?_⟩
  · have := congrArg Subtype.val hu
    rw [HilbertGaloisRepresentation.StableSubspaces.res_coe hZ] at this
    simp only [HilbertGaloisRepresentation.StableSubspaces.res_coe hΘ, Submodule.coe_smul]
    exact hi u u.2 this
  · have := congrArg Subtype.val e'
    rwa [HilbertGaloisRepresentation.StableSubspaces.res_coe hΘ] at this

theorem nonvanishingSupercuspidal_of_X2 (h2 : X2) : NonvanishingSupercuspidal := by
  intro d s A t KH K' f' z e Gs α y₀ hk hs hO hO' hf he hid hG hE hz hne
  have hfd := u_fd t hk hG.1 hG.2.1 hO hO'
  set U := DoubleCosetFunctions (t.K₁' KH K') (D2 d) with hU
  set P := complexHeckeOperator K' ((rt _).comp t.iA') f' with hP
  set Z := rt _ (t.iA' (scG s (SymplecticTransfer.unif s))) with hZ
  have hPU : IsStableUnder₃ U P := (lv t).swap.stable_complexHeckeOperator hf
  have hZU : IsStableUnder₃ U Z := stb_AF_tauD t none
  let Y₀ := HeckeEigenspaceAt t KH K' Gs y₀ ⊓ Module.End.eigenspace Z z
  have mY : ∀ u, u ∈ Y₀ ↔ u ∈ HeckeEigenspaceAt t KH K' Gs y₀ ∧ Z u = z • u := fun u => by simp [Y₀]
  have hY : ∀ B, IsStableUnder₃ U B → (∀ φ, CommuteOnSubmodule U (τD t KH (some φ)) B) → Commute B Z → IsStableUnder₃ Y₀ B := fun B h1 h3 h4 u hu =>
    (mY _).2 ⟨stb_Yt t hk hG h1 h3 u ((mY u).1 hu).1, by
      have := LinearMap.congr_fun h4.eq u
      simp only [Module.End.mul_apply] at this
      rw [← this, ((mY u).1 hu).2, map_smul]⟩
  have cPZ : Commute P Z := (τ_A t (KH := KH) none hf).symm
  have hPY : IsStableUnder₃ Y₀ P := hY P hPU (fun φ => CommuteOnSubmodule.of (τ_A t _ hf)) cPZ
  let W := Y₀.map P
  have hWY : W ≤ Y₀ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hPY u hu
  have hWU : W ≤ U := fun u hu => ((mY u).1 (hWY hu)).1.1
  have hW : ∀ B, IsStableUnder₃ Y₀ B → Commute B P → IsStableUnder₃ W B := by
    rintro B h1 h3 _ ⟨u, hu, rfl⟩
    have := LinearMap.congr_fun h3.eq u
    simp only [Module.End.mul_apply] at this
    exact ⟨B u, h1 u hu, this.symm⟩
  have hy₀ : y₀ ∈ Y₀ := (mY _).2 ⟨self_mem_Yt t hE, hz⟩
  have h0 : W ≠ ⊥ := fun e' => hne (by
    have : P y₀ ∈ W := ⟨y₀, hy₀, rfl⟩
    rw [e'] at this
    simpa using this)
  obtain ⟨y, hy, hy0, lam, hl, hc⟩ := common t hWU h0
    (fun x => hW _ (hY _ (stb_AF_tauD t x) (fun φ => τ_cm t _ x) (commute_family_rightTranslation_local t KH x _)) (τ_A t x hf))
    (fun c hc => hW _ (hY _ (automorphicForms_stable_central hc) (fun φ => CommuteOnSubmodule.of (τ_cen t KH _ hc))
      (commute_rightTranslation _ _ (Subgroup.mem_center_iff.1 hc _).symm)) (cm_cen hc hf).symm)
  have hyY := (mY y).1 (hWY hy)
  have descentField1 : lam none = z := (smul_left_injective ℂ hy0) ((hl none).symm.trans hyY.2)
  refine ⟨y, lam, ⟨hyY.1.1, hy0, hl, descentField1, ?_, gen_y t hG (eigAt_of_mem_Yt t hG hE hyY.1 hy0), hc⟩,
    eigAt_of_mem_Yt t hG hE hyY.1 hy0⟩
  have hfd' : FiniteDimensional ℂ ↥(U ⊓ gE (τD t KH) lam) := Submodule.finiteDimensional_of_le inf_le_left
  have hid' : ∀ x ∈ U, Z x = z • x → P (P x) = e • P x := fun x hx hzx =>
    hid (G2 d → ℂ) ((rt _).comp t.iA') x (fun a ha => rightTranslation_automorphicForm_of_mem hx ((lv t).iK a ha)) hzx
  obtain ⟨u, hu, rfl⟩ := hy
  refine xE h2 (HilbertGaloisRepresentation.StableSubspaces.isStableUnder_inf_jointGenEigenspace hPU (stb_AF_tauD t) (fun x => CommuteOnSubmodule.of (τ_A t x hf).symm) lam)
    (HilbertGaloisRepresentation.StableSubspaces.isStableUnder_inf_jointGenEigenspace hZU (stb_AF_tauD t) (fun x => τ_cm t none x) lam) he ?_ (CommuteOnSubmodule.of cPZ)
    (fun x hx => hid' x hx.1) (x := P u) ⟨hyY.1.1, mem_gE hl⟩ hyY.2 ?_
  · intro x hx
    have := (Submodule.mem_iInf _).1 hx.2 none
    rwa [descentField1] at this
  · rw [hid' u ((mY u).1 hu).1.1 ((mY u).1 hu).2]
    exact smul_ne_zero he hy0

end HilbertGaloisRepresentation.JointEigenvectors
end
end
section
open scoped Classical ComplexConjugate
open UnitarySimilitudeShimura (DoubleCosetFunctions subgroupFixedVectors rt hk HFn GLw KOs HeckeIndicator₂ EigV qw trOn)
open HilbertGaloisRepresentation.StableSubspaces (IsStableUnder₃ CommuteOnSubmodule)
open AdelicSymplecticBasics (Pl)
open HilbertGaloisRepresentation.IsRamificationPair (IwahoriCosetSpace)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.JointEigenvectors

section lin
variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} [FiniteDimensional ℂ U]
  {Θ E R : Module.End ℂ V}

theorem tr_ne (hE : IsStableUnder₃ U E) (hR : IsStableUnder₃ U R) (hΘ : ∀ x ∈ U, Θ x = (2 : ℂ) • E x - x) (hid : ∀ x ∈ U, E (E x) = E x)
    (hinj : ∀ a ∈ U, ∀ b ∈ U, E a = a → E b = b → a + R b = 0 → a = 0 ∧ b = 0) {y : V} (hy : y ∈ U)
    (hns : ∀ a ∈ U, ∀ b ∈ U, E a = a → E b = b → y ≠ a + R b) : trOn U Θ ≠ 0 := by
  set e := HilbertGaloisRepresentation.StableSubspaces.res U E with he
  set r := HilbertGaloisRepresentation.StableSubspaces.res U R with hr
  have ee : ∀ u, e (e u) = e u := fun u => Subtype.ext (by
    simp only [he, HilbertGaloisRepresentation.StableSubspaces.res_coe hE]; exact hid u u.2)
  have hS : IsStableUnder₃ U ((2 : ℂ) • E - 1) := fun x hx => by
    simpa using sub_mem (U.smul_mem 2 (hE x hx)) hx
  have e1 : trOn U Θ = LinearMap.trace ℂ U ((2 : ℂ) • e - 1) := by
    rw [UnitarySimilitudeShimura.D.trOn_congr (g := (2 : ℂ) • E - 1) (fun x hx => by simp [hΘ x hx]), HilbertGaloisRepresentation.StableSubspaces.trOn_res]
    congr 1
    exact LinearMap.ext fun x => Subtype.ext (by
      rw [HilbertGaloisRepresentation.StableSubspaces.res_coe hS]; simp [he, HilbertGaloisRepresentation.StableSubspaces.res_coe hE])
  let W := LinearMap.range e
  have pj : LinearMap.IsProj W e := ⟨fun x => LinearMap.mem_range_self e x, by
    rintro _ ⟨u, rfl⟩; exact ee u⟩
  have e2 : LinearMap.trace ℂ U e = (Module.finrank ℂ W : ℂ) := pj.trace
  let ψ : (W × W) →ₗ[ℂ] U := (W.subtype).coprod (r ∘ₗ W.subtype)
  have hψ : ∀ p, ((ψ p : U) : V) = (p.1 : U) + R (p.2 : U) := fun p => by
    simp [ψ, hr, HilbertGaloisRepresentation.StableSubspaces.res_coe hR]
  have hw : ∀ a : W, E ((a : U) : V) = (a : U) := fun a => by
    obtain ⟨u, hu⟩ := a.2
    rw [← hu]
    simpa [he, HilbertGaloisRepresentation.StableSubspaces.res_coe hE] using hid u u.2
  have inj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun p hp => by
    have := hinj _ (p.1 : U).2 _ (p.2 : U).2 (hw _) (hw _) (by rw [← hψ, hp]; rfl)
    exact Prod.ext (Subtype.ext (Subtype.ext this.1)) (Subtype.ext (Subtype.ext this.2))
  have hnt : LinearMap.range ψ ≠ ⊤ := fun h => by
    obtain ⟨p, hp⟩ := (LinearMap.range_eq_top.1 h) ⟨y, hy⟩
    exact hns _ (p.1 : U).2 _ (p.2 : U).2 (hw _) (hw _) (by rw [← hψ, hp])
  have hlt := Submodule.finrank_lt hnt
  rw [LinearMap.finrank_range_of_inj inj, Module.finrank_prod] at hlt
  rw [e1, map_sub, map_smul, e2, LinearMap.trace_one, smul_eq_mul]
  intro h0
  have : ((Module.finrank ℂ W + Module.finrank ℂ W : ℕ) : ℂ) = (Module.finrank ℂ U : ℕ) := by
    push_cast; linear_combination h0
  have := Nat.cast_injective this
  omega
end lin

section loc
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {s : Pl E} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : GLw s 2 →* Module.End ℂ V}

theorem iwahoriGL2_eq_iwahori_rank_two : IwahoriGL2 s = AutomorphicRepresentationsGL.Iw s 2 := by
  unfold IwahoriGL2 AutomorphicRepresentationsGL.Iw
  congr 1
  ext g
  refine and_congr_right fun _ => ⟨fun h a b hb => ?_, fun h => h 1 0 (by simp)⟩
  have : a = 1 ∧ b = 0 := by omega
  rw [this.1, this.2]
  exact h

theorem q_eq : (SymplecticTransfer.qv s : ℂ) = (qw s : ℂ) := by
  exact (UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂ s).symm

theorem iwahoriGL2_le_maximalCompact : IwahoriGL2 s ≤ KOs s 2 := by
  rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact iwahoriGL2_le_integralGL

theorem out_K (k : IwahoriCosetSpace s) : k.out.1 ∈ KOs s 2 := k.out.2

def k₁ : IwahoriCosetSpace s := ((1 : KOs s 2) : IwahoriCosetSpace s)

theorem out_mem_iwahoriGL2_iff (k : IwahoriCosetSpace s) : k.out.1 ∈ IwahoriGL2 s ↔ k = k₁ := by
  have e : k = k₁ ↔ (k.out : IwahoriCosetSpace s) = k₁ := by rw [QuotientGroup.out_eq' k]
  rw [e, k₁, QuotientGroup.eq, iwahoriGL2_eq_iwahori_rank_two, Subgroup.mem_subgroupOf]
  simp

theorem j_inj : Function.Injective fun k : IwahoriCosetSpace s => (k.out.1 : GLw s 2 ⧸ IwahoriGL2 s) := by
  intro k k' e
  have e' := QuotientGroup.eq.1 e
  rw [iwahoriGL2_eq_iwahori_rank_two] at e'
  rw [← QuotientGroup.out_eq' k, ← QuotientGroup.out_eq' k']
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using e'))

theorem hkc_fSt_eq_smul_sum_sub {x : V} (hx : x ∈ subgroupFixedVectors (IwahoriGL2 s) ρ) :
    complexHeckeOperator (IwahoriGL2 s) ρ (fSt s) x = ((2 : ℂ) / ((qw s : ℂ) + 1)) • (∑ k : IwahoriCosetSpace s, ρ k.out.1 x) - x := by
  rw [TraceIdentityLemmas.complexHeckeOperator_eq_finsum_smul ρ hf_St, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun k : IwahoriCosetSpace s =>
    (k.out.1 : GLw s 2 ⧸ IwahoriGL2 s)) _ (fun δ hδ => ?_), Finset.sum_image fun _ _ _ _ e => j_inj e]
  · have term : ∀ k : IwahoriCosetSpace s, fSt s (Quotient.out (k.out.1 : GLw s 2 ⧸ IwahoriGL2 s)) • ρ (Quotient.out (k.out.1 : GLw s 2 ⧸ IwahoriGL2 s)) x =
        ((2 : ℂ) / ((qw s : ℂ) + 1)) • ρ k.out.1 x - (if k = k₁ then 1 else 0 : ℂ) • ρ k.out.1 x := fun k => by
      obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := IwahoriGL2 s) k.out.1
      erw [e]
      rw [(hf_St.1 c hc _).2, UnitarySimilitudeShimura.Hk.fix_mul hx _ hc, ← sub_smul]
      congr 1
      have hK : k.out.1 ∈ SymplecticTransfer.IntegralGLSubgroup s (Fin 2) := by rw [← UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact out_K k
      simp only [fSt, if_pos hK, out_mem_iwahoriGL2_iff, q_eq]
    simp only [term, Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_eq_single k₁ (fun k _ hk => by simp [hk]) (by simp)]
    simp only [if_true, one_smul]
    exact UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hx _ ((out_mem_iwahoriGL2_iff _).2 rfl)
  · have h0 : fSt s δ.out ≠ 0 := fun e => hδ (by simp [e])
    have hK : δ.out ∈ KOs s 2 := by
      by_contra c
      refine h0 ?_
      have c' : δ.out ∉ SymplecticTransfer.IntegralGLSubgroup s (Fin 2) := by rwa [← UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]
      have c2 : δ.out ∉ IwahoriGL2 s := fun h => c (iwahoriGL2_le_maximalCompact h)
      simp [fSt, c', c2]
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨((⟨δ.out, hK⟩ : KOs s 2) : IwahoriCosetSpace s), Finset.mem_univ _, ?_⟩)
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul ((AutomorphicRepresentationsGL.Iw s 2).subgroupOf (KOs s 2)) (⟨δ.out, hK⟩ : KOs s 2)
    show (((Quotient.out (((⟨δ.out, hK⟩ : KOs s 2) : IwahoriCosetSpace s))) : KOs s 2).1 : GLw s 2 ⧸ IwahoriGL2 s) = δ
    erw [hm]
    conv_rhs => rw [← QuotientGroup.out_eq' δ]
    refine QuotientGroup.eq.2 ?_
    have hm' : ((m : KOs s 2) : GLw s 2) ∈ IwahoriGL2 s := by rw [iwahoriGL2_eq_iwahori_rank_two]; exact m.2
    simpa using inv_mem hm'

def SteinbergIdempotent (ρ : GLw s 2 →* Module.End ℂ V) : Module.End ℂ V := (2⁻¹ : ℂ) • (complexHeckeOperator (IwahoriGL2 s) ρ (fSt s) + 1)

theorem q1 : (qw s : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _

theorem Es_eq_smul_sum {x : V} (hx : x ∈ subgroupFixedVectors (IwahoriGL2 s) ρ) : SteinbergIdempotent ρ x = ((qw s : ℂ) + 1)⁻¹ • ∑ k : IwahoriCosetSpace s, ρ k.out.1 x := by
  have := q1 (s := s)
  simp only [SteinbergIdempotent, LinearMap.smul_apply, LinearMap.add_apply, hkc_fSt_eq_smul_sum_sub hx, Module.End.one_apply, sub_add_cancel, smul_smul]
  congr 1
  field_simp

theorem Es_mem_fixK {x : V} (hx : x ∈ subgroupFixedVectors (IwahoriGL2 s) ρ) : SteinbergIdempotent ρ x ∈ subgroupFixedVectors (KOs s 2) ρ := by
  rw [Es_eq_smul_sum hx]
  refine Submodule.smul_mem _ _ (HilbertGaloisRepresentation.A.UnitaryGroupElements.sum_cosets_mem_fixedVectors ρ ?_)
  rwa [← iwahoriGL2_eq_iwahori_rank_two]

theorem Es_eq_self_of_mem_fixK {x : V} (hx : x ∈ subgroupFixedVectors (KOs s 2) ρ) : SteinbergIdempotent ρ x = x := by
  have hI : x ∈ subgroupFixedVectors (IwahoriGL2 s) ρ := UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hx a (iwahoriGL2_le_maximalCompact ha)
  rw [Es_eq_smul_sum hI, Finset.sum_congr rfl fun k _ => UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hx _ (out_K k), Finset.sum_const,
    Finset.card_univ, HilbertGaloisRepresentation.IsRamificationPair.card_iwahori_cosets_eq_qw_add_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ q1, one_smul]

theorem mem_fixK_of_Es_eq_self {x : V} (hx : x ∈ subgroupFixedVectors (IwahoriGL2 s) ρ) (h : SteinbergIdempotent ρ x = x) : x ∈ subgroupFixedVectors (KOs s 2) ρ := h ▸ Es_mem_fixK hx
end loc
end HilbertGaloisRepresentation.JointEigenvectors
end
end
section
open scoped Classical ComplexConjugate
open UnitarySimilitudeShimura (DoubleCosetFunctions subgroupFixedVectors rt hk HFn GLw KOs HeckeIndicator₂ EigV qw trOn)
open HilbertGaloisRepresentation.StableSubspaces (IsStableUnder₃ CommuteOnSubmodule)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
open AdelicSymplecticBasics (Pl)
open AutomorphyLiftingStatement (conjPlace cPl_cPl)
open HilbertGaloisRepresentation.IsRamificationPair (IwahoriCosetSpace eta zu)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.JointEigenvectors

section form
variable {Γ : Type} [Group Γ] {Δ : Subgroup Γ} {𝓛 : Set (Subgroup Γ)} (S : UnitarySimilitudeShimura.AdelicSimilitudeGroup.Sys Δ 𝓛)

def SesquilinearIntegrand (f b : Γ → ℂ) : Γ → ℂ := fun x => conj (f x) * b x

theorem rightTranslation_mem_smooth {f : Γ → ℂ} (hf : f ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) (g : Γ) : rt Γ g f ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S :=
  let ⟨L, hL, h⟩ := hf; ⟨_, S.cj g L hL, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rightTranslation_mem_doubleCosetFunctions h g⟩

theorem sesquilinearIntegrand_mem_smooth {f b : Γ → ℂ} (hf : f ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) (hb : b ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) : SesquilinearIntegrand f b ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S := UnitarySimilitudeShimura.AdelicSimilitudeGroup.conj_mul_mem_smoothFunctions S hf hb

include S in
theorem I_zero : UnitarySimilitudeShimura.AdelicSimilitudeGroup.I Δ 𝓛 0 = 0 := by
  have := UnitarySimilitudeShimura.AdelicSimilitudeGroup.I_mul S 0 (zero_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S))
  simpa using this

theorem I_sum {ι : Type} (F : Finset ι) (u : ι → Γ → ℂ) (hu : ∀ i, u i ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) {b : Γ → ℂ}
    (hb : b ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) : ∑ i ∈ F, UnitarySimilitudeShimura.AdelicSimilitudeGroup.I Δ 𝓛 (SesquilinearIntegrand (u i) b) = UnitarySimilitudeShimura.AdelicSimilitudeGroup.I Δ 𝓛 (SesquilinearIntegrand (∑ i ∈ F, u i) b) := by
  induction F using Finset.induction_on with
  | empty =>
    have : SesquilinearIntegrand (∑ i ∈ (∅ : Finset ι), u i) b = 0 := by ext x; simp [SesquilinearIntegrand]
    rw [Finset.sum_empty, this, I_zero S]
  | insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    have e : SesquilinearIntegrand (u i + ∑ i ∈ F, u i) b = SesquilinearIntegrand (u i) b + SesquilinearIntegrand (∑ i ∈ F, u i) b := by
      ext x; simp [SesquilinearIntegrand, add_mul]
    rw [e, UnitarySimilitudeShimura.AdelicSimilitudeGroup.I_add S (sesquilinearIntegrand_mem_smooth S (hu i) hb) (sesquilinearIntegrand_mem_smooth S (sum_mem fun i _ => hu i) hb)]

theorem orth {ι : Type} [Fintype ι] (g : ι → Γ) {y b b' : Γ → ℂ} (hy : y ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) (hb : b ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S)
    (hb' : b' ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) (h0 : ∑ i, rt Γ (g i) y = 0) (hg : ∀ i, rt Γ (g i) b' = b)
    (hn : (Fintype.card ι : ℂ) ≠ 0) : UnitarySimilitudeShimura.AdelicSimilitudeGroup.I Δ 𝓛 (SesquilinearIntegrand y b') = 0 := by
  have e : ∀ i, UnitarySimilitudeShimura.AdelicSimilitudeGroup.I Δ 𝓛 (SesquilinearIntegrand y b') = UnitarySimilitudeShimura.AdelicSimilitudeGroup.I Δ 𝓛 (SesquilinearIntegrand (rt Γ (g i) y) b) := fun i => by
    refine (UnitarySimilitudeShimura.AdelicSimilitudeGroup.invariantIntegral_rightTranslation S (g i) (sesquilinearIntegrand_mem_smooth S hy hb')).symm.trans (congrArg _ ?_)
    rw [← hg i]
    rfl
  have e2 := I_sum S Finset.univ (fun i => rt Γ (g i) y) (fun i => rightTranslation_mem_smooth S hy _) hb
  rw [h0, ← Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, Finset.card_univ] at e2
  have z : SesquilinearIntegrand (0 : Γ → ℂ) b = 0 := by ext x; simp [SesquilinearIntegrand]
  rw [z, I_zero S, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_left hn

theorem zero_of {y a c : Γ → ℂ} (hy : y ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) (ha : a ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S) (hc : c ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S)
    (h1 : UnitarySimilitudeShimura.AdelicSimilitudeGroup.I Δ 𝓛 (SesquilinearIntegrand y a) = 0) (h2 : UnitarySimilitudeShimura.AdelicSimilitudeGroup.I Δ 𝓛 (SesquilinearIntegrand y c) = 0) (e : y = a + c) : y = 0 := by
  obtain ⟨R, -, h3, h4⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.norm_real S hy
  refine h4 ?_
  have e2 : (fun x => conj (y x) * y x) = SesquilinearIntegrand y a + SesquilinearIntegrand y c := by
    ext x
    simp only [SesquilinearIntegrand, Pi.add_apply]
    rw [← mul_add]
    exact congrArg _ (congrFun e x)
  rw [e2, UnitarySimilitudeShimura.AdelicSimilitudeGroup.I_add S (sesquilinearIntegrand_mem_smooth S hy ha) (sesquilinearIntegrand_mem_smooth S hy hc), h1, h2, add_zero] at h3
  exact_mod_cast h3.symm
end form

section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : GLw w 2 →* Module.End ℂ V} {y : V} {α : Fin 2 → ℂ}

theorem fix_unit (hK : y ∈ subgroupFixedVectors (KOs w 2) ρ) (hS : ∀ h : GLw w 2, h.val.det = 1 → ρ h y = y) {g : GLw w 2}
    (hg : ‖g.val.det‖ = 1) : ρ g y = y := by
  have hu : g.val.det ≠ 0 := fun e => by simp [e] at hg
  set k₀ : GLw w 2 := HilbertGaloisRepresentation.A.UnitaryGroupElements.mkG g.val.det 0 0 1 (by simpa using hu) with hk₀
  have hk : k₀ ∈ KOs w 2 := by
    rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]
    refine mem_K2.2 ⟨?_, ?_⟩
    · simp [hk₀, HilbertGaloisRepresentation.A.UnitaryGroupElements.val_mkG_eq_matrix, hg]
    · simp [hk₀, HilbertGaloisRepresentation.A.UnitaryGroupElements.val_mkG_eq_matrix, Matrix.det_fin_two_of, hg]
  have hd : (g * k₀⁻¹).val.det = 1 := by
    have e : k₀.val.det = g.val.det := by simp [hk₀, HilbertGaloisRepresentation.A.UnitaryGroupElements.val_mkG_eq_matrix, Matrix.det_fin_two_of]
    have e2 : (g * k₀⁻¹ * k₀).val.det = g.val.det := by simp
    rw [Units.val_mul (g * k₀⁻¹), Matrix.det_mul, e] at e2
    exact mul_right_cancel₀ hu (e2.trans (one_mul _).symm)
  have : g = g * k₀⁻¹ * k₀ := by group
  rw [this, map_mul, Module.End.mul_apply, UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hK k₀ hk, hS _ hd]

theorem ratio (h0 : y ≠ 0) (hS : ∀ h : GLw w 2, h.val.det = 1 → ρ h y = y) (hE : EigV w 2 ρ y α) :
    ∃ a b, α a = qw w * α b := by
  obtain ⟨hK, t, ht, hp⟩ := hE
  obtain ⟨-, e1, e2⟩ := HeckeMaximumPrinciple.hp_coeff hp
  have T1 := HilbertGaloisRepresentation.IsRamificationPair.hecke_T_one_eq_sum_iwahori_cosets hK
  have T2 := HilbertGaloisRepresentation.IsRamificationPair.hecke_T_two_eq_apply_zu hK
  have term : ∀ k : IwahoriCosetSpace w, ρ (k.out.1 * eta w) y = ρ (eta w) y := fun k => by
    have hk := (SetLike.ext_iff.1 (UnitarySimilitudeShimura.LocalHeckeLift.kos_eq (w := w) (N := 2)) _).1 k.out.2
    have hd : ‖((eta w)⁻¹ * k.out.1 * eta w).val.det‖ = 1 := by
      have := HilbertGaloisRepresentation.IsRamificationPair.conj_det (eta w)⁻¹ k.out.1
      rw [inv_inv] at this
      rw [this]
      exact (mem_K2.1 hk).2
    have e : k.out.1 * eta w = eta w * ((eta w)⁻¹ * k.out.1 * eta w) := by group
    rw [e, map_mul, Module.End.mul_apply, fix_unit hK hS hd]
  rw [Finset.sum_congr rfl fun k _ => term k, Finset.sum_const, Finset.card_univ, HilbertGaloisRepresentation.IsRamificationPair.card_iwahori_cosets_eq_qw_add_one,
    ht 1 (by omega)] at T1
  rw [ht 2 le_rfl] at T2
  have hq : (qw w : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  set c := t 1 / ((qw w : ℂ) + 1) with hc
  have h1 : ρ (eta w) y = c • y := by
    rw [← Nat.cast_smul_eq_nsmul ℂ] at T1
    push_cast at T1
    rw [hc, div_eq_inv_mul, ← smul_smul, T1, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have h2 : t 2 = c ^ 2 := by
    refine smul_left_injective ℂ h0 ?_
    show t 2 • y = c ^ 2 • y
    rw [T2, ← HilbertGaloisRepresentation.IsRamificationPair.eta_sq, map_mul, Module.End.mul_apply, h1, map_smul, h1, smul_smul, sq]
  have s1 : α 0 + α 1 = ((qw w : ℂ) + 1) * c := by rw [← e1, hc]; field_simp
  have s2 : α 0 * α 1 = qw w * c ^ 2 := by rw [← e2, h2]
  have : (α 0 - c) * (α 0 - qw w * c) = 0 := by linear_combination α 0 * s1 - s2
  rcases mul_eq_zero.1 this with e | e
  · have a0 : α 0 = c := sub_eq_zero.1 e
    exact ⟨1, 0, by rw [a0]; rw [a0] at s1; linear_combination s1⟩
  · have a0 : α 0 = qw w * c := sub_eq_zero.1 e
    refine ⟨0, 1, ?_⟩
    have : α 1 = c := by rw [a0] at s1; linear_combination s1
    rw [a0, this]
end loc
end HilbertGaloisRepresentation.JointEigenvectors
end
end
section
open scoped Classical
open UnitarySimilitudeShimura (DoubleCosetFunctions subgroupFixedVectors rt hk HFn GLw KOs HeckeIndicator₂ EigV qw trOn SplitE)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open AdelicSymplecticBasics (Pl)
open AutomorphyLiftingStatement (conjPlace cPl_cPl)
open QuaternionJacquetLanglands (IsSplitPlaceEmbedding)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.JointEigenvectors
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr) {KH : Subgroup (H2 d s)} {K' : Subgroup (GLw s 2)}

theorem jU_mem_D2 {δ : d.Γ} (h : δ ∈ d.Δ) : jU d δ ∈ D2 d := by
  have : d.Δ ≤ (D2 d).comap (jU d) := by
    show QuaternionJacquetLanglands.Quat.ΔU d.C d.Q ≤ _
    unfold QuaternionJacquetLanglands.Quat.ΔU
    exact (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure hg
  exact this h

theorem S2_U (g : d.Γ) : S2 d g.1 1 := by
  have h : QuaternionJacquetLanglands.θ d.C g.1 = g.1 := g.2
  simp [S2, h]

theorem isLocalInclusion_localInclusion : I2 d s t.iA' := fun h => ⟨component_localInclusion t h, by
  refine (t.Γ_ν _ _).2 ?_
  rw [decomposition_localInclusion_GL2_eq]
  simp [S2], fun u h1 h2 => by
  rw [← t.Γ_u _ u h1 h2, decomposition_localInclusion_GL2_eq]
  simp⟩

theorem unitaryInclusion_eq_localInclusion (hK2 : SimilitudeGroupFacts d) (hS : conjPlace d.K s ≠ s) {i : GLw s 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C s i) (h : GLw s 2) :
    jU d (i h) = t.iA' h := by
  obtain ⟨i₂, -, -, -, -, hu⟩ := hK2.inc s hS
  have a := hu _ (isLocalInclusion_localInclusion t)
  have b : (jU d).comp i = i₂ := hu _ fun h => ⟨(hi h).1, S2_U _, (hi h).2⟩
  rw [a, ← b]
  rfl

theorem conj_U {x : G2 d} (hK2 : SimilitudeGroupFacts d) {g : d.Γ} : x.1 * g.1 * x.1⁻¹ ∈ QuaternionJacquetLanglands.U2 d.C := by
  obtain ⟨ν, hν⟩ := (hK2.mem x.1).1 x.2
  have hg : QuaternionJacquetLanglands.θ d.C g.1 = g.1 := g.2
  set c := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (UnitarySimilitudeShimura.RationalFiniteAdeles d.K).subtype.toMonoidHom ν) with hc
  have hcg : g.1 * c = c * g.1 :=
    Units.ext (Matrix.scalar_commute _ (fun _ => Commute.all _ _) g.1.val).symm.eq
  have hν' : QuaternionJacquetLanglands.θ d.C x.1 * c = x.1 := hν
  show QuaternionJacquetLanglands.θ d.C (x.1 * g.1 * x.1⁻¹) = x.1 * g.1 * x.1⁻¹
  rw [map_mul, map_mul, map_inv, hg]
  conv_rhs => rw [← hν']
  have : QuaternionJacquetLanglands.θ d.C x.1 * c * g.1 * (QuaternionJacquetLanglands.θ d.C x.1 * c)⁻¹ = QuaternionJacquetLanglands.θ d.C x.1 * (c * g.1) * c⁻¹ * (QuaternionJacquetLanglands.θ d.C x.1)⁻¹ := by group
  rw [this, ← hcg]
  group

theorem rightTranslation_eq_of_det_eq_one (hK : AdelicUnitaryGroupFacts d) (hK2 : SimilitudeGroupFacts d) (hS : conjPlace d.K s ≠ s) {L : Subgroup (G2 d)} (hL : IsOpen (L : Set (G2 d)))
    {a : G2 d → ℂ} (ha : a ∈ DoubleCosetFunctions L (D2 d)) (hA : ∀ h : GLw s 2, h.val.det = 1 → rt _ (t.iA' h) a = a) (g : d.Γ)
    (hg : g.1.val.det = 1) : rt _ (jU d g) a = a := by
  have := hK.top
  have := hK2.top
  obtain ⟨i, hi, -, -, -, -, -, -⟩ := hK.inc s hS
  refine funext fun x => ?_
  show a (x * jU d g) = a x
  let g₁ : d.Γ := ⟨_, conj_U (x := x) hK2 (g := g)⟩
  have e1 : jU d g₁ = x * jU d g * x⁻¹ := Subtype.ext rfl
  have hd : g₁.1.val.det = 1 := by
    show (x.1 * g.1 * x.1⁻¹).val.det = 1
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hg, mul_one, ← Matrix.det_mul, ← Units.val_mul,
      mul_inv_cancel]
    simp
  let V : Subgroup d.Γ := (L.comap (MulAut.conj x⁻¹).toMonoidHom).comap (jU d)
  have cj : Continuous (jU d) := continuous_subtype_val.subtype_mk _
  have hV : IsOpen (V : Set d.Γ) := by
    have e : (V : Set d.Γ) = (fun u => x⁻¹ * jU d u * x) ⁻¹' (L : Set (G2 d)) := by
      ext u
      simp [V]
    rw [e]
    exact hL.preimage ((continuous_const.mul cj).mul continuous_const)
  obtain ⟨δ, hδ, h, hh, u, hu, e⟩ := hK.sa s i V g₁ hS hi hV hd
  have hl : x⁻¹ * jU d u * x ∈ L := by simpa [V, MulAut.conj_apply] using hu
  set p := p2 d s x with hp
  have hh' : (p⁻¹ * h * p).val.det = 1 := by
    have := HilbertGaloisRepresentation.IsRamificationPair.conj_det p⁻¹ h
    rwa [inv_inv, hh] at this
  have e2 : t.iA' h * x = x * t.iA' (p⁻¹ * h * p) := by
    refine t.eΓ.injective ?_
    rw [map_mul, map_mul, decomposition_localInclusion_GL2_eq, decomposition_localInclusion_GL2_eq]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_mul, t.Γ_s, ← hp]
    group
  have e3 : x * jU d g = jU d δ * (t.iA' h * x * (x⁻¹ * jU d u * x)) := by
    have : x * jU d g = jU d g₁ * x := by rw [e1]; group
    rw [this, e, map_mul, map_mul, unitaryInclusion_eq_localInclusion t hK2 hS hi]
    group
  rw [e3, ha.2 _ (jU_mem_D2 hδ), show a (t.iA' h * x * (x⁻¹ * jU d u * x)) = rt _ (x⁻¹ * jU d u * x) a (t.iA' h * x) from rfl,
    rightTranslation_automorphicForm_of_mem ha hl, e2]
  exact congrFun (hA _ hh') x

variable {w : Pl d.K}

theorem det_w (hK : AdelicUnitaryGroupFacts d) (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* G2 d} (hi : I2 d w i) {a : G2 d → ℂ}
    (hJ : ∀ g : d.Γ, g.1.val.det = 1 → rt _ (jU d g) a = a) {h : GLw w 2} (hh : h.val.det = 1) : rt _ (i h) a = a := by
  have mU : ∀ h, (i h).1 ∈ QuaternionJacquetLanglands.U2 d.C := fun h => by
    have := (hi h).2.1
    show QuaternionJacquetLanglands.θ d.C (i h).1 = (i h).1
    simpa [S2] using this
  let iU : GLw w 2 →* d.Γ :=
    { toFun := fun h => ⟨(i h).1, mU h⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  have hI : IsSplitPlaceEmbedding d.C w iU := fun h => ⟨(hi h).1, (hi h).2.2⟩
  obtain ⟨i₀, -, -, -, -, hu, hD, -⟩ := hK.inc w hw
  have h1 : (iU h).1.val.det = 1 := by rw [hu iU hI]; exact hD h hh
  have h2 : jU d (iU h) = i h := Subtype.ext rfl
  rw [← h2]
  exact hJ _ h1

variable {Gs : Set (Pl d.K)} {α : Pl d.K → Fin 2 → ℂ}

theorem no_sl (hK : AdelicUnitaryGroupFacts d) (hK2 : SimilitudeGroupFacts d) (hs : SplitE d.E₀ s) (hG : IsGoodPlaceSet t KH K' Gs α) (hO : IsOpen (K' : Set (GLw s 2)))
    {y a : G2 d → ℂ} {lam : Option (CF KH) → ℂ} (hE : EigAt t KH K' Gs α y) (hl : ∀ x, τD t KH x y = lam x • y)
    (ha : a ∈ DoubleCosetFunctions (t.K₁' KH K') (D2 d)) (h0 : a ≠ 0) (hal : ∀ x, τD t KH x a = lam x • a)
    (hA : ∀ h : GLw s 2, h.val.det = 1 → rt _ (t.iA' h) a = a) : False := by
  have hS : conjPlace d.K s ≠ s := (hK2.cz s 1 hs one_ne_zero).1
  have hJ := rightTranslation_eq_of_det_eq_one t hK hK2 hS (L := t.K₁' KH K') (by
    have e : (t.K₁' KH K' : Set (G2 d)) = t.eΓ ⁻¹' ((KH : Set _) ×ˢ (K' : Set _)) := rfl
    exact e ▸ (hG.1.prod hO).preimage t.cΓ.1) ha hA
  obtain ⟨w, hw, hsp, -⟩ := UnitarySimilitudeShimura.E.eSplit d.K d.E₀ d.base (Filter.eventually_cofinite.1 hG.2.2.1).toFinset ∅ (by simp)
  have hwG : w ∈ Gs := by
    by_contra c
    refine hw (Set.Finite.mem_toFinset _ |>.2 ?_)
    exact fun h => c (h hsp)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG.2.2.2 w hwG
  have hcw := (hK2.cz w 1 h3 one_ne_zero).1
  obtain ⟨i, hi, -⟩ := hK2.inc w hcw
  obtain ⟨-, c, hc, hp⟩ := hE.2.2 w hwG i hi
  have hfix : a ∈ subgroupFixedVectors (KOs w 2) ((rt _).comp i) :=
    UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun k hk => rightTranslation_automorphicForm_of_mem ha (h4.2.1 i hi k hk)
  have hT : ∀ j ≤ 2, hk (KOs w 2) ((rt _).comp i) (HeckeIndicator₂ w 2 j) a = c j • a := fun j hj => by
    obtain ⟨φ, e⟩ := exists_heckeFunction_eq_local_hecke t hK2 hcw h1 h2 h4 hi j
    have e1 : lam (some φ) = c j := smul_left_injective ℂ hE.2.1
      ((hl _).symm.trans ((e y hE.1).trans (hc j hj)))
    rw [← e a ha, hal, e1]
  obtain ⟨u, v, e⟩ := ratio (ρ := (rt _).comp i) h0 (fun h hh => det_w hK hcw hi hJ hh) ⟨hfix, c, hT, hp⟩
  exact h5 u v e
end HilbertGaloisRepresentation.JointEigenvectors
end
end
section
open scoped Classical
open UnitarySimilitudeShimura (DoubleCosetFunctions subgroupFixedVectors rt hk HFn GLw KOs HeckeIndicator₂ EigV qw trOn SplitE)
open HilbertGaloisRepresentation.StableSubspaces (IsStableUnder₃ CommuteOnSubmodule)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
open AdelicSymplecticBasics (Pl)
open HilbertGaloisRepresentation.IsRamificationPair (IwahoriCosetSpace eta)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.JointEigenvectors

section gen
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
def stS (ρ : G →* Module.End ℂ V) (y : V) : Subgroup G where
  carrier := {g | ρ g y = y}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    show ρ (a * b) y = y
    rw [map_mul, Module.End.mul_apply, show ρ b y = y from hb, show ρ a y = y from ha]
  inv_mem' {a} ha := by
    show ρ a⁻¹ y = y
    conv_lhs => rw [← show ρ a y = y from ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rho_zero {ρ : G →* Module.End ℂ V} {g : G} {x : V} (h : ρ g x = 0) : x = 0 := by
  have : ρ g⁻¹ (ρ g x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, h, map_zero]
end gen

theorem hkc_fSt_eq_two_smul_Es_sub {E : Type} [Field E] [NumberField E] {s : Pl E} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : GLw s 2 →* Module.End ℂ V) (x : V) : complexHeckeOperator (IwahoriGL2 s) ρ (fSt s) x = (2 : ℂ) • SteinbergIdempotent ρ x - x := by
  simp only [SteinbergIdempotent, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, smul_smul]
  norm_num

variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr) {KH : Subgroup (H2 d s)} {Gs : Set (Pl d.K)}
  {α : Pl d.K → Fin 2 → ℂ} {y : G2 d → ℂ} {lam : Option (CF KH) → ℂ}

abbrev ρA : GLw s 2 →* Module.End ℂ (G2 d → ℂ) := (rt _).comp t.iA'
variable (KH) in
abbrev IwahoriLevelForms : Submodule ℂ (G2 d → ℂ) := DoubleCosetFunctions (t.K₁' KH (IwahoriGL2 s)) (D2 d)

theorem stb_UU_Es : IsStableUnder₃ (IwahoriLevelForms t KH) (SteinbergIdempotent (ρA t)) := fun x hx =>
  Submodule.smul_mem _ _ (add_mem ((lv t).swap.stable_complexHeckeOperator hf_St x hx) hx)

theorem τ_E (x : Option (CF KH)) : Commute (τD t KH x) (SteinbergIdempotent (ρA t)) :=
  ((τ_A t x hf_St).add_right (Commute.one_right _)).smul_right _

theorem u_I {x : G2 d → ℂ} (hx : x ∈ (IwahoriLevelForms t KH)) : x ∈ subgroupFixedVectors (IwahoriGL2 s) (ρA t) :=
  UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => rightTranslation_automorphicForm_of_mem hx ((lv t).iK a ha)

theorem stb_UU_rt_eta_inv : IsStableUnder₃ (IwahoriLevelForms t KH) (rt _ (t.iA' (eta s)⁻¹)) := stb_AF_rt_of_normalizes fun l hl => by
  obtain ⟨h, hh, a, ha, rfl⟩ := (lv t).sp l hl
  have h3 : eta s * a * (eta s)⁻¹ ∈ IwahoriGL2 s := by
    rw [iwahoriGL2_eq_iwahori_rank_two]
    exact HilbertGaloisRepresentation.IsRamificationPair.conj_I (by rwa [← iwahoriGL2_eq_iwahori_rank_two])
  have e : (t.iA' (eta s)⁻¹)⁻¹ * (h.1 * t.iA' a) * t.iA' (eta s)⁻¹ = h.1 * t.iA' (eta s * a * (eta s)⁻¹) := by
    rw [map_mul, map_mul, map_inv, inv_inv, ← mul_assoc, ← mul_assoc, ← (commute_localInclusion t h (eta s)).eq]
    simp only [mul_assoc]
  show _ ∈ _
  rw [show (p2 d s).ker.subtype h = h.1 from rfl] at *
  rw [e]
  exact mul_mem ((lv t).mK h hh) ((lv t).iK _ h3)

theorem inj_core (hK : AdelicUnitaryGroupFacts d) (hK2 : SimilitudeGroupFacts d) (hs : SplitE d.E₀ s) (hG : IsGoodPlaceSet t KH (IwahoriGL2 s) Gs α)
    [FiniteDimensional ℂ (IwahoriLevelForms t KH)] (hE : EigAt t KH (IwahoriGL2 s) Gs α y) (hl : ∀ x, τD t KH x y = lam x • y) :
    ∀ a ∈ (IwahoriLevelForms t KH) ⊓ gE (τD t KH) lam, ∀ b ∈ (IwahoriLevelForms t KH) ⊓ gE (τD t KH) lam, SteinbergIdempotent (ρA t) a = a → SteinbergIdempotent (ρA t) b = b →
      a + rt _ (t.iA' (eta s)⁻¹) b = 0 → a = 0 ∧ b = 0 := by
  intro a ha b hb ea eb e
  set U' := (IwahoriLevelForms t KH) ⊓ gE (τD t KH) lam with hU'
  set R := rt _ (t.iA' (eta s)⁻¹) with hR
  have hτ : ∀ x, IsStableUnder₃ U' (τD t KH x) := fun x =>
    HilbertGaloisRepresentation.StableSubspaces.isStableUnder_inf_jointGenEigenspace (stb_AF_tauD t x) (stb_AF_tauD t) (fun x' => τ_cm t x x') lam
  let N : Submodule ℂ (G2 d → ℂ) :=
    { carrier := {a | a ∈ U' ∧ SteinbergIdempotent (ρA t) a = a ∧ ∃ b ∈ U', SteinbergIdempotent (ρA t) b = b ∧ a + R b = 0}
      add_mem' := by
        rintro a a' ⟨h1, h2, b, h3, h4, h5⟩ ⟨h1', h2', b', h3', h4', h5'⟩
        refine ⟨add_mem h1 h1', by rw [map_add, h2, h2'], b + b', add_mem h3 h3', by rw [map_add, h4, h4'], ?_⟩
        rw [map_add, add_add_add_comm, h5, h5', add_zero]
      zero_mem' := ⟨zero_mem _, map_zero _, 0, zero_mem _, map_zero _, by simp⟩
      smul_mem' := by
        rintro c a ⟨h1, h2, b, h3, h4, h5⟩
        refine ⟨Submodule.smul_mem _ c h1, by rw [map_smul, h2], c • b, Submodule.smul_mem _ c h3,
          by rw [map_smul, h4], ?_⟩
        rw [map_smul, ← smul_add, h5, smul_zero] }
  have key : a = 0 := by
    by_contra h0
    have hNU : N ≤ (IwahoriLevelForms t KH) := fun u hu => hu.1.1
    have hfd : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le hNU
    have hN : N ≠ ⊥ := fun c => h0 ((Submodule.mem_bot ℂ).1 (c ▸ (⟨ha, ea, b, hb, eb, e⟩ : a ∈ N)))
    obtain ⟨a₁, ha₁, h10, hev⟩ := joint (τD t KH) _ N le_rfl hN (fun x u hu => by
      obtain ⟨h1, h2, b, h3, h4, h5⟩ := hu
      have c1 : ∀ v, SteinbergIdempotent (ρA t) v = v → SteinbergIdempotent (ρA t) (τD t KH x v) = τD t KH x v := fun v hv => by
        have := LinearMap.congr_fun (τ_E t x).eq v
        simp only [Module.End.mul_apply] at this
        rw [← this, hv]
      refine ⟨hτ x u h1, c1 u h2, τD t KH x b, hτ x b h3, c1 b h4, ?_⟩
      have c2 := LinearMap.congr_fun (commute_family_rightTranslation_local t KH x (eta s)⁻¹).eq b
      simp only [Module.End.mul_apply] at c2
      rw [← c2, ← map_add, h5, map_zero]) (fun x x' => (τ_cm t x x').mono hNU)
    have hal : ∀ x, τD t KH x a₁ = lam x • a₁ := fun x => by
      obtain ⟨c, hc⟩ := hev x
      rw [hc, eq_of_gE ha₁.1.2 h10 hc]
    obtain ⟨h1, h2, b₁, h3, h4, h5⟩ := ha₁
    have fa := mem_fixK_of_Es_eq_self (u_I t h1.1) h2
    have fb := mem_fixK_of_Es_eq_self (u_I t h3.1) h4
    have ea₁ : a₁ = -(R b₁) := eq_neg_of_add_eq_zero_left h5
    have hA : ∀ {h : GLw s 2}, h.val.det = 1 → h ∈ stS (ρA t) a₁ := fun hd => HilbertGaloisRepresentation.IsRamificationPair.det_gen (S := stS (ρA t) a₁) (fun k hk => UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 fa k hk) (fun k hk => by
      rw [← HilbertGaloisRepresentation.IsRamificationPair.conj_inv]
      show (ρA t) ((eta s)⁻¹ * k * eta s) a₁ = a₁
      conv_lhs => rw [ea₁]
      rw [map_neg, ea₁, neg_inj]
      have e1 : (ρA t) ((eta s)⁻¹ * k * eta s) (R b₁) = (ρA t) ((eta s)⁻¹) ((ρA t) k b₁) := by
        rw [hR]
        show (ρA t) ((eta s)⁻¹ * k * eta s) ((ρA t) (eta s)⁻¹ b₁) = _
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
        congr 2
        group
      rw [e1, UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 fb k hk]
      rfl) hd
    exact no_sl t hK hK2 hs hG isOpen_Iw₂ hE hl h1.1 h10 hal fun h hh => hA hh
  refine ⟨key, ?_⟩
  rw [key, zero_add] at e
  exact rho_zero (ρ := rt (G2 d)) e

theorem ne_add_rightTranslation_of_steinbergIdempotent_fixed (hK2 : SimilitudeGroupFacts d) (hG : IsGoodPlaceSet t KH (IwahoriGL2 s) Gs α) (hy : y ∈ (IwahoriLevelForms t KH))
    (h1 : ∑ k : IwahoriCosetSpace s, rt _ (t.iA' k.out.1) y = 0) (h2 : ∑ k : IwahoriCosetSpace s, rt _ (t.iA' (k.out.1 * eta s)) y = 0) (h0 : y ≠ 0)
    {a b : G2 d → ℂ} (ha : a ∈ (IwahoriLevelForms t KH)) (hb : b ∈ (IwahoriLevelForms t KH)) (ea : SteinbergIdempotent (ρA t) a = a) (eb : SteinbergIdempotent (ρA t) b = b) :
    y ≠ a + rt _ (t.iA' (eta s)⁻¹) b := by
  intro e
  have := hK2.top
  have hL := productLevel_isOpen_and_isCompact t (KH := KH) hG.1 hG.2.1 (isOpen_Iw₂ (v := s)) isCompact_Iw₂
  have S : UnitarySimilitudeShimura.AdelicSimilitudeGroup.Sys (D2 d) (UnitarySimilitudeShimura.AdelicSimilitudeGroup.OpenCompactSubgroups₂ (G2 d)) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.system_openCompactSubgroups (fun K h h' => (hK2.fin K h h').1.f1)
    (fun K h h' => (hK2.fin K h h').1.f2) ⟨_, hL⟩
  have mm : ∀ {f : G2 d → ℂ}, f ∈ (IwahoriLevelForms t KH) → f ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.sm S := fun hf => ⟨_, hL, hf⟩
  have hRb := stb_UU_rt_eta_inv t b hb
  have fa := mem_fixK_of_Es_eq_self (u_I t ha) ea
  have fb := mem_fixK_of_Es_eq_self (u_I t hb) eb
  have hc : (Fintype.card (IwahoriCosetSpace s) : ℂ) ≠ 0 := by rw [HilbertGaloisRepresentation.IsRamificationPair.card_iwahori_cosets_eq_qw_add_one]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  exact h0 (zero_of S (mm hy) (mm ha) (mm hRb)
    (orth S (fun k : IwahoriCosetSpace s => t.iA' k.out.1) (mm hy) (mm ha) (mm ha) (by simpa using h1)
      (fun k => UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 fa _ (out_K k)) hc)
    (orth S (fun k : IwahoriCosetSpace s => t.iA' (k.out.1 * eta s)) (mm hy) (mm hb) (mm hRb) (by simpa using h2)
      (fun k => by
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_right]
        exact UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 fb _ (out_K k)) hc) e)

theorem nonvanishingSteinberg_holds : NonvanishingSteinberg := by
  intro d s A t KH Gs α y₀ η hK hK2 hs hη hG hE h1 h2
  obtain rfl : η = eta s := Units.ext hη
  have hfd := u_fd t hK2 hG.1 hG.2.1 (isOpen_Iw₂ (v := s)) isCompact_Iw₂
  have cS : ∀ (B : Module.End ℂ (G2 d → ℂ)) (g : IwahoriCosetSpace s → GLw s 2), (∀ a, Commute B (rt _ (t.iA' a))) →
      Commute B (∑ k, rt _ (t.iA' (g k))) := fun B g h => Commute.sum_right _ _ _ fun k _ => h _
  set S₁ : Module.End ℂ (G2 d → ℂ) := ∑ k : IwahoriCosetSpace s, rt _ (t.iA' k.out.1) with hS₁
  set S₂ : Module.End ℂ (G2 d → ℂ) := ∑ k : IwahoriCosetSpace s, rt _ (t.iA' (k.out.1 * eta s)) with hS₂
  have ap₁ : ∀ u, S₁ u = ∑ k : IwahoriCosetSpace s, rt _ (t.iA' k.out.1) u := fun u => by simp [hS₁, LinearMap.sum_apply]
  have ap₂ : ∀ u, S₂ u = ∑ k : IwahoriCosetSpace s, rt _ (t.iA' (k.out.1 * eta s)) u := fun u => by simp [hS₂, LinearMap.sum_apply]
  rw [iwahoriGL2_eq_iwahori_rank_two, finsum_eq_sum_of_fintype] at h1 h2
  let Y := HeckeEigenspaceAt t KH (IwahoriGL2 s) Gs y₀ ⊓ LinearMap.ker S₁ ⊓ LinearMap.ker S₂
  have mY : ∀ u, u ∈ Y ↔ (u ∈ HeckeEigenspaceAt t KH (IwahoriGL2 s) Gs y₀ ∧ S₁ u = 0) ∧ S₂ u = 0 := fun u => by simp [Y]
  have hY : ∀ B : Module.End ℂ (G2 d → ℂ), IsStableUnder₃ (DoubleCosetFunctions (t.K₁' KH (IwahoriGL2 s)) (D2 d)) B → (∀ φ, CommuteOnSubmodule (DoubleCosetFunctions (t.K₁' KH (IwahoriGL2 s)) (D2 d)) (τD t KH (some φ)) B) →
      (∀ a, Commute B (rt _ (t.iA' a))) → IsStableUnder₃ Y B := fun B h3 h4 h5 u hu => by
    obtain ⟨⟨u1, u2⟩, u3⟩ := (mY u).1 hu
    have c₁ : B (S₁ u) = S₁ (B u) := LinearMap.congr_fun (cS B (fun k => k.out.1) h5).eq u
    have c₂ : B (S₂ u) = S₂ (B u) := LinearMap.congr_fun (cS B (fun k => k.out.1 * eta s) h5).eq u
    refine (mY _).2 ⟨⟨stb_Yt t hK2 hG h3 h4 u u1, ?_⟩, ?_⟩
    · rw [← c₁, u2, map_zero]
    · rw [← c₂, u3, map_zero]
  have hy₀ : y₀ ∈ Y := (mY _).2 ⟨⟨self_mem_Yt t hE, by rw [ap₁]; exact h1⟩, by rw [ap₂]; exact h2⟩
  have hYU : Y ≤ DoubleCosetFunctions (t.K₁' KH (IwahoriGL2 s)) (D2 d) := fun u hu => ((mY u).1 hu).1.1.1
  obtain ⟨y, hy, hy0, lam, hl, hc⟩ := common t hYU (fun e => hE.2.1 ((Submodule.mem_bot ℂ).1 (e ▸ hy₀)))
    (fun x => hY _ (stb_AF_tauD t x) (fun φ => τ_cm t _ x) (commute_family_rightTranslation_local t KH x))
    (fun c hc => hY _ (automorphicForms_stable_central hc) (fun φ => CommuteOnSubmodule.of (τ_cen t KH _ hc))
      (fun a => commute_rightTranslation _ _ (Subgroup.mem_center_iff.1 hc _).symm))
  obtain ⟨⟨u1, u2⟩, u3⟩ := (mY y).1 hy
  have Ey := eigAt_of_mem_Yt t hG hE u1 hy0
  refine ⟨y, lam, lam none, ⟨u1.1, hy0, hl, rfl, ?_, gen_y t hG Ey, hc⟩, Ey⟩
  have hfd' : FiniteDimensional ℂ ↥(DoubleCosetFunctions (t.K₁' KH (IwahoriGL2 s)) (D2 d) ⊓ gE (τD t KH) lam) := Submodule.finiteDimensional_of_le inf_le_left
  refine tr_ne (E := SteinbergIdempotent ((rt _).comp t.iA')) (R := rt _ (t.iA' (eta s)⁻¹))
    (HilbertGaloisRepresentation.StableSubspaces.isStableUnder_inf_jointGenEigenspace (stb_UU_Es t) (stb_AF_tauD t) (fun x => CommuteOnSubmodule.of (τ_E t x).symm) lam)
    (HilbertGaloisRepresentation.StableSubspaces.isStableUnder_inf_jointGenEigenspace (stb_UU_rt_eta_inv t) (stb_AF_tauD t) (fun x => CommuteOnSubmodule.of (commute_family_rightTranslation_local t KH x _).symm) lam)
    (fun x _ => hkc_fSt_eq_two_smul_Es_sub _ x) (fun x hx => Es_eq_self_of_mem_fixK (Es_mem_fixK (u_I t hx.1)))
    (inj_core t hK hK2 hs hG Ey hl) (y := y) ⟨u1.1, mem_gE hl⟩ fun a ha b hb ea eb =>
      ne_add_rightTranslation_of_steinbergIdempotent_fixed t hK2 hG u1.1 (by rw [← ap₁]; exact u2) (by rw [← ap₂]; exact u3) hy0 ha.1 hb.1 ea eb

end HilbertGaloisRepresentation.JointEigenvectors
namespace HilbertGaloisRepresentation
theorem nonvanishingSupercuspidal_of_hypotheses : GdT → X2 → NonvanishingSupercuspidal := fun _ => JointEigenvectors.nonvanishingSupercuspidal_of_X2
theorem nonvanishingSteinberg_of_hypothesis : GdT → NonvanishingSteinberg := fun _ => JointEigenvectors.nonvanishingSteinberg_holds
end HilbertGaloisRepresentation
end
end
