import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistIdentityTheorem.LinearCombinations
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistIdentityTheorem.FrequentTwists
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistIdentityTheorem.EmbeddingSeparation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) (N : ℕ)
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)

theorem ident (hS : S.IsUniv) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (ι₀ : O →+* ℂ_[p]) (hi₀ : Function.Injective ι₀) {D : Type} [Fintype D]
    (x : D → E.𝔸 O) (hx : ∀ d, (x d).IsOver) (ω : D → ℂ_[p]) (hω : ∀ d, ∃ n, 0 < n ∧ ω d ^ n = 1)
    (h : ∀ ι : O →+* ℂ_[p], Function.Injective ι → IsPoint ι → (∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) →
      ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → ∑ d, ω d * E.val ι (x d) y.2 = 0) :
    ∑ d, x d ⊗ₜ[Z2 p] ω d = 0 := by
  classical
  have : IsDomain O := Function.Injective.isDomain ι₀ hi₀
  have hO : Function.Injective (algebraMap (Z2 p) O) := by
    have hf : Function.Injective (ι₀.comp (algebraMap (Z2 p) O)) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      by_contra hne
      have hP : (RingHom.ker (ι₀.comp (algebraMap (Z2 p) O))).IsPrime := RingHom.ker_isPrime _
      have hmax := hP.isMaximal (fun e => hne (by
        have hk : z ∈ RingHom.ker (ι₀.comp (algebraMap (Z2 p) O)) := RingHom.mem_ker.2 hz
        rw [e] at hk
        exact (Submodule.mem_bot _).1 hk))
      have hpm : ((p : ℕ) : Z2 p) ∈ RingHom.ker (ι₀.comp (algebraMap (Z2 p) O)) := by
        rw [IsLocalRing.eq_maximalIdeal hmax, maximalIdeal_Z2]; exact Ideal.mem_span_singleton_self _
      rw [RingHom.mem_ker, map_natCast] at hpm
      exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hpm
    exact fun a a' e => hf (by simp only [RingHom.comp_apply, e])
  have sep : ∀ {J : Type} [Fintype J] (b : J → ℂ_[p]), LinearIndependent (Z2 p) b → ∀ c : J → O,
      (∀ ι : O →ₐ[Z2 p] ℂ_[p], Function.Injective ι → ∑ j, b j * ι (c j) = 0) → c = 0 :=
    fun b hb c hc => ArtinAllFieldsProofs.EmbeddingSeparation.sep_emb hO b hb c hc
  set W : Submodule (Z2 p) ℂ_[p] := Submodule.span (Z2 p) (Set.range ω) with hW
  have : Module.Finite (Z2 p) W := Module.Finite.span_of_finite _ (Set.finite_range ω)
  have : Module.IsTorsionFree (Z2 p) W := ⟨fun r hr w w' e => by
    have r0 : (algebraMap (Z2 p) ℂ_[p] r) ≠ 0 := fun h0 => hr.ne_zero
      (((algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective) (h0.trans (map_zero inc).symm))
    refine Subtype.ext (mul_left_cancel₀ r0 ?_)
    have := congrArg Subtype.val e
    rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def] at this
    exact this⟩
  have : Module.Free (Z2 p) W := Module.free_of_finite_type_torsion_free'
  let bW := Module.Free.chooseBasis (Z2 p) W
  let b : Module.Free.ChooseBasisIndex (Z2 p) W → ℂ_[p] := fun j => (bW j : ℂ_[p])
  let r : D → Module.Free.ChooseBasisIndex (Z2 p) W → Z2 p := fun d j => bW.repr ⟨ω d, Submodule.subset_span ⟨d, rfl⟩⟩ j
  have hωr : ∀ d, ω d = ∑ j, r d j • b j := fun d => by
    have := congrArg Subtype.val (bW.sum_repr ⟨ω d, Submodule.subset_span ⟨d, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm.trans (Finset.sum_congr rfl fun j _ => by simp [r, b])
  let yv : Module.Free.ChooseBasisIndex (Z2 p) W → E.𝔸 O := fun j => ∑ d, r d j • x d
  have hT : ∑ d, x d ⊗ₜ[Z2 p] ω d = ∑ j, yv j ⊗ₜ[Z2 p] b j := by
    simp only [hωr, TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul', yv, TensorProduct.sum_tmul]
    exact Finset.sum_comm
  rw [hT]
  suffices hy : ∀ j, yv j = 0 by simp [hy]
  have hb_induced_datum : LinearIndependent (Z2 p) b := bW.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
  have hω1 : ∀ d, ‖ω d‖ = 1 := fun d => by
    obtain ⟨n, hn, e⟩ := hω d
    have := congrArg norm e
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
  have hb_norm : ∀ j, ‖b j‖ ≤ 1 := fun j => by
    refine Submodule.span_induction (p := fun z _ => ‖z‖ ≤ 1) ?_ ?_ ?_ ?_ (bW j).2
    · rintro z ⟨d, rfl⟩; exact (hω1 d).le
    · simp
    · intro u v _ _ hu hv; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
    · intro a u _ hu
      rw [Algebra.smul_def, norm_mul]
      have : ‖algebraMap (Z2 p) ℂ_[p] a‖ ≤ 1 := (CoefficientExtension₂.norm_inc a).trans_le a.2.2
      simpa using mul_le_one₀ this (norm_nonneg _) hu
  have hsmul : ∀ (z : Z2 p) (u : E.𝔸 O), z • u = algebraMap (ArtinSoluble.Iwasawa O G) (E.𝔸 O) (algebraMap O _ (algebraMap (Z2 p) O z)) * u :=
    fun z u => by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Z2 p) (ArtinSoluble.Iwasawa O G) (E.𝔸 O),
        IsScalarTower.algebraMap_apply (Z2 p) O (ArtinSoluble.Iwasawa O G)]
  have hy_over : ∀ j, (yv j).IsOver := fun j => by
    simp only [yv]
    refine Finset.sum_induction _ (fun u : E.𝔸 O => u.IsOver) (fun u v hu hv => hu.add hv) ?_ fun d _ => ?_
    · simpa using Bdry.isOver_algebraMap (I := E.I O) (T := E.T O) 0
    · rw [hsmul]; exact (Bdry.isOver_algebraMap _).mul (hx d)
  have hval : ∀ ι : O →+* ℂ_[p], IsPoint ι → (∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) →
      ∀ᶠ χ in E.near ℂ_[p], ∑ j, b j * E.val ι (yv j) χ = ∑ d, ω d * E.val ι (x d) χ := by
    intro ι hp hz
    have lin : ∀ (c : D → Z2 p) (t : Finset D), (∑ d ∈ t, c d • x d).IsOver ∧ ∀ᶠ χ in E.near ℂ_[p],
        E.val ι (∑ d ∈ t, c d • x d) χ = ∑ d ∈ t, algebraMap (Z2 p) ℂ_[p] (c d) * E.val ι (x d) χ := by
      intro c t
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨by simpa using Bdry.isOver_algebraMap (I := E.I O) (T := E.T O) 0, ?_⟩
        filter_upwards [E.val_algebraMap hp] with χ e
        have e0 := e (algebraMap O (ArtinSoluble.Iwasawa O G) 0)
        rw [ev_algebraMap] at e0
        simpa using e0
      | insert d t hd ih =>
        have o1 : (c d • x d).IsOver := by rw [hsmul]; exact (Bdry.isOver_algebraMap _).mul (hx d)
        refine ⟨by rw [Finset.sum_insert hd]; exact o1.add ih.1, ?_⟩
        filter_upwards [ih.2, E.val_add hp o1 ih.1, E.val_mul hp (Bdry.isOver_algebraMap _) (hx d),
          E.val_algebraMap hp] with χ e1 e2 e3 e4
        rw [Finset.sum_insert hd, Finset.sum_insert hd, e2, e1, hsmul, e3, e4, ev_algebraMap, hz]
        rfl
    filter_upwards [Filter.eventually_all.2 fun j => (lin (fun d => r d j) Finset.univ).2] with χ e
    simp only [yv, e, Finset.mul_sum, hωr, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def]
    ring
  obtain ⟨δ₀, hδ⟩ := ArtinAllFieldsProofs.EmbeddingSeparation.frequently_along_finiteOrder_twist hS F s N (E := E)
  have key : ∀ (n : ℤ) (ψ : LocallyConstant G ℤ) (ι : O →+* ℂ_[p]), Function.Injective ι → IsPoint ι →
      (∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) →
      ∑ j, b j * ι ((E.lc (yv j) n).integral ψ) = 0 := by
    intro n ψ ι hi hp hz
    have hf := hδ (fun χ => ∑ j, b j * E.val ι (yv j) χ = 0) (by
      filter_upwards [h ι hi hp hz, S.of_near (hval ι hp hz)] with y h1 h2 hpos
      exact h2.trans (h1 hpos))
    exact ArtinAllFieldsProofs.EmbeddingSeparation.lin_integral hp (fun j => E.lc (yv j) n) b δ₀
      (fun ξ k => ArtinAllFieldsProofs.EmbeddingSeparation.lin_lc hp E hy_over hb_norm (hf ξ k) n) ψ
  intro j
  refine E.eq_zero_of_lc fun n => ArtinSoluble.Iwasawa.integral_bijective.1 ?_
  ext ψ
  have := sep b hb_induced_datum (fun j => (E.lc (yv j) n).integral ψ) fun ι hi => key n ψ ι.toRingHom hi
    (ArtinSoluble.L.Multivectors.Germ.isPoint_of_finite (q := algebraMap (Z2 p) O) (RingHom.finite_algebraMap.2 inferInstance)
      (by have e : ι.toRingHom.comp (algebraMap (Z2 p) O) = inc := RingHom.ext fun z => ι.commutes z
          rw [e]; exact isPoint_inc)) fun z => ι.commutes z
  simpa using congrFun this j

end ArtinAllFieldsProofs.CentralActionTwist
