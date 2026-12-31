import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.FinitenessStatement
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.FinitenessFromShapiro
open ArtinAllFieldsProofs.P3_11

theorem exists_pow_kill (p : ℕ) [Fact p.Prime] (O M : Type) [CommRing O] [Algebra ℤ_[p] O] [AddCommGroup M]
    [Module O M] [Finite M] : ∃ a : ℕ, ∀ x : M, ((p : O) ^ a) • x = 0 := by
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := M)).ne' p (Fact.out (p := p.Prime)).ne_one
  refine ⟨a, fun x => ?_⟩
  have hu : IsUnit (m : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hm ?_)
    exact PadicInt.norm_natCast_lt_one_iff.1 h
  have hu' : IsUnit (m : O) := by simpa using hu.map (algebraMap ℤ_[p] O)
  have h0 : ((m : O) * (p : O) ^ a) • x = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, mul_comm, ← he, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero']
  rw [mul_smul] at h0
  exact hu'.smul_eq_zero.1 h0

theorem homology_kill {O Γ : Type} [CommRing O] [Group Γ] (A : Rep O Γ) (c : O) (h : ∀ a : A, c • a = 0) (k : ℕ)
    (x : groupHomology A k) : c • x = 0 := by
  induction x using groupHomology_induction_on with
  | h z =>
    have hz : c • z = 0 := by
      apply (ModuleCat.mono_iff_injective (groupHomology.iCycles A k)).1 inferInstance
      rw [map_smul, map_zero]
      exact Finsupp.ext fun i => h _
    rw [← map_smul, hz, map_zero]

theorem finite_of_kill {O H : Type} [CommRing O] [IsNoetherianRing O] [AddCommGroup H] [Module O H] [Module.Finite O H]
    (q : O) (hq : Finite (O ⧸ Ideal.span {q})) (a : ℕ) (h : ∀ x : H, q ^ a • x = 0) : Finite H := by
  have : Finite (O ⧸ Ideal.span {q} ^ a) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) a
  have ht : Module.IsTorsionBySet O H (Ideal.span {q} ^ a : Ideal O) := by
    rintro x ⟨r, hr⟩
    rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hr
    obtain ⟨s, rfl⟩ := hr
    simp [mul_smul, h]
  letI := ht.module
  haveI : Module.Finite (O ⧸ Ideal.span {q} ^ a) H := Module.Finite.of_restrictScalars_finite O _ H
  exact Module.finite_of_finite (O ⧸ Ideal.span {q} ^ a)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M]
  {N J Jm J0 : Subgroup G} {t : G} (σ : Representation O J V) (ell : V →ₗ[O] O)

theorem finite_terms (H : SchwartzLifting.IwahoriGroupHypotheses N J Jm J0 t) (l : ℕ) (g : G) {F : G → V ⊗[O] M} (hF : HasCompactSupport F) :
    (Function.support fun c : N ⧸ J.subgroupOf N =>
      SchwartzLifting.ellTensorId ell (F (g * t ^ l * ((Quotient.out c : N) : G)))).Finite := by
  let K : Set N := Subtype.val ⁻¹' ((fun y => g * t ^ l * y) ⁻¹' tsupport F)
  have hK : IsCompact K := H.closedN.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((Homeomorph.mulLeft (g * t ^ l)).isCompact_preimage.2 hF)
  haveI : DiscreteTopology (N ⧸ J.subgroupOf N) := QuotientGroup.discreteTopology (H.openJ.preimage continuous_subtype_val)
  refine ((hK.image continuous_quotient_mk').finite_of_discrete).subset fun c hc => ?_
  exact ⟨Quotient.out c, subset_tsupport _ fun h => hc (by simp [h]), Quotient.out_eq c⟩

variable (lam : J0 →* Oˣ)

def eLin (H : SchwartzLifting.IwahoriGroupHypotheses N J Jm J0 t) (l : ℕ) (he : ∀ F ∈ SchwartzLifting.A M J σ, SchwartzLifting.e N J t l ell F ∈ SchwartzModule.sub M N J0 lam) :
    SchwartzLifting.A M J σ →ₗ[O] SchwartzModule.sub M N J0 lam where
  toFun F := ⟨SchwartzLifting.e N J t l ell F.1, he F.1 F.2⟩
  map_add' F F' := Subtype.ext (funext fun g => by
    show SchwartzLifting.e N J t l ell (F.1 + F'.1) g = SchwartzLifting.e N J t l ell F.1 g + SchwartzLifting.e N J t l ell F'.1 g
    simp only [SchwartzLifting.e, Pi.add_apply, map_add]
    exact finsum_add_distrib (finite_terms ell H l g F.2.1) (finite_terms ell H l g F'.2.1))
  map_smul' c F := Subtype.ext (funext fun g => by
    show SchwartzLifting.e N J t l ell (c • F.1) g = c • SchwartzLifting.e N J t l ell F.1 g
    simp only [SchwartzLifting.e, Pi.smul_apply, map_smul]
    exact (smul_finsum' c (finite_terms ell H l g F.2.1)).symm)

variable {Γ : Type} [Group Γ] (ι : Γ →* G)

def eHom (H : SchwartzLifting.IwahoriGroupHypotheses N J Jm J0 t) (l : ℕ) (he : ∀ F ∈ SchwartzLifting.A M J σ, SchwartzLifting.e N J t l ell F ∈ SchwartzModule.sub M N J0 lam) :
    Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzModule.rho M N J0 lam ι) :=
  Rep.ofHom ((eLin σ ell lam H l he).intertwiningMap_of_isIntertwiningMap _ _ fun γ F => Subtype.ext (funext fun g => by
    show SchwartzLifting.e N J t l ell (fun x => F.1 ((ι γ)⁻¹ * x)) g = SchwartzLifting.e N J t l ell F.1 ((ι γ)⁻¹ * g)
    simp only [SchwartzLifting.e, mul_assoc]))

end ArtinAllFieldsLemmas.FinitenessFromShapiro

namespace ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsLemmas.FinitenessFromShapiro

theorem prop2aAbsJoin_holds : ArtinAllFieldsProofs.P3_11.Prop2aAbsJoin := by
  unfold ArtinAllFieldsProofs.P3_11.Prop2aAbsJoin
  intro hL hS
  intro G _ _ _ _ p _ O V M _ _ _ _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell H hO _ Γ _ ι hF hW k
  obtain ⟨a, ha⟩ := exists_pow_kill p O M
  haveI : Module.Finite O M := Module.Finite.of_finite
  haveI : Module.Finite O (groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) k) :=
    hS (M := M) p N J Jm J0 t σ hJm hJ0 lam v ell H ι hF hW k
  obtain ⟨he, hx⟩ := hL (M := M) p N J Jm J0 t σ hJm hJ0 lam v ell H ι k
  have hA : ∀ F : Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι), ((p : O) ^ a) • F = 0 := by
    intro F
    refine Subtype.ext (funext fun g => ?_)
    show ((p : O) ^ a) • F.1 g = 0
    induction F.1 g using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | tmul x y => rw [← TensorProduct.tmul_smul, ha, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  haveI : Finite (groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) k) :=
    finite_of_kill (p : O) hO a (homology_kill _ _ hA k)
  haveI := Fintype.ofFinite (groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) k)
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨S, hS'⟩ := Infinite.exists_subset_card_eq (groupHomology (Rep.of (SchwartzModule.rho M N J0 lam ι)) k)
    (Fintype.card (groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) k) + 1)
  obtain ⟨l, hl⟩ := ((eventually_all_finset S).2 fun x _ => hx x).exists
  choose y hy using fun x : S => hl x x.2 (eHom σ ell lam ι H.toIwahoriGroupHypotheses l (he l)) fun F g => rfl
  have hy' : Function.Injective y := fun x x' e => Subtype.ext (by rw [← hy x, ← hy x', e])
  have := Fintype.card_le_of_injective y hy'
  simp only [Fintype.card_coe, hS'] at this
  omega

end ArtinAllFieldsProofs.P3_11
