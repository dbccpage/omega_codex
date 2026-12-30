import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.DensityAndComplements
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.RestrictedProductLemma
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.AdelicData
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.QuadraticExtension
section
open Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.Fl
open SymplecticTransfer LocalHarmonicAnalysis
section lin
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
theorem tensor_eq_zero_of_forall_lTensor_functional {t : A ⊗[ℂ] B} (h : ∀ ξ : B →ₗ[ℂ] ℂ, TensorProduct.rid ℂ A (ξ.lTensor A t) = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ B
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, h]; simp
theorem tensor_eq_zero_of_forall_rTensor_functional {t : A ⊗[ℂ] B} (h : ∀ ξ : A →ₗ[ℂ] ℂ, TensorProduct.lid ℂ B (ξ.rTensor B t) = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ A
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, h]; simp
end lin
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G1] [TopologicalSpace G1]
  [IsTopologicalGroup G1] [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H}
  {U U' Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup Y] [Module ℂ Y]
  {τ : Representation ℂ H Y} {υ : Representation ℂ G1 U} {υ' : Representation ℂ G1 U'}
theorem commute_factor_actions (f : Gen2 j1 j2) (a b) (x : Y) : τ (j1 a) (τ (j2 b) x) = τ (j2 b) (τ (j1 a) x) := by
  rw [← LB.pi_mul, f.comm, LB.pi_mul]
theorem eq_bot_or_top_of_stable_both_factors (f : Gen2 j1 j2) (hi : Irred τ) (W : Submodule ℂ Y) (h1 : ∀ a, ∀ x ∈ W, τ (j1 a) x ∈ W)
    (h2 : ∀ a, ∀ x ∈ W, τ (j2 a) x ∈ W) : W = ⊥ ∨ W = ⊤ := hi.2 W fun h x hx => by
  obtain ⟨a, b, rfl⟩ := f.surj h
  rw [LB.pi_mul]; exact h1 _ _ (h2 _ _ hx)
theorem fix_sub (f : Gen2 j1 j2) (hs : Smooth τ) (hi : Irred τ) {J : Subgroup G1} (k : IsCompact (J : Set G1)) {y} (y0 : y ≠ 0)
    (hy : y ∈ LB.fx (τ.comp j1) J) {W : Submodule ℂ Y} (hW : ∀ a, ∀ x ∈ W, τ (j1 a) x ∈ W) (W0 : W ≠ ⊥) :
    W ⊓ LB.fx (τ.comp j1) J ≠ ⊥ := by
  intro e
  have s1 := smooth_comp_continuous_hom hs f.c1
  let N : Submodule ℂ Y := ⨅ g, (LB.cv (τ.comp j1) J).comap (τ (j1 g))
  have m : ∀ x : Y, x ∈ N ↔ ∀ g, τ (j1 g) x ∈ (LB.cv (τ.comp j1) J : Submodule ℂ Y) := fun x => by simp [N]
  have c2 : ∀ b, ∀ x ∈ (LB.cv (τ.comp j1) J : Submodule ℂ Y), τ (j2 b) x ∈ (LB.cv (τ.comp j1) J : Submodule ℂ Y) := fun b =>
    LB.coinvariantsKer_le₂ (S := (LB.cv (τ.comp j1) J).comap (τ (j2 b))) fun a ha ξ => by
      show τ (j2 b) (τ (j1 a) ξ - ξ) ∈ LB.cv (τ.comp j1) J
      rw [map_sub, ← commute_factor_actions f]; exact LB.action_sub_mem_coinvariantsKer (π := τ.comp j1) ha _
  rcases eq_bot_or_top_of_stable_both_factors f hi N (fun a x hx => (m _).2 fun g => by rw [← LB.pi_mul, ← map_mul]; exact (m x).1 hx _)
    (fun b x hx => (m _).2 fun g => by rw [commute_factor_actions f]; exact c2 _ _ ((m x).1 hx g)) with z | z
  · refine W0 (eq_bot_iff.2 fun w hw => z.le ((m w).2 fun g => ?_))
    obtain ⟨e', he, h'⟩ := exists_fixed_average_mem_invariant s1 k (W := W) hW (hW g w hw)
    rw [e, Submodule.mem_bot] at he
    subst he
    rw [← Submodule.Quotient.mk_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
    refine (h' (φ ∘ₗ (LB.cv (τ.comp j1) J).mkQ) fun a ha x => ?_).symm.trans (map_zero _)
    exact congrArg φ ((Submodule.Quotient.eq _).2 (LB.action_sub_mem_coinvariantsKer ha x))
  · have := (m y).1 (z ▸ Submodule.mem_top) 1
    rw [map_one, map_one] at this
    exact y0 (LB.eq_zero_of_fixed_of_mem_coinvariantsKer s1 k hy this)
theorem loc_ex (f : IsLocalProductBoth j1 j2) (ha : Admis τ) (hi : Irred τ) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (υ : Representation ℂ G1 U), Irred υ ∧ AlgebraicIntertwiners υ τ j1 ≠ ⊥ := by
  classical
  have := hi.1
  obtain ⟨y, y0⟩ := exists_ne (0 : Y)
  obtain ⟨J1, o1, k1, h1⟩ := f.lg1.fix (smooth_comp_continuous_hom ha.1 f.c1) y
  obtain ⟨J2, o2, -, h2⟩ := f.lg2.fix (smooth_comp_continuous_hom ha.1 f.c2) y
  have fd := fdL f ha o1 o2
  set L := LB.fx (τ.comp j1) J1
  set Z := LB.fx (τ.comp j2) J2
  have ex : ∃ k, ∃ V ≤ Z, (∀ g, ∀ x ∈ V, τ (j1 g) x ∈ V) ∧ V ⊓ L ≠ ⊥ ∧ Module.finrank ℂ (V ⊓ L : Submodule ℂ Y) = k :=
    ⟨_, Z, le_rfl, fun g x hx k hk => by
      show τ (j2 k) _ = _
      rw [← LB.pi_mul, ← f.comm, LB.pi_mul]; exact congrArg _ (hx k hk),
      (Submodule.ne_bot_iff _).2 ⟨y, ⟨h2, h1⟩, y0⟩, rfl⟩
  obtain ⟨V, VZ, hV, V0, Vk⟩ := Nat.find_spec ex
  have fd' : ∀ V' ≤ V, FiniteDimensional ℂ (V' ⊓ L : Submodule ℂ Y) := fun V' le =>
    Submodule.finiteDimensional_of_le (S₂ := L ⊓ Z) fun x hx => ⟨hx.2, VZ (le hx.1)⟩
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 V0
  let C := Submodule.span ℂ (Set.range fun g => τ (j1 g) v)
  have Cle : ∀ W : Submodule ℂ Y, (∀ g, ∀ x ∈ W, τ (j1 g) x ∈ W) → v ∈ W → C ≤ W := fun W hW h =>
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hW g v h)
  have vC : v ∈ C := Submodule.subset_span ⟨1, by simp⟩
  have hC : ∀ g, ∀ x ∈ C, τ (j1 g) x ∈ C := fun g => Submodule.span_le (p := C.comap (τ (j1 g))).2 (by
    rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨g * k, by simp⟩)
  let ρ : Representation ℂ G1 C :=
    { toFun := fun k => (τ (j1 k)).restrict (hC _)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  refine ⟨C, inferInstance, inferInstance, ρ, ⟨⟨⟨v, vC⟩, 0, fun e => v0 (congrArg Subtype.val e)⟩, fun W hW => ?_⟩,
    (Submodule.ne_bot_iff _).2 ⟨C.subtype, fun _ _ => rfl, fun e => v0 (DFunLike.congr_fun e (⟨v, vC⟩ : C) :)⟩⟩
  have hW' : ∀ g, ∀ x ∈ W.map C.subtype, τ (j1 g) x ∈ W.map C.subtype := by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW g x hx, rfl⟩
  have le : W.map C.subtype ≤ V := (C.map_subtype_le W).trans (Cle V hV hv.1)
  by_cases z : W.map C.subtype = ⊥
  · exact .inl (eq_bot_iff.2 fun x hx => Subtype.ext ((Submodule.eq_bot_iff _).1 z _ ⟨x, hx, rfl⟩))
  · have := fd' V le_rfl
    have e : W.map C.subtype ⊓ L = V ⊓ L := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le)
      (Vk ▸ Nat.find_min' ex ⟨_, le.trans VZ, hW', fix_sub f.toGen2 ha.1 hi k1 y0 h1 hW' z, rfl⟩)
    refine .inr (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨y, hy, e⟩ := Cle _ hW' (e.ge hv).1 x.2
    exact (Subtype.ext e : y = x) ▸ hy
theorem adm_of (f : IsLocalProductBoth j1 j2) (ha : Admis τ) (iu : Irred υ) (h0 : AlgebraicIntertwiners υ τ j1 ≠ ⊥) : Admis υ := by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h0
  have Ti := inj_of iu.2 T0 (ρ := fun g => τ (j1 g)) hT
  refine ⟨fun u => ?_, fun J o => ?_⟩
  · convert smooth_comp_continuous_hom ha.1 f.c1 (T u) using 2 with g
    ext g; exact ⟨fun e => (hT g u).symm.trans (congrArg T e), fun e => Ti ((hT g u).trans e)⟩
  have := iu.1
  obtain ⟨u, u0⟩ := exists_ne (0 : U)
  obtain ⟨J2, o2, -, h2⟩ := f.lg2.fix (smooth_comp_continuous_hom ha.1 f.c2) (T u)
  have fd := fdL f ha o o2
  have : (LB.fx (τ.comp j2) J2).comap T = ⊤ := (iu.2 ((LB.fx (τ.comp j2) J2).comap T) fun g x hx => show T _ ∈ LB.fx _ _ from fun b hb => by
    show τ (j2 b) (T _) = T _
    rw [hT, ← commute_factor_actions f.toGen2]; exact congrArg _ (hx b hb)).resolve_left fun e => u0 ((Submodule.eq_bot_iff _).1 e u h2)
  refine ⟨(LB.fx (τ.comp j1) J ⊓ LB.fx (τ.comp j2) J2).comap T, FiniteDimensional.of_injective (T.restrict (q := LB.fx (τ.comp j1) J ⊓ LB.fx (τ.comp j2) J2) fun _ h => h)
    fun a b e => Subtype.ext (Ti (congrArg Subtype.val e)), fun x hx => ⟨fun k hk => ?_, this.ge trivial⟩⟩
  exact (hT k x).symm.trans (congrArg T (hx k hk))
variable (υ τ j1) in
def evT : U ⊗[ℂ] AlgebraicIntertwiners υ τ j1 →ₗ[ℂ] Y := TensorProduct.lift (AlgebraicIntertwiners υ τ j1).subtype.flip
theorem tensorHomEval_tmul (u) (m : AlgebraicIntertwiners υ τ j1) : evT j1 τ υ (u ⊗ₜ m) = m.1 u := rfl
theorem tensorHomEval_surjective (f : Gen2 j1 j2) (hi : Irred τ) (iu : Irred υ) (h0 : AlgebraicIntertwiners υ τ j1 ≠ ⊥) :
    Function.Surjective (evT j1 τ υ) := by
  refine LinearMap.range_eq_top.1 ((eq_bot_or_top_of_stable_both_factors f hi _ ?_ ?_).resolve_left fun e => h0 (eq_bot_iff.2 fun T hT => ?_))
  · rintro a _ ⟨t, rfl⟩
    refine ⟨(υ a).rTensor _ t, ?_⟩
    induction t with
    | zero => simp
    | tmul u m => exact m.2 a u
    | add x y p q => simp only [map_add, p, q]
  · rintro a _ ⟨t, rfl⟩
    refine ⟨(AlgebraicMultiplicityRepresentation f υ τ a).lTensor _ t, ?_⟩
    induction t with
    | zero => simp
    | tmul u m => rfl
    | add x y p q => simp only [map_add, p, q]
  · exact LinearMap.ext fun u => (Submodule.eq_bot_iff _).1 e _ ⟨u ⊗ₜ ⟨T, hT⟩, rfl⟩
theorem tensorHomEval_injective (au : Admis υ) (iu : Irred υ) : Function.Injective (evT j1 τ υ) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun t ht => tensor_eq_zero_of_forall_rTensor_functional fun μ => ?_
  have := iu.1
  obtain ⟨e, e0⟩ := exists_ne (0 : U)
  have k1 : ∀ r ∈ Submodule.span ℂ (Set.range υ), evT j1 τ υ (r.rTensor _ t) = 0 := fun r hr => by
    induction hr using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g, rfl⟩ := h
      have : ∀ t, evT j1 τ υ ((υ g).rTensor _ t) = τ (j1 g) (evT j1 τ υ t) := fun t => by
        induction t with
        | zero => simp
        | tmul u m => exact m.2 g u
        | add x y p q => simp only [map_add, p, q]
      rw [this, ht, map_zero]
    | zero => simp
    | add a b _ _ p q => simp [LinearMap.rTensor_add, p, q]
    | smul c a _ p => simp [LinearMap.rTensor_smul, p]
  have k2 : ∀ t : U ⊗[ℂ] AlgebraicIntertwiners υ τ j1, ∃ S : Finset U, ∀ a b : Module.End ℂ U, (∀ x ∈ S, a x = b x) →
      a.rTensor _ t = b.rTensor _ t := fun t => by
    induction t with
    | zero => exact ⟨∅, by simp⟩
    | tmul u m => exact ⟨{u}, fun a b h => by simp [h u (by simp)]⟩
    | add x y p q =>
      obtain ⟨S, p⟩ := p
      obtain ⟨S', q⟩ := q
      exact ⟨S ∪ S', fun a b h => by
        rw [map_add, map_add, p a b fun x hx => h x (by simp [hx]), q a b fun x hx => h x (by simp [hx])]⟩
  obtain ⟨S, hS⟩ := k2 t
  obtain ⟨r, hr, h⟩ := GenericIrreducibility.dens υ iu.1 iu.2 (schur_adm au iu) (μ.smulRight e) S
  have k3 : ∀ t, evT j1 τ υ ((μ.smulRight e).rTensor _ t) = (TensorProduct.lid ℂ _ (μ.rTensor _ t)).1 e := fun t => by
    induction t with
    | zero => simp
    | tmul u m => simp [tensorHomEval_tmul]
    | add x y p q => simp only [map_add, p, q]; rfl
  exact Subtype.ext (algebraicIntertwiner_eq_zero_of_apply_eq_zero iu (Subtype.property _) e0 (by rw [← k3, hS _ _ h, k1 r hr]))
structure Act (τ : Representation ℂ H Y) (j1 : G1 →* H) (υ : Representation ℂ G1 U)
    (α : Module.End ℂ U →ₐ[ℂ] Module.End ℂ Y) : Prop where
  ap : ∀ a, ∀ m ∈ AlgebraicIntertwiners υ τ j1, ∀ u, α a (m u) = m (a u)
  span : Submodule.span ℂ {x | ∃ j : U →ₗ[ℂ] Y, (∀ g y, j (υ g y) = τ (j1 g) (j y)) ∧ ∃ y, x = j y} = ⊤
  uniq : ∀ (U' : Type) [AddCommGroup U'] [Module ℂ U'] (υ' : Representation ℂ G1 U'), Irred υ' → AlgebraicIntertwiners υ' τ j1 ≠ ⊥ → AreIsomorphicRepresentations υ' υ
theorem ex_act (f : IsLocalProductBoth j1 j2) (ha : Admis τ) (hi : Irred τ) (iu : Irred υ) (h0 : AlgebraicIntertwiners υ τ j1 ≠ ⊥) : ∃ α, Act τ j1 υ α := by
  let e := LinearEquiv.ofBijective _ ⟨tensorHomEval_injective (τ := τ) (j1 := j1) (adm_of f ha iu h0) iu, tensorHomEval_surjective f.toGen2 hi iu h0⟩
  have es : ∀ u (m : AlgebraicIntertwiners υ τ j1), e.symm (m.1 u) = u ⊗ₜ m := fun u m => e.symm_apply_eq.2 rfl
  refine ⟨(e.conjAlgEquiv ℂ).toAlgHom.comp (Module.End.rTensorAlgHom ℂ U _), fun a m hm u => ?_, eq_top_iff.2 fun x _ => ?_,
    fun U' _ _ υ' i' h' => ?_⟩
  · show e (a.rTensor _ (e.symm ((⟨m, hm⟩ : AlgebraicIntertwiners υ τ j1).1 u))) = _
    rw [es]; rfl
  · obtain ⟨t, rfl⟩ := e.surjective x
    induction t with
    | zero => simp
    | tmul u m => exact Submodule.subset_span ⟨m.1, m.2, u, rfl⟩
    | add x y p q => rw [map_add]; exact add_mem (p trivial) (q trivial)
  · obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h'
    let q := fun ξ : AlgebraicIntertwiners υ τ j1 →ₗ[ℂ] ℂ => (TensorProduct.rid ℂ U).toLinearMap ∘ₗ ξ.lTensor U ∘ₗ e.symm.toLinearMap
    have hq : ∀ ξ g x, q ξ (τ (j1 g) x) = υ g (q ξ x) := fun ξ g x => by
      obtain ⟨t, rfl⟩ := e.surjective x
      induction t with
      | zero => simp
      | tmul u m =>
        show q ξ (τ (j1 g) (m.1 u)) = υ g (q ξ (m.1 u))
        rw [← m.2]; simp [q, es]
      | add x y p q => simp only [map_add, p, q]
    obtain ⟨ξ, h⟩ : ∃ ξ, q ξ ∘ₗ T ≠ 0 := by
      by_contra! z
      exact T0 (LinearMap.ext fun u => e.symm.injective ((tensor_eq_zero_of_forall_lTensor_functional fun ξ => LinearMap.congr_fun (z ξ) u).trans (map_zero _).symm))
    exact iso_of_irreducible_of_ne_zero₂ i' iu h fun g x => by rw [LinearMap.comp_apply, hT, hq]; rfl
end QuaternionJacquetLanglands.Fl
end
end
section
open Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.Fl
open SymplecticTransfer LocalHarmonicAnalysis
def LF {U Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    (α : Module.End ℂ U →ₐ[ℂ] Module.End ℂ Y) : Prop :=
  ∀ (W : Submodule ℂ Y) x, (∀ (μ : U →ₗ[ℂ] ℂ) u, α (μ.smulRight u) x ∈ W) → x ∈ W
section act
variable {H G1 : Type} [Group H] [Group G1] {j1 : G1 →* H}
  {U Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
  {τ : Representation ℂ H Y} {υ : Representation ℂ G1 U} {α : Module.End ℂ U →ₐ[ℂ] Module.End ℂ Y} (h : Act τ j1 υ α)
include h
theorem Act.ind {P : Y → Prop} (h1 : ∀ m ∈ AlgebraicIntertwiners υ τ j1, ∀ u, P (m u)) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (x : Y) : P x := by
  have k : ∀ x ∈ Submodule.span ℂ {x | ∃ j : U →ₗ[ℂ] Y, (∀ g y, j (υ g y) = τ (j1 g) (j y)) ∧ ∃ y, x = j y},
      ∀ c : ℂ, P (c • x) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem _ k => obtain ⟨m, hm, u, rfl⟩ := k; exact fun c => map_smul m c u ▸ h1 m hm _
    | zero => simpa using h0
    | add a b _ _ p q => exact fun c => smul_add c a b ▸ ha _ _ (p c) (q c)
    | smul c a _ p => exact fun d => smul_smul d c a ▸ p _
  simpa using k x (h.span ▸ Submodule.mem_top) 1
theorem Act.grp (g x) : α (υ g) x = τ (j1 g) x := by
  induction x using h.ind with
  | h1 m hm u => rw [h.ap _ _ hm, hm]
  | h0 => simp
  | ha x y p q => simp only [map_add, p, q]
theorem Act.comm (B : Module.End ℂ Y) (hB : ∀ g x, B (τ (j1 g) x) = τ (j1 g) (B x)) (a x) : α a (B x) = B (α a x) := by
  induction x using h.ind with
  | h1 m hm u => rw [h.ap _ _ hm]; exact h.ap a (B ∘ₗ m) (fun g u => (congrArg B (hm g u)).trans (hB _ _)) u
  | h0 => simp
  | ha x y p q => simp only [map_add, p, q]
theorem Act.lf : LF α := fun W x hx => by
  classical
  let b := Module.Basis.ofVectorSpace ℂ U
  have : ∀ x, ∀ᶠ s : Finset _ in atTop, α (∑ i ∈ s, (b.coord i).smulRight (b i)) x = x := fun x => by
    induction x using h.ind with
    | h1 m hm u =>
      refine (eventually_ge_atTop (b.repr u).support).mono fun s hs => ?_
      rw [h.ap _ _ hm]
      conv_rhs => rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ hs _ (by simp)]
      simp
    | h0 => simp
    | ha x y p q => exact (p.and q).mono fun s e => by rw [map_add, e.1, e.2]
  obtain ⟨s, hs⟩ := (this x).exists
  rw [← hs, map_sum, LinearMap.sum_apply]
  exact W.sum_mem fun i _ => hx _ _
variable [TopologicalSpace G1] [IsTopologicalGroup G1] {K : Subgroup G1}
theorem Act.action_mem_of_forall_mem_comp_inl {a : Module.End ℂ U} (ha : ∀ u, a u ∈ LB.cv υ K) (x) : α a x ∈ LB.cv (τ.comp j1) K := by
  induction x using h.ind with
  | h1 m hm u =>
    rw [h.ap _ _ hm]
    refine LB.coinvariantsKer_le₂ (S := (LB.cv (τ.comp j1) K).comap m) (fun k hk ξ => ?_) (ha u)
    show m _ ∈ LB.cv (τ.comp j1) K
    rw [map_sub, hm]; exact LB.action_sub_mem_coinvariantsKer (π := τ.comp j1) hk _
  | h0 => simp
  | ha x y p q => rw [map_add]; exact add_mem p q
theorem Act.sph (su : Smooth υ) (st : Smooth (τ.comp j1 : Representation ℂ G1 Y)) (k : IsCompact (K : Set G1))
    {x} (x0 : x ≠ 0) (hx : x ∈ LB.fx (τ.comp j1) K) : ∃ u, u ≠ 0 ∧ ∀ k ∈ K, υ k u = u := by
  by_contra! z
  refine x0 (LB.eq_zero_of_fixed_of_mem_coinvariantsKer st k hx ?_)
  simpa using h.action_mem_of_forall_mem_comp_inl (a := 1) (K := K) (fun u => by
    obtain ⟨e, he, h'⟩ := LB.mean su k u fun j hj => ⟨j, hj, rfl⟩
    have : e = 0 := by_contra fun c => let ⟨k, a, b⟩ := z e c; b (he k a)
    simpa [this] using h') x
theorem Act.fix (st : Smooth (τ.comp j1 : Representation ℂ G1 Y)) (k : IsCompact (K : Set G1)) {p : Module.End ℂ U}
    (h1 : ∀ u, p u ∈ LB.fx υ K) (h2 : ∀ u, p u - u ∈ LB.cv υ K) (x) : α p x = x ↔ x ∈ LB.fx (τ.comp j1) K := by
  have : α p x ∈ LB.fx (τ.comp j1) K := fun k hk => by
    show τ (j1 k) _ = _
    rw [← h.grp, ← Module.End.mul_apply, ← map_mul, show υ k * p = p from LinearMap.ext fun u => h1 u k hk]
  refine ⟨fun e => e ▸ this, fun hx => sub_eq_zero.1 (LB.eq_zero_of_fixed_of_mem_coinvariantsKer st k (sub_mem this hx) ?_)⟩
  simpa using h.action_mem_of_forall_mem_comp_inl (a := p - 1) h2 x
omit h in
theorem ex_p (su : Smooth υ) (k : IsCompact (K : Set G1)) {e : U} (e0 : e ≠ 0) (he : e ∈ LB.fx υ K)
    (l : ∀ y ∈ LB.fx υ K, ∃ a : ℂ, y = a • e) : ∃ lam : U →ₗ[ℂ] ℂ, lam e = 1 ∧ ∀ u, lam u • e - u ∈ LB.cv υ K := by
  obtain ⟨P, p1, p2⟩ := LB.exists_proj su k
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ e0
  refine ⟨φ ∘ₗ (LB.fx υ K).subtype ∘ₗ P, by simpa [p1 ⟨e, he⟩] using hφ, fun u => ?_⟩
  obtain ⟨y, hy, h'⟩ := LB.mean su k u fun j hj => ⟨j, hj, rfl⟩
  have := p2 _ h'
  rw [map_sub, sub_eq_zero, p1 ⟨y, hy⟩] at this
  obtain ⟨a, rfl⟩ := l y hy
  simpa [← this, hφ] using h'
end act
section fam
variable {I : Type} [DecidableEq I] {U : I → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)] {Y : Type}
  [AddCommGroup Y] [Module ℂ Y] {α : ∀ v, Module.End ℂ (U v) →ₐ[ℂ] Module.End ℂ Y} {e : ∀ v, U v} {lam : ∀ v, U v →ₗ[ℂ] ℂ}
variable (α e lam) in
structure Fam : Prop where
  cm : ∀ v w, v ≠ w → ∀ a b, Commute (α v a) (α w b)
  lf : ∀ v, LF (α v)
  one : ∀ v, lam v (e v) = 1
variable (α e lam) in
def IsFixedByRankOneIdempotent (v : I) (x : Y) : Prop := α v ((lam v).smulRight (e v)) x = x
theorem rk_mul {U Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    (α : Module.End ℂ U →ₐ[ℂ] Module.End ℂ Y) (μ ν : U →ₗ[ℂ] ℂ) (u w : U) (x) :
    α (μ.smulRight u) (α (ν.smulRight w) x) = μ w • α (ν.smulRight u) x := by
  rw [← Module.End.mul_apply, ← map_mul, ← LinearMap.smul_apply, ← map_smul]
  congr 2; ext y; simp [smul_smul, mul_comm]
variable (F : Fam α e lam)
include F
theorem Fam.sw {v w} (h : v ≠ w) (a b x) : α v a (α w b x) = α w b (α v a x) := LinearMap.congr_fun (F.cm v w h a b).eq x
theorem Fam.fx1 (v) (μ : U v →ₗ[ℂ] ℂ) (x) : IsFixedByRankOneIdempotent α e lam v (α v (μ.smulRight (e v)) x) := by rw [IsFixedByRankOneIdempotent, rk_mul, F.one, one_smul]
theorem Fam.fx2 {v w} (h : v ≠ w) (a) {x} (hx : IsFixedByRankOneIdempotent α e lam v x) : IsFixedByRankOneIdempotent α e lam v (α w a x) := by rw [IsFixedByRankOneIdempotent, F.sw h, hx]
theorem Fam.red (W : Submodule ℂ Y) (S : Finset I) (hW : ∀ v ∈ S, ∀ a, ∀ x ∈ W, α v a x ∈ W)
    (h : ∀ x, (∀ v, IsFixedByRankOneIdempotent α e lam v x) → x ∈ W) : ∀ s ⊆ S, ∀ x, (∀ v ∉ s, IsFixedByRankOneIdempotent α e lam v x) → x ∈ W := fun s => by
  induction s using Finset.induction_on with
  | empty => exact fun _ x hx => h x fun v => hx v (by simp)
  | insert w s hw ih =>
    refine fun le x hx => F.lf w W x fun μ u => ?_
    have := hW w (le (by simp)) ((lam w).smulRight u) _ (ih (fun _ a => le (by simp [a])) (α w (μ.smulRight (e w)) x) fun v hv => by
      by_cases c : v = w
      · subst c; exact F.fx1 _ _ _
      · exact F.fx2 c _ (hx v (by simp [c, hv])))
    rwa [rk_mul, F.one, one_smul] at this
theorem Fam.ex (S : Finset I) {y : Y} (y0 : y ≠ 0) (hy : ∀ v ∉ S, IsFixedByRankOneIdempotent α e lam v y) : ∃ x, x ≠ 0 ∧ ∀ v, IsFixedByRankOneIdempotent α e lam v x := by
  by_contra! z
  refine y0 (F.red ⊥ S (fun v _ a x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]) (fun x hx => ?_) S le_rfl y hy)
  by_contra c
  obtain ⟨v, hv⟩ := z x c
  exact hv (hx v)
def Fam.pr (a : ∀ v, Module.End ℂ (U v)) (s : Finset I) : Module.End ℂ Y :=
  s.noncommProd (fun v => α v (a v)) fun v _ w _ h => F.cm v w h _ _
theorem Fam.commutingProd_empty (a) : F.pr a ∅ = 1 := Finset.noncommProd_empty _ _
theorem Fam.pr_insert_of_notMem (a) {s v} (h : v ∉ s) (x) : F.pr a (insert v s) x = α v (a v) (F.pr a s x) :=
  LinearMap.congr_fun (Finset.noncommProd_insert_of_notMem _ _ _ _ h) x
theorem Fam.pr_eq_apply_pr_erase (a) {s v} (h : v ∈ s) (x) : F.pr a s x = α v (a v) (F.pr a (s.erase v) x) := by
  rw [← F.pr_insert_of_notMem a (by simp), Finset.insert_erase h]
theorem Fam.product_action_congr {a b s} (h : ∀ v ∈ s, a v = b v) : F.pr a s = F.pr b s :=
  Finset.noncommProd_congr rfl (fun v hv => by rw [h v hv]) _
theorem Fam.pr_apply_comm_of_notMem (a) {s v} (h : v ∉ s) (b x) : F.pr a s (α v b x) = α v b (F.pr a s x) := by
  induction s using Finset.induction_on with
  | empty => simp [F.commutingProd_empty]
  | insert w s hw ih =>
    rw [F.pr_insert_of_notMem _ hw, F.pr_insert_of_notMem _ hw, ih fun c => h (by simp [c]), F.sw fun c => h (by simp [c])]
theorem Fam.fx_pr_of_notMem (a) {s v} (h : v ∉ s) {x} (hx : IsFixedByRankOneIdempotent α e lam v x) : IsFixedByRankOneIdempotent α e lam v (F.pr a s x) := by
  rw [IsFixedByRankOneIdempotent, ← F.pr_apply_comm_of_notMem a h, hx]
theorem Fam.commutingProd_rankOne_comp_eq_prod_smul (μ : ∀ v, U v →ₗ[ℂ] ℂ) (y : ∀ v, U v) (s) {x} (hx : ∀ v, IsFixedByRankOneIdempotent α e lam v x) :
    F.pr (fun v => (μ v).smulRight (e v)) s (F.pr (fun v => (lam v).smulRight (y v)) s x) = (∏ v ∈ s, μ v (y v)) • x := by
  induction s using Finset.induction_on with
  | empty => simp [F.commutingProd_empty]
  | insert w s hw ih =>
    rw [F.pr_insert_of_notMem _ hw, F.pr_insert_of_notMem _ hw, F.pr_apply_comm_of_notMem _ hw, ih, rk_mul, map_smul, hx, Finset.prod_insert hw, mul_smul]
theorem Fam.exists_tensor_map_fixed_vectors (S : Finset I) {x0 : Y} (h0 : x0 ≠ 0) (hx : ∀ v, IsFixedByRankOneIdempotent α e lam v x0)
    (l : ∀ x, (∀ v, IsFixedByRankOneIdempotent α e lam v x) → ∃ c : ℂ, x = c • x0) : ∃ T : MultilinearMap ℂ (fun v : S => U v.1) Y,
    Function.Injective (PiTensorProduct.lift T) ∧ (∀ y, (∀ v, y v ≠ 0) → T y ≠ 0) ∧
    (∀ x, x ∈ LinearMap.range (PiTensorProduct.lift T) ↔ ∀ v ∉ S, IsFixedByRankOneIdempotent α e lam v x) ∧
    ∀ y (v : S) a, T (Function.update y v (a (y v))) = α v a (T y) := by
  let ex := fun (y : ∀ v : S, U v.1) (v : I) => if h : v ∈ S then y ⟨v, h⟩ else (0 : U v)
  have ex1 : ∀ y (v : S), ex y v = y v := fun y v => dif_pos v.2
  let t := fun y => F.pr (fun v => (lam v).smulRight (ex y v)) S x0
  have up : ∀ (d : DecidableEq S) y (v : S) z, t (Function.update y v z) =
      α v ((lam v).smulRight z) (F.pr (fun v => (lam v).smulRight (ex y v)) (S.erase v) x0) := fun d y v z => by
    simp only [t]
    rw [F.pr_eq_apply_pr_erase _ v.2, ex1, Function.update_self, F.product_action_congr]
    intro w hw
    have := Finset.mem_erase.1 hw
    exact congrArg _ (((ex1 _ ⟨w, this.2⟩).trans (Function.update_of_ne (fun c => this.1 (congrArg Subtype.val c)) _ _)).trans
      (ex1 _ ⟨w, this.2⟩).symm)
  let T : MultilinearMap ℂ (fun v : S => U v.1) Y :=
    { toFun := t
      map_update_add' := fun y v a b => by
        rw [up, up, up, ← LinearMap.add_apply, ← map_add]; congr 2; ext; simp
      map_update_smul' := fun y v c b => by
        rw [up, up, ← LinearMap.smul_apply, ← map_smul]; congr 2; ext; simp [smul_comm c] }
  have eq : ∀ y (v : S) a, T (Function.update y v (a (y v))) = α v a (T y) := fun y v a => by
    conv_rhs => rw [← Function.update_eq_self v y]
    show t _ = α v a (t _)
    rw [up, up, ← Module.End.mul_apply (α v a), ← map_mul]; congr 2; ext; simp
  have pp : ∀ μ : ∀ v : S, U v.1 →ₗ[ℂ] ℂ, ∃ B : Module.End ℂ Y, ∀ y, B (T y) = (∏ v, μ v (y v)) • x0 := fun μ =>
    ⟨_, fun y => (F.commutingProd_rankOne_comp_eq_prod_smul (fun v => if h : v ∈ S then μ ⟨v, h⟩ else 0) _ S hx).trans (by
      rw [← Finset.prod_coe_sort]; simp [ex1])⟩
  refine ⟨T, (injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y hy z => ?_, fun x => ⟨?_, ?_⟩, eq⟩
  · let b := fun v : S => Module.Basis.ofVectorSpace ℂ (U v.1)
    refine (Basis.piTensorProduct b).repr.injective (Finsupp.ext fun p => ?_)
    obtain ⟨B, hB⟩ := pp fun v => (b v).coord (p v)
    have : ∀ z, B (PiTensorProduct.lift T z) = (Basis.piTensorProduct b).repr z p • x0 := fun z => by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c y => simp [hB, Basis.piTensorProduct_repr_tprod_apply, mul_smul]
      | add x y p q => simp only [map_add, p, q, Finsupp.add_apply, add_smul]
    have := this z
    rw [hz, map_zero, eq_comm, smul_eq_zero] at this
    simpa using this.resolve_right h0
  · choose μ hμ using fun v => Module.Projective.exists_dual_eq_one ℂ (hy v)
    obtain ⟨B, hB⟩ := pp μ
    have := hB y
    simp [z, hμ] at this
    exact h0 this.symm
  · rintro ⟨z, rfl⟩ v hv
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c y => rw [IsFixedByRankOneIdempotent, map_smul, map_smul, PiTensorProduct.lift.tprod]; exact congrArg _ (F.fx_pr_of_notMem _ hv (hx v))
    | add x y p q => rw [IsFixedByRankOneIdempotent, map_add, map_add, p, q]
  · refine F.red _ S ?_ (fun x h => ?_) S le_rfl x
    · rintro v hv a _ ⟨z, rfl⟩
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c y =>
        rw [map_smul, map_smul, PiTensorProduct.lift.tprod, ← eq y ⟨v, hv⟩]
        exact Submodule.smul_mem _ _ ⟨PiTensorProduct.tprod ℂ _, PiTensorProduct.lift.tprod _⟩
      | add x y p q => rw [map_add, map_add]; exact add_mem p q
    · obtain ⟨c, rfl⟩ := l x h
      refine Submodule.smul_mem _ _ ⟨PiTensorProduct.tprod ℂ fun v => e v.1, (PiTensorProduct.lift.tprod _).trans ?_⟩
      have : ∀ s, F.pr (fun v => (lam v).smulRight (e v)) s x0 = x0 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [F.commutingProd_empty]
        | insert w s hw ih => rw [F.pr_insert_of_notMem _ hw, ih, hx]
      exact (LinearMap.congr_fun (F.product_action_congr fun v hv => congrArg _ (ex1 (fun v => e v.1) ⟨v, hv⟩)) x0).trans (this S)
theorem Fam.commutingProd_rankOne_apply_of_fixed (s) {x} (hx : ∀ v, IsFixedByRankOneIdempotent α e lam v x) : F.pr (fun v => (lam v).smulRight (e v)) s x = x := by
  induction s using Finset.induction_on with
  | empty => simp [F.commutingProd_empty]
  | insert w s hw ih => rw [F.pr_insert_of_notMem _ hw, ih, hx]
end fam
end QuaternionJacquetLanglands.Fl
end
end
section
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands.Fl
open SymplecticTransfer LocalHarmonicAnalysis
variable {I : Type} [DecidableEq I] {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RestrictedProductData I G H) {Y Y' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y'] {τ : Representation ℂ H Y}
  {τ' : Representation ℂ H Y'} {U : I → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
  {υ : ∀ v, Representation ℂ (G v) (U v)} {α : ∀ v, Module.End ℂ (U v) →ₐ[ℂ] Module.End ℂ Y}
  {α' : ∀ v, Module.End ℂ (U v) →ₐ[ℂ] Module.End ℂ Y'} {e : ∀ v, U v} {lam : ∀ v, U v →ₗ[ℂ] ℂ} {S : Finset I}
theorem off (τ : Representation ℂ H Y) {v} {h : H} (k : R.ev v h = 1) (g x) :
    τ h (τ (R.emb v g) x) = τ (R.emb v g) (τ h x) := (commute_factor_actions (R.fl2 v).toGen2 g ⟨h, k⟩ x).symm
theorem box_fix (hs : Smooth τ) (x : Y) : ∃ s : Finset I, ∀ k, (∀ v ∈ s, R.ev v k = 1) → (∀ v, R.ev v k ∈ R.Kc v 0) →
    τ k x = x := by
  obtain ⟨m, hm, h⟩ := R.basis _ (smooth_iff.1 hs x)
  refine ⟨(show {v | ¬ m v = 0}.Finite from hm).toFinset, fun k h1 h2 => h k fun v => ?_⟩
  by_cases c : m v = 0
  · exact c ▸ h2 v
  · rw [h1 v (by simpa using c)]; exact one_mem _
theorem emb_K {v k} (hk : k ∈ R.Kc v 0) (w) : R.ev w (R.emb v k) ∈ R.Kc w 0 := by
  by_cases c : w = v
  · subst c; rwa [R.ev_emb]
  · rw [R.ev_ne _ _ _ c]; exact one_mem _
theorem ae_fix (hs : Smooth τ) (x : Y) : ∃ s : Finset I, ∀ v ∉ s, x ∈ LB.fx (τ.comp (R.emb v)) (R.Kc v 0) :=
  (box_fix R hs x).imp fun s h v hv k hk => h _ (fun w hw => R.ev_ne _ _ _ fun c => hv (c ▸ hw)) (emb_K R hk)
theorem fix_iff (hs : Smooth τ) (x : Y) : (∀ v ∉ S, x ∈ LB.fx (τ.comp (R.emb v)) (R.Kc v 0)) ↔
    ∀ k, (∀ v ∈ S, R.ev v k = 1) → (∀ v, R.ev v k ∈ R.Kc v 0) → τ k x = x := by
  refine ⟨fun h => ?_, fun h v hv k hk => h _ (fun w hw => R.ev_ne _ _ _ fun c => hv (c ▸ hw)) (emb_K R hk)⟩
  obtain ⟨s, hs⟩ := box_fix R hs x
  replace hs : ∀ k, (∀ v ∈ s, R.ev v k = 1) → (∀ v ∈ S, R.ev v k = 1) → (∀ v, R.ev v k ∈ R.Kc v 0) → τ k x = x :=
    fun k a _ b => hs k a b
  induction s using Finset.induction_on with
  | empty => exact fun k => hs k (by simp)
  | insert w s hw ih =>
    refine ih fun k a b c => ?_
    have e1 : τ (R.emb w (R.ev w k)) x = x := by
      by_cases d : w ∈ S
      · simp [b w d]
      · exact h w d _ (c w)
    have t : ∀ v, (v ≠ w → R.ev v k = 1) → R.ev v (k * (R.emb w (R.ev w k))⁻¹) = 1 := fun v hv => by
      by_cases d : v = w
      · subst d; simp [R.ev_emb]
      · simp [R.ev_ne _ _ _ d, hv d]
    rw [← inv_mul_cancel_right k (R.emb w (R.ev w k)), LB.pi_mul, e1]
    refine hs _ (fun v hv => t v fun d => a v (by simpa [d] using hv)) (fun v hv => t v fun _ => b v hv) fun v => ?_
    rw [map_mul, map_inv]
    exact mul_mem (c v) (inv_mem (emb_K R (c w) v))
variable (υ e lam S) in
structure Ch : Prop where
  one : ∀ v, lam v (e v) = 1
  fx : ∀ v ∉ S, e v ∈ LB.fx (υ v) (R.Kc v 0)
  cv : ∀ v ∉ S, ∀ u, lam v u • e v - u ∈ LB.cv (υ v) (R.Kc v 0)
theorem exists_rankOneIdempotentChoice (hs : ∀ v, Smooth (υ v)) (hi : ∀ v, Irred (υ v)) (h : ∀ v ∉ S, ∃ y, y ≠ 0 ∧ y ∈ LB.fx (υ v) (R.Kc v 0))
    (l : ∀ v y, y ≠ 0 → y ∈ LB.fx (υ v) (R.Kc v 0) → ∀ y' ∈ LB.fx (υ v) (R.Kc v 0), ∃ a : ℂ, y' = a • y) :
    ∃ e lam, Ch R υ e lam S := by
  have : ∀ v, ∃ (e : U v) (lam : U v →ₗ[ℂ] ℂ), lam e = 1 ∧ (v ∉ S → e ∈ LB.fx (υ v) (R.Kc v 0) ∧
      ∀ u, lam u • e - u ∈ LB.cv (υ v) (R.Kc v 0)) := fun v => by
    by_cases c : v ∈ S
    · have := (hi v).1
      obtain ⟨y, y0⟩ := exists_ne (0 : U v)
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ y0
      exact ⟨y, φ, hφ, fun d => (d c).elim⟩
    · obtain ⟨y, y0, hy⟩ := h v c
      obtain ⟨φ, a, b⟩ := ex_p (hs v) (R.CompactOpenSubgroupIsCompact v 0) y0 hy (l v y y0 hy)
      exact ⟨y, φ, a, fun _ => ⟨hy, b⟩⟩
  choose e lam a b using this
  exact ⟨e, lam, a, fun v d => (b v d).1, fun v d => (b v d).2⟩
variable {R} (A : ∀ v, Act τ (R.emb v) (υ v) (α v)) (C : Ch R υ e lam S)
include A
theorem offA {v} {h : H} (k : R.ev v h = 1) (a x) : α v a (τ h x) = τ h (α v a x) := (A v).comm _ (off R τ k) a x
include C
theorem fam : Fam α e lam := ⟨fun v w d a b => LinearMap.ext fun x =>
  (A v).comm _ (fun g x => offA A (R.ev_ne _ _ _ d.symm) b x) a x, fun v => (A v).lf, C.one⟩
variable (hs : Smooth τ)
include hs
theorem idempotent_fixed_iff_mem_fixed_compact {v} (hv : v ∉ S) (x) : IsFixedByRankOneIdempotent α e lam v x ↔ x ∈ LB.fx (τ.comp (R.emb v)) (R.Kc v 0) :=
  (A v).fix (smooth_comp_continuous_hom hs (R.emb_cont v)) (R.CompactOpenSubgroupIsCompact v 0) (fun u => Submodule.smul_mem _ _ (C.fx v hv)) (C.cv v hv) x
theorem ex0 (hi : Irred τ) : ∃ x, x ≠ 0 ∧ ∀ v, IsFixedByRankOneIdempotent α e lam v x := by
  have := hi.1
  obtain ⟨y, y0⟩ := exists_ne (0 : Y)
  obtain ⟨s, h⟩ := ae_fix R hs y
  exact (fam A C).ex (s ∪ S) y0 fun v hv => (idempotent_fixed_iff_mem_fixed_compact A C hs (fun c => hv (by simp [c])) _).2 (h v fun c => hv (by simp [c]))
theorem key {x} (hx : ∀ v, IsFixedByRankOneIdempotent α e lam v x) (g : H) : ∀ᶠ s in atTop,
    (fam A C).pr (fun v => (lam v).smulRight (e v)) s (τ g x) = (∏ v ∈ s, lam v (υ v (R.ev v g) (e v))) • x := by
  have k : ∀ s, ∃ g', (∀ v ∉ s, R.ev v g' = R.ev v g) ∧ (∀ v ∈ s, R.ev v g' = 1) ∧
      (fam A C).pr (fun v => (lam v).smulRight (e v)) s (τ g x) = (∏ v ∈ s, lam v (υ v (R.ev v g) (e v))) • τ g' x := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨g, by simp [Fam.commutingProd_empty]⟩
    | insert w s hw ih =>
      obtain ⟨g', a, b, c⟩ := ih
      have t : R.ev w (g' * (R.emb w (R.ev w g'))⁻¹) = 1 := by simp [R.ev_emb]
      refine ⟨g' * (R.emb w (R.ev w g'))⁻¹, fun v hv => ?_, fun v hv => ?_, ?_⟩
      · rw [Finset.mem_insert, not_or] at hv
        simp [R.ev_ne _ _ _ hv.1, a v hv.2]
      · by_cases d : v = w
        · exact d ▸ t
        · simp [R.ev_ne _ _ _ d, b v (by simpa [d] using hv)]
      · rw [Fam.pr_insert_of_notMem _ _ hw, c, map_smul, Finset.prod_insert hw, mul_comm, mul_smul]
        congr 1
        conv_lhs => rw [← inv_mul_cancel_right g' (R.emb w (R.ev w g')), LB.pi_mul, offA A t, ← (A w).grp, ← hx w,
          ← Module.End.mul_apply (α w (υ w _)), ← map_mul,
          show υ w (R.ev w g') * (lam w).smulRight (e w) = (lam w).smulRight (υ w (R.ev w g') (e w)) from by ext; simp,
          rk_mul, hx w, map_smul, a w hw]
        rw [a w hw]
  refine (eventually_ge_atTop (S ∪ (show {v | ¬ R.ev v g ∈ R.Kc v 0}.Finite from R.ae g).toFinset)).mono fun s le => ?_
  obtain ⟨g', a, b, c⟩ := k s
  rw [c, (fix_iff R hs x).1 (fun v hv => (idempotent_fixed_iff_mem_fixed_compact A C hs hv x).1 (hx v)) g' (fun v hv => b v (le (by simp [hv]))) fun v => ?_]
  by_cases d : v ∈ s
  · rw [b v d]; exact one_mem _
  · rw [a v d]; by_contra z; exact d (le (by simp [z]))
omit A C hs in
theorem orb_surj (hi : Irred τ) {x : Y} (x0 : x ≠ 0) :
    Function.Surjective (Finsupp.linearCombination ℂ fun g => τ g x) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
  refine (hi.2 _ fun g ξ hξ => Submodule.span_le (p := Submodule.comap (τ g) _).2 ?_ hξ).resolve_left fun z =>
    x0 ((Submodule.eq_bot_iff _).1 z _ (Submodule.subset_span ⟨1, by simp⟩))
  rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨g * k, by simp⟩
theorem key2 {x} (hx : ∀ v, IsFixedByRankOneIdempotent α e lam v x) (h : H) (c : H →₀ ℂ) : ∀ᶠ s in atTop,
    (fam A C).pr (fun v => (lam v).smulRight (e v)) s (τ h (Finsupp.linearCombination ℂ (fun g => τ g x) c)) =
      Finsupp.linearCombination ℂ (fun g => ∏ v ∈ s, lam v (υ v (R.ev v (h * g)) (e v))) c • x := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b p q => exact (p.and q).mono fun s k => by simp only [map_add, k.1, k.2, add_smul]
  | single g z =>
    refine (key A C hs hx (h * g)).mono fun s k => ?_
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, map_smul, ← LB.pi_mul, k, smul_assoc]
theorem line (hi : Irred τ) {x} (x0 : x ≠ 0) (hx : ∀ v, IsFixedByRankOneIdempotent α e lam v x) (y) (hy : ∀ v, IsFixedByRankOneIdempotent α e lam v y) :
    ∃ c : ℂ, y = c • x := by
  obtain ⟨c, hc⟩ := orb_surj hi x0 y
  obtain ⟨s, k⟩ := (key2 A C hs hx 1 c).exists
  rw [hc, map_one, Module.End.one_apply, Fam.commutingProd_rankOne_apply_of_fixed _ _ hy] at k
  exact ⟨_, k⟩
theorem uniq (hi : Irred τ) (A' : ∀ v, Act τ' (R.emb v) (υ v) (α' v)) (hs' : Smooth τ') (hi' : Irred τ') : AreIsomorphicRepresentations τ τ' := by
  obtain ⟨x, x0, hx⟩ := ex0 A C hs hi
  obtain ⟨x', x0', hx'⟩ := ex0 A' C hs' hi'
  set L := Finsupp.linearCombination ℂ fun g => τ g x with hL
  set L' := Finsupp.linearCombination ℂ fun g => τ' g x' with hL'
  let N : Submodule ℂ Y' :=
    { carrier := {y | ∀ h, ∀ᶠ s in atTop, (fam A' C).pr (fun v => (lam v).smulRight (e v)) s (τ' h y) = 0}
      zero_mem' := by simp
      add_mem' := fun p q h => ((p h).and (q h)).mono fun s k => by simp only [map_add, k.1, k.2, add_zero]
      smul_mem' := fun c y p h => (p h).mono fun s k => by simp only [map_smul, k, smul_zero] }
  have N0 : N = ⊥ := (hi'.2 N fun g y hy h => by simpa only [LB.pi_mul] using hy (h * g)).resolve_right fun z => by
    obtain ⟨s, k⟩ := ((z.ge (trivial : x' ∈ ⊤)) 1).exists
    rw [map_one, Module.End.one_apply, Fam.commutingProd_rankOne_apply_of_fixed _ _ hx'] at k
    exact x0' k
  have ker : ∀ c, L c = 0 → L' c = 0 := fun c z => (Submodule.eq_bot_iff _).1 N0 _ fun h =>
    ((key2 A C hs hx h c).and (key2 A' C hs' hx' h c)).mono fun s k => by
      obtain ⟨k1, k2⟩ := k
      rw [← hL, z, map_zero, map_zero, eq_comm, smul_eq_zero] at k1
      rw [k2, k1.resolve_right x0, zero_smul]
  obtain ⟨σ, hσ⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (orb_surj hi x0))
  have f1 : ∀ c, (L' ∘ₗ σ) (L c) = L' c := fun c => sub_eq_zero.1 (by
    rw [LinearMap.comp_apply, ← map_sub]
    exact ker _ (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hσ _))
  have f2 : ∀ g, (L' ∘ₗ σ) (τ g x) = τ' g x' := fun g => by simpa [hL, hL'] using f1 (Finsupp.single g 1)
  refine iso_of_irreducible_of_ne_zero₂ hi hi' (φ := L' ∘ₗ σ) (fun z => x0' (by simpa [z] using (f2 1).symm)) fun g y => ?_
  obtain ⟨c, rfl⟩ := orb_surj hi x0 y
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b p q => simp only [map_add, p, q]
  | single k z => rw [Finsupp.linearCombination_single, map_smul, map_smul, map_smul, map_smul, ← LB.pi_mul, f2, f2, LB.pi_mul]
end QuaternionJacquetLanglands.Fl
end
end
section
open scoped Classical
open Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace QuaternionJacquetLanglands
namespace Fl
open SymplecticTransfer LocalHarmonicAnalysis
variable {F : Type} [Field F] [NumberField F]
set_option synthInstance.maxHeartbeats 400000 in
theorem sph_line {w : Pl F} (ρ : Rp (GLv (Fin 2) w)) (g : ρ.Good) (y y' : ρ.Y) (h0 : y ≠ 0)
    (h : ∀ u ∈ IntegralGLSubgroup w (Fin 2), ρ.π u y = y) (h' : ∀ u ∈ IntegralGLSubgroup w (Fin 2), ρ.π u y' = y') : ∃ a : ℂ, y' = a • y := by
  obtain ⟨𝒱, i, T, sj, e⟩ := LocalHarmonicAnalysis.Ja.exists_fn (n := 2) (v := w) g.1 g.2
  have T0 : T ≠ 0 := fun z => i.2.1 ((Submodule.eq_bot_iff _).2 fun f hf => by
    obtain ⟨x, hx⟩ := sj ⟨f, hf⟩
    rw [z] at hx
    exact (congrArg Subtype.val hx).symm)
  have inj := e.inj g.2 T0
  have fx : ∀ y, (∀ u ∈ IntegralGLSubgroup w (Fin 2), ρ.π u y = y) → ∀ u ∈ IntegralGLSubgroup w (Fin 2), rt u (T y).1 = (T y).1 :=
    fun y h u hu => (congrArg Subtype.val (e u y trivial)).symm.trans (by rw [h u hu])
  obtain ⟨c, hc⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sph_line' integralGLSubgroup_open LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset i (T y).2 (T y').2
    (fun z => h0 (inj ((Subtype.ext z).trans (map_zero T).symm))) (fx y h) (fx y' h')
  exact ⟨c, inj (by rw [map_smul]; exact Subtype.ext hc)⟩
abbrev R (F : Type) [Field F] [NumberField F] := StrongMultiplicityOne₂.rpK F 2
theorem levelSubgroup_zero (v : Pl F) : (R F).Kc v 0 = IntegralGLSubgroup v (Fin 2) := principalCongruenceSubgroupGL_zero
variable {τ : Rp (FiniteAdelicGL2 F)}
theorem locR {v ρ} : IsLocalComponentOfRep τ v ρ ↔ ρ.Good ∧ AlgebraicIntertwiners ρ.π τ.π ((R F).emb v) ≠ ⊥ :=
  and_congr_right fun _ => by
    rw [Submodule.ne_bot_iff]; exact ⟨fun ⟨j, a, b⟩ => ⟨j, b, a⟩, fun ⟨j, a, b⟩ => ⟨j, b, a⟩⟩
theorem act (g : τ.Good) (a : Admis τ.π) {v ρ} (h : IsLocalComponentOfRep τ v ρ) : ∃ α, Act τ.π ((R F).emb v) ρ.π α :=
  ex_act ((R F).fl2 v) a g.2 h.1.2 (locR.1 h).2
theorem ae_sph (g : τ.Good) (a : Admis τ.π) {ρ : ∀ v : Pl F, Rp (GLv (Fin 2) v)} (h : ∀ v, IsLocalComponentOfRep τ v (ρ v)) :
    ∃ S : Finset (Pl F), ∀ v ∉ S, (ρ v).Sph := by
  have := g.2.1
  obtain ⟨y, y0⟩ := exists_ne (0 : τ.Y)
  refine (ae_fix (R F) g.1 y).imp fun s hs v hv => ?_
  obtain ⟨α, A⟩ := act g a (h v)
  have := A.sph (h v).1.1 (smooth_comp_continuous_hom g.1 ((R F).emb_cont v)) ((R F).CompactOpenSubgroupIsCompact v 0) y0 (hs v hv)
  rwa [levelSubgroup_zero] at this
theorem ch {ρ : ∀ v : Pl F, Rp (GLv (Fin 2) v)} (h : ∀ v, (ρ v).Good) {S : Finset (Pl F)} (hS : ∀ v ∉ S, (ρ v).Sph) :
    ∃ e lam, Ch (R F) (fun v => (ρ v).π) e lam S :=
  exists_rankOneIdempotentChoice (R F) (fun v => (h v).1) (fun v => (h v).2) (fun v hv => by rw [levelSubgroup_zero]; exact hS v hv) fun v y y0 a y' b => by
    rw [levelSubgroup_zero] at a b; exact sph_line _ (h v) y y' y0 a b
theorem mem_integralLevelAwayFrom_iff {S : Finset (Pl F)} {k} : k ∈ IntegralLevelAwayFrom S ↔ (∀ v ∈ S, (R F).ev v k = 1) ∧ ∀ v, (R F).ev v k ∈ (R F).Kc v 0 := by
  simp only [IntegralLevelAwayFrom, productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, Subgroup.mem_inf, forall_and, levelSubgroup_zero]
  refine and_congr (forall_congr' fun v => ?_) Iff.rfl
  by_cases c : v ∈ S
  · simp only [c, if_true, Subgroup.mem_bot, true_imp_iff]; rfl
  · simp [c]
end Fl
open Fl SymplecticTransfer LocalHarmonicAnalysis
theorem flG : FlG := fun F _ _ τ g a => by
  refine ⟨?_, fun v ρ h => ?_, fun ρ h => ?_⟩
  · have : ∀ v, ∃ ρ, IsLocalComponentOfRep τ v ρ := fun v => by
      obtain ⟨U, _, _, υ, i, h⟩ := Fl.loc_ex ((R F).fl2 v) a g.2
      exact ⟨⟨U, υ⟩, locR.2 ⟨⟨(adm_of ((R F).fl2 v) a i h).1, i⟩, h⟩⟩
    choose ρ h using this
    obtain ⟨S, hS⟩ := ae_sph g a h
    exact ⟨ρ, h, S.eventually_cofinite_notMem.mono hS⟩
  · obtain ⟨α, A⟩ := act g a h
    refine ⟨adm_of ((R F).fl2 v) a h.1.2 (locR.1 h).2, ?_, fun ρ' h' => ?_, A.span⟩
    · rintro ⟨ip, p1, p2, p3⟩
      obtain ⟨i, j, j0, hj⟩ := h
      have inj := inj_of i.2.2 j0 (ρ := fun g => τ.π (localToFiniteAdelicGL2 v g)) hj
      exact ⟨pull ip j, fun x x0 => p1 _ fun z => x0 (inj (z.trans (map_zero j).symm)), fun x y => p2 _ _,
        fun g x y => show ip (j _) (j _) = ip (j x) (j y) by rw [hj, hj, p3]⟩
    · obtain ⟨α', A'⟩ := act g a h'
      exact A'.uniq _ _ h.1.2 (locR.1 h).2
  · choose α A using fun v => act g a (h v)
    refine ⟨fun S hS => ?_, fun τ' g' a' h' => ?_⟩
    · obtain ⟨e, lam, C⟩ := ch (fun v => (h v).1) hS
      obtain ⟨x, x0, hx⟩ := ex0 A C g.1 g.2
      obtain ⟨T, t1, t2, t3, t4⟩ := (fam A C).exists_tensor_map_fixed_vectors S x0 hx (Fl.line A C g.1 g.2 x0 hx)
      refine ⟨T, t1, t2, fun y => (t3 y).trans ?_, fun y v k => (t4 y v _).trans ((A v).grp _ _)⟩
      refine (forall₂_congr fun v hv => idempotent_fixed_iff_mem_fixed_compact A C g.1 hv y).trans ((fix_iff (R F) g.1 y).trans ?_)
      simp only [mem_integralLevelAwayFrom_iff, and_imp]
    · obtain ⟨S, hS⟩ := ae_sph g a h
      obtain ⟨e, lam, C⟩ := ch (fun v => (h v).1) hS
      choose α' A' using fun v => act g' a' (h' v)
      exact Fl.uniq A C g.1 g.2 A' g'.1 g'.2
end QuaternionJacquetLanglands
end
end
section
namespace QuaternionJacquetLanglands.U
theorem flG : FlG := QuaternionJacquetLanglands.flG
theorem proj : Proj := QuaternionJacquetLanglands.proj ss
theorem quaternion_fixed_vector_globalization : QuaternionFixedVectorGlobalization := QuaternionJacquetLanglands.fixed_vector_globalization_of_semisimple ss flG
end QuaternionJacquetLanglands.U
end
section
namespace QuaternionJacquetLanglands.U
theorem hil : AdelicHilbert90 := QuaternionJacquetLanglands.hil alg
theorem uSoft : UnitaryGroupLatticeProperties := QuaternionJacquetLanglands.uSoft alg cls hil
end QuaternionJacquetLanglands.U
end
