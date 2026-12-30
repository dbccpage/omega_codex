import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleFactors
import Gln.GaussianModel.Foundations.CompactLieGroups.SimpleFactors
import Gln.GaussianModel.Corollaries.Basic

open Function Subgroup Topology Matrix
open ModelCorollaries.Statement (Rep)
open GaussianFoundations.Lie
open scoped commutatorElement Classical

noncomputable section
namespace GeneralLinearForms.Unique.LiftsP
open FactorP

abbrev ProjectiveUnitaryGroup (d : ℕ) := unitaryGroup (Fin d) ℂ ⧸ center (unitaryGroup (Fin d) ℂ)
variable {d : ℕ}
attribute [local instance] ModelCorollaries.Statement.compactSpace_unitary

section
variable {K : Type} [Group K] [TopologicalSpace K] (p : IsTopologicallyPerfect K)
include p
theorem eq_of_mk (ρ σ : Rep K d) (h : ∀ x, (ρ x : ProjectiveUnitaryGroup d) = σ x) (x : K) : ρ x = σ x :=
  p.eq ρ.toMonoidHom σ.toMonoidHom ρ.continuous σ.continuous (fun x => (QuotientGroup.eq_one_iff _).1 (mul_inv_eq_one.2 (h x) : (ρ x : ProjectiveUnitaryGroup d) * (σ x : ProjectiveUnitaryGroup d)⁻¹ = 1)) x

theorem comm (ρ : Rep K d) (u : unitaryGroup (Fin d) ℂ) (h : ∀ x, Commute (u : ProjectiveUnitaryGroup d) (ρ x)) (x : K) : Commute u (ρ x) :=
  mul_inv_eq_iff_eq_mul.1 (eq_of_mk p ⟨(MulAut.conj u).toMonoidHom.comp ρ.toMonoidHom, (ρ.continuous.const_mul u).mul_const _⟩ ρ
    (fun x => (mul_inv_eq_iff_eq_mul.2 (h x).eq : (u : ProjectiveUnitaryGroup d) * ρ x * (u : ProjectiveUnitaryGroup d)⁻¹ = ρ x)) x)

theorem mul (ρ σ : Rep K d) (h : ∀ x y, Commute (ρ x : ProjectiveUnitaryGroup d) (σ y)) : ∃ π : Rep K d, ∀ x, π x = ρ x * σ x :=
  ⟨⟨⟨⟨fun x => ρ x * σ x, by simp⟩, fun x y => by
    simp only [map_mul]; exact (comm p σ _ (h y) x).mul_mul_mul_comm _ _⟩, ρ.continuous.mul σ.continuous⟩, fun _ => rfl⟩
end

theorem top_ker {K L : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [Group L] [TopologicalSpace L] [T2Space L] (s : IsSimple L) (f : K →ₜ* L) (o : Surjective f) :
    FactorP.Top (componentMapKernel f) := by
  refine ⟨inferInstance, isClosed_continuousHomKer f, fun e => ?_, fun N n c l => ?_⟩
  · obtain ⟨a, b, q⟩ := s.noncomm
    obtain ⟨a, rfl⟩ := o a
    exact q (by rw [mem_continuousHomKer_iff.1 (e.ge (mem_top a)), one_mul, mul_one])
  · refine (s.normal (N.map f.toMonoidHom) (n.map _ o) (c.isCompact.image f.continuous).isClosed).imp (fun e => le_antisymm ((Subgroup.map_eq_bot_iff _).1 e) l) fun e => ?_
    rw [← comap_map_eq_self l, e, comap_top]

variable {G : Cpt}
theorem lift (h45 : St_centre) (l : Lifts G) (φ : Der G →ₜ* ProjectiveUnitaryGroup d) (z : ∀ k, (∀ x, Commute (φ k) (φ x)) → φ k = 1) (τ : Rep (Der G) d) (t : ∀ x, τ x = 1 → φ x = 1) :
    ∃ ρ : Rep (Der G) d, ∀ x, (ρ x : ProjectiveUnitaryGroup d) = φ x := by
  have := (h45.2 G).2.1
  have : CompactSpace (Der G) := (DerivedCompactGroup G).cpt
  have uniq {k k' : Der G} (h : ∀ x, φ k * φ x * (φ k)⁻¹ = φ k' * φ x * (φ k')⁻¹) : φ k = φ k' := by
    have := z (k'⁻¹ * k) fun x => by
      rw [map_mul, map_inv]
      calc (φ k')⁻¹ * φ k * φ x = (φ k')⁻¹ * (φ k * φ x * (φ k)⁻¹) * φ k := by group
        _ = _ := by rw [h]; group
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
  have (g : InnerActingSubgroup φ.toMonoidHom) : ∃ k, ∀ x, φ (MulAut.conjNormal g.1 x) = φ k * φ x * (φ k)⁻¹ := g.2
  choose k e using this
  let ψ : InnerActingSubgroup φ.toMonoidHom →* ProjectiveUnitaryGroup d := .mk' (fun g => φ (k g)) fun g h => by
    rw [← map_mul]
    exact uniq fun x => by rw [← e, coe_mul, map_mul, MulAut.mul_apply, e, e, map_mul]; group
  have c : Continuous ψ := continuous_of_isClosed_graph (by
    have : graph ψ = Prod.snd ⁻¹' Set.range φ ∩ ⋂ x, {q | φ (MulAut.conjNormal q.1.1 x) = q.2 * φ x * q.2⁻¹} := by
      ext ⟨g, u⟩
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro (rfl : φ (k g) = u); exact ⟨⟨_, rfl⟩, e g⟩
      · rintro ⟨⟨y, rfl : φ y = u⟩, h⟩; exact uniq fun x => (e g x).symm.trans (h x)
    rw [this]
    refine ((isCompact_range φ.continuous).isClosed.preimage continuous_snd).inter (isClosed_iInter fun x => isClosed_eq (φ.continuous.comp ?_) (by fun_prop))
    exact ((continuous_fst.subtype_val.mul continuous_const).mul continuous_fst.subtype_val.inv).subtype_mk _)
  obtain ⟨ρ, r⟩ := l _ d ⟨ψ, c⟩ (isOpen_Inn h45 _ τ t)
  refine ⟨ρ.comp ⟨inclusion (le_Inn _), continuous_inclusion (le_Inn _)⟩, fun x => (r _).trans (uniq fun y => ?_)⟩
  rw [← e, ← map_inv, ← map_mul, ← map_mul]; rfl

theorem kill (h45 : St_centre) (l : Lifts G) (τ : Rep (Der G) d) (i : IrrOn Set.univ τ) (z : Der G) (hz : ∀ m, FactorP.Top m → z ∈ ClosedCommutatorWith m) : τ z = 1 := by
  have p := pf (G := G) h45
  have := conn (G := G) h45
  have : CompactSpace (Der G) := (DerivedCompactGroup G).cpt
  let f : Der G →ₜ* ProjectiveUnitaryGroup d := (proj _).comp τ
  let L := f.toMonoidHom.range
  have : CompactSpace L := isCompact_iff_compactSpace.1 (isCompact_range f.continuous)
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 (isConnected_range f.continuous)
  obtain ⟨ι, _, S, ⟨e⟩⟩ := exists_prod_simple (G := L) ((eq_bot_iff_forall _).2 (by
    rintro ⟨_, k, rfl⟩ m
    obtain ⟨c, q⟩ := i.2 (τ k).1 fun x _ => congrArg Subtype.val (comm p τ (τ k) (fun x => (congrArg Subtype.val (mem_center_iff.1 m ⟨_, x, rfl⟩)).symm) x).eq
    exact Subtype.ext ((QuotientGroup.eq_one_iff (τ k)).2 (mem_center_iff.2 fun u => Subtype.ext (by simp [q])))))
  let F : Der G →ₜ* ∀ i, (S i).G := ⟨(e : L →* _).comp f.toMonoidHom.rangeRestrict, e.continuous.comp (f.continuous.subtype_mk _)⟩
  let E : (∀ i, (S i).G) →ₜ* ProjectiveUnitaryGroup d := ⟨L.subtype.comp (e.symm : (∀ i, (S i).G) →* L), e.symm.continuous.subtype_val⟩
  have sF : Surjective F := e.surjective.comp f.toMonoidHom.rangeRestrict_surjective
  have iE : Injective E := Subtype.val_injective.comp e.symm.injective
  have EF (x) : E (F x) = τ x := congrArg Subtype.val (e.symm_apply_apply _)
  clear_value E F
  have one (i) : ∃ ρ : Rep (Der G) d, (∀ x, (ρ x : ProjectiveUnitaryGroup d) = E (Pi.mulSingle i (F x i))) ∧ ρ z = 1 := by
    let q : Der G →ₜ* (S i).G := ⟨(Pi.evalMonoidHom _ i).comp F.toMonoidHom, (continuous_apply i).comp F.continuous⟩
    have o : Surjective q := (surjective_eval i).comp sF
    let w : (S i).G →ₜ* ProjectiveUnitaryGroup d := E.comp ⟨.mulSingle (fun i => (S i).G) i, continuous_mulSingle (A := fun i => (S i).G) i⟩
    have iw : Injective w := iE.comp (Pi.mulSingle_injective (M := fun i => (S i).G) i)
    obtain ⟨ρ, r⟩ := lift h45 l (w.comp q) (fun k h => by
      have : q k = 1 := (S i).simple.center_eq_bot.le (mem_center_iff.2 (o.forall.2 fun x => iw (by rw [map_mul, map_mul]; exact (h x).eq.symm)))
      exact (congrArg w this).trans (map_one w)) τ fun x h => by
      have : F x = 1 := iE (by rw [EF, h, map_one]; rfl)
      exact (congrArg w (congrFun this i)).trans (map_one w)
    refine ⟨ρ, r, topologicalClosure_minimal (t := componentMapKernel ρ) _ (commutator_le.2 fun a _ b m => ?_) (isClosed_continuousHomKer ρ) (hz _ (top_ker (S i).simple q o))⟩
    rw [mem_continuousHomKer_iff, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.1 ((QuotientGroup.eq_one_iff _).1 ((r b).trans ((congrArg w (mem_continuousHomKer_iff.1 m)).trans (map_one w)))) _
  have all (s : Finset ι) : ∃ ρ : Rep (Der G) d, (∀ x, (ρ x : ProjectiveUnitaryGroup d) = E fun i => if i ∈ s then F x i else 1) ∧ ρ z = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun x => (map_one E).symm.trans (congrArg E (funext fun i => by simp)), rfl⟩
    | insert i s n ih =>
      obtain ⟨σ, a, b⟩ := ih
      obtain ⟨ρ, a', b'⟩ := one i
      obtain ⟨π, q⟩ := mul p ρ σ fun x y => by
        rw [a, a']
        refine Commute.map (funext fun k => ?_) E
        by_cases h : k = i
        · subst h; simp [n]
        · simp [h]
      refine ⟨π, fun x => ?_, by rw [q, b, b', mul_one]⟩
      rw [q, QuotientGroup.mk_mul, a, a', ← map_mul]
      refine congrArg E (funext fun k => ?_)
      by_cases h : k = i
      · subst h; simp [n]
      · simp [h]
  have := Fintype.ofFinite ι
  obtain ⟨ρ, a, b⟩ := all .univ
  rw [← eq_of_mk p ρ τ fun x => by simpa [EF] using a x, b]
end GeneralLinearForms.Unique.LiftsP

namespace GeneralLinearForms.Unique
open LiftsP FactorP
theorem s_lifts (h1 : St_char) (h45 : St_centre) : St_lifts := fun G l => (eq_bot_iff_forall _).2 fun z ⟨⟨_, k⟩, m⟩ => by
  have := (h1 (DerivedCompactGroup G)).2.2.1 ⟨z, k⟩ 1 fun f c => by
    replace c := ((h1 (DerivedCompactGroup G)).1 f).1 c
    induction c using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨d, τ, i, rfl⟩ := h
      rw [tr, tr, map_one, kill h45 l τ i _ fun n t => ?_]
      have := (mem_Nn (map_subtype_le n) ⟨z, k⟩).2 (mem_iInf.1 (mem_iInf.1 m _) ((map_subtype_mem_maximalSubgroups_iff n).2 t))
      rwa [subgroupOf, comap_map_eq_self_of_injective (Der G).subtype_injective] at this
    | zero => rfl
    | add _ _ _ _ a b => rw [Pi.add_apply, Pi.add_apply, a, b]
  exact congrArg Subtype.val (isConj_one_left.1 this)
end GeneralLinearForms.Unique
