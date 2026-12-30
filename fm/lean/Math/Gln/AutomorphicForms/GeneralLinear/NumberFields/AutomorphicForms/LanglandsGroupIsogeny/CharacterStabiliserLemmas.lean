import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CyclicCase
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality

open Filter Topology Function
open ModelCorollaries.Statement (Rep)
open Subgroup (zpowers)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP CosetP
namespace CharacterStabilisers

section
open MeasureTheory GaussianFoundations GaussianFoundations.Zeros Matrix
theorem eq_zero' {Z : Flow} {σ : URep Z} (ir : σ.Irreducible) {M : Matrix σ.ι σ.ι ℂ} (h : ∀ x, (M * σ.hom x).trace = 0) : M = 0 := by
  ext l k
  have c (a b) : Continuous fun g : Z.ker => σ.hom g a b := (σ.continuous_entry a b).comp continuous_subtype_val
  have t (f : Z.ker → ℂ) (c : Continuous f) : Integrable f (haar _) :=
    integrable_entries (f := fun x => Matrix.of fun (_ _ : Unit) => f x) (continuous_matrix fun _ _ => c) () ()
  have e : ∑ j, ∑ n, M j n * σ.average σ (single j l 1) n k = 0 := by
    simp only [URep.average_single, ← integral_const_mul]
    rw [Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun n _ => t _ (by fun_prop)).symm, ← integral_finsetSum _ fun n _ => t _ (by fun_prop)]
    refine (integral_congr_ae (.of_forall fun g => ?_)).trans (integral_zero _ _)
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact mul_eq_zero_of_left (h g) _
  have d0 : (σ.dim : ℂ) ≠ 0 := by exact_mod_cast ir.dim_pos.ne'
  simp only [ir.average] at e
  rw [Finset.sum_eq_single l (fun j _ n => by simp [trace_single_eq_of_ne _ _ _ n]) (by simp)] at e
  simpa [one_apply, d0, ir.dim_pos.ne'] using e
theorem eq_zero {K : Cpt} {d : ℕ} {ρ : Rep K d} (i : IrrOn Set.univ ρ) {M : Mat d} (h : ∀ x, (M * (ρ x).1).trace = 0) : M = 0 :=
  eq_zero' (CharP.up_irr i) fun x => h (Flow.snd K x)
end

variable {G G' : Cpt}
theorem G0_le {H : Subgroup G} (o : IsOpen (H : Set G)) : G0 G ≤ H :=
  IsClopen.connectedComponent_subset ⟨H.isClosed_of_isOpen o, o⟩ H.one_mem

theorem dagger {H : Subgroup G} (o : IsOpen (H : Set G)) {d : ℕ} {ρ : Rep H d} (i : IrrOn {h : H | h.1 ∈ G0 G} ρ) (g : H) :
    ∃ x : H, x.1 ∈ G0 G ∧ tr ρ (g * x) ≠ 0 := by
  by_contra! n
  let ι : G.sub (G0 G) isClosed_connectedComponent →ₜ* H := ⟨Subgroup.inclusion (G0_le o), continuous_inclusion (G0_le o)⟩
  have : (ρ g).1 = 0 := eq_zero (ρ := ρ.comp ι) ⟨i.1, fun M hM => i.2 M fun g hg => hM ⟨g.1, hg⟩ trivial⟩ fun x => by
    have := n (ι x) x.2
    rwa [tr, val_mul] at this
  have e := tr_one ρ
  rw [← mul_inv_cancel g, tr, val_mul, this] at e
  exact i.1.ne' (by simpa using e.symm)

section
variable {A : Subgroup G} [A.Normal]
theorem act_apply (g : G) (y : CircleCharacters A) (a : A) : act g y a = y (MulAut.conjNormal g⁻¹ a) := rfl
theorem act_act (g h : G) (y : CircleCharacters A) : act g (act h y) = act (g * h) y := by ext a; simp [act_apply]
theorem act_one (y : CircleCharacters A) : act 1 y = y := by ext a; simp [act_apply]
theorem act_mul (g : G) (y y' : CircleCharacters A) : act g (y * y') = act g y * act g y' := rfl
theorem act_G0 (l : A ≤ IdentityComponentCentre₂ G) {g : G} (m : g ∈ G0 G) (y : CircleCharacters A) : act g y = y := by
  ext a
  rw [act_apply, show MulAut.conjNormal g⁻¹ a = a from Subtype.ext (by simp [mul_assoc, ← (l a.2).2 g m])]
def fix (y : CircleCharacters A) : Subgroup G where
  carrier := {g | act g y = y}
  one_mem' := act_one y
  mul_mem' {g h} a b := by rw [Set.mem_ofPred_eq, ← act_act, b, a]
  inv_mem' {g} a := by rw [Set.mem_ofPred_eq, ← a, act_act, inv_mul_cancel, act_one, a]
omit [A.Normal] in
theorem mem_ann {X : Subgroup (CircleCharacters A)} {a : A} : a.1 ∈ ann X ↔ ∀ χ ∈ X, χ a = 1 :=
  (Subgroup.mem_map_iff_mem A.subtype_injective).trans (by simp [Subgroup.mem_iInf])
theorem good_stable {X : Subgroup (CircleCharacters A)} (h : Good X) : Stable X := fun g y m => by
  obtain ⟨Y, l, s, t, -⟩ := h.2.2.2 {y} (by simpa)
  exact l (t g y (s y (by simp)))
end

variable {Γ : Cpt} [TotallyDisconnectedSpace Γ] {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop} {Φ : Subgroup (G × G')}
variable (γ γ' Φ) in
def P : Subgroup (G × G') := Subgroup.normalizer (Φ : Set (G × G')) ⊓ (γ.toMonoidHom.comp (.fst G G')).eqLocus (γ'.toMonoidHom.comp (.snd G G'))
theorem P.same {p} (h : p ∈ P γ γ' Φ) : γ p.1 = γ' p.2 := h.2

variable (hS : Strong γ γ' S) (h : Graph γ γ' S Φ)
include hS
theorem sig_P {p} (s : Sig S Φ p) : p ∈ P γ γ' Φ := ⟨norm_iff.1 s.1, hS.2.2.1.same _ _ (s.2 p (Subgroup.mem_sup_left (Subgroup.mem_zpowers p)))⟩
theorem sig_conj {p q} (s : Sig S Φ p) (m : q ∈ P γ γ' Φ) : Sig S Φ (q * p * q⁻¹) := by
  refine ⟨norm_iff.2 (mul_mem (mul_mem m.1 (norm_iff.1 s.1)) (inv_mem m.1)), fun x hx => ?_⟩
  have l : zpowers (q * p * q⁻¹) ⊔ Φ ≤ (zpowers p ⊔ Φ).comap (MulAut.conj q⁻¹).toMonoidHom := sup_le (Subgroup.zpowers_le.2 (Subgroup.mem_sup_left (by simp [mul_assoc])))
    fun y hy => Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.1 (inv_mem m.1) y).1 hy)
  simpa [mul_assoc] using hS.2.2.1.conj _ _ q.1 q.2 (s.2 _ (l hx)) m.2
include h
theorem sig_of {C : Subgroup (G × G')} (l : Φ ≤ C) (i : Inside C S) {p} (m : p ∈ C) : Sig S Φ p := by
  refine ⟨norm_iff.2 (norm_of h fun x hx => ?_), fun x hx => i x (sup_le (Subgroup.zpowers_le.2 m) l hx)⟩
  obtain ⟨y, hy⟩ := ex1 h ((inferInstance : (componentMapKernel γ).Normal).conj_mem _ (mem1 h hx) p.1)
  have s := i _ (mul_mem (inv_mem (l hy)) (mul_mem (mul_mem m (l hx)) (inv_mem m)))
  have : y⁻¹ * (p * x * p⁻¹).2 = 1 := eq_one hS.2.2.2 (by simpa [flip, mul_assoc] using s)
  rwa [inv_mul_eq_one.1 this] at hy
theorem sig_mem {p q} (s : Sig S Φ p) (m : q ∈ zpowers p ⊔ Φ) : Sig S Φ q := sig_of hS h le_sup_right s.2 m
theorem sig_Φ {p} (m : p ∈ Φ) : Sig S Φ p := sig_of hS h le_rfl h.1 m
theorem G0_Φ {p} (m : p ∈ Φ) : p.1 ∈ G0 G := CyclicP.identityComponent_eq_ker hS.1 ▸ mem1 h m
theorem Φ_G0 {x} (m : x ∈ G0 G) : ∃ x', (x, x') ∈ Φ := ex1 h (CyclicP.identityComponent_eq_ker hS.1 ▸ m)
theorem pair_one_mem_iff_mem_identityComponentCentre {a} : (a, 1) ∈ P γ γ' Φ ↔ a ∈ IdentityComponentCentre₂ G := by
  refine ⟨fun m => ⟨(CyclicP.identityComponent_eq_ker hS.1).ge (by simpa using P.same m), fun x hx => ?_⟩, fun m => ⟨norm_of h fun x hx => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := Φ_G0 hS h hx
    exact eq_mul_inv_iff_mul_eq.1 (left_unique_of_mem_graph h hy (by simpa using (Subgroup.mem_normalizer_iff.1 m.1 _).1 hy))
  · rwa [show (a, (1 : G')) * x * (a, 1)⁻¹ = x from Prod.ext (by simp [← m.2 _ (G0_Φ hS h hx)]) (by simp)]
  · exact ((CyclicP.identityComponent_eq_ker hS.1).le m.1).trans (map_one γ').symm
theorem upto_le {Q A} (u : Upto S Φ Q A) : Q ≤ P γ γ' Φ := fun p m => by
  obtain ⟨a, ha, s⟩ := u.2.2.2.2.2.2 p m
  exact (mul_mem_cancel_left ((pair_one_mem_iff_mem_identityComponentCentre hS h).2 (u.2.2.1 ha))).1 (sig_P hS s)
end CharacterStabilisers
end GeneralLinearForms.Unique
