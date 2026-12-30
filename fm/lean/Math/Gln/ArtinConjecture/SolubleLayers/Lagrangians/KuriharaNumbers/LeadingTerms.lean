import Gln.ArtinConjecture.SolubleLayers.Lagrangians.KuriharaNumbers.AnticyclotomicTorus
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.UnitRoots
noncomputable section
namespace ArtinSoluble.T
open Iwasawa Filter
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {ι Γ Λ A C : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing Λ] [CommRing A] [CommRing C]

namespace Setting
variable (X : Setting B ι Γ) (J : Finset ι)
lemma level_modulus : IsLevel X.K (X.modulus J) := X.level.union (System.isPrimeSet_biUnion _ _)
lemma sub_modulus : X.S ⊆ X.modulus J := Set.subset_union_left
lemma taut_unr : Z.UnrOut (X.modulus J) (X.tautologicalCharacter J) := fun w hw g hg => by
  by_cases h : ∃ i, w ∈ (X.q i).w.prime X.K
  · obtain ⟨i, h⟩ := h
    exact AnticyclotomicTorus.kills_inertia (X.tautologicalCharacter J) (X.deep i) ((QuotientGroup.eq_one_iff (N := X.ker J) (X.τ i)).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨i, fun k => hw (.inr (Set.mem_biUnion k h)), rfl⟩))) h g hg
  · exact congrArg QuotientGroup.mk (X.unr w (fun k => k.elim (fun k => hw (.inl k)) fun k => h (Set.mem_iUnion.1 k)) g hg)
lemma exists_ofCl : ∃ F : Cl X.K.toSubgroup (X.modulus J) →ₜ* X.Tor J, ∀ g, F (toCl _ _ g) = X.tautologicalCharacter J g :=
  Cl.exists_lift (fun _ h => (not_forall.1 (mt (R.Setting.Aux.eq_one_of_forall_mem (p := p)) h)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) _ (X.taut_unr J)
def ofCl := (X.exists_ofCl J).choose
lemma ofCl_toCl (g) : X.ofCl J (toCl _ _ g) = X.tautologicalCharacter J g := (X.exists_ofCl J).choose_spec g

variable {X}
open Polynomial hiding X C in
theorem IsLead.kurihara [Fintype ι] [DecidableEq ι] [PComplete p Λ] [PComplete p A] {θ : System X.K.toSubgroup Λ} {j : Λ →+* A} {D}
    (h : X.IsLead (fun J => mapCoeff _ j (push Λ (X.ofCl J) (θ.meas (X.modulus J)))) D) {f : _ →+* C} (t : θ.Through X.S X.q f)
    (root : ∀ i, (θ.H (X.q i).w).eval 1 = 0) (hφ : ∀ i, X.γ ⟨_, (X.deep i).isFrob.1⟩ = 1) (ev : Iwasawa A (X.Tor ∅) →+* C)
    (hev : ∀ r, ev (mapCoeff _ j (push Λ ((X.down J).comp (X.ofCl J)) r)) = f (System.lower _ Λ (X.sub_modulus J) r)) :
    ev (D J) = (∏ i ∈ J, f (θ.cofactor X.S (X.q i))) * θ.kurihara X.S X.q f J := by
  obtain ⟨s, c, hs, e, hc⟩ := (t.comp (Function.Embedding.subtype (· ∈ J)).injective).isKurihara _ (X.sub_modulus J) (X.level_modulus J)
    fun i => .inr (Set.mem_biUnion i.2 (Place.mem_prime_self _ _))
  obtain ⟨a, ha, hD⟩ := h J
  obtain ⟨P, hP⟩ : ∃ P : _ →+* _, ∀ r, P r = mapCoeff _ j (push Λ (X.ofCl J) r) := ⟨(mapCoeff _ j).comp (push Λ (X.ofCl J)).toRingHom, fun _ => rfl⟩
  have e1 : P s * a = P (c .univ) := by
    rw [← mul_cancel_right_mem_nonZeroDivisors (X.regular A J).1, mul_assoc, ← ha]; dsimp only
    rw [← hP, ← map_mul, e, Expansion.map_form, Expansion.form_eq_single _ .univ (by simp) fun i _ => ?_]
    · rw [Expansion.mono, Finset.compl_univ, Finset.prod_empty, mul_one, ← Finset.prod_coe_sort J]
      refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      rw [map_sub, map_one, hP, push_of, mapCoeff_of, Function.comp, cl_of_mem (X.deep _).isTau.1.2, ofCl_toCl]; rfl
    · rw [hP, System.euler, ← aeval_algHom_apply, push_of, Function.comp, cl_of_mem (X.deep _).isFrob.1, ofCl_toCl,
        show X.tautologicalCharacter J _ = 1 from congrArg QuotientGroup.mk (hφ _), map_one, aeval_def, eval₂_at_one, root, map_zero, map_zero]
  have e2 := congrArg (fun r => ev (push A (X.down J) r)) e1
  simp only [map_mul, hD, hP, push_mapCoeff, push_push, hev] at e2
  rw [hs.mul_left_cancel (e2.trans (hc _))]; dsimp only
  rw [t.kurihara_comp, show X.S ∪ ⋃ i, ((X.q ∘ Function.Embedding.subtype (· ∈ J)) i).w.prime X.K = X.modulus J by rw [Set.iUnion_subtype]; rfl,
    Set.diff_self, System.eul_empty, map_one, one_mul, ← Finset.prod_coe_sort J, Finset.univ_eq_attach, Finset.attach_map_val]; rfl
end Setting
end ArtinSoluble.T
