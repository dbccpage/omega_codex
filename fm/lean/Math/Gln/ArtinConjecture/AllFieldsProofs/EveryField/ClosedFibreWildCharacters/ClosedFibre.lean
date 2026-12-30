import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ClosedFibreWildCharacters.CharacteristicPDerivations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CharacteristicPDerivations
open ArtinAllFields ArtinAllFields.EF IsLocalRing ArtinSoluble.CA Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

theorem smoothAt_residue {σ : Type} {q : Ideal (Ser O σ)} (pr : q.IsPrime) [IsCNL (Ser O σ ⧸ q)] (hp : (p : Ser O σ) ∈ q) :
    SmoothAt (Algebra.ofId O (Ser O σ)) (maximalIdeal O) q q := by
  have hp' : (p : O) ∈ q.comap (Algebra.ofId O (Ser O σ)) := by simpa [Ideal.mem_comap] using hp
  have ne : q.comap (Algebra.ofId O (Ser O σ)) ≠ ⊥ := fun e => by
    rw [e, Ideal.mem_bot, Nat.cast_eq_zero] at hp'
    exact (Fact.out : p.Prime).ne_zero hp'
  have l : maximalIdeal O ≤ q.comap (Algebra.ofId O (Ser O σ)) :=
    (eq_maximalIdeal ((pr.comap _).isMaximal ne)).ge
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
  have : PerfectField (O ⧸ maximalIdeal O) := (inferInstance : PerfectField (ResidueField O))
  have : IsCNL (O ⧸ maximalIdeal O) := isCNL_of_surjective_of_nontrivial _ mk_surjective
  have : CharP (O ⧸ maximalIdeal O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal O))]; exact eq_zero_iff_mem.2 IsScal.p_mem)
  have := pr
  have : Nontrivial (Ser O σ ⧸ q) := Ideal.Quotient.nontrivial_iff.2 pr.ne_top
  have : IsDomain (Ser O σ ⧸ q) := Ideal.Quotient.isDomain q
  have : CharP (Ser O σ ⧸ q) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk q)]; exact eq_zero_iff_mem.2 hp)
  obtain ⟨n, π, s, c⟩ := Smo.pres (f := Algebra.ofId O (Ser O σ)) (I := q) l
  refine Smo.of_pres pr le_rfl l π s c fun t ht => ?_
  have e : factor (le_refl q) = RingHom.id _ := RingHom.ext (mk_surjective.forall.2 fun x => factor_mk _ x)
  rw [e, RingHom.id_comp] at ht ⊢
  exact exists_der (p := p) π ht

theorem regAt_fibre {σ τ : Type} {f : Ser O σ →ₐ[O] Ser O τ} {𝔠 : Ideal (Ser O σ)} {I 𝔭 : Ideal (Ser O τ)}
    (h : SmoothAt f 𝔠 I 𝔭) (hp : (p : Ser O τ) ∈ 𝔭) : RegAt (I ⊔ (𝔭.comap f).map f) 𝔭 := by
  have pr : (𝔭.comap f).IsPrime := h.prime.comap f
  have h' := h.sup (𝔠' := 𝔭.comap f) le_rfl
  rw [sup_eq_right.2 (h.le.trans (Ideal.comap_mono h.mem))] at h'
  have := h'.cnl
  have k := h'.comp (smoothAt_residue (p := p) pr (by simpa [Ideal.mem_comap] using hp))
  rw [show f.comp (Algebra.ofId O (Ser O σ)) = Algebra.ofId O (Ser O τ) from Subsingleton.elim _ _] at k
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
  exact SmoothAt.regAt inferInstance k

end ArtinAllFieldsProofs.CharacteristicPDerivations
