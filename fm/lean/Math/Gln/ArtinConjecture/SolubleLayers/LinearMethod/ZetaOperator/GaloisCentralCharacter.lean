import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMapLemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.CentralCharacter
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
open Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.CentralCharacterReciprocity
open ArtinGalois.Z (FiniteAdeles₈ Under auxiliaryObject₂)
open C.Zeta (pl grp)
variable {K : IntermediateField ℚ Qb} [NumberField K] {p : ℕ} [hp : Fact p.Prime]

theorem exists_smul {v v' w} (a : Under K v w) (b : Under K v' w) : ∃ g ∈ K.fixingSubgroup, g • v = v' :=
  (C.Zeta.place_eq_iff_exists_smul (F := K)).1 ((under_iff.1 a).trans (under_iff.1 b).symm)

variable (K) in
theorem of_ae {P : QPlace → Prop} (h : ∀ᶠ v in Z.almostAll, P v) : ∀ᶠ w in cofinite, ∃ v, Under K v w ∧ P v := by
  obtain ⟨n, h⟩ := Z.PartialLFunctionIdentity.ae_iff.1 h
  refine (C.Zeta.ArtinReciprocity.finite_place_image_of_finite_char K ((Set.finite_Iio n).subset (Set.image_preimage_subset QPlace.char _))).eventually_cofinite_notMem.mono fun w k => ?_
  obtain ⟨v, rfl⟩ := C.Zeta.ArtinReciprocity.place_surjective₂ K w
  exact ⟨v, rfl, h v (not_lt.1 fun l => k ⟨v, l, rfl⟩)⟩

theorem exists_aut {k L A : Type} [Field k] [Field L] [Algebra k L] [Normal k L] [Field A] [IsAlgClosed A] (K : IntermediateField k L)
    (j : L →+* A) (σ : K →+* A) (h : j.comp (algebraMap k _) = σ.comp (algebraMap k _)) : ∃ g : L ≃ₐ[k] L, ∀ x, σ x = j (g x) := by
  obtain ⟨f, hf⟩ : ∃ f : L →+* A, ∀ x : K, f x = σ x := let _ := σ.toAlgebra; let f : L →ₐ[K] A := IsAlgClosed.lift; ⟨f, f.commutes⟩
  algebraize [j, j.comp (algebraMap k L)]
  let F : L →ₐ[k] A := ⟨f, fun x => (hf (algebraMap k K x)).trans (congrArg (· x) h).symm⟩
  exact ⟨F.restrictNormal' L, fun x => ((F.restrictNormal_commutes L x).trans (hf x)).symm⟩

theorem exists_galois_extending_embedding {F : PField p} (σ : Emb p F) : ∃ s : PadicAbsoluteGaloisGroup₂ p, σ = s.toAlgHom.comp F.val :=
  (exists_aut F (.id _) σ.toRingHom σ.comp_algebraMap.symm).imp fun _ h => AlgHom.ext h

variable (p) in
theorem eps_char (G) : Z.IsChar G {v | v.char = p} (ArtinGalois.Z.eps p) := by
  have e : ArtinGalois.Z.eps p = fun g => algebraMap ℚ_[p] ℂ_[p] (Cheb.padicCyclotomicCharacter₂ p g).1 := rfl
  exact ⟨((continuous_algebraMap _ _).comp (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p])).comp (cyclotomicCharacter.continuous p ℚ Qb)))).continuousOn,
    by simp [e], by simp [e], fun v h i _ k => by simp [e, Cheb.padicCyclotomicCharacter_inertia h k]⟩

theorem eps_frob {q w φ} (u : Under K q w) (ne : q.char ≠ p) (h : Z.IsFrob K.fixingSubgroup q φ) : ArtinGalois.Z.eps p φ = (Ideal.absNorm w.asIdeal : ℂ_[p])⁻¹ := by
  obtain ⟨-, ψ, a, b⟩ := h
  have b := Cheb.padicCyclotomicCharacter_inertia ne b
  rw [map_mul, map_inv, inv_mul_eq_one, map_pow] at b
  have : (Cheb.padicCyclotomicCharacter₂ p φ : ℤ_[p]) * Ideal.absNorm w.asIdeal = 1 := by
    rw [← b, ← under_iff.1 u, C.Zeta.FunctionalEquation₂.absNorm_eq]
    push_cast; rw [← mul_pow, Cheb.padicCyclotomicCharacter_frobenius ne a, one_pow]
  exact eq_inv_of_mul_eq_one_left (a := algebraMap ℚ_[p] ℂ_[p] (Cheb.padicCyclotomicCharacter₂ p φ).1) (by simpa using congrArg (fun x : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] x) this)

instance (B : Base p) : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩

theorem cc_unr {B : Base p} {f ω v} (cc : Fam.IsCC B f ω) (al : Fam.HasWt B f.G ω 0) (hv : v.char ≠ p) (u : f.Unr v) :
    ∀ φ, Z.IsFrob f.G v φ → ω φ = -(f.H B.ι v).coeff f.N := by
  obtain ⟨V, hV, u⟩ := u
  obtain ⟨a, b⟩ := Z.Form.CentralCharacterDeterminant.at_place (B := B.toZ) al cc.2 hV
  refine b hv (by simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, u.1, u.2]) fun i g h => ?_
  obtain ⟨w, d, e⟩ := a i g h
  have : V.ρ w = 1 := Matrix.ext_iff_mulVec.2 fun y => (Z.Form.FC.mem_inv.1 (u.2.ge trivial) w d).trans (Matrix.one_mulVec y).symm
  simp [e, this]

open Polynomial in
theorem hstar_eq (ι : ℂ →+* ℂ_[p]) (w : RamanujanSelberg.Pl K) {H : ℂ[X]} {G : ℂ_[p][X]} {c : ℂ_[p]} {N} (e : H.map ι = G.comp (.C c * X)) (c0 : c ≠ 0) (d : G.natDegree = N) :
    ι (DualHeckeEulerFactor w H) = G.eval (Ideal.absNorm w.asIdeal * c) / Ideal.absNorm w.asIdeal ^ N / (G.coeff N * c ^ N) := by
  have N0 : (Ideal.absNorm w.asIdeal : ℂ) ≠ 0 := by simp [Ideal.absNorm_eq_zero_iff, w.ne_bot]
  have := invertibleOfNonzero N0
  have k := eval₂_reverse_mul_pow (.id ℂ) (Ideal.absNorm w.asIdeal : ℂ) H
  have d : H.natDegree = N := by rw [← natDegree_map ι, e, natDegree_comp, d, natDegree_C_mul_X _ c0, mul_one]
  rw [invOf_eq_inv, eval₂_id, eval₂_id, ← eq_div_iff (pow_ne_zero _ N0)] at k
  rw [DualHeckeEulerFactor, k, leadingCoeff, d, map_div₀, map_div₀, ← coeff_map, ← eval_natCast_map, e]
  simp [mul_comm c]
end ArtinSoluble.L.Op.CentralCharacterReciprocity
