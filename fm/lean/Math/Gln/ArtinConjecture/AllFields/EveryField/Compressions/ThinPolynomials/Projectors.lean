import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOneElements
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open IsLocalRing RankInduction₂ CategoryTheory
variable {U R R' k : Type} [CommRing U] [CommRing R] [CommRing R'] [Field k]

section
variable {Ω : Type*} [Ring Ω] (P : Subring Ω)
def toPoly (e : Ω →₀ R) : MonoidAlgebra R P := .ofCoeff (e.subtypeDomain (· ∈ P))
theorem toPoly_map (φ : R →+* R') (e : Ω →₀ R) : toPoly P (e.mapRange φ φ.map_zero) = mp φ (toPoly P e) := by ext; simp [toPoly]

theorem proj_akin {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} {op : Ω → (Y ⟶ Y)} (hom : ∃ ρ : Ω →+* End Y, ⇑ρ = op) {e : Ω →₀ R} (su : ∀ T ∈ e.support, T ∈ P) {v v' : Ω → R}
    (h : ∃ c : Vec Y j, c.IsProj (Finsupp.linearCombination R op e) ∧ ∀ T, c.val (op T) = v T) (h' : ∃ c : Vec Y j, ∀ T, c.val (op T) = v' T) :
    ev (fun T : P => v T.1) (toPoly P e) = 1 ∧ (IsUnit (ev (fun T : P => v' T.1) (toPoly P e)) → Akin (ev fun T : P => v' T.1) (ev fun T : P => v T.1)) := by
  obtain ⟨ρ, rfl⟩ := hom
  obtain ⟨c, pr, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : MonoidAlgebra R P →ₐ[R] End Y, ∀ F, Φ F = F.coeff.sum fun T a => a • ρ T.1 :=
    ⟨MonoidAlgebra.lift R _ _ (ρ.comp P.subtype).toMonoidHom, fun F => MonoidAlgebra.lift_apply _ F⟩
  have key {c : Vec Y j} {v : Ω → R} (h : ∀ T, c.val (ρ T) = v T) (F) : ev (fun T : P => v T.1) F = c.val (Φ F) := by
    rw [hΦ]
    exact .symm <| (map_finsuppSum (ThetaCoefficients.matrixCoeffLinearMap c) _ _).trans <| Finsupp.sum_congr fun T _ => ((ThetaCoefficients.matrixCoeffLinearMap c).map_smul _ _).trans (congrArg _ (h _))
  replace pr : c.IsProj (Φ (toPoly P e)) := by
    rw [(hΦ (toPoly P e)).trans (Finsupp.sum_subtypeDomain_index (h := fun T a => a • ρ T) su : (toPoly P e).coeff.sum _ = _)]; exact pr
  refine ⟨by rw [key h]; exact (InductionComplexes.proj_pair pr c.cyc c.cocyc).trans (by rw [c.one, mul_one]), fun u => ?_⟩
  obtain ⟨a, ha⟩ := u.exists_left_inv
  refine ⟨a • toPoly P e, toPoly P e, fun T => ?_⟩
  rw [key h', show c'.val _ = _ from InductionComplexes.proj_pair pr c'.cyc c'.cocyc] at ha
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, key h, key h', map_mul, map_mul, End.mul_def, End.mul_def, ThetaCoefficients.val_outer pr, smul_eq_mul, ← mul_assoc, ha, one_mul]
end

variable {P : Type*} [Monoid P]
theorem frac_ev {g : U →+* R} {y : U →+* k} {v : P → R} {v' : P → k} (h : ∀ T, ∃ a c, y c ≠ 0 ∧ g c * v T = g a ∧ y c * v' T = y a) (G) :
    ∃ a c, y c ≠ 0 ∧ g c * ev v (mp g G) = g a ∧ y c * ev v' (mp y G) = y a := by
  induction G using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 1, by simp⟩
  | add _ _ i j =>
    obtain ⟨⟨a, c, n, e, f⟩, a', c', n', e', f'⟩ := And.intro i j
    refine ⟨a * c' + a' * c, c * c', by simp [n, n'], ?_, ?_⟩ <;> simp only [map_add, map_mul, ← e, ← e', ← f, ← f'] <;> ring
  | single T r =>
    obtain ⟨a, c, n, e, f⟩ := h T
    refine ⟨r * a, c, n, ?_, ?_⟩ <;> simp only [mp_single, ev_single, map_mul, ← e, ← f] <;> ring

theorem frac_move {g : U →+* R} {y : U →+* k} {s t} (h : ∃ a c, y c ≠ 0 ∧ g c * s = g a ∧ y c * t = y a) (l : ∀ a, g a = 0 → y a = 0) {u v} (e : g u * s = g v) : y u * t = y v := by
  obtain ⟨a, c, n, i, j⟩ := h
  have := l (u * a - c * v) (by simp only [map_sub, map_mul, ← i, ← e]; ring)
  simp only [map_sub, map_mul, ← j] at this
  exact mul_left_cancel₀ n (by linear_combination this)

variable [IsLocalRing R]
theorem unit_push [IsLocalRing R'] (φ : R →+* R') {v : P → R} {v' : P → R'}
    (h : ∀ T, ∃ a c, IsUnit c ∧ residue R c * residue R (v T) = residue R a ∧ residue R' (φ c) * residue R' (v' T) = residue R' (φ a)) {G} (u : IsUnit (ev v G)) :
    IsUnit (ev v' (mp φ G)) := by
  have this (T) : ∃ t, residue R (v T) = residue R t ∧ residue R' (v' T) = residue R' (φ t) := by
    obtain ⟨a, c, u, e, f⟩ := h T
    obtain ⟨t, rfl⟩ := u.dvd (a := a)
    simp only [map_mul] at e f
    exact ⟨t, (u.map _).mul_left_cancel e, ((u.map _).map _).mul_left_cancel f⟩
  choose t e f using this
  refine .of_map (residue R') _ ?_
  rw [← ev_mp, show residue R' ∘ v' = residue R' ∘ φ ∘ t from funext f, ev_mp, ev_mp]
  refine .map _ (.map _ (.of_map (residue R) _ ?_))
  rw [← ev_mp, ← show residue R ∘ v = residue R ∘ t from funext e, ev_mp]; exact u.map _

theorem exists_image {𝔭 : Ideal U} (q : 𝔭.IsPrime) (x : U →+* R) (le : (maximalIdeal R).comap x ≤ 𝔭) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsLocalRing Λ) (z : U →+* Λ) (i : Λ →+* R), Function.Injective i ∧ i.comp z = x ∧ (maximalIdeal Λ).comap z = 𝔭 ∧
      (∀ t, ∃ a, ∃ c ∉ 𝔭, z c * t = z a) ∧ ∀ {R' : Type} [CommRing R'] [IsLocalRing R'] (x' : U →+* R'), (maximalIdeal R').comap x' ≤ 𝔭 →
        RingHom.ker x ≤ RingHom.ker x' → ∃ i' : Λ →+* R', i'.comp z = x' := by
  have ex {R : Type} [CommRing R] [IsLocalRing R] (x : U →+* R) (le : (maximalIdeal R).comap x ≤ 𝔭) : ∃ f : Localization.AtPrime 𝔭 →+* R, f.comp (algebraMap U _) = x :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := x) fun c => not_not.1 fun n => c.2 (le n), IsLocalization.lift_comp _⟩
  obtain ⟨f, rfl⟩ := ex x le
  have := f.kerLift.domain_nontrivial
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := RingHom.ker f))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := RingHom.ker f))
  refine ⟨_ ⧸ RingHom.ker f, inferInstance, inferInstance, (Ideal.Quotient.mk _).comp (algebraMap U _), f.kerLift, f.kerLift_injective, rfl, ?_, fun t => ?_, fun x' l k => ?_⟩
  · rw [← Ideal.comap_comap, maximalIdeal_comap]; exact Localization.AtPrime.under_maximalIdeal
  · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨⟨a, c⟩, e⟩ := IsLocalization.surj 𝔭.primeCompl t
    exact ⟨a, c, c.2, congrArg (Ideal.Quotient.mk _) ((mul_comm _ _).trans e)⟩
  · obtain ⟨f', rfl⟩ := ex x' l
    refine ⟨Ideal.Quotient.lift _ f' fun t m => ?_, rfl⟩
    exact (IsLocalization.orderEmbedding 𝔭.primeCompl (Localization.AtPrime 𝔭)).le_iff_le (a := RingHom.ker f) (b := RingHom.ker f') |>.1 k m

end ArtinAllFields.EF.Rat.ThinPolynomials
