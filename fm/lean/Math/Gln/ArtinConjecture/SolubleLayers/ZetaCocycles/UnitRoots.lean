import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Tame
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
noncomputable section
namespace ArtinSoluble.Z

namespace UnitRootScaling
variable {p : ℕ} [Fact p.Prime] {B : Base p} {π : Form} {v : QPlace}

section
open MvPolynomial Classical
def scale₃ {ι : Type} [DecidableEq ι] (i₀ : ι) (c : ℚ) : ι → MvPolynomial ι ℚ :=
  fun i => if i = i₀ then C c * X i else X i
lemma aeval_scale_comp_eq_id {ι : Type} [DecidableEq ι] (i₀ : ι) (c d : ℚ) (h : c * d = 1) :
    (aeval (scale₃ i₀ c)).comp (aeval (scale₃ i₀ d)) = AlgHom.id ℚ (MvPolynomial ι ℚ) := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    simp [scale₃, ← mul_assoc, ← C_mul, mul_comm d c, h]
  · simp [scale₃, hi]
def scaleVariableEquiv {ι : Type} [DecidableEq ι] (i₀ : ι) (c : ℚ) (h : c ≠ 0) : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ :=
  AlgEquiv.ofAlgHom (aeval (scale₃ i₀ c)) (aeval (scale₃ i₀ c⁻¹)) (aeval_scale_comp_eq_id _ _ _ (mul_inv_cancel₀ h))
    (aeval_scale_comp_eq_id _ _ _ (inv_mul_cancel₀ h))

theorem aut_scale (A : ℂ) (hA : Transcendental ℚ A) (c : ℚ) (hc : c ≠ 0) :
    ∃ τ : ℂ ≃+* ℂ, τ A = c * A := by
  classical
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := {A})
    ((algebraicIndependent_unique_type_iff (ι := ({A} : Set ℂ))).2 hA)
  have hi := hb.1
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ))) ℂ := hb.isAlgebraic
  have : IsAlgClosure (Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ))) ℂ := ⟨inferInstance, inferInstance⟩
  let i₀ : t := ⟨A, ht rfl⟩
  let φ := ((hi.aevalEquiv.symm.trans (scaleVariableEquiv i₀ c hc)).trans hi.aevalEquiv).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ φ, ?_⟩
  have e : algebraMap _ ℂ (hi.aevalEquiv (X i₀)) = A := by
    rw [hi.algebraMap_aevalEquiv]; simp [i₀]
  conv_lhs => rw [← e]
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  have : φ (hi.aevalEquiv (X i₀)) = hi.aevalEquiv (C c * X i₀) := by
    simp [φ, scaleVariableEquiv, scale₃]
  rw [this, hi.algebraMap_aevalEquiv]
  simp [i₀]

theorem norm_char {G : Subgroup GQ} (cl : IsClosed (G : Set GQ)) {S} {χ : GQ → ℂ_[p]} (c : Z.IsChar G S χ) {g} (h : g ∈ G) : ‖χ g‖ = 1 := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 cl.isCompact
  let f : G →* ℂ_[p] := ⟨⟨(χ ·), c.one⟩, fun a b => c.mul _ a.2 _ b.2⟩
  obtain ⟨M, hM⟩ := cl.isCompact.exists_bound_of_continuousOn c.cont
  have le (g) : ‖f g‖ ≤ 1 := not_lt.1 fun h => (pow_unbounded_of_one_lt M h).elim fun n h => h.not_ge (by rw [← norm_pow, ← map_pow]; exact hM _ (g ^ n).2)
  refine (le ⟨g, h⟩).antisymm (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (le ⟨g, h⟩⁻¹)))
  rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]

end
open Polynomial Matrix

theorem eigen_le {O : Subring ℂ_[p]} (hO : ∀ x ∈ O, ‖x‖ ≤ 1) {R n : Type} [CommRing R] [Algebra O R] [Module.Finite O R] [Fintype n] [DecidableEq n]
    (y : R →ₐ[O] ℂ_[p]) (T : Matrix n n R) (W : Submodule ℂ_[p] (n → ℂ_[p])) (st : ∀ x ∈ W, T.map y *ᵥ x ∈ W) {c : ℂ_[p]} {x} {k : ℕ}
    (out : x ∉ W) (h : (T.map y - c • 1) ^ k *ᵥ x ∈ W) : ‖c‖ ≤ 1 := by
  have : Module.Finite O (Matrix n n R) := .trans R _
  obtain ⟨P, m, e : aeval (T.map y) P = 0⟩ := (IsIntegral.of_finite O T).map y.mapMatrix
  have root : aeval c P = 0 := by
    by_contra ne
    obtain ⟨a, b, q⟩ := ((irreducible_X_sub_C c).coprime_iff_not_dvd (n := P.map (algebraMap _ _)) |>.2 (by simpa [dvd_iff_isRoot] using ne)).pow_left (m := k)
    replace q : aeval (T.map y) a * (T.map y - c • 1) ^ k = 1 := by simpa [e, Algebra.algebraMap_eq_smul_one] using congrArg (aeval (T.map y)) q
    have := aeval_apply_smul_mem_of_le_comap h a (toLinAlgEquiv' (T.map y)) st
    rw [aeval_algHom_apply, toLinAlgEquiv'_apply, mulVec_mulVec, q, one_mulVec] at this
    exact out this
  let V := NormedField.valuation (K := ℂ_[p])
  exact (Valuation.integer.integers V).mem_of_integral (x := c) ⟨P.map (Subring.inclusion (T := V.integer) hO), m.map _, (eval₂_map ..).trans root⟩

theorem exists_strictAnti_hasWeights (π : Form) : ∃ k : _ → Fin π.N → ℤ, (∀ σ, StrictAnti (k σ)) ∧ ArtinGalois.Z.HasWeights₂ π π.K k := by
  have c : ∀ σ, (π.weights σ).card = π.N := (C.Zeta.emb_onto π.K).forall.2 (PartialLFunctionIdentity.card_wt π)
  refine ⟨fun σ => Finset.orderEmbOfFin _ (c σ) ∘ Fin.rev, fun σ => (OrderEmbedding.strictMono _).comp_strictAnti Fin.rev_strictAnti, rfl, rfl, fun g => ?_⟩
  rw [← Finset.image_image, Finset.image_univ_of_surjective Fin.rev_surjective, Finset.image_orderEmbOfFin_univ]; rfl

theorem exists_ring (ι : ℂ →+* ℂ_[p]) (K : Type) [Field K] [NumberField K] : ∃ O : Subring ℂ_[p], ArtinGalois.Z.IsO O ∧
    ∀ s : ℂ_[p] ≃+* ℂ_[p], (∀ x ∈ O, s x = x) → ∀ σ τ : K →+* ℂ, (∀ x, ι (τ x) = s (ι (σ x))) → τ = σ := by
  have b := Field.powerBasisOfFiniteOfSeparable ℚ K
  obtain ⟨E, fin, m⟩ : ∃ E : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] E ∧ Set.range (fun σ : K →+* ℂ => ι (σ b.gen)) ⊆ E :=
    ⟨_, IntermediateField.finiteDimensional_adjoin (S := Set.range fun σ : K →+* ℂ => ι (σ b.gen))
      (Set.forall_mem_range.2 fun σ => (b.isIntegral_gen.map (ι.comp σ).toRatAlgHom).tower_top), IntermediateField.subset_adjoin ..⟩
  refine ⟨E.toSubring ⊓ (NormedField.valuation (K := ℂ_[p])).integer, ⟨E, fin, fun _ => .rfl⟩, fun s h σ τ e => ?_⟩
  have (x) (m : x ∈ E) : s x = x := (le_total ‖x‖ 1).elim (fun l => h x ⟨m, l⟩) fun l => by
    simpa using h x⁻¹ ⟨E.inv_mem m, (norm_inv x).trans_le (inv_le_one_of_one_le₀ l)⟩
  exact congrArg AlgHom.toRingHom (b.algHom_ext (f := τ.toRatAlgHom) (g := σ.toRatAlgHom) (ι.injective ((e _).trans (this _ (m ⟨σ, rfl⟩)))))

theorem norm_coeff_le_one_of_occurs {G : ArtinGalois.Z.Geo B true ∅} {D : ArtinGalois.Z.Lev G} {y} (h : D.OccursInComplex (.id _) y π) (hv : v.char ≠ p) (out : v ∉ G.S) {j} (le : j ≤ π.N) :
    ‖(π.H B.ι v).coeff j‖ ≤ 1 := by
  obtain ⟨pt, has, x, m, ne⟩ := h
  obtain ⟨n, e⟩ := m.2 v out (C.Zeta.pl G.K v) rfl j le
  obtain ⟨_, -, -, H⟩ := D.summ
  obtain ⟨-, t, -, ht, -⟩ := H (C.Zeta.pl G.K v) (fun ⟨u, m, e⟩ => by
    obtain ⟨g, h, rfl⟩ := (C.Zeta.place_eq_iff_exists_smul G.K).1 (IsDedekindDomain.HeightOneSpectrum.ext (x := C.Zeta.pl G.K u) (y := C.Zeta.pl G.K v) e.symm)
    exact out (G.mod.finS.stable g h u m)) j (has.1.2.1 ▸ le)
  have := Module.Finite.of_basis D.b
  have st : ∀ q, ∀ x ∈ D.C.Bd y q, (D.Tm (C.Zeta.pl G.K v) j q).map y *ᵥ x ∈ D.C.Bd y q := by
    generalize D.Tm _ j = T at ht
    rintro (_ | q)
    · simp [ArtinGalois.Z.MatrixComplex₂.Bd]
    rintro _ ⟨x, rfl⟩
    have : D.C.d q * T q = T (q + 1) * D.C.d q := ext_iff_mulVec.2 fun z => by
      have := t.comm q (q + 1)
      rw [show D.C.cc.d q (q + 1) = ModuleCat.ofHom (D.C.d q).mulVecLin by simp [ArtinGalois.Z.MatrixComplex₂.cc]] at this
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← ht q z, ← ht (q + 1) (D.C.d q *ᵥ z)]
      exact congrArg (·.hom z) this
    exact ⟨(T q).map y *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, this]⟩
  have one : ‖(v.char : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out v.char_prime).2 hv.symm
  simpa [C.Zeta.FunctionalEquation₂.absNorm_eq, one] using eigen_le (O := G.O) (G.isO.elim fun _ h x m => ((h.2 x).1 m).2) ⟨y, pt⟩ _ _ (st G.q) ne e

section
variable (iso : ∀ z : ℂ_[p], z ∈ B.ι.range ↔ ∃ x : PadicAlgCl p, z = x) (le : π.G ≤ B.E) (hv : v.char ≠ p) (h : π.Unr v)
include iso le hv h

end

theorem spec_diag {n : ℕ} {ι : ℂ →+* ℂ_[p]} {A : Matrix (Fin n) (Fin n) ℂ} {d} (e : A.map ι = diagonal d) (z) : A.charpoly.eval z = 0 ↔ ∃ j, ι z = d j := by
  rw [← map_eq_zero ι, ← eval_map_apply, ← charpoly_map, e, charpoly_diagonal]
  simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

end UnitRootScaling
end ArtinSoluble.Z
