import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.CosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
set_option autoImplicit false
open scoped Classical
open IsDedekindDomain NumberField
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetLeftReps

section emb
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {n : ℕ}

abbrev ev (u : HeightOneSpectrum (𝓞 K)) : FiniteAdeleRing (𝓞 K) K →+* u.adicCompletion K :=
  RestrictedProduct.evalRingHom _ u

lemma finiteAdele_ext_of_eval {x y : FiniteAdeleRing (𝓞 K) K} (h : ∀ u, ev u x = ev u y) : x = y :=
  Subtype.ext (funext h)

def adelicMatrixAtPlace₃ (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K) :=
  fun i j => RestrictedProduct.mk (Function.update (fun u : HeightOneSpectrum (𝓞 K) =>
    (1 : Matrix (Fin n) (Fin n) (u.adicCompletion K)) i j) v (M i j)) (by
      apply Filter.eventually_cofinite.2
      apply (Set.finite_singleton v).subset
      intro u hu
      by_contra h
      apply hu
      show _ ∈ (u.adicCompletionIntegers K : Set (u.adicCompletion K))
      rw [Function.update_of_ne h, Matrix.one_apply, SetLike.mem_coe]
      split_ifs
      · exact one_mem _
      · exact zero_mem _)

variable {v}
lemma adelicMatrixAtPlace_map_eval_self (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) : (adelicMatrixAtPlace₃ v M).map (ev v) = M :=
  Matrix.ext fun i j => by
    show Function.update (fun u : HeightOneSpectrum (𝓞 K) => (1 : Matrix (Fin n) (Fin n) (u.adicCompletion K)) i j)
      v (M i j) v = M i j
    rw [Function.update_self]

lemma adelicMatrixAtPlace_map_eval_of_ne {u : HeightOneSpectrum (𝓞 K)} (hu : u ≠ v) (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    (adelicMatrixAtPlace₃ v M).map (ev u) = 1 :=
  Matrix.ext fun i j => by
    show Function.update (fun u : HeightOneSpectrum (𝓞 K) => (1 : Matrix (Fin n) (Fin n) (u.adicCompletion K)) i j)
      v (M i j) u = (1 : Matrix (Fin n) (Fin n) (u.adicCompletion K)) i j
    rw [Function.update_of_ne hu]

lemma mat_ext {A A' : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)} (h : ∀ u, A.map (ev u) = A'.map (ev u)) :
    A = A' :=
  Matrix.ext fun i j => finiteAdele_ext_of_eval fun u => congrFun (congrFun (h u) i) j

variable (v n)
def phiHom : Matrix (Fin n) (Fin n) (v.adicCompletion K) →* Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K) where
  toFun := adelicMatrixAtPlace₃ v
  map_one' := mat_ext fun u => by
    by_cases h : u = v
    · subst h; rw [adelicMatrixAtPlace_map_eval_self, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [adelicMatrixAtPlace_map_eval_of_ne h, Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' M M' := mat_ext fun u => by
    rw [Matrix.map_mul]
    by_cases h : u = v
    · subst h; simp only [adelicMatrixAtPlace_map_eval_self]
    · simp only [adelicMatrixAtPlace_map_eval_of_ne h, mul_one]

def loc : GL (Fin n) (v.adicCompletion K) →* GL (Fin n) (FiniteAdeleRing (𝓞 K) K) := Units.map (phiHom v n)

variable {v n}
lemma loc_map_self (h : GL (Fin n) (v.adicCompletion K)) : Matrix.GeneralLinearGroup.map (ev v) (loc v n h) = h :=
  Units.ext (adelicMatrixAtPlace_map_eval_self h.val)

lemma loc_map_ne {u : HeightOneSpectrum (𝓞 K)} (hu : u ≠ v) (h : GL (Fin n) (v.adicCompletion K)) :
    Matrix.GeneralLinearGroup.map (ev u) (loc v n h) = 1 :=
  Units.ext (adelicMatrixAtPlace_map_eval_of_ne hu h.val)
end emb

open ArtinGalois.Fam
section glob
variable {B : Base} {D : Datum B}

lemma localComponent_loc_self (w : RamanujanSelberg.Pl D.K) (h : GL (Fin D.N) (w.adicCompletion D.K)) : atW D w (loc w D.N h) = h :=
  loc_map_self h

lemma localComponent_loc_of_ne {w u : RamanujanSelberg.Pl D.K} (hu : u ≠ w) (h : GL (Fin D.N) (w.adicCompletion D.K)) : atW D u (loc w D.N h) = 1 :=
  loc_map_ne hu h

lemma adelicGroup_ext_localComponent {x y : FiniteAdelicGL₁₁ D} (h : ∀ u, atW D u x = atW D u y) : x = y :=
  Units.ext (mat_ext fun u => congrArg Units.val (h u))

lemma loc_inj (w : RamanujanSelberg.Pl D.K) : Function.Injective (loc w D.N) := fun a b h => by
  have := congrArg (atW D w) h
  rwa [localComponent_loc_self, localComponent_loc_self] at this

lemma comm_loc {w : RamanujanSelberg.Pl D.K} {a b : FiniteAdelicGL₁₁ D} (ha : atW D w a = 1) (hb : ∀ u, u ≠ w → atW D u b = 1) :
    a * b = b * a := adelicGroup_ext_localComponent fun u => by
  rw [map_mul, map_mul]
  by_cases h : u = w
  · subst h; rw [ha, one_mul, mul_one]
  · rw [hb u h, one_mul, mul_one]

lemma central_loc {w : RamanujanSelberg.Pl D.K} (c : w.adicCompletion D.K) (t0 : GL (Fin D.N) (w.adicCompletion D.K))
    (ht : t0.val = Matrix.diagonal fun _ => c) (g : FiniteAdelicGL₁₁ D) : loc w D.N t0 * g = g * loc w D.N t0 := adelicGroup_ext_localComponent fun u => by
  rw [map_mul, map_mul]
  by_cases h : u = w
  · subst h
    rw [localComponent_loc_self]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ht]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  · rw [localComponent_loc_of_ne h, one_mul, mul_one]

lemma mem_integralPoints_iff_mem_integralGeneralLinear {w : RamanujanSelberg.Pl D.K} (k : GL (Fin D.N) (w.adicCompletion D.K)) : k ∈ IntegralGeneralLinear₃ D w ↔ k ∈ IntegralGeneralLinear₄ w D.N := by
  change _ ↔ (∀ i j, k.val i j ∈ w.adicCompletionIntegers D.K) ∧ ∀ i j, (k⁻¹).val i j ∈ w.adicCompletionIntegers D.K
  simp only [IntegralGeneralLinear₃, Set.mem_setOf_eq, HeightOneSpectrum.mem_adicCompletionIntegers]

section triv
variable {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
include hw

lemma loc_mem_U {k : GL (Fin D.N) (w.adicCompletion D.K)} (hk : k ∈ IntegralGeneralLinear₄ w D.N) : loc w D.N k ∈ LevelSubgroup D n cc :=
  ArtinGaloisProofs.DoubleCosetSumOperator.mem_LevelSubgroup_of_loc hw cc (fun w' h => localComponent_loc_of_ne h k) ((mem_integralPoints_iff_mem_integralGeneralLinear _).2 (by rw [localComponent_loc_self]; exact hk))

lemma localComponent_mem_integralGeneralLinear_of_level {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) : atW D w u ∈ IntegralGeneralLinear₄ w D.N := by
  have hle : LevelSubgroup D n cc ≤ (IntegralGeneralLinear₄ w D.N).comap (atW D w) := by
    apply (Subgroup.closure_le _).2
    intro g hg
    refine (mem_integralPoints_iff_mem_integralGeneralLinear _).1 ((hg w).2.2.2 ?_)
    rintro ⟨v, hv, hov⟩
    apply hw
    refine ⟨v, ?_, hov⟩
    rcases hv with (h | h) | h
    · exact Or.inl h
    · exact Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub h)
    · exact Or.inr h
  exact hle hu

lemma loc_mem_U_iff (k : GL (Fin D.N) (w.adicCompletion D.K)) : loc w D.N k ∈ LevelSubgroup D n cc ↔ k ∈ IntegralGeneralLinear₄ w D.N :=
  ⟨fun h => by have := localComponent_mem_integralGeneralLinear_of_level hw h; rwa [localComponent_loc_self] at this, loc_mem_U hw⟩

theorem glob_reps (t0 : GL (Fin D.N) (w.adicCompletion D.K)) {R : Finset (GL (Fin D.N) (w.adicCompletion D.K))}
    (hR : IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w D.N) t0 R) (hRt : ∀ x ∈ R, x * t0⁻¹ ∈ IntegralGeneralLinear₄ w D.N) :
    IsReps D (LevelSubgroup D n cc) (loc w D.N t0) (R.image (loc w D.N)) ∧
    ∀ x ∈ R.image (loc w D.N), x * (loc w D.N t0)⁻¹ ∈ LevelSubgroup D n cc ∧ x * (loc w D.N t0)⁻¹ ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, hk, k', hk', rfl⟩ := hR.1 y hy
    exact ⟨loc w D.N k, loc_mem_U hw hk, loc w D.N k', loc_mem_U hw hk', by rw [map_mul, map_mul]⟩
  · rintro y ⟨u, hu, u', hu', rfl⟩
    have ha := localComponent_mem_integralGeneralLinear_of_level hw hu
    set a := atW D w u
    set r := (loc w D.N a)⁻¹ * u with hr
    have hrU : r ∈ LevelSubgroup D n cc := mul_mem (inv_mem (loc_mem_U hw ha)) hu
    have hr1 : atW D w r = 1 := by rw [hr, map_mul, map_inv, localComponent_loc_self, inv_mul_cancel]
    have hrc : r * loc w D.N t0 = loc w D.N t0 * r := comm_loc hr1 fun u h => localComponent_loc_of_ne h t0
    have hy : u * loc w D.N t0 * u' = loc w D.N a * loc w D.N t0 * (r * u') := by
      have : u = loc w D.N a * r := by rw [hr, mul_inv_cancel_left]
      rw [this, mul_assoc (loc w D.N a) r, hrc]; group
    have claim : ∀ z, (loc w D.N z)⁻¹ * (u * loc w D.N t0 * u') ∈ LevelSubgroup D n cc ↔ z⁻¹ * (a * t0) ∈ IntegralGeneralLinear₄ w D.N := by
      intro z
      rw [hy, ← loc_mem_U_iff hw]
      have e : (loc w D.N z)⁻¹ * (loc w D.N a * loc w D.N t0 * (r * u')) = loc w D.N (z⁻¹ * (a * t0)) * (r * u') := by
        rw [map_mul, map_mul, map_inv]; group
      rw [e]
      exact Subgroup.mul_mem_cancel_right _ (mul_mem hrU hu')
    obtain ⟨z, ⟨hz, hz'⟩, huniq⟩ := hR.2 (a * t0) ⟨a, ha, 1, one_mem _, by rw [mul_one]⟩
    refine ⟨loc w D.N z, ⟨Finset.mem_image_of_mem _ hz, (claim z).2 hz'⟩, ?_⟩
    rintro x ⟨hx, hx'⟩
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.1 hx
    rw [huniq z1 ⟨hz1, (claim z1).1 hx'⟩]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [← map_inv, ← map_mul]
    exact ⟨loc_mem_U hw (hRt y hy), ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 fun w' h => localComponent_loc_of_ne h _⟩

end triv

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem doubleCosetOperator_apply_eq_sum_of_trivial_action {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {ψ : FuR D U ρ ⟶ FuR D U ρ}
    (hψ : IsDoubleCosetOperatorOnReps D U ρ t LinearMap.id ψ) {Rs : Finset (FiniteAdelicGL₁₁ D)} (hRs : IsReps D U t Rs)
    (hU : ∀ x ∈ Rs, x * t⁻¹ ∈ U) (N : Subgroup (FiniteAdelicGL₁₁ D)) (hN : ∀ x ∈ Rs, x * t⁻¹ ∈ N)
    (hρ : ∀ u : U, u.1 ∈ N → ρ u = 1) (f : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, f.1 (g * x) := by
  rw [hψ Rs hRs hU f g]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos (hU x hx), hρ ⟨_, hU x hx⟩ (hN x hx)]
  rfl

end glob
end ArtinGaloisProofs.DoubleCosetLeftReps
