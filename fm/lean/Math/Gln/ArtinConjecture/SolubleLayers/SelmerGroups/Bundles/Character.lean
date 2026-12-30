import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.SahLemma
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.MatRep.SelmerDeterminantNonvanishing
open Iwasawa Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {F G G' : Type} [Field F] [CharP F p] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {K : LimitField p} {E : ImagQuad p} {S T Z X : Set (Place p)}
  {ω : K.toSubgroup →* Fˣ} {a : K.toSubgroup →ₜ* G}
set_option linter.unusedSectionVars false

variable (ω a) in
def U : MatRep K.toSubgroup Unit (Iwasawa F G) :=
  ofChar ((univChar F _).comp a.toMonoidHom * (Units.map (algebraMap F (Iwasawa F G)).toMonoidHom).comp ω)

@[simp] theorem U_apply (g i j) : U ω a g i j = Iwasawa.of F (a g) * algebraMap F _ (ω g) := by simp [U]

theorem U_map (φ : G →ₜ* G') : (U ω a).map (push F φ : Iwasawa F G →+* Iwasawa F G') = U ω (φ.comp a) := by
  ext g i j; simp

theorem isRep_U (hω : IsLocallyConstant ω) (hu : ∀ g ∈ inertiaOff K.toSubgroup S, ω g = 1) (π : Cl K.toSubgroup S →ₜ* G) :
    (U ω (π.comp (toCl _ S))).IsRep (Iwasawa F G) S := by
  refine .ofChar (PComplete.mem_maximalIdeal p _) ?_ fun g hg => ?_
  · have : IsCont (Iwasawa F G) fun x => (univChar F G x : Iwasawa F G) := isCont_char_iff.2 fun n => by
      obtain ⟨U, hU⟩ := adicCont_univChar G _ (PComplete.mem_maximalIdeal p F) n
      rw [maximalIdeal_eq]
      exact Filter.mem_of_superset U.mem_nhds_one hU
    exact (this.comp (π.comp (toCl _ S)).continuous).mul
      (.of_isLocallyConstant (hω.comp fun u => algebraMap F (Iwasawa F G) u))
  · have : toCl _ S g = 1 := by rw [← cl_coe, cl_eq_one_of_mem_I hg.choose_spec.1 hg.choose_spec.2]
    simp [this, hu g hg]

theorem of_mul_ne_one [IsMulTorsionFree G] {γ : G} (h : γ ≠ 1) (c : F) (_ : p.Prime := by exact Fact.out) :
    Iwasawa.of F γ * algebraMap F _ c ≠ 1 := fun e => by
  refine isPrimitive_aeval (A := F) (not_isOfFinOrder_of_isMulTorsionFree h) (P := 1 - .X * .C c)
    (Polynomial.map_ne_zero fun e => by simpa using congrArg (Polynomial.eval 0) e) ?_
  rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, e]; simp

theorem exists_form [IsMulTorsionFree G] {n : ℕ} (γ : Fin n → G) (h : ∀ i, γ i ≠ 1) :
    ∃ a : G →ₜ* Multiplicative ℤ_[p], ∀ i, a (γ i) ≠ 1 := by
  obtain ⟨m, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  have : (∏ i, ∑ j, MvPolynomial.X j * .C ((e (γ i)).toAdd j) : MvPolynomial (Fin m) ℤ_[p]) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ h0 => h i ((map_eq_one_iff e e.injective).1 (toAdd_eq_zero.1 (funext fun j => by
      simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single j 1)) h0)))
  obtain ⟨t, ht⟩ := not_forall.1 (MvPolynomial.funext_iff.not.1 this)
  simp only [map_prod, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at ht
  exact ⟨⟨.mk' (fun g => .ofAdd (t ⬝ᵥ (e g).toAdd)) (by simp),
    continuous_ofAdd.comp (continuous_const.dotProduct (continuous_toAdd.comp e.continuous))⟩,
    fun i => Finset.prod_ne_zero_iff.1 ht i (Finset.mem_univ _)⟩

section point
variable {A κ : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] {ρ : MatRep K.toSubgroup Unit κ}
  {H : Subgroup K.toSubgroup} {g z : K.toSubgroup}

theorem lin_eq (g : K.toSubgroup) (v) : ρ.lin g v = ρ g () () • v := by ext; simp [mulVec, dotProduct]

theorem isLineMat_unit {R : Type} [CommRing R] {τ φ : Matrix Unit Unit R} {x : R} (hτ : τ () () = 1 + x) (hφ : φ () () = 1) :
    IsLineMat τ φ 1 x 0 :=
  IsLineMat.of_diagonal (t := τ ()) (d := φ ()) () hτ (by simpa using hφ) (by simp)

theorem sah_of_ne_one (hc : ∀ x y : K.toSubgroup, x * y * x⁻¹ * y⁻¹ ∈ H) (h1 : ∀ γ ∈ H, ρ γ () () = 1) (hz : ρ z () () ≠ 1) :
    Density.SahLemmaHypotheses ρ.lin H := by
  refine ⟨⟨fun n hn g => by simpa using mul_mem (hc g n) hn⟩, fun γ hγ => LinearMap.ext fun v => ?_,
    eq_top_iff.2 fun f _ => ?_, z, hc z, Density.isUnit_sub_one_of_scalar (lin_eq z) hz⟩
  · rw [lin_eq, h1 γ hγ, one_smul]; rfl
  · rw [show f = f (Pi.single () 1) () • ρ.lin 1 by ext; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

theorem localInv_unit {v : Place p} (hv : ↑z ∈ v.D) (hz : ρ z () () ≠ 1) : localInv ρ.lin v = ⊥ :=
  eq_bot_iff.2 fun x hx => by_contra fun h0 => hz (smul_left_injective κ h0 (by simpa only [lin_eq, one_smul] using hx z hv))

theorem exists_lines (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hX : (Place.char '' X).Finite) (hρ : ρ.IsRep A S)
    (hH : IsDeepCoset S H g) (hc : ∀ x y : K.toSubgroup, x * y * x⁻¹ * y⁻¹ ∈ H) (h1 : ∀ γ ∈ H, ρ γ () () = 1)
    (hg : ρ g () () = 1) (hloc : ∀ v ∈ S, ∃ z : K.toSubgroup, ↑z ∈ v.D ∧ ρ z () () ≠ 1 ∧ ρ.tate A z () () ≠ 1) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ coset H g ∧ ∀ k : 𝔾 p, k • (Q i).w ∉ X) ∧
      ρ.Lined A E S (S \ E.P) Q (fun _ => 1) ∧ ρ.galVec A S (S \ E.P) Q (fun _ => 1) (Charts.sel Finset.univ) ≠ 0 := by
  obtain ⟨z, -, hz, hz'⟩ := hloc _ (hS.pPlaces_subset E.v_mem)
  have h := seesPairs_coset hp hρ hH (sah_of_ne_one hc h1 hz) (sah_of_ne_one hc (fun γ hγ => by
    simp [tate_apply, epsChar_eq_one (hH.eps_H γ hγ), h1 _ (inv_mem hγ)]) hz') (isLineMat_unit (by simp) hg)
  refine SeesPairs.exists_galVec_ne_zero (𝒞 := {q | q ∈ coset H g ∧ ∀ k : 𝔾 p, k • q.w ∉ X}) ?_ hp (.xi hK hS) hρ
    (fun v hv => (hloc v hv.1).elim fun _ e => localInv_unit e.1 e.2.1)
    fun v hv => (hloc v hv.1).elim fun _ e => localInv_unit e.1 e.2.2
  intro T hT hST c hc c' hc' n n'
  obtain ⟨q, a, b, d, e⟩ := h _ (hT.union ((isPrimeSet_primesOf ⊤ hX).mono le_top)) (hST.trans Set.subset_union_left)
    c hc c' hc' n n'
  exact ⟨q, ⟨a, fun k hk => d (.inr ⟨_, hk, k⁻¹, trivial, by simp⟩)⟩, b, fun x => d (.inl x), e⟩

variable {n : ℕ} {Q : Fin n → Marked p}

theorem add_primes (hL : ρ.Lined A E S (S \ E.P) Q fun _ => 1)
    (h0 : ρ.galVec A S (S \ E.P) Q (fun _ => 1) (Charts.sel Finset.univ) ≠ 0) (hT : IsPrimeSet K T)
    (hd : ∀ w ∈ T, w ∉ S ∪ primes K Q) (hφ : ∀ w ∈ T, ∀ φ : K.toSubgroup, w.IsFrob K φ → ρ φ () () ≠ 1) :
    ρ.Lined A E (S ∪ T) ((S ∪ T) \ E.P) Q (fun _ => 1) ∧
      ρ.galVec A (S ∪ T) ((S ∪ T) \ E.P) Q (fun _ => 1) (Charts.sel Finset.univ) ≠ 0 := by
  refine ⟨⟨hL.odd, .xi hL.bal.le (hL.bal.level.union hT), hL.rep.mono Set.subset_union_left,
    ⟨hL.new.deep, fun i h => h.elim (hL.new.not_mem i)
      fun e => hd _ e (.inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)), hL.new.inj⟩, hL.line⟩, ?_⟩
  obtain ⟨m, v, hv⟩ := hT.exists_reps
  choose φ h using fun i => Place.exists_isFrob K (v i)
  obtain ⟨u, hu⟩ := hL.galVec_union hT.stable hv (fun i => hd _ (hv.mem i)) (φ := fun i => ⟨φ i, (h i).1⟩) h
  have hP := E.P_subset.trans hL.bal.level.pPlaces_subset
  rw [show (S ∪ T) \ E.P = S \ E.P ∪ T by clear * - hd hP; grind, hu]
  refine mul_ne_zero u.ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) h0)
  simpa [sub_eq_zero] using (hφ _ (hv.mem i) ⟨φ i, (h i).1⟩ (h i)).symm

theorem Xi_ne_zero {B : Type} [CommRing B] [CA.IsCNL B] [IsDomain B] (hL : ρ.Lined A E S (S \ E.P) Q fun _ => 1)
    (h0 : ρ.galVec A S (S \ E.P) Q (fun _ => 1) (Charts.sel Finset.univ) ≠ 0) {r : MatRep K.toSubgroup Unit B}
    (hr : r.IsRep B (S ∪ primes K Q)) (j : B →+* A) [IsLocalHom j] (e : r.map ((algebraMap A κ).comp j) = ρ)
    (hτ : ∀ i, r (inK K (Q i).τ) () () ≠ 1) (hφ : ∀ i, r (inK K (Q i).φ) () () = 1) : r.SelmerDeterminant B E (S ∪ primes K Q) ≠ 0 := by
  let x : Fin n → B := fun i => r (inK K (Q i).τ) () () - 1
  have hℓ : ∀ i, IsLineMat (r (inK K (Q i).τ)) (r (inK K (Q i).φ)) 1 (x i) 0 := fun i => isLineMat_unit (by simp [x]) (hφ i)
  obtain ⟨M, hM⟩ := exists_isGalMat (ℓ := fun _ => 1) (Y := 0) hL.odd hL.bal hr hL.new hℓ
  have h1 := hM.selIdeal_eq hL.bal hr hL.new hℓ
  have h2 := hM.map hL.bal hr ((algebraMap A κ).comp j) j fun _ => rfl
  have hx : (algebraMap A κ).comp j ∘ x = 0 := funext fun i => by
    have := hL.rep.unr (inK K (Q i).τ) ⟨_, hL.new.not_mem i, by
      rw [inK_of_mem (hL.new.deep i).isTau.1.2]; exact (hL.new.deep i).isTau.1.1⟩
    simpa [x, ← e, sub_eq_zero] using congrFun₂ this () ()
  rw [e, hx, map_comp_zero, map_comp_one] at h2
  obtain ⟨u, hu⟩ := hL.galVec_eq h2
  have hP : ∀ w ∈ primes K.toSubgroup Q, w ∉ E.P := fun w hw h => by
    obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hw
    exact (hL.new.deep i).moving.not_mem_pPlaces (Place.smul_mem_pPlaces.1 (E.P_subset h))
  rw [show S \ E.P ∪ primes K Q = (S ∪ primes K Q) \ E.P by generalize primes K.toSubgroup Q = T at hP; clear * - hP; grind] at h1
  have h3 : _ = Ideal.span {r.SelmerDeterminant B E (S ∪ primes K Q)} :=
    Classical.epsilon_spec (p := fun ξ => r.selmerDetIdeal B (S ∪ primes K Q) ((S ∪ primes K Q) \ E.P) = Ideal.span {ξ}) ⟨_, h1⟩
  rw [← (Ideal.span_singleton_eq_span_singleton.1 (h1.symm.trans h3)).ne_zero_iff, M.form_eq,
    Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _) fun J _ hJ => by simp [hJ]]
  exact mul_ne_zero (fun e => h0 (by rw [hu, M.vec_map, e]; simp))
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hτ i)) (by simp))

end point

theorem ne_one [IsMulTorsionFree G] {g : K.toSubgroup} (h : a g ≠ 1) :
    (U ω a).base (FractionRing (Iwasawa F G)) g () () ≠ 1 ∧
      ((U ω a).base (FractionRing (Iwasawa F G))).tate (Iwasawa F G) g () () ≠ 1 := by
  rw [tate_base]
  simp only [MatRep.map_apply, Matrix.map_apply, ne_eq, FaithfulSMul.algebraMap_eq_one_iff]
  refine ⟨by simpa using of_mul_ne_one h (ω g : F), ?_⟩
  rw [tate_apply, Matrix.smul_apply, transpose_apply, U_apply, epsChar_eq (PComplete.mem_maximalIdeal p _)
    ((algebraMap F _).comp ((ZMod.castHom (dvd_refl p) F).comp PadicInt.toZMod)), Algebra.algebraMap_self_apply,
    RingHom.comp_apply, smul_eq_mul, mul_left_comm, ← map_mul]
  exact of_mul_ne_one (by simpa using h) _

end ArtinSoluble.MatRep.SelmerDeterminantNonvanishing
