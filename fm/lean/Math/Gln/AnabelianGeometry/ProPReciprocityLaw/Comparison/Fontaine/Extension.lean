import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Symplectic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open Matrix Family ProP.Count

theorem exists_matrix {R B J : Type} [CommRing R] [IsPrincipalIdealRing R] [CommRing B] [Fintype J]
    (j : R →+* B) (hj : ∀ a ≠ 0, IsUnit (j a)) {T : Submodule R (J → R)} (π : T → J → B)
    (add : ∀ s t, π (s + t) = π s + π t) (smul : ∀ (c : R) t, π (c • t) = j c • π t) :
    ∃ N : Matrix J J B, ∀ t : T, N *ᵥ j ∘ t.1 = π t := by
  classical
  let := j.toAlgebra
  have baer : Module.Baer R (J → B) := fun I φ => by
    obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
    obtain ⟨x, hx⟩ : ∃ x, a • x = φ ⟨a, Submodule.mem_span_singleton_self a⟩ := by
      obtain rfl | h := eq_or_ne a 0
      · exact ⟨0, (smul_zero _).trans φ.map_zero.symm⟩
      · exact (hj a h).smul_bijective.2 _
    refine ⟨.toSpanSingleton R _ x, fun b hb => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [LinearMap.toSpanSingleton_apply, smul_assoc, hx, ← map_smul]
    rfl
  obtain ⟨φ, hφ⟩ := baer.extension_property T.subtype T.injective_subtype ⟨⟨π, add⟩, smul⟩
  refine ⟨of fun a b => φ (fun c => if b = c then 1 else 0) a, fun t => funext fun a => ?_⟩
  rw [← show φ t = π t from congr($hφ t), φ.pi_apply_eq_sum_univ t, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem comp_mulVec {R S I J : Type} [CommRing R] [CommRing S] [Fintype J] (φ : R →+* S)
    (M : Matrix I J R) (v : J → R) : φ ∘ (M *ᵥ v) = M.map φ *ᵥ φ ∘ v := funext (φ.map_mulVec M v)

theorem map_map_intCast {R S I J : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix I J ℤ) :
    (M.map (Int.cast : ℤ → R)).map φ = M.map Int.cast := by ext; simp

variable {g : ℕ} (p : ℕ) [Fact p.Prime]

def toComplex : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

variable {p} {ι : ℂ ≃+* ℂ_[p]} {Ω : Mat g ℂ} {e : ℕ} {f : ℕ → Mat (g + g) ℂ} {H : Subgroup (ℂ ≃+* ℂ)}
  {τ : ℂ ≃+* ℂ} {B : Type} [CommRing B] [Algebra ℂ_[p] B] {S : Finset (Mat (g + g) ℤ)}
  {T : Submodule ℤ_[p] (Fin (g + g) → ℤ_[p])}

variable (T) in
def complexSpan : Submodule ℂ_[p] (Fin (g + g) → ℂ_[p]) :=
  .span ℂ_[p] (.range fun t : T => toComplex p ∘ t.1)

theorem comp_mem_complexSpan (t : T) : toComplex p ∘ t.1 ∈ complexSpan T := Submodule.subset_span ⟨t, rfl⟩

theorem dotProduct_eq_zero_of_mem {x : Fin (g + g) → B}
    (h : ∀ t : T, x ⬝ᵥ algebraMap ℂ_[p] B ∘ toComplex p ∘ t.1 = 0) {v} (hv : v ∈ complexSpan T) :
    x ⬝ᵥ algebraMap ℂ_[p] B ∘ v = 0 := by
  have e (v : Fin (g + g) → ℂ_[p]) : x ⬝ᵥ algebraMap ℂ_[p] B ∘ v = Fintype.linearCombination ℂ_[p] x v := by
    simp [dotProduct, Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]
  simp only [e] at h ⊢
  exact (Submodule.span_le (p := LinearMap.ker _)).2 (Set.range_subset_iff.2 h) hv

theorem mulVec_eq_zero_of_mem {I : Type} {X : Matrix I (Fin (g + g)) B}
    (h : ∀ t : T, X *ᵥ algebraMap ℂ_[p] B ∘ toComplex p ∘ t.1 = 0) :
    ∀ v ∈ complexSpan T, X *ᵥ algebraMap ℂ_[p] B ∘ v = 0 :=
  fun _ hv => funext fun i => dotProduct_eq_zero_of_mem (fun t => congrFun (h t) i) hv

theorem exists_isPeriodMatrixOn (P : PeriodAlgebra p H τ B) (π : T → Fin (g + g) → B)
    (Q : Mat (g + g) ℂ_[p])
    (hQ : ∃ c : ℂ_[p], c ≠ 0 ∧ Qᵀ * riemannForm ℂ_[p] g * Q = c • riemannForm ℂ_[p] g)
    (conj : ∀ σ ∈ H, IsConjugate σ Ω Ω)
    (comm : ∀ σ ∈ H, ∀ σ' ∈ H, ∀ v, (tate p Ω σ * tate p Ω σ' - tate p Ω σ' * tate p Ω σ) *ᵥ v ∈ T)
    (add : ∀ s t, π (s + t) = π s + π t) (smul : ∀ (c : ℤ_[p]) t, π (c • t) = toComplex p c • π t)
    (legendre : ∀ s t : T,
      π s ⬝ᵥ riemannForm B g *ᵥ π t = toComplex p (s.1 ⬝ᵥ riemannForm ℤ_[p] g *ᵥ t.1) • P.t)
    (gal : ∀ σ ∈ H, ∀ s : T, ∃ t : T, t.1 = tate p Ω σ *ᵥ s.1 ∧ P.gal σ ∘ π s = π t)
    (natural : ∀ φ ∈ S, ∃ N : ℕ, N ≠ 0 ∧ ∃ A, Q * A = (N • φ).map (Int.cast : ℤ → ℂ_[p]) * Q ∧
      ∀ s : T, ∃ t : T, t.1 = (N • φ).map (Int.cast : ℤ → ℤ_[p]) *ᵥ s.1 ∧
        π t = A.map (algebraMap ℂ_[p] B) *ᵥ π s)
    (hodge : ∀ k ≤ e, ∀ t, ((firstKind (f k)).map ι * Q) *ᵥ P.θ ∘ P.gal (τ ^ k) ∘ π t = 0) :
    ∃ M, IsPeriodMatrixOn ι Ω e f P S (complexSpan T) M := by
  obtain ⟨M, hM⟩ : ∃ M : Mat (g + g) B, ∀ t : T,
      M *ᵥ algebraMap ℂ_[p] B ∘ toComplex p ∘ t.1 = Q.map (algebraMap ℂ_[p] B) *ᵥ π t := by
    obtain ⟨N, hN⟩ := exists_matrix ((algebraMap ℂ_[p] B).comp (toComplex p))
      (fun a h => ((PadicInt.coe_ne_zero.2 h).isUnit.map (algebraMap ℚ_[p] ℂ_[p])).map (algebraMap _ B))
      π add fun c t => (smul c t).trans (algebraMap_smul B _ _).symm
    exact ⟨Q.map (algebraMap ℂ_[p] B) * N, fun t => by rw [← hN, mulVec_mulVec]; rfl⟩
  have map {B' : Type} [CommRing B'] [Algebra ℂ_[p] B'] (φ : B →ₐ[ℂ_[p]] B') (t : T) :
      M.map φ *ᵥ algebraMap ℂ_[p] B' ∘ toComplex p ∘ t.1 = Q.map (algebraMap ℂ_[p] B') *ᵥ φ ∘ π t :=
    funext fun i => by simpa [mulVec, dotProduct] using congr(φ ($(hM t) i))
  have act (σ) : action p Ω σ = (tate p Ω σ).map (toComplex p) := rfl
  refine ⟨M, conj, fun σ hσ => ?_, fun σ hσ σ' hσ' v => ?_, ?_, fun σ hσ => ?_, fun φ hφ => ?_,
    fun k hk => ?_⟩
  · refine (Submodule.span_le (p := (complexSpan T).comap (action p Ω σ).mulVecLin)).2
      (Set.range_subset_iff.2 fun s => ?_)
    obtain ⟨t, ht, -⟩ := gal σ hσ s
    simpa [ht, comp_mulVec, act] using comp_mem_complexSpan t
  · rw [pi_eq_sum_univ' v, mulVec_sum]
    simp only [mulVec_smul]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    convert comp_mem_complexSpan ⟨_, comm σ hσ σ' hσ' (Pi.single i 1)⟩
    ext j
    simp [act, mul_apply]
  · obtain ⟨c, hc, hQ⟩ := hQ
    refine ⟨c, hc, fun v hv w hw => ?_⟩
    rw [dotProduct_comm]
    refine dotProduct_eq_zero_of_mem (fun s => ?_) hv
    rw [dotProduct_comm, dotProduct_mulVec]
    refine dotProduct_eq_zero_of_mem (fun t => ?_) hw
    have form (X : Mat (g + g) B) (v w) :
        v ⬝ᵥ (Xᵀ * riemannForm B g * X) *ᵥ w = X *ᵥ v ⬝ᵥ riemannForm B g *ᵥ X *ᵥ w := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hQ := congr((Algebra.ofId ℂ_[p] B).mapMatrix $hQ)
    rw [map_smul, map_mul, map_mul] at hQ
    change (Q.map (algebraMap _ B))ᵀ * (riemannForm ℂ_[p] g).map (algebraMap _ B) * Q.map (algebraMap _ B) =
      c • (riemannForm ℂ_[p] g).map (algebraMap _ B) at hQ
    rw [Transport.map_riemannForm] at hQ
    rw [← dotProduct_mulVec, sub_mulVec, dotProduct_sub, form, hM, hM, ← form, hQ]
    simp only [smul_mulVec, dotProduct_smul, legendre]
    simp only [Algebra.smul_def, RingHom.map_dotProduct, comp_mulVec, Transport.map_riemannForm,
      Algebra.algebraMap_self_apply]
    ring
  · refine mulVec_eq_zero_of_mem fun s => ?_
    obtain ⟨t, ht, h⟩ := gal σ hσ s
    rw [sub_mulVec, map, h, ← hM, ht, comp_mulVec, comp_mulVec, mulVec_mulVec, act, sub_self]
  · obtain ⟨N, hN, A, hA, h⟩ := natural φ hφ
    refine mulVec_eq_zero_of_mem fun s => ?_
    obtain ⟨t, ht, h⟩ := h s
    have := hM t
    rw [h, mulVec_mulVec, ← Matrix.map_mul, hA, Matrix.map_mul, ← mulVec_mulVec, ← hM, ht] at this
    have cast : (N • φ).map (Int.cast : ℤ → B) = (N : ℂ_[p]) • φ.map Int.cast := by
      ext; simp [Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]; simp
    simp only [comp_mulVec, map_map_intCast, cast, smul_mulVec, mulVec_smul, mulVec_mulVec,
      Matrix.smul_mul] at this
    rw [sub_mulVec, sub_eq_zero]
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hN) this
  · refine mulVec_eq_zero_of_mem (B := ℂ_[p]) fun t => ?_
    rw [← hodge k hk t, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg _ (map (P.θ.comp (P.gal (τ ^ k))) t)

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
