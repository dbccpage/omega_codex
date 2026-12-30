import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.InertiaInvariants
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.SubspaceTraces
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.AveragedTraces
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TameGenerator
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
open FrobeniusOnCocyclesPart06 InertiaInvariants SubspaceTraces
theorem yb (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (h : IsMultiplicativeOn₄ H f) (hs : s ≠ ⊤) {k : ℕ} {b : Matrix (Fin d) (Fin k) (PadicAlgClosure₃ l)} {A : Matrix (Fin k) (Fin k) (PadicAlgClosure₃ l)}
    (hb : ∀ v, v ∈ Set.range b.mulVec ↔ IsInertiaFixedVector H f s v) (hA : f (fr p H s)⁻¹ * b = b * A) (ha : a ∈ H) (hf : Fr p a s n) : f a⁻¹ * b = b * A ^ (n / dg p H s) := by
  obtain ⟨e1, -, -, -, e3, -⟩ := (h1 l p ka K hB H hH).2 _ hs
  have i := in_inv (e3 a ha n hf).2
  generalize n / dg p H s = m at *
  have m1 := H.inv_mem (H.pow_mem e1 m)
  have m2 := H.inv_mem (H.mul_mem ha m1)
  have e : f (a * (fr p H s ^ m)⁻¹)⁻¹ * b = b := toLin'.injective (LinearMap.ext fun v => by
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, (hb _).1 ⟨v, rfl⟩ _ m2 i])
  rw [← AveragedTraces.pow_mul_eq_mul_pow_of_mul_eq hA, ← AveragedTraces.hpow h (H.inv_mem e1), inv_pow]
  conv_rhs => rw [← e, ← Matrix.mul_assoc, ← h.2 _ m1 _ m2]
  simp
theorem yi (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (h : IsMultiplicativeOn₄ H f) (hs : s ≠ ⊤) (hg : g ∈ H) {Y Y'} (hY : IsInertiaInvariantRoots p H f s Y) (hY' : IsInertiaInvariantRoots p H f (act g s) Y')
    (hn : 1 ≤ n) : psm Y' n = psm Y n := by
  obtain ⟨k, b, A, b1, b2, b3, rfl⟩ := hY
  obtain ⟨k', b', A', c1, c2, c3, rfl⟩ := hY'
  obtain ⟨e1, e2, -⟩ := (h1 l p ka K hB H hH).2 _ hs
  have i := H.inv_mem hg
  have m := H.mul_mem (H.mul_mem hg e1) i
  have := yb h1 hB hH h (act_ne g hs) c2 c3 m (fr_conj p g e2)
  rw [frobeniusDegree_act_eq hg, Nat.div_self e2.1, pow_one] at this
  have x : ∀ a ∈ H, ∀ v, f a⁻¹ *ᵥ f a *ᵥ v = v := fun a ha v => by rw [mulVec_mulVec, ← h.2 _ (H.inv_mem ha) _ ha, inv_mul_cancel, h.1, one_mulVec]
  rw [TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ n hn, TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ n hn]
  refine trace_eq_of_intertwining_bases (b' := f g⁻¹ * b') b1 (fun v w e => c1 ?_) (fun v => (b2 _).2 ?_) (fun v => ?_) (AveragedTraces.pow_mul_eq_mul_pow_of_mul_eq b3 n) (AveragedTraces.pow_mul_eq_mul_pow_of_mul_eq ?_ n)
  · simpa only [← mulVec_mulVec, x _ i] using congrArg (f g⁻¹⁻¹ *ᵥ ·) e
  · rw [← mulVec_mulVec]; exact fv_mulVec_of_fv_act h hg ((c2 _).1 ⟨v, rfl⟩)
  · obtain ⟨w, hw⟩ := (c2 _).2 (fv_mulVec_of_fv_act h i (s := act g s) (by rw [act_inv]; exact (b2 _).1 ⟨v, rfl⟩))
    exact ⟨w, by rw [← mulVec_mulVec, hw, inv_inv, x _ hg]⟩
  · rw [Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.2 _ (H.inv_mem e1) _ i, ← h.2 _ i _ (H.inv_mem m)]
    simp [mul_assoc]
theorem tv0 {k : ℕ} {b : Matrix (Fin d) (Fin k) (PadicAlgClosure₃ l)} (hb : ∀ v, v ∈ Set.range b.mulVec ↔ IsInertiaFixedVector H f s v) {w w' : Fin d → PadicAlgClosure₃ l} :
    bᵀ *ᵥ w = bᵀ *ᵥ w' ↔ ∀ v, IsInertiaFixedVector H f s v → w ⬝ᵥ v = w' ⬝ᵥ v := by
  refine ⟨fun e v hv => ?_, fun e => dotProduct_eq _ _ fun c => ?_⟩
  · obtain ⟨c, rfl⟩ := (hb v).2 hv
    rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, e]
  · rw [mulVec_transpose, mulVec_transpose, ← dotProduct_mulVec, ← dotProduct_mulVec, e _ ((hb _).1 ⟨c, rfl⟩)]
theorem off (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H Z f F n) {T} (hTT : TT p H Z f F T) {s' : ClosureValuationSubring K} {τ τ' u : GK K} (hs : s ≠ ⊤) (hτ : τ ∈ H ⊓ InertiaGroupAt s) (hτ' : τ' ∈ H ⊓ InertiaGroupAt s')
    (hw : ∀ k, ∃ w ∈ GeometricCocycles₂ p H Z f, ∀ v, IsInertiaFixedVector H f s v → w τ ⬝ᵥ v = v k) (hu : u ∈ GeometricGaloisSubgroup₇ p H) (e : act u s = act F⁻¹ s') {k k' : ℕ}
    {b : Matrix (Fin d) (Fin k) (PadicAlgClosure₃ l)} (hb : ∀ v, v ∈ Set.range b.mulVec ↔ IsInertiaFixedVector H f s v) {b' : Matrix (Fin d) (Fin k') (PadicAlgClosure₃ l)} (hb' : ∀ v, v ∈ Set.range b'.mulVec ↔ IsInertiaFixedVector H f s' v)
    (z : GeometricCocycles₂ p H Z f) (h0 : bᵀ *ᵥ z.1 τ = 0) : b'ᵀ *ᵥ (T z).1 τ' = 0 := by
  have h := hT.2.2.2.2.2.1.1
  have hF := hT.2.2.2.2.2.2.1
  have x : act F (act F⁻¹ s') = s' := by rw [← act_mul, mul_inv_cancel, act_one]
  refine ((tv0 hb').2 fun v hv => ?_).trans (mulVec_zero _)
  rw [hTT, dd, zero_dotProduct]
  exact van hB hT.1 h hs hτ hw z.2 (fun v hv => ((tv0 hb).1 (h0.trans (mulVec_zero _).symm) v hv).trans (zero_dotProduct _)) hu (e ▸ fv_mulVec_of_fv_act h hF (x.symm ▸ hv))
    (H.mul_mem (H.mul_mem (H.inv_mem hF) hτ'.1) hF) (e ▸ inertAt_conj_of_act (x.symm ▸ mem_inertiaGroupAt_iff.1 hτ'.2))
theorem frobenius_cocycle_at_tame_generator (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H Z f F n) {T} (hTT : TT p H Z f F T) {τ : GK K} (hs : s ≠ ⊤) (hτ : τ ∈ H ⊓ InertiaGroupAt s) (hd : dg p H s ∣ n) {k : ℕ}
    {b : Matrix (Fin d) (Fin k) (PadicAlgClosure₃ l)} {A : Matrix (Fin k) (Fin k) (PadicAlgClosure₃ l)} (hb : ∀ v, v ∈ Set.range b.mulVec ↔ IsInertiaFixedVector H f s v) (hA : f (fr p H s)⁻¹ * b = b * A)
    (z : GeometricCocycles₂ p H Z f) : (p : PadicAlgClosure₃ l) ^ n • bᵀ *ᵥ (T z).1 τ = (A ^ (n / dg p H s))ᵀ *ᵥ bᵀ *ᵥ z.1 τ := by
  have h := hT.2.2.2.2.2.1.1
  have hF := hT.2.2.2.2.2.2.1
  obtain ⟨a, ha, hf⟩ : ∃ a ∈ H, Fr p a s n := ⟨_, frobenius_pow_div_frobeniusDegree h1 hB hT.1 hT.2.2.2.2.2.2.2.1 hs hd⟩
  have m : a * F⁻¹ ∈ GeometricGaloisSubgroup₇ p H := ge_div (actsAsFrobeniusPow_of_valuation_sub_lt_one hB hf.2.2) hT.2.2.2.2.2.2.2.2 (H.mul_mem ha (H.inv_mem hF))
  rw [mulVec_mulVec, ← transpose_mul, ← yb h1 hB hT.1 h hs hb hA ha hf, transpose_mul, ← mulVec_mulVec, ← mulVec_smul]
  refine (tv0 hb).2 fun v hv => Eq.trans ?_ (dd _).symm
  rw [wt hB hT.1 hs hτ z.2 (fv_mulVec_of_fv_act h ha (by rwa [act_iff.2 hf.2.1])) ha hf, smul_dotProduct,
    ← cj (T z).2 m (ge_in hB hs (mem_inertiaGroupAt_iff.1 hτ.2) hτ.1) (hv _ (H.inv_mem hτ.1) (in_inv (mem_inertiaGroupAt_iff.1 hτ.2))), hTT, dd, mulVec_mulVec, ← h.2 _ (H.inv_mem hF) _ (H.inv_mem m.1)]
  simp [mul_assoc]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TameGenerator
