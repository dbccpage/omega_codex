import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.SO2Invariants
section
open NumberField Matrix Complex
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
namespace RealPlaceSelbergFunctional
variable {K : Type} [Field K] [NumberField K]
theorem self_mem (φ : AdelicGLTwo₄ K → ℂ) (π : Cusp K (Fin 2)) : φ ∈ TranslateSpanSup₂ φ π :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨1, by ext g; simp [rt]⟩)
theorem eig {φ : AdelicGLTwo₄ K → ℂ} {π : Cusp K (Fin 2)} {B} (hS : Ses φ π B) {x : AdelicGLTwo₄ K} {c : ℂ}
    (hx : ∀ g, φ (g * x) = c * φ g) {b : AdelicGLTwo₄ K → ℂ} (hb : b ∈ π.1) : c * B φ (rt x b) = B φ b := by
  have h : rt x φ = c • φ := funext fun g => by simp [rt, hx]
  have e := hS.inv x φ (self_mem φ π) b hb
  rwa [h, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
def lf {𝕜 : Type} [RCLike 𝕜] (L : (AdelicGLTwo₄ K → ℂ) →ₗ⋆[ℂ] ℂ) (T : (G2 𝕜 → ℂ) →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ)) :
    (G2 𝕜 → ℂ) →ₗ[ℂ] ℂ where
  toFun f := conj (L (T f))
  map_add' := by intros; simp
  map_smul' := by intros; simp
theorem conjFunctional_apply {𝕜 : Type} [RCLike 𝕜] (L : (AdelicGLTwo₄ K → ℂ) →ₗ⋆[ℂ] ℂ) (T : (G2 𝕜 → ℂ) →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ)) (f) :
    lf L T f = conj (L (T f)) := rfl
theorem conjFunctional_ne_zero {𝕜 : Type} [RCLike 𝕜] {L : (AdelicGLTwo₄ K → ℂ) →ₗ⋆[ℂ] ℂ} {T : (G2 𝕜 → ℂ) →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ)} {f}
    (h : L (T f) ≠ 0) : lf L T f ≠ 0 := by
  rw [conjFunctional_apply]; exact (map_ne_zero _).2 h
theorem setup (h1 : Spec1) (h2 : Spec2) (φ : AdelicGLTwo₄ K → ℂ) (hφ : IsAdelicCuspFormGLTwo φ) :
    ∃ (π : Cusp K (Fin 2)) (B : _), π.Unitary ∧ Ses φ π B ∧ ∃ ψ ∈ π.fin, B φ ψ ≠ 0 := by
  obtain ⟨π, μ, D, hP, ψ, hψ, h⟩ := h1 K φ hφ
  obtain ⟨B, hS, hB⟩ := h2 K φ π μ D hφ hP
  obtain ⟨-, -, -, s, hs, hc, -⟩ := hP
  exact ⟨π, B, ⟨s, hs, hc⟩, hS, ψ, hψ, by rw [hB ψ hψ.1]; exact h⟩
theorem exp_mul_conj (x : ℝ) : exp (x * I) * conj (exp (x * I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]; simp
end RealPlaceSelbergFunctional
open RealPlaceSelbergFunctional in
theorem asmR : AsmR := by
  intro h1 h2 hC hW hP hCas hStd hAlg K _ _ hT φ w m lam hφ hsm hwt hl
  obtain ⟨π, B, hU, hS, ψ, hψ, h0⟩ := setup h1 h2 φ hφ
  obtain ⟨β, a, ε, T, hc, hpar, hgk, hTm, f, hf, hne⟩ := hStd K π (B φ) w ⟨ψ, hψ, h0⟩
  have ha : ∀ i, (a i).2 = 0 := fun i =>
    (hT π hU).1.1 w _ hpar _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val i))
  obtain ⟨μ, hμ, hk⟩ := hAlg β a ε hc ha
  obtain ⟨ι, _, c, X, Y, hAd, hD, hL⟩ := hCas
  have e := hP hW hC K φ π B ℝ (jR w) _ T ι c X Y lam hS (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) hgk hTm hAd hsm
    (fun g => by rw [← hD]; exact hl g) f hf
  rw [hL, hμ f hf, map_smul, map_smulₛₗ, smul_eq_mul] at e
  have hlam : lam = μ := by
    have := mul_right_cancel₀ hne e
    simpa using this.symm
  have hr := hk (lf (B φ) T) m ⟨f, hf, conjFunctional_ne_zero hne⟩ (fun f' hf' θ => by
    have hx : ∀ g, φ (g * jR w (matrixExpGL !![0, 1; -1, 0] θ)) = exp (m * θ * I) * φ g := hwt θ
    have e1 := eig hS hx (hTm f' hf').1
    have e2 : (m * θ * I : ℂ) = ((m * θ : ℝ) : ℂ) * I := by push_cast; ring
    have e3 : T (rt (matrixExpGL !![0, 1; -1, 0] θ) f') = rt (jR w (matrixExpGL !![0, 1; -1, 0] θ)) (T f') :=
      (hTm f' hf').2.1 _ (AutomorphicRepresentationsGL.CM.rot_mem θ)
    rw [conjFunctional_apply, conjFunctional_apply, e3, ← e1, map_mul, ← mul_assoc, e2, exp_mul_conj, one_mul])
  rcases hr with h | ⟨k, k2, km, ke, hk'⟩
  · exact Or.inl ⟨μ, h, hlam⟩
  · refine Or.inr ⟨k, k2, km, ke, ?_⟩
    rw [hlam, hk']; push_cast; ring
end GT
end
end
section
open NumberField Matrix Complex
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
namespace RealPlaceSelbergFunctional
variable {K : Type} [Field K] [NumberField K]
theorem exists_jC_neg_one_eq_scA (w : CP K) : ∃ z : IdeleGroup₃ K, jC w (-1 : G2 ℂ) = scA z := by
  classical
  refine ⟨((1, Pi.mulSingle w (-1)), 1), Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · funext u; simp [jC, scA]
  · funext u
    by_cases h : u = w
    · subst h; ext a b; fin_cases a <;> fin_cases b <;> simp [jC, scA]
    · simp [jC, scA, Pi.mulSingle_eq_of_ne h]
  · simp [jC, scA]
theorem complexPlace_neg_one_comm (w : CP K) (g : AdelicGLTwo₄ K) : g * jC w (-1 : G2 ℂ) = jC w (-1 : G2 ℂ) * g := by
  classical
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext u; simp [jC]
  · funext u
    by_cases h : u = w
    · subst h; simp [jC]
    · simp [jC, Pi.mulSingle_eq_of_ne h]
  · simp [jC]
theorem neg_one_mem : (-1 : G2 ℂ) ∈ UnitaryMaximalCompact ℂ (Fin 2) := Loc.mem_unitaryMaximalCompact.2 (by simp)
theorem mem_maximalCompact_of_specialUnitary {κ : G2 ℂ} (h : κ.val ∈ specialUnitaryGroup (Fin 2) ℂ) : κ ∈ UnitaryMaximalCompact ℂ (Fin 2) :=
  Loc.mem_unitaryMaximalCompact.2 (by
    have := Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 h).1
    rwa [Matrix.star_eq_conjTranspose] at this)
theorem conj_a (z : ℂ) (k t : ℝ) (hz : z = t * I) :
    conj (1 / 4 - ((z - k / 2) / 2) ^ 2 : ℂ) = 1 / 4 - (((k : ℂ) / 2 + t * I) / 2) ^ 2 := by
  subst hz; simp only [map_sub, map_pow, map_div₀, map_mul, map_one, conj_I, conj_ofReal, map_ofNat]; ring
theorem conj_h (z : ℂ) (k t : ℝ) (hz : z = t * I) :
    conj (1 / 4 - ((z + k / 2) / 2) ^ 2 : ℂ) = 1 / 4 - ((-(k : ℂ) / 2 + t * I) / 2) ^ 2 := by
  subst hz; simp only [map_add, map_sub, map_pow, map_div₀, map_mul, map_one, conj_I, conj_ofReal, map_ofNat]; ring
theorem adInv_lin {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {c c' : ι → ℂ} {X Y : ι → M2 𝕜} (p q : ℂ)
    (h : AdInv c X Y) (h' : AdInv c' X Y) : AdInv (fun i => p * c i + q * c' i) X Y := by
  intro β g
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc p, mul_assoc q, ← Finset.mul_sum, h β g, h' β g]
theorem secondOrderOperator_linear {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {H : Type} [Group H] (j : G2 𝕜 →* H) (c c' : ι → ℂ)
    (X Y : ι → M2 𝕜) (p q : ℂ) (φ : H → ℂ) (g : H) :
    DD j (fun i => p * c i + q * c' i) X Y φ g = p * DD j c X Y φ g + q * DD j c' X Y φ g := by
  simp only [DD, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
end RealPlaceSelbergFunctional
open RealPlaceSelbergFunctional in
theorem asmC : AsmC := by
  intro h1 h2 hC hW hP hCas hStd hAlg hK K _ _ hT φ w hφ hsm
  obtain ⟨π, B, hU, hS, ψ, hψ, h0⟩ := setup h1 h2 φ hφ
  obtain ⟨a, T, hpar, hgk, hTm, f, hf, hne⟩ := hStd K π (B φ) w ⟨ψ, hψ, h0⟩
  have ha : ∀ i, (a i).2.re = 0 := fun i =>
    (hT π hU).1.2 w _ hpar _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val i))
  obtain ⟨ι, _, c, c', X, Y, hA, hA', hD, hL⟩ := hCas hC
  have hz : (a 0).2 - (a 1).2 = (((a 0).2 - (a 1).2).im : ℝ) * I := by
    apply Complex.ext <;> simp [ha]
  refine ⟨(a 0).1 - (a 1).1, ((a 0).2 - (a 1).2).im, ?_, fun hsu => ?_, fun p q lam hpq => ?_⟩
  · obtain ⟨z, hz'⟩ := exists_jC_neg_one_eq_scA w
    obtain ⟨cc, hcc⟩ := hφ.cen z
    have hx : ∀ g, φ (g * jC w (-1 : G2 ℂ)) = cc * φ g := fun g => by
      rw [complexPlace_neg_one_comm, hz', hcc]
    have e := eig hS hx (hTm f hf).1
    rw [← (hTm f hf).2.1 _ neg_one_mem, (hK a).1 f hf, map_smul, map_smulₛₗ, smul_eq_mul] at e
    set s : ℂ := (-1) ^ ((a 0).1 - (a 1).1) with hs
    have hss : s * s = 1 := by rw [hs, ← mul_zpow]; simp
    have hcs : conj s = s := by rw [hs, map_zpow₀]; simp
    rw [hcs, ← mul_assoc] at e
    have e' : cc * s = 1 := mul_right_cancel₀ hne (e.trans (one_mul _).symm)
    intro g
    rw [hx g]
    congr 1
    calc cc = cc * (s * s) := by rw [hss, mul_one]
      _ = s := by rw [← mul_assoc, e', one_mul]
  · exact sub_eq_zero.2 ((hK a).2 (lf (B φ) T) ⟨f, hf, conjFunctional_ne_zero hne⟩ (fun κ hκ f' hf' => by
      have e := eig hS (x := jC w κ) (c := 1) (fun g => by rw [one_mul]; exact hsu κ hκ g) (hTm f' hf').1
      rw [conjFunctional_apply, conjFunctional_apply, (hTm f' hf').2.1 _ (mem_maximalCompact_of_specialUnitary hκ), ← e, one_mul]))
  · have hd := hD (AdelicGLTwo₄ K) (jC w) φ hsm
    have e := hP hW hC K φ π B ℂ (jC w) _ T ι _ X Y lam hS (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) hgk hTm (adInv_lin p q hA hA') hsm
      (fun g => by rw [secondOrderOperator_linear, ← hd.1, ← hd.2]; exact hpq g) f hf
    obtain ⟨l1, l2⟩ := hL f (hgk f hf).1
    obtain ⟨c1, c2⟩ := hAlg hC a f hf
    have hsum : ∑ i, conj (p * c i + q * c' i) • LR (Y i) (LR (X i) f) =
        (conj p * (1 / 4 - (((a 0).2 - (a 1).2 - ((a 0).1 - (a 1).1 : ℤ) / 2) / 2) ^ 2 : ℂ) +
          conj q * (1 / 4 - (((a 0).2 - (a 1).2 + ((a 0).1 - (a 1).1 : ℤ) / 2) / 2) ^ 2 : ℂ)) • f := by
      simp only [map_add, map_mul, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, l1, l2, c1, c2]
    rw [hsum, map_smul, map_smulₛₗ, smul_eq_mul] at e
    have e' := mul_right_cancel₀ hne e
    have ca := conj_a _ ((a 0).1 - (a 1).1 : ℤ) _ hz
    have ch := conj_h _ ((a 0).1 - (a 1).1 : ℤ) _ hz
    simp only [Int.cast_sub, ofReal_sub, ofReal_intCast] at ca ch
    push_cast
    rw [← e']
    simp only [map_add, map_mul, conj_conj]
    push_cast at ca ch ⊢
    rw [ca, ch]
end GT
end
end
section
end
