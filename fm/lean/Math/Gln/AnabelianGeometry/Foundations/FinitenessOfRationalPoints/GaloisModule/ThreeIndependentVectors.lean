import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.ReductionPart02

open Matrix Polynomial

namespace PadicSections
namespace B

section P93a
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

lemma toΩ_inj : Function.Injective (L9_toΩ (p := p)) := by
  intro a b h
  exact PadicInt.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective h)

lemma τ_toΩ (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a : ℤ_[p]) :
    τ (L9_toΩ a) = L9_toΩ a := by
  simp only [L9_toΩ, RingHom.comp_apply]
  exact τ.commutes _

lemma padicAlgCl_extension_ne_zero (u : Fin g × Bool → ℤ_[p]) (hu : u ≠ 0) : L9_ext u ≠ 0 := by
  intro h; apply hu; funext i
  have h1 := congrFun h i
  simp only [L9_ext, Pi.zero_apply] at h1
  exact toΩ_inj (by rw [h1, Pi.zero_apply, map_zero])

lemma padicAlgCl_extension_zero : L9_ext (0 : Fin g × Bool → ℤ_[p]) = 0 := by
  funext i; simp [L9_ext]

lemma padicAlgCl_extension_sum_smul {ι : Type} [Fintype ι] (a : ι → ℤ_[p]) (v : ι → (Fin g × Bool → ℤ_[p])) :
    L9_ext (∑ k, a k • v k) = ∑ k, L9_toΩ (a k) • L9_ext (v k) := by
  funext i; simp [L9_ext, Finset.sum_apply, map_sum, map_mul]

lemma padicAlgClMatrix_mulVec_extension (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (u : Fin g × Bool → ℤ_[p]) : PadicAlgClMatrix M *ᵥ L9_ext u = L9_ext (M *ᵥ u) := by
  funext i
  simp [PadicAlgClMatrix, L9_ext, Matrix.mulVec, dotProduct, map_sum, map_mul]

noncomputable def CoordwiseGaloisAction (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (v : Fin g × Bool → PadicAlgCl p) :
    Fin g × Bool → PadicAlgCl p := fun i => τ (v i)

variable (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)

lemma CoordwiseGaloisAction_ext (u : Fin g × Bool → ℤ_[p]) : CoordwiseGaloisAction τ (L9_ext u) = L9_ext u :=
  funext fun i => τ_toΩ τ (u i)

lemma CoordwiseGaloisAction_zero : CoordwiseGaloisAction τ (0 : Fin g × Bool → PadicAlgCl p) = 0 :=
  funext fun _ => map_zero τ

lemma CoordwiseGaloisAction_add (v v' : Fin g × Bool → PadicAlgCl p) :
    CoordwiseGaloisAction τ (v + v') = CoordwiseGaloisAction τ v + CoordwiseGaloisAction τ v' :=
  funext fun _ => map_add τ _ _

lemma CoordwiseGaloisAction_smul (c : PadicAlgCl p) (v : Fin g × Bool → PadicAlgCl p) :
    CoordwiseGaloisAction τ (c • v) = τ c • CoordwiseGaloisAction τ v :=
  funext fun _ => by simp [CoordwiseGaloisAction]

lemma CoordwiseGaloisAction_inj : Function.Injective (CoordwiseGaloisAction (g := g) τ) := by
  intro v v' h; funext i; exact τ.injective (congrFun h i)

lemma CoordwiseGaloisAction_mulVec (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (v : Fin g × Bool → PadicAlgCl p) :
    CoordwiseGaloisAction τ (PadicAlgClMatrix M *ᵥ v) = PadicAlgClMatrix M *ᵥ CoordwiseGaloisAction τ v := by
  funext i
  simp [CoordwiseGaloisAction, Matrix.mulVec, dotProduct, map_sum, map_mul, PadicAlgClMatrix, τ_toΩ]

lemma CoordwiseGaloisAction_span (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])) (v : Fin g × Bool → PadicAlgCl p)
    (hv : v ∈ Submodule.span (PadicAlgCl p) (L9_ext '' (Wl : Set (Fin g × Bool → ℤ_[p])))) :
    CoordwiseGaloisAction τ v ∈ Submodule.span (PadicAlgCl p) (L9_ext '' (Wl : Set (Fin g × Bool → ℤ_[p]))) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [CoordwiseGaloisAction_ext]; exact Submodule.subset_span ⟨u, hu, rfl⟩
  | zero => rw [CoordwiseGaloisAction_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [CoordwiseGaloisAction_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [CoordwiseGaloisAction_smul]; exact Submodule.smul_mem _ _ hx

end P93a

section InnerThreeIndependentGeneral
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

lemma aeval_apply_mem_of_invariant₃ (f : Module.End K V) (U : Submodule K V) (hU : ∀ v ∈ U, f v ∈ U)
    (P : K[X]) (v : V) (hv : v ∈ U) : aeval f P v ∈ U := by
  have hpow : ∀ n : ℕ, (f ^ n) v ∈ U := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hU _ ih
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.smul_apply]
  exact U.smul_mem _ (hpow i)

lemma primitiveRoot_pow_pow_ne_of_orderOf {ξ : K} {N : ℕ} (hξ : IsPrimitiveRoot ξ N) (hN : N ≠ 0) (p' : ℕ) (hp' : 0 < p')
    (hord : 3 ≤ orderOf (p' : ZMod N)) (k : ℕ) (hk0 : 0 < k) (hk : k < 3) :
    ξ ^ (p' ^ k) ≠ ξ := by
  intro h
  have h0 : ξ ≠ 0 := hξ.ne_zero hN
  have h1 : 1 ≤ p' ^ k := Nat.one_le_pow _ _ hp'
  have h2 : ξ ^ (p' ^ k - 1) = 1 := by
    have h3 : ξ ^ (p' ^ k - 1) * ξ = 1 * ξ := by
      rw [← pow_succ, Nat.sub_add_cancel h1, h, one_mul]
    exact mul_right_cancel₀ h0 h3
  have h3 := (hξ.pow_eq_one_iff_dvd _).1 h2
  have h4 : ((p' ^ k - 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h3
  have h5 : (p' : ZMod N) ^ k = 1 := by
    rw [Nat.cast_sub h1] at h4
    push_cast at h4
    exact sub_eq_zero.1 h4
  have := orderOf_le_of_pow_eq_one hk0 h5
  omega

end InnerThreeIndependentGeneral

section InnerThreeIndependentArgument
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

lemma inner_three_independent_of_eigenvector (Γ : Type) [Group Γ] (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])) (q m : ℕ) (hq : q.Prime) (P : Subgroup Γ)
    (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p))
    (hPw : ∀ (j : ZMod (q ^ m)) (i : Fin d), IsUnit j → ∀ σ : P,
      PadicAlgClMatrix (ρ σ) *ᵥ w j i = ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • w j i)
    (hLI : LinearIndependent (PadicAlgCl p)
      (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2))
    (hWl : ∀ u ∈ Wl, L9_ext u ∈ Submodule.span (PadicAlgCl p)
      (Set.range fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2))
    (hstab : ∀ γ, ∀ u ∈ Wl, ρ γ *ᵥ u ∈ Wl) (hne : Wl ≠ ⊥)
    (hκ : ∀ i σ, (κ i σ) ^ (q ^ m) = 1)
    (hord : ∀ (i : Fin d) (j : ZMod (q ^ m)), IsUnit j → ∃ (σ : P) (r : ℕ),
      IsPrimitiveRoot (((κ i σ ^ j.val : (PadicAlgCl p)ˣ)) : PadicAlgCl p) (q ^ r) ∧
        3 ≤ orderOf (p : ZMod (q ^ r)))
    (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hτ : ∀ z : PadicAlgCl p, z ^ (q ^ m) = 1 → τ z = z ^ p) :
    ∃ u : Fin 3 → (Fin g × Bool → ℤ_[p]), (∀ k, u k ∈ Wl) ∧ LinearIndependent ℤ_[p] u := by
  classical
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let U : Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p) :=
    Submodule.span (PadicAlgCl p) (L9_ext '' (Wl : Set (Fin g × Bool → ℤ_[p])))
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (PadicAlgCl p)).1 (hWl u huW)
  have hx0 : ∃ x0, c x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply padicAlgCl_extension_ne_zero u hu0
    rw [← hc]
    simp [hcon]
  obtain ⟨⟨⟨j0, hj0⟩, i0⟩, hcx0⟩ := hx0
  obtain ⟨σ, r, hprim, hord3⟩ := hord i0 j0 hj0
  set ξ : PadicAlgCl p := ((κ i0 σ ^ j0.val : (PadicAlgCl p)ˣ) : PadicAlgCl p) with hξdef
  let T : Module.End (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p) :=
    Matrix.mulVecLin (PadicAlgClMatrix (ρ σ))
  let lam : {j : ZMod (q ^ m) // IsUnit j} × Fin d → PadicAlgCl p :=
    fun x => ((κ x.2 σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ x.1.1.val
  have hTW : ∀ x : {j : ZMod (q ^ m) // IsUnit j} × Fin d,
      T.HasEigenvector (lam x) (w x.1.1 x.2) := fun x => by
    refine ⟨?_, hLI.ne_zero x⟩
    rw [Module.End.mem_eigenspace_iff]
    simp only [T, Matrix.mulVecLin_apply]
    exact hPw x.1.1 x.2 x.1.2 σ
  have hlam0 : lam ⟨⟨j0, hj0⟩, i0⟩ = ξ := by simp [lam, ξ, Units.val_pow_eq_pow_val]
  let S : Finset (PadicAlgCl p) := (Finset.univ.image lam).erase ξ
  let G : (PadicAlgCl p)[X] := ∏ μ ∈ S, (X - C μ)
  have hGξ : G.eval ξ ≠ 0 := by
    simp only [G, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun μ hμ => sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hGlam : ∀ x, lam x ≠ ξ → G.eval (lam x) = 0 := fun x hx => by
    simp only [G, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero
      (Finset.mem_erase.2 ⟨hx, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) (sub_self _)
  let e := aeval T G (L9_ext u)
  have he : e = ∑ x, (c x * G.eval (lam x)) • w x.1.1 x.2 := by
    simp only [e]
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, Module.End.aeval_apply_of_hasEigenvector (hTW x), smul_smul]
  have hTe : T e = ξ • e := by
    rw [he, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, (hTW x).apply_eq_smul, smul_smul, smul_smul]
    congr 1
    by_cases hx : lam x = ξ
    · rw [hx]; ring
    · rw [hGlam x hx]; ring
  have he0 : e ≠ 0 := by
    intro h0
    rw [he] at h0
    have h1 := (Fintype.linearIndependent_iff.1 hLI) _ h0 ⟨⟨j0, hj0⟩, i0⟩
    rw [hlam0] at h1
    exact mul_ne_zero hcx0 hGξ h1
  have hTU : ∀ v ∈ U, T v ∈ U := by
    have hle : U ≤ U.comap T := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      show T (L9_ext y) ∈ U
      simp only [T, Matrix.mulVecLin_apply]
      rw [padicAlgClMatrix_mulVec_extension]
      exact Submodule.subset_span ⟨_, hstab _ y hy, rfl⟩
    exact fun v hv => hle hv
  have huU : L9_ext u ∈ U := Submodule.subset_span ⟨u, huW, rfl⟩
  have heU : e ∈ U := aeval_apply_mem_of_invariant₃ T U hTU G _ huU
  have hξq : ξ ^ (q ^ m) = 1 := by
    simp only [ξ]
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm j0.val, pow_mul, hκ, one_pow,
      Units.val_one]
  have hτξ : τ ξ = ξ ^ p := hτ ξ hξq
  have hTtv : ∀ (v : Fin g × Bool → PadicAlgCl p) (μ : PadicAlgCl p), T v = μ • v →
      T (CoordwiseGaloisAction τ v) = τ μ • CoordwiseGaloisAction τ v := fun v μ h => by
    simp only [T, Matrix.mulVecLin_apply] at h ⊢
    rw [← CoordwiseGaloisAction_mulVec, h, CoordwiseGaloisAction_smul]
  let e1 := CoordwiseGaloisAction τ e
  let e2 := CoordwiseGaloisAction τ e1
  have hTe1 : T e1 = τ ξ • e1 := hTtv e ξ hTe
  have hTe2 : T e2 = τ (τ ξ) • e2 := hTtv e1 _ hTe1
  have he10 : e1 ≠ 0 := fun h => he0 (CoordwiseGaloisAction_inj τ (by rw [CoordwiseGaloisAction_zero]; exact h))
  have he20 : e2 ≠ 0 := fun h => he10 (CoordwiseGaloisAction_inj τ (by rw [CoordwiseGaloisAction_zero]; exact h))
  have he1U : e1 ∈ U := CoordwiseGaloisAction_span τ Wl e heU
  have he2U : e2 ∈ U := CoordwiseGaloisAction_span τ Wl e1 he1U
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hqr : q ^ r ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hne1 : τ ξ ≠ ξ := by
    rw [hτξ]
    have h1 := primitiveRoot_pow_pow_ne_of_orderOf hprim hqr p hp0 hord3 1 (by norm_num) (by norm_num)
    rwa [pow_one] at h1
  have hττξ : τ (τ ξ) = ξ ^ (p ^ 2) := by rw [hτξ, map_pow, hτξ, ← pow_mul, sq]
  have hne2 : τ (τ ξ) ≠ ξ := by
    rw [hττξ]; exact primitiveRoot_pow_pow_ne_of_orderOf hprim hqr p hp0 hord3 2 (by norm_num) (by norm_num)
  have hne12 : τ (τ ξ) ≠ τ ξ := fun h => hne1 (τ.injective h)
  have hLI3 : LinearIndependent (PadicAlgCl p) ![e, e1, e2] := by
    refine Module.End.eigenvectors_linearIndependent' T ![ξ, τ ξ, τ (τ ξ)] ?_ _ ?_
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | (simp at hab; first
            | exact absurd hab hne1 | exact absurd hab.symm hne1
            | exact absurd hab hne2 | exact absurd hab.symm hne2)
    · intro i
      fin_cases i
      · exact ⟨Module.End.mem_eigenspace_iff.2 hTe, he0⟩
      · exact ⟨Module.End.mem_eigenspace_iff.2 hTe1, he10⟩
      · exact ⟨Module.End.mem_eigenspace_iff.2 hTe2, he20⟩
  obtain ⟨b, hbsub, hbspan, hbLI⟩ :=
    exists_linearIndependent (PadicAlgCl p) (L9_ext '' (Wl : Set (Fin g × Bool → ℤ_[p])))
  have hbfin : b.Finite := hbLI.setFinite
  let _ := hbfin.fintype
  have hrange : Set.range ![e, e1, e2] ≤ Submodule.span (PadicAlgCl p) b := by
    rw [hbspan]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact heU
    · exact he1U
    · exact he2U
  have hcard := linearIndependent_le_span' _ hLI3 b hrange
  rw [Cardinal.mk_fintype, Fintype.card_fin] at hcard
  have h3 : 3 ≤ Fintype.card b := by exact_mod_cast hcard
  let f : Fin 3 ↪ b := (Fin.castLEEmb h3).trans (Fintype.equivFin b).symm.toEmbedding
  have hfLI : LinearIndependent (PadicAlgCl p)
      (fun k => ((f k : b) : Fin g × Bool → PadicAlgCl p)) := hbLI.comp f f.injective
  have hmem : ∀ k, ∃ y ∈ Wl, L9_ext y = ((f k : b) : Fin g × Bool → PadicAlgCl p) := by
    intro k
    obtain ⟨y, hy, h⟩ := hbsub (f k).2
    exact ⟨y, hy, h⟩
  choose uu huu hext using hmem
  refine ⟨uu, huu, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hsum : ∑ i, L9_toΩ (a i) • ((f i : b) : Fin g × Bool → PadicAlgCl p) = 0 := by
    simp only [← hext]
    rw [← padicAlgCl_extension_sum_smul, ha, padicAlgCl_extension_zero]
  have h1 := Fintype.linearIndependent_iff.1 hfLI _ hsum k
  exact toΩ_inj (by rw [h1, map_zero])

end InnerThreeIndependentArgument

theorem innerModuleThreeIndependent_holds : InnerModuleThreeIndependent := by
  intro p _ g Γ _ ρ Wl hR
  obtain ⟨_, q, m, hq, _, _, _, Dt, ζ, P, d, κ, w, _, _, _, _, hPw, hLI, _, hWl, hstab, hne, _,
    hκ, hord, B, χ, _, _, _, _, _, _, τ, hτ⟩ := hR
  exact inner_three_independent_of_eigenvector Γ ρ Wl q m hq P d κ w hPw hLI hWl hstab hne hκ hord τ hτ

theorem innerThreeIndependentWeak_holds : InnerThreeIndependentWeak := by
  intro p _ g Γ _ ρ Wl hR
  obtain ⟨_, q, m, hq, _, _, _, Dt, ζ, P, d, κ, w, _, _, _, _, hPw, hLI, _, hWl, hstab, hne, _,
    hκ, hord, B, χ, _, _, _, _, _, _, τ, hτ⟩ := hR
  exact inner_three_independent_of_eigenvector Γ ρ Wl q m hq P d κ w hPw hLI hWl hstab hne hκ hord τ hτ

theorem innerThreeIndependentWeakOdd_holds : InnerThreeIndependentWeakOdd := by
  intro p _ g Γ _ ρ Wl hR
  obtain ⟨_, q, m, hq, _, _, _, _, Dt, ζ, P, d, κ, w, _, _, _, _, hPw, hLI, _, hWl, hstab, hne, _,
    hκ, hord, B, χ, _, _, _, _, _, _, τ, hτ⟩ := hR
  exact inner_three_independent_of_eigenvector Γ ρ Wl q m hq P d κ w hPw hLI hWl hstab hne hκ hord τ hτ

end B
end PadicSections
