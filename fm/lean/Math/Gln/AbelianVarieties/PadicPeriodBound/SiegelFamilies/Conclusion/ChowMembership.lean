import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.NullValueDependence

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Z
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)

theorem aeval_mem {σ R : Type} [CommRing R] [Algebra R ℂ] (F : IntermediateField ℚ ℂ) (h : ∀ r, algebraMap R ℂ r ∈ F) {x : σ → ℂ} (hx : ∀ i, x i ∈ F)
    (P : MP σ R) : MvPolynomial.aeval x P ∈ F :=
  MvPolynomial.eval₂_mem (fun _ _ => h _) hx

theorem reg_fld (w) {f} (hf : f ∈ Φ.Reg) : f w ∈ Φ.fld w := by
  have hc : ∀ r : IntegersAwayFrom₂ K₀ Φ.b, algebraMap _ ℂ r ∈ Φ.fld w := fun r => (le_sup_left : K₀ ≤ _) (mem_field_of_mem_localizedIntegers₂ r.2)
  have hg : ∀ x ∈ insert (Φ.a w) (Set.range (Φ.y w)), x ∈ Φ.fld w := fun x hx =>
    (le_sup_right : _ ≤ Φ.fld w) (IntermediateField.subset_adjoin _ _ hx)
  change f ∈ Algebra.adjoin (IntegersAwayFrom₂ K₀ Φ.b) _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact hg _ (.inl rfl)
    · exact inv_mem (aeval_mem _ hc (fun i => hg _ (.inr ⟨i, rfl⟩)) _)
    · exact hg _ (.inr ⟨i, rfl⟩)
  | algebraMap r => exact hc r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aeval_smul {σ R : Type} [Fintype σ] [CommRing R] [Algebra R ℂ] {Q : MP σ R} {e} (h : Q.IsHomogeneous e) (κ : ℂ) (x : σ → ℂ) :
    MvPolynomial.aeval (κ • x) Q = κ ^ e * MvPolynomial.aeval x Q := by
  simpa only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] using D.eval_smul (h.map (algebraMap R ℂ)) κ x
end Z
open Z

theorem mem_of (hK : Stk) : Mem := by
  intro K₀ n g Φ Z c l _ hS hF w hw
  refine le_antisymm (sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)) (sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_))
  · obtain ⟨b, hb⟩ := (hK.facts g).nz _ (hS.sieg w hw).1 0
    rw [zero_add] at hb
    change nul (Z w) b ≠ 0 at hb
    have key : ∀ f : RegK Φ K₀, f.1 ⟨w, hw⟩ ∈ K₀ ⊔ IntermediateField.adjoin ℚ (rat (Z w)) := fun f => by
      obtain ⟨e, F, H, h1, h2, h3, h4⟩ := hS.gen f ⟨w, hw⟩
      have m := fun P : MP _ K₀ => aeval_mem (K₀ ⊔ IntermediateField.adjoin ℚ (rat (Z w))) (fun r : K₀ => (le_sup_left : K₀ ≤ _) r.2)
        (x := (nul (Z w) b)⁻¹ • nul (Z w)) (fun i => (le_sup_right : _ ≤ K₀ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, b, by
          rw [div_eq_inv_mul]; rfl⟩)) P
      have := div_mem (m F) (m H)
      rwa [aeval_smul h1, aeval_smul h2, mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hb)), ← h4 ⟨w, hw⟩, mul_div_cancel_right₀ _ h3] at this
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact key ⟨_, Subring.subset_closure (.inr (.inl rfl))⟩
    · exact key ⟨yy Φ i, Subring.subset_closure (.inl (Subring.subset_closure (.inr ⟨i, rfl⟩)))⟩
  · rintro _ ⟨b, b', rfl⟩
    obtain ⟨β, hβ⟩ := hS.th
    obtain ⟨ν, h0, hν⟩ := hβ w hw
    obtain ⟨c, r, hc⟩ := hF.zero
    have m : ∀ b, ν * nul (Z w) b ∈ Φ.fld w := fun b => by
      have := hν (β.symm b) 0
      rw [psi_zero, X0_zero, β.apply_symm_apply, (hc w hw).1] at this
      exact this ▸ reg_fld Φ w (c _).2
    rw [← mul_div_mul_left _ _ h0]
    exact div_mem (m b) (m b')

theorem algMem_of (hH : MinimalPolynomialRootsAreSheets) : AlgMem := by
  intro K₀ n g Φ Z c l _ hS hF
  obtain ⟨A, mo, h1, h2, -⟩ := hH K₀ n g Φ Z c hS (preRow K₀ n g Φ Z c l hS hF).1
  obtain ⟨z, hz⟩ := hF.dom.2.1.nonempty
  have := hS.fin
  obtain ⟨x, hx, hd⟩ : ∃ x : Fin n → ℂ, (∀ i, x i ∈ K₀) ∧ MvPolynomial.aeval x Φ.d ≠ 0 := by
    by_contra! h
    have : MvPolynomial.map (algebraMap _ ℂ) Φ.d = 0 := MvPolynomial.funext_set (fun _ => (K₀ : Set ℂ))
      (fun _ => Set.infinite_of_injective_forall_mem (f := ((↑) : ℕ → ℂ)) Nat.cast_injective fun a => natCast_mem K₀ a) fun x hx => by
        rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, h x fun i => hx i trivial, map_zero]
    refine hF.dom.2.2 z hz ?_
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, this, map_zero]
  have hA : A ≠ 1 := by
    rintro rfl
    simpa using ((h2 _ (hF.dom.2.2 z hz)).2 (Φ.a z)).2 ⟨z, hz, rfl, rfl⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (A.map (MvPolynomial.aeval x).toRingHom) (by
    rw [mo.degree_map]
    exact fun h => hA (mo.degree_le_zero_iff_eq_one.1 h.le))
  rw [Polynomial.IsRoot, Polynomial.eval_map] at ht
  obtain ⟨τ, hτ, rfl, rfl⟩ := ((h2 x hd).2 t).1 ht
  refine ⟨τ, hτ, ?_⟩
  have i1 : ∀ u ∈ K₀, IsIntegral ℚ u := fun u hu => (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨u, hu⟩ : K₀)).map K₀.val
  have i2 : IsIntegral K₀ (Φ.a τ) := by
    refine ⟨A.map (MvPolynomial.eval fun i => ⟨_, hx i⟩), mo.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← ht]
    congr 1
    ext <;> simp
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert (Φ.a τ) (Set.range (Φ.y τ)))) := by
    have : Finite (insert (Φ.a τ) (Set.range (Φ.y τ)) : Set ℂ) := (Set.finite_range _).insert _
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact isIntegral_trans (A := K₀) _ i2
    · exact i1 _ (hx i)
  exact IntermediateField.finiteDimensional_sup _ _

theorem chowRow_of (hT : TorusRow) : ChowRow := by
  intro K₀ n g Φ Z c l _ hS hF z hz x hx
  obtain ⟨β, hβ⟩ := hS.th
  obtain ⟨ν, h0, hν⟩ := hβ z hz
  obtain ⟨Θ, -, -, hP, -⟩ := hF.klein z hz
  have k : ∀ u, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i, Φ.θ i z (Φ.P z *ᵥ rc u) = κ * X0 (Z z) (β i) u := fun u => by
    refine ⟨(exp (-((Φ.η z *ᵥ rc u) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P z *ᵥ rc u + 0))))⁻¹ * ν, mul_ne_zero (inv_ne_zero (exp_ne_zero _)) h0, fun i => ?_⟩
    rw [mul_assoc, ← hν, Raw.Ψ, inv_mul_cancel_left₀ (exp_ne_zero _), add_zero]
  obtain ⟨u, a, hu⟩ := ((hT g _ (hS.sieg z hz).1).2.1 (x ∘ β.symm) ⟨fun h => hx.1 (funext fun i => by simpa using congrFun h (β i)), by
    rintro G ⟨⟨e, he⟩, hG⟩
    rw [← MvPolynomial.eval_rename]
    refine hx.2 _ ⟨⟨e, he.rename_isHomogeneous⟩, funext fun v => ?_⟩
    obtain ⟨u, rfl⟩ := Θ.onto v
    obtain ⟨κ, -, hκ⟩ := k u
    have : (fun i => Φ.θ i z (Θ.P *ᵥ rc u)) ∘ β.symm = κ • Xv (Z z) u := funext fun b => by simp [hP, hκ, Xv]
    rw [frm, MvPolynomial.eval_rename, this, D.eval_smul he, hG, mul_zero]
    rfl⟩).2
  obtain ⟨κ, h1, hκ⟩ := k u
  refine ⟨Φ.P z *ᵥ rc u, a / κ, fun i => ?_⟩
  rw [hκ, ← mul_assoc, div_mul_cancel₀ _ h1]
  simpa [Xv] using congrFun hu (β i)

end MumfordTateTateForms.LG.LevelRing
