import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Hull
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Filter Topology Polynomial MulAction

namespace Specialise

theorem exists_eventually_eq {α X : Type} (U : Ultrafilter α) {f : α → X} {s : Set X} (hs : s.Finite)
    (h : ∀ᶠ k in U, f k ∈ s) : ∃ x, ∀ᶠ k in U, f k = x :=
  ((U.eventually_exists_mem_iff hs).1 (h.mono fun k hk => ⟨f k, hk, rfl⟩)).imp fun _ => And.right

theorem exists_ringHom_of_tendsto {α B : Type} [Ring B] {F : Filter α} [F.NeBot] (φ : α → B →+* ℂ)
    {f : B → ℂ} (h : ∀ b, Tendsto (φ · b) F (𝓝 (f b))) : ∃ χ : B →+* ℂ, ⇑χ = f :=
  ⟨.mk' (monoidHomOfTendsto f φ (tendsto_pi_nhds.2 h))
    (addMonoidHomOfTendsto f φ (tendsto_pi_nhds.2 h)).map_add, rfl⟩

section
variable {Γ B k : Type} [Group Γ] [CommRing B] [MulSemiringAction Γ B] [CommRing k] [IsDomain k]
  (f f' : B →+* k)

omit [IsDomain k] in
theorem map_eq_of_smul_eq (h : ∀ b, (∀ σ : Γ, σ • b = b) → f b = f' b) (P : B[X])
    (hP : ∀ σ : Γ, σ • P = P) : P.map f = P.map f' := ext fun n => by
  simpa only [coeff_map] using h (P.coeff n) fun σ => by rw [← coeff_smul, hP]

theorem exists_apply_smul_eq (h : ∀ b, (∀ σ : Γ, σ • b = b) → f b = f' b) {b : B}
    (hb : (orbit Γ b).Finite) : ∃ σ : Γ, f (σ • b) = f' b := by
  have := hb.fintype
  have H := congrArg (eval (f' b) · = 0) <| map_eq_of_smul_eq f f' h (∏ x : orbit Γ b, (X - C x.1))
    fun σ => Finset.smul_prod'.trans (Fintype.prod_equiv (toPerm σ) _ _ fun x => by simp [smul_sub, smul_C])
  simp only [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at H
  obtain ⟨⟨_, σ, rfl⟩, -, e⟩ := H.mpr ⟨⟨b, mem_orbit_self b⟩, by simp⟩
  exact ⟨σ, Eq.symm (by simpa [sub_eq_zero] using e)⟩

theorem exists_forall_apply_smul_eq (h : ∀ b, (∀ σ : Γ, σ • b = b) → f b = f' b)
    (fin : ∀ b : B, (orbit Γ b).Finite) (b : ℕ → B) (n : ℕ) :
    ∃ σ : Γ, ∀ i < n, f (σ • b i) = f' (b i) := by
  have hP (P : B[X]) : (orbit Γ P).Finite := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      exact (hP.image2 (· + ·) hQ).subset <| Set.range_subset_iff.2 fun σ =>
        ⟨_, mem_orbit _ σ, _, mem_orbit _ σ, (smul_add ..).symm⟩
    | monomial i b =>
      exact ((fin b).image (monomial i)).subset <| Set.range_subset_iff.2 fun σ =>
        ⟨_, mem_orbit _ σ, (smul_monomial ..).symm⟩
  obtain ⟨σ, e⟩ := exists_apply_smul_eq (mapRingHom f) (mapRingHom f') (map_eq_of_smul_eq f f' h)
    (hP ((PowerSeries.mk b).trunc n))
  exact ⟨σ, fun i hi => by simpa [PowerSeries.coeff_trunc, hi] using congrArg (coeff · i) e⟩

end

theorem finite_range_apply {R : Type} [CommRing R] [Algebra R ℂ] {c : ℂ} (h : IsIntegral R c) :
    (Set.range fun σ : ℂ ≃ₐ[R] ℂ => σ c).Finite :=
  ((minpoly R c).rootSet_finite ℂ).subset <| Set.range_subset_iff.2 fun σ =>
    mem_rootSet'.2 ⟨((minpoly.monic h).map _).ne_zero, by simp [aeval_algHom_apply]⟩

theorem exists_conj_integralClosure {R : Type} [CommRing R] [Algebra R ℂ]
    (hR : Countable (integralClosure R ℂ)) (f f' : integralClosure R ℂ →+* ℂ)
    (h : ∀ b, (∀ σ : ℂ ≃ₐ[R] ℂ, σ • b = b) → f b = f' b) : ∃ σ : ℂ ≃ₐ[R] ℂ, ∀ b, f (σ • b) = f' b := by
  obtain ⟨e, he⟩ := exists_surjective_nat (integralClosure R ℂ)
  choose σ hσ using exists_forall_apply_smul_eq f f' h (fun b =>
    ((finite_range_apply b.2).preimage Subtype.val_injective.injOn).subset
      (Set.range_subset_iff.2 fun σ => ⟨σ, rfl⟩)) e
  choose χ hχ using fun b : integralClosure R ℂ => exists_eventually_eq (hyperfilter ℕ) (f := (σ · b))
    (finite_range_apply b.2) (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨χ, rfl⟩ := exists_ringHom_of_tendsto (f := χ)
    (fun n => (σ n : ℂ →+* ℂ).comp (integralClosure R ℂ).val.toRingHom)
    fun b => tendsto_nhds_of_eventually_eq (hχ b)
  obtain ⟨τ, hτ⟩ := Forms.Prym.Embeddings.exists_conj (integralClosure R ℂ).val.toRingHom χ
    Subtype.val_injective fun a b k => by
      obtain ⟨n, ha, hb⟩ := ((hχ a).and (hχ b)).exists
      exact Subtype.ext ((σ n).injective (by rw [ha, hb, k]))
  refine ⟨.ofRingEquiv (f := τ) fun r => ?_, he.forall.2 fun i => ?_⟩
  · obtain ⟨n, hn⟩ := (hχ (algebraMap R _ r)).exists
    exact ((hτ _).trans hn.symm).trans ((σ n).commutes r)
  · obtain ⟨n, hn, hi⟩ := ((hχ (e i)).and (Nat.hyperfilter_le_atTop (eventually_gt_atTop i))).exists
    exact (congrArg f (Subtype.ext ((hτ _).trans hn.symm))).trans (hσ n i hi)

variable {G : Set ℂ}

theorem IsNormal.exists_conj (normal : IsNormal G) (hG : G.Finite) (f f' : hull G →+* ℂ)
    (h : ∀ c : hull G, c.1 ∈ G → f c = f' c) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) ∧ ∀ c : hull G, ∃ k : σ c ∈ hull G, f ⟨σ c, k⟩ = f' c := by
  let j : Algebra.adjoin ℚ G →+* hull G := algebraMap _ (integralClosure (Algebra.adjoin ℚ G) ℂ)
  have e : (f.comp j).toRatAlgHom = (f'.comp j).toRatAlgHom := AlgHom.adjoin_ext fun c k => h _ k
  obtain ⟨σ, hσ⟩ := exists_conj_integralClosure (R := Algebra.adjoin ℚ G) (countable_hull hG) f f'
    fun b hb => DFunLike.congr_fun e ⟨b, normal b b.2 fun σ k => congrArg Subtype.val <|
      hb <| .ofRingEquiv (f := σ) fun r =>
        AlgHom.adjoin_le_equalizer σ.toRingHom.toRatAlgHom (.id ℚ ℂ) k r.2⟩
  exact ⟨σ.toRingEquiv, fun c k => σ.commutes ⟨c, Algebra.subset_adjoin k⟩,
    fun c => ⟨IsIntegral.map σ c.2, hσ c⟩⟩

end Specialise

open Specialise in
theorem liftsExist : LiftsExist := fun G₀ => by
  obtain ⟨G, le, hG, normal⟩ := exists_isNormal G₀
  refine ⟨G, le, fun _ k => mem_algebraicOver_of_mem_hull (hG k), fun ψ h σ' k => ?_⟩
  obtain ⟨σ, hσ, H⟩ := normal.exists_conj G.finite_toSet (toRingHom h) (σ'.toRingHom.comp (toRingHom h))
    fun c hc => (k c hc).symm
  exact ⟨σ, hσ, fun c hc => (H ⟨c, hc⟩).2⟩

end MainClauses.AnabelianReciprocity.ProP.Index
