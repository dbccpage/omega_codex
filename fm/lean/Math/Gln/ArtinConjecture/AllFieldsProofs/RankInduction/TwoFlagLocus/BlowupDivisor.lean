import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupBasic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} (k : ℕ)

abbrev frameHom (μ : Ser O (Option (WCo D k))) : 𝒰 O D.K (k + k + 1) →ₐ[O] Ser O (Option (WCo D k)) :=
  (frameSol (frameMat k μ) (blowupTautSolution O k)).hom O

theorem splitHom_eq : splitHom O k = frameHom (D := D) k (Ser.X O none) := rfl
theorem flagHom_eq : flagHom O k = frameHom (D := D) k (-Ser.X O none) := rfl

variable {k}

theorem const_frameSol_co {τ : Type} (c : SCo D.K (k + k + 1) → Ser O τ) (μ : Ser O τ)
    (hc : ∀ s, Ser.const O (c s) = 0) (hμ : Ser.const O μ = 0) (a : SCo D.K (k + k + 1)) :
    Ser.const O ((frameSol (frameMat k μ) (Sol.of c)).co a) = 0 := by
  rw [← Sol.co_map, frameSol_map, Sol.of_map]
  simp only [frameMat_map, hμ, frameMat_zero, frameSol_one]
  have : (⇑(Ser.const O) ∘ c) = fun _ => 0 := funext hc
  rw [this, Rep.sol_co_of]

theorem frameSol_co_mem {τ : Type} (c : SCo D.K (k + k + 1) → Ser O τ) (μ : Ser O τ)
    (hc : ∀ s, Ser.const O (c s) = 0) (hμ : Ser.const O μ = 0) (a : SCo D.K (k + k + 1)) :
    (frameSol (frameMat k μ) (Sol.of c)).co a ∈ maximalIdeal _ := by
  rw [Ser.mem_max_iff, const_frameSol_co c μ hc hμ a]
  exact zero_mem _

theorem blowupTautSolution_const (s : SCo D.K (k + k + 1)) :
    Ser.const O ((fun s => Ser.X O (some (.inl s)) : SCo D.K (k + k + 1) → Ser O (Option (WCo D k))) s) = 0 :=
  SerAux.const_X _

theorem frameHom_X (μ : Ser O (Option (WCo D k))) (hμ : Ser.const O μ = 0) (s : SCo D.K (k + k + 1)) :
    frameHom k μ (Ser.X O s) = (frameSol (frameMat k μ) (blowupTautSolution O k)).co s := by
  unfold frameHom Sol.hom
  exact Ser.ev_X (frameSol_co_mem _ μ blowupTautSolution_const hμ) s

theorem solutionInclusion_X_eq : ∀ s, solutionInclusion O (D := D) k (Ser.X O s) = Ser.X O (Sum.inl s) := by
  unfold solutionInclusion
  exact Ser.ev_X (fun _ => Ser.X_mem _)

theorem restriction_solutionInclusion (r : 𝒰 O D.K (k + k + 1)) : restrW O (D := D) k (solutionInclusion O (D := D) k r) = r := by
  have : (restrW O (D := D) k).comp (solutionInclusion O k) = AlgHom.id O _ := by
    refine Ser.hom_ext _ _ fun s => ?_
    simp only [AlgHom.comp_apply, solutionInclusion_X_eq, AlgHom.id_apply]
    unfold restrW
    rw [Ser.ev_X]
    · rfl
    · rintro (i | i)
      · exact Ser.X_mem _
      · exact zero_mem _
  exact congrArg (fun f => f r) this

theorem restr_frameHom (μ : Ser O (Option (WCo D k))) (hμ : Ser.const O μ = 0) (hμ' : restr O _ μ = 0)
    (r : 𝒰 O D.K (k + k + 1)) : restr O _ (frameHom k μ r) = solutionInclusion O k r := by
  have : (restrA (O := O)).comp (frameHom k μ) = solutionInclusion O k := by
    refine Ser.hom_ext _ _ fun s => ?_
    rw [AlgHom.comp_apply, frameHom_X μ hμ, solutionInclusion_X_eq, restrA_apply, ← Sol.co_map, frameSol_map]
    simp only [frameMat_map, hμ', frameMat_zero, frameSol_one, blowupTautSolution, Sol.of_map]
    rw [Rep.sol_co_of]
    simp [restr_X_some]
  exact congrArg (fun f => f r) this

theorem comap_centre'_frameHom (μ : Ser O (Option (WCo D k))) (hμ : Ser.const O μ = 0) (hμ' : restr O _ μ = 0)
    (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev) (b₀ : ℕ) :
    (centre' O k 𝔶 S b₀).comap (frameHom k μ) = (tied D b₀).locus 𝔶 S := by
  ext r
  simp only [centre', centre, Ideal.mem_comap, restr_frameHom μ hμ hμ', restriction_solutionInclusion]


section Le
variable {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev} {b₀ : ℕ}

theorem centre_prime (h : ((tied D b₀).locus 𝔶 S).IsPrime) : (centre O k 𝔶 S b₀).IsPrime :=
  Ideal.comap_isPrime _ _

theorem centre'_prime (h : ((tied D b₀).locus 𝔶 S).IsPrime) : (centre' O k 𝔶 S b₀).IsPrime :=
  haveI := centre_prime (O := O) (k := k) h
  Ideal.comap_isPrime _ _

theorem restr_mem_of_mem {a m : Ser O (WCo D k)} {x : Ser O (Option (WCo D k))}
    (hx : x ∈ (wAll O k S b₀).map (incl O (WCo D k)) ⊔ Ideal.span {incl O (WCo D k) a - incl O (WCo D k) m * Ser.X O none}) :
    restr O _ x ∈ wAll O k S b₀ ⊔ Ideal.span {a} := by
  have : (wAll O k S b₀).map (incl O (WCo D k)) ⊔ Ideal.span {incl O (WCo D k) a - incl O (WCo D k) m * Ser.X O none} ≤
      (wAll O k S b₀ ⊔ Ideal.span {a}).comap (restr O _) := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun w hw => ?_) (Ideal.span_le.2 ?_)
    · simp only [Ideal.mem_comap, restr_incl]
      exact Ideal.mem_sup_left hw
    · rintro _ rfl
      simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul, restr_incl, restr_X_none, mul_zero, sub_zero]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  exact this hx

theorem comap_sat_le (h : ((tied D b₀).locus 𝔶 S).IsPrime) (μ : Ser O (Option (WCo D k))) (hμ : Ser.const O μ = 0)
    (hμ' : restr O _ μ = 0) (a m : Ser O (WCo D k)) :
    (sat ((wAll O k S b₀).map (incl O (WCo D k)) ⊔ Ideal.span {incl O (WCo D k) a - incl O (WCo D k) m * Ser.X O none})
      (centre' O k 𝔶 S b₀)).comap (frameHom k μ) ≤
      (sat (wAll O k S b₀ ⊔ Ideal.span {a}) (centre O k 𝔶 S b₀)).comap (solutionInclusion O k) := by
  intro r hr
  rw [Ideal.mem_comap, mem_sat (centre'_prime h)] at hr
  obtain ⟨u, hu, hm⟩ := hr
  rw [Ideal.mem_comap, mem_sat (centre_prime h)]
  refine ⟨restr O _ u, hu, ?_⟩
  have := restr_mem_of_mem hm
  rwa [map_mul, restr_frameHom μ hμ hμ'] at this

end Le
end ArtinAllFieldsProofs.TwoFlagLocus.B
