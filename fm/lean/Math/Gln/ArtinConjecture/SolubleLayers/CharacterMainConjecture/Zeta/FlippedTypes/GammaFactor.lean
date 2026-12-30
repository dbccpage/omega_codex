import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.AvatarAboveP
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.InverseGamma
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctionExistence

namespace ArtinSoluble.C.Zeta.TateFactors
open Z
variable {F : IntermediateField ℚ Qb} [NumberField F] {η : AutomorphicRepresentationsGL.Hecke F} {r : ℝ}

theorem Gen.bracket_insert_eq_gamma_inv_mul (h : Gen η r) {S T : Set (Pl F)} {v} (fin : S.Finite) (le : T ⊆ S) (m : v ∈ S) (n : v ∉ T) (s : sa η v ≠ 1) :
    br η S (insert v T) 0 = (ga η v 0)⁻¹ * br η S T 0 := by
  obtain ⟨g, d, e⟩ := exists_num η v
  have le' := Set.subset_diff_singleton le n
  have key (s) (k : eu η v s ≠ 0) : g s * br η (S \ {v}) T s = (ga η v s)⁻¹ * br η S T s := by
    have := h.bracket_insert_eq_eulerFactor_mul (v := v) fin.diff le' (by simp) s
    rw [Set.insert_diff_self_of_mem m] at this
    rw [this, e, ← mul_assoc, div_mul_cancel₀ _ k]
  have : IsEntireLGammaQuotient η S (insert v T) (g * br η (S \ {v}) T) := ⟨d.mul (h.isEntireLGammaQuotient_bracket fin.diff le').1, 1 - r, fun s hs =>
    (h.isLGammaQuotientAt_bracket fin le hs).imp fun L k => ⟨k.1, by
      rw [Pi.mul_apply, key s (h.eulerFactor_ne_zero (by linarith)), k.2, finprod_mem_insert _ n (fin.subset le), mul_left_comm]⟩⟩
  rw [this.eq]; exact key 0 (by simpa [eu, sub_eq_zero] using s.symm)

theorem gammaFactor_ne_zero₂ (h : ∀ y, ‖(η.χ y : ℂ)‖ = AutomorphicRepresentationsGL.abI y ^ r) (v : Pl F) (r0 : r ≠ 0) : sa η v ≠ 1 ∧ (r ≠ 1 → ga η v 0 ≠ 0) := by
  have (x : WeilDeligneTheory.Pt) (χ : x.Kˣ →* ℂˣ) (c : Continuous χ) (n : ‖(χ (SymplecticTransfer.unif x.v) : ℂ)‖ = ((x.v.asIdeal.absNorm : ℝ) ^ r)⁻¹) :
      sat x χ ≠ 1 ∧ (r ≠ 1 → gam x χ 0 ≠ 0) := by
    have inj {s} := (Real.rpow_right_inj (y := r) (z := s) (one_pos.trans (one_lt_abs x.v)) (one_lt_abs x.v).ne').1
    have a : sat x χ ≠ 1 := by
      unfold sat; split_ifs
      · exact fun e => r0 (inj (by simpa [e] using n.symm))
      · simp
    refine ⟨a, fun r1 => ?_⟩
    have b : (x.q : ℂ) ≠ sat x χ⁻¹ := by
      unfold sat; split_ifs
      · exact fun e => r1 (inj (by simpa [n, ClassFieldsTheory.H.q_eq] using congrArg norm e.symm))
      · exact ClassFieldsTheory.H.q_ne x
    simpa [gam, tateEpsilonFactor, tate_ne c, sub_eq_zero, a.symm, Complex.cpow_neg_one, eq_mul_inv_iff_mul_eq₀ (ClassFieldsTheory.H.q_ne x)] using b
  refine this (WeilDeligneTheory.ptV F v) _ (η.loc_cont v) (show ‖(η.loc v (SymplecticTransfer.unif v) : ℂ)‖ = ((v.asIdeal.absNorm : ℝ) ^ r)⁻¹ from ?_)
  rw [η.loc_apply, h, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, norm_eq v, ord_uniformizer₂, zpow_neg_one, Real.inv_rpow (by positivity)]

open Rec in
theorem gammaFactor_inv_eq_invGamma {p : ℕ} [Fact p.Prime] {B : Base p} {g : GQ} {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
    {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K)
    (hK : ∀ s, s ∈ K.fixingSubgroup ↔ B.loc g s ∈ grp F) : ∃ (C : ℂ_[p]) (a : K), ‖C‖ * rootDisc p K = 1 ∧ ‖a‖ = 1 ∧
    ∀ χ k (η : AutomorphicRepresentationsGL.Hecke F) (ψ : Rec.Char p 𝒢) l, IsAlg B (grp F) χ k → IsPadicAvatar₂ B.ι η χ →
      (∀ s : K.fixingSubgroup, ψ.toC (A.gal s) = χ (B.loc g s)) → HasIntegerWeights (ψ.on A.art) l →
      (sa η (pl F (B.inducedPlace g)) = 1 ↔ ∀ b ≠ 0, smooth (ψ.on A.art) l b = 1) ∧ (sa η (pl F (B.inducedPlace g)) ≠ 1 →
        B.ι (ga η (pl F (B.inducedPlace g)) 0)⁻¹ = C * smooth (ψ.on A.art) l a * Rec.invGamma z U (smooth (ψ.on A.art) l)) := by
  obtain ⟨j, hj, c⟩ := exists_compl hK
  obtain ⟨C, b, hC, b1, H⟩ := TateFactorsClassNumber.Lat.IsCompl.gam_eq (x := WeilDeligneTheory.ptV F (pl F (B.inducedPlace g))) c B.ι z U
  exact ⟨C, b, hC, b1, fun χ k η ψ l a v e w => H _ ⟨⟨smooth (ψ.on A.art) l, by simp [smooth]⟩, by simp [smooth, algChar],
    fun _ _ => by simp [smooth, LF.algChar_mul, mul_div_mul_comm]⟩ (η.loc_cont _) (fun _ => LF.smooth_eventually w) (smooth_eq hK hj e a v w)⟩

end ArtinSoluble.C.Zeta.TateFactors

namespace ArtinSoluble.C
open Z PadicHodge Rec
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {G : Subgroup GQ} {g : GQ} {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢)
  (hK : ∀ s, s ∈ K.fixingSubgroup ↔ B.loc g s ∈ G) (z : P.Roots p) (U : Unif p K)
include hK

theorem IsAlg.hasWts {χ : GQ → ℂ_[p]} {k : GQ → ℤ} (a : IsAlg B G χ k) {ψ : Rec.Char p 𝒢}
    (e : ∀ s : K.fixingSubgroup, ψ.toC (A.gal s) = χ (B.loc g s)) :
    ∃ l, HasIntegerWeights (ψ.on A.art) l ∧ (∀ s, l (Rec.emb K s) = k (g * B.loc g s)) ∧
      (k 1 + k Qb.conj ≠ 0 → (∃ a ≠ 0, smooth (ψ.on A.art) l a ≠ 1) ∧
        (k 1 + k Qb.conj ≠ 2 → Rec.invGamma z U (smooth (ψ.on A.art) l) ≠ 0)) := by
  obtain ⟨F, _, rfl⟩ := Zeta.exists_field (Z.PadicHeckeCharacter.isAlg_iff.1 a).1
  obtain ⟨j, hj, -⟩ := Zeta.TateFactors.exists_compl hK
  obtain ⟨cx, eq, -⟩ := Zeta.TateFactors.exists_complexEmbeddings_above hK hj
  obtain ⟨η, κ, v, al, hκ⟩ := Zeta.TateFactors.exists_hecke a
  have hl (s) : (κ ∘ cx) (Rec.emb K s) = k (g * B.loc g s) := by simp [eq, hκ]
  have w := (Zeta.TateFactors.hasWts_iff hK e a).2 hl
  obtain ⟨C, b, -, -, H⟩ := Zeta.TateFactors.gammaFactor_inv_eq_invGamma A z U hK
  obtain ⟨triv, val⟩ := H χ k η ψ _ a v e w
  obtain ⟨r, hr⟩ := ((AutomorphicRepresentationsGL.heckeAbs F).2 η).1
  have wt := LocalCoefficients.Gal.alg_abs η al hr (Zeta.emb F 1)
  simp only [Zeta.TateFactors.conj_emb, Pi.neg_apply, hκ, mul_one, Int.cast_add, Int.cast_neg] at wt
  refine ⟨_, w, hl, fun n0 => ?_⟩
  obtain ⟨s, t⟩ := Zeta.TateFactors.gammaFactor_ne_zero₂ hr (Zeta.pl F (B.inducedPlace g)) fun h => n0 (by rify; linarith)
  refine ⟨by simpa only [not_forall, exists_prop] using triv.not.1 s, fun n2 h => t (fun h => n2 (by rify; linarith)) ?_⟩
  simpa [h] using val s

theorem Typ.Good.val_gamma (h : t.Good) : ∃ (C : ℂ_[p]) (a : K), ‖C‖ * rootDisc p K = 1 ∧ ‖a‖ = 1 ∧
    ∀ S I χ k (ψ : Rec.Char p 𝒢) l, IsLev p G S → IsFinitePlaceSet G I → I ⊆ S → B.inducedPlace g ∉ I → Z.IsChar G S χ → IsAlg B G χ k → t.Crit k →
      (∀ s : K.fixingSubgroup, ψ.toC (A.gal s) = χ (B.loc g s)) → HasIntegerWeights (ψ.on A.art) l → (∃ a ≠ 0, smooth (ψ.on A.art) l a ≠ 1) →
      t.val G S (I ∪ primeOf G (B.inducedPlace g)) χ =
        C * smooth (ψ.on A.art) l a * Rec.invGamma z U (smooth (ψ.on A.art) l) * t.val G S I χ := by
  by_cases o : IsOpen (G : Set GQ)
  swap
  · obtain ⟨b, -, e⟩ := exists_intBasis p K
    exact ⟨_⁻¹, 1, by rw [norm_inv, e]; exact inv_mul_cancel₀ rootDisc_pos.ne', norm_one,
      fun _ _ _ _ _ _ _ _ _ _ _ a => (o (Z.PadicHeckeCharacter.isAlg_iff.1 a).1).elim⟩
  obtain ⟨F, _, rfl⟩ := Zeta.exists_field o
  obtain ⟨C, b, hC, b1, H⟩ := Zeta.TateFactors.gammaFactor_inv_eq_invGamma A z U hK
  refine ⟨C, b, hC, b1, fun S I χ k ψ l hS hI sub n _ a c e w ⟨x, x0, hx⟩ => ?_⟩
  obtain ⟨η, κ, v, -⟩ := Zeta.TateFactors.exists_hecke a
  obtain ⟨r, gen⟩ := Zeta.TateFactors.exists_gen h a c v
  obtain ⟨triv, val⟩ := H χ k η ψ _ a v e w
  have s := triv.not.2 fun h => hx (h x x0)
  have im : Zeta.pl F '' primeOf (Zeta.grp F) (B.inducedPlace g) = {Zeta.pl F (B.inducedPlace g)} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, (Zeta.place_eq_iff_exists_smul F).1 rfl, rfl⟩, Set.forall_mem_image.2 fun _ m => ((Zeta.place_eq_iff_exists_smul F).2 m).symm⟩
  rw [Zeta.TateFactors.val_eq a v, Zeta.TateFactors.val_eq a v, Set.image_union, im, Set.union_singleton, gen.bracket_insert_eq_gamma_inv_mul (Zeta.finite_place_image F hS.finite)
    (Set.image_mono sub) ⟨_, hS.above _ (B.char_inducedPlace g), rfl⟩ (by rwa [Zeta.Dist.place_mem_image_iff hI]) s, map_mul, val s, mul_left_comm]

end ArtinSoluble.C
