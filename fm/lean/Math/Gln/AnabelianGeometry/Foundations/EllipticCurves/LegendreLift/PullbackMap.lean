import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Statement
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Monomial
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section U2J
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem boundedLaurentRing_norm_const {r' : ℕ} {S' K : Type} [NormedField S'] [NormedCommRing K] (L : Lr r' S' K) (s : S') :
    ‖L.c s‖ = ‖s‖ := by
  apply le_antisymm
  · exact (L.nr _ ‖s‖ (norm_nonneg _)).2 fun j i => by
      rw [L.cs]; split_ifs <;> simp
  · have := (L.nr (L.c s) ‖L.c s‖ (norm_nonneg _)).1 le_rfl 0 0
    rwa [L.cs, if_pos rfl] at this

theorem bundledCover_norm_prime_lt_one (S : Sv P r) : ‖(l : S.K)‖ < 1 := by
  have h1 : (l : S.K) = S.C.c (l : ℂ_[l]) := by rw [map_natCast]
  rw [h1, boundedLaurentRing_norm_const S.C.toLr]
  have h2 : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rw [← h2, PadicComplex.norm_extends']
  exact Padic.norm_p_lt_one

omit [Fact l.Prime] in
theorem smul_at_succ_eq_at {K : Type} [NormedCommRing K] (C : Ce K) (z : C.Z l) (n : ℕ) :
    l • C.at z (n + 1) = C.at z n := by
  have h := z.2
  simp only [CompatibleDivisionSequences, AddMonoidHom.mem_ker] at h
  have := congrFun h n
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply,
    AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at this
  have := congrArg Subtype.val this
  simpa [Ce.at] using this

end U2J

section U2J2
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem exists_linearMap_up (hN2 : N2) (hN4 : N4) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ) (ρ₀ : ℝ)
    (h0 : 0 ≤ ρ₀) (h1 : ρ₀ < 1) (φ : Pt E.la.1 → S.C.toCe.Q)
    (hφ1 : ∀ p ∈ NearOriginSubgroup E.la.1 1, φ p ∈ S.C.toCe.G 1 ∧ (∀ δ, 0 ≤ δ → p ∈ NearOriginSubgroup E.la.1 δ → φ p ∈ S.C.toCe.G (max δ ρ₀)) ∧
      ∀ p' ∈ NearOriginSubgroup E.la.1 1, φ (p + p') - φ p - φ p' ∈ S.C.toCe.G ρ₀)
    (hφ2 : ∀ (p₀ p₁ : Pt E.la.1) x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → ‖x₀‖ ≤ 1 → (∀ j, e j = 0 → ‖x₀ - S.C.co x' j 0‖ = 1) →
      ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
      φ (p₁ - p₀) + S.C.toCe.cl (1 - S.C.c ((x₁ - x₀) / (y₁ + y₀)) * (y' + S.C.c y₀) * Ring.inverse (x' - S.C.c x₀)) ∈ S.C.toCe.G ρ₀) :
    ∃ J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z, Up E S x' y' e J' := by
  obtain ⟨-, -, -, -, -, -, hGa⟩ := E.ok
  have hGE := hGa.2.2.1
  have hadd := hGa.2.1
  let γh : E.C.toCe.G 1 →+ Pt E.la.1 := AddMonoidHom.mk' (fun g => E.γ g.1) (fun g g' => hadd _ g.2 _ g'.2)
  have hγEb : ∀ g ∈ E.C.toCe.G 1, E.γ g ∈ NearOriginSubgroup E.la.1 1 := fun g hg => by
    have : E.γ g ∈ E.γ '' (E.C.toCe.G 1 : Set _) := ⟨g, hg, rfl⟩
    rwa [hGE 1 zero_le_one] at this
  have hφn : ∀ p ∈ NearOriginSubgroup E.la.1 1, ∀ n : ℕ, φ (n • p) - n • φ p ∈ S.C.toCe.G ρ₀ := by
    intro p hp n
    induction n with
    | zero =>
      have := (hφ1 0 (zero_mem _)).2.2 0 (zero_mem _)
      rw [add_zero, sub_self, zero_sub] at this
      have := neg_mem this
      rw [neg_neg] at this
      simpa using this
    | succ n ih =>
      have hnp : n • p ∈ NearOriginSubgroup E.la.1 1 := nsmul_mem hp n
      have h3 := (hφ1 _ hnp).2.2 p hp
      rw [succ_nsmul, succ_nsmul]
      have e : φ (n • p + p) - (n • φ p + φ p) = (φ (n • p + p) - φ (n • p) - φ p) + (φ (n • p) - n • φ p) := by abel
      rw [e]
      exact add_mem h3 ih
  have hat1 : ∀ (z : E.toSv.Z) n, E.toSv.at z n ∈ E.C.toCe.G 1 := fun z n => (z.1 n).2
  have hs : ∀ (z : E.toSv.Z) n, φ (E.γ (E.toSv.at z n)) ∈ S.C.toCe.G 1 ∧
      l • φ (E.γ (E.toSv.at z (n + 1))) - φ (E.γ (E.toSv.at z n)) ∈ S.C.toCe.G ρ₀ := by
    intro z n
    refine ⟨(hφ1 _ (hγEb _ (hat1 z n))).1, ?_⟩
    have hsy := smul_at_succ_eq_at E.C.toCe z n
    have hγl : E.γ (E.toSv.at z n) = l • E.γ (E.toSv.at z (n + 1)) := by
      have hm := map_nsmul γh l ⟨_, hat1 z (n + 1)⟩
      have hc : ((l • (⟨_, hat1 z (n + 1)⟩ : E.C.toCe.G 1) : E.C.toCe.G 1) : E.C.toCe.Q) = E.toSv.at z n := by
        rw [AddSubgroup.coe_nsmul]; exact hsy
      simp only [γh, AddMonoidHom.mk'_apply] at hm
      rw [hc] at hm
      exact hm
    have h3 := hφn _ (hγEb _ (hat1 z (n + 1))) l
    rw [hγl]
    have e : l • φ (E.γ (E.toSv.at z (n + 1))) - φ (l • E.γ (E.toSv.at z (n + 1))) =
        -(φ (l • E.γ (E.toSv.at z (n + 1))) - l • φ (E.γ (E.toSv.at z (n + 1)))) := by abel
    rw [e]
    exact neg_mem h3
  have hl := bundledCover_norm_prime_lt_one S
  have hlE := bundledCover_norm_prime_lt_one E.toSv
  have hPr : l.Prime := Fact.out
  have hex : ∀ z : E.toSv.Z, ∃! w : S.Z, ∀ n, S.C.toCe.at w n - φ (E.γ (E.toSv.at z n)) ∈ S.C.toCe.G ρ₀ := fun z =>
    hN2 l S.K S.C.toCe ρ₀ (fun n => φ (E.γ (E.toSv.at z n))) hPr hl h0 h1 (hs z)
  choose J hJ hJu using hex
  have hatadd : ∀ {K' : Type} [NormedCommRing K'] (C' : Ce K') (w w' : C'.Z l) n, C'.at (w + w') n = C'.at w n + C'.at w' n :=
    fun _ _ _ _ => rfl
  have hJadd : ∀ z z', J (z + z') = J z + J z' := by
    intro z z'
    refine (hJu (z + z') (J z + J z') fun n => ?_).symm
    rw [hatadd, show E.toSv.at (z + z') n = E.toSv.at z n + E.toSv.at z' n from hatadd E.C.toCe z z' n,
      hadd _ (hat1 z n) _ (hat1 z' n)]
    have h3 := (hφ1 _ (hγEb _ (hat1 z n))).2.2 _ (hγEb _ (hat1 z' n))
    have e : S.C.toCe.at (J z) n + S.C.toCe.at (J z') n - φ (E.γ (E.toSv.at z n) + E.γ (E.toSv.at z' n)) =
        (S.C.toCe.at (J z) n - φ (E.γ (E.toSv.at z n))) + (S.C.toCe.at (J z') n - φ (E.γ (E.toSv.at z' n))) -
          (φ (E.γ (E.toSv.at z n) + E.γ (E.toSv.at z' n)) - φ (E.γ (E.toSv.at z n)) - φ (E.γ (E.toSv.at z' n))) := by abel
    rw [e]
    exact sub_mem (add_mem (hJ z n) (hJ z' n)) h3
  let Jh : E.toSv.Z →+ S.Z := AddMonoidHom.mk' J hJadd
  have hCt : E.C.toCe.IsRadiusContinuous S.C.toCe Jh := by
    refine ⟨1 / 2, by norm_num, max (1 / 2) ρ₀, max_lt (by norm_num) h1, fun z n hz => ?_⟩
    have hγ : E.γ (E.toSv.at z n) ∈ NearOriginSubgroup E.la.1 (1 / 2) := by
      have : E.γ (E.toSv.at z n) ∈ E.γ '' (E.C.toCe.G (1 / 2) : Set _) := ⟨_, hz, rfl⟩
      rwa [hGE _ (by norm_num)] at this
    have h3 := (hφ1 _ (hγEb _ (hat1 z n))).2.1 (1 / 2) (by norm_num) hγ
    have e : S.C.toCe.at (Jh z) n = (S.C.toCe.at (J z) n - φ (E.γ (E.toSv.at z n))) + φ (E.γ (E.toSv.at z n)) := by
      simp [Jh]
    rw [e]
    exact add_mem (class_filtration_mono _ (le_max_right _ _) (hJ z n)) h3
  have hlin := (hN4 l E.K E.C.toCe hlE).2 S.K S.C.toCe hl |>.2 Jh E.V.md.2.1 S.V.md.2.1 hCt
  let J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z := { toFun := J, map_add' := hJadd, map_smul' := fun c z => hlin c z }
  refine ⟨J', fun δ hδ => ⟨max (max δ 0) ρ₀, max_lt (max_lt hδ one_pos) h1, φ, fun p hp => ⟨(hφ1 p hp).1, fun hpδ => ?_, fun p' hp' => ?_⟩,
    fun z n => ?_, fun p₀ p₁ x₀ y₀ x₁ y₁ h₀ h₁ hO hy hx1 hy1 => ?_⟩⟩
  · exact (hφ1 p hp).2.1 _ (le_max_right _ _) (nearOriginSubgroup_mono₃ _ (le_max_left _ _) hpδ)
  · exact class_filtration_mono _ (le_max_right _ _) ((hφ1 p hp).2.2 p' hp')
  · exact class_filtration_mono _ (le_max_right _ _) (hJ z n)
  · exact class_filtration_mono _ (le_max_right _ _) (hφ2 p₀ p₁ x₀ y₀ x₁ y₁ h₀ h₁ hO.1 hO.2 hy hx1 hy1)
end U2J2

end PadicSections.G.LocalCurveModels
