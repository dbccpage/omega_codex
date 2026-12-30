import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualSystems.TorsionPoints
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
namespace DualSystemBaseCase
section S
variable {l : ℕ} {κ F : Type} [Field κ] [Field F] [Algebra κ F]

def hasPartialDualSystem (a : κ) (C : PtL a F → Prop) (k : ℕ) : Prop :=
  ∃ (u u' : Fin k → PtL a F) (N : ℕ), 0 < N ∧ (∀ i, IsNonconstantPoint a (u i) ∧ C (u i)) ∧
    ∀ i j P, pu a (u' i) (pl a (u j) P) = if i = j then N • P else 0

theorem isRationalEndomorphism_common_pow_smul (hT0 : T0) [IsAlgClosed κ] {a : κ} (ha : IsLegendreParameter a) {k : ℕ} (f : Fin k → AddMonoid.End (Pt a)) (r : Fin k → ℕ)
    (hr : ∀ i, IsRationalEndomorphism a (Set.range (algebraMap κ κ)) ((l ^ r i) • f i)) :
    ∀ i, IsRationalEndomorphism a (Set.range (algebraMap κ κ)) ((l ^ (∑ j, r j)) • f i) := by
  intro i
  have hle : r i ≤ ∑ j, r j := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have e : (l ^ (∑ j, r j)) • f i = ((l ^ (∑ j, r j - r i)) • (1 : AddMonoid.End (Pt a))) * ((l ^ r i) • f i) := by
    refine DFunLike.ext _ _ (fun Q => ?_)
    show l ^ (∑ j, r j) • f i Q = l ^ (∑ j, r j - r i) • (l ^ r i • f i Q)
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel hle]
  rw [e]
  exact ((isRationalEndomorphism_closure_and_isogeny hT0 a ha).2 _ _ (ConstantExtensionPoints.isRationalEndomorphism_nsmul_one₂ (K := κ) hT0 a ha _) (hr i)).2.1


theorem complete_or_hasPartialDualSystem_succ (hT0 : T0) (hT1 : T1) (hE2 : E2) (hE3 : E3) (hXt : IsConstantFieldExtension₄ l κ F κ F) {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a)
    (C : PtL a F → Prop)
    (hmod : ∀ w : PtL a F, IsNonconstantPoint a w → ∃ (w' : PtL a F) (c : ℤ), IsNonconstantPoint a w' ∧ C w' ∧ ∀ y ∈ P0 κ F, pu a w' y = c • pu a w y)
    {k : ℕ} (u u' : Fin k → PtL a F) (N : ℕ) (hN : 0 < N) (hu : ∀ i, IsNonconstantPoint a (u i) ∧ C (u i))
    (hd : ∀ i j P, pu a (u' i) (pl a (u j) P) = if i = j then N • P else 0) :
    (∀ v : PtL a F, ∀ x ∈ P0 κ F, pu a v (N • x - ∑ i, pl a (u i) (pu a (u' i) x)) = 0) ∨ hasPartialDualSystem a C (k + 1) := by
  obtain ⟨hl, -, hκ, -, -, hF, -, -, -⟩ := id hXt
  have := hκ
  have ha : IsLegendreParameter a := hS.1
  let puH := ConstantExtensionPoints.pushforwardHom₂ hE2 a hF ha
  have hsm : ∀ (n : ℕ) (f : Pic κ F →+ Pt a) y, (n • f) y = n • f y := fun _ _ _ => rfl
  have hpl0 : ∀ w, IsNonconstantPoint a w → ∃ d > 0, ∀ P, pl a w P ∈ P0 κ F ∧ pu a w (pl a w P) = d • P :=
    fun w hw => (hE3 κ F a hF ha w hw).2.2.1
  have hplP0 : ∀ w, IsNonconstantPoint a w → ∀ P, pl a w P ∈ P0 κ F := fun w hw P => by
    obtain ⟨d, -, hdd⟩ := hpl0 w hw; exact (hdd P).1
  by_cases hall : ∀ v : PtL a F, ∀ x ∈ P0 κ F, pu a v (N • x - ∑ i, pl a (u i) (pu a (u' i) x)) = 0
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨v, x, hx, hne⟩ := hall
  choose r hr using fun i => (exists_point_pu_eq_endomorphism hT1 hXt hS v).1 (u i) (hu i).1
  have hRe := isRationalEndomorphism_common_pow_smul hT0 ha (fun i => (pu a v).comp (pl a (u i))) r hr
  set R := ∑ j, r j with hR
  choose w hw using fun i => (exists_point_pu_eq_endomorphism hT1 hXt hS (u' i)).2 _ (hRe i)
  set W : PtL a F := (l ^ R * N) • v - ∑ i, w i with hWdef
  have hpuW : ∀ y ∈ P0 κ F, pu a W y = (l ^ R) • pu a v (N • y - ∑ i, pl a (u i) (pu a (u' i) y)) := by
    intro y hy
    have e3 : ∀ i, puH (w i) y = l ^ R • pu a v (pl a (u i) (pu a (u' i) y)) := fun i => hw i y hy
    show puH W y = _
    rw [hWdef, map_sub, map_nsmul, map_sum, AddMonoidHom.sub_apply, AddMonoidHom.finsetSum_apply]
    simp only [e3]
    rw [map_sub, map_nsmul, map_sum, smul_sub, Finset.smul_sum, smul_smul]
    rfl
  have hW0 : ∀ j P, pu a W (pl a (u j) P) = 0 := by
    intro j P
    rw [hpuW _ (hplP0 _ (hu j).1 P)]
    have : ∑ i, pl a (u i) (pu a (u' i) (pl a (u j) P)) = N • pl a (u j) P := by
      simp only [hd]
      rw [Finset.sum_eq_single j]
      · simp [map_nsmul]
      · intro i _ hij; simp [hij]
      · simp
    rw [this, sub_self, map_zero, smul_zero]
  have hWnc : IsNonconstantPoint a W := by
    intro hc
    apply hne
    have h0 := (hE2 κ F a hF ha W).2.2.mp (fun h => h hc) x hx
    rw [hpuW x hx] at h0
    exact eq_of_prime_pow_smul_eq_of_supersingular hS R _ 0 (by rw [h0, smul_zero])
  obtain ⟨w', c, hw'nc, hw'C, hw'pu⟩ := hmod W hWnc
  have hw'0 : ∀ j P, pu a w' (pl a (u j) P) = 0 := fun j P => by
    rw [hw'pu _ (hplP0 _ (hu j).1 P), hW0, smul_zero]
  obtain ⟨d, hd0, hdd⟩ := hpl0 w' hw'nc
  choose r' hr' using fun i => (exists_point_pu_eq_endomorphism hT1 hXt hS (u' i)).1 w' hw'nc
  have hRe' := isRationalEndomorphism_common_pow_smul hT0 ha (fun i => (pu a (u' i)).comp (pl a w')) r' hr'
  set R' := ∑ j, r' j with hR'
  choose z hz using fun i => (exists_point_pu_eq_endomorphism hT1 hXt hS w').2 _ (hRe' i)
  have hpuz : ∀ i, ∀ y ∈ P0 κ F, pu a (z i) y = l ^ R' • pu a (u' i) (pl a w' (pu a w' y)) := fun i y hy => hz i y hy
  refine ⟨Fin.snoc u w', Fin.snoc (fun i => (l ^ R' * d) • u' i - z i) ((l ^ R' * N) • w'), l ^ R' * d * N,
    Nat.mul_pos (Nat.mul_pos (pow_pos hl.pos _) hd0) hN, ?_, ?_⟩
  · intro i; refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; exact ⟨hw'nc, hw'C⟩
    · simp only [Fin.snoc_castSucc]; exact hu i
  · intro i j P
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, if_true]
      show puH ((l ^ R' * N) • w') (pl a w' P) = _
      rw [map_nsmul, hsm, show puH w' = pu a w' from rfl, (hdd P).2, smul_smul]
      congr 1; ring
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last j).symm]
      show puH ((l ^ R' * N) • w') (pl a (u j) P) = 0
      rw [map_nsmul, hsm, show puH w' = pu a w' from rfl, hw'0, smul_zero]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last i)]
      show puH ((l ^ R' * d) • u' i - z i) (pl a w' P) = 0
      rw [map_sub, map_nsmul, AddMonoidHom.sub_apply, hsm, show puH (u' i) = pu a (u' i) from rfl,
        show puH (z i) = pu a (z i) from rfl, hpuz i _ (hplP0 _ hw'nc P), (hdd P).2, map_nsmul, map_nsmul,
        smul_smul, sub_self]
    · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      show puH ((l ^ R' * d) • u' i - z i) (pl a (u j) P) = _
      rw [map_sub, map_nsmul, AddMonoidHom.sub_apply, hsm, show puH (u' i) = pu a (u' i) from rfl,
        show puH (z i) = pu a (z i) from rfl, hpuz i _ (hplP0 _ (hu j).1 P), hw'0, map_zero, map_zero, smul_zero,
        sub_zero, hd]
      split_ifs
      · rw [smul_smul]
      · rw [smul_zero]

end S
end DualSystemBaseCase
end PadicSections.G.LocalCurveModels
