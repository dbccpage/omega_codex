import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.DerivationUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.ClosedForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.WedgeRelation

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isCompatibleRootsOfUnity_io_eps₂ {g : ℕ} (G : GaussField₂ p g) (he : isCompatibleRootsOfUnity p (eps p)) :
    isCompatibleRootsOfUnity p (fun n => G.io (eps p n)) := by
  obtain ⟨h0, h1, h2⟩ := he
  refine ⟨by simp [h0], fun h => h1 (G.io.injective (h.trans G.io.map_one.symm)), fun n => ?_⟩
  simp only [← map_pow, h2]

section D
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
  [IsAlgClosed CC]

theorem isLogDerivations_apply_zero (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) (hD : isLogDerivations S D) (i : Fin S.g) :
    D i 0 = 0 := by
  have h := (hD i).2.1 0 S.FF.zero_mem 0 S.FF.zero_mem
  rw [add_zero] at h
  linear_combination -h

theorem logDerivation_sum_const_mul (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) (hD : isLogDerivations S D) (i : Fin S.g)
    {ι : Type} (s : Finset ι) (c a : ι → CC) (hc : ∀ t, c t ∈ S.C') (ha : ∀ t, a t ∈ S.FF) :
    D i (∑ t ∈ s, c t * a t) = ∑ t ∈ s, c t * D i (a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isLogDerivations_apply_zero S D hD i]
  | insert t s ht ih =>
    have hcF := constants_mem_FF S _ (hc t)
    rw [Finset.sum_insert ht, Finset.sum_insert ht,
      (hD i).2.1 _ (S.FF.mul_mem hcF (ha t)) _ (S.FF.sum_mem fun t _ => S.FF.mul_mem
        (constants_mem_FF S _ (hc t)) (ha t)),
      (hD i).2.2.1 _ hcF _ (ha t), (hD i).2.2.2.1 _ (hc t), ih]
    ring

theorem D_div (S : gaussFieldSetting p CC) (D : Fin S.g → CC → CC) (hD : isLogDerivations S D) (i : Fin S.g)
    {a b : CC} (ha : a ∈ S.FF) (hb : b ∈ S.FF) (hb0 : b ≠ 0) :
    D i (a / b) = (D i a - a / b * D i b) / b := by
  have h := (hD i).2.2.1 (a / b) (S.FF.div_mem ha hb) b hb
  rw [div_mul_cancel₀ a hb0] at h
  rw [h]
  field_simp
  ring

end D

variable {X : Ctx p} {M : Mod X}

theorem class_rows_closed_hyperplane_rank_one (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR1 : LevelEtaRankOne p) (z : Pt M) (hF : M.IsFull) (hLv : z.Level)
    (x : z.G.CC) (hx : z.Cl x) :
    (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧ (∀ i j k l, z.E x i k * z.E x j l = z.E x i l * z.E x j k) ∧
    ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
      (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D → (∀ j k, z.E x j k ∈ L) →
      ∀ j k l, z.G.θ k * D l (z.E x j k) = z.G.θ l * D k (z.E x j l) := by
  have hI := (hC.cl1 X M z).2.2.2.2.2.2.2.2 x hx
  refine ⟨hI.2.1, ?_, ?_⟩
  · obtain ⟨r, y, -, hy⟩ := (hR1 X M z hF hLv x hx).1
    have hE : ∀ j k, z.E x j k = r * z.G.frm (z.c j) y * z.G.frm (z.c k) y := by
      intro j k
      simp only [Pt.E, hy]
      generalize z.G.frm (z.c k) y = w
      simp only [GaussField₂.frm, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    intro i j k l
    rw [hE, hE, hE, hE]
    ring
  · intro L x0 F hL D hD hEL j k l
    obtain ⟨-, -, -, -, ⟨L', x', F', hL', jj, hjj, hHom⟩⟩ := ((hC.hy (M.d + 1) M.h z.G).2.1 (z.P x) hI.1)
    obtain ⟨⟨D', hD'⟩, h3⟩ := (hC.hy (M.d + 1) M.h z.G).2.2 L' x' F' hL'
    have hη := (h3 jj (z.P x) hjj hHom).2 D' hD'
    obtain ⟨rr, κ, hK⟩ := GaussFieldAbelConverse.Ch.exists_isKummerData_of_compatibleRoots (z.G.ext hL') (isCompatibleRootsOfUnity_io_eps₂ z.G hC.ex.1)
    have hEt := fun i => (hG.eta p z.G.CC (z.G.ext hL') (fun n => z.G.io (eps p n)) rr κ D' hK hD').1 _ (hHom i)
    have hθ0 : ∀ k, z.G.θ k ≠ 0 := fun k => gaussField_variable_ne_zero (z.G.ext hL') k
    set ζ : Fin (M.d + 1) → z.G.CC := fun k => ∑ i, z.G.io (z.c j i) *
      GaussFieldAbelConverse.eta (z.G.ext hL') (fun n => z.G.io (eps p n)) D' (fun σ => z.P x (jj σ) i) k with hζ
    have hEζ : ∀ k, z.E x j k = ζ k / z.G.θ k := by
      intro k
      rw [eq_div_iff (hθ0 k)]
      simp only [Pt.E, GaussField₂.frm, Finset.sum_mul, hζ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc]
      congr 1
      exact hη i k
    have hcC : ∀ i, z.G.io (z.c j i) ∈ (z.G.ext hL').C' := fun i => (z.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
    have hηF : ∀ i k, GaussFieldAbelConverse.eta (z.G.ext hL') (fun n => z.G.io (eps p n)) D' (fun σ => z.P x (jj σ) i) k ∈ (z.G.ext hL').FF := fun i k => (hEt i).2.2.1 k
    have hζF : ∀ k, ζ k ∈ (z.G.ext hL').FF := fun k =>
      (z.G.ext hL').FF.sum_mem fun i _ => (z.G.ext hL').FF.mul_mem (constants_mem_FF (z.G.ext hL') _ (hcC i)) (hηF i k)
    have hDζ : ∀ k l, D' l (ζ k) = D' k (ζ l) := by
      intro k l
      rw [hζ]
      simp only
      rw [logDerivation_sum_const_mul (z.G.ext hL') D' hD' l _ _ _ hcC (fun i => hηF i k), logDerivation_sum_const_mul (z.G.ext hL') D' hD' k _ _ _ hcC (fun i => hηF i l)]
      exact Finset.sum_congr rfl fun i _ => congrArg _ ((hEt i).2.2.2.2.1 k l)
    have hθF : ∀ k, z.G.θ k ∈ (z.G.ext hL').FF := fun k => gaussVariable_mem_FF (z.G.ext hL') k
    have hEL' : ∀ k, z.E x j k ∈ L' := fun k => by rw [hEζ]; exact (z.G.ext hL').FF.div_mem (hζF k) (hθF k)
    have hDU := (AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant.derivationUniqueness_holds (p := p)) (M.d + 1) z.G L L' x0 x' F F' hL hL' D D' hD hD'
    rw [hDU.1 l _ (hEL j k) (hEL' k), hDU.1 k _ (hEL j l) (hEL' l), hEζ, hEζ,
      D_div (z.G.ext hL') D' hD' l (hζF k) (hθF k) (hθ0 k), D_div (z.G.ext hL') D' hD' k (hζF l) (hθF l) (hθ0 l)]
    have e1 : D' l (z.G.θ k) = if l = k then z.G.θ k else 0 := (hD' l).2.2.2.2.1 k
    have e2 : D' k (z.G.θ l) = if k = l then z.G.θ l else 0 := (hD' k).2.2.2.2.1 l
    rw [e1, e2, hDζ k l]
    by_cases hkl : l = k
    · subst hkl; rfl
    · rw [if_neg hkl, if_neg (Ne.symm hkl)]
      simp only [mul_zero, sub_zero]
      rw [mul_comm (z.G.θ k), div_mul_cancel₀ _ (hθ0 k), mul_comm (z.G.θ l), div_mul_cancel₀ _ (hθ0 l)]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
