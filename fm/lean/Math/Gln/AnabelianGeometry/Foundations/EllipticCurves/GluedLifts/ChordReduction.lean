import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.SmallOnDisc
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace ChordReduction

section T
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {S : Sv P r} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem red_chord (i : Fin M.n) (v : ∀ i, PtL a (M.Fb i)) {x y xs ys : F} {xc yc : κ} (hc : (LegendreAffineCurve a).Nonsingular xc yc)
    (hco : HasAffineCoordinates₂ (v i) (M.red i x) (M.red i y))
    (hcos : HasAffineCoordinates₂ (v i - ct a (.some xc yc hc)) (M.red i xs) (M.red i ys)) (hne : M.red i xs ≠ algebraMap κ (M.Fb i) xc) :
    (M.red i ys - algebraMap κ _ yc) ^ 2 + (1 + algebraMap κ _ a - M.red i xs - algebraMap κ _ xc - M.red i x) *
        (M.red i xs - algebraMap κ _ xc) ^ 2 = 0 ∧
      (M.red i ys - algebraMap κ _ yc) * (M.red i x - algebraMap κ _ xc) +
        (algebraMap κ _ yc + M.red i y) * (M.red i xs - algebraMap κ _ xc) = 0 := by
  obtain ⟨h', hct⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ (M.Fb i)) (a := a) rfl hc
  have hct' : (ct a (.some xc yc hc) : PtL a (M.Fb i)) = .some _ _ h' := hct
  obtain ⟨hn1, hP1⟩ := hcos
  have hv : v i = (.some _ _ hn1 : PtL a (M.Fb i)) + .some _ _ h' := by rw [← hP1, ← hct', sub_add_cancel]
  rw [hv] at hco
  obtain ⟨e1, e2⟩ := chord hn1 h' hne hco
  have hd : M.red i xs - algebraMap κ (M.Fb i) xc ≠ 0 := sub_ne_zero.2 hne
  constructor
  · rw [e1]; field_simp; ring
  · have : (M.red i ys - algebraMap κ _ yc) * (M.red i x - algebraMap κ _ xc) +
        (algebraMap κ _ yc + M.red i y) * (M.red i xs - algebraMap κ _ xc) =
        (M.red i xs - algebraMap κ _ xc) * ((M.red i ys - algebraMap κ (M.Fb i) yc) / (M.red i xs - algebraMap κ (M.Fb i) xc) *
          (M.red i x - algebraMap κ (M.Fb i) xc) + algebraMap κ (M.Fb i) yc + M.red i y) := by
      field_simp; ring
    rw [this, e2, mul_zero]


theorem red_E (i : Fin M.n) {x y xs ys : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hxs : xs ∈ M.V i) (hys : ys ∈ M.V i)
    (cx cy c0 : b.O) :
    M.red i ((ys - algebraMap Ω F cy) * (ys - algebraMap Ω F cy) +
        (1 + algebraMap Ω F c0 - xs - algebraMap Ω F cx - x) * ((xs - algebraMap Ω F cx) * (xs - algebraMap Ω F cx))) =
      (M.red i ys - algebraMap κ _ (b.r cy)) * (M.red i ys - algebraMap κ _ (b.r cy)) +
        (1 + algebraMap κ _ (b.r c0) - M.red i xs - algebraMap κ _ (b.r cx) - M.red i x) *
          ((M.red i xs - algebraMap κ _ (b.r cx)) * (M.red i xs - algebraMap κ _ (b.r cx))) ∧
    M.red i ((ys - algebraMap Ω F cy) * (x - algebraMap Ω F cx) + (algebraMap Ω F cy + y) * (xs - algebraMap Ω F cx)) =
      (M.red i ys - algebraMap κ _ (b.r cy)) * (M.red i x - algebraMap κ _ (b.r cx)) +
        (algebraMap κ _ (b.r cy) + M.red i y) * (M.red i xs - algebraMap κ _ (b.r cx)) := by
  constructor
  · have hmem : (ys - algebraMap Ω F cy) * (ys - algebraMap Ω F cy) +
        (1 + algebraMap Ω F c0 - xs - algebraMap Ω F cx - x) * ((xs - algebraMap Ω F cx) * (xs - algebraMap Ω F cx)) ∈ M.V i :=
      ((⟨ys, hys⟩ - ⟨_, alg_V M i cy⟩) * (⟨ys, hys⟩ - ⟨_, alg_V M i cy⟩) +
        (1 + ⟨_, alg_V M i c0⟩ - ⟨xs, hxs⟩ - ⟨_, alg_V M i cx⟩ - ⟨x, hx⟩) *
          ((⟨xs, hxs⟩ - ⟨_, alg_V M i cx⟩) * (⟨xs, hxs⟩ - ⟨_, alg_V M i cx⟩)) : M.V i).2
    rw [red_R M i hmem]
    have e : (⟨_, hmem⟩ : M.V i) = (⟨ys, hys⟩ - ⟨_, alg_V M i cy⟩) * (⟨ys, hys⟩ - ⟨_, alg_V M i cy⟩) +
        (1 + ⟨_, alg_V M i c0⟩ - ⟨xs, hxs⟩ - ⟨_, alg_V M i cx⟩ - ⟨x, hx⟩) *
          ((⟨xs, hxs⟩ - ⟨_, alg_V M i cx⟩) * (⟨xs, hxs⟩ - ⟨_, alg_V M i cx⟩)) := rfl
    rw [e]
    simp only [map_add, map_sub, map_mul, map_one]
    rw [← red_R M i hys, ← red_R M i hxs, ← red_R M i hx, (M.rd i).2.2.2 cy, (M.rd i).2.2.2 cx, (M.rd i).2.2.2 c0]
  · have hmem : (ys - algebraMap Ω F cy) * (x - algebraMap Ω F cx) + (algebraMap Ω F cy + y) * (xs - algebraMap Ω F cx) ∈ M.V i :=
      ((⟨ys, hys⟩ - ⟨_, alg_V M i cy⟩) * (⟨x, hx⟩ - ⟨_, alg_V M i cx⟩) +
        (⟨_, alg_V M i cy⟩ + ⟨y, hy⟩) * (⟨xs, hxs⟩ - ⟨_, alg_V M i cx⟩) : M.V i).2
    rw [red_R M i hmem]
    have e : (⟨_, hmem⟩ : M.V i) = (⟨ys, hys⟩ - ⟨_, alg_V M i cy⟩) * (⟨x, hx⟩ - ⟨_, alg_V M i cx⟩) +
        (⟨_, alg_V M i cy⟩ + ⟨y, hy⟩) * (⟨xs, hxs⟩ - ⟨_, alg_V M i cx⟩) := rfl
    rw [e]
    simp only [map_add, map_sub, map_mul]
    rw [← red_R M i hys, ← red_R M i hxs, ← red_R M i hx, ← red_R M i hy, (M.rd i).2.2.2 cy, (M.rd i).2.2.2 cx]


theorem u7c (hAx : AxLemma₄) (E : El P b a ε) (X : ModelInDiscsAtInfinity M τ S.C) (v : ∀ i, PtL a (M.Fb i)) (x y : F) (xs ys : Fin M.n → F)
    {xc yc : κ} (hc : (LegendreAffineCurve a).Nonsingular xc yc) (cx cy : b.O)
    (hxy : ∀ i, x ∈ M.V i ∧ y ∈ M.V i ∧ HasAffineCoordinates₂ (v i) (M.red i x) (M.red i y))
    (hs : ∀ i, xs i ∈ M.V i ∧ ys i ∈ M.V i ∧ HasAffineCoordinates₂ (v i - ct a (.some xc yc hc)) (M.red i (xs i)) (M.red i (ys i)) ∧
      M.red i (xs i) ≠ algebraMap κ (M.Fb i) xc)
    (hσ : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y ∧ ∀ i, (τ σ).σ (xs i) = xs i ∧ (τ σ).σ (ys i) = ys i)
    (hcr : b.r cx = xc ∧ b.r cy = yc) (hck : b.j cx ∈ k.1 ∧ b.j cy ∈ k.1)
    (p0 p1 : S.K × S.K) (w : S.K) (h0 : ‖p0.1 - X.ex x‖ ≤ ρ ∧ ‖p0.2 - X.ex y‖ ≤ ρ)
    (h1 : ∀ j n, ‖S.C.co p1.1 j n - S.C.co (X.ex (xs (X.w j).1)) j n‖ ≤ ρ ∧
      ‖S.C.co p1.2 j n - S.C.co (X.ex (ys (X.w j).1)) j n‖ ≤ ρ)
    (hw : (p1.1 - S.C.c (b.j cx)) * w = 1 ∧ ‖w‖ ≤ 1) :
    ‖((p1.2 - S.C.c (b.j cy)) * w) ^ 2 + 1 + S.C.c E.la.1 - p1.1 - S.C.c (b.j cx) - p0.1‖ ≤ ρ ∧
      ‖(p1.2 - S.C.c (b.j cy)) * w * (p0.1 - S.C.c (b.j cx)) + S.C.c (b.j cy) + p0.2‖ ≤ ρ := by
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  obtain ⟨-, -, -, -, ⟨c0, hcj, hcr0⟩, -, -⟩ := E.ok
  have hT0 : IsClosed ((k.1.toSubring : Subring ℂ_[l]) : Set ℂ_[l]) := by
    have := k.2
    exact Submodule.closed_of_finiteDimensional (k.1.toSubalgebra.toSubmodule)
  have hcT : ∀ s ∈ k.1, S.C.c s ∈ CoeffSubringSeries S.C k.1.toSubring hT0 := fun s hs j n => by
    rw [S.C.cs]; split_ifs
    · exact hs
    · exact k.1.toSubring.zero_mem
  have hlk : (E.la : ℂ_[l]) ∈ k.1 := (Subring.closure_le (t := k.1.toSubring)).2 (fun _ hc => hc.1) E.la.2
  have hcn : ∀ c : b.O, ‖b.j c‖ ≤ 1 := fun c => (b.ok.2.2.1 c).1 c.2
  have hla1 : ‖(E.la : ℂ_[l])‖ ≤ 1 := (norm_lift_parameter_eq_one E).1.le
  have exc : ∀ c : b.O, X.ex (algebraMap Ω F c) = S.C.c (b.j c) := fun c => X.xp.1 c
  have key : ∀ j, IsSmallOnDisc₂ S.C.toLr j (((p1.2 - S.C.c (b.j cy)) * w) ^ 2 + 1 + S.C.c E.la.1 - p1.1 - S.C.c (b.j cx) - p0.1) ρ ∧
      IsSmallOnDisc₂ S.C.toLr j ((p1.2 - S.C.c (b.j cy)) * w * (p0.1 - S.C.c (b.j cx)) + S.C.c (b.j cy) + p0.2) ρ := by
    intro j
    obtain ⟨hxV, hyV, hco⟩ := hxy (X.w j).1
    obtain ⟨hxsV, hysV, hcos, hne⟩ := hs (X.w j).1
    have hV1 : ∀ g ∈ M.V (X.w j).1, IsSmallOnDisc₂ S.C.toLr j (X.ex g) 1 := fun g h n => ((X.xp.2.2 g).2.2.2 j).1.1 h n
    have hgV := sub_mem hxsV (alg_V M (X.w j).1 cx)
    have hgr : M.red (X.w j).1 (xs (X.w j).1 - algebraMap Ω F cx) ≠ 0 := by
      rw [red_sub M _ hxsV (alg_V M _ cx), red_alg, hcr.1]; exact sub_ne_zero.2 hne
    obtain ⟨hg0, hginv⟩ := UnitPerturbationResidue.inv_V M _ hgV hgr
    have hAG : (X.ex (xs (X.w j).1) - S.C.c (b.j cx)) * X.ex (xs (X.w j).1 - algebraMap Ω F cx)⁻¹ = 1 := by
      rw [← exc, ← map_sub, ← map_mul, mul_inv_cancel₀ hg0, map_one]
    have hkT : ∀ g : F, (∀ σ, IsIsometryFixingField k σ → (τ σ).σ g = g) → X.ex g ∈ CoeffSubringSeries S.C k.1.toSubring hT0 :=
      fun g hg => fun j' n => expansion_coeff_mem_of_galois_fixed hAx X hg j' n
    have kx := hkT x fun σ h => (hσ σ h).1
    have kxs := hkT (xs (X.w j).1) fun σ h => ((hσ σ h).2.2 _).1
    have kys := hkT (ys (X.w j).1) fun σ h => ((hσ σ h).2.2 _).2
    have kcx := hcT _ hck.1
    have kcy := hcT _ hck.2
    have levelConstantsSubfield₂ := hcT _ hlk
    have ky := hkT y fun σ h => (hσ σ h).2.1
    obtain ⟨r1, r2⟩ := red_E (X.w j).1 hxV hyV hxsV hysV cx cy c0
    obtain ⟨q1, q2⟩ := red_chord (X.w j).1 v hc hco hcos hne
    rw [hcr.1, hcr.2, hcr0] at r1
    rw [hcr.1, hcr.2] at r2
    have z1 : M.red (X.w j).1 ((ys (X.w j).1 - algebraMap Ω F cy) * (ys (X.w j).1 - algebraMap Ω F cy) + (1 + algebraMap Ω F c0 - xs (X.w j).1 - algebraMap Ω F cx - x) * ((xs (X.w j).1 - algebraMap Ω F cx) * (xs (X.w j).1 - algebraMap Ω F cx))) = 0 := by rw [r1]; linear_combination q1
    have z2 : M.red (X.w j).1 ((ys (X.w j).1 - algebraMap Ω F cy) * (x - algebraMap Ω F cx) + (algebraMap Ω F cy + y) * (xs (X.w j).1 - algebraMap Ω F cx)) = 0 := by rw [r2]; linear_combination q2
    have e1 : X.ex ((ys (X.w j).1 - algebraMap Ω F cy) * (ys (X.w j).1 - algebraMap Ω F cy) + (1 + algebraMap Ω F c0 - xs (X.w j).1 - algebraMap Ω F cx - x) * ((xs (X.w j).1 - algebraMap Ω F cx) * (xs (X.w j).1 - algebraMap Ω F cx))) = (X.ex (ys (X.w j).1) - S.C.c (b.j cy)) * (X.ex (ys (X.w j).1) - S.C.c (b.j cy)) + (1 + S.C.c E.la.1 - X.ex (xs (X.w j).1) - S.C.c (b.j cx) - X.ex x) * ((X.ex (xs (X.w j).1) - S.C.c (b.j cx)) * (X.ex (xs (X.w j).1) - S.C.c (b.j cx))) := by
      simp only [map_add, map_sub, map_mul, map_one, exc, hcj]
    have e2 : X.ex ((ys (X.w j).1 - algebraMap Ω F cy) * (x - algebraMap Ω F cx) + (algebraMap Ω F cy + y) * (xs (X.w j).1 - algebraMap Ω F cx)) = (X.ex (ys (X.w j).1) - S.C.c (b.j cy)) * (X.ex x - S.C.c (b.j cx)) + (S.C.c (b.j cy) + X.ex y) * (X.ex (xs (X.w j).1) - S.C.c (b.j cx)) := by
      simp only [map_add, map_sub, map_mul, exc]
    have vcx := alg_V M (X.w j).1 cx
    have vcy := alg_V M (X.w j).1 cy
    have vc0 := alg_V M (X.w j).1 c0
    have m1 : ((ys (X.w j).1 - algebraMap Ω F cy) * (ys (X.w j).1 - algebraMap Ω F cy) + (1 + algebraMap Ω F c0 - xs (X.w j).1 - algebraMap Ω F cx - x) * ((xs (X.w j).1 - algebraMap Ω F cx) * (xs (X.w j).1 - algebraMap Ω F cx))) ∈ M.V (X.w j).1 := add_mem (mul_mem (sub_mem hysV vcy) (sub_mem hysV vcy))
      (mul_mem (sub_mem (sub_mem (sub_mem (add_mem (one_mem _) vc0) hxsV) vcx) hxV) (mul_mem (sub_mem hxsV vcx) (sub_mem hxsV vcx)))
    have m2 : ((ys (X.w j).1 - algebraMap Ω F cy) * (x - algebraMap Ω F cx) + (algebraMap Ω F cy + y) * (xs (X.w j).1 - algebraMap Ω F cx)) ∈ M.V (X.w j).1 := add_mem (mul_mem (sub_mem hysV vcy) (sub_mem hxV vcx)) (mul_mem (add_mem vcy hyV) (sub_mem hxsV vcx))
    have k1 : ∀ n, S.C.co (X.ex ((ys (X.w j).1 - algebraMap Ω F cy) * (ys (X.w j).1 - algebraMap Ω F cy) + (1 + algebraMap Ω F c0 - xs (X.w j).1 - algebraMap Ω F cx - x) * ((xs (X.w j).1 - algebraMap Ω F cx) * (xs (X.w j).1 - algebraMap Ω F cx)))) j n ∈ k.1 := by
      have h : X.ex ((ys (X.w j).1 - algebraMap Ω F cy) * (ys (X.w j).1 - algebraMap Ω F cy) + (1 + algebraMap Ω F c0 - xs (X.w j).1 - algebraMap Ω F cx - x) * ((xs (X.w j).1 - algebraMap Ω F cx) * (xs (X.w j).1 - algebraMap Ω F cx))) ∈ CoeffSubringSeries S.C k.1.toSubring hT0 := by
        rw [e1]
        exact add_mem (mul_mem (sub_mem kys kcy) (sub_mem kys kcy))
          (mul_mem (sub_mem (sub_mem (sub_mem (add_mem (one_mem _) levelConstantsSubfield₂) kxs) kcx) kx) (mul_mem (sub_mem kxs kcx) (sub_mem kxs kcx)))
      exact fun n => h j n
    have k2 : ∀ n, S.C.co (X.ex ((ys (X.w j).1 - algebraMap Ω F cy) * (x - algebraMap Ω F cx) + (algebraMap Ω F cy + y) * (xs (X.w j).1 - algebraMap Ω F cx))) j n ∈ k.1 := by
      have h : X.ex ((ys (X.w j).1 - algebraMap Ω F cy) * (x - algebraMap Ω F cx) + (algebraMap Ω F cy + y) * (xs (X.w j).1 - algebraMap Ω F cx)) ∈ CoeffSubringSeries S.C k.1.toSubring hT0 := by
        rw [e2]
        exact add_mem (mul_mem (sub_mem kys kcy) (sub_mem kx kcx)) (mul_mem (add_mem kcy ky) (sub_mem kxs kcx))
      exact fun n => h j n
    have s1 := small X j m1 z1 k1
    have s2 := small X j m2 z2 k2
    have hG1 := hV1 _ hginv
    refine disc_core hρ0 hρ1.le (hV1 _ hysV) hG1 (smallOnDisc_const zero_le_one (hcn cx)) (smallOnDisc_const zero_le_one (hcn cy)) (hV1 _ hxV)
      (sm_of_norm_le hw.2) (fun n => by rw [map_sub, Pi.sub_apply, Pi.sub_apply]; exact (h1 j n).1)
      (fun n => by rw [map_sub, Pi.sub_apply, Pi.sub_apply]; exact (h1 j n).2) (sm_of_norm_le h0.1) (sm_of_norm_le h0.2) hAG hw.1 ?_ ?_
    · have e : ((X.ex (ys (X.w j).1) - S.C.c (b.j cy)) * X.ex (xs (X.w j).1 - algebraMap Ω F cx)⁻¹) ^ 2 + 1 + S.C.c E.la.1 - X.ex (xs (X.w j).1) - S.C.c (b.j cx) - X.ex x = X.ex ((ys (X.w j).1 - algebraMap Ω F cy) * (ys (X.w j).1 - algebraMap Ω F cy) + (1 + algebraMap Ω F c0 - xs (X.w j).1 - algebraMap Ω F cx - x) * ((xs (X.w j).1 - algebraMap Ω F cx) * (xs (X.w j).1 - algebraMap Ω F cx))) * (X.ex (xs (X.w j).1 - algebraMap Ω F cx)⁻¹ * X.ex (xs (X.w j).1 - algebraMap Ω F cx)⁻¹) := by
        rw [e1]; linear_combination (-(1 + S.C.c E.la.1 - X.ex (xs (X.w j).1) - S.C.c (b.j cx) - X.ex x) * ((X.ex (xs (X.w j).1) - S.C.c (b.j cx)) * X.ex (xs (X.w j).1 - algebraMap Ω F cx)⁻¹ + 1)) * hAG
      rw [e]; exact smallOnDisc_mono (smallOnDisc_mul s1 (s11 hG1 hG1) hρ0 zero_le_one) (by rw [mul_one])
    · have e : (X.ex (ys (X.w j).1) - S.C.c (b.j cy)) * X.ex (xs (X.w j).1 - algebraMap Ω F cx)⁻¹ * (X.ex x - S.C.c (b.j cx)) + S.C.c (b.j cy) + X.ex y = X.ex ((ys (X.w j).1 - algebraMap Ω F cy) * (x - algebraMap Ω F cx) + (algebraMap Ω F cy + y) * (xs (X.w j).1 - algebraMap Ω F cx)) * X.ex (xs (X.w j).1 - algebraMap Ω F cx)⁻¹ := by
        rw [e2]; linear_combination (-(S.C.c (b.j cy) + X.ex y)) * hAG
      rw [e]; exact sr1 hρ0 s2 hG1
  exact ⟨norm_le_of_smallOnDisc hρ0 fun j => (key j).1, norm_le_of_smallOnDisc hρ0 fun j => (key j).2⟩

end T
end ChordReduction
end PadicSections.G.LocalCurveModels
