import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Torsion.TorsionInMarks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.Scaling
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.CuspsOfLayer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension Subgroup
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)
theorem exists_transport_extension_of_character {p : ℕ} [Fact p.Prime] {g n : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {χ χ' : B →* ℤ_[p]ˣ} (e : χ = χ') (N : Mx χ g n P E) :
    ∃ N' : Mx χ' g n P E, N'.S = N.S ∧ N'.j = N.j ∧ N'.π = N.π ∧ (IsImageOfCurveGroupOver N ⊤ → IsImageOfCurveGroupOver N' ⊤) ∧ CuspGroupElements N' = CuspGroupElements N := by
  subst e; exact ⟨N, rfl, rfl, rfl, id, rfl⟩
theorem localCurveGivesCusp_of_torsion_layer_rescaling (td : TorsionInMarksLemma) (xa : LocalCurveOverLayerFilled) (xc : RescaledCuspSystemLemma) : LocalCurveGivesCusp := by
  intro p _ n B D E W _ _ _ _ _ _ _ _ _ _ χ j π m a L f O _ i B₁ _ _ _ u g k M r w hy oO tf mi ai sO h2 Mj hu d1 d2 ⟨_, sr, nr⟩
  obtain ⟨L', ρ, f', φ', r1, r2, cu, fq⟩ := xa p n B D E W χ j π m a L f O i B₁ u g k M w hy oO tf mi ai sO h2 Mj hu d1 d2
  obtain ⟨ob, nv, od, ol, -⟩ := hy
  obtain ⟨φ, pr, fj, b1, b2, mk⟩ := ol w
  have td := td p _ n _ D _ φ a m pr nv i.pos mk
  have mj : ∀ x, M.π (M.j x) = 1 := fun x => (M.ex _).2 ⟨x, rfl⟩
  obtain ⟨b, q, t, ab, hb⟩ := cu.2.1 _ ⟨Fin.last k, 1, ofAdd 1, rfl⟩
  obtain ⟨t, rfl⟩ := ofAdd.surjective t
  obtain ⟨v, x, hx⟩ := xa_mk mk b
  obtain ⟨t0, o⟩ := sO (φ q * x)
  obtain ⟨z, hz⟩ := fq.1.1 (⟨_, o⟩ : O)⁻¹
  obtain ⟨N, s, n1, n2, n3, n4, n5, n6, n7, n8⟩ := xc p g k B₁ O E u M L' f' φ' z h2 fq
  have hb' := xa_ext (A := L'.N.j.comp (L'.N.S.c (Fin.last k))) (C := (ρ.comp (L w).N.j).comp ((L w).N.S.c b)) (g := 1) (h := ρ ((L w).N.j q)) (s := t) (by simpa using hb)
  obtain rfl : b = i := by
    by_contra c
    have := congrArg f' hb
    rw [one_mul, inv_one, mul_one, fq.2.1, show φ' _ = 1 from fq.1.2.ge (_root_.subset_closure (subset_normalClosure ⟨Fin.last k, by simp⟩)), map_one, r2, fj, eq_comm, map_eq_one_iff _ ob.1,
      map_mul, map_mul, map_inv, conj_eq_one_iff, hx, conj_eq_one_iff, od, ← Function.update_of_ne c 0 a, ab, zero_dvd_iff, Units.mul_right_eq_zero] at this
    have e := hb' s
    rw [this, zero_mul, ofAdd_zero, map_one, mul_one, mul_inv_cancel, conj_eq_one_iff] at e
    rw [show L'.N.S.c (Fin.last k) (ofAdd (s : ℤ_[p])) = 1 from (map_eq_one_iff _ L'.N.inj).1 e, mul_one, mul_inv_cancel] at n5
    exact one_ne_zero (ofAdd.injective (((unitriangular_CU_holds p g _ _ N.S (by omega)).2.2 _).1 (n5.trans (map_one _).symm)))
  obtain ⟨e, he⟩ := r1 (L'.N.j z)
  have fe : f w e = j (φ' z) := by rw [← r2, he, fq.2.1, Mj]
  obtain ⟨z0, rfl⟩ := ((L w).N.ex e).1 (b1 e ((ob.2.2.1 _).2 ⟨_, fe.symm⟩))
  have c1 : ∀ τ, φ (z0 * q * (L w).N.S.c b (ofAdd τ) * (z0 * q)⁻¹) = m b (ofAdd (v * τ)) := fun τ => by
    have : φ (z0 * q) * x = (m b t0)⁻¹ := by rw [map_mul, ob.1 ((fj z0).symm.trans fe), hz]; push_cast; group
    rw [map_mul, map_mul, map_inv, hx, eq_mul_inv_of_mul_eq this]
    calc _ = (m b t0)⁻¹ * m b (ofAdd (v * τ)) * m b t0 := by group
      _ = _ := by rw [← map_inv, ← map_mul, ← map_mul, inv_mul_cancel_comm]
  have c2 : ∀ τ, L'.N.j (N.S.c (Fin.last k) (ofAdd τ)) = ρ ((L w).N.j (z0 * q * (L w).N.S.c b (ofAdd (t * (s * τ))) * (z0 * q)⁻¹)) := fun τ => by
    have e1 := xa_ext (g := 1) (h := z) (s := s) (by simpa using n5) τ
    have e2 := hb' (s * τ)
    rw [one_mul, inv_one, mul_one] at e1 e2
    rw [e1, map_mul, map_mul, map_inv, ← he, show L'.N.j (L'.N.S.c (Fin.last k) (ofAdd (s * τ))) = _ from e2]
    simp only [map_mul ρ, map_mul (L w).N.j, map_inv, mul_inv_rev, mul_assoc]; rfl
  obtain ⟨β, hβ⟩ := xa_desc L'.N.π (M.π.comp f') L'.N.surj fun x h => by
    obtain ⟨y, rfl⟩ := (L'.N.ex x).1 h
    exact (congrArg M.π (fq.2.1 y)).trans (mj _)
  replace hβ : ∀ x, β (L'.N.π x) = M.π (f' x) := hβ
  have ec : L'.χ = u.comp (M.π.toMonoidHom.comp (r.comp β.toMonoidHom)) := MonoidHom.ext (L'.N.surj.forall.2 fun x => ((congrArg u ((sr _).trans (hβ x))).trans (fq.2.2.1 x)).symm)
  have cq : CuspGroupElements N = CuspGroupElements L'.N := Set.ext fun y => exists_congr fun c => by
    obtain ⟨d, h⟩ := isConj_iff.1 (n4 c)
    have h := xa_ext (h := 1) (C := L'.N.S.c c) (s := s) (by simpa using h)
    simp only [one_mul, inv_one, mul_one] at h
    rw [n1]
    refine ⟨fun ⟨q, t, e⟩ => ⟨q * d⁻¹, _, e.trans (congrArg _ (by rw [← h (toAdd t), ofAdd_toAdd]; group))⟩, fun ⟨q, t, e⟩ => ⟨q * d, ofAdd (s⁻¹.1 * toAdd t), e.trans (congrArg _ ?_)⟩⟩
    have := h (s⁻¹.1 * toAdd t)
    rw [Units.mul_inv_cancel_left, ofAdd_toAdd] at this
    rw [← this]; group
  obtain ⟨N', e1, e2, e3, e4, e5⟩ := exists_transport_extension_of_character ec N
  rw [← e1] at n6 n7 n8 c2
  rw [← e2] at n1
  rw [← e3] at n2
  rw [← e5] at cq
  replace n3 := e4 n3
  clear e1 e2 e3 e4 e5 n4 n5 N
  rename' N' => N
  refine ⟨L'.B, L'.P, L'.E, _, _, inferInstance, _, _, inferInstance, _, _, inferInstance, β.toMonoidHom, ⟨N, f', φ', fun y => n1 ▸ fq.2.1 y, fun y => by rw [n2]; exact ((sr _).trans (hβ y)).symm, fq.1.1, n6, n7, n8, fun y => ?_⟩,
    ρ, β.continuous, (injective_iff_map_eq_one β).2 (L'.N.surj.forall.2 fun y h => fq.2.2.2.1 y ((hβ y).symm.trans h)), n3, r1, r2, cq ▸ cu⟩
  obtain ⟨e, rfl⟩ := (L'.N.surj.comp r1) y
  obtain ⟨i', y, h1, h3⟩ := xa_same ob td fj mk (e * (L w).N.j (z0 * q)) b
  obtain rfl := h3 (.inl mi)
  obtain ⟨t2, o2⟩ := sO (φ (y * (z0 * q)⁻¹))
  rw [← ofAdd_toAdd t2, ← v.mul_inv_cancel_left (toAdd t2), ← c1, ← map_mul] at o2
  generalize v⁻¹.1 * toAdd t2 = τ2 at o2
  obtain ⟨y', hy⟩ : ∃ y', y' = y * (z0 * q)⁻¹ * (z0 * q * (L w).N.S.c b (ofAdd τ2) * (z0 * q)⁻¹) := ⟨_, rfl⟩
  rw [← hy] at o2
  have pj : ∀ x, (L w).N.π ((L w).N.j x) = 1 := fun x => ((L w).N.ex _).2 ⟨x, rfl⟩
  have k1 : ∀ τ, (L w).N.j y'⁻¹ * e * (L w).N.j (z0 * q * (L w).N.S.c b (ofAdd τ) * (z0 * q)⁻¹) * ((L w).N.j y'⁻¹ * e)⁻¹ =
      (L w).N.j (z0 * q * (L w).N.S.c b (ofAdd ((L w).χ ((L w).N.π e) * τ)) * (z0 * q)⁻¹) := fun τ => by
    have := h1 τ
    rw [map_mul (L w).N.π, pj, mul_one] at this
    calc _ = (L w).N.j y'⁻¹ * (e * (L w).N.j (z0 * q) * (L w).N.j ((L w).N.S.c b (ofAdd τ)) * (e * (L w).N.j (z0 * q))⁻¹) * ((L w).N.j y'⁻¹)⁻¹ := by
          rw [map_mul _ (_ * _) _⁻¹, map_mul _ (z0 * q), map_inv _ (z0 * q)]; group
      _ = (L w).N.j (z0 * q * (((L w).N.S.c b (ofAdd τ2))⁻¹ * (L w).N.S.c b (ofAdd ((L w).χ ((L w).N.π e) * τ)) * (L w).N.S.c b (ofAdd τ2)) * (z0 * q)⁻¹) := by
          rw [this, ← map_inv, ← map_mul, ← map_mul, hy]; congr 1; group
      _ = _ := by rw [← map_inv ((L w).N.S.c b), ← map_mul ((L w).N.S.c b), ← map_mul ((L w).N.S.c b), inv_mul_cancel_comm]
  have k2 : L'.N.π (ρ ((L w).N.j y'⁻¹ * e)) = L'.N.π (ρ e) := by
    rw [map_mul, map_mul, fq.2.2.2.1 _ (by rw [r2, fj, map_inv]; exact Mj (⟨_, o2⟩ : O)⁻¹ ▸ mj _), one_mul]
  obtain ⟨x', k3⟩ := (nr (f w ((L w).N.j y'⁻¹ * e))).2 ⟨_, by
    have := congrArg (f w) (k1 v⁻¹.1)
    rwa [map_mul, map_mul, map_inv (f w), fj, fj, c1, c1, Units.mul_inv] at this⟩
  have k4 : β (L'.N.π (ρ e)) = x' := by rw [← k2, hβ, r2, ← k3, sr]
  refine ⟨ρ _, n2 ▸ k2, (r2 _).trans (k3.symm.trans (congrArg r k4.symm)), ?_⟩
  have k5 : u (M.π (r (β (L'.N.π (ρ e))))) = (L w).χ ((L w).N.π e) := by rw [sr, hβ, r2, hu, b2]
  show _ = N.j (N.S.c _ (ofAdd (u (M.π (r (β (L'.N.π (ρ e)))))).1))
  rw [k5, n1, c2, c2, ← map_inv, ← map_mul, ← map_mul, k1]
  congr 6; ring
theorem localCurveGivesCusp_of_lemmas : LocalCurveCoverLemma → LocalCurveExtensionLemma → CuspRescalingLemma → OrbifoldQuotientLemma2 → SurfaceMarkingGenusComparison → OrbifoldQuotientLemma1 → ProPSurfaceSubgroupLemma → LocalCurveGivesCusp := fun lw fm rs h eu fl sh => localCurveGivesCusp_of_torsion_layer_rescaling (torsionInMarksLemma_of h) (wt_XA lw h eu fl sh (torsionInMarksLemma_of h) (stableCuspSetFilling_of fl fm) layerCuspMatching_holds) (rescaledCuspSystemLemma_of fl eu rs)
end ProPGrothendieck.OrbifoldSurfaceGroup
