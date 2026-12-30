import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.Members
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.GaloisModel.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
  {L : IntermediateField (PadicAlgCl p) Ω}
theorem tripodGalois_3of (p2 : p ≠ 2) (cv : Cv L ∅) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L ∅ p) : M3' p := fun H => by
  have := cv.2.2.2.1
  obtain ⟨A, M, D, fin, cw, eL, hD⟩ := exists_model_over_finite_extension ℚ_[p] cv.1 cv.2.1 cv.2.2.2.2
  have := cw.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have al : ∀ x : Ω, IsAlgebraic (PadicAlgCl p) x ↔ IsAlgebraic A x := fun x => ⟨fun o => (o.restrictScalars ℚ_[p]).tower_top A, fun o => (o.restrictScalars ℚ_[p]).tower_top _⟩
  have pl : ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants (PadicAlgCl p) V ↔ IsPlaceTrivialOnConstants A V := fun V => by simp only [IsPlaceTrivialOnConstants, al]
  let i : M →+* L := (algebraMap M Ω).codRestrict L fun x => eL.le (subset_adjoin _ _ x.2)
  have fx : ∀ s : Ω ≃ₐ[M] Ω, (∀ a, s (algebraMap (PadicAlgCl p) Ω a) = algebraMap _ Ω a) → ∀ x ∈ L, s x = x := fun s o x m =>
    (eL.ge.trans (adjoin_le_iff.2 fun y n => s.commutes ⟨y, n⟩ : _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom (.id Ω)).toIntermediateField o)) m
  obtain ⟨ρ, r1, r2, r0, -, r4⟩ := klR (L := M) (C := D) al i fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (fx s.1 fun a => (mem_Ge_iff_fixes_algebraic M _).1 s.2 _ ((al _).1 (isAlgebraic_algebraMap a)))
  have := compactSpace_Ge M
  have := compactSpace_Ge L
  have nu : ∀ {C D}, (∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants (PadicAlgCl p) V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C)) → ∀ t, ρ t ∈ MaxProPUnramifiedKernel M D p ↔ t ∈ MaxProPUnramifiedKernel L C p := fun {C D} h t => by
    have r3 : ρ ⁻¹' klJ M D = klJ L C := Set.ext fun t => exists_congr fun V => by
      simp only [← pl, r0]
      exact and_congr_right fun v => and_congr_left' (h V v).not
    rw [klP, klP]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  have sp : IsSubPadic p A := vs_holds₂ p ℚ_[p] A (fg_top_iff.2 inferInstance) subPadic_self
  obtain ⟨x, y, h⟩ := na
  have nb : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel M D p := ⟨ρ x, ρ y, fun o => h ((nu hD _).1 (by simpa using o))⟩
  obtain ⟨E, _, _, _, _, j, jc, js, jk, z⟩ := exists_quotient_centralizer_index_eq_zero p2 sp cw nb
  have := (Ge_normal₃ M).map j js
  let k : ProPGrothendieck.Ge L →* (ProPGrothendieck.Ge M).map j := (j.subgroupMap _).comp ρ
  have ks : Function.Surjective k := (j.subgroupMap_surjective _).comp r5
  have kk : k.ker = MaxProPUnramifiedKernel L ∅ p := Subgroup.ext fun t => by
    rw [← nu hD, ← Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective, ← jk, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
  have : IsScalarTower ℚ_[p] A M := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType A M := essFiniteType_iff.2 cw.1
  obtain ⟨S, hS⟩ : (M.restrictScalars ℚ_[p]).FG := essFiniteType_iff.1 (Algebra.EssFiniteType.comp ℚ_[p] A M)
  refine H p Ω _ L k (MulAut.conjNormal (G := E)).range 1 S ⊤ rfl ⟨cv, ((jc.comp continuous_subtype_val).comp r1).subtype_mk _, ks, kk⟩
    ⟨k x, k y, fun e => h (kk.le (by simp [MonoidHom.mem_ker, e]))⟩ ?_ ?_ ?z (fun s κ a b n o => ?_) fun n _ _ => ⟨1, by simp [one_mem]⟩
  case z =>
    rw [← Subgroup.index_comap]
    refine Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun e ⟨q, o⟩ => ?_)
    rw [← mul_inv_cancel_left q.1 e]
    refine mul_mem (Subgroup.mem_sup_left q.2) (Subgroup.mem_sup_right fun u m => ?_)
    have : q.1 * u * q.1⁻¹ = e * u * e⁻¹ := (congrArg Subtype.val (DFunLike.congr_fun o ⟨u, m⟩) :)
    rw [show u * (q.1⁻¹ * e) = q.1⁻¹ * (q.1 * u * q.1⁻¹) * e by group, this]
    group
  · rintro _ ⟨e, rfl⟩
    exact .subtype_mk (by fun_prop : Continuous fun t : (ProPGrothendieck.Ge M).map j => e * t * e⁻¹) _
  · rintro _ ⟨q, rfl⟩
    exact ⟨q.1, MulAut.conjNormal_val⟩
  · let s' : Ω ≃ₐ[M] Ω := .ofRingEquiv (f := s.toRingEquiv) fun w => ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv S s.commutes a w.1 (hS.ge w.2)
    have m : κ ∈ (MulAut.conjNormal (G := E)).range := ⟨j s', MulEquiv.ext (ks.forall.2 fun u => by
      obtain ⟨v, e, f⟩ := b u
      refine .trans (Subtype.ext ?_) f
      show j s' * j (ρ u).1 * (j s')⁻¹ = j (ρ v).1
      rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul]
      exact congrArg j (AlgEquiv.ext fun w => ((r0 v _).trans ((e w).trans (congrArg s (r0 u w).symm))).symm))⟩
    exact mul_mem (mul_mem m o) (inv_mem m)
end ProPGrothendieck.HyperbolicCurves
