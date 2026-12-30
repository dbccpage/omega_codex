import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.TwoAuxiliaryLevels
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank}

abbrev Cond (L : NumberFieldOddRank) := ∀ w : RamanujanSelberg.Pl L.K, Subgroup ((w.adicCompletion L.K)ˣ)

def UdW (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)) (V : Cond L) (w : RamanujanSelberg.Pl L.K) : Subgroup (GL' L w) :=
  Uw w ⊓ (V w).comap GeneralLinearGroup.det

def DeterminantConditionLevel (U : Subgroup (FiniteAdelicGL₁₂ L)) (V : Cond L) : Subgroup (FiniteAdelicGL₁₂ L) :=
  U ⊓ ⨅ w : RamanujanSelberg.Pl L.K, (V w).comap (GeneralLinearGroup.det.comp (at' w))

variable {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}

theorem mem_determinantConditionLevel {V : Cond L} {g : FiniteAdelicGL₁₂ L} :
    g ∈ DeterminantConditionLevel U V ↔ g ∈ U ∧ ∀ w, GeneralLinearGroup.det (at' w g) ∈ V w := by
  simp [DeterminantConditionLevel, Subgroup.mem_iInf]

theorem localDeterminantLevel_of_eq_top {V : Cond L} {w : RamanujanSelberg.Pl L.K} (h : V w = ⊤) : UdW Uw V w = Uw w := by
  simp [UdW, h]

theorem isLevel_determinantConditionLevel (hL : Lev L U Uw S) (V : Cond L) (P : Finset (RamanujanSelberg.Pl L.K)) (ho : ∀ w ∈ P, IsOpen (V w : Set (w.adicCompletion L.K)ˣ))
    (hV : ∀ w ∉ P, V w = ⊤) : Lev L (DeterminantConditionLevel U V) (UdW Uw V) (S ∪ ↑P) := by
  obtain ⟨hP, hS, hKO, hoc, w0, hT⟩ := hL
  have opn : ∀ w, IsOpen ((V w).comap (GeneralLinearGroup.det (n := Fin L.N)) : Set (GL' L w)) := fun w => by
    by_cases hw : w ∈ P
    · refine (ho w hw).preimage (Units.continuous_iff.2 ⟨?_, ?_⟩)
      · exact Units.continuous_val.matrix_det
      · show Continuous fun g : GL' L w => ((g⁻¹ : GL' L w) : Matrix (Fin L.N) (Fin L.N) (w.adicCompletion L.K)).det
        exact Units.continuous_coe_inv.matrix_det
    · rw [hV w hw, Subgroup.comap_top]; exact isOpen_univ
  refine ⟨⟨fun g => ?_, ?_⟩, hS.union P.finite_toSet, fun w hw => ?_, fun w => ⟨(hoc w).1.inter (opn w),
    (hoc w).2.inter_right (Subgroup.isClosed_of_isOpen _ (opn w))⟩, w0, fun k hk => hT k hk.1⟩
  · rw [mem_determinantConditionLevel, mem_U hP]
    refine ⟨fun h w => ⟨at' w g, ⟨h.1 w, h.2 w⟩, rfl⟩, fun h => ?_⟩
    have e : ∀ w, at' w g ∈ UdW Uw V w := fun w => by
      obtain ⟨x, hx, e⟩ := h w
      rwa [show at' w g = x from Units.ext (e.trans (comp_eq g w)).symm]
    exact ⟨fun w => (e w).1, fun w => (e w).2⟩
  · filter_upwards [hP.2, P.finite_toSet.compl_mem_cofinite] with w h1 h2
    rw [localDeterminantLevel_of_eq_top (hV w h2), h1]
  · rw [Set.mem_union, not_or] at hw
    rw [localDeterminantLevel_of_eq_top (hV w hw.2), hKO w hw.1]

theorem part2 (P : Finset (RamanujanSelberg.Pl L.K)) (f : ∀ w, GL' L w) :
    ∃ l : FiniteAdelicGL₁₂ L, (∀ v ∈ P, at' v l = f v) ∧ ∀ v ∉ P, at' v l = 1 := by
  induction P using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ => map_one _⟩
  | insert w s hw ih =>
    obtain ⟨l, la, lb⟩ := ih
    refine ⟨loc w (f w) * l, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases e : v = w
      · subst e; rw [map_mul, at_loc, lb v hw, mul_one]
      · rw [map_mul, at_loc_ne e, one_mul, la v ((Finset.mem_insert.1 hv).resolve_left e)]
    · rw [Finset.mem_insert, not_or] at hv
      rw [map_mul, at_loc_ne hv.1, one_mul, lb v hv.2]

theorem exists_e {w : RamanujanSelberg.Pl L.K} {u : GL' L w} (hu : u ∈ RamanujanSelberg.KO w L.N) : ∃ e ∈ RamanujanSelberg.KO w L.N,
    GeneralLinearGroup.det e = GeneralLinearGroup.det u ∧ ∀ t, e * SymplecticTransfer.dg t = SymplecticTransfer.dg t * e := by
  obtain ⟨γ, rfl⟩ := hu
  let d : Fin L.N → (w.adicCompletionIntegers L.K)ˣ := fun i => if i.val = 0 then GeneralLinearGroup.det γ else 1
  refine ⟨GeneralLinearGroup.map (w.adicCompletionIntegers L.K).subtype (SymplecticTransfer.dg d), ⟨_, rfl⟩, ?_, fun t => ?_⟩
  · have hd : GeneralLinearGroup.det (SymplecticTransfer.dg d) = GeneralLinearGroup.det γ := Units.ext (by
      show (diagonal fun i => (d i).val).det = _
      rw [det_diagonal, Finset.prod_eq_single (⟨0, L.odd.pos⟩ : Fin L.N)]
      · simp [d]
      · intro b _ hb
        simp [d, show b.val ≠ 0 from fun h => hb (Fin.ext h)]
      · simp)
    apply Units.ext
    show ((SymplecticTransfer.dg d).val.map _).det = (γ.val.map _).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact congrArg _ (congrArg Units.val hd)
  · apply Units.ext
    show (diagonal fun i => (d i).val).map _ * diagonal _ = diagonal _ * (diagonal fun i => (d i).val).map _
    rw [diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => mul_comm _ _)

theorem nice_determinantConditionLevel (hL : Lev L U Uw S) (V : Cond L) (P : Finset (RamanujanSelberg.Pl L.K))
    (hV : ∀ w ∉ P, V w = ⊤) (hK : ∀ w ∈ P, Uw w = RamanujanSelberg.KO w L.N) : Nice U (DeterminantConditionLevel U V) := by
  have dconj : ∀ (u g : FiniteAdelicGL₁₂ L) (w : RamanujanSelberg.Pl L.K),
      GeneralLinearGroup.det (at' w (u * g * u⁻¹)) = GeneralLinearGroup.det (at' w g) := fun u g w => by
    simp only [map_mul, map_inv]
    rw [mul_comm (GeneralLinearGroup.det (at' w u)), mul_inv_cancel_right]
  refine ⟨inf_le_left, fun u hu g hg => ?_, fun t u hu => ?_⟩
  · rw [mem_determinantConditionLevel] at hg ⊢
    exact ⟨U.mul_mem (U.mul_mem hu hg.1) (U.inv_mem hu), fun w => by rw [dconj]; exact hg.2 w⟩
  have loc' : ∀ w : RamanujanSelberg.Pl L.K, ∃ a b : GL' L w, w ∈ P →
      a ∈ Uw w ∧ b ∈ Uw w ∧ GeneralLinearGroup.det a = 1 ∧ GeneralLinearGroup.det b = 1 ∧
      at' w u * at' w t * (at' w u)⁻¹ = a * at' w t * b := fun w => by
    by_cases hw : w ∈ P
    swap
    · exact ⟨1, 1, fun h => absurd h hw⟩
    obtain ⟨k1, h1, d, k2, h2, et⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL (at' w t)
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h1 h2
    have hu' : at' w u ∈ RamanujanSelberg.KO w L.N := hK w hw ▸ (mem_U hL.1 u).1 hu w
    obtain ⟨e, he, ed, ec⟩ := exists_e hu'
    refine ⟨at' w u * k1 * e⁻¹ * k1⁻¹, k2⁻¹ * e * k2 * (at' w u)⁻¹, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hK w hw]; exact mul_mem (mul_mem (mul_mem hu' h1) (inv_mem he)) (inv_mem h1)
    · rw [hK w hw]; exact mul_mem (mul_mem (mul_mem (inv_mem h2) he) h2) (inv_mem hu')
    · simp only [map_mul, map_inv, ed]
      rw [mul_right_comm (GeneralLinearGroup.det (at' w u)), mul_inv_cancel, one_mul, mul_inv_cancel]
    · simp only [map_mul, map_inv, ed]
      rw [mul_comm (GeneralLinearGroup.det k2)⁻¹, inv_mul_cancel_right, mul_inv_cancel]
    · rw [et]
      calc at' w u * (k1 * SymplecticTransfer.dg d * k2) * (at' w u)⁻¹
          = at' w u * k1 * e⁻¹ * (e * SymplecticTransfer.dg d) * k2 * (at' w u)⁻¹ := by group
        _ = at' w u * k1 * e⁻¹ * (SymplecticTransfer.dg d * e) * k2 * (at' w u)⁻¹ := by rw [ec]
        _ = _ := by group
  choose fa fb hab using loc'
  obtain ⟨lu, u1, u2⟩ := part P u
  obtain ⟨la, a1, a2⟩ := part2 P fa
  obtain ⟨lb, b1, b2⟩ := part2 P fb
  have hU := mem_U hL.1 u
  refine ⟨la * (lu⁻¹ * u), mem_determinantConditionLevel.2 ⟨(mem_U hL.1 _).2 fun w => ?_, fun w => ?_⟩,
    lb * (u⁻¹ * lu), mem_determinantConditionLevel.2 ⟨(mem_U hL.1 _).2 fun w => ?_, fun w => ?_⟩, finiteAdelicGL_ext_atPlace fun w => ?_⟩ <;>
    by_cases hw : w ∈ P
  · simpa [a1 w hw, u1 w hw] using (hab w hw).1
  · simpa [a2 w hw, u2 w hw] using hU.1 hu w
  · simp only [map_mul, map_inv, a1 w hw, u1 w hw, inv_mul_cancel, mul_one, (hab w hw).2.2.1]
    exact one_mem _
  · simp [hV w hw]
  · simpa [b1 w hw, u1 w hw] using (hab w hw).2.1
  · simpa [b2 w hw, u2 w hw] using inv_mem (hU.1 hu w)
  · simp only [map_mul, map_inv, b1 w hw, u1 w hw, inv_mul_cancel, mul_one, (hab w hw).2.2.2.1]
    exact one_mem _
  · simp [hV w hw]
  · simp only [map_mul, map_inv, a1 w hw, b1 w hw, u1 w hw, inv_mul_cancel, mul_one]
    exact (hab w hw).2.2.2.2
  · simp only [map_mul, map_inv, a2 w hw, b2 w hw, u2 w hw]
    group

end ArtinGaloisProofs.HalfIntegralShiftReduction
