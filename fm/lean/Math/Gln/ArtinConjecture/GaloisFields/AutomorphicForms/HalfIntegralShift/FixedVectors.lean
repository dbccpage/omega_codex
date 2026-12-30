import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.TwistEigenvalues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.DeterminantLevels
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.StabiliserAlgebra
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.IsotypicProjector
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix ArtinGalois.ZCoh
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction

theorem fixed_of_orbit {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
    (KG H : Subgroup G) (hle : H ≤ KG) (hnorm : ∀ k ∈ KG, ∀ h ∈ H, k * h * k⁻¹ ∈ H) (s : Set W)
    (hfin : ∀ x ∈ s, ((fun k => π k x) '' (KG : Set G)).Finite)
    (horb : ∀ x ∈ s, ∀ k ∈ KG, ∃ h ∈ H, π k x = π h x) {y : W} (hy : y ∈ Submodule.span ℂ s)
    (hfix : ∀ h ∈ H, π h y = y) {k : G} (hk : k ∈ KG) : π k y = y := by
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_set.1 hy
  let O : Set W := ⋃ x ∈ c.support, (fun k => π k x) '' (KG : Set G)
  have hO : O.Finite := (c.support.finite_toSet).biUnion fun x hx => hfin x (hc hx)
  have : Fintype ↥O := hO.fintype
  have mem : ∀ g ∈ KG, ∀ z ∈ O, π g z ∈ O := fun g hg z hz => by
    simp only [O, Set.mem_iUnion, Set.mem_image] at hz ⊢
    obtain ⟨x, hx, g', hg', rfl⟩ := hz
    exact ⟨x, hx, g * g', KG.mul_mem hg hg', by rw [map_mul]; rfl⟩
  let r : KG →* Equiv.Perm ↥O :=
    { toFun := fun g =>
        { toFun := fun z => ⟨π (g : G) z.1, mem _ g.2 _ z.2⟩
          invFun := fun z => ⟨π ((g⁻¹ : KG) : G) z.1, mem _ (g⁻¹).2 _ z.2⟩
          left_inv := fun z => Subtype.ext (by
            show π ((g⁻¹ : KG) : G) (π (g : G) z.1) = z.1
            rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul, inv_mul_cancel]; simp)
          right_inv := fun z => Subtype.ext (by
            show π (g : G) (π ((g⁻¹ : KG) : G) z.1) = z.1
            rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul, mul_inv_cancel]; simp) }
      map_one' := Equiv.ext fun z => Subtype.ext (by show π ((1 : KG) : G) z.1 = z.1; simp)
      map_mul' := fun a b => Equiv.ext fun z => Subtype.ext (by
        show π ((a * b : KG) : G) z.1 = π (a : G) (π (b : G) z.1)
        rw [Subgroup.coe_mul, map_mul]; rfl) }
  let PH : Finset (Equiv.Perm ↥O) := Finset.univ.filter fun p => ∃ h : KG, (h : G) ∈ H ∧ r h = p
  have h1 : r 1 ∈ PH := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, H.one_mem, rfl⟩
  have self : ∀ x (hx : x ∈ c.support), x ∈ O := fun x hx => by
    simp only [O, Set.mem_iUnion, Set.mem_image]
    exact ⟨x, hx, 1, KG.one_mem, by simp⟩
  let T : W → W := fun x => if h : x ∈ O then ∑ p ∈ PH, (p ⟨x, h⟩ : W) else 0
  have hT : ∀ x ∈ c.support, π k (T x) = T x := fun x hx => by
    obtain ⟨h0, hh0, e0⟩ := horb x (hc hx) k hk
    simp only [T, dif_pos (self x hx), map_sum]
    let rk := r ⟨k, hk⟩
    let r0 := r ⟨h0, hle hh0⟩
    refine Finset.sum_bij' (fun p _ => rk * p * rk⁻¹ * r0) (fun p _ => rk⁻¹ * (p * r0⁻¹) * rk) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨-, h, hh, rfl⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨k, hk⟩ * h * ⟨k, hk⟩⁻¹ * ⟨h0, hle hh0⟩,
        H.mul_mem (hnorm k hk _ hh) hh0, ?_⟩
      simp [rk, r0]
    · intro p hp
      obtain ⟨-, h, hh, rfl⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨k, hk⟩⁻¹ * (h * ⟨h0, hle hh0⟩⁻¹) * ⟨k, hk⟩, ?_, ?_⟩
      · have := hnorm k⁻¹ (KG.inv_mem hk) _ (H.mul_mem hh (H.inv_mem hh0))
        rw [inv_inv] at this
        exact this
      · simp [rk, r0]
    · intro p _; group
    · intro p _; group
    · intro p _
      have e : r0 ⟨x, self x hx⟩ = rk ⟨x, self x hx⟩ := Subtype.ext e0.symm
      simp only [Equiv.Perm.mul_apply, e, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rfl
  have hsum : (PH.card : ℂ) • (c.sum fun x a => a • x) = c.sum fun x a => a • T x := by
    simp only [Finsupp.sum]
    have : ∀ p ∈ PH, (∑ x ∈ c.support, c x • x) = ∑ x ∈ c.support, c x • (if h : x ∈ O then (p ⟨x, h⟩ : W) else 0) := by
      intro p hp
      obtain ⟨-, h, hh, rfl⟩ := Finset.mem_filter.1 hp
      refine (hfix _ hh).symm.trans ?_
      simp only [Finsupp.sum, map_sum, map_smul]
      exact Finset.sum_congr rfl fun x hx => by rw [dif_pos (self x hx)]; rfl
    rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const, Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [T, dif_pos (self x hx), Finset.smul_sum]
  have hne : (PH.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨_, h1⟩)
  refine smul_right_injective W hne ?_
  show (PH.card : ℂ) • π k _ = (PH.card : ℂ) • _
  rw [← map_smul, hsum]
  simp only [Finsupp.sum, map_sum, map_smul]
  exact Finset.sum_congr rfl fun x hx => by rw [hT x hx]

theorem mem_fix {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {U : Subgroup (GL (Fin n) x.K)} {v : σ.V} :
    v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U ↔ ∀ u ∈ U, σ.π u v = v := by
  simp [ArtinGalois.CohomologicalHeckeSystems.Fix, Submodule.mem_iInf, sub_eq_zero]

theorem fix_det {L : NumberFieldOddRank} {w : RamanujanSelberg.Pl L.K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N) (H : Subgroup (w.adicCompletion L.K)ˣ)
    (h1 : Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ (RamanujanSelberg.KO w L.N)) = 1) :
    ArtinGalois.CohomologicalHeckeSystems.Fix σ (RamanujanSelberg.KO w L.N ⊓ H.comap GeneralLinearGroup.det) = ArtinGalois.CohomologicalHeckeSystems.Fix σ (RamanujanSelberg.KO w L.N) := by
  refine le_antisymm (fun y hy => mem_fix.2 fun k hk => ?_) (fun y hy => mem_fix.2 fun u hu => mem_fix.1 hy u hu.1)
  obtain ⟨v0, hv0, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ArtinGaloisProofs.p2.fix_ne_bot_of_line σ _ h1)
  haveI := σ.irr
  let Z : Submodule ℂ σ.V := Submodule.span ℂ (Set.range fun g => σ.π g v0)
  have hZ : Z = ⊤ := by
    let Z' : Subrepresentation σ.π := ⟨Z, fun g v hv => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨g', rfl⟩
        exact Submodule.subset_span ⟨g * g', by dsimp only; rw [map_mul]; rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [map_add]; exact Z.add_mem ha hb
      · intro a b _ hb; rw [map_smul]; exact Z.smul_mem a hb⟩
    rcases eq_bot_or_eq_top Z' with e | e
    · refine absurd ?_ hne
      have : v0 ∈ Z'.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
      rw [e] at this
      exact this
    · exact congrArg Subrepresentation.toSubmodule e
  refine fixed_of_orbit σ.π (RamanujanSelberg.KO w L.N) (RamanujanSelberg.KO w L.N ⊓ H.comap GeneralLinearGroup.det) inf_le_left
    (fun k hk h hh => ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hk hh.1) (Subgroup.inv_mem _ hk), ?_⟩)
    (Set.range fun g => σ.π g v0) ?_ ?_ (show y ∈ Z by rw [hZ]; exact Submodule.mem_top) (mem_fix.1 hy) hk
  · show GeneralLinearGroup.det (k * h * k⁻¹) ∈ H
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    exact hh.2
  · intro z _
    have : CompactSpace ↥(RamanujanSelberg.KO w L.N) := isCompact_iff_compactSpace.1 (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact)
    let St : Subgroup ↥(RamanujanSelberg.KO w L.N) :=
      { carrier := {g | σ.π (g : GL' L w) z = z}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          show σ.π ((a : GL' L w) * b) z = z
          rw [map_mul]; show σ.π (a : GL' L w) (σ.π (b : GL' L w) z) = z
          rw [show σ.π (b : GL' L w) z = z from hb]; exact ha
        inv_mem' := fun {a} ha => by
          show σ.π ((a : GL' L w)⁻¹) z = z
          conv_lhs => rw [← show σ.π (a : GL' L w) z = z from ha]
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel]; simp }
    have hop' : IsOpen (St : Set ↥(RamanujanSelberg.KO w L.N)) := (σ.smooth z).preimage continuous_subtype_val
    haveI := St.quotient_finite_of_isOpen hop'
    refine (Set.finite_range fun q : ↥(RamanujanSelberg.KO w L.N) ⧸ St => σ.π (q.out : GL' L w) z).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul St (⟨g, hg⟩ : ↥(RamanujanSelberg.KO w L.N))
    refine ⟨QuotientGroup.mk ⟨g, hg⟩, ?_⟩
    show σ.π _ z = σ.π g z
    rw [hs, Subgroup.coe_mul, map_mul]
    show σ.π g (σ.π _ z) = _
    rw [show σ.π ((s : ↥(RamanujanSelberg.KO w L.N)) : GL' L w) z = z from s.2]
  · rintro _ ⟨g, rfl⟩ k hk
    obtain ⟨k1, m1, d, k2, m2, et⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at m1 m2
    obtain ⟨e, he, ed, ec⟩ := exists_e (L := L) (w := w) hk
    refine ⟨k * k1 * e⁻¹ * k1⁻¹, ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hk m1) (Subgroup.inv_mem _ he))
      (Subgroup.inv_mem _ m1), ?_⟩, ?_⟩
    · show GeneralLinearGroup.det (k * k1 * e⁻¹ * k1⁻¹) ∈ H
      simp only [map_mul, map_inv, ed]
      rw [mul_right_comm (GeneralLinearGroup.det k), mul_inv_cancel, one_mul, mul_inv_cancel]
      exact one_mem _
    · have hv := mem_fix.1 hv0 (k2⁻¹ * e * k2) (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ m2) he) m2)
      have eq : k * g = k * k1 * e⁻¹ * k1⁻¹ * g * (k2⁻¹ * e * k2) := by
        rw [et]
        calc k * (k1 * SymplecticTransfer.dg d * k2) = k * k1 * e⁻¹ * (e * SymplecticTransfer.dg d) * k2 := by group
          _ = k * k1 * e⁻¹ * (SymplecticTransfer.dg d * e) * k2 := by rw [ec]
          _ = _ := by group
      rw [← Module.End.mul_apply, ← map_mul, eq, map_mul, Module.End.mul_apply, hv, map_mul]
      rfl

end ArtinGaloisProofs.HalfIntegralShiftReduction
