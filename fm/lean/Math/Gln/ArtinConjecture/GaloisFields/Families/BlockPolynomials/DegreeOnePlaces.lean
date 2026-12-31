import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.PlacesAbove
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.ResidueClass
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.ArtinMapTransfer
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

theorem under_q {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n)) : w.under (𝓞 D.F) = D.q i n := by
  refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
  exact ArtinGaloisProofs.NebentypusDeterminant.mem_w_iff h y

theorem ram_one {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n)) : w.asIdeal.ramificationIdx (𝓞 D.F) = 1 := by
  obtain ⟨P, hP, hPK, hPF⟩ := h
  have := hP
  haveI : IsScalarTower D.F D.K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← hPK, WeilDeligneTheory.ram_eq, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]
  refine Subgroup.relIndex_eq_one.2 (le_trans (inf_le_inf_right _ fun g hg => ?_) (D.q_splitsCompletely i n P hP hPF))
  exact Ideal.inertia_le_stabilizer P hg

theorem inert_one {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n)) : w.asIdeal.inertiaDeg (𝓞 D.F) = 1 := by
  have hu := under_q h
  have := w.isMaximal
  have := (D.q i n).isMaximal
  haveI : w.asIdeal.LiesOver (D.q i n).asIdeal := ⟨by rw [← hu]; rfl⟩
  have hsurj : Function.Surjective (algebraMap (𝓞 D.F ⧸ (D.q i n).asIdeal) (𝓞 D.K ⧸ w.asIdeal)) := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨P, hPm, hPK, hPF⟩ := h
    have hne : P.under (𝓞 D.F) ≠ ⊥ := by
      rw [hPF]
      exact (D.q i n).ne_bot
    obtain ⟨y, hy⟩ := ArtinGaloisProofs.NebentypusDeterminant.res_exists D.F D.K P hne (D.q_splitsCompletely i n P hPm hPF) a
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    show Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 D.F) (𝓞 D.K) y) = _
    rw [eq_comm, Ideal.Quotient.eq, ← hPK, Ideal.mem_comap, map_sub, ArtinGaloisProofs.NebentypusDeterminant.algebraMap_algebraic_integers_tower]
    exact hy
  rw [Ideal.inertiaDeg_eq_of_isMaximal (D.q i n).asIdeal w.asIdeal]
  refine le_antisymm ?_ Module.finrank_pos
  refine (finrank_le_one (1 : 𝓞 D.K ⧸ w.asIdeal) fun z => ?_)
  obtain ⟨r, hr⟩ := hsurj z
  exact ⟨r, by rw [Algebra.smul_def, mul_one, hr]⟩

theorem ex_ext (hL : LocalCorrespondence.LLC) {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n)) :
    ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over := by
  rw [← under_q h]
  exact hL.2.1.2.2 _ _ w

theorem deg_one {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n))
    (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w)) (he : e.Over) : e.deg = 1 := by
  revert e
  rw [← under_q h]
  intro e he
  rw [(ArtinGaloisProofs.e_deg.deg_eq w e he).1, ram_one h, inert_one h, one_mul]

section
variable {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F}

theorem v_exp {x : (LocalCorrespondence.lf v).K} (hx : x ≠ 0) : ∃ k : ℤ, Valued.v x = WithZero.exp k ∧ ‖x‖ = SymplecticTransfer.qv v ^ k := by
  have h0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  exact ⟨WithZero.log (Valued.v x), (WithZero.exp_log h0).symm, SymplecticTransfer.norm_of_val v (WithZero.exp_log h0).symm⟩

theorem v_one {x : (LocalCorrespondence.lf v).K} : Valued.v x = 1 ↔ ‖x‖ = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨k, hk, hn⟩ := v_exp hx
  rw [hk, hn, ← WithZero.exp_zero, WithZero.exp_inj]
  exact (zpow_eq_one_iff_right₀ (by linarith [SymplecticTransfer.one_lt_residueCard₇ v]) (SymplecticTransfer.one_lt_residueCard₇ v).ne').symm

theorem valued_lt_one_iff_norm_lt_one {x : (LocalCorrespondence.lf v).K} : Valued.v x < 1 ↔ ‖x‖ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨k, hk, hn⟩ := v_exp hx
  rw [hk, hn, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  exact (zpow_lt_one_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)).symm

end

theorem localNorm_eq_of_embedding_eq {x y : LocalCorrespondence.LF} (e e' : LocalCorrespondence.Ext x y) (h : e.f = e'.f) (a : y.K) : e.nm a = e'.nm a := by
  unfold LocalCorrespondence.Ext.nm
  rw [h]

theorem f_uniq {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K}
    (e e' : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w)) (he : e.Over) (he' : e'.Over) : e.f = e'.f :=
  DFunLike.coe_injective (ArtinGaloisProofs.e_deg.eq_on (v := D.q i n) e.cont e'.cont fun z => (he z).trans (he' z).symm)

theorem ext_data (hL : LocalCorrespondence.LLC) {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n)) :
    ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over ∧ Function.Surjective e.f ∧ (∀ a, e.nm (e.f a) = a) ∧
      ∀ a, ‖e.f a‖ = ‖a‖ := by
  obtain ⟨e, he⟩ := ex_ext hL h
  have h1 := deg_one h e he
  exact ⟨e, he, ArtinGaloisProofs.a5_l5s.surj e h1, fun a => by rw [ArtinGaloisProofs.l3b.norm_embedding_eq_pow_deg, h1, pow_one], ArtinGaloisProofs.a5_l5s.norm_f e h1⟩

theorem res_unit (hL : LocalCorrespondence.LLC) {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n)) {x : (LocalCorrespondence.lf w).K}
    (hx : Valued.v x = 1) : ∃ (t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) (y : 𝓞 D.F),
      (t : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y ∧
      ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over →
        Valued.v (e.nm x - algebraMap D.F ((D.q i n).adicCompletion D.F) (y : D.F)) < 1 := by
  obtain ⟨t, y, hy, hxy⟩ := ArtinGaloisProofs.NebentypusDeterminant.exists_isResidueClassOf i n h hx
  refine ⟨t, y, hy.symm, fun e he => ?_⟩
  obtain ⟨e0, he0, hsurj, hnm, hnorm⟩ := ext_data hL h
  rw [localNorm_eq_of_embedding_eq e e0 (f_uniq e e0 he he0)]
  obtain ⟨a, rfl⟩ := hsurj x
  rw [hnm]
  refine valued_lt_one_iff_norm_lt_one.2 ?_
  rw [← hnorm, map_sub]
  refine valued_lt_one_iff_norm_lt_one.1 ?_
  convert hxy using 3
  exact he0 _

theorem deg_eq_of_norm_artin {ar : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt ar) {x : LocalCorrespondence.LF} (w : x.W) {k : ℤ} (h : ‖(ar x w : x.K)‖ = (x.q : ℝ) ^ k) :
    LocalCorrespondence.LF.deg w = k := by
  rw [(hA x).2.1] at h
  exact (zpow_right_inj₀ (by linarith [ArtinGaloisProofs.a5_l5s.one_lt_q x]) (ArtinGaloisProofs.a5_l5s.one_lt_q x).ne').1 h

theorem v_deg0 {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {ar : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt ar) (τ : (LocalCorrespondence.lf v).W)
    (h : LocalCorrespondence.LF.deg τ = 0) : Valued.v ((ar (LocalCorrespondence.lf v) τ : (LocalCorrespondence.lf v).Kˣ) : (LocalCorrespondence.lf v).K) = 1 := by
  rw [v_one, (hA _).2.1, h, zpow_zero]

theorem ex_unif (hL : LocalCorrespondence.LLC) {ar : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt ar) {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K}
    (h : PlaceLiesAbove w (D.q i n)) :
    ∃ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 ∧ ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over →
      (ar (LocalCorrespondence.lf w) Φ : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) := by
  obtain ⟨e, he, hsurj, hnm, hnorm⟩ := ext_data hL h
  have hu : ‖(D.unif i n : (LocalCorrespondence.lf (D.q i n)).K)‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-1 : ℤ) := by
    rw [← ArtinGaloisProofs.a5_l5s.q_eq e (deg_one h e he)]
    exact SymplecticTransfer.norm_of_val _ (D.hunif i n)
  have hne : e.f (D.unif i n) ≠ 0 := by
    intro h0
    rw [← norm_eq_zero, hnorm, hu] at h0
    exact zpow_ne_zero _ (by linarith [ArtinGaloisProofs.a5_l5s.one_lt_q (LocalCorrespondence.lf w)]) h0
  obtain ⟨Φ, hΦ⟩ := (hA (LocalCorrespondence.lf w)).1 (Units.mk0 _ hne)
  refine ⟨Φ, deg_eq_of_norm_artin hA Φ ?_, fun e' he' => ?_⟩
  · rw [hΦ, Units.val_mk0, hnorm, hu]
  · rw [hΦ, Units.val_mk0, f_uniq e' e he' he]

end ArtinGaloisProofs.F8_blocks
