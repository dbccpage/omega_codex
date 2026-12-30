import Gln.ArtinConjecture.GaloisFields.Families.ToralPlaces.LocalSum
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice CanP PadicComplexUltrapower cstQ)
open DworkFamily.St (Fld Ql)
open LocalCorrespondence (lf WD)
namespace ArtinGaloisProofs.PlacewiseTorality

theorem norm_cast {p : ℕ} [Fact p.Prime] (z : Ql p) : ‖algebraMap (Ql p) ℂ_[p] z‖ = ‖z‖ := PadicComplex.norm_extends p z

theorem norm_const {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) : ‖algebraMap ℂ_[p] (Ultra ℂ_[p]) c‖ = ‖c‖ :=
  tendsto_nhds_unique (HasLim.const c).tendsto_norm (tendsto_const_nhds)

theorem norm_constantEmbedding {p : ℕ} [Fact p.Prime] (z : Ql p) : ‖cstQ p z‖ = ‖z‖ := (norm_const _).trans (norm_cast z)

theorem hasLim_constantEmbedding {p : ℕ} [Fact p.Prime] {a : ℕ → Ql p} {z : Ql p} (h : Tendsto a NatHyperfilter (𝓝 z)) :
    HasLim (fun n => algebraMap (Ql p) ℂ_[p] (a n)) (cstQ p z) := by
  refine (HasLim.const (algebraMap (Ql p) ℂ_[p] z)).of_sub ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [← map_sub, norm_cast] using tendsto_iff_norm_sub_tendsto_zero.1 h

theorem nonunit {p : ℕ} [Fact p.Prime] {B : ArtinSoluble.Z.Base p} {L : LimitField p} {A : Type} [CommRing A] (X : Family B L A)
    {x : A →+* Ultra ℂ_[p]} (hx : x ∈ X.pts) {a : A} (h : ‖x a‖ < 1) : ¬ IsUnit a := by
  rintro ⟨u, rfl⟩
  have h1 : ‖x u‖ * ‖x (u⁻¹ : Aˣ)‖ = ‖(1 : Ultra ℂ_[p])‖ := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one]
  rw [norm_one] at h1
  nlinarith [norm_nonneg (x u), norm_nonneg (x (u⁻¹ : Aˣ)), X.norm_le hx (u⁻¹ : Aˣ)]

theorem isSum_iso {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → WD x 1} {V V' : WD x n} (h : WD.IsSum U 0 V) (hi : V.Iso V') :
    WD.IsSum U 0 V' := by
  obtain ⟨X, hN, hρ⟩ := hi
  obtain ⟨e, j, top, hj⟩ := h
  refine ⟨e, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · simp only [Matrix.mulVecLin_mul, LinearMap.range_comp, ← Submodule.map_iSup, top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit)
  · rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hj i).1, ← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hρ, Matrix.mul_assoc, (hj i).2, Matrix.mul_smul, ← Matrix.mul_assoc]

def triv (x : LocalCorrespondence.LF) : WD x 1 :=
  ⟨1, 0, by simp, .zero, by simp, fun _ => by simpa using Module.End.isSemisimple_id⟩

theorem norm_sub_one_sq {F : Type} [NormedField F] [IsUltrametricDist F] (h2 : ‖(2 : F)‖ ≤ 1) {a s : F}
    (hs : s = 1 ∨ s = -1) (h : ‖a - s‖ < 1) : ‖a ^ 2 - 1‖ < 1 := by
  have e : a ^ 2 - 1 = (a - s) * ((a - s) + 2 * s) := by rcases hs with rfl | rfl <;> ring
  have hs1 : ‖(2 : F) * s‖ ≤ 1 := by rcases hs with rfl | rfl <;> simpa using h2
  rw [e, norm_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) h
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hs1)

theorem norm_delta {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} (b : FiniteOrderDiamondBase D c) (v : Fin D.r → ℤ_[J.p]) :
    ‖((b.δ (Multiplicative.ofAdd v) : b.c'.O) : Ql J.p) - 1‖ < 1 := by
  obtain ⟨N, hN, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' J.p J.fp.out.ne_one
  obtain ⟨u, hu⟩ : IsUnit (m : ℤ_[J.p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => hm ?_)
    exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (p := J.p) (m : ℤ)).1 (by simpa using hlt)
  have e : (Multiplicative.ofAdd ((↑u⁻¹ : ℤ_[J.p]) • v)) ^ m = Multiplicative.ofAdd v := by
    rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[J.p], smul_smul, ← hu, Units.mul_inv, one_smul]
  have h1 : (b.δ (Multiplicative.ofAdd v)) ^ J.p ^ k = 1 := by
    rw [← e, map_pow, ← pow_mul, mul_comm]
    exact DFunLike.congr_fun hpow (Multiplicative.ofAdd ((↑u⁻¹ : ℤ_[J.p]) • v))
  refine ArtinSoluble.P.Disc.norm_lt_of_pow (n := k) ?_
  rw [sub_add_cancel]
  exact congrArg (fun o : b.c'.Oˣ => ((o : b.c'.O) : Ql J.p)) h1

variable [CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c} {Bz : ArtinSoluble.Z.Base J.p}

theorem diamond_value_at_finite_order_point (Sl : Slice a b) {y : Sl.Λ →+* PadicComplexUltrapower J.p} (hy : Sl.IsFiniteOrderSlicePoint y) {x : 𝓕.TT →+* Ql J.p}
    (hE : 𝓕.Ext x (y.comp Sl.s)) (e : ArtinGalois.Fam.Dg D) :
    x (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT (Iwasawa.of c.O (1, e))) = ((b.δ e : b.c'.O) : Ql J.p) := by
  refine (cstQ J.p).injective ((hE.1 _).symm.trans ?_)
  have e1 : 𝓕.toW (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT (Iwasawa.of c.O (1, e))) = 𝓕.sW (Iwasawa.of c.WW (1, e)) := by
    have e2 : algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (ArtinGalois.Fam.SrW D c) (Iwasawa.of c.O (1, e)) = Iwasawa.of c.WW (1, e) :=
      ArtinSoluble.Iwasawa.mapCoeff_of _ _
    rw [← e2]
    exact ((Algebra.TensorProduct.includeLeft (R := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (S := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT)
      (B := ArtinGalois.Fam.SrW D c)).commutes _).trans
      ((Algebra.TensorProduct.includeRight (R := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT) (B := ArtinGalois.Fam.SrW D c)).commutes _).symm
  rw [RingHom.comp_apply, e1, Sl.sG, map_one, map_one, one_mul]
  exact hy.1 _

theorem ι_eq (hB : ArtinGalois.ZW.Fits Bz) (z : ℂ) : Bz.ι z = algebraMap (Ql J.p) ℂ_[J.p] (J.iC.symm z) := by
  conv_lhs => rw [← RingEquiv.apply_symm_apply J.iC z]
  exact hB.ι _

theorem unr_eq {x : LocalCorrespondence.LF} {U : WD x 1} (h : U.Unr) {u : x.W} (hu : LocalCorrespondence.LF.deg u = 0) : U.ρ u 0 0 = 1 := by
  have : (fun _ => (1 : ℂ)) ∈ U.inv := h.2 ▸ Submodule.mem_top
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at this
  have h1 := congrFun (this u hu) 0
  simpa [Matrix.mulVec, dotProduct, sub_eq_zero] using h1

theorem core (h8 : ArtinGalois.Fam.BlockPolynomialsStatement) (hB : ArtinGalois.ZW.Fits Bz) (Sl : Slice a b)
    (X : Family Bz (LimitField.ofField _ D.K) Sl.Λ) (hX : ArtinGalois.ZW.IsBase Sl X) (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K)
    (hw : ArtinGalois.Fam.OvR D i w) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    (τ : ∀ n, (lf (w n)).W) (hτ : ∀ n, LocalCorrespondence.LF.deg (τ n) = 0) :
    ∃ δ : Fin D.N → Sl.Λ, (∀ j, ¬ IsUnit (δ j - 1)) ∧ ∀ y ∈ X.pts, ∃ (χ : _) (x : 𝓕.TT →+* Ql J.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (U : ∀ n, Fin D.N → WD (lf (w n)) 1), 𝓕.Appr χ x Fs ∧
      (∀ᶠ n in NatHyperfilter, ArtinGalois.ZW.IsOf (X.π y n) (Fs n) ∧ ArtinGalois.Fam.Toral (w n) (Fs n) ∧
        (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r (w n) (Fs n) V ∧ WD.IsSum (U n) 0 V) ∧ ∀ j, Good Bz.ι (U n j)) ∧
      ∀ j, HasLim (fun n => Bz.ι ((U n j).ρ (τ n) 0 0)) (y (δ j)) := by
  classical
  choose Φ hΦ using fun n => ArtinSoluble.Z.Form.FC.exists_frob (lf (w n))
  obtain ⟨⟨Hp, Hm, -, -, -, -, hblk⟩, hdia⟩ := h8 J D c 𝔊 φ0 𝓕 i w hw Φ hΦ
  obtain ⟨δd, hδd⟩ := hdia ar ε r hL τ hτ
  let δ : Fin D.N → Sl.Λ := fun j =>
    if j.val < J.b + 1 then 1 else Sl.s (𝓕.toW (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT δd))
  have key : ∀ y ∈ X.pts, ∃ (χ : _) (x : 𝓕.TT →+* Ql J.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (U : ∀ n, Fin D.N → WD (lf (w n)) 1), 𝓕.Appr χ x Fs ∧ 𝓕.Ext x (y.comp Sl.s) ∧
      (∀ᶠ n in NatHyperfilter, ArtinGalois.ZW.IsOf (X.π y n) (Fs n) ∧ ArtinGalois.Fam.Toral (w n) (Fs n) ∧
        (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r (w n) (Fs n) V ∧ WD.IsSum (U n) 0 V) ∧ ∀ j, Good Bz.ι (U n j)) ∧
      ∀ j, HasLim (fun n => Bz.ι ((U n j).ρ (τ n) 0 0)) (y (δ j)) := by
    intro y hy
    obtain ⟨χ, x, Fs, hA, hE, hof⟩ := hX.forms y hy
    obtain ⟨hex, hU⟩ := hblk χ x Fs hA ar ε r hL
    have hne : ∀ n, ∃ U : Fin D.N → WD (lf (w n)) 1, (∃ U', ArtinGalois.Fam.Blocks r (Φ n) (Fs n) U') →
        ArtinGalois.Fam.Blocks r (Φ n) (Fs n) U := fun n => by
      by_cases h : ∃ U', ArtinGalois.Fam.Blocks r (Φ n) (Fs n) U'
      · obtain ⟨U', h'⟩ := h
        exact ⟨U', fun _ => h'⟩
      · exact ⟨fun _ => triv _, fun h' => absurd h' h⟩
    choose U hU' using hne
    have hbl : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Blocks r (Φ n) (Fs n) (U n) := hex.mono fun n => hU' n
    obtain ⟨-, -, hunr, hlim⟩ := hU U hbl
    have hFo : Sl.IsFiniteOrderSlicePoint y := ((hX.pts y).1 hy).1
    have small : ∀ j : Fin D.N, ∀ᶠ n in NatHyperfilter, ∀ u, LocalCorrespondence.LF.deg u = 0 → ‖Bz.ι ((U n j).ρ u 0 0) - 1‖ < 1 := by
      intro j
      by_cases hj : j.val < J.b + 1
      · filter_upwards [hunr] with n hn u hu
        simp [unr_eq (hn j hj) hu]
      · have hne : ∀ n, ∃ u : (lf (w n)).W, LocalCorrespondence.LF.deg u = 0 ∧
            ((∃ u', LocalCorrespondence.LF.deg u' = 0 ∧ ¬ ‖Bz.ι ((U n j).ρ u' 0 0) - 1‖ < 1) → ¬ ‖Bz.ι ((U n j).ρ u 0 0) - 1‖ < 1) :=
          fun n => by
            by_cases h : ∃ u', LocalCorrespondence.LF.deg u' = 0 ∧ ¬ ‖Bz.ι ((U n j).ρ u' 0 0) - 1‖ < 1
            · obtain ⟨u', d, h'⟩ := h
              exact ⟨u', d, fun _ => h'⟩
            · exact ⟨τ n, hτ n, fun h' => absurd h' h⟩
        choose τ' hd hbad using hne
        obtain ⟨δ', hδ'⟩ := hdia ar ε r hL τ' hd
        have ht := hlim i τ' δ' hw hd hδ' j (not_lt.1 hj)
        have hnorm : ‖x (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT δ') - 1‖ < 1 := by
          obtain ⟨t, l, -, -, rfl⟩ := hδ'
          rw [diamond_value_at_finite_order_point Sl hFo hE]
          exact norm_delta b _
        filter_upwards [((ht.sub_const 1).norm).eventually_lt_const hnorm] with n hn u hu
        by_contra hb
        refine hbad n ⟨u, hu, hb⟩ ?_
        rwa [ι_eq hB, ← map_one (algebraMap (Ql J.p) ℂ_[J.p]), ← map_sub, norm_cast]
    have hgood : ∀ᶠ n in NatHyperfilter, ∀ j, Good Bz.ι (U n j) := by
      filter_upwards [eventually_all.2 small, hbl] with n h1 h2 j
      refine good_of _ _ (hΦ n) (h1 j) (norm_sub_one_sq ?_ (s := if j.val < J.b + 1 then 1 else -1) ?_ ?_)
      · exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℂ_[J.p] 2
      · split_ifs <;> simp
      · have := h2.2 j
        rw [← norm_cast, map_sub, ← ι_eq hB] at this
        split_ifs at this ⊢ <;> simpa using this
    refine ⟨χ, x, Fs, U, hA, hE, ?_, fun j => ?_⟩
    · filter_upwards [hof, hgood, hbl] with n h1 h2 h3
      refine ⟨h1, fun ar' ε' r' hL' V' hV' => ?_, h3.1, h2⟩
      obtain ⟨pos, cusp, odd, sph, kk, inf, e⟩ := h1
      obtain ⟨⟨V, hV, hsum⟩, -⟩ := h3
      obtain ⟨σ, l, iso⟩ := hV
      obtain ⟨σ', l', iso'⟩ := hV'
      let π : Form := ⟨D.K, ⟨D.N, pos, Fs n, cusp⟩, 0, odd, sph, kk, inf⟩
      have hiso : WD.Iso V V' := Form.IsPar.unique (π := π) ⟨ar, ε, r, σ, hL, l.2, iso⟩ ⟨ar', ε', r', σ', hL', l'.2, iso'⟩
      exact ⟨U n, isSum_iso hsum hiso⟩
    · by_cases hj : j.val < J.b + 1
      · simp only [δ, if_pos hj, map_one]
        refine HasLim.one.congr ?_
        filter_upwards [hunr] with n hn
        rw [unr_eq (hn j hj) (hτ n), map_one]
      · simp only [δ, if_neg hj]
        rw [show y (Sl.s (𝓕.toW _)) = _ from hE.1 _]
        exact (hasLim_constantEmbedding (hlim i τ δd hw hτ hδd j (not_lt.1 hj))).congr (.of_forall fun n => (ι_eq hB _).symm)
  refine ⟨δ, fun j => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ : X.pts.Nonempty := Set.nonempty_iff_ne_empty.2 fun h =>
      one_ne_zero (α := Sl.Λ) (X.dense 1 fun x hx => absurd (h ▸ hx) (Set.notMem_empty x))
    refine nonunit X hy ?_
    by_cases hj : j.val < J.b + 1
    · simp only [δ, if_pos hj, sub_self, map_zero, norm_zero]
      exact zero_lt_one
    obtain ⟨χ, x, Fs, U, -, hE, -⟩ := key y hy
    simp only [δ, if_neg hj, map_sub, map_one]
    rw [show y (Sl.s (𝓕.toW _)) = _ from hE.1 _, ← map_one (cstQ J.p), ← map_sub, norm_constantEmbedding]
    obtain ⟨t, l, -, -, rfl⟩ := hδd
    rw [diamond_value_at_finite_order_point Sl ((hX.pts y).1 hy).1 hE]
    exact norm_delta b _
  · obtain ⟨χ, x, Fs, U, h1, -, h2, h3⟩ := key y hy
    exact ⟨χ, x, Fs, U, h1, h2, h3⟩

end ArtinGaloisProofs.PlacewiseTorality
