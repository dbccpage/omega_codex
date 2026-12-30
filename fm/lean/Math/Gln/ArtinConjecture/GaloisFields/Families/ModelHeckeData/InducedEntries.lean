import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.UltrafilterLimits
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.HeckeAlgebraMap
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.Model
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.InertiaFrobeniusChebotarev
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.GaloisActionPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.HeckeAxisLocal
open ArtinSoluble ArtinSoluble.Main Polynomial Filter
open scoped NumberField

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}

theorem sep_O (a : c.O) (h : ∀ k : ℕ, a ∈ Ideal.span {((B.p : c.O)) ^ k}) : a = 0 := by
  have hle : ∀ k : ℕ, ‖(a : DworkFamily.St.Ql B.p)‖ ≤ ‖((B.p : ℕ) : DworkFamily.St.Ql B.p)‖ ^ k := fun k => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (h k)
    have hb1 : ‖(b : DworkFamily.St.Ql B.p)‖ ≤ 1 := by
      have := b.2.2
      change Valued.v (b : DworkFamily.St.Ql B.p) ≤ 1 at this
      exact_mod_cast this
    rw [← hb]
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) hb1
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (LocalLiftingRing.norm_l (l := B.p))
  have : ‖(a : DworkFamily.St.Ql B.p)‖ ≤ 0 := ge_of_tendsto' t hle
  exact Subtype.ext (norm_le_zero_iff.1 this)

theorem iwLim_unique' {W : Type} [CommGroup W] [TopologicalSpace W] [IsFiniteZpModule B.p W] {x : ℕ → Iwasawa c.O W}
    {y y' : Iwasawa c.O W} (h : ArtinGalois.Fam.IsIwasawaUltralimit B.p x y) (h' : ArtinGalois.Fam.IsIwasawaUltralimit B.p x y') : y = y' := by
  refine ArtinSoluble.Iwasawa.ext fun U => sub_eq_zero.1 ?_
  have key : ∀ g, (Iwasawa.proj U y - Iwasawa.proj U y').coeff g = 0 := fun g => sep_O _ fun k => by
    obtain ⟨n, h1, h2⟩ := ((h U k).and (h' U k)).exists
    have := sub_mem h2 h1
    rw [← map_sub, show x n - y' - (x n - y) = y - y' by ring, map_sub] at this
    exact ArtinGaloisProofs.F8R_S.mem_span_level.1 this g
  exact MonoidAlgebra.ext (Finsupp.ext fun g => by simpa using key g)


theorem mem_span_pow_of_norm_le (a : c.O) (k : ℕ) (h : ‖(a : DworkFamily.St.Ql B.p)‖ ≤ ‖((B.p : ℕ) : DworkFamily.St.Ql B.p)‖ ^ k) :
    a ∈ Ideal.span {((B.p : c.O)) ^ k} := by
  rw [Ideal.mem_span_singleton']
  have hp0 : ((B.p : ℕ) : DworkFamily.St.Ql B.p) ≠ 0 := by exact_mod_cast B.fp.out.ne_zero
  have hpk : ((B.p : ℕ) : DworkFamily.St.Ql B.p) ^ k ≠ 0 := pow_ne_zero _ hp0
  have hE : (a : DworkFamily.St.Ql B.p) / ((B.p : ℕ) : DworkFamily.St.Ql B.p) ^ k ∈ c.Ep :=
    div_mem a.2.1 (pow_mem (by simp) _)
  have hv : Valued.v ((a : DworkFamily.St.Ql B.p) / ((B.p : ℕ) : DworkFamily.St.Ql B.p) ^ k) ≤ 1 := by
    change ‖(a : DworkFamily.St.Ql B.p) / ((B.p : ℕ) : DworkFamily.St.Ql B.p) ^ k‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, norm_pow, NNReal.coe_one]
    exact div_le_one_of_le₀ h (by positivity)
  refine ⟨⟨_, hE, hv⟩, Subtype.ext ?_⟩
  push_cast
  exact div_mul_cancel₀ _ hpk

theorem isOpen_Γ : IsOpen (DworkFamily.St.Gal (G.D.kF ⊔ G.A.M) : Set GQ) := by
  have := G.A.finiteDimensional_Mt
  refine Subgroup.isOpen_mono (H₁ := DworkFamily.St.Gal G.D.K ⊓ DworkFamily.St.Gal G.A.Mt) (fun g hg => ?_)
    ((FrobeniusInertiaGalois₂.isOpen_Gal _).inter (FrobeniusInertiaGalois₂.isOpen_Gal _))
  obtain ⟨hK, hMt⟩ := hg
  have hMt' := (G.A.hMt g).1 hMt
  exact R.Construct.mem_sup.2 ⟨R.Construct.mem_sup.2 ⟨FrobeniusInertiaGalois₂.Gal_anti G.D.hEK hK, FrobeniusInertiaGalois₂.Gal_anti G.D.hFK hK⟩,
    (G.A.hM g).2 ⟨hMt'.1, hMt'.2.1⟩⟩

open Classical in
def entry {R : Type} [CommRing R] (q : G.A.AxisIwasawaAlgebra c →+* R) (g : GQ) : R :=
  if g ∈ DworkFamily.St.Gal (G.D.kF ⊔ G.A.M) then q (algebraMap c.O _ (G.A.psiIntegral c g)) * q (Iwasawa.of c.O (G.A.xi g)) else 0

theorem entry_loc (U : OpenSubgroup G.A.Wax) (k : ℕ) (g₀ : GQ) :
    ∀ᶠ g in nhds g₀, entry (G := G) ((Ideal.Quotient.mk (Ideal.span {((B.p : Iwasawa.Level c.O U)) ^ k})).comp
      (Iwasawa.proj U).toRingHom) g = entry (G := G) ((Ideal.Quotient.mk (Ideal.span {((B.p : Iwasawa.Level c.O U)) ^ k})).comp
      (Iwasawa.proj U).toRingHom) g₀ := by
  classical
  set q := (Ideal.Quotient.mk (Ideal.span {((B.p : Iwasawa.Level c.O U)) ^ k})).comp (Iwasawa.proj U).toRingHom with hq
  by_cases hg0 : g₀ ∈ DworkFamily.St.Gal (G.D.kF ⊔ G.A.M)
  · have nb := isOpen_Γ (G := G) |>.mem_nhds hg0
    have ev1 : ∀ᶠ g in nhds g₀, g ∈ DworkFamily.St.Gal (G.D.kF ⊔ G.A.M) := nb
    have cψ : ContinuousAt (fun g : GQ => ((G.A.ψ g : Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql B.p))) 0 0) g₀ :=
      (continuous_id.matrix_elem 0 0).continuousAt.comp (G.A.rep.2.continuousAt nb)
    have hk : (0 : ℝ) < ‖((B.p : ℕ) : DworkFamily.St.Ql B.p)‖ ^ k :=
      pow_pos (norm_pos_iff.2 (by exact_mod_cast B.fp.out.ne_zero)) k
    have ev2 := cψ.eventually (Metric.closedBall_mem_nhds _ hk)
    have cxi : ContinuousAt G.A.xi g₀ :=
      continuous_ofAdd.continuousAt.comp (G.A.isW.cont.continuousAt nb)
    have ev3 : ∀ᶠ g in nhds g₀, (G.A.xi g₀)⁻¹ * G.A.xi g ∈ U := by
      have : ContinuousAt (fun g => (G.A.xi g₀)⁻¹ * G.A.xi g) g₀ := continuousAt_const.mul cxi
      exact this.eventually (U.isOpen.mem_nhds (by simp))
    filter_upwards [ev1, ev2, ev3] with g h1 h2 h3
    simp only [entry, if_pos h1, if_pos hg0]
    congr 1
    · rw [hq, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, ← map_sub, ← map_sub]
      have vi := G.seed.2.2.1
      have e1 : ((G.A.psiIntegral c g : c.O) : DworkFamily.St.Ql B.p) = (G.A.ψ g : Matrix (Fin 1) (Fin 1) _) 0 0 := by
        unfold ArtinGalois.Fam.F0.psiIntegral; rw [dif_pos (vi _ h1)]
      have e0 : ((G.A.psiIntegral c g₀ : c.O) : DworkFamily.St.Ql B.p) = (G.A.ψ g₀ : Matrix (Fin 1) (Fin 1) _) 0 0 := by
        unfold ArtinGalois.Fam.F0.psiIntegral; rw [dif_pos (vi _ hg0)]
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (mem_span_pow_of_norm_le (G.A.psiIntegral c g - G.A.psiIntegral c g₀) k (by
        show ‖((G.A.psiIntegral c g : DworkFamily.St.Ql B.p) - (G.A.psiIntegral c g₀ : DworkFamily.St.Ql B.p))‖ ≤ _
        rw [e1, e0, ← dist_eq_norm]; exact h2))
      rw [← hb, map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [hq, RingHom.comp_apply, RingHom.comp_apply]
      congr 1
      change Iwasawa.proj U (Iwasawa.of c.O _) = Iwasawa.proj U (Iwasawa.of c.O _)
      rw [Iwasawa.proj_of, Iwasawa.proj_of]
      congr 1
      exact (QuotientGroup.eq.2 h3).symm
  · have hc : IsClosed (DworkFamily.St.Gal (G.D.kF ⊔ G.A.M) : Set GQ) := Subgroup.isClosed_of_isOpen _ isOpen_Γ
    filter_upwards [hc.isOpen_compl.mem_nhds hg0] with g hg
    have hg' : g ∉ DworkFamily.St.Gal (G.D.kF ⊔ G.A.M) := hg
    simp only [entry, if_neg hg', if_neg hg0]

theorem induced_charpolyRev_coeff_limit (s : ℕ → GQ) (i : ℕ) :
    ArtinGalois.Fam.IsIwasawaUltralimit B.p (fun n => (G.A.InducedAxisMatrix c (s n)).charpolyRev.coeff i) ((G.A.InducedAxisMatrix c (ulim s)).charpolyRev.coeff i) := by
  classical
  intro U k
  set q := (Ideal.Quotient.mk (Ideal.span {((B.p : Iwasawa.Level c.O U)) ^ k})).comp (Iwasawa.proj U).toRingHom with hq
  have hm : ∀ g, (G.A.InducedAxisMatrix c g).map q = Matrix.of fun x y => entry (G := G) q ((G.A.t x)⁻¹ * g * G.A.t y) := fun g => by
    ext x y
    simp only [Matrix.map_apply, Matrix.of_apply, ArtinGalois.Fam.F0.InducedAxisMatrix, entry]
    split_ifs <;> simp
  have loc : ∀ᶠ g in nhds (ulim s), (G.A.InducedAxisMatrix c g).map q = (G.A.InducedAxisMatrix c (ulim s)).map q := by
    have h := fun x y => ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.eventually
      (entry_loc (G := G) U k ((G.A.t x)⁻¹ * ulim s * G.A.t y))
    filter_upwards [Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y => h x y] with g hg
    rw [hm, hm]
    ext x y
    exact hg x y
  filter_upwards [(tendsto_ultralimit s).eventually loc] with n hn
  rw [map_sub, ← Ideal.Quotient.eq]
  change q _ = q _
  rw [← coeff_map, ← coeff_map, ← Amitsur.charpolyRev_map, ← Amitsur.charpolyRev_map, hn]

theorem off_of (M : G.Model Bz) {v : ℕ → QPlace} (hv : Place.ofSeq B.p v ∉ M.S.pR) :
    ArtinGalois.Fam.Off G.D (fun n => LayerFamilies.pl G.D.K (v n)) := by
  have hp : ∀ᶠ n in (NatHyperfilter : Filter ℕ), (v n).char ≠ B.p := by
    refine Ultrafilter.eventually_not.2 fun h => hv (.inl ?_)
    show (Place.ofSeq B.p v).char = _
    rw [← one_smul (𝔾 B.p) (Place.ofSeq B.p v), Place.Aux.char_eq]
    exact Filter.Germ.coe_eq.2 h
  have hR : ∀ᶠ n in (NatHyperfilter : Filter ℕ), ∀ i, ¬ ArtinGalois.Fam.Lies (v n).ideal (G.D.q i n) := by
    have h2 : ¬ Place.ofSeq B.p v ∈ M.S.R := fun h => hv (.inr h)
    rw [M.fits.R] at h2
    push Not at h2
    exact Filter.eventually_all.2 h2
  filter_upwards [hp, hR] with n hn hn'
  rintro ⟨u, hu, P, hP, h1, h2⟩
  rcases hu with hu | hu
  · have pu : (B.p : 𝓞 G.D.F) ∈ u.asIdeal := (G.seed.2.1 u).1 hu
    rw [← h2, ArtinGaloisProofs.LevelGaloisStability.natCast_mem_under_iff₃] at pu
    have pK : (B.p : 𝓞 G.D.K) ∈ (LayerFamilies.pl G.D.K (v n)).asIdeal := by
      rw [← h1, ArtinGaloisProofs.LevelGaloisStability.natCast_mem_under_iff₃]; exact pu
    exact hn (QPlace.char_eq_of_mem B.fp.out (LayerFamilies.natCast_mem_place_iff.1 pK))
  · unfold ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂ at hu
    split_ifs at hu with h0
    · exact hu
    · obtain ⟨i, rfl⟩ := hu
      refine hn' i ⟨inferInstance, ?_⟩
      obtain ⟨h, hh, e⟩ := ArtinGaloisProofs.ArtinFiniteLevels.trans (F := G.D.K) (v n).ideal P inferInstance hP.isPrime
        (h1.symm ▸ rfl)
      rw [← h2, e, ArtinGaloisProofs.f2_22.under_smul (FrobeniusInertiaGalois₂.Gal_anti G.D.hFK hh)]

theorem core (M : G.Model Bz) (v : ℕ → QPlace) (hv : Place.ofSeq B.p v ∉ M.S.pR) :
    ∃ φ : M.S.GK, (Place.ofSeq B.p v).IsFrob M.S.K φ ∧
      (G.fam.FamilyHeckePolynomial fun n => LayerFamilies.pl G.D.K (v n)).map G.axis.α = (G.A.InducedAxisMatrix c (toAbsoluteGalois B.p φ)).charpolyRev := by
  classical
  obtain ⟨φs, hev, hfr⟩ := (LayerFamilies.fieldSeq (K := M.S.K) (k := G.D.K) M.fits.K).exists_frob v
  refine ⟨⟨ofSeq B.p φs, hfr.1⟩, hfr, ?_⟩
  have fr := G.axis.αH _ (off_of M hv)
  have ex : ∀ n, ∃ P f, ArtinGalois.Fam.Lies P (LayerFamilies.pl G.D.K (v n)) ∧ DworkFamily.St.IsFrob G.D.K P f ∧
      (Z.IsFrob (C.Zeta.grp G.D.K) (v n) (φs n) → f = (φs n)⁻¹) := fun n => by
    by_cases h : Z.IsFrob (C.Zeta.grp G.D.K) (v n) (φs n)
    · exact ⟨(v n).ideal, (φs n)⁻¹, ⟨inferInstance, rfl⟩, Z.PadicHeckeCharacter.isFrob_iff.1 h, fun _ => rfl⟩
    · obtain ⟨P, f, h1, h2⟩ := ArtinGaloisProofs.CharFieldExtFamilyAxis.exists_frob (LayerFamilies.pl G.D.K (v n))
      exact ⟨P, f, h1, h2, fun k => (h k).elim⟩
  choose P f hL hF he using ex
  ext i
  refine iwLim_unique' (fr P f (fun n => ⟨hL n, hF n⟩) i) ?_
  rw [show toAbsoluteGalois B.p (ofSeq B.p φs) = ulim φs from toAbsGaloisRat_ofSeq φs]
  refine ArtinGaloisProofs.F8R_S.iwLim_congr (induced_charpolyRev_coeff_limit φs i) fun U => hev.mono fun n hn => ?_
  rw [he n hn, inv_inv]

end ArtinGaloisProofs.HeckeAxisLocal
