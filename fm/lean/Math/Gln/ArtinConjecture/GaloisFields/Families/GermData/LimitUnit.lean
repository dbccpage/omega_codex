import Gln.ArtinConjecture.GaloisFields.Families.GermData.MarkedPlace
import Gln.ArtinConjecture.GaloisFields.Families.GermData.HenselRoot
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground)
noncomputable section
namespace ArtinGaloisProofs.GermDataExistence
open ArtinGalois.JG ArtinSoluble

variable (U : At) (q : U.Δ.d11.gs) {i : Fin U.Gr.D.r}

theorem sup_mem {a b : DworkFamily.St.Fld} {x : ArtinSoluble.Qb} (h : x ∈ b) : x ∈ a ⊔ b :=
  (le_sup_right : b ≤ a ⊔ b) h

theorem cyc_mem {p : ℕ} {x : ArtinSoluble.Qb} (h : x ^ p = 1) : x ∈ DworkFamily.St.cyc p :=
  IntermediateField.subset_adjoin ℚ _ h

theorem zeta_mem : Qb.zeta (U.B.p ^ 1) ∈ U.Gr.D.K := by
  obtain ⟨-, hK, -⟩ := U.Gr.datumOf
  have h1 : Qb.zeta (U.B.p ^ 1) ^ (U.B.p ^ 1) = 1 := (Qb.zeta_prim (U.B.p ^ 1)).pow_eq_one
  generalize Qb.zeta (U.B.p ^ 1) = x at h1 ⊢
  rw [pow_one] at h1
  have h := cyc_mem (p := U.B.p) (x := x) h1
  rw [hK]
  unfold ArtinGalois.Data.Kf
  exact sup_mem h

theorem l_unit (j : Fin U.Gr.D.r) (w : ℕ → RamanujanSelberg.Pl U.Gr.D.K) (τ : ∀ n, (LocalCorrespondence.lf (w n)).W) (v : ℕ → QPlace)
    (t0 : ℕ → GQ) (ar : LocalCorrespondence.ArtinMapFamily) (hA : LocalCorrespondence.IsArt ar) (l : ℤ_[U.B.p]) (t : ∀ n, (𝓞 U.Gr.D.F ⧸ (U.Gr.D.q j n).asIdeal)ˣ)
    (hov : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.PlaceLiesAbove (w n) (U.Gr.D.q j n)) (hdeg : ∀ᶠ n in NatHyperfilter, LocalCorrespondence.LF.deg (τ n) = 0)
    (hImg : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (v n).ideal (w n) ∧ ∃ ι : ArtinSoluble.Qb →+* (LocalCorrespondence.lf (w n)).Kb,
      RegularReciprocity.St.Over (w n) ι ∧ RegularReciprocity.St.IsWeilGroupImage ι (τ n) (t0 n))
    (hne : ∀ᶠ n in NatHyperfilter, PadicInt.toZModPow 1 (Qb.kummer U.B.p (v n).char (t0 n)) ≠ 0)
    (hp : ∀ᶠ n in NatHyperfilter, (v n).char ≠ U.B.p)
    (ht : ∀ᶠ n in NatHyperfilter, ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (U.Gr.D.q j n)) (LocalCorrespondence.lf (w n)), e.Over →
      ∃ y : 𝓞 U.Gr.D.F, (t n : 𝓞 U.Gr.D.F ⧸ (U.Gr.D.q j n).asIdeal) = Ideal.Quotient.mk _ y ∧
        Valued.v (e.nm (ar (LocalCorrespondence.lf (w n)) (τ n)) - algebraMap U.Gr.D.F ((U.Gr.D.q j n).adicCompletion U.Gr.D.F) (y : U.Gr.D.F)) < 1)
    (hl : ∀ k : ℕ, ∀ᶠ n in NatHyperfilter, ((U.Gr.D.lg j n (t n)).toAdd.val : ZMod (U.B.p ^ k)) = PadicInt.toZModPow k l) :
    IsUnit l := by
  by_contra hu
  have h0 : PadicInt.toZModPow 1 l = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]
    exact hu
  have h1 : ∀ᶠ n in NatHyperfilter, n ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite |> Filter.hyperfilter_le_cofinite
  obtain ⟨n, hov, hdeg, ⟨hlies, ι, hι, himg⟩, hne, hp, ht, hl, hn⟩ :=
    (hov.and (hdeg.and (hImg.and (hne.and (hp.and (ht.and ((hl 1).and h1))))))).exists
  rw [h0] at hl
  have : Finite (𝓞 U.Gr.D.F ⧸ (U.Gr.D.q j n).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (U.Gr.D.q j n).ne_bot
  have := (U.Gr.D.q j n).isMaximal
  let _ := Ideal.Quotient.field (U.Gr.D.q j n).asIdeal
  obtain ⟨s, hs⟩ := ne_zero_of_surj hn (U.Gr.D.lg j n) (U.Gr.D.hlg j n) (t n) (by rw [map_natCast]; exact hl)
  obtain ⟨e, he, hsurj, hnm, hnorm⟩ := ArtinGaloisProofs.F8_blocks.ext_data RegularReciprocity.LocalGlobal₂.locSan.1 hov
  obtain ⟨y, hy, hv⟩ := ht e he
  obtain ⟨a, ha⟩ := hsurj (ar (LocalCorrespondence.lf (w n)) (τ n) : (LocalCorrespondence.lf (w n)).K)
  rw [← ha, hnm] at hv
  obtain ⟨y', hy'⟩ := Ideal.Quotient.mk_surjective (s : 𝓞 U.Gr.D.F ⧸ (U.Gr.D.q j n).asIdeal)
  have hmem : y - y' ^ U.B.p ∈ (U.Gr.D.q j n).asIdeal := by
    rw [← Ideal.Quotient.eq, map_pow, hy', ← hy, hs, Units.val_pow_eq_pow_val]
  have hv2 : Valued.v (algebraMap U.Gr.D.F ((U.Gr.D.q j n).adicCompletion U.Gr.D.F) (algebraMap (𝓞 U.Gr.D.F) U.Gr.D.F (y - y' ^ U.B.p))) < 1 := by
    erw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact ((U.Gr.D.q j n).valuation_lt_one_iff_mem _).2 hmem
  have hv3 : ‖a - algebraMap U.Gr.D.F (LocalCorrespondence.lf (U.Gr.D.q j n)).K (y' : U.Gr.D.F) ^ U.B.p‖ < 1 := by
    refine ArtinGaloisProofs.F8_blocks.valued_lt_one_iff_norm_lt_one.1 ?_
    have := Valuation.map_add_lt _ hv hv2
    simp only [map_sub, map_pow] at this
    erw [sub_add_sub_cancel] at this
    exact this
  rw [← hnorm, map_sub, map_pow, ha] at hv3
  have hu1 : ‖(ar (LocalCorrespondence.lf (w n)) (τ n) : (LocalCorrespondence.lf (w n)).K)‖ = 1 :=
    ArtinGaloisProofs.F8_blocks.v_one.1 (ArtinGaloisProofs.F8_blocks.v_deg0 hA _ hdeg)
  have hpn : ‖(U.B.p : (LocalCorrespondence.lf (w n)).K)‖ = 1 := by
    refine ArtinGaloisProofs.F8_blocks.v_one.1 ?_
    rw [← map_natCast (algebraMap U.Gr.D.K (LocalCorrespondence.lf (w n)).K)]
    show Valued.v (algebraMap U.Gr.D.K ((w n).adicCompletion U.Gr.D.K) ((U.B.p : 𝓞 U.Gr.D.K) : U.Gr.D.K)) = 1
    erw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    refine ((w n).valuation_eq_one_iff_notMem).2 ?_
    intro hm
    rw [← hlies.2, Ideal.mem_comap, map_natCast] at hm
    exact hp (QPlace.char_eq_of_mem Fact.out hm)
  obtain ⟨b, hb⟩ := exists_root hpn hu1 hv3
  have l0 : (v n).char ≠ 0 := (v n).char_prime.ne_zero
  let z := Qb.root U.B.p ((v n).char : ArtinSoluble.Qb) 1
  have hz : ι z ^ U.B.p = algebraMap (LocalCorrespondence.lf (w n)).K (LocalCorrespondence.lf (w n)).Kb ((v n).char : (LocalCorrespondence.lf (w n)).K) := by
    rw [← map_pow, map_natCast]
    have := Qb.root_pow (p := U.B.p) ((v n).char : ArtinSoluble.Qb) 1
    rw [pow_one] at this
    rw [this, map_natCast]
  have hzK : Qb.zeta (U.B.p ^ 1) ∈ U.Gr.D.K := zeta_mem U
  have hζ : IsPrimitiveRoot (algebraMap U.Gr.D.K (LocalCorrespondence.lf (w n)).K ⟨_, hzK⟩) U.B.p := by
    have := Qb.zeta_prim (U.B.p ^ 1)
    rw [pow_one] at this
    exact (IsPrimitiveRoot.coe_submonoidClass_iff (M := ArtinSoluble.Qb) (N := U.Gr.D.K) (ζ := ⟨_, hzK⟩)).1 (by simpa using this)
      |>.map_of_injective (algebraMap U.Gr.D.K (LocalCorrespondence.lf (w n)).K).injective
  have hfix := fix_root hA (τ n) (Fact.out : U.B.p.Prime) hζ hz hb
  rw [← himg z] at hfix
  have := ι.injective hfix
  apply hne
  rw [(Qb.toZModPow_kummer l0 (k := 0)).2 (by simpa [z] using this), Nat.cast_zero]

end ArtinGaloisProofs.GermDataExistence
