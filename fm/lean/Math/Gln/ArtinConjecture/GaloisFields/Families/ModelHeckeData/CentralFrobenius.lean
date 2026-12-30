import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.CentralContinuity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.FrobeniusHeckeCoefficient
open ArtinSoluble ArtinSoluble.Main Filter Topology
open DworkFamily.St (Gal AbsGaloisRat)

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}

theorem fieldSeq (M : G.Model Bz) : Z.IsFieldSeq (M.S.K : Subgroup (𝔾 B.p)) (fun _ => Gal G.D.K) := by
  intro s
  have ho : IsOpen (Gal G.D.K : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen _
  have hc : IsClosed (Gal G.D.K : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ ho
  refine (M.fits.K _).trans ?_
  rw [toAbsGaloisRat_ofSeq]
  exact ⟨fun h => (tendsto_ultralimit s).eventually (ho.mem_nhds h), fun h => hc.mem_of_tendsto (tendsto_ultralimit s) h⟩

theorem isFrob_inv_of_isFrob₂ {v : QPlace} {ψ : AbsGaloisRat} (h : Z.IsFrob (Gal G.D.K) v ψ) : DworkFamily.St.IsFrob G.D.K v.ideal ψ⁻¹ := by
  obtain ⟨hm, φ0, hφ0, hi⟩ := h
  refine ⟨inv_mem hm, fun x => ?_⟩
  rw [LayerFamilies.qN_eq_absNorm_pl, LayerFamilies.absNorm_place]
  have h1 := LayerFamilies.frob_pow (g := φ0⁻¹) (q := v.char) hφ0 (Z.resDeg (Gal G.D.K) v) x
  set i := (φ0 ^ Z.resDeg (Gal G.D.K) v)⁻¹ * ψ
  have hψ : ψ⁻¹ = i⁻¹ * φ0⁻¹ ^ Z.resDeg (Gal G.D.K) v := by simp [i, inv_pow]
  have h2 := AddSubgroup.mem_inertia.1 (inv_mem hi) (φ0⁻¹ ^ Z.resDeg (Gal G.D.K) v • x)
  rw [hψ, mul_smul]
  have := add_mem h2 h1
  rw [sub_add_sub_cancel] at this
  exact this

theorem char_p_of_lies (hS : G.D.S0p) {v : QPlace} {s : RamanujanSelberg.Pl G.D.F} (hs : s ∈ G.D.S0)
    (h : ArtinGalois.Fam.Lies v.ideal s) : v.char = B.p := by
  have h1 := (hS s).1 hs
  rw [← h.2, Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
  exact QPlace.char_eq_of_mem Fact.out h1

theorem place_not_mem_familySet (M : G.Model Bz) {v : ℕ → QPlace} (hv : Place.ofSeq B.p v ∉ M.S.pR) :
    Place.ofSeq B.p v ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR G.D := by
  rintro ⟨g, u, hg, he, hcond⟩
  rcases hcond with ⟨s, hs, hl⟩ | ⟨i, hl⟩
  · apply hv; left
    show (Place.ofSeq B.p v).char = Germ.const B.p
    rw [he, Place.Aux.char_eq]
    exact Germ.coe_eq.2 (.of_forall fun n => char_p_of_lies G.seed.2.1 hs (hl n))
  · apply hv; right
    rw [he]
    exact M.S.R_primeSet.stable g (M.S.K_le_F ((mem_K_iff_mem_GK M g).2 hg)) _ ((M.fits.R u).2 ⟨i, hl⟩)

theorem off (M : G.Model Bz) {v : ℕ → QPlace} (hv : Place.ofSeq B.p v ∉ M.S.pR) :
    ArtinGalois.Fam.Off G.D (fun n => LayerFamilies.pl G.D.K (v n)) := by
  unfold ArtinGalois.Fam.Off
  rw [Ultrafilter.eventually_not]
  intro hin
  have h' : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, LayerFamilies.pl G.D.F (v n) ∈ (G.D.S0 : Set (RamanujanSelberg.Pl G.D.F)) ∨
      LayerFamilies.pl G.D.F (v n) ∈ G.D.AuxiliaryPlaceSet₂ n := hin.mono fun n ⟨u, hu, hov⟩ => by
    rw [(LayerFamilies.place_lies_over_iff G.D.hFK).1 hov] at hu; exact hu
  rcases Ultrafilter.eventually_or.1 h' with h0 | h1
  · apply hv; left
    show (Place.ofSeq B.p v).char = Germ.const B.p
    rw [Place.char_ofSeq]
    exact Germ.coe_eq.2 (h0.mono fun n hn => char_p_of_lies G.seed.2.1 hn ⟨inferInstance, rfl⟩)
  · apply hv; right
    refine (M.fits.R v).2 ?_
    by_contra hne
    have hall : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∀ i, ¬ ArtinGalois.Fam.Lies (v n).ideal (G.D.q i n) :=
      Filter.eventually_all.2 fun i => Ultrafilter.eventually_not.2 (fun h => hne ⟨i, h⟩)
    have hn0 : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, n ≠ 0 :=
      (Filter.eventually_cofinite_ne 0).filter_mono Filter.hyperfilter_le_cofinite
    obtain ⟨n, hn, hnot, h0⟩ := (h1.and (hall.and hn0)).exists
    simp only [ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂, h0, if_false, Set.mem_range] at hn
    obtain ⟨i, hi⟩ := hn
    exact hnot i ⟨inferInstance, by rw [hi]; rfl⟩

theorem frob_seq (hF : FamilyTheorems) (M : G.Model Bz) {ζ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D →* G.fam.TTˣ} (hζ : G.fam.IsCen ζ)
    {v : ℕ → QPlace} (hv : Place.ofSeq B.p v ∉ M.S.pR) {φ : 𝔾 B.p} (hφK : φ ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D)
    (hφ : (Place.ofSeq B.p v).IsFrob M.S.K φ) :
    (ζ ⟨φ, hφK⟩ : G.fam.TT) = (-1) ^ B.p * ((M.Y.H (Place.ofSeq B.p v)).map M.e.toRingHom).coeff B.p := by
  obtain ⟨ψ, hψ1, hψ2⟩ := Z.IsFieldSeq.exists_frob (fieldSeq M) v
  have hψK : ofSeq B.p ψ ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := (mem_K_iff_mem_GK M _).1 hψ2.mem
  have hI := Subgroup.mem_inf.1 (hφ.isFrob_iff.1 hψ2)
  have hram : φ⁻¹ * ofSeq B.p ψ ∈ ramKer (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D) (ArtinGalois.Fam.FamilyThroughAnchor.SR G.D) := by
    apply Subgroup.le_topologicalClosure
    apply Subgroup.subset_closure
    exact ⟨Place.ofSeq B.p v, place_not_mem_familySet M hv, 1, one_mem _, _,
      Subgroup.mem_inf.2 ⟨hI.1, (mem_K_iff_mem_GK M _).1 hI.2⟩, by simp⟩
  have h1 := hζ.2.1 ⟨_, mul_mem (inv_mem hφK) hψK⟩ hram
  have heq : ζ ⟨φ, hφK⟩ = ζ ⟨ofSeq B.p ψ, hψK⟩ := by
    have e : (⟨_, mul_mem (inv_mem hφK) hψK⟩ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D) = (⟨φ, hφK⟩)⁻¹ * ⟨ofSeq B.p ψ, hψK⟩ := rfl
    rw [e, map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  classical
  let f : ℕ → AbsGaloisRat := fun n => if Z.IsFrob (Gal G.D.K) (v n) (ψ n) then (ψ n)⁻¹ else
    (FrobeniusInertiaGalois₂.exists_frob G.D.K (v n).ideal).choose
  have hf : ∀ n, DworkFamily.St.IsFrob G.D.K (v n).ideal (f n) := fun n => by
    by_cases h : Z.IsFrob (Gal G.D.K) (v n) (ψ n)
    · simp only [f, if_pos h]; exact isFrob_inv_of_isFrob₂ h
    · simp only [f, if_neg h]; exact (FrobeniusInertiaGalois₂.exists_frob G.D.K (v n).ideal).choose_spec
  have hfs : ofSeq B.p (fun n => (f n)⁻¹) = ofSeq B.p ψ :=
    ofSeq_congr (hψ1.mono fun n h => by simp [f, h])
  have hb := ((hF.f8_2b B G.D c G.𝔊 G.φ0 G.fam).2 ζ hζ).1 (fun n => LayerFamilies.pl G.D.K (v n))
    (fun n => (v n).ideal) f ⟨ofSeq B.p ψ, hψK⟩ (off M hv) (fun n => ⟨⟨inferInstance, rfl⟩, hf n⟩) hfs.symm
  rw [heq, hb, M.H v (fun n => LayerFamilies.pl G.D.K (v n)) hv (fun n => ⟨inferInstance, rfl⟩)]

theorem frob (hF : FamilyTheorems) (M : G.Model Bz) {ζ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D →* G.fam.TTˣ} (hζ : G.fam.IsCen ζ)
    (w : Place B.p) (hw : w ∉ M.S.pR) (φ : M.S.GK) (hφ : w.IsFrob M.S.K φ) :
    (ζ (ι M φ) : G.fam.TT) = (-1) ^ B.p * ((M.Y.H w).map M.e.toRingHom).coeff B.p := by
  obtain ⟨g, v0, rfl⟩ := Place.exists_eq_smul_ofSeq w
  have hO : IsOpen {y : 𝔾 B.p | g * y⁻¹ ∈ (M.S.K : Subgroup (𝔾 B.p))} :=
    M.S.K.isOpen.preimage (continuous_const.mul continuous_inv)
  obtain ⟨t, ht⟩ := (denseRange_ofSeq B.p).exists_mem_open hO ⟨g, by simp [one_mem]⟩
  set k := g * (ofSeq B.p t)⁻¹ with hk
  have hkK : k ∈ (M.S.K : Subgroup (𝔾 B.p)) := ht
  have hw' : g • Place.ofSeq B.p v0 = k • Place.ofSeq B.p (fun m => t m • v0 m) := by
    rw [← Place.ofSeq_smul, ← mul_smul, hk, inv_mul_cancel_right]
  rw [hw'] at hw hφ ⊢
  set v := fun m => t m • v0 m
  have hv : Place.ofSeq B.p v ∉ M.S.pR := fun h => hw (by
    rcases h with h | h
    · left
      show (k • Place.ofSeq B.p v).char = _
      rw [Place.Aux.char_eq, ← Place.char_ofSeq]; exact h
    · right; exact M.S.R_primeSet.stable k (M.S.K_le_F hkK) _ h)
  have hφ' := hφ.smul (inv_mem hkK)
  rw [inv_smul_smul] at hφ'
  have hmem : k⁻¹ * (φ : 𝔾 B.p) * k⁻¹⁻¹ ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D :=
    (mem_K_iff_mem_GK M _).1 (mul_mem (mul_mem (inv_mem hkK) φ.2) (inv_mem (inv_mem hkK)))
  have e1 := frob_seq hF M hζ hv hmem hφ'
  rw [M.H_smul _ k hkK, ← e1]
  have hkG : k ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := (mem_K_iff_mem_GK M _).1 hkK
  have e2 : (⟨_, hmem⟩ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D) = (⟨k, hkG⟩ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D)⁻¹ * ι M φ *
      ((⟨k, hkG⟩ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D)⁻¹)⁻¹ := rfl
  rw [e2]
  simp only [map_mul, map_inv, inv_inv]
  rw [mul_comm (ζ ⟨k, hkG⟩)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

end ArtinGaloisProofs.FrobeniusHeckeCoefficient
