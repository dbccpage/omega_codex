import Gln.ArtinConjecture.GaloisFields.Families.Patching.FamilyRing
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.Approximants
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.InfinitesimalParameter
namespace ArtinSoluble.X.Fr
open Filter NumberField
open ArtinGalois.Fam (Datum IsForm EvF Arith AbstractLevelHeckeAlgebra)
open Main.LayerFamilies (pl)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {χ χ' : Arith D}

theorem FamF.finite_in {S} (h : Set.Finite S) : {w | D.LiesAbovePlaceSet₂ S w}.Finite :=
  (h.biUnion fun v _ => Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 D.K) v.ne_bot)).subset
    fun _ ⟨_, m, _, _, a, b⟩ => Set.mem_biUnion m (Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 (by rw [← a, ← b]; exact fun _ => id)))

theorem FamF.conj (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (lw : ArtinGalois.ZZ.LocWell) {n φ φ'} {π π' : Z.Form} {f : AbstractLevelHeckeAlgebra D c n →+* _} (is : π.IsUnitaryFormOf φ) (is' : π'.IsUnitaryFormOf φ')
    (h : IsForm n χ φ ∧ EvF n χ φ f) (h' : IsForm n χ φ' ∧ EvF n χ φ' f) : π.IsConj 1 π' := by
  obtain ⟨g, -, e⟩ := D9.InducedApproximants.euler_satAt smo is
  obtain ⟨g', -, e'⟩ := D9.InducedApproximants.euler_satAt smo is'
  refine ⟨fun _ => by rw [g, g', one_mul, inv_one, mul_one], ?_⟩
  have r : (D.AuxiliaryPlaceSet₂ n).Finite := by unfold Datum.AuxiliaryPlaceSet₂; split_ifs; exacts [Set.finite_empty, Set.finite_range _]
  filter_upwards [(Main.LayerFamilies.tendsto_place_cofinite (k := D.K)).eventually (finite_in (D.S0.finite_toSet.union r)).eventually_cofinite_notMem] with v off
  have deg {π : Z.Form} {φ : RamanujanSelberg.G D.K D.N → ℂ} (is : π.IsUnitaryFormOf φ) : (π.euler (π.pl v)).natDegree ≤ D.N :=
    (lw.2.1 _ _).trans (by obtain ⟨_, _, _, _, _, _, rfl⟩ := is; exact le_rfl)
  rw [one_smul]
  refine (Polynomial.ext_iff_natDegree_le (deg is') (deg is)).2 fun j le => mul_left_cancel₀ (a := (-1) ^ j) (by simp) ?_
  obtain ⟨-, ψ, m, ne, a, s⟩ := h.1.2.2.2.1 _ off
  obtain ⟨-, ψ', m', ne', a', s'⟩ := h'.1.2.2.2.1 _ off
  rw [e v a ⟨ψ, m, ne, s⟩, e' v a' ⟨ψ', m', ne', s'⟩, ← L.PatchedFamilies.PatchedComplexes.coeff_roots, ← L.PatchedFamilies.PatchedComplexes.coeff_roots]
  rcases j.eq_zero_or_pos with rfl | pos
  · simp [Multiset.esymm]
  refine mul_left_cancel₀ (pow_ne_zero _ ?_) (J.iC.symm.injective
    ((h'.2.2 ⟨_, off⟩ j a' pos le ⟨ψ', m', ne', s'⟩).symm.trans (h.2.2 ⟨_, off⟩ j a pos le ⟨ψ, m, ne, s⟩)))
  simpa [RamanujanSelberg.q, Ideal.absNorm_eq_zero_iff] using (pl D.K v).ne_bot

theorem FamF.char_eq (hS : ArtinGalois.Fam.WeightRingProperties) {f : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c →+* _} (h : ArtinGalois.Fam.EvSr χ f) (h' : ArtinGalois.Fam.EvSr χ' f) : χ = χ' :=
  have k g := (h.2.1 g).symm.trans (h'.2.1 g)
  (hS J D c).2.2.2.2.1 _ _ (MonoidHom.ext fun g => Units.ext (by simpa using k (g, 1))) (MonoidHom.ext fun g => Units.ext (by simpa using k (1, g)))

set_option maxHeartbeats 800000 in
theorem PForms_holds : ArtinGalois.FamilyRingLevelEuler.PForms := by
  rintro ⟨up, ins, -, hS, api, -⟩ lw - J B D c 𝔊 φ0 𝓕 _ fits -
  have arch := L.Nodes.arch_of L.Nodes.infPar
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, _, -, pt, -, -, sat, -⟩ := (api J D c H C 𝓕.can h0).2 φ0 𝓕
  have f73 {χ x} (h : 𝓕.Cl χ x) := up.f73 J D c H C h0 χ (x.comp 𝓕.πT) h.2.1
    ⟨_, h.2.2, fun s z l => congrArg (fun a => x (algebraMap 𝓕.A 𝓕.TT a)) (𝓕.compat s z l)⟩ h.1.2.1.1.2.1
  have forms {χ x Fs} (h : 𝓕.Appr χ x Fs) : ∃ π : ℕ → Z.Form, ∀ᶠ m in NatHyperfilter, (π m).IsUnitaryFormOf (Fs m) :=
    (h.2.1.choose_spec.1.mono fun n h => L.PatchedFamilies.PatchedComplexes.exists_is arch h.1).choice
  have : Nonempty (ℕ → Z.Form) := let ⟨_, _, _, h, _⟩ := pt 1 one_ne_zero; (forms h).nonempty
  have ex y : 𝓕.ClW y → ∃ π : ℕ → Z.Form, ∃ χ x Fs, 𝓕.Ext x y ∧ 𝓕.Appr χ x Fs ∧ ∀ᶠ m in NatHyperfilter, (π m).IsUnitaryFormOf (Fs m) := fun ⟨χ, x, h, k⟩ => by
    obtain ⟨Fs, l, i⟩ := (f73 h).2 h.1
    have ap : 𝓕.Appr χ x Fs := ⟨h, l, i.mono fun _ h => h.2.1⟩
    exact (forms ap).imp fun _ is => ⟨χ, x, Fs, k, ap, is⟩
  choose! π hπ using ex
  have key y (hy : 𝓕.ClW y) (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K) (l : ∀ m, (v m).ideal.under _ = (w m).asIdeal) (off : ArtinGalois.Fam.Off D w) :
      (∀ᶠ m in NatHyperfilter, (π y m).Unr (v m)) ∧ ∀ i, Ultra.HasLim (fun m => ((π y m).H B.ι (v m)).coeff i) (y (((𝓕.FamilyHeckePolynomial w).map 𝓕.toW).coeff i)) := by
    obtain ⟨χ, x, Fs, ext, ap, is⟩ := hπ y hy
    obtain ⟨a, sat, lim⟩ := sat χ x Fs w ap off
    have e (n) : w n = pl D.K (v n) := IsDedekindDomain.HeightOneSpectrum.ext (l n).symm
    simp only [e] at sat
    refine ⟨(is.and sat).mono fun n h => ZV.Appr.unr ins.smo h.1 h.2, fun i => ?_⟩
    rw [Polynomial.coeff_map, ext.1, ← Polynomial.coeff_map]
    refine Ultra.hasLim_const_iff.2 ((((continuous_algebraMap (PadicAlgCl J.p) ℂ_[J.p]).tendsto _).comp (lim i)).congr' ?_)
    filter_upwards [is, sat] with n is sat
    have k (z) : B.ι z = algebraMap (PadicAlgCl J.p) ℂ_[J.p] (J.iC.symm z) := (congrArg B.ι (J.iC.apply_symm_apply z).symm).trans (fits.ι _)
    rw [Z.Form.H, (D9.InducedApproximants.euler_satAt ins.smo is).2.2 _ _ sat, Function.comp_apply, ← Polynomial.coeff_map]
    simp [ArtinGalois.Fam.hp, Z.ofRoots, Polynomial.map_multiset_prod, k]
  refine ⟨π, hπ, fun y h v w l o => (key y h v w l o).1, fun y h v w l o => (key y h v w l o).2, ?_⟩
  rintro y χ x φ cl ext ⟨-, f, hf, l⟩
  obtain ⟨χ', x', Fs, ext', ⟨cl', ⟨f', hf', l'⟩, -⟩, is⟩ := hπ y ⟨χ, x, cl, ext⟩
  obtain rfl : x = x' := RingHom.ext fun t => (ArtinGalois.Fam.cstQ J.p).injective ((ext.1 t).symm.trans (ext'.1 t))
  obtain rfl := FamF.char_eq hS cl.2.2 cl'.2.2
  have occ {n φ} {f : AbstractLevelHeckeAlgebra D c n →+* _} (h : IsForm n χ φ ∧ EvF n χ φ f) :=
    And.intro h.2.1 (h0.form n χ φ f _ cl.2.1 h.1 (L.PatchedFamilies.PatchedComplexes.sph h.1) h.2 rfl).2.1
  refine (L.PatchedFamilies.PatchedComplexes.exists_is arch hf.exists.choose_spec.1).imp fun π' is' => ⟨is', ?_⟩
  filter_upwards [(f73 cl).1 cl.1.2.1.1 f f' (hf.mono fun _ => occ) (hf'.mono fun _ => occ) l l', hf, hf', is] with n e h h' is
  rw [← e] at h'
  exact FamF.conj ins.smo lw is' is h h'

set_option maxHeartbeats 800000 in
theorem FamF.of (ring : ArtinGalois.FamilyRingLevelEuler.FamilyHeckeRingLocalNoetherian) (level : ArtinGalois.FamilyRingLevelEuler.PLevel) : ArtinGalois.ZZ.FamFN := by
  intro I lw av J B D c 𝔊 φ 𝓕 K fits hK
  obtain ⟨loc, noe, cpl, cnt, dense, lt, cst, res⟩ := ring I J B D c 𝔊 φ 𝓕 K fits hK
  obtain ⟨S, H, lev, sm, off⟩ := level I J B D c 𝔊 φ 𝓕 K fits hK
  obtain ⟨π, forms, unr, eul, old⟩ := PForms_holds I lw av J B D c 𝔊 φ 𝓕 K fits hK
  have is y (h : 𝓕.ClW y) : ∀ᶠ m in NatHyperfilter, (π y m).G = D.K.fixingSubgroup ∧ (π y m).N = J.p :=
    let ⟨_, _, _, _, _, k⟩ := forms y h; k.mono fun _ ⟨_, _, _, _, _, _, e⟩ => by rw [e]; exact ⟨rfl, rfl⟩
  have o v := off v (fun m => pl D.K (v m)) fun _ => rfl
  refine ⟨⟨fun g m => ?_, loc, noe, cpl, _, cnt, dense, lt, cst, res, J.p, S, lev, π, fun y h s => ?_, fun y h => (is y h).mono fun _ h => h.2,
    fun y h v m => unr y h v (fun m => pl D.K (v m)) (fun _ => rfl) ((o v).1.1 m), H, sm, fun y h v m => ?_⟩, rfl, rfl, forms, old, off⟩
  · exact fits.E.ge (IntermediateField.fixingSubgroup_le D.hEK ((hK g).1 m))
  · exact (Main.LayerFamilies.fieldSeq (B := J) (k := D.K) hK s).trans (eventually_congr ((is y h).mono fun _ h => (SetLike.ext_iff.1 h.1 _).symm))
  · rw [(o v).2 ((o v).1.1 m)]; exact eul y h v (fun m => pl D.K (v m)) (fun _ => rfl) ((o v).1.1 m)

end ArtinSoluble.X.Fr
