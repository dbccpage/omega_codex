import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.PatchedForm
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.InducedApproximants
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
namespace ArtinSoluble.X.ZV
open Filter NumberField
open ArtinGalois.Fam (Datum Lies SatAt)
open Main.LayerFamilies (pl)

theorem Appr.off {J} {D : Datum J} {v : ℕ → QPlace} {w : ℕ → RamanujanSelberg.Pl D.K} (h : Place.ofSeq J.p v ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D) (l : ∀ n, Lies (v n).ideal (w n)) : ArtinGalois.Fam.Off D w := by
  classical
  have lies (n) (s : RamanujanSelberg.Pl D.F) : ArtinGalois.Fam.PlaceLiesAbove (w n) s → Lies (v n).ideal s := fun ⟨P, _, a, b⟩ => ⟨(l n).1, Eq.trans (b := P.under (𝓞 D.F)) (Ideal.ext fun x =>
    SetLike.ext_iff.1 ((l n).2.trans a.symm) (RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom x)) b⟩
  have a : ∀ᶠ n in NatHyperfilter, ∀ s ∈ D.S0, ¬ Lies (v n).ideal s := D.S0.eventually_all.2 fun s m => Ultrafilter.eventually_not.2 fun e => by
    obtain ⟨k, hk⟩ := e.exists
    refine h ⟨1, fun n => if Lies (v n).ideal s then v n else v k, one_mem _, ?_, .inl ⟨s, m, fun n => by dsimp only; split_ifs <;> assumption⟩⟩
    rw [one_smul]; exact Place.ofSeq_congr (e.mono fun n h => (if_pos h).symm)
  have b : ∀ᶠ n in NatHyperfilter, ∀ i, ¬ Lies (v n).ideal (D.q i n) := eventually_all.2 fun i => Ultrafilter.eventually_not.2 fun e =>
    h ⟨1, v, one_mem _, (one_smul ..).symm, .inr ⟨i, e⟩⟩
  filter_upwards [a, b] with n a b
  rintro ⟨s, m | m, o⟩
  · exact a s m (lies n s o)
  obtain ⟨-, i, rfl⟩ := (Set.mem_ite_empty_left ..).1 m
  exact b i (lies n _ o)

theorem Appr.unr (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) {k : DworkFamily.St.Fld} [NumberField k] {n} {φ : RamanujanSelberg.G k n → ℂ} {π : Z.Form} (h : π.IsUnitaryFormOf φ) {v a} (s : SatAt (pl k v) φ a) : π.Unr v := by
  refine (π.exists_isPar (π.pl v)).imp fun V hV => ⟨hV, ?_⟩
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := hV
  exact ((((smo k n φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a ⟨σ, ⟨sp, loc⟩, iso⟩).1 s).1

theorem approximants_are_forms [ArtinGalois.Fam.CanP] (up : ArtinGalois.Fam.Up) (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (api : ArtinGalois.Fam.FamilyThroughAnchorTheorems) (arch : Main.LayerFamilies.Arch) : ArtinGalois.ZV.ApproximantEulerConvergence := by
  intro J D c A 𝔊 φ 𝓕 ax b Sl B _ _ _ _ fits χ x Fs ap
  clear Sl ax
  obtain ⟨f, hf, -⟩ := ap.2.1
  refine ⟨hf.mono fun n h => L.PatchedFamilies.PatchedComplexes.exists_is arch h.1, fun π X ext is v w out l => ?_⟩
  obtain ⟨H, Cx, rfl, h, -⟩ := up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨a, sat, lim⟩ := ((api J D c H Cx 𝓕.can h).2 φ 𝓕).2.2.2.2.2.2.2.2.2.2.2.2.1 χ x Fs w ap (Appr.off out l)
  have e (n) : w n = pl D.K (v n) := IsDedekindDomain.HeightOneSpectrum.ext (l n).2.symm
  simp only [e] at sat
  refine ⟨(is.and sat).mono fun n h => Appr.unr smo h.1 h.2, fun i => ?_⟩
  rw [ext.1, ← Polynomial.coeff_map]
  refine Ultra.hasLim_const_iff.2 ((((continuous_algebraMap (PadicAlgCl J.p) ℂ_[J.p]).tendsto _).comp (lim i)).congr' ?_)
  filter_upwards [is, sat] with n is sat
  have k (z) : B.ι z = algebraMap (PadicAlgCl J.p) ℂ_[J.p] (J.iC.symm z) := (congrArg B.ι (J.iC.apply_symm_apply z).symm).trans (fits.ι _)
  rw [Z.Form.H, (D9.InducedApproximants.euler_satAt smo is).2.2 _ _ sat, Function.comp_apply, ← Polynomial.coeff_map]
  simp [ArtinGalois.Fam.hp, Z.ofRoots, Polynomial.map_multiset_prod, k]

end ArtinSoluble.X.ZV
