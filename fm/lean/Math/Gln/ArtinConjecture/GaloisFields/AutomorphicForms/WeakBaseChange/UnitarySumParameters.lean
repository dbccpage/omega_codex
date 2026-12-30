import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.StrongMultiplicityOneUnitarySums
open DworkFamily.St (Fld)

variable {k : Fld} [NumberField k]

theorem satAt_eq (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) {v : RamanujanSelberg.Pl k} {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v f.φ a) (hb : ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat v ψ b) : b = a := by
  have hcu : ArtinGalois.Fam.IsAlmostSphericalCuspForm f.φ := ⟨f.cusp, hf⟩
  have hSm : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ, ψ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ := fun ψ hψ h0 =>
    (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k f.n f.φ f.pos hcu ψ hψ h0).1
  obtain ⟨π, -, hLk⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin f.n), π.Unitary ∧ RamanujanSelberg.Link f.φ π :=
    RamanujanSelberg.down k (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.mkF f.pos f.φ f.cusp)
  have h1 := (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd f.pos hcu hSm π hLk v b hb).2
  have h2 := (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd f.pos hcu hSm π hLk v a
    ⟨f.φ, Submodule.subset_span ⟨hf, f.cusp, Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, ha⟩).2
  exact h1.symm.trans h2

theorem sumSatake_iff_eq_total (S : RamanujanSelberg.RealIsobaricSum k) (hS : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ) {v : RamanujanSelberg.Pl k}
    (hv : ∀ i, ∃ a, RamanujanSelberg.Sat v (S.f i).φ a) (a : Multiset ℂ) :
    ArtinGalois.Aut.IsobaricHasSatakeParameter S v a ↔ a = ArtinGaloisProofs.RealExponentMultiplicityOne.tot S v := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    unfold ArtinGaloisProofs.RealExponentMultiplicityOne.tot
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨a0, ha0⟩ := hv i
    rw [satAt_eq (S.f i) (hS i) ha0 (hb i), ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha0]
  · rintro rfl
    refine ⟨fun i => ArtinGalois.Pair.sat (S.f i).φ v, fun i => ?_, rfl⟩
    obtain ⟨a0, ha0⟩ := hv i
    beta_reduce
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha0]
    exact ⟨(S.f i).φ, Submodule.subset_span ⟨hS i, (S.f i).cusp, Eventually.of_forall fun _ _ h => h⟩,
      (S.f i).cusp.ne, ha0⟩

theorem main (S S' : RamanujanSelberg.RealIsobaricSum k) (h : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ) (h' : ∀ i, ArtinGalois.Aut.Sph (S'.f i).φ)
    (H : ∀ᶠ v in cofinite, ∀ a, ArtinGalois.Aut.IsobaricHasSatakeParameter S v a ↔ ArtinGalois.Aut.IsobaricHasSatakeParameter S' v a) :
    ∃ e : Fin S.r ≃ Fin S'.r, ∀ i, (S.f i).n = (S'.f (e i)).n ∧ S.x i = S'.x (e i) ∧
      ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v (S.f i).φ a ↔ RamanujanSelberg.Sat v (S'.f (e i)).φ a := by
  have hA : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum S) (ArtinGalois.Pair.isobaricSumDatum S') := by
    filter_upwards [H, eventually_all.2 h, eventually_all.2 h'] with v hv a a'
    have t : ArtinGaloisProofs.RealExponentMultiplicityOne.tot S v = ArtinGaloisProofs.RealExponentMultiplicityOne.tot S' v :=
      (sumSatake_iff_eq_total S' h' a' _).1 ((hv _).1 ((sumSatake_iff_eq_total S h a _).2 rfl))
    intro m _
    rw [← ArtinGaloisProofs.RealExponentMultiplicityOne.ps_tot, ← ArtinGaloisProofs.RealExponentMultiplicityOne.ps_tot, t]
  obtain ⟨e, he⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric S S' h h' hA
  refine ⟨e, fun i => ?_⟩
  obtain ⟨hx, hN⟩ := he i
  have hs : ∀ᶠ v in cofinite, ∃ a b, RamanujanSelberg.Sat v (S.f i).φ a ∧ RamanujanSelberg.Sat v (S'.f (e i)).φ b ∧ a = b := by
    filter_upwards [h i, h' (e i), hN] with v ⟨a, ha⟩ ⟨b, hb⟩ hv
    refine ⟨a, b, ha, hb, ?_⟩
    rw [← ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha, ← ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hb]
    refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps ?_ ?_ fun m hm => hv m hm
    · rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha]; exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero (S.f i).cusp.ne ha
    · rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hb]; exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero (S'.f (e i)).cusp.ne hb
  have : Infinite (RamanujanSelberg.Pl k) := ArtinGaloisProofs.e_e51.infinite_places₄ k
  obtain ⟨v, a, b, ha, hb, hab⟩ := hs.exists
  refine ⟨?_, hx.symm, hs.mono fun v ⟨a, b, ha, hb, hab⟩ c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · have c1 : a.card = (S.f i).n := ha.1
    have c2 : b.card = (S'.f (e i)).n := hb.1
    rw [← c1, ← c2, hab]
  · rw [(ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hc).symm.trans (ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha), hab]
    exact hb
  · rw [(ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hc).symm.trans (ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hb), ← hab]
    exact ha

end ArtinGaloisProofs.StrongMultiplicityOneUnitarySums
