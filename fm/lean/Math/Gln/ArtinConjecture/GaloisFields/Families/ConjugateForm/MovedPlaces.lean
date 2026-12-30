import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PullbackCharacterBlocks
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.InvariantForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ConjugateFormBlocks
open ArtinGalois.Fam ArtinGalois.Fam.ConjugateForm
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)

theorem fix_in {K : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal K) : ∀ x ∈ K, g x ∈ K := fun x hx => by
  rw [show g x = x from hg ⟨x, hx⟩]; exact hx

theorem under_fix {K : Fld} [NumberField K] {g : AbsGaloisRat} (hg : g ∈ Gal K) (P : Ideal Zb) :
    (g • P).under (𝓞 K) = P.under (𝓞 K) := by
  rw [ArtinGaloisProofs.F8T_form.under_smul K g (fix_in hg) (fix_in (inv_mem hg))]
  ext x
  rw [Ideal.mem_comap]
  have : (RingOfIntegers.mapRingEquiv (ArtinGaloisProofs.F8T_form.rK K g (fix_in hg) (fix_in (inv_mem hg))).symm : 𝓞 K →+* 𝓞 K) x = x := by
    apply RingOfIntegers.ext; apply Subtype.ext
    show g⁻¹ ((x : K) : Qb) = ((x : K) : Qb)
    exact (inv_mem hg) ⟨_, (x : K).2⟩
  rw [this]

theorem movedPlace_unique₂ {K : Fld} [NumberField K] {g : AbsGaloisRat} (h1 : ∀ x ∈ K, g x ∈ K) (h2 : ∀ x ∈ K, g⁻¹ x ∈ K)
    {v v1 v2 : RamanujanSelberg.Pl K} (a : MvP g v v1) (b : MvP g v v2) : v1 = v2 := by
  obtain ⟨P1, ⟨-, e1⟩, ⟨-, f1⟩⟩ := a
  obtain ⟨P2, ⟨-, e2⟩, ⟨-, f2⟩⟩ := b
  apply HeightOneSpectrum.ext
  rw [← f1, ← f2, ArtinGaloisProofs.F8T_form.under_smul K g h1 h2, ArtinGaloisProofs.F8T_form.under_smul K g h1 h2, e1, e2]

theorem perm_ex [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)
    (i : Fin D'.r) : ∃ j, ∀ᶠ n in NatHyperfilter₂, MvP Y.γ (D'.q i n) (D'.q j n) := by
  have hγF : Y.γ ∈ Gal D.F := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le D.hFK Y.hγ.1
  have h : ∀ᶠ n in NatHyperfilter₂, ∃ j ∈ (Set.univ : Set (Fin D'.r)), MvP Y.γ (D'.q i n) (D'.q j n) := by
    filter_upwards [Y.L.hR] with n hn
    obtain ⟨hov, hall, -⟩ := hn
    obtain ⟨P, hP, hPq⟩ := ArtinGaloisProofs.F13_zero.lies_ex (D'.q i n)
    obtain ⟨v0, hv0⟩ := ArtinGaloisProofs.InvariantCyclicDescent.lies_ex (L := D'.F) Y.γ hP
    have hPF : P.under (𝓞 D.F) = (D.q (Y.L.ρ i) n).asIdeal := ArtinGaloisProofs.F13_zero.under_eq_of_over Y.L.hF (hov i).1 P hP hPq
    have hov0 : PlaceLiesAbove v0 (D.q (Y.L.ρ i) n) := ⟨_, hv0.1, hv0.2, by rw [under_fix hγF, hPF]⟩
    obtain ⟨j, -, rfl⟩ := hall _ v0 hov0
    exact ⟨j, trivial, P, ⟨hP, hPq⟩, hv0⟩
  obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ) Set.finite_univ).1 h
  exact ⟨j, hj⟩

theorem dl_eq_of_eventually_moved [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)
    {χ χ' : Arith D'}
    (hχ : ∀ z : WeightGroup D' × Dg D', (χ'.μ z.1 : Ql B.p) * χ'.δ z.2 = (χ.μ (Y.σ z).1 : Ql B.p) * χ.δ (Y.σ z).2)
    {i j : Fin D'.r} (hij : ∀ᶠ n in NatHyperfilter₂, MvP Y.γ (D'.q i n) (D'.q j n)) (n : ℕ) (m : ZMod (B.p ^ n)) :
    χ'.dl i n m = χ.dl j n m := by
  have h := hχ (1, Multiplicative.ofAdd (Pi.single i ((m.val : ℕ) : ℤ_[B.p])))
  rw [Y.σD i j hij] at h
  simpa [Arith.dl] using h

theorem sq2 {F F' K : Fld} [NumberField F] [NumberField F'] [NumberField K] (hF : F ≤ F') (hl : F' ≤ K)
    {v : RamanujanSelberg.Pl F} {v1 v2 : RamanujanSelberg.Pl F'} {w1 w2 : RamanujanSelberg.Pl K}
    {e1 : LocalCorrespondence.Ext (lf v) (lf v1)} {e2 : LocalCorrespondence.Ext (lf v) (lf v2)} {f1 : LocalCorrespondence.Ext (lf v1) (lf w1)} {f2 : LocalCorrespondence.Ext (lf v2) (lf w2)}
    (h1 : EOv hF e1) (h2 : EOv hF e2) (g1 : EOv hl f1) (g2 : EOv hl f2) (e0 : LocalCorrespondence.Ext (lf w1) (lf w2)) (s : K ≃+* K)
    (hs0 : ∀ x : K, e0.f (algebraMap K _ x) = algebraMap K _ (s x)) (hsF : ∀ x : K, ((x : Qb) ∈ F) → s x = x)
    (z : (lf v).K) : e0.f (f1.f (e1.f z)) = f2.f (e2.f z) := by
  refine congrFun (ArtinGaloisProofs.e_deg.eq_on (f := fun z => e0.f (f1.f (e1.f z))) (g := fun z => f2.f (e2.f z))
    (e0.cont.comp (f1.cont.comp e1.cont)) (f2.cont.comp e2.cont) fun a => ?_) z
  show e0.f (f1.f (e1.f (algebraMap F _ a))) = f2.f (e2.f (algebraMap F _ a))
  rw [h1 a, h2 a, g1, g2, hs0, hsF]
  exact a.2

end ArtinGaloisProofs.ConjugateFormBlocks
