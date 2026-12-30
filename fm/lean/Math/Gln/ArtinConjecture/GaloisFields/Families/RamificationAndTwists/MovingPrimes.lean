import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.DescentStatements
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PlaceTranslation
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter
open scoped Classical Pointwise NumberField
noncomputable section

namespace ArtinGaloisProofs.DecompositionInertiaTransport
open ArtinGalois.ReciprocityTheoremAssembly
open DworkFamily.St (Gal Ine DecompositionGroupAt Fld)
open ArtinGalois.Fam (Base Datum F0 Lies)
variable {p : ℕ} [Fact p.Prime]

theorem ofQ_D {v : QPlace} {g : GQ} (h : g ∈ v.D) : ofAbsGaloisRat p g ∈ (Place.ofQ p v).D := by
  rw [Place.ofQ, Place.D_ofSeq]
  exact ofSeq_mem_limSub (.of_forall fun _ => h)

theorem ofQ_I {v : QPlace} {g : GQ} (h : g ∈ v.I) : ofAbsGaloisRat p g ∈ (Place.ofQ p v).I := by
  rw [Place.ofQ, Place.I_ofSeq]
  exact ofSeq_mem_limSub (.of_forall fun _ => h)

theorem mem_of_ofSeq {N : Subgroup GQ} (hN : IsClosed (N : Set GQ)) {s : ℕ → GQ}
    (h : ∀ n, s n ∈ N) : toAbsoluteGalois p (ofSeq p s) ∈ N := by
  rw [toAbsGaloisRat_ofSeq]
  exact hN.mem_of_tendsto (tendsto_ultralimit s) (.of_forall h)

theorem unr_smul {F : LimitField p} {f : ℕ} (C : Cyc F f) {h : 𝔾 p} (hh : h ∈ F) (w : Place p) :
    C.Unr (h • w) ↔ C.Unr w := by
  constructor
  · intro hu x hx
    have h1 := hu ((⟨h, hh⟩ : F.toSubgroup) * x * (⟨h, hh⟩ : F.toSubgroup)⁻¹) (by
      rw [Place.mem_I_smul]
      simpa [mul_assoc] using hx)
    simpa [mul_inv_cancel_comm] using h1
  · intro hu x hx
    rw [Place.mem_I_smul] at hx
    have h1 := hu ((⟨h, hh⟩ : F.toSubgroup)⁻¹ * x * (⟨h, hh⟩ : F.toSubgroup)) (by simpa using hx)
    simpa [mul_comm] using h1

variable {B : Base} {Δ : FamilySystemData B}

theorem not_unr {D D' : Datum B} {A : F0 D} {A' : F0 D'} {S S' : Setting B.p} (f : Fits Δ A S) (f' : Fits Δ A' S')
    {n : ℕ} (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc S.F (B.p ^ n)) (hC : C.Cuts S'.F) {v : QPlace}
    (h : ¬ Ine v.ideal ⊓ Gal D.F ≤ Gal D'.F) : ¬ C.Unr (Place.ofQ B.p v) := by
  intro hu
  refine h fun g hg => ?_
  obtain ⟨hI, hF⟩ := Subgroup.mem_inf.1 hg
  have hx : ofAbsGaloisRat B.p g ∈ S.F := (f.F _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hF)
  have h1 := hu ⟨_, hx⟩ (ofQ_I hI)
  have h2 := (f'.F _).1 ((hC.2 ⟨_, hx⟩).2 h1)
  rwa [toAbsGaloisRat_ofAbsGaloisRat] at h2

theorem decomposition_inf_gal_le_gal_of_split {D : Datum B} {A : F0 D} {S : Setting B.p} (f : Fits Δ A S) {v : QPlace}
    (h : (Place.ofQ B.p v).Split S.F S.K1) : DecompositionGroupAt v.ideal ⊓ Gal D.F ≤ Gal A.TildeCompositumField := by
  intro g hg
  obtain ⟨hD, hF⟩ := Subgroup.mem_inf.1 hg
  have hx : ofAbsGaloisRat B.p g ∈ S.F := (f.F _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hF)
  have hv : g ∈ v.D := by rw [v.D_eq]; exact hD
  have h1 := S.mem_K1.1 (h (Subgroup.mem_inf.2 ⟨ofQ_D hv, hx⟩))
  have h2 := S.mem_Kω.1 h1.1
  have hK : g ∈ Gal D.K := by
    have := (f.K _).1 h2.1
    rwa [toAbsGaloisRat_ofAbsGaloisRat] at this
  have hω : A.ω g = 1 := by
    have := f.ω (ofAbsGaloisRat B.p g)
    rw [h2.2, toAbsGaloisRat_ofAbsGaloisRat] at this
    simpa using this.symm
  have hc : A.cc g = 0 := by
    have := f.rot _ hx
    rw [h1.2, toAbsGaloisRat_ofAbsGaloisRat] at this
    exact this.symm
  have hM : g ∈ Gal A.Mt := (A.hMt g).2 ⟨hF, hc, hω⟩
  show g ∈ Gal (D.K ⊔ A.Mt)
  simp only [Gal, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
  exact ⟨hK, hM⟩

theorem ram_finite {D D' : Datum B} {A' : F0 D'} {S' : Setting B.p} (f' : Fits Δ A' S') :
    {v : RamanujanSelberg.Pl D.F | ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F}.Finite := by
  obtain ⟨T, hT, hI⟩ := S'.F.exists_level
  have hinj : Function.Injective fun l : ℕ => (Germ.const l : Germ (NatHyperfilter : Filter ℕ) ℕ) :=
    fun a b e => Germ.const_inj.1 e
  have hL : {l : ℕ | l ≠ 0 ∧ Germ.const l ∈ Place.char '' T}.Finite :=
    (hT.finite.preimage hinj.injOn).subset fun _ h => h.2
  refine (hL.biUnion fun l hl => Ideal.finite_factors
    (I := Ideal.span {(l : 𝓞 D.F)}) (by simpa [Ideal.span_singleton_eq_bot] using hl.1)).subset ?_
  rintro v ⟨P, hP, hn⟩
  let q : QPlace := ⟨P, hP.1⟩
  have hq : Place.ofQ B.p q ∈ T := by
    by_contra hc
    refine hn fun g hg => ?_
    have := (f'.F _).1 (hI _ hc (ofQ_I (Subgroup.mem_inf.1 hg).1))
    rwa [toAbsGaloisRat_ofAbsGaloisRat] at this
  refine Set.mem_iUnion₂.2 ⟨q.char, ⟨?_, ⟨_, hq, Place.char_ofSeq _⟩⟩, ?_⟩
  · exact q.char_prime.ne_zero
  · show v.asIdeal ∣ _
    rw [Ideal.dvd_span_singleton, ← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact q.char_mem

theorem eq_smul_ofQ {D : Datum B} {A : F0 D} {S : Setting B.p} (f : Fits Δ A S) {v : ℕ → QPlace} {s : RamanujanSelberg.Pl D.F}
    {P : Ideal AlgebraicIntegers₃} (hP : Lies P s) (hl : ∀ n, Lies (v n).ideal s) :
    ∃ h ∈ S.F, Place.ofSeq B.p v = h • Place.ofQ B.p ⟨P, hP.1⟩ := by
  have H : ∀ n, ∃ σ ∈ Gal D.F, σ • (⟨P, hP.1⟩ : QPlace) = v n := fun n => by
    haveI := hP.1.isPrime
    haveI := (v n).isMaximal.isPrime
    obtain ⟨σ, hσ, e⟩ := CharactersWithLocalConditions.trans_primes D.F P (v n).ideal (hP.2.trans (hl n).2.symm)
    exact ⟨σ, hσ, QPlace.ext e.symm⟩
  choose σ hσ e using H
  refine ⟨ofSeq B.p σ, (f.F _).2 (mem_of_ofSeq (IntermediateField.fixingSubgroup_isClosed D.F) hσ), ?_⟩
  rw [Place.ofQ, Place.ofSeq_smul]
  exact congrArg _ (funext fun n => (e n).symm)

theorem not_fixed {D : Datum B} {v : ℕ → QPlace} {i : Fin D.r} (hv : ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n))
    (g : 𝔾 B.p) : ¬ (g • Place.ofSeq B.p v).IsFixed := by
  rintro ⟨l, hl⟩
  rw [Place.char_smul, Place.char_ofSeq] at hl
  have hl' : ∀ᶠ n in NatHyperfilter, (v n).char = l := Germ.coe_eq.1 hl
  have hl0 : l ≠ 0 := by
    obtain ⟨n, hn⟩ := hl'.exists
    exact hn ▸ (v n).char_prime.ne_zero
  have hfin : {s : RamanujanSelberg.Pl D.F | s.asIdeal ∣ Ideal.span {(l : 𝓞 D.F)}}.Finite :=
    Ideal.finite_factors (by simpa [Ideal.span_singleton_eq_bot] using hl0)
  have hi : Function.Injective fun n => D.q i n := fun a b e =>
    congrArg Prod.snd (D.hq (a₁ := (i, a)) (a₂ := (i, b)) e)
  have hf := hfin.preimage (f := fun n => D.q i n) hi.injOn
  refine hf.notMem_hyperfilter ((hv.and hl').mono fun n hn => ?_)
  show (D.q i n).asIdeal ∣ _
  rw [Ideal.dvd_span_singleton, ← hn.1.2, Ideal.under_def, Ideal.mem_comap, map_natCast, ← hn.2]
  exact (v n).char_mem

end ArtinGaloisProofs.DecompositionInertiaTransport
