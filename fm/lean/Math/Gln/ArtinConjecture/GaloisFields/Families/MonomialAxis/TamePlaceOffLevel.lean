import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.Continuity
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0 Lies)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly Filter

theorem not_eventually_mem {α : Type} {f : ℕ → α} (hf : Function.Injective f) {T : Set α} (hT : T.Finite) :
    ¬ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ∈ T := by
  intro h
  have hc : (f ⁻¹' T)ᶜ ∈ (hyperfilter ℕ : Filter ℕ) :=
    hyperfilter_le_cofinite ((hT.preimage hf.injOn).compl_mem_cofinite)
  have := (h.and hc).exists
  obtain ⟨n, h1, h2⟩ := this
  exact h2 h1

theorem char_ofQ {p : ℕ} (v : QPlace) : (Place.ofQ p v).char = Filter.Germ.const v.char := by
  have := Place.Aux.char_eq (p := p) 1 (fun _ => v)
  rw [one_smul] at this
  exact this

variable {B : Base} {D : Datum B}

theorem q_inj (i : Fin D.r) : Function.Injective fun n => D.q i n := fun a b h => by
  have := D.hq (a₁ := (i, a)) (a₂ := (i, b)) h
  simpa using this

theorem finite_over (l : ℕ) (hl : l ≠ 0) :
    {s : RamanujanSelberg.Pl D.F | ((l : NumberField.RingOfIntegers D.F)) ∈ s.asIdeal}.Finite := by
  have hne : Ideal.span {((l : NumberField.RingOfIntegers D.F))} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hl
  refine (Ideal.finite_factors hne).subset fun s hs => ?_
  show s.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hs

theorem mem_of_lies {P : Ideal AlgebraicIntegers₃} {s : RamanujanSelberg.Pl D.F} (h : Lies P s) (l : ℕ) (hl : (l : AlgebraicIntegers₃) ∈ P) :
    ((l : NumberField.RingOfIntegers D.F)) ∈ s.asIdeal := by
  rw [← h.2]; exact (FrobeniusInertiaGalois₂.nat_mem_under D.F P l).2 hl

theorem char_eq_of_dvd {v : QPlace} {l : ℕ} (hl : l.Prime) (h : (l : AlgebraicIntegers₃) ∈ v.ideal) : v.char = l :=
  (Nat.prime_dvd_prime_iff_eq v.char_prime hl).1 ((QPlace.natCast_mem_iff v l).1 h)

theorem ofQ_notMem_SR_of_char_ne (hS0 : D.S0p) {v : QPlace} (hvp : v.char ≠ B.p) : Place.ofQ B.p v ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D := by
  rintro ⟨g, v', -, he, hc⟩
  have hch : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), v.char = (v' m).char := by
    have := congrArg Place.char he
    rw [char_ofQ, Place.Aux.char_eq] at this
    exact Filter.Germ.coe_eq.1 this
  rcases hc with ⟨s, hs, hl⟩ | ⟨i, hl⟩
  · obtain ⟨m, hm⟩ := hch.exists
    have hp : ((B.p : NumberField.RingOfIntegers D.F)) ∈ s.asIdeal := (hS0 s).1 hs
    rw [← (hl m).2] at hp
    have := char_eq_of_dvd B.fp.out ((FrobeniusInertiaGalois₂.nat_mem_under D.F _ B.p).1 hp)
    exact hvp (hm.trans this)
  · apply not_eventually_mem (q_inj (D := D) i) (finite_over (D := D) v.char v.char_prime.ne_zero)
    filter_upwards [hl, hch] with n h1 h2
    show _ ∈ _
    apply mem_of_lies h1
    rw [h2]; exact QPlace.char_mem _

theorem under_F_eq {P Q : Ideal AlgebraicIntegers₃} (h : P.under (NumberField.RingOfIntegers D.K) = Q.under (NumberField.RingOfIntegers D.K)) :
    P.under (NumberField.RingOfIntegers D.F) = Q.under (NumberField.RingOfIntegers D.F) := by
  ext x
  obtain ⟨y, hy⟩ := FrobeniusInertiaGalois₂.exists_alg (k := D.K) (algebraMap (NumberField.RingOfIntegers D.F) AlgebraicIntegers₃ x)
    (by rw [FrobeniusInertiaGalois₂.coe_alg]; exact D.hFK (x : D.F).2)
  have e : ∀ I : Ideal AlgebraicIntegers₃, x ∈ I.under (NumberField.RingOfIntegers D.F) ↔
      y ∈ I.under (NumberField.RingOfIntegers D.K) := fun I => by
    simp only [Ideal.under, Ideal.mem_comap, hy]
  rw [e, e, h]

theorem off_const (hS0 : D.S0p) {v : QPlace} [v.ideal.IsMaximal] (hvp : (B.p : AlgebraicIntegers₃) ∉ v.ideal) :
    ArtinGalois.Fam.Off D (fun _ => FrobeniusInertiaGalois₂.placeUnder₆ D.K v.ideal) := by
  set T0 : Set (RamanujanSelberg.Pl D.F) := {s | s.asIdeal = v.ideal.under (NumberField.RingOfIntegers D.F)}
  have hT0 : T0.Finite := Set.Subsingleton.finite fun a ha b hb =>
    IsDedekindDomain.HeightOneSpectrum.ext (ha.trans hb.symm)
  have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, D.q i n ∉ T0 := by
    rw [Filter.eventually_all]
    intro i
    exact hyperfilter_le_cofinite (((hT0.preimage (q_inj (D := D) i).injOn)).compl_mem_cofinite)
  filter_upwards [hev] with n hn
  rintro ⟨s, hs, P, hPmax, hPK, hPF⟩
  have hPv : P.under (NumberField.RingOfIntegers D.K) = v.ideal.under (NumberField.RingOfIntegers D.K) := hPK
  rcases hs with hs | hs
  · have hp : ((B.p : NumberField.RingOfIntegers D.F)) ∈ s.asIdeal := (hS0 s).1 hs
    rw [← hPF, under_F_eq hPv] at hp
    exact hvp ((FrobeniusInertiaGalois₂.nat_mem_under D.F _ B.p).1 hp)
  · unfold ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂ at hs
    split_ifs at hs with h0
    · exact hs
    · obtain ⟨i, rfl⟩ := hs
      exact hn i (by show _ = _; rw [← hPF, under_F_eq hPv])

theorem ofQ_notMem_R {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {A : F0 D} {S : Setting B.p} (f : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S) (v : QPlace) :
    Place.ofQ B.p v ∉ S.R := by
  intro h
  obtain ⟨i, hi⟩ := (f.R fun _ => v).1 h
  set T0 : Set (RamanujanSelberg.Pl D.F) := {s | s.asIdeal = v.ideal.under (NumberField.RingOfIntegers D.F)}
  have hT0 : T0.Finite := Set.Subsingleton.finite fun a ha b hb =>
    IsDedekindDomain.HeightOneSpectrum.ext (ha.trans hb.symm)
  apply not_eventually_mem (q_inj (D := D) i) hT0
  filter_upwards [hi] with n hn
  exact hn.2.symm

end ArtinGaloisProofs.rk_ax
