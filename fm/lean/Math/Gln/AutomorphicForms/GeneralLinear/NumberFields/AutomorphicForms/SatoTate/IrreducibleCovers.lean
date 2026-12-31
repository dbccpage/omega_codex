import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas
import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.Main
import Gln.GaussianModel.RankTwo.Automorphic.Main

open NumberField Filter Matrix ComplexConjugate MeasureTheory
open ModelCorollaries.Statement (HasMean Rep Corresponds mat mat_inv mat_apply)
open FiniteCoverTheory.Statement (satake HasExponents)
open GaussianFoundations.Statement (Hecke)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)

noncomputable section
namespace GeneralLinearForms.Link.ST

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K) (ι : QuaternionForms.WeilReal →ₜ* Z)

namespace Two

open GaussianFoundations LanglandsGroupTheory FormsAsCovers.Close in
theorem exists_hecke (h : LanglandsGroupTheory.Equipped L) (η : Λ.group → ℂ) (c : IsChar 1 η) :
    ∃ ψ : Hecke K, ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → η u = ψ.χ v.asIdeal := by
  obtain ⟨α, r, e⟩ := FormsAsCovers.Close.exists_represents Λ c
  obtain ⟨_, _, _, Θ', same, _, _, fields, motives⟩ := Converse.exists_sameGroup_hasMotives h Θ
  obtain ⟨Z', N', a⟩ := CountablyMany.exists_absolute Θ'
  obtain ⟨𝒢, c'⟩ := of_eventually_covers a motives
  obtain ⟨Λ'⟩ := ((r.transfer same.symm).absolute a).1
  obtain ⟨W, iff⟩ := Converse.exists_weil c' a fields Λ' fun ψ => (RankThree.represents_character (fun _ _ _ _ => h.character Θ)
    (SteinbergRankThree.Full.Cases.isCharacter_iff.2 ⟨ψ, .of_forall fun _ => rfl⟩)).transfer same.symm
  obtain ⟨d, f, char, m⟩ := (iff α).2 (r.transfer same.symm)
  have both : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∀ j : ℕ, η (u ^ j) = f (W.Fr v ^ j) :=
    (e.and m).mono fun v k u fr j => (k.1 u fr j).trans (k.2 j).symm
  obtain rfl : d = 1 := by
    obtain ⟨v, ⟨u, fr⟩, k⟩ := (Λ.eventually_exists.and both).exists
    have := k u fr 0
    rw [pow_zero, pow_zero, c.map_one, char.map_one] at this
    exact_mod_cast this.symm
  obtain ⟨ψ, -, k⟩ := W.exists_matches char
  exact ⟨ψ, (both.and k).mono fun v k u fr => by rw [← k.2, ← pow_one u, k.1 u fr, pow_one]⟩

open Automorphic Primes in
theorem irr (h : LanglandsGroupTheory.Equipped L) {f : RankTwoForms.Statement.Eigenform K} {ρ : Rep Λ.group 2} (k : Corresponds Λ ρ (satake f)) : Irr ρ := ⟨two_pos, fun V stable => by
  by_contra! n
  obtain ⟨χ, c, e⟩ := exists_ratio ρ.1 ρ.continuous stable n.1 n.2
  obtain ⟨ψ, m⟩ := exists_hecke Λ h χ c
  have r := (residue_hecke ψ 0).add (mean_one 0)
  have := (residue_congr ((mean_eigenvalue f 0).add ((r.add (Residue.star (t := 0) (by rw [neg_zero]; exact r))).mul (-1))) (g' := 0)
    (degOne_le ((k.and m).mono fun v ⟨⟨⟨u, fr⟩, k⟩, m⟩ => ?_)) rfl).nonneg (by simp)
  · simp only [↓reduceIte] at this; split_ifs at this <;> norm_num at this
  have t : (ρ.1 u).1.trace = f.α v + f.β v := by
    change (ρ u).1.trace = _
    rw [trace_eq_sum_roots_charpoly, k u fr]; simp [satake]
  have one : χ u * conj (χ u) = 1 := by simp [Complex.mul_conj', c.norm_eq]
  simp only [← t, ← m u fr, e, Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one, Pi.zero_apply]
  linear_combination one⟩

end Two

theorem st_two (h : LanglandsGroupTheory.Equipped L) (a : LanglandsGroupTheory.IsAbsolute N) : St_two Λ := ⟨Two.exists_hecke Λ h, fun f => by
  obtain ⟨d, ρ, e⟩ := ((FiniteCoverTheory.Join.represents_form h Θ f).absolute a).2 Λ
  obtain rfl : d = 2 := by
    obtain ⟨v, ⟨u, frob⟩, e⟩ := (Λ.eventually_exists.and e).exists
    simpa [satake, IsAlgClosed.card_roots_eq_natDegree] using congrArg Multiset.card (e u frob)
  exact ⟨ρ, Two.irr Λ h (Λ.eventually_exists.and e), Λ.eventually_exists.and e⟩⟩

end GeneralLinearForms.Link.ST
