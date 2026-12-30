import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.RationalFrame
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.InfinitesimalCharacter
import Gln.AutomorphicForms.GeneralLinear.Assembly.Eigenforms.EigenformOfForm
import Gln.AutomorphicForms.GeneralLinear.Assembly.Exponents.HalfShifts
import Gln.AutomorphicForms.GeneralLinear.Assembly.Exponents.Unitarity
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03

open NumberField Filter RamanujanSelberg Matrix

namespace GeneralLinearForms.Link.Artin
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

def Torsion (a : Sys ℚ) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in cofinite, ∀ z ∈ a v, z ^ m = 1

structure Facts (a : Sys ℚ) (n : ℕ) : Prop where
  unit : ∀ᶠ v in cofinite, ∀ z ∈ a v, ‖z‖ = 1
  shifts : ∃ μ, Half μ ∧ CompletedBy μ a ∧ ((∀ m ∈ μ, m = 0 ∨ m = 1) → Torsion a)
  artin : Torsion a → FiniteCoverTheory.Statement.IsArtin a n

theorem phase_toWeil (u : ℂˣ) : QuaternionForms.WeilReal.phase (FiniteCoverTheory.toWeil u) ≠ 0 :=
  div_ne_zero (fun h => u.ne_zero ((Complex.re_add_im u.val).symm.trans h))
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Units.ne_zero _)))

theorem facts (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f) {f : Form ℚ} {S a} (hf : Par f S a) : Facts a f.n := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels hE hA hι ℚ).1
  obtain ⟨E, hEa⟩ := eigenformOfFormStatement_holds f S a hf
  obtain ⟨ρ, hρ, -⟩ := (hC f.n f.pos (toRelease E) L Θ Z N hE hA).2 Λ
  have hρ : ∀ᶠ v : Pl ℚ in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = a v :=
    (S.eventually_cofinite_notMem.and hρ).mono fun v ⟨hv, h1, h2⟩ => ⟨h1, fun u hu => (h2 u hu).trans (hEa v hv)⟩
  obtain ⟨e, he⟩ := rational_places_aux_one
  have one : ∀ (p : Nat.Primes) (v : Pl ℚ), ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v = e p := fun p v h => by
    obtain ⟨p', rfl⟩ := e.surjective v
    have := (Nat.prime_dvd_prime_iff_eq p'.2 p.2).1 (((he p').2 p).1.1 h)
    rw [Subtype.ext this]
  have top : Λ.group = ⊤ := Subgroup.index_eq_one.1 (Λ.index.trans (Module.finrank_self ℚ))
  have mem : ∀ z, z ∈ Λ.group := fun z => by rw [top]; trivial
  let j : Z.carrier →ₜ* Λ.group := ⟨(MonoidHom.id _).codRestrict Λ.group mem, continuous_id.subtype_mk mem⟩
  have frob : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ → (ρ (j θ)).val.charpoly.roots = a (e p) := by
    refine (Λ.eventually_prime.and (e.injective.tendsto_cofinite.eventually hρ)).mono fun p ⟨h1, h2⟩ θ hθ => ?_
    obtain ⟨w, hw, -, u, hu, hF⟩ := h1 θ hθ
    rw [one p w (Maass.Legs.mem_primesAbove.1 hw)] at hu hF
    have d : LanglandsGroupTheory.primeDegree (e p) = 1 := by
      show primeDegree (e p) = 1
      rw [primeDegree, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2]
    rw [d, pow_one] at hu
    rw [← h2.2 u hF, show u = j θ from Subtype.ext hu]
  have fin : (∀ u, ρ (j (ι (FiniteCoverTheory.toWeil u))) = 1) → (Set.range ρ).Finite := fun h =>
    FiniteCoverTheory.Main.no_legs hE hA hι Λ.group f.n ρ (by rw [top]; exact isOpen_univ) fun g u x hx => by
      rw [show x = j g * j (ι (FiniteCoverTheory.toWeil u)) * (j g)⁻¹ from Subtype.ext hx, map_mul, map_mul, h, mul_one, map_inv, mul_inv_cancel]
  refine ⟨hρ.mono fun v ⟨⟨u, hu⟩, h⟩ => h u hu ▸ s_uni _ (ρ u), ?_, fun ⟨m, hm, h⟩ => ?_⟩
  · obtain ⟨Fr, hFr, hc⟩ := hι
    obtain ⟨μ, hμ, ⟨c⟩⟩ := hc.out (ρ.comp j)
    have hμ := hasShifts hμ
    refine ⟨μ, hμ.half, ⟨_, fun p => s_uni _ _, ⟨completion c⟩, frob.mono fun p h v hv => one p v hv ▸ h _ (hFr p)⟩, fun h01 => ?_⟩
    have tr : ∀ u, (ρ (j (ι (FiniteCoverTheory.toWeil u)))).val.trace = μ.card := fun u => const_of_shifts hμ h01 _ (phase_toWeil u)
    obtain ⟨m, hm, h⟩ := exists_pow ρ.toMonoidHom (fin fun u => eq_one_of_trace _ (by
      rw [tr, ← tr 1, map_one, map_one, map_one, map_one]; simp))
    exact ⟨m, hm, hρ.mono fun v ⟨⟨u, hu⟩, k⟩ => k u hu ▸ (pow_eq_one_iff _ hm).1 (h u)⟩
  · have := compactSpace (d := f.n)
    have all := LanglandsGroupTheory.mem_of_frobenius N (ρ.comp j) (C := {U | U ^ m = 1}) (isClosed_eq (continuous_pow m) continuous_const)
      ((frob.and (e.injective.tendsto_cofinite.eventually h)).mono fun p ⟨h1, h2⟩ θ hθ =>
        (pow_eq_one_iff (ρ (j θ)) hm).2 (by rw [h1 θ hθ]; exact h2))
    refine FiniteCoverTheory.Main.artin hE hA hι ℚ Λ f.n ρ a (hρ.mono fun _ h => h.2) (fin fun u => ?_)
    obtain ⟨w, rfl⟩ := exists_root u hm
    rw [map_pow, map_pow, map_pow, map_pow]
    exact all _

end GeneralLinearForms.Link.Artin
