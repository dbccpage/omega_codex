import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem HasShifts.half {χ μ} (h : HasShifts χ μ) : Half μ := by
  induction h with
  | zero => intro m hm; simp at hm
  | add _ _ h k => exact fun m hm => (Multiset.mem_add.1 hm).elim (h m) (k m)
  | one β => intro m hm; rw [Multiset.mem_singleton.1 hm]; exact ⟨0, by simp⟩
  | sign β => intro m hm; rw [Multiset.mem_singleton.1 hm]; exact ⟨2, by simp⟩
  | @induced β n _ =>
    intro m hm
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨n, by simp; ring⟩
    · exact ⟨n + 2, by simp; ring⟩

theorem halfShifts_holds : RepresentedSystemCompletion := by
  intro uni F a ⟨d, ρ, hρ⟩
  obtain ⟨e, he⟩ := rational_places_aux_one
  have one : ∀ (p : Nat.Primes) (v : Pl ℚ), ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v = e p := fun p v h => by
    obtain ⟨p', rfl⟩ := e.surjective v
    have := (Nat.prime_dvd_prime_iff_eq p'.2 p.2).1 (((he p').2 p).1.1 h)
    rw [Subtype.ext this]
  have top : ∀ z, z ∈ F.group := fun z => by
    rw [Subgroup.index_eq_one.1 (F.index.trans (Module.finrank_self ℚ))]; trivial
  let j : F.Z →ₜ* F.group := ⟨(MonoidHom.id F.Z).codRestrict F.group top, continuous_id.subtype_mk top⟩
  obtain ⟨μ, hμ, hC⟩ := F.completes (ρ.comp j)
  refine ⟨_, μ, fun p => uni d _, hμ.half, hC, ?_⟩
  refine (F.prime.and (e.injective.tendsto_cofinite.eventually hρ)).mono fun p ⟨h1, h2⟩ v hv => ?_
  obtain ⟨w, hw, u, hu, hF⟩ := h1 _ (F.frob p)
  rw [one p w hw] at hu hF
  rw [primeDegree, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2, pow_one] at hu
  rw [one p v hv, ← h2 u hF, show u = j (F.Fr p) from Subtype.ext hu]
  rfl

end GeneralLinearForms.LanglandsGroupStatements
