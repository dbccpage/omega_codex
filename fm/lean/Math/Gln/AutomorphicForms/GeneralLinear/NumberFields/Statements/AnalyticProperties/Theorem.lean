import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.LowRank
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.CriticalZeros
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.MainStatements₂.Analytic

theorem free [Footing] : Free := ⟨GeneralLinearForms.main.1, fun _ _ _ _ _ _ _ _ _ _ _ h h' => uniq (eqn_iff.1 h) (eqn_iff.1 h'), fun _ _ _ _ _ _ _ _ h h' => EpsilonFactors₂.eqnApi.uniq (eqn_iff.1 h) (eqn_iff.1 h'),
  fun _ _ _ => low, fun F _ _ _ _ _ h h' => (Link.LFunctionPoles₂.s_sums F).unique _ _ _ h.primes h'.primes,
  fun _ _ _ => zeros_free, fun _ _ _ _ _ _ _ => asai_free⟩

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨⟨-, -, -, -, h⟩, R, A, -, h'⟩ := Footing.fields
  obtain ⟨G, M⟩ := h K g
  obtain ⟨l, a⟩ := h' K g
  have k := GoodField₂.formProperties_of_good g
  have ru := GoodField₂.rules G
  have i := a.conductors R l.parameters.1
  obtain ⟨lo, -, pr⟩ := M.product
  exact ⟨G.ramanujan, fun E _ _ _ e => (a.transfers E e).2, degree k lo G.systems l.places i, level k pr i, equation k lo pr, completion k lo pr G.riemann.2.2.1,
    zeros k G.riemann.2.1 M.completions.1, fun P S β μ N ε T Λ c => M.completions.2 _ (k.sum.has P).2.1 S β μ N ε T Λ ((lr_eq k P).symm ▸ c),
    fun P T x => ⟨critical k lo pr P T x, incomplete k G.systems ru P T x⟩, ⟨standard G.riemann.1 G.riemann.2.2.1, grand G.grandRiemann.1, pairPole ru⟩, pairs k ru, squares k G.systems ru,
    adjoint k ru, lifts k ru, fun E _ _ _ => asai k G.riemann.2.1 (Local.s_lr E (GeneralLinearForms.main.1.2 E).1), artin k, fun d r P f x v c y => a.artin.2 d r _ f x v c ((lr_eq k P).symm ▸ y)⟩

theorem group [Footing] (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K) : Group Good W.L K := ⟨fun ε p _ v P h => by
  obtain ⟨s, e⟩ := Nat.exists_eq_add_of_le ((onGood K g).degree P v).2.1
  have c := ((W.laws K g).finite ε p v P h).conductor
  have : (P.conductor v + (P.roots v).card : ℝ) = P.rank + s := by exact_mod_cast e
  exact ⟨s, by linarith, e⟩⟩

end GeneralLinearForms.MainStatements₂.Analytic
