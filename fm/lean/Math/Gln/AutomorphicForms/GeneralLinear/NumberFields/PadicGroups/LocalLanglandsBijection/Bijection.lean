import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.ParameterRelation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace ParameterBijection
open GeneralLinearForms.Cuspidal BoundedParameterInverseRoots ParameterAdditivity
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n m m' : ℕ} [AdeleTopologyProperties K] {L : Place v} {R : Family} {par : Map v t} {π π' : Irr v n}

theorem global_of_discrete [Footing] (H : Setting t L R) (hpar : ByLimits L R par) (d : π.Discrete) : ∃ γ, π.Global γ := by
  obtain ⟨μ, _⟩ := LocalBijectionSurjective.exists_haar (t := t)
  obtain ⟨σ, γ, a, -, b⟩ := hpar.dense H π d.1 _ univ_mem
  obtain ⟨M, hM, f, -⟩ := H.global_model a
  have c := (hpar.isChar d.1).continuous
  rw [hpar.eq₀ H hM f] at b
  obtain ⟨y, u⟩ := (s_roots H.place).clifford M.φ _ μ ⟨n, M.char⟩ (s_discrete H hpar n π d).1 (by
    rw [setIntegral_congr_fun isOpen_degreeZero.measurableSet (g := fun g => ((normSq (par π g) : ℝ) : ℂ)) fun g m => by simp only [b m, mul_conj], integral_complex_ofReal, ofReal_ne_zero]
    refine ((setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => normSq_nonneg _) ((continuous_normSq.comp c).continuousOn.integrableOn_compact isCompact_degreeZero)).2 ?_).ne'
    exact (((continuous_normSq.comp c).isOpen_support).inter isOpen_degreeZero).measure_pos μ ⟨1, by simp [hpar.map_one d.1, π.pos.ne'], deg_one⟩)
  obtain ⟨M', hM', e, -⟩ := (H.symmetric₀ n M hM).2 y
  exact hpar.global_of_eq H hM' d.1 (sub_eq_zero.1 (eq_zero (e ▸ u) (by simp [M'.char.map_one, hpar.map_one d.1]))).symm

theorem supercuspidal_twist (L : Place v) {s : ℂ} (a : π.Twist π' (absPow s)) (h : π.Supercuspidal) : π'.Supercuspidal :=
  ((s_decay L).supercuspidal n π').2 fun k _ k0 kn e => (exponent_twist a e).elim fun c' e' => ((s_decay L).supercuspidal n π).1 h k c' k0 kn e'.1

omit [AdeleTopologyProperties K] in
theorem noMonodromy_twist (s : ℂ) {φ : CompletionLanglandsSubgroup t → ℂ} (h : NoMonodromy φ) : NoMonodromy (nu s * φ) := fun g g' e => by simp only [Pi.mul_apply, nu, e, h g g' e]
end ParameterBijection
open ParameterBijection BoundedParameterInverseRoots

theorem s_bijection [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) : St_bijection t L R := by
  obtain ⟨par₀, h₀⟩ := (s_tempered H).1
  choose par r using fun n (π : Irr v n) => HasParameter.ex (L := L) (par := par₀) π
  have eq {n} {π : Irr v n} {φ} (a : HasParameter L par₀ π φ) : par n π = φ := ((r n π).eq_iff H h₀ a).2 ⟨.refl _⟩
  have hpar : ByLimits L R (fun {n} => par n) := fun n π a => by simpa only [eq (.tempered a)] using h₀ n π a
  have sl n π := (r n π).slopes H h₀
  have inj {n} (π π' : Irr v n) := (r n π).eq_iff H h₀ (r n π')
  have tw {n} (π π' : Irr v n) s (a : π.Twist π' (absPow s)) := eq ((r n π).twist H h₀ a)
  have te {n} (π : Irr v n) : π.Tempered ↔ Eff (par n π) := by simp [(s_decay L).tempered, ((sl n π).2 0).1, slopes_single, nu_zero]
  have di {n} (π : Irr v n) : π.Discrete ↔ Irred (par n π) := ⟨fun d => (s_discrete H hpar n π d).1, fun i => (s_sum H hpar n π ((te π).2 i.1)).2.1 i⟩
  have em {n m m'} {h : m + m' = n} {π : Irr v n} {τ τ' φ} (ex : ∃ π : Irr v n, π.Embeds h τ τ') (a : ∀ π : Irr v n, π.Embeds h τ τ' → par n π = φ) : π.Embeds h τ τ' ↔ par n π = φ :=
    ⟨a π, fun e => ex.elim fun π' b => embeds_twist b (iso_iff.1 ((inj π' π).1 ((a π' b).trans e.symm))) twist_refl twist_refl⟩
  refine ⟨_, hpar, ⟨fun π => ((s_slopes H.place).1 _ _).2 ⟨(r _ π).map_one h₀, (sl _ π).1⟩, inj, fun φ z a => (HasParameter.onto H h₀ z a).imp fun _ => eq, te, di, fun {n} π => ⟨fun s => ?_, fun ⟨a, x, i⟩ => ?_⟩, tw,
    fun h π τ τ' a b => ?_, fun h π τ τ' x a b => ?_, hpar.pairs H⟩, ⟨fun π γ => hpar.global H, fun π => global_of_discrete H hpar, hpar.dense H⟩, fun n π => (sl n π).2⟩
  · obtain ⟨x, a | ⟨m, m', h, τ, τ', d⟩⟩ := (s_langlands L).datum n π
    · obtain ⟨σ, b⟩ := ((s_exponents L).twist n π (-x : ℝ)).1
      have s' := supercuspidal_twist L b s
      have d := s_discrete H hpar n σ (((s_decay L).discrete n σ).2 ⟨by simpa using pure_twist b a, fun k c k0 kn e => (((s_decay L).supercuspidal n σ).1 s' k c k0 kn e).elim⟩)
      exact ⟨by simpa only [tw σ π _ (twist_symm b)] using noMonodromy_twist _ (d.2.1 s'), -x, by simpa only [tw π σ _ b] using d.1⟩
    · obtain ⟨c, e, -⟩ := datum_exponent d
      exact (((s_decay L).supercuspidal n π).1 s m c τ.pos (h ▸ Nat.lt_add_of_pos_right τ'.pos) e).elim
  · obtain ⟨σ, b⟩ := ((s_exponents L).twist n π x).1
    have e := tw π σ _ b
    exact supercuspidal_twist L (twist_symm b) ((s_discrete H hpar n σ ((di σ).2 (e ▸ i))).2.2 (by simpa only [e] using noMonodromy_twist _ a))
  · have T := (s_tempered H).2 _ _ _ h τ τ' a b
    exact em T.1 fun π e => (s_sum H hpar _ π (T.2 π e).1).1 _ _ h τ τ' e a b
  · have a := ((sl _ τ).2 x).1.2 a
    have b := ((sl _ τ').2 x).2.2 b
    exact em ((s_langlands L).ex _ _ _ h x τ τ' a b) fun π e => eq (.datum h x ⟨a, b, e⟩ (r _ τ) (r _ τ'))

end GeneralLinearForms.LocalBijection
