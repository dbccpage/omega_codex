import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.Poles
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.AsaiPoles
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Members
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Cuspidal.Mem
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Analytic
variable {K : Type} [Field K] [NumberField K]

theorem cu [Footing] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K)
    (h : LanglandsGroupTheory.Equipped L) (a : LanglandsGroupTheory.IsAbsolute N) (π : CuspidalRep K) (n : π.n ≤ 2) : LFunctionPoles₂.HasIrreducibleParameter Λ π.roots := by
  have : Infinite (Pl K) := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  have s := sat_free (Local.s_lr K (GeneralLinearForms.main.1.2 K).1) π
  obtain ⟨E, hE⟩ := (s_eig K).1 π.form (eventually_cofinite.1 s).toFinset π.roots fun v hv => by simpa using hv
  have e : FormsAsCovers.Statement.params (toReleaseK E) =ᶠ[cofinite] π.roots := (Finset.eventually_cofinite_notMem _).mono hE
  obtain ⟨ρ, c, i⟩ := FormsAsCovers.Close.exists_irreducible (n := π.n) (((FormsAsCovers.Close.represents_low h Θ n (toReleaseK E)).absolute a).2 Λ) (fun β γ x y z => by
    have z' : π.roots =ᶠ[cofinite] β + γ := e.symm.trans (z.mono fun v k => k.2.2)
    have d := (z'.and s).mono fun v k => (show (β v).card + (γ v).card = π.n by rw [← Multiset.card_add]; exact (congrArg _ k.1.symm).trans k.2.1)
    have wb := Footing.low K L Θ h 2 (RankTwo.cover h) β x (d.mono fun v k => by omega)
    have wc := Footing.low K L Θ h 2 (RankTwo.cover h) γ y (d.mono fun v k => by omega)
    have p := (isCuspidalSystem_iff_pairing_eq_one (wb.add wc)).1 (isCuspidalSystem_congr ⟨π.form, s⟩ z')
    rw [pairing_add_left₆ wb wc (wb.add wc), pairing_add_right₅ wb wb wc, pairing_add_right₅ wc wb wc] at p
    have b := mt (pairing_self_eq_zero_iff wb).1 fun k => have ⟨_, k, j⟩ := (k.and z).exists; j.1 k
    have c := mt (pairing_self_eq_zero_iff wc).1 fun k => have ⟨_, k, j⟩ := (k.and z).exists; j.2.1 k
    omega) fun v => by simp [FormsAsCovers.Statement.params]
  exact ⟨_, ρ, ⟨π.pos, i⟩, ModelCorollaries.Statement.Corresponds.congr c e⟩

theorem low [Footing] : Low K := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, Λ, a, s, r⟩ := LFunctionPoles₂.rules LFunctionPoles₂.poleHypothesesForAll (fun _ _ _ _ _ _ _ _ _ _ k _ _ => ⟨LFunctionPoles₂.s_lifts k, LFunctionPoles₂.s_pairs k, LFunctionPoles₂.s_squares k, LFunctionPoles₂.s_adjoint k⟩) K Θ h
  have c := cu Λ h a
  have sa := sat_free (Local.s_lr K (GeneralLinearForms.main.1.2 K).1)
  have cg {γ δ : Sys K} {T} (p : LFunctionPoles₂.IsRepresentedWithPartialPoles Θ γ T) (e : γ =ᶠ[cofinite] δ) : HasPoles δ T := by
    obtain ⟨T', p', -⟩ := r.ex δ (p.1.congr e)
    obtain rfl := s.unique _ _ _ (s.congr _ _ _ p.2.primes (e.mono fun v => congrArg _)) p'.2.primes
    exact hasPoles p'.2
  refine ⟨fun π π' n n' => (r.pairs _ _ (c π n) (c π' n')).imp fun T x => ⟨hasPoles x.1.2, x.2⟩, fun π η n n' => ?_, fun π n => hasPoles (r.adjoint _ (c π n)).2, fun m π n => ⟨?_, fun t Γ l d ρ U e => ?_⟩⟩
  · have e : η.roots =ᶠ[cofinite] fun v => {(η.roots v).prod} := (sa η).mono fun v h => by
      obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (h.1.trans n')
      simp only [hz, Multiset.prod_singleton]
    have t (a : Sys K) : (SatakeSystemBackground.tw a fun v => (η.roots v).prod) =ᶠ[cofinite] fun v => ten (a v) (η.roots v) := e.mono fun v x => by
      beta_reduce; rw [x]; simp [ten, SatakeSystemBackground.tw, Multiset.bind_singleton]
    obtain ⟨T, T', x, y, o⟩ := r.squares π.roots (fun v => (η.roots v).prod) (c π n) ((r.cusp _ (c η (n'.trans_le one_le_two))).congr e)
    exact ⟨T, T', cg x (t _), cg y (t _), o.1, fun u => (o.2 u).trans (eventually_congr ((t π.roots).mono fun v h => by rw [h]; rfl))⟩
  · obtain ⟨t, Γ, -, l, -⟩ := r.group _ (fun i => (π i).n) (fun i => (π i).roots) fun i => ⟨c _ (n i), (sa _).mono fun v h => h.1⟩
    exact ⟨t, Γ, law_iff.2 l⟩
  · exact (orders r (fun i => r.cusp _ (c _ (n i))) l ρ U e).imp fun T x => ⟨hasPoles x.1.2, x.2⟩

end GeneralLinearForms.MainStatements₂.Analytic
