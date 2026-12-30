import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.ArtinCuspidality

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical Pointwise

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted ModelCorollaries.Statement
open GeneralLinearForms.MainTheorems₃ (isFr eq_top)

theorem cuspidal {K : Type} [Field K] [NumberField K] (co : Link.Corollaries K) (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N]
    (d : ℕ) (r : Gal(N/K) →* UnitaryMatrixGroup₂ d) (Y : RealIsobaricSum K) (γ : Sys K) (hY : Has Y γ) (fit : ∀ᶠ v in cofinite, Fits r v (γ v))
    (irr : LanglandsGroupStatements.IsIrreducible fun σ => Unitary.toUnits (r σ)) (hd : 0 < d) : Y.r = 1 := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, C, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨⟨Λ⟩, g⟩ := co.group L Θ Z C h a
  obtain ⟨⟨φ, p⟩, g⟩ := (g Λ).2.2 0 Fin.elim0 N
  let ρ : LGroup (E := K) Fin.elim0 N →ₜ* GL (Fin d) ℂ := .comp ⟨Unitary.toUnits.comp r, continuous_of_discreteTopology⟩ (.snd ..)
  have f := eventually_cofinite.1 hY.2
  have : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, v ∉ f.toFinset → (∀ i, Sat v (Y.f i).φ (b i)) ∧ γ v = ∑ i, b i := fun v => by
    by_cases s : Y.HasIsobaricSatakeParameters v (γ v)
    · exact s.imp fun b e _ => ⟨e.1, by simpa [hY.1 _] using e.2⟩
    · exact ⟨0, fun n => absurd (f.mem_toFinset.2 s) n⟩
  choose b hb using this
  choose x _ hx using fun i => Best.eigenform (Y.f i) f.toFinset (b · i) fun w hw => (hb w hw).1 i
  let l : Multiset (CuspFormAnyRank K) := Finset.univ.val.map fun i => ⟨_, Nat.succ_pos _, (x i).2⟩
  have e : ∀ᶠ v in cofinite, ∀ c, IsClass v c → (ρ c).val.charpoly.roots = l.bind (·.params v) := by
    filter_upwards [fit, f.toFinset.eventually_cofinite_notMem] with v fv hv c k
    obtain ⟨Q, e, s⟩ := isFr k.2
    refine ((fv Q e _).2 s).trans ((hb v hv).2.trans ?_)
    rw [Multiset.bind_map]
    exact (Multiset.bind_congr fun i _ => hx i v hv).symm
  have rk : (l.map CuspFormAnyRank.n).sum = d := by
    obtain ⟨v, ⟨⟨u, hu⟩, k⟩, e⟩ := (p.2.and e).exists
    rw [← uni_card (r (φ u).2), show (r (φ u).2).val.charpoly.roots = _ from e _ (k u hu), Multiset.card_bind]
    exact congrArg _ (Multiset.map_congr rfl fun c _ => by simp [CuspFormAnyRank.params])
  have top := eq_top ((MonoidHom.snd ..).comp φ.toMonoidHom).range (p.2.mono fun v ⟨⟨u, hu⟩, k⟩ => ⟨_, ⟨u, rfl⟩, (k u hu).2⟩)
  simpa [l] using (((g φ p).1 d ρ).2 l ⟨rk, e⟩).2 ⟨hd, fun V s => irr V fun σ => by
    obtain ⟨u, rfl⟩ := MonoidHom.range_eq_top.1 top σ
    exact s u⟩

end GeneralLinearForms.GoodFieldModel
