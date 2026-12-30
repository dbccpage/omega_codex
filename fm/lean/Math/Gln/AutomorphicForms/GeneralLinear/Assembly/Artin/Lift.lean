import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Parameter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem liftsAtInfinityImplication_holds : LiftsAtInfinityImplication := by
  intro nm F K _ _ i b s f hf m r Y hY τ l l' hl hl' ζ U hU
  have H := exact_transfers_aux_one K
  have sat : ∀ j, ∀ᶠ v in cofinite, Sat v (f j).φ (FunctorialLifts₂.sat (f j) v) := fun j => (hf j).mono fun v h => FunctorialLifts₂.HasSatakeParameterAt.sat h
  choose ρ hρ using fun j => exists_param_hasEig_of_form F i b (f j) (sat j)
  choose L hL eL using fun j => H.2.2.2.1 (f j) _ (sat j)
  let π : F.sub K →ₜ* UnitaryGroupProduct fun j => (f j).n :=
    ⟨⟨⟨fun g j => ρ j g, funext fun j => map_one _⟩, fun x y => funext fun j => map_mul _ x y⟩, continuous_pi fun j => (ρ j).continuous⟩
  let u : Pl K → F.sub K := fun v => if h : ∃ u, F.Frob K v u then h.choose else 1
  have hu : ∀ᶠ v in cofinite, F.Frob K v (u v) := (F.exK K).mono fun v h => by
    simp only [u, dif_pos h]
    exact h.choose_spec
  have all := eventually_all.2 hρ
  have hr : HasEig (F.Frob K) (r.comp π) fun v => (r (π (u v))).val.charpoly.roots :=
    (hu.and all).mono fun v ⟨p, q⟩ g hg => lift_roots r fun j => (q j g hg).trans (q j _ p).symm
  obtain ⟨L', hL', e'⟩ := H.2.2.1 Y (fun v => (r (π (u v))).val.charpoly.roots) (by
    filter_upwards [hY, hu, all, eventually_all.2 sat] with v h1 h2 h3 h4
    exact h1 _ fun j => (h3 j _ h2).symm ▸ h4 j)
  obtain ⟨c, hc⟩ := nm F K i b
  obtain ⟨g, rfl⟩ := (c.surjective.comp QuotientGroup.mk_surjective) τ
  let x : F.sub K := ⟨g⁻¹ * F.ι (toWeil (expUnit₃ ζ)) * g, by simpa only [inv_inv] using F.conj_mem K g⁻¹ (expUnit₃ ζ)⟩
  rw [e' _ _ hl']
  refine (lift_roots r (U' := π x) fun j => ?_).trans (hc _ _ _ _ hr hL' g ζ x rfl)
  rw [hU, eL j _ _ (hl j)]
  exact (hc _ _ _ _ (hρ j) (hL j) g ζ x rfl).symm

end GeneralLinearForms.LanglandsGroupStatements
