import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace TransportLc
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {h : WeilGroup p} {ε : Constants}
omit [AdeleTopologyProperties K] in
theorem mem_move (g : LG p) : g ∈ CompletionLanglandsSubgroup t ↔ (h, 1) * g * (h, 1)⁻¹ ∈ CompletionLanglandsSubgroup (move h t) := by
  refine (Deligne.WeilGroupSubfields.mem_weil (w := g.1)).trans (.trans (forall_congr' fun x => ?_) (Deligne.WeilGroupSubfields.mem_weil (t := move h t) (w := h * g.1 * h⁻¹)).symm)
  change _ ↔ (h * g.1 * h⁻¹) • h • t x = h • t x
  rw [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff]
theorem moved [Footing] {a a'} {par : Map v t} {par' : Map v (move h t)} (H : Ctx L R a ε par) (H' : Ctx L R a' ε par') (g : CompletionLanglandsSubgroup t) (g' : CompletionLanglandsSubgroup (move h t)) (e : g'.1 = (h, 1) * g.1 * (h, 1)⁻¹)
    (n) (π : Irr v n) : par' π g' = par π g := by
  induction n, π using BijectionDeterminantsTwists.induction L with
  | tempered n π a =>
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    by_cases d : π.Discrete
    · obtain ⟨_, G⟩ := H.built.global.discrete π d
      rw [H.built.global.compatible π _ G, H'.built.global.compatible π _ G]
      obtain ⟨_, _, _, c, rfl⟩ := G
      exact (congrArg _ e).trans ((Deligne.LocalArtinMap₄.lawsAt H.laws t).moved _ (h, 1) g (CuspWhittakerModels.wa H.set (CuspWhittakerModels.eigen c)) (.inl H.set.good))
    obtain ⟨m, m', s, τ, τ', b, c, c'⟩ := ParameterAdditivity.factors L a d
    rw [(H.built.bijection.sum s π τ τ' c c').1 b, (H'.built.bijection.sum s π τ τ' c c').1 b, Pi.add_apply, Pi.add_apply,
      ih m (s ▸ Nat.lt_add_of_pos_right τ'.pos) τ c, ih m' (s ▸ Nat.lt_add_of_pos_left τ.pos) τ' c']
  | twist n π π' x b c =>
    have : WeilGroup.deg g'.1.1 = WeilGroup.deg g.1.1 := by rw [e]; exact add_neg_cancel_comm (WeilGroup.deg h) _
    rw [H.built.bijection.twist π π' x b, H'.built.bijection.twist π π' x b, Pi.mul_apply, Pi.mul_apply, c, nu, nu, this]
  | datum n m m' s π x τ τ' b c d => rw [(BijectionDeterminantsTwists.datum H.built b).2.2, (BijectionDeterminantsTwists.datum H'.built b).2.2, Pi.add_apply, Pi.add_apply, c, d]
end TransportLc

open TransportLc in
theorem c_transport [Footing] : Transport := by
  intro K K' _ _ _ _ p t t' v v' a a' ε par par' e good l l' c
  have := Main.Top.s_Ra_adelesLocallyCompact K
  have f (s) := (Deligne.s_fields K p t).2.1 s v l.artin.1
  refine ⟨?_, fun h s => ?_⟩
  · obtain ⟨ι, d, k⟩ := ArtinMapIndependence.exists_embedding l'.artin.1
    obtain ⟨h, m⟩ := (f _).1 (SolubleGlobalisation.place (ι := ι.comp e.toRingHom) (t := (ι.comp e.toRingHom).comp (algebraMap K (kv v))) (d.comp c) fun _ => rfl)
    exact ⟨h, ι, d, d.comp c, k, fun x => (DFunLike.congr_fun m x).symm⟩
  obtain ⟨R, laws⟩ := Deligne.s_laws
  obtain ⟨L, H⟩ := Ctx.ex good laws l
  obtain ⟨a₁, ha, -⟩ := Deligne.LocalArtinMap₄.exists_artin ((f _).2 ⟨h, rfl⟩)
  obtain ⟨par₁, C, -, k⟩ := s_correspondence K p _ v a₁ ε good ha l.constants
  obtain ⟨w, k⟩ := k K' t' v' a' par' e l'.artin s l'.correspondence
  exact ⟨w ▸ mem_move, fun n π π' g g' b z => (k n π π' ⟨g'.1, w.ge g'.2⟩ g' b rfl).trans (TransportLc.moved H (.of good H.set.std laws ⟨ha, l.constants, C⟩) g _ z n π)⟩

end GeneralLinearForms.LocalBijection
