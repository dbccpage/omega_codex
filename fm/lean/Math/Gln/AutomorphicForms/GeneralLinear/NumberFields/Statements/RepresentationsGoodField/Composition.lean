import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Forms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.LocalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.ConductorRootNumber
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.ShiftedSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.RiemannHypothesis
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.RamanujanSelberg
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.CuspidalLifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.MaassArtinType
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Reciprocity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link
namespace GeneralLinearForms.MainStatements₂.GoodField₂
variable {K : Type} [Field K] [NumberField K]

theorem formProperties_of_good [Footing] (g : Good K) : GoodFieldProperties K := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨⟨-, -, -, -, h⟩, R, A, -, h'⟩ := Footing.fields
  obtain ⟨G, M⟩ := h K g
  obtain ⟨l, -⟩ := h' K g
  have fo := s_form K
  have fa := Factor.core fo
  have lv := Level.core fo fa M.product.1 (GodementJacquetLocalFactors.epsilon K (EpsilonFactors₂.s_eps K (EpsilonFactors₂.base_of (Link.G.ur G.ramanujan.1) G.riemann.2.1))) G.systems M.product.2.2
  obtain ⟨⟨j⟩, B⟩ := M.reciprocity.2 2
  have sh := Shift.core fo lv (B j).members
  have su := Sum.core fo fa lv sh G.systems M.poles
  exact ⟨fo, lv, sh, su, Lifts.core su lv G.systems G.functoriality.1 G.ramanujan.1.2.2.1,
    Riemann.completed su G.riemann.2.1 M.product.2.2 (l.conductor R l.parameters.1) M.completions.2⟩

theorem rules (G : Fields.GlobalAt K) : LFunctionPoles₂.Rules (K := K) IsWeaklyAutomorphic (fun a => ∃ (f : Form K) (S : Finset (Pl K)), Par f S a) LFunctionPoles₂.Complete := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, Λ, a, s, r⟩ := LFunctionPoles₂.rules LFunctionPoles₂.poleHypothesesForAll (fun _ _ _ _ _ _ _ _ _ _ k _ _ => ⟨LFunctionPoles₂.s_lifts k, LFunctionPoles₂.s_pairs k, LFunctionPoles₂.s_squares k, LFunctionPoles₂.s_adjoint k⟩) K Θ h
  obtain ⟨fw, wa, -⟩ := G.covers
  refine r.mono s (fun γ => (wa L Θ h γ).symm) (fun c ⟨f, S, hf⟩ => ?_) (fun γ T ⟨e, P⟩ => ?_) fun _ _ => And.left
  · obtain ⟨E, hE⟩ := (s_eig K).1 f S c hf
    obtain ⟨ρ, e, irr⟩ := ModelCorollaries.Statement.Forward.exists_rep Λ fw h a ⟨f.n, f.pos, toReleaseK E⟩
    exact ⟨_, ρ, irr, e.congr (S.eventually_cofinite_notMem.mono fun v hv => hE v hv)⟩
  · have wa := (wa L Θ h γ).1 e
    obtain ⟨Y, h, -⟩ := G.systems.full γ wa
    obtain ⟨L, hL, -⟩ := (Main.Top.exact_transfers_aux_one K).2.2.1 Y γ h.2
    obtain ⟨T', W⟩ := G.riemann.2.1 γ L wa hL
    have e : ∀ v ∉ (eventually_cofinite.1 h.2).toFinset, lr γ v = γ v := fun v k => (G.systems.sat Y γ h).2 v _ (by simpa using k)
    obtain ⟨f, F, o⟩ := P.order _ fun v k => e v k ▸ W.1 v
    obtain rfl : T = T' := Multiset.ext.2 fun u => by
      have := (o u).symm.trans (LFunctionPoles₂.CompleteLFunctionPoles.order W u (F.2 _ (by simp)) fun s hs => (F.1 s hs).congr_fun fun v => by rw [LFunctionPoles₂.CompleteLFunctionPoles.factor_eq, e _ v.2])
      simpa using this
    exact ⟨P, wa, L, hL, W⟩

def St_artin : Prop := AllGood fun F _ _ => GoodFieldProperties F → Riemann F → ∀ r : Artin F, ∃! P, r.Gives P

theorem glue [Footing] (st : St_stage) (me : St_mem) (pw : St_powers) (gr : St_group) (pl : St_places) (tr : St_transfers) (va : St_variety) (ar : St_artin) : GoodResult := by
  obtain ⟨⟨-, ⟨la, -⟩, gq, gi, h⟩, R, A, ⟨le, -, qu⟩, h'⟩ := Footing.fields
  obtain ⟨T⟩ := st
  let S : Scene := ⟨T, fun _ _ _ => formProperties_of_good, fun F _ _ g => (pw T F g (me F g).1).1⟩
  have ri : AllGood Riemann := fun F _ _ g => Riemann.core (formProperties_of_good g).level (formProperties_of_good g).sum (formProperties_of_good g).completed (rules (h F g).1)
  have ar (F : Type) [Field F] [NumberField F] (g : Good F) := ar F g (formProperties_of_good g) (ri F g)
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  refine ⟨⟨gq, gi⟩, ⟨S.L, fun F _ _ g => ⟨(gr S F g).bijection, fun ε p _ v P => (pl S (gr S) F g P).2 ε p v, fun P => (pl S (gr S) F g P).1, tr S (gr S) F g⟩⟩, fun F _ _ g => ?_,
    ⟨GeneralLinearForms.main.1.1, la⟩, Maass.quarter (formProperties_of_good gq).sum (fun r => (ar ℚ gq r).exists) ((h' ℚ gq).1.constants.2.2.2 R (h' ℚ gq).1.parameters.1) qu,
    Maass.least (formProperties_of_good gq).sum (fun r => (ar ℚ gq r).exists) le⟩
  obtain ⟨G, M⟩ := h F g
  obtain ⟨l, a⟩ := h' F g
  have k := formProperties_of_good g
  have bd (f : Form F) : f.Bounds := (G.ramanujan.1.1 f).2.2.2
  have B := M.reciprocity.2
  have re (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) := Recip.reciprocity k.level k.shift k.form bd (ri F g) ((B ℓ).2 j)
  obtain ⟨j⟩ := (B 2).1
  exact ⟨k.sum.foundations, ⟨Lifts.ramanujan k.form k.level k.sum (KunzeStein.plain_of KunzeStein.formItself F G.ramanujan.1.1) bd
      fun γ v w => have ⟨p, t, o⟩ := l.places v; (l.parameters.1.factor p t v γ w o).1, G.ramanujan.1.2.1⟩, ri F g,
    fun E _ _ _ e => Extension.core k.sum (formProperties_of_good e).sum k.level (formProperties_of_good e).level G.systems (h E e).1.systems k.lifts (formProperties_of_good e).lifts (a.transfers E e).2
      (fun f δ x => have ⟨Y, γ, y, _⟩ := l.asai.1 E f δ x (.inl e); ⟨Y, γ, y⟩)
      (fun c n o f δ s x u => have ⟨Y, γ, y, _⟩ := l.asai.2 E c n o f δ s x (.inl e) u; ⟨Y, γ, y⟩) ((me F g).2.2 E e),
    ar F g, fun ℓ _ => ⟨(B ℓ).1, re ℓ⟩, Recip.algebraicity k.level k.shift bd ((B 2).2 j) (re 2),
    ⟨k.lifts, Cusps.core k.sum G.systems k.level k.lifts (pw T F g (me F g).1).2 (me F g).2.1⟩,
    Sato.core k.level k.sum k.lifts (rules G) G.satoTate.1 G.satoTate.2,
    Maass.artinType k.form k.level k.sum (fun r => (ar F g r).exists) l.artin.2.1, va F g k.sum⟩

end GeneralLinearForms.MainStatements₂.GoodField₂
