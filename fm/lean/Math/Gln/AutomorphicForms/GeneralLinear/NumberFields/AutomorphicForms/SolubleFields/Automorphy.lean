import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ParameterProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseHypotheses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ExponentLists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.CuspFormExponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.GammaShifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Level
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DeepTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble GeneralLinearForms.Main.Top GeneralLinearForms.Descent
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.Twisted (eW)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight entrySums)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsEntireFiniteOrderInStrips)
open GeneralLinearForms.DeepCharacters (IsPlacesOverModulus dc)
open GeneralLinearForms.Arcs (FarRight)
open Module (finrank)
open Twist

theorem s_automorphic [Footing] (Z : Scene) (k : Type) [Field k] [NumberField k] : St_automorphic Z k := by
  intro tc r b rd
  have : AdeleTopologyProperties k := s_Ra_adelesLocallyCompact k
  obtain ⟨E⟩ := s_setting k
  obtain ⟨M₀, M0, lev⟩ := s_level Z k E r b rd
  obtain ⟨two, low, Rb, -, cb⟩ := rd
  have ring := (Z.rules.ring k).1
  obtain ⟨_, tm⟩ := ring.tm b Rb
  obtain ⟨B, un⟩ := s_ArchimedeanConverse_St_unB k
  obtain ⟨M, T, S, dv, xT, xS, o, sub⟩ := sets (insert E.u (B ∪ (eventually_cofinite.1 (cb.and tm)).toFinset)) M0
  have circ : ∀ v ∉ S, (b v).card = r + 1 ∧ ∀ z ∈ b v, ‖z‖ = 1 := fun v hv => by
    by_contra c
    exact hv (sub (Finset.mem_insert_of_mem (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 fun x => c ⟨x.1, x.2.2⟩))))
  have uS : E.u ∈ S := sub (Finset.mem_insert_self ..)
  obtain ⟨j, j2, ω, lev⟩ := lev M T dv xT
  obtain ⟨χ, hχ⟩ := EpsilonFactors₂.s_lift.1 M j xT.1 j2
  have rk := smoothVectors_dirichletCharacter xS (by omega) hχ
  have rq := smoothVectors_dirichletCharacter xT (by omega) hχ
  have res : (dc χ : Pl k → ℂ) = characterBaseChange k (dc χ : Pl ℚ → ℂ) := Proofs₂.QuadraticPoleOrdersProof.dc_eq_resC_dc numberFieldPlaces_aux_holds χ
  obtain ⟨φ, hφ⟩ := (Z.tied.rep k (tw b (dc χ))).1 (NoTransfers.tw_eq b _ ▸ ring.tn _ _ (Z.rules.low k S _ 1 one_le_two rk) Rb)
  obtain ⟨-, l, hl, -⟩ := s_lists Z k tc φ _ hφ
  replace hl := (hl l).2 rfl
  have cl := card_lists hφ hl (n := r + 1) (cb.mono fun v hv => by simpa [tw] using hv)
  let D : Data E r := ⟨two, M ^ (2 * j * (r + 1)), S, ex_pow xS (by positivity), uS,
    ⟨un.1, fun d hd u hu => un.2 d hd u fun c => hu (sub (Finset.mem_insert_of_mem (Finset.mem_union_left _ c)))⟩, tw b (dc χ),
    fun v hv => ⟨by simpa [tw] using (circ v hv).1, fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      simp [(circ v hv).2 y hy, norm_heckeCharacter_eq_one rk v hv]⟩,
    fun w => ((l w.embedding).map en).toList, fun w => by simp [cl]⟩
  obtain ⟨C, C0, deep⟩ := s_deep Z.core M T j χ ((r + 1) * r * finrank ℚ k) ω xT j2 hχ
  refine weaklyAutomorphic_of_twist rk (s_converse D ⟨I ^ (Fintype.card (InfinitePlace k) * ((r + 1) * r)) * C, mul_ne_zero (pow_ne_zero _ I_ne_zero) C0, fun f τ fn ts => ?_⟩)
  have par := ts.2.2
  have cτ : ∀ v ∉ S, (τ v).card = r ∧ ∀ z ∈ τ v, ‖z‖ = 1 := fun v hv =>
    have s := par v fun c => hv (Finset.mem_singleton.1 c ▸ uS)
    ⟨s.1.trans fn, unr k f v _ s⟩
  have cp : ∀ v ∉ S, (pair b τ v).card = (r + 1) * r ∧ ∀ z ∈ pair b τ v, ‖z‖ = 1 := fun v hv => by
    have := circ_pair (circ v hv).2 (cτ v hv).2
    rwa [(circ v hv).1, (cτ v hv).1] at this
  obtain ⟨ψ, hψ⟩ := (Z.tied.rep k τ).1 (low _ τ ⟨f, fn, par⟩)
  obtain ⟨-, l', hl', -, int⟩ := s_lists Z k tc ψ _ hψ
  replace hl' := (hl' l').2 rfl
  have cl' := card_lists hψ hl' ((ev_notMem S).mono fun v hv => (cτ v hv).1)
  have eY : D.Y f = ∑ w : InfinitePlace k, (sums (l w.embedding) (l' w.embedding)).map en := Finset.sum_congr rfl fun w _ => by
    rw [map_en_sums (int _).2, descentParameterListMatch_holds Z k E ψ f _ τ l' w par hψ hl', Multiset.coe_toList]
  have cY : (D.Y f).card = Fintype.card (InfinitePlace k) * ((r + 1) * r) := by simp [eY, Multiset.card_sum, sums, cl, cl']
  have im : ∀ x ∈ D.Y f, x.2.re = 0 := fun x hx => by
    obtain ⟨w, -, hx⟩ := Multiset.mem_sum.1 (eY ▸ hx)
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    simp [en]
  obtain ⟨N, ε, eqn⟩ := (s_gamma Z k).eqn tc _ _ _ (traceFrobenius_mul_pair hφ hψ) (lists_mul hl hl')
  rw [← eY, pair_tw, res, (api ℚ).congr _ (tw (inductionToRat (pair b τ)) (dc χ)) ((ev_notMem T).mono fun p hp => ind_tw _ (norm_heckeCharacter_eq_one rq p hp))] at eqn
  obtain ⟨⟨Y, sh⟩, det⟩ := lev f τ fn ts
  have rank : Y.rank = (r + 1) * r * finrank ℚ k := by
    obtain ⟨P, hP⟩ := NoTransfers.ind_card k
    obtain ⟨p, -, h1, h2⟩ := ((degs ℚ).inf.and_eventually ((ev_notMem P).and (ev_notMem T))).exists
    rw [← (Local.LocalInverseRoots.sat (unr ℚ) sh.1 (sh.2.1 p h2)).2.1, (hP p h1 _ _ fun w hw => cp w fun c => h2 (hw ▸ (o w).1 c)).1]
  obtain ⟨Λ, fo, ⟨σ, right⟩, fe⟩ := deep Y _ _ N ε _ sh rank det eqn (re_shifts im)
  obtain ⟨Λ', fo', h⟩ := divide (L := PartialEulerProduct₂ S (pair D.b τ)) (fun s => (s_gamma Z k).fac _ s im) fo ⟨max σ 2, fun s hs => by
    beta_reduce
    rw [right s (max_lt_iff.1 hs).1, partialL_tw_indQ o (fun v hv => ⟨(cp v hv).1, res ▸ norm_heckeCharacter_eq_one rk v hv, (cp v hv).2⟩) (max_lt_iff.1 hs).2, ← res, ← pair_tw]⟩ fe
  refine ⟨Λ', fo', h.imp fun _ h s hs => ⟨(h s hs).1, ?_⟩⟩
  rw [(h s hs).2, cY, Data.dual, partialL_conj]
  congr 2
  rw [Nat.cast_pow, ← natCast_cpow_natCast_mul]
  congr 1; push_cast; ring

end GeneralLinearForms.OneLevel
