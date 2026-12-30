import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.GenericLimitForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.LimitCharacters
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {π : ℕ → Z.Form}
  {S₀ : Set (Place p)} {O : Coef p} {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C]

variable (C) in
theorem exists_jet (h : IsLim B W L π S₀ O) (gen : Fam.Generic B W L π 1) : ∃ J : Jet h.forms ℂ_[p] C, J.IsOne := by
  obtain ⟨e, he⟩ := exists_embSeq L B
  choose i η η' g un' lim par using Par.exists_chars h gen he
  choose Λ Ω mx sph using fun v : B.PrimesAboveP L => exists_line (B.comp v.emb (cen B L π)).toMonoidHom (Par.smooth_cen h _) (i v)
  have pr' (v) := ((Par.prod_eq_cen h he v).and (par v)).mono fun m k => k.1 _ k.2
  have pr (v u) : ∏ j, η v j u = B.comp v.emb (cen B L π) u :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_finset_prod _ fun j _ => lim v j u) tendsto_const_nhds ((pr' v).mono fun _ k => k u)
  have un (v j) (n : j ≠ i v) : Unram (η v j) := fun u k => tendsto_nhds_unique ((lim v j u).congr fun m => un' v m j n u k) tendsto_const_nhds
  have sp (v : B.PrimesAboveP L) (ξ : Fin W.N → v.Kˣ →* ℂ_[p]ˣ) (a : ∀ j ≠ i v, Unram (ξ j)) (b : ∀ u, ∏ j, ξ j u = B.comp v.emb (cen B L π) u) :=
    sph v ℂ_[p] ξ fun j u k => by
      split_ifs with c
      exacts [c ▸ congrArg Units.val ((Fintype.prod_eq_single (i v) fun j n => a j n u k).symm.trans (b u)), congrArg Units.val (a j c u k)]
  have lv (v j u) : Tendsto (fun m => (η' v m j u).1) NatHyperfilter (𝓝 (η v j u).1) := (Units.continuous_val.tendsto _).comp (lim v j u)
  have hl {s : ℕ → ℂ_[p]} {a} (t : Tendsto s NatHyperfilter (𝓝 a)) : ∃ b, Ultra.HasLim s b ∧ algebraMap _ C b = algebraMap ℂ_[p] C a :=
    ⟨_, (Ultra.HasLim.const a).of_sub (tendsto_sub_nhds_zero_iff.2 t), (IsScalarTower.algebraMap_apply ..).symm⟩
  have ls (v g) : Tendsto (fun m => MvPolynomial.aeval (fun x => (η' v m x.1 x.2).1) (Ω v g)) NatHyperfilter (𝓝 (MvPolynomial.aeval (fun x => (η v x.1 x.2).1) (Ω v g))) := by
    simpa only [MvPolynomial.aeval_eq_eval, Function.comp_def] using
      ((Ω v g).continuous_eval.tendsto _).comp (tendsto_pi_nhds.2 fun x : _ × _ => lv v x.1 x.2)
  have pt (y : h.forms.pts) : y = ⟨O.WW.subtype, rfl⟩ := Subtype.ext y.2
  have x₀ : h.forms.pts := ⟨O.WW.subtype, rfl⟩
  refine ⟨{
    toLimit := Par.limit p C x₀ fun y => (pt y).trans (pt x₀).symm
    ι := (algebraMap (Ultra ℂ_[p]) C).comp O.WW.subtype
    η, generic := g, unram := fun v => ⟨_, un v⟩, line := Λ, ω := fun v g => MvPolynomial.aeval (fun x => (η v x.1 x.2).1) (Ω v g)
    e, emb := he, η' := fun _ m v => η' v m, ω' := fun _ m v g => MvPolynomial.aeval (fun x => (η' v m x.1 x.2).1) (Ω v g)
    ϰ := cen B L π, fix := h.isFix_cen
    point := ?_, has := ?_, isSph := ?_, isMax := ?_, par := ?_, trace := ?_, sph := ?_, ϰ_units := ?_, ϰ_p := ?_ }, ?_⟩
  · simpa only [IsPoint, RingHom.comp_apply, norm_algebraMap'] using O.isPoint_ultralimitRing
  · exact fun a s k => ⟨_, k x₀, by rw [pt x₀, RingHom.comp_apply]⟩
  · exact fun v => sp v _ (un v) (pr v)
  · exact fun v k => mx v fun u n => (pr v u).symm.trans (Finset.prod_eq_one fun j _ => k j u n)
  · exact fun _ => eventually_all.2 fun v => (par v).and ((pr' v).mono fun m => sp v _ (un' v m))
  · exact fun v u => hl (tendsto_finset_sum _ fun j _ => lv v j u)
  · exact fun v g => hl (ls v g)
  · intro v u _; rw [← pr, Units.coe_prod, Algebra.algebraMap_self_apply]
  · simp only [← pr, Units.coe_prod, Algebra.algebraMap_self_apply]
  · exact ⟨rfl, fun s a x => by rw [(pt x).trans (pt x₀).symm]; rfl, fun _ => lv, rfl, pr, fun v => ⟨_, fun _ => un' v⟩⟩

theorem Jet.IsOne.takes {h : IsLim B W L π S₀ O} {J : Jet h.forms ℂ_[p] C} (one : J.IsOne) {V : Values B W} (hV : V.Laws) {ν : Ch L}
    (hν : IsFix ν) (hO : ∀ g, (ν g : ℂ_[p]) ∈ O.Br) : J.Takes V ν := fun S _ _ _ => by
  have k : V.HasΘ h.forms ν S := hV.hasΘ_lim h hν hO
  refine ⟨k, fun t => ?_⟩
  obtain ⟨o, val⟩ := k.out _ rfl t
  generalize V.Θ h.forms ν S t = Θ at *
  let y : Pt p O.WW := ⟨O, .id _⟩
  replace o := y.overAt_iff.1 o
  rw [Edge.spec_id] at o
  refine ⟨o, (val.and (far_of_near (y.valAt_of_isOver (C := ℂ_[p]) o))).mono ?_⟩
  rintro n δ - ⟨a, b⟩ ζ _ rfl χ' k S' l c hS
  refine ⟨fun _ _ => 1, 1, by simpa using J.const 1, ?_⟩
  simp only [Units.val_one, one_mul]
  refine (one.has _ _ ⟨_, rfl⟩).2 ⟨_, a ζ ⟨χ', k, l, c⟩ χ' k S' l hS, ?_⟩
  rw [one.cen, one.ι, ← Par.map_val _ O.isPoint_ultralimitRing]
  exact (map_smul (IsScalarTower.toAlgHom ℂ_[p] (Ultra ℂ_[p]) C) ..).trans (congrArg (_ • algebraMap _ C ·) (b ζ))

end ArtinSoluble.L.Multivectors
