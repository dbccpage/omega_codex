import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.GenericLimitForm
namespace ArtinSoluble.L.Multivectors
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p}

theorem IsPar.perm {K : PField p} [FiniteDimensional ℚ_[p] K] {N π e} {η : Fin N → Kˣ →* ℂ_[p]ˣ} (h : IsPar B π e η) (σ : Equiv.Perm (Fin N)) :
    IsPar B π e fun i => η (σ i) where
  smooth _ := h.smooth _
  ram _ r := (h.ram _ r).imp (fun g _ _ n => g _ _ (σ.injective.ne n)) fun u _ n => u _ (σ.injective.ne n)
  euler u a b := by rw [h.euler u a b, Finset.prod_filter, Finset.prod_filter, ← Equiv.prod_comp σ]
  cen := h.cen.imp fun _ k => ⟨k.1, fun u => by rw [k.2, ← Equiv.prod_comp σ]⟩

variable [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {π : ℕ → Z.Form} {S₀ : Set (Place p)} {O : Coef p} {C : Type}
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C]

theorem Jet.IsOne.perm {h : IsLim B W L π S₀ O} {J : Jet h.forms ℂ_[p] C} (one : J.IsOne) (σ : B.PrimesAboveP L → Equiv.Perm (Fin W.N)) :
    ∃ J' : Jet h.forms ℂ_[p] C, J'.IsOne ∧ ∀ v i, J'.η v i = J.η v (σ v i) := by
  have x₀ : h.forms.pts := ⟨O.WW.subtype, rfl⟩
  have ex (v) : ∃ i, ∀ x m, ∀ j ≠ i, Unram (J.η' x m v (σ v j)) :=
    ((σ v).surjective.exists.1 (one.unram v)).imp fun _ u x m _ n => u x m _ ((σ v).injective.ne n)
  choose i un' using ex
  choose Λ Ω mx sph using fun v : B.PrimesAboveP L => exists_line (B.comp v.emb (Fam.cen B L π)).toMonoidHom (Par.smooth_cen h _) (i v)
  have pr (v u) : ∏ j, J.η v (σ v j) u = B.comp v.emb (Fam.cen B L π) u := (Equiv.prod_comp (σ v) (J.η v · u)).trans (one.prod v u)
  have un (v j) (n : j ≠ i v) : Unram (J.η v (σ v j)) := fun u k => Units.ext <|
    tendsto_nhds_unique ((one.lim x₀ v _ u).congr fun m => congrArg Units.val (un' v _ m j n u k)) tendsto_const_nhds
  have sp (v : B.PrimesAboveP L) (ξ : Fin W.N → v.Kˣ →* ℂ_[p]ˣ) (a : ∀ j ≠ i v, Unram (ξ j)) (b : ∀ u, ∏ j, ξ j u = B.comp v.emb (Fam.cen B L π) u) :=
    sph v ℂ_[p] ξ fun j u k => by
      split_ifs with c
      exacts [c ▸ congrArg Units.val ((Fintype.prod_eq_single (i v) fun j n => a j n u k).symm.trans (b u)), congrArg Units.val (a j c u k)]
  refine ⟨{ J with
    η := fun v i => J.η v (σ v i), η' := fun x m v i => J.η' x m v (σ v i), line := Λ
    ω := fun v g => MvPolynomial.aeval (fun a => (J.η v (σ v a.1) a.2).1) (Ω v g)
    ω' := fun x m v g => MvPolynomial.aeval (fun a => (J.η' x m v (σ v a.1) a.2).1) (Ω v g)
    generic := fun v _ _ n => J.generic v _ _ ((σ v).injective.ne n), unram := fun v => ⟨_, un v⟩
    isSph := ?_, isMax := ?_, par := ?_, trace := ?_, sph := ?_, ϰ_units := ?_, ϰ_p := ?_ },
    ⟨one.ι, one.has, fun x v _ => one.lim x v _, one.cen, pr, fun v => ⟨_, un' v⟩⟩, fun _ _ => rfl⟩
  · exact fun v => sp v _ (un v) (pr v)
  · exact fun v k => mx v fun u n => (pr v u).symm.trans (Finset.prod_eq_one fun j _ => k j u n)
  · refine fun x => eventually_all.2 fun v => ?_
    filter_upwards [J.par x, Par.prod_eq_cen h J.emb v] with m a b
    exact ⟨(a v).1.perm _, sp v _ (un' v x m) (b _ ((a v).1.perm _))⟩
  · intro v u
    have e (ξ : Fin W.N → v.Kˣ →* ℂ_[p]ˣ) := Equiv.sum_comp (σ v) fun i => (ξ i u).1
    simpa only [e] using J.trace v u
  · refine fun v g => (one.has _ _ x₀).2 ⟨_, (Ultra.HasLim.const _).of_sub (tendsto_sub_nhds_zero_iff.2 ?_), (IsScalarTower.algebraMap_apply ..).symm⟩
    simpa only [MvPolynomial.aeval_eq_eval, Function.comp_def] using
      ((Ω v g).continuous_eval.tendsto _).comp (tendsto_pi_nhds.2 fun a : _ × _ => one.lim x₀ v (σ v a.1) a.2)
  · intro v u _; rw [one.cen, ← pr, Units.coe_prod, Algebra.algebraMap_self_apply]
  · simp only [one.cen, ← pr, Units.coe_prod, Algebra.algebraMap_self_apply]

end ArtinSoluble.L.Multivectors
