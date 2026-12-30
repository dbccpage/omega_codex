import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.LevelRaisingPoint
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
namespace Spot.Family
variable {σ : Spot Th S j} (fam : σ.Family b) (e : σ.Seed) {y : Point σ.Λ}

def IsoAt (𝔶 : Ideal σ.Λ) : Prop := ∀ a₀ γ γ', e.IsRatio a₀ γ → fam.IsTriple e.ψ γ' → σ.eis.Iso 𝔶 e.ψ (e.ρ ∘ γ) γ'

variable (y) in
structure IsNode : Prop where
  above : e.𝔢 ≤ y.ker
  sing : σ.eis.sing ≤ y.ker
  corank : fam.corank y ≤ 2
  t_notMem : ∀ i, fam.f (algebraMap _ _ (fam.P.t i)) ∉ y.ker
  free : ∀ v, ∀ i < j.succ, ¬ σ.coll v i ≤ y.ker.comap σ.π
  order : ∃ a : S.U₀, S.kummerClass a = F.σ ∧ σ.eis.der a (σ.eis.dL a) ∉ y.ker

theorem isNode (H : Imports F Th n) (le : e.𝔢 ≤ y.ker) (free : σ.NoDeep y.ker) (corank : fam.corank y ≤ 2)
    (nodal : σ.eis.Nodal y.ker) (node : y.ker ∈ σ.eis.sing.minimalPrimes) : fam.IsNode e y := by
  obtain ⟨height, -, sq⟩ := NodeAlgebra.node_facts nodal node
  have ⟨_, _, _, pres⟩ := nodal
  have hp := ContinuationLaws.p_mem pres.le
  have sm := pres.smooth
  rw [σ.p_eq] at sq hp sm
  refine ⟨le, node.1.2, corank, fun i m => ?_, fun v i lt h => ?_, ?_⟩
  · exact NodeAlgebra.not_memAt (fam.coord H) hp (i := i) m (sq _ m fun a => Ideal.mem_of_dvd _ (fam.der_const a _) hp)
  · have wild : Wild v.1 := (σ.deep _ (S.mem_primes.1 v.2)).resolve_right fun d => free v d i lt h
    have : v.1.place.locDeg F.G + 2 ≤ 5 := by exact_mod_cast (NodeAlgebra.le_height sm wild lt h).trans_eq height
    have := fam.base.deg_ge _ wild
    have : 0 < (n + 2) ^ 4 := by positivity
    omega
  · obtain ⟨c, hc, -, bar, -⟩ := F.exists_cyc
    obtain ⟨a, ha⟩ := NodeAlgebra.exists_unit (BaseChange₃.hypU_of_full σ.large.toFull) (hc S)
    replace ha : S.kummerClass a = F.σ := funext fun g => (ha g).trans (bar g)
    obtain ⟨u, hu⟩ := fam.toPencil.der_sigma ha
    exact ⟨a, ha, NodeAlgebra.order_two nodal node (c := u) (by
      rw [σ.p_eq]; exact hu.resolve_right (by simpa only [σ.p_eq] using NodeAlgebra.not_dvd_L nodal))⟩

variable {fam e} {σ' : Spot Th T j} {e' : σ'.Seed} {fam' : σ'.Family b}

theorem IsoAt.down (H : Imports F Th n) (U : e.Up e') {h : fam'.A →+* fam.A} [IsLocalHom h] (hP : fam'.P.map h = fam.P)
    (hf : ∀ μ, U.onΛ (fam'.f μ) = fam.f (mapCoeff _ h (push _ (Fld.Lev.lower U.le) μ))) (le : e.𝔢 ≤ y.ker)
    (nodal : σ'.eis.Nodal (y.comap U.onΛ).ker) (iso : fam'.IsoAt e' (y.comap U.onΛ).ker) : fam.IsoAt e y.ker := by
  intro a₀ γ γ' ratio triple
  have := U.isLocalHom
  have : IsLocalHom e.ρ := .of_surjective _ e.onto
  have loc (x : e'.D) (u : IsUnit (U.onD x)) : IsUnit x := by
    obtain ⟨x, rfl⟩ := e'.onto x
    rw [U.onD_ρ] at u
    exact ((u.of_map e.ρ _).of_map U.onX _).map _
  have unit : IsUnit (e'.ψ (σ'.eis.dL (U.unit a₀))) := loc _ (by
    rw [U.onD_ψ]; exact notMem_maximalIdeal.1 ((U.good H (e.good H.one)).2 a₀ (notMem_maximalIdeal.2 ratio.1)))
  obtain ⟨Γ, one, lead⟩ := e'.exists_ratio H.one unit
  have site := e'.site H.one (.inr (NodeAlgebra.generic H e').2) le_rfl
  obtain ⟨Γ', tr⟩ := fam'.toPencil.exists_triple (ψ := e'.ψ)
    (by simp [Eis.plus, Ideal.span_le, Set.insert_subset_iff, site.mapL, site.mapL']) (e'.good H.one)
  have unit' : IsUnit (Γ' (U.unit a₀)) := by
    obtain ⟨c, hc⟩ := tr.mod_p (e'.good H.one)
    exact notMem_maximalIdeal.1 fun m => (Submodule.sub_mem_iff_right _ m).1
      ((maximalIdeal e'.D).mem_of_dvd (hc _) ((e'.smooth H.one).2.1 0)) (c.isUnit.mul unit)
  obtain ⟨c, hc⟩ := triple.unique (e.good H.one) (NodeAlgebra.isTriple_down fam.toPencil fam'.toPencil U.le h
    (fun g => by rw [fam.ρ_eq, fam'.ρ_eq, ← hP, GPt.mat_map]) (fun μ => by rw [RingHom.comp_apply, U.onD_ψ, hf])
    (fun v hv => NodeAlgebra.isUnit_det fam (U.sep v hv)) U.unit (fun a => (U.unit_compatible a).1) U.unit_new (tr.map U.onD) ⟨a₀, unit'.map _⟩)
  have ratio' : e.IsRatio a₀ fun a => U.onX (Γ (U.unit a)) := ⟨ratio.1, fun a => by
    simpa only [map_sub, map_mul, U.map_u H] using NodeAlgebra.map_subsequentParameterIdeal_le H U (Ideal.mem_map_of_mem U.onX (lead (U.unit a)))⟩
  obtain ⟨l, good⟩ := NodeAlgebra.generic H e
  exact NodeAlgebra.iso_map (𝔶' := y.ker) (γ := e'.ρ ∘ Γ) U.onΛ U.onD U.unit site (iso _ Γ Γ' ⟨unit, lead⟩ tr) (σ.p_eq.trans σ'.p_eq.symm)
    (e.site H.one (.inr good) le_rfl) le good U.onD_ψ (o := a₀) (fun m => l m ratio.1) (by simp [one]) unit' (fun _ => U.good H) c
    (fun a => (U.onD_ρ _).trans (NodeAlgebra.ratio_unique H ratio ratio' a)) hc

end Spot.Family
end ArtinAllFields.EisensteinContinuation₃
