import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.LocalComponentModel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.ParameterProperties
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers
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
open GeneralLinearForms.Pairs (whittakerModel)
open GeneralLinearForms.Pairs.Locality (bar bar_eigen)
open GeneralLinearForms.Main.Top
namespace CuspWhittakerModels
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p}

theorem roots_of {F : LG p → ℂ} {φ : CompletionLanglandsSubgroup t → ℂ} {β} (h : HasArtinLFactor t v F β) (e : ∀ g : CompletionLanglandsSubgroup t, F g = φ g) : Roots v φ β := by
  refine ⟨h.1, fun g hg j hj => (setAverage_congr_fun ?_ (.of_forall fun τ hτ => ?_)).trans (h.2 g hg j hj)⟩
  · exact ((Uniq.isOpen_embeddingStabilizer t).preimage (by fun_prop : Continuous fun τ : WeilGroup.inertia p => ((τ.1, 1) : LG p))).measurableSet
  · exact (Subtype.val_injective.extend_apply φ 0 ⟨_, mul_mem hg hτ⟩).trans (e _).symm
theorem has {f : Form K} (h : Eigen f) : Has ⟨1, fun _ => f, 0⟩ (FunctorialLifts₂.sat f) := EpsilonFactors₂.ind.has_one (h.mono fun _ m => FunctorialLifts₂.HasSatakeParameterAt.sat m)
theorem sat_eq {f : Form K} {γ : Sys K} (h : ∀ᶠ u in cofinite, Sat u f.φ (γ u)) : γ =ᶠ[cofinite] FunctorialLifts₂.sat f :=
  h.mono fun u s => satake_uniqueness K f u _ _ s (FunctorialLifts₂.HasSatakeParameterAt.sat ⟨_, s⟩)

variable [AdeleTopologyProperties K] {L : Place v} {R : Family} (H : Setting t L R) {f f' : Form K}
include H
theorem wa [Footing] (h : Eigen f) : IsWeaklyAutomorphic (FunctorialLifts₂.sat f) := ((s_rules H).premises.2.2.2.1.1.2.1.sat _ _ (has h)).1
theorem par_bar [Footing] (h : Eigen f) (g : CompletionLanglandsSubgroup t) : R t (FunctorialLifts₂.sat (bar f)) g = conj (R t (FunctorialLifts₂.sat f) g) := by
  have r := (s_rules H).bar _ (wa H h)
  rw [← r.2, (s_rules H).congr _ _ g r.1 (sat_eq (f := bar f) (h.mono fun u m => Proofs₂.ConjugateCuspForms.sat_conj u _ _ (FunctorialLifts₂.HasSatakeParameterAt.sat m)))]
theorem par_twist [Footing] (h : Eigen f) {y : ℝ} {χ} (hχ : RankinSelbergDefinitions.IsChar χ) (e : ∀ u, RankinSelbergDefinitions.IsUnramifiedWithValueAt χ u (qs u (y * I))) (g : CompletionLanglandsSubgroup t) :
    R t (FunctorialLifts₂.sat (EpsilonFactors₂.DeepTwists.twistForm f hχ)) g = nu (y * I) g * R t (FunctorialLifts₂.sat f) g := by
  have r := (s_rules H).norm y
  have m := H.recAt.mul _ _ (wa H h) r.1
  rw [← r.2, mul_comm, ← m.2 p t g g.2, (s_rules H).congr _ _ g m.1 (sat_eq (f := EpsilonFactors₂.DeepTwists.twistForm f hχ) (h.mono fun u m => ?_))]
  simpa [ten, ch, Multiset.bind_singleton] using (s_IwahoriForms_St_twF K _ _ χ hχ).2 u _ _ (FunctorialLifts₂.HasSatakeParameterAt.sat m) (e u)

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {π : Representation ℂ (GLv v f.n) V} {π' : Representation ℂ (GLv v f'.n) V'} {i i'}
theorem exists_model [Footing] (c : IsComponent f π i) : ∃ (M : Model t L f.n) (Λ : Module.Dual ℂ V), Set.BijOn (coef π Λ) Set.univ M.W ∧ M.φ = fun g : CompletionLanglandsSubgroup t => R t (FunctorialLifts₂.sat f) g :=
  let ⟨A, Λ, h⟩ := exists_space c H.std (s_rules H).premises
  ⟨⟨A, _, by simpa [RealIsobaricSum.rank] using H.recAt.char p t _ _ (has (eigen c))⟩, Λ, h, rfl⟩
theorem exists_mem [Footing] (c : IsComponent f π i) : ∃ M ∈ cuspModels t L R f.n, (M.φ = fun g : CompletionLanglandsSubgroup t => R t (FunctorialLifts₂.sat f) g) ∧ ↑M.W = whittakerModel π L.ψ :=
  let ⟨M, Λ, h, e⟩ := exists_model H c
  ⟨M, ⟨⟨⟨V, π, GodementJacquetLocalFactors.Model.adm c⟩, f.pos, c.irr⟩, _, ⟨_, _, i, c, rfl⟩, ⟨Λ, h⟩, e⟩, e, eq_model c H.std h⟩
theorem equation [Footing] (le : f'.n ≤ f.n) (c : IsComponent f π i) (c' : IsComponent f' π' i') : ∃ (w : ℂ) (a : ℕ), ‖w‖ = 1 ∧
    HasFactors L.μ L.ψ L.ϖ le (rankinSelbergData (whittakerModel π L.ψ) (whittakerModel π' L.ψ⁻¹)) (lr (Pairs.product f f') v) fun s => w * ((q v ^ a : ℝ) : ℂ) ^ (1 / 2 - s) := by
  have P := (s_rules H).premises
  obtain ⟨⟨Y, hY⟩, F⟩ := Pairs.factors K P f f' le (eigen c) (eigen c')
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨e, he, F⟩ := F Y D v _ _ _ V V' π π' i i' hY hD H.std L.unif c c'
  obtain ⟨d, hd, -⟩ := P.2.2.2.1.2.1.dif
  obtain ⟨-, _, _, -, G⟩ := Footing.fields
  obtain ⟨a, ha, -⟩ := (G K H.good).2.conductors R H.recAt Y _ hY
  refine ⟨e ^ (f.n - 1) * EpsilonFactors₂.root Y v, a v + d v * Y.rank, ?_, by simpa only [Pairs.epsilon, ha, hd D hD, zpow_natCast, pow_add, pow_mul, mul_assoc] using F⟩
  obtain ⟨x, hx⟩ := GodementJacquetLocalFactors.Model.exists_ne c'.irr
  have e2 : e * e = 1 := smul_left_injective ℂ hx (by simpa [he, smul_smul] using (DFunLike.congr_fun (π'.map_mul (-1) (-1)) x).symm)
  have e1 : ‖e‖ = 1 := by rcases mul_self_eq_one_iff.1 e2 with h | h <;> simp [h]
  rw [norm_mul, norm_pow, e1, one_pow, one_mul, EpsilonFactors₂.root, norm_prod]
  exact Finset.prod_eq_one fun j _ => ((P.2.2.2.1.2.1.loc _ v (LocalInverseRoots.eigen hY j) _ _ _).2 ⟨rfl, rfl⟩).2.1
end CuspWhittakerModels

open CuspWhittakerModels in
theorem s_cusp [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) : St_cusp t L R := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n m le M ⟨π, _, ⟨φ, hφ, i, c, rfl⟩, ⟨Λ, h⟩, e⟩ M' ⟨π', _, ⟨φ', hφ', i', c', rfl⟩, ⟨Λ', h'⟩, e'⟩
    obtain ⟨w, a, w1, F⟩ := equation H le c (Pairs.Injective.component c' (eigen c'))
    have mul := H.recAt.mul _ _ (wa H (eigen c)) (wa H (bar_eigen (eigen c')))
    have r : Roots v (M.φ * star M'.φ) _ := roots_of (H.recAt.factor p t v _ mul.1 H.place) fun g => by rw [mul.2 p t g g.2, par_bar H (eigen c'), e, e']; rfl
    refine ⟨_, w, a, r, w1, ((s_roots H.place).roots _ _ _ (M.char.mul M'.char.star) r).1, ?_⟩
    rw [Space.pairData, eq_model c H.std h, show {W | star W ∈ M'.W} = whittakerModel (Pairs.Injective.conjRep π'.ρ) L.ψ⁻¹ from Set.ext fun W => ?_]
    · exact F
    rw [Pairs.Injective.mem_conj, ← eq_model c' H.std h']
    exact ⟨fun m => ⟨_, m, (star_star W).symm⟩, fun ⟨W', m, z⟩ => by rwa [z, Set.mem_ofPred_eq, show star (fun g => conj (W' g)) = W' from star_star W']⟩
  · rintro n M ⟨π, _, ⟨φ, hφ, i, c, rfl⟩, ⟨Λ, h⟩, e⟩
    rw [e, eq_model c H.std h]
    refine ⟨?_, fun y => ?_⟩
    · obtain ⟨M', m, a, b⟩ := exists_mem H (Pairs.Injective.component c (eigen c))
      exact ⟨M', m, a.trans (funext (par_bar H (eigen c))), b.trans (model_conj L)⟩
    obtain ⟨χ, hχ, k⟩ := exists_norm K y
    obtain ⟨M', m, a, b⟩ := exists_mem H (Pairs.Twists.component c (eigen c) hχ)
    exact ⟨M', m, a.trans (funext (par_twist H (eigen c) hχ fun u => (k u).2)), b.trans ((k v).1 ▸ model_twist _)⟩
  · rintro n π _ ⟨φ, hφ, i, c, rfl⟩
    obtain ⟨M, Λ, h, e⟩ := exists_model H c
    exact ⟨M, ⟨Λ, h⟩, e⟩

end GeneralLinearForms.LocalBijection
