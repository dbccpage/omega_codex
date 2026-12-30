import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Transfers
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.UnitarianTrick
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RankinSelbergResidues

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy

namespace BothCore
section
open GaussianFoundations Filter FormsAsCovers.Close FormsAsCovers.Close.Span
open GaussianFoundations.Ideles (Place DegOne)
variable {F : Type} [Field F] [NumberField F]

theorem of_solution {Y : Flow} (R : Recurrence F) {Fr : DegOne F → Y} (c : IsChebotarev Fr) (lie : Y.Lie) {f : Y → ℝ} (h : R.Holds Fr f) (ne : f ≠ 0) :
    ∃ d > 0, ∃ ρ : URep Y d, ∀ᶠ v in cofinite, ∀ β ∈ eig ρ (Fr v), (R.h v).IsRoot β := by
  have := Span.finiteDimensional R c lie
  refine exists_param Y.ker Y.isCompact_ker (space R Fr) ?_ (fun g m => m.1) (fun y g m => right_mem m y) (fun z => ?_)
    (fun g m n z r e => norm_eq_one c m n (z := z) (funext e)) Fr R.h fun g m => m.2
  · refine (Submodule.ne_bot_iff _).2 ⟨_, holds_iff.1 h, fun e => ne (funext fun z => ?_)⟩
    exact Complex.ofReal_eq_zero.1 (congrFun e z)
  · refine ⟨Y.real (Y.pos z), Y.real_comm _, (Y.real (Y.pos z))⁻¹ * z, Y.mem_ker.2 ?_, (mul_inv_cancel_left ..).symm⟩
    have e := Y.pos_mul (Y.real (Y.pos z)) ((Y.real (Y.pos z))⁻¹ * z)
    rw [mul_inv_cancel_left, Y.pos_real] at e
    linarith

theorem exists_eig {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N F) {d : ℕ} (hd : 0 < d)
    (σ : URep Λ.group d) : ∃ α : Place F → Multiset ℂ, LanglandsGroupTheory.Represents Θ α ∧ (∀ v, α v ≠ 0) ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → eig σ u = α v := by
  obtain ⟨Fr, h⟩ := Λ.eventually_exists.choice
  have k : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → eig σ u = eig σ (Fr v) := by
    filter_upwards [h, Λ.eventually_conj σ Motives.Local.noSmall_unitary] with v h conj u k
    obtain ⟨g, e⟩ := conj _ u h k
    exact eig_conj σ e
  exact ⟨fun v => eig σ (Fr v), ⟨Z, N, Λ, d, σ, k⟩, fun v => eig_ne σ hd _, k⟩
end

section
open Grand FormsAsCovers.Graph FormsAsCovers.Close Filter NumberField
open FormsAsCovers.Summit FormsAsCovers.Summit.Main
open FormsOfAllRanks.Statement (Eigenform)
open scoped ComplexConjugate

theorem of_universe (em : St_empty) {G : FormsAsCovers.Summit.Main.Given} (U : FormsAsCovers.Summit.Main.Universe G) (p : FormsAsCovers.Close.Persists fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2) :
    ∃ α : GaussianFoundations.Ideles.Place (Fld G.n) → Multiset ℂ, _root_.LanglandsGroupTheory.Represents (thetaCode U.L) α ∧ (∀ v, α v ≠ 0) ∧
      ∀ᶠ v : GaussianFoundations.Ideles.DegOne (Fld G.n) in cofinite, α v.1 ⊆ Finset.univ.val.map (G.α v.1) + (Finset.univ.val.map (G.α v.1)).map conj := by
  obtain ⟨C, hC⟩ := not_forall.1 fun h => em G U h p
  obtain ⟨f, hf⟩ := not_forall.1 hC
  obtain ⟨h, ne⟩ := Classical.not_imp.1 hf
  have c : IsChebotarev (C.q ∘ U.Fr) := FormsAsCovers.Cover.Eqns.isChebotarev_onto U.frob.isChebotarev C.onto
  obtain ⟨d, hd, ρ, k⟩ := of_solution _ c (lie_flow _ C.lie) h ne
  obtain ⟨α, r, n, e⟩ := exists_eig U.Λ hd (ρ.comp C.q)
  refine ⟨α, r, n, ?_⟩
  filter_upwards [k, U.frob.large, Subtype.val_injective.tendsto_cofinite.eventually e] with v k l e z m
  rw [← e _ l] at m
  exact mem_of_isRoot (k z m)

theorem exists_inside (em : St_empty) (H : ∀ n, RamanujanBound.Statement.Ramanujan n) {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L)
    (equipped : _root_.LanglandsGroupTheory.Equipped L) {k : Type} [Field k] [NumberField k] {m : ℕ} [IsCyclotomicExtension {4} ℚ k] (f : Eigenform m k) (rank : 3 ≤ m) :
    FormsAsCovers.Summit.Main.Allowed f → (FormsAsCovers.Close.Persists fun 𝔭 => (∑ i, f.α 𝔭 i).re ^ 2) → ∃ α : GaussianFoundations.Ideles.Place k → Multiset ℂ, _root_.LanglandsGroupTheory.Represents Θ α ∧ (∀ v, α v ≠ 0) ∧
      ∀ᶠ v : GaussianFoundations.Ideles.DegOne k in cofinite, α v.1 ⊆ Finset.univ.val.map (f.α v.1) + (Finset.univ.val.map (f.α v.1)).map conj := by
  refine FormsAsCovers.Summit.Main.gaussian_cases (p := fun k _ _ m f => 3 ≤ m → FormsAsCovers.Summit.Main.Allowed f → (FormsAsCovers.Close.Persists fun 𝔭 => (∑ i, f.α 𝔭 i).re ^ 2) →
    ∃ α : GaussianFoundations.Ideles.Place k → Multiset ℂ, _root_.LanglandsGroupTheory.Represents Θ α ∧ (∀ v, α v ≠ 0) ∧
      ∀ᶠ v : GaussianFoundations.Ideles.DegOne k in cofinite, α v.1 ⊆ Finset.univ.val.map (f.α v.1) + (Finset.univ.val.map (f.α v.1)).map conj) f (by omega) ?_ rank
  rintro n _ _ _ _ complex i hi two f rank ⟨ι, coords, N, pos, μ, φ, ne, form, allowed⟩ p
  obtain ⟨B, suits⟩ := Total.exists_suits hi two (coords ⟨Classical.arbitrary _, complex.1 _⟩)
  obtain ⟨U, same⟩ := FormsAsCovers.Summit.Main.exists_universe ⟨n, rank, ι, coords, B, suits, φ, ne, f.S, f.α, form,
    fun v good => H _ _ v f.φ _ f.cusp (f.satake v good), ⟨N, Nat.pos_of_ne_zero pos⟩, μ, allowed⟩ Θ equipped
  obtain ⟨α, r, h⟩ := of_universe em U p
  exact ⟨α, r.transfer same, h⟩
end

section
open NumberField Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Descent

theorem persists {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} {a : Sys k} (ha : IsUnimodularCuspidalOff S a) : FormsAsCovers.Close.Persists fun v => (tr a v).re ^ 2 := by
  have hb : IsUnimodularCuspidalOff S (cj a) := ⟨(Main.Top.s_RankinSelbergIntegrals_satakeTheoryBasicProperties k).cj _ _ ha.1, fun v hv z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact (RCLike.norm_conj _).trans (ha.2 v hv w hw)⟩
  have e (v) : tr (cj a) v = conj (tr a v) := (map_multiset_sum conj _).symm
  obtain ⟨r1, r2⟩ := Descent.s_rankin k _ _ _ ha hb
  refine Geo.persists (A := tr a) ((Descent.auxiliary_assembly_step_holds k).tm _ ha.tm) r1 (r2.imp (fun h => by simpa only [e] using h) fun ⟨t, h⟩ => ⟨t, (ev_notMem S).mono fun v hv => ?_⟩)
  rw [← e]
  refine (congrArg Multiset.sum (h v hv)).trans ?_
  rw [Multiset.sum_map_mul_right, Multiset.map_id']; rfl
end
end BothCore

open NumberField Filter RamanujanSelberg
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Descent GeneralLinearForms.Main.Top

theorem s_both : St_both := by
  intro em law alg H t L _ _ Θ hE S f c hn hf
  have : UnderRamanujan.RamH := ⟨H⟩
  have U : Unr := unr_of H
  have cy := FormsAsCovers.Close.cyclotomic
  have I2 : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have : IsTotallyComplex GaussianRationalField := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) GaussianRationalField (by norm_num)
  obtain ⟨E, hq⟩ := (s_eig GaussianRationalField).1 f S c hf
  have hE' : Par f S E.params := fun v hv => (hq v hv).symm ▸ hf v hv
  have ha : IsUnimodularCuspidalOff S E.params := ⟨⟨f, hE'⟩, fun v hv => U GaussianRationalField f v _ (hE' v hv)⟩
  obtain ⟨α, r, ne, sub⟩ := BothCore.exists_inside em H Θ hE (toReleaseK E) hn
    (GeneralLinearForms.Link.allowedExponents_of_halfIntegral GaussianRationalField I2.degree (halfIntegral_exponents_gaussianField H t) _ (by omega) _) (BothCore.persists ha)
  have A := alg GaussianRationalField _ (fun _ _ a e => LanglandsGroupTheory.Represents.congr a e) (law L Θ hE GaussianRationalField)
  obtain ⟨n, ρ, hρ, e⟩ := A.split α r
  have := (numberFieldPlaces_residueCard_holds GaussianRationalField).2.1
  obtain ⟨i, hi⟩ := BothCore.exists_member ne e
  have sub' : ∀ᶠ v : Pl GaussianRationalField in cofinite, (Ideal.absNorm v.asIdeal).Prime → α v ⊆ E.params v + cj E.params v := BothCore.eventually_of_subtype sub
  refine ⟨ρ i, (hρ i).1, (hρ i).2, ?_⟩
  filter_upwards [hi, sub', ev_notMem S] with v a b hv o z m
  have k := b (((degs GaussianRationalField).deg v).2.2 o) (a m)
  rw [cj, hq v hv] at k
  exact k

end UnramifiedPlaces.PotentialAutomorphy
