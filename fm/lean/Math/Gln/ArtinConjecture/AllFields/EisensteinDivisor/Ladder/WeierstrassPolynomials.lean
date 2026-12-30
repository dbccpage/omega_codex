import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPreparation.MassesAsIntegrals
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {V : F.Lev} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R}
open Polynomial
variable {R' : Type} [CommRing R'] {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} (hθ : Reduces θ) (le : S.DeepLE T)
include hθ le

section
variable (hc : T.IsAxis c) {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R} {z : Pt O ((S.Tor (n + 1) × T.LevelClassGroup) × Multiplicative ℤ_[p]) R}
include hc
theorem isWeier_iff (hy : S.Over 𝔰 y.fst) {W} : θ.IsWeierstrassPolynomial c y W ↔ W = θ.weier c y :=
  ⟨fun h => (WeierstrassPreparation₂.weier_eq h).symm, fun e => e ▸ WeierstrassPreparation₂.w_is hθ le hc hy⟩

theorem weier_map (hy : S.Over 𝔰 y.fst) (g : R →+* R') (hg : S.Over 𝔰 (y.map g).fst) :
    θ.weier c (y.map g) = (θ.weier c y).map g := WeierstrassPreparation₂.w_map hθ le hc hy g hg

theorem weier_associated (hz : S.Over 𝔰 z.fst.fst) :
    Associated (θ.val T (z.along c)) ((θ.weier c z.fst).eval (z.snd.chr (.ofAdd 1) : R)) := by
  rw [WeierstrassPreparation₂.snd_chr]; exact WeierstrassPreparation₂.associated_weierstrass_eval hθ le hc hz

theorem weier_along (hz : S.Over 𝔰 z.fst.fst) :
    (θ.weier c (z.along c)).scaleRoots (z.snd.chr (.ofAdd 1) : R) = θ.weier c z.fst := by
  rw [WeierstrassPreparation₂.snd_chr]; exact WeierstrassPreparation₂.w_along hθ le hc hz

omit hθ in
variable (O n) in
theorem weier_reduce : ∃ W₀ : (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))[X], W₀.Monic ∧
    (∀ i, ¬ IsUnit ((W₀ - (X - 1) ^ W₀.natDegree).coeff i)) ∧
    ∀ {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰}, Reduces θ → ∀ {R : Type} [CommRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R),
      S.Over 𝔰 y.fst → ∀ i, (θ.weier c y).coeff i - y (W₀.coeff i) ∈ (S.eis O _).map y.fst := by
  obtain ⟨W, d, h⟩ := WeierstrassPreparation₂.main O n le hc
  exact ⟨W, d.monic, d.coeff, fun r _ _ y o i => by rw [← AdicCompletionLimits.map_pull]; exact (h r).red (WeierstrassPreparation₂.liesOver_eisensteinIdeal_iff_over_fst.2 o) i⟩
end

variable (hx : S.Over 𝔰 x)
include hx

theorem mass_eq {U} (hc : AxisBy T γ c) (hU : TestBy T f U) :
    mass T γ j f θ x = (psum j (θ.weier c (x.fin U))).coeff.sum fun a m => f (T.out a.out) • m :=
  (WeierstrassPreparation₂.mass_int hθ le hc hx ⟨U, hU⟩).trans (WeierstrassPreparation₂.sum_eq hθ le hc.1 hx hU).symm

variable (hγ : Axis T γ)
include hγ

theorem mass_map (hf : IsTestFn T f) (g : R →+* R') (hg : S.Over 𝔰 (x.map g)) :
    mass T γ j f θ (x.map g) = g (mass T γ j f θ x) := by
  obtain ⟨c, hc⟩ := hγ
  rw [WeierstrassPreparation₂.mass_int hθ le hc hx hf, WeierstrassPreparation₂.mass_int hθ le hc hg hf, WeierstrassPreparation₂.psum_weier hθ le hc.1 (WeierstrassPreparation₂.over_germ hx _) (x.germ_map g) (WeierstrassPreparation₂.over_germ hg _)]
  exact Iwasawa.integral_map g.toAddMonoidHom (coeff_proj_mapCoeff g _) _

theorem mass_sum {ι : Type} (s : Finset ι) {f' : ι → 𝔾 p → ℤ} (hf : IsTestFn T f) (hf' : ∀ i ∈ s, IsTestFn T (f' i))
    (h : ∀ g ∈ F.G, (p : ℤ_[p]) ∣ γ g + j → f g = ∑ i ∈ s, f' i g) :
    mass T γ j f θ x = ∑ i ∈ s, mass T γ j (f' i) θ x := by
  obtain ⟨c, hc⟩ := hγ
  rw [← s.sum_attach, Finset.sum_congr rfl fun (i : s) _ => WeierstrassPreparation₂.mass_int hθ le hc hx (hf' i i.2), WeierstrassPreparation₂.mass_int hθ le hc hx hf, ← map_sum, ← sub_eq_zero, ← map_sub]
  refine WeierstrassPreparation₂.integral_fibre (WeierstrassPreparation₂.homog hθ le hc.1 hx j) fun g d => ?_
  rw [show ∀ φ : LocallyConstant T.LevelClassGroup ℤ, φ g = LocallyConstant.evalRingHom g φ from fun _ => rfl, map_sub, map_sum, sub_eq_zero]
  exact (h _ (T.out g).2 (by rwa [← hc.eq, WeierstrassPreparation₂.cl_out])).trans (s.sum_attach _).symm

variable (hΞ : Reduces Ξ) [IsLocalRing R] [IsNoetherianRing R]
include hΞ

theorem AgreeMod.dvd_mass {d} (h : AgreeMod T θ Ξ x d) (hf : IsTestFn T f) : d ∣ mass T γ j f θ x - mass T γ j f Ξ x := by
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨U, hU⟩ := hf
  have o := WeierstrassPreparation₂.over_fin hx U
  have := IsNoetherianRing.of_finite R (Iwasawa.Level R U)
  have e := congrArg (psum j) (WeierstrassPreparation₂.agree_map hθ le hΞ hc.1 h (WeierstrassPreparation₂.fin_fst x U) o (WeierstrassPreparation₂.tors_fin hU.1))
  rw [WeierstrassPreparation₂.psum_map (WeierstrassPreparation₂.w_is hθ le hc.1 o).1, WeierstrassPreparation₂.psum_map (WeierstrassPreparation₂.w_is hΞ le hc.1 o).1, Ideal.Quotient.eq, Ideal.mem_span_singleton] at e
  obtain ⟨b, e⟩ := e
  rw [mass_eq hθ le hx hc hU, mass_eq hΞ le hx hc hU, ← Finsupp.sum_sub_index fun _ => smul_sub _, ← MonoidAlgebra.coeff_sub, e, ← Algebra.smul_def]
  exact Finset.dvd_sum fun a _ => dvd_smul_of_dvd _ ⟨b.coeff a, rfl⟩

theorem agree_of_mass [IsAddTorsionFree R] (h : ∀ j f, IsTestFn T f → mass T γ j f θ x = mass T γ j f Ξ x) :
    AgreeMod T θ Ξ x 0 := WeierstrassPreparation₂.agree_of hθ le hΞ hγ.choose_spec hx h

end ArtinAllFields.EisensteinLadder
