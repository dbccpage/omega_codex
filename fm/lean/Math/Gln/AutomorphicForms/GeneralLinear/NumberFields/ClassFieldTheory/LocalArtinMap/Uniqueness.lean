import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.GrunwaldWang
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.HeckeCharacterFactors
import Gln.GaussianModel.RankTwo.BaseField.Existence.Takagi.Main

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.WeilForms (IC Unram heckeCharacterSystem s_hecke)
open GeneralLinearForms.WeilForms.Hecke (eta up exists_eta characterAt_iff unram_ae prime_eq)
open GaussianFoundations.Ideles (primeClass atFin fin pnorm)

namespace LocalArtinMap₄
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {R : Family}
variable {N : Type} [Field N] [NumberField N] [Algebra K N]

theorem mem_weil {w : WeilGroup p} : w ∈ Weil t ↔ ∀ x, w • t x = t x := Subgroup.mem_iInf

theorem exists_extension (t : K →+* PadicAlgCl p) (N : Type) [Field N] [NumberField N] [Algebra K N] : ∃ e : N →+* PadicAlgCl p, e.comp (algebraMap K N) = t :=
  let _ := t.toAlgebra
  ⟨_, (IsAlgClosed.lift : N →ₐ[K] PadicAlgCl p).comp_algebraMap⟩

variable [IsGalois K N]

theorem exists_restriction {e : N →+* PadicAlgCl p} (he : e.comp (algebraMap K N) = t) (w : Weil t) : ∃ σ : Gal(N/K), ∀ x, e (σ x) = w.1 • e x := by
  subst he
  let _ := e.toAlgebra
  let _ := (e.comp (algebraMap K N)).toAlgebra
  have : IsScalarTower K N (PadicAlgCl p) := .of_algebraMap_eq' rfl
  let f : N →ₐ[K] PadicAlgCl p := ⟨move w.1 e, mem_weil.1 w.2⟩
  exact ⟨f.restrictNormal' N, f.restrictNormal_commutes N⟩

theorem isFr_iff {Q : Pl N} {σ : Gal(N/K)} : IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) σ ↔ IsArithFrobAt (𝓞 K) σ Q.asIdeal := Iff.rfl

theorem corresponds_unique {l : Gal(N/K) →* ℂ} {χ χ' : (Ad K)ˣ →* ℂ} (h : Corresponds l χ) (h' : Corresponds l χ') : χ = χ' := by
  obtain ⟨χ, rfl⟩ := exists_eta h.1
  obtain ⟨χ', rfl⟩ := exists_eta h'.1
  refine congrArg eta (WeilForms.Hecke.uniq _ _ (((eventually_cofinite.1 (h.2.and h'.2)).image fun Q => Q.under (𝓞 K)).subset fun u hu => ?_))
  obtain ⟨P, m, e, σ, f⟩ := Takagi.exists_above (M := N) u.isMaximal
  let Q : Pl N := ⟨P, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField N)⟩
  obtain rfl : Q.under (𝓞 K) = u := IsDedekindDomain.HeightOneSpectrum.ext e
  exact ⟨Q, fun ⟨a, b⟩ => hu (congrArg (fun z => ({z} : Multiset ℂ)) (((characterAt_iff ..).1 (a σ (isFr_iff.2 f))).2.symm.trans ((characterAt_iff ..).1 (b σ (isFr_iff.2 f))).2)), rfl⟩

theorem takagi {χ : IC K →ₜ* Circle} (o : IsOpen {x | eta χ x = 1}) : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M) (l : Gal(M/K) →* ℂ),
    IsGalois ℚ M ∧ Corresponds l (eta χ) := by
  have o' : IsOpen (χ.toMonoidHom.ker : Set (IC K)) := (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1 (by
    convert o using 1
    exact Set.ext fun x => Circle.coe_eq_one.symm)
  have := Takagi.finiteIndex o'
  obtain ⟨r, ψ, ray, e⟩ := Takagi.exists_ray o'
  obtain ⟨M, _, _, _, _, μ, g, n, n0, m⟩ := Takagi.arises ray
  refine ⟨M, _, ‹_›, _, ‹_›, Circle.coeHom.comp ((QuotientGroup.kerLift _).comp μ), g, WeilForms.Hecke.isChar χ, ?_⟩
  filter_upwards [Proofs₂.AdelicExtensionEmbedding.under_tendsto.eventually (unram_ae χ), GaussianFoundations.Ideles.eventually_norm_nat M n0.ne'] with Q a b σ f
  have := m Q.asIdeal (Takagi.away_iff_forall.2 fun P hP le c => b.not_lt (by
    simpa using (GaussianFoundations.Ideles.norm_int_lt_iff Q n).2 (Q.isMaximal.eq_of_le hP.ne_top le ▸ c))) Q.isMaximal σ (isFr_iff.1 f)
  exact (characterAt_iff ..).2 ⟨a, congrArg (fun c => (QuotientGroup.kerLift χ.toMonoidHom c : ℂ)) (this.symm.trans (e (Q.under (𝓞 K))))⟩

theorem separate_finite {x : (kv v)ˣ} (h : ∀ ξ : (kv v)ˣ →ₜ* Circle, IsOfFinOrder ξ → ξ x = 1) : x = 1 := by
  obtain ⟨j, hj⟩ := exists_zpow x
  have n (y) : loc v (nrm K y) x = loc v (nrm K y) (unif v ^ j) := by rw [loc_nrm, loc_nrm, div_mem_units.1 hj, norm_unif]
  obtain rfl | j0 := eq_or_ne j 0
  · refine separate fun χ => ?_
    obtain ⟨y, f⟩ := split (loc v χ)
    exact (div_eq_one.1 (h _ f)).trans ((n y).trans (by rw [zpow_zero, map_one, map_one]))
  have e := nrm_unif (v := v) (Real.pi / j)
  have := h _ (finOrder_local (isOfFinOrder_iff_zpow_eq_one.2 ⟨2 * j, by simpa using j0, (map_zpow ..).symm.trans ((e _).trans (Circle.exp_eq_one.2 ⟨1, by push_cast; field_simp⟩))⟩))
  rw [n, e, div_mul_cancel₀ _ (Int.cast_ne_zero.2 j0)] at this
  exact absurd this Circle.exp_pi_ne_one

theorem isArtinMap (L : Laws R) (h : PlaceOf t v) {a : Weil t →ₜ* (kv v)ˣ} (g : Gives R t v a) : IsArtinMap t v a := ⟨h, fun N _ _ _ _ l χ e w σ c he s => by
  obtain ⟨χ', c', f⟩ := (lawsAt L t).galois N l
  rw [← g χ w 1 c.1, corresponds_unique c c']
  exact f e (w.1, 1) σ he s⟩

theorem artin_unique {a a' : Weil t →ₜ* (kv v)ˣ} (h : IsArtinMap t v a) (h' : IsArtinMap t v a') : a = a' := ContinuousMonoidHom.ext fun w => div_eq_one.1 (separate_finite fun ξ f => by
  obtain ⟨χ, o, rfl, -⟩ := grunwald_one ∅ f
  obtain ⟨M, _, _, _, _, l, -, c⟩ := takagi o
  obtain ⟨e, he⟩ := exists_extension t M
  obtain ⟨σ, s⟩ := exists_restriction he w
  rw [map_div, div_eq_one, ← Circle.coe_inj, ← cu_eta_eq_loc, ← cu_eta_eq_loc, h.2 M l _ e w σ c he s, h'.2 M l _ e w σ c he s])

end LocalArtinMap₄
open LocalArtinMap₄

theorem s_unique (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_unique K := fun _ _ _ _ L h _ g _ =>
  ⟨fun a => artin_unique a (isArtinMap L h g), fun e => e ▸ isArtinMap L h g⟩

end GeneralLinearForms.Deligne
