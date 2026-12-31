import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PlaceOfEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.SatakeLemmas
import Mathlib.FieldTheory.Finite.Extension

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

namespace WeilGroupSubfields
open GeneralLinearForms.Twisted QuaternionForms.Local.Fields
open scoped Pointwise
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] {p : Nat.Primes} {t t' : K →+* PadicAlgCl p}

theorem mem_weil {w : WeilGroup p} : w ∈ Weil t ↔ ∀ x, w • t x = t x := Subgroup.mem_iInf

theorem weil_le (e : N →+* PadicAlgCl p) (j : K →+* N) : Weil e ≤ Weil (e.comp j) := fun _ h => mem_weil.2 fun x => mem_weil.1 h (j x)

theorem finiteIndex (t : K →+* PadicAlgCl p) : (Weil t).FiniteIndex := by
  obtain ⟨e, ε, rfl⟩ := Uniq.exists_emb t
  have := (Uniq.imageFixingSubgroup ε).quotient_finite_of_isOpen (Uniq.isOpen_fixer ε)
  have := Subgroup.finiteIndex_of_finite_quotient (H := Uniq.imageFixingSubgroup ε)
  rw [show Weil (e.toRingHom.comp ε) = (Uniq.imageFixingSubgroup ε).comap (Uniq.π e) from Subgroup.ext fun w => Uniq.mem_Fx_iff_mem_fixer e ε (w, 1)]
  exact ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩

theorem place_unique {v v' : Pl K} (h : PlaceOf t v) (h' : PlaceOf t v') : v = v' :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (h x).trans (h' x).symm)

theorem extend [Algebra K N] (t : K →+* PadicAlgCl p) : ∃ e : N →+* PadicAlgCl p, e.comp (algebraMap K N) = t := by
  let := t.toAlgebra
  let e : N →ₐ[K] PadicAlgCl p := IsAlgClosed.lift
  exact ⟨e, e.comp_algebraMap⟩

variable (K) in
theorem closure (n : ℕ) [NeZero n] : ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois ℚ N) (ζ : N), IsPrimitiveRoot ζ n := by
  let E := CyclotomicField n K
  let N := IntermediateField.normalClosure ℚ E (AlgebraicClosure E)
  have : IsAlgClosure ℚ (AlgebraicClosure E) := IsAlgClosure.ofAlgebraic ℚ E _
  have : NumberField N := {}
  exact ⟨N, inferInstance, this, ((algebraMap E N).comp (algebraMap K E)).toAlgebra, {}, _,
    (IsCyclotomicExtension.zeta_spec n K E).map_of_injective (algebraMap E N).injective⟩

theorem differ [Algebra K N] [IsGalois K N] {e e' : N →+* PadicAlgCl p} (h : e'.comp (algebraMap K N) = e.comp (algebraMap K N)) : ∃ σ : Gal(N/K), ∀ x, e (σ x) = e' x := by
  let := (e.comp (algebraMap K N)).toAlgebra
  let := e.toAlgebra
  have : IsScalarTower K N (PadicAlgCl p) := .of_algebraMap_eq fun _ => rfl
  let f : N →ₐ[K] PadicAlgCl p := ⟨e', RingHom.congr_fun h⟩
  exact ⟨f.restrictNormal' N, f.restrictNormal_commutes N⟩

theorem frobenius {Q : Pl N} (hp : ((p : ℕ) : 𝓞 N) ∈ Q.asIdeal) (σ : Gal(N/ℚ)) (h : ∀ x ∈ Q.asIdeal, σ • x ∈ Q.asIdeal) : ∃ k, IsFr Q ((p : ℕ) ^ k) σ := by
  have := Q.isMaximal
  let := Ideal.Quotient.field Q.asIdeal
  have : Finite (𝓞 N ⧸ Q.asIdeal) := Q.asIdeal.finiteQuotientOfFreeOfNeBot Q.ne_bot
  have : CharP (𝓞 N ⧸ Q.asIdeal) p := (CharP.charP_iff_prime_eq_zero p.2).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp)
  let := ZMod.algebra (𝓞 N ⧸ Q.asIdeal) p
  let g : (𝓞 N ⧸ Q.asIdeal) →+* (𝓞 N ⧸ Q.asIdeal) := Ideal.quotientMap _ (MulSemiringAction.toRingHom _ _ σ) h
  let f : (𝓞 N ⧸ Q.asIdeal) →ₐ[ZMod p] (𝓞 N ⧸ Q.asIdeal) := ⟨g, RingHom.congr_fun (Subsingleton.elim (g.comp (algebraMap (ZMod p) _)) _)⟩
  obtain ⟨k, hk⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p _ (AlgEquiv.ofBijective f (Finite.injective_iff_bijective.1 f.injective))
  rw [Nat.card_zmod] at hk
  exact ⟨k, fun x => Ideal.Quotient.eq.1 (hk (Ideal.Quotient.mk _ x))⟩

theorem conjugate {v : Pl K} (h : PlaceOf t v) (h' : PlaceOf t' v) : ∃ w, move w t = t' := by
  obtain ⟨N, _, _, _, _, -⟩ := closure K 1
  have : IsGalois K N := .tower_top_of_isGalois ℚ K N
  obtain ⟨e, rfl⟩ := extend (N := N) t
  obtain ⟨e', rfl⟩ := extend (N := N) t'
  obtain ⟨Q, hQ⟩ := PlaceOfEmbedding₆.place e
  obtain ⟨Q', hQ'⟩ := PlaceOfEmbedding₆.place e'
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 N) Gal(N/K) Q.asIdeal Q'.asIdeal
    (congrArg (·.asIdeal) ((place_unique (s_dec K N p e Q hQ).1 h).trans (place_unique h' (s_dec K N p e' Q' hQ').1)))
  obtain ⟨σ, hσ⟩ := differ (K := ℚ) (e := e) (e' := e'.comp (τ : N →+* N)) (Subsingleton.elim _ _)
  obtain ⟨k, hk⟩ := frobenius (p := p) ((hQ _).2 (by simpa using QuaternionForms.Weil.Numbers.norm_prime_lt (p := p))) σ fun x hx =>
    (hQ _).2 ((congrArg norm (hσ x)).trans_lt ((hQ' (τ • x)).1 (hτ ▸ Ideal.smul_mem_pointwise_smul τ x _ hx)))
  obtain ⟨g, -, hg⟩ := ((s_dec ℚ N p e Q hQ).2.2 σ k).1 hk
  exact ⟨g.1, RingHom.ext fun x => (hg _).symm.trans ((hσ _).trans (congrArg e' (τ.commutes x)))⟩

theorem exists_galois {H : Subgroup (WeilGroup p)} (le : H ≤ Weil t) (o : IsOpen (H : Set (WeilGroup p))) [H.FiniteIndex] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois K N) (e : N →+* PadicAlgCl p), e.comp (algebraMap K N) = t ∧ Weil e ≤ H := by
  obtain ⟨Φ, hΦ⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
  obtain ⟨d, d0, -, m⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero Φ
  have hd : WeilGroup.deg (Φ ^ d) = d := by rw [deg_pow, hΦ, mul_one]
  generalize Φ ^ d = w₀ at m hd
  obtain ⟨E, _, _, _, t', rfl, m', small⟩ := Uniq.exists_field t (w₀, 1) (le m) (by simpa [hd]) (Subtype.val ⁻¹' H) ((o.preimage continuous_subtype_val).mem_nhds H.one_mem)
  have p1 := Nat.one_lt_pow d0.ne' p.2.one_lt
  have : NeZero ((p : ℕ) ^ d - 1) := ⟨by omega⟩
  obtain ⟨N, _, _, _, _, ζ, hζ⟩ := closure E ((p : ℕ) ^ d - 1)
  obtain ⟨e, rfl⟩ := extend (N := N) t'
  let := ((algebraMap E N).comp (algebraMap K E)).toAlgebra
  refine ⟨N, _, inferInstance, this, .tower_top_of_isGalois ℚ K N, e, rfl, fun w hw => ?_⟩
  replace hζ := hζ.map_of_injective e.injective
  have z : e ζ ^ (p : ℕ) ^ d = e ζ := by rw [← Nat.sub_add_cancel p1.le, pow_succ, hζ.pow_eq_one, one_mul]
  have T : Teich (e ζ) := ⟨_, d0, z⟩
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (WeilGroup.deg w) (Nat.cast_ne_zero.2 d0.ne'))
  have lt : r < d := by have := Int.emod_lt_of_pos (WeilGroup.deg w) (Nat.cast_pos.2 d0); omega
  have dg : WeilGroup.deg (w * w₀ ^ (-(WeilGroup.deg w / d))) = r := by rw [deg_mul, deg_zpow, hd, ← hr, Int.emod_def]; ring
  have f : w * w₀ ^ (-(WeilGroup.deg w / d)) ∈ MulAction.stabilizer _ (e ζ) := mul_mem (mem_weil.1 hw ζ) (zpow_mem ((T.smul hd).trans z) _)
  rw [MulAction.mem_stabilizer_iff, T.smul dg, ← Nat.sub_add_cancel (Nat.one_le_pow _ _ p.2.pos), pow_succ, mul_eq_right₀ (hζ.ne_zero (NeZero.ne _)), hζ.pow_eq_one_iff_dvd] at f
  obtain rfl : r = 0 := by_contra fun r0 => by
    have := Nat.one_lt_pow r0 p.2.one_lt
    have := Nat.pow_lt_pow_right p.2.one_lt lt
    have := Nat.le_of_dvd (by omega) f
    omega
  exact (H.mul_mem_cancel_right (zpow_mem m _)).1 (small ⟨_, mem_inertia.2 dg⟩ ((Weil (e.comp (algebraMap E N))).mul_mem (weil_le e _ hw) (zpow_mem m' _)))

variable [Algebra K N] [IsGalois K N] (e : N →+* PadicAlgCl p)
theorem exists_hom : ∃ s : Weil (e.comp (algebraMap K N)) →* Gal(N/K), ∀ w x, e (s w x) = w.1 • e x := by
  choose s hs using fun w : Weil (e.comp (algebraMap K N)) => differ (K := K) (e := e) (e' := move w.1 e) (RingHom.ext (mem_weil.1 w.2))
  have hs' : ∀ w x, e (s w x) = w.1 • e x := hs
  exact ⟨.mk' s fun a b => AlgEquiv.ext fun x => e.injective (by rw [AlgEquiv.mul_apply, hs', hs', hs', Subgroup.coe_mul, mul_smul]), hs'⟩

theorem between {H : Subgroup (WeilGroup p)} (le : H ≤ Weil (e.comp (algebraMap K N))) (ge : Weil e ≤ H) :
    ∃ E : IntermediateField K N, Weil (e.comp (algebraMap E N)) = H ∧ ∃ s : H →* Gal(N/E), Function.Surjective s ∧ ∀ w x, e (s w x) = w.1 • e x := by
  obtain ⟨s, hs⟩ := exists_hom (K := K) e
  let s' := s.comp (Subgroup.inclusion le)
  have hs' : ∀ w x, e (s' w x) = w.1 • e x := fun w => hs _
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField K N, E.fixingSubgroup = s'.range := ⟨_, IntermediateField.fixingSubgroup_fixedField _⟩
  have mem : ∀ w, w ∈ Weil (e.comp (algebraMap E N)) ↔ ∀ x ∈ E, w • e x = e x := fun w => mem_weil.trans Subtype.forall
  let i := (MulEquiv.subgroupCongr hE.symm).trans E.fixingSubgroupEquiv
  refine ⟨E, Subgroup.ext fun w => (mem w).trans ⟨fun hw => ?_, fun hw x hx => ?_⟩, i.toMonoidHom.comp s'.rangeRestrict, i.surjective.comp s'.rangeRestrict_surjective, hs'⟩
  · have m : w ∈ Weil (e.comp (algebraMap K N)) := mem_weil.2 fun x => hw _ (E.algebraMap_mem x)
    obtain ⟨h, eh⟩ := hE.le ((E.mem_fixingSubgroup_iff (s ⟨w, m⟩)).2 fun x hx => e.injective ((hs _ x).trans (hw x hx)))
    refine (H.mul_mem_cancel_left (inv_mem h.2)).1 (ge (mem_weil.2 fun x => ?_))
    rw [mul_smul, inv_smul_eq_iff, ← hs', eh, hs]
  · rw [← hs' ⟨w, hw⟩, (E.mem_fixingSubgroup_iff _).1 (hE.ge ⟨_, rfl⟩) x hx]

end WeilGroupSubfields
open WeilGroupSubfields

theorem s_fields (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_fields K := fun _ t =>
  ⟨finiteIndex t, fun _ _ h => ⟨conjugate h, fun ⟨w, e⟩ x => e ▸ (h x).trans (by rw [← QuaternionForms.Local.Fields.norm_act w]; rfl)⟩,
    fun _ le => ⟨fun o _ => exists_galois le o, fun _ _ _ _ _ e h => between e (h ▸ le)⟩⟩

end GeneralLinearForms.Deligne
