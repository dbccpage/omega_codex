import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraNorms
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNormTensor
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicExtensionChoice
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraQuasiSplit
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.Hypotheses
section

open scoped TensorProduct
open Matrix

namespace TameTaylorWilesSystems.DivisionAlgebraExistence
open DefiniteUnitaryGroup.CyclicAlgebraConstruction

section semilin
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {d : ℕ}

theorem det_semilin (e : Module.Basis (Fin d) R V) (τ : R →+* R) (U : V →+ V)
    (hU : ∀ (r : R) v, U (r • v) = τ r • U v) {n : ℕ} (hτ : ∀ r, τ^[n] r = r) {c : R}
    (hc : ∀ v, U^[n] v = c • v) : ∃ y : R, ∏ i ∈ Finset.range n, τ^[i] y = c ^ d := by
  let M : Matrix (Fin d) (Fin d) R := Matrix.of fun i j => e.repr (U (e j)) i
  have h1 : ∀ v, e.repr (U v) = M *ᵥ (τ ∘ e.repr v) := fun v => by
    conv_lhs => rw [← e.sum_repr v]
    rw [map_sum, map_sum]
    funext i
    simp only [hU, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, M, mulVec, dotProduct, of_apply, Function.comp]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∀ k : ℕ, ∃ Mk : Matrix (Fin d) (Fin d) R, (∀ v, (e.repr (U^[k] v) : Fin d → R) = Mk *ᵥ (τ^[k] ∘ e.repr v)) ∧
      Mk.det = ∏ i ∈ Finset.range k, τ^[i] M.det := by
    intro k
    induction k with
    | zero => exact ⟨1, fun v => by simp, by simp⟩
    | succ k ih =>
      obtain ⟨Mk, a, b⟩ := ih
      refine ⟨M * Mk.map τ, fun v => ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h1, a, ← mulVec_mulVec]
        congr 1
        funext i
        simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply,
          Function.iterate_succ_apply']
      · rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, b, Finset.prod_range_succ', map_prod,
          mul_comm]
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  obtain ⟨Mn, a, b⟩ := h2 n
  refine ⟨M.det, ?_⟩
  rw [← b]
  have : Mn = c • (1 : Matrix (Fin d) (Fin d) R) := Matrix.ext fun i j => by
    have := congrFun (a (e j)) i
    rw [hc, map_smul] at this
    simp only [Module.Basis.repr_self, Finsupp.smul_apply] at this
    have h3 : (τ^[n] ∘ ⇑(Finsupp.single j (1 : R))) = Pi.single j 1 := by
      funext l
      simp only [Function.comp, hτ, Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [h3, mulVec_single_one] at this
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Finsupp.single_apply, col_apply] at this ⊢
    rw [← this]
    simp [eq_comm]
  rw [this, det_smul, det_one, mul_one, Fintype.card_fin]
end semilin

section
variable {E L B : Type} [Field E] [Field L] [Algebra E L] [Ring B] [Algebra E B]
  {n : ℕ} {σ : L ≃ₐ[E] L} {a : E} {ι : L →ₐ[E] B} {u : B} (K : Type) [Field K] [Algebra E K]
variable (h : Pres n σ a ι u)
include h
variable [Nontrivial B] [FiniteDimensional E L] [IsGalois E L]
  (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (ha : a ≠ 0)
include hn hσ ha

theorem Pres.div' (hK : IsField (K ⊗[E] L))
    (hy : ∀ j, 0 < j → j < n → ∀ y : K ⊗[E] L, Algebra.norm K y ≠ algebraMap E K (a ^ j))
    (x : K ⊗[E] B) (hx : x ≠ 0) : IsUnit x := by
  have := h.simple K hn hσ ha hK
  obtain ⟨_, hd⟩ := h.dim hn hσ ha
  have : IsArtinianRing (K ⊗[E] B) := IsArtinianRing.of_finite K _
  obtain ⟨m, hm0, D, _, _, _, ⟨ψ⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K (K ⊗[E] B)
  have hm := ψ.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, hd, Module.finrank_matrix, Fintype.card_fin, ← sq] at hm
  have n0 : 0 < n := hn ▸ Module.finrank_pos
  have := hK.nontrivial
  let ρ : K ⊗[E] L →+* Module.End K (Fin m → D) :=
    { toFun := fun r =>
        { toFun := fun v => ψ (iK K ι r) *ᵥ v
          map_add' := fun v w => mulVec_add _ _ _
          map_smul' := fun c v => by simp [mulVec_smul] }
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun r s => LinearMap.ext fun v => by simp [mulVec_mulVec]
      map_zero' := LinearMap.ext fun v => by simp
      map_add' := fun r s => LinearMap.ext fun v => by simp [add_mulVec] }
  letI : Module (K ⊗[E] L) (Fin m → D) := Module.compHom _ ρ
  have hsm : ∀ (r : K ⊗[E] L) (v : Fin m → D), r • v = ψ (iK K ι r) *ᵥ v := fun _ _ => rfl
  have : IsScalarTower K (K ⊗[E] L) (Fin m → D) := ⟨fun c r v => by
    rw [hsm, hsm, map_smul, map_smul, smul_mulVec]⟩
  have : Module.Free (K ⊗[E] L) (Fin m → D) := by
    letI := hK.toField
    exact Module.Free.of_divisionRing _ _
  have : Module.Finite (K ⊗[E] L) (Fin m → D) := Module.Finite.of_restrictScalars_finite K _ _
  set d := Module.finrank (K ⊗[E] L) (Fin m → D) with hdd
  have h1 := Module.finrank_mul_finrank K (K ⊗[E] L) (Fin m → D)
  rw [Module.finrank_baseChange, hn, Module.finrank_pi_fintype] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  let U : (Fin m → D) →+ (Fin m → D) :=
    { toFun := fun v => ψ (1 ⊗ₜ u) *ᵥ v, map_zero' := mulVec_zero _, map_add' := fun _ _ => mulVec_add _ _ _ }
  have hU : ∀ (r : K ⊗[E] L) v, U (r • v) = (T K σ : K ⊗[E] L →+* K ⊗[E] L) r • U v := fun r v => by
    change ψ (1 ⊗ₜ u) *ᵥ (ψ (iK K ι r) *ᵥ v) = ψ (iK K ι (T K σ r)) *ᵥ (ψ (1 ⊗ₜ u) *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul]
    exact congrArg (fun z => ψ z *ᵥ v) (h.huK K r)
  have hτ : ∀ r, (T K σ : K ⊗[E] L →+* K ⊗[E] L)^[n] r = r := fun r => by
    change (T K σ)^[n] r = r
    rw [T_pow, ← ord hn hσ, pow_orderOf_eq_one, ← pow_zero σ, ← T_pow]
    rfl
  have hUk : ∀ k v, U^[k] v = ψ ((1 ⊗ₜ u) ^ k) *ᵥ v := fun k v => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, ← mulVec_mulVec]
      rfl
  have hc : ∀ v, U^[n] v = algebraMap K (K ⊗[E] L) (algebraMap E K a) • v := fun v => by
    rw [hUk, h.unK K, hsm, (iK K ι).commutes]
  obtain ⟨y, hy'⟩ := det_semilin (Module.finBasis (K ⊗[E] L) (Fin m → D)) _ U hU hτ hc
  change ∏ i ∈ Finset.range n, (T K σ)^[i] y = _ at hy'
  rw [← norm_eq' K hn hσ, ← map_pow, ← map_pow] at hy'
  have hy2 : Algebra.norm K y = algebraMap E K (a ^ d) :=
    (algebraMap K (K ⊗[E] L)).injective (hy'.trans (by rw [map_pow]))
  have hnd : n = m * d := Nat.eq_of_mul_eq_mul_left n0 (by
    rw [← sq, hm, sq, mul_assoc, ← h1]; ring)
  have d0 : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hnd; omega
  have hm0' : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hnd; omega
  have hdn : d = n := by
    refine le_antisymm ?_ ?_
    · exact hnd ▸ Nat.le_mul_of_pos_left d hm0'
    · by_contra hlt
      exact hy d d0 (not_le.1 hlt) y hy2
  obtain rfl : m = 1 := Nat.eq_of_mul_eq_mul_right d0 (by rw [one_mul, ← hnd, hdn])
  have e : ψ x = scalar (Fin 1) (ψ x 0 0) := by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have h0 : ψ x 0 0 ≠ 0 := fun h0 => hx (ψ.injective (by rw [e, h0, map_zero, map_zero]))
  have hu := (IsUnit.mk0 _ h0).map (scalar (Fin 1))
  rw [← e] at hu
  simpa using hu.map ψ.symm
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions

namespace TameTaylorWilesSystems.DivisionAlgebraExistence

lemma fix_root {k : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {r : ℕ}
    (hr : (r : Zb) ∉ P) (u : kˣ) {c : k} (hc : (placeUnderMaximalIdeal₃ k P).valuation k (c ^ r / u - 1) < 1) {y : Qb}
    (hy : y ^ r = ((u : k) : Qb)) {g : G} (hg : g ∈ Gal k) (hD : g ∈ Dec P) :
    ∃ e : Qb, e ^ r = 1 ∧ g (e * y) = e * y := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨a, b, hab⟩ := (placeUnderMaximalIdeal₃ k P).exists_primeCompl_mul_eq_of_integer (K := k) _ hc.le
  have hb : (b : 𝓞 k) ∉ (placeUnderMaximalIdeal₃ k P).asIdeal := b.2
  have ha : a ∈ (placeUnderMaximalIdeal₃ k P).asIdeal := by
    rw [← (placeUnderMaximalIdeal₃ k P).valuation_lt_one_iff_mem (K := k)]
    have h1 := ((placeUnderMaximalIdeal₃ k P).valuation_eq_one_iff_notMem (K := k)).2 hb
    have h2 := congrArg ((placeUnderMaximalIdeal₃ k P).valuation k) hab
    rw [map_mul] at h2
    change _ * (placeUnderMaximalIdeal₃ k P).valuation k (b : 𝓞 k) = (placeUnderMaximalIdeal₃ k P).valuation k a at h2
    rw [← h2, h1, mul_one]; exact hc
  set A := algebraMap (𝓞 k) Zb a
  set B := algebraMap (𝓞 k) Zb b
  have hA : A ∈ P := ha
  have hB : B ∉ P := hb
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hr0] at hy; exact u.ne_zero (by exact_mod_cast hy.symm)
  have hq : (((c : Qb) / y) ^ r - 1) * (B : Qb) = A := by
    rw [div_pow, hy]
    have := congrArg (fun x : k => (x : Qb)) hab
    push_cast at this
    exact this
  have hY : ((B : Qb) * (c / y)) ^ r = ((B ^ r + B ^ (r - 1) * A : Zb) : Qb) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    change _ = (B : Qb) ^ s.succ + (B : Qb) ^ (s.succ - 1) * (A : Qb)
    rw [← hq, mul_pow]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have hint : IsIntegral ℤ ((B : Qb) * (c / y)) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hr0) (hY ▸ (B ^ r + B ^ (r - 1) * A).2)
  let Y : Zb := ⟨_, hint⟩
  have hY' : Y ^ r = B ^ r + B ^ (r - 1) * A := NumberField.RingOfIntegers.ext hY
  have : NeZero r := ⟨hr0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have hζ' := hζ.toInteger_isPrimitiveRoot
  have hp := hζ'.pow_sub_pow_eq_prod_sub_mul Y B (Nat.pos_of_ne_zero hr0)
  have hm : Y ^ r - B ^ r ∈ P := by rw [hY', add_sub_cancel_left]; exact P.mul_mem_left _ hA
  rw [hp, Ideal.IsPrime.prod_mem_iff] at hm
  obtain ⟨e, he, hm⟩ := hm
  rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hr0)] at he
  have hgB : g • B = B := smul_alg hg _
  have hgA : g • A = A := smul_alg hg _
  set e' := e ^ (r - 1) with he'
  have hee : e' * e = 1 := by rw [he', ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), he]
  have he'r : e' ^ r = 1 := by rw [he', ← pow_mul, mul_comm, pow_mul, he, one_pow]
  set Y' := e' * Y with hY'd
  have h1 : Y' - B ∈ P := by
    have : Y' - B = e' * (Y - e * B) := by
      rw [hY'd, mul_sub, ← mul_assoc, hee, one_mul]
    rw [this]; exact P.mul_mem_left _ hm
  have hY'r : Y' ^ r = B ^ r + B ^ (r - 1) * A := by rw [hY'd, mul_pow, he'r, one_mul, hY']
  have key : g • Y' = Y' := by
    refine kummer_eq hr (fun hYP => hB (by simpa using P.sub_mem hYP h1)) ?_ ?_
    · rw [← smul_pow', hY'r, smul_add, smul_mul', smul_pow', smul_pow', hgA, hgB]
    · have h2 := (smul_mem_iff_of_Dec hD _).2 h1
      rw [smul_sub, hgB] at h2
      simpa using P.sub_mem h2 h1
  refine ⟨(e : Qb), congrArg (fun x : Zb => (x : Qb)) he, ?_⟩
  have hc0 : (c : Qb) ≠ 0 := fun h => by
    have : c = 0 := by exact_mod_cast h
    simp [this, hr0] at hc
  have hB0 : (B : Qb) ≠ 0 := fun h => hB (by
    have : B = 0 := NumberField.RingOfIntegers.ext h
    rw [this]; exact P.zero_mem)
  have e0 : (e : Qb) ≠ 0 := fun h => by
    have : (e : Zb) = 0 := NumberField.RingOfIntegers.ext h
    simp [this] at hee
  have hz : (Y' : Qb) * ((e : Qb) * y) = B * c := by
    have h3 : (e' : Qb) * e = 1 := congrArg (fun x : Zb => (x : Qb)) hee
    change (e' : Qb) * ((B : Qb) * (c / y)) * _ = _
    field_simp
    linear_combination h3
  have e1 : g (B : Qb) = B := congrArg (fun x : Zb => (x : Qb)) hgB
  have e2 : g (Y' : Qb) = Y' := congrArg (fun x : Zb => (x : Qb)) key
  have h4 := congrArg g hz
  rw [map_mul, map_mul g (B : Qb), e1, e2, mem_Gal.1 hg c c.2, ← hz] at h4
  exact mul_left_cancel₀ (fun h => mul_ne_zero hB0 hc0 (by rw [← hz, h, zero_mul])) h4


section
variable (hC : Chebotarev) (k : Fld) [NumberField k]
include hC

theorem selmer_prime_power_trivial {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 0 < e) (S B : Finset (HeightOneSpectrum (𝓞 k))) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ ∀ u : kˣ, (∀ v ∉ S, ((p ^ e : ℕ) : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ c : k, t.valuation k (c ^ (p ^ e) / u - 1) < 1) → ∃ b : kˣ, u = b ^ (p ^ e) := by
  set m := p ^ e with hmd
  have hm : 0 < m := pow_pos hp.pos e
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
  obtain ⟨T, hd, hT⟩ := WeilDeligneTheory.B.exists_T hC k S B hm hζ
  obtain ⟨B', hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B B hm.ne'
  have := fd_adjoin ζ
  let θ : G →* (ZMod m)ˣ := hζ.autToPow ℚ
  have hθ : ∀ g : G, g ζ = ζ ^ ((θ g : ZMod m).val) := fun g => (hζ.autToPow_spec ℚ g).symm
  have hθ1 : ∀ a b : G, θ a = θ b → a ζ = b ζ := fun a b h => by rw [hθ, hθ, h]
  have hθ2 : ∀ a b : G, a ζ = b ζ → θ a = θ b := fun a b h => by
    rw [hθ, hθ] at h
    exact Units.ext (ZMod.val_injective m (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
  have hcyc : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow p hp h2 e
  obtain ⟨⟨_, g, hg, rfl⟩, hgen⟩ := IsCyclic.exists_generator (α := (Gal k).map θ)
  have hgal : GalOver k (k ⊔ IntermediateField.adjoin ℚ {ζ}) := ⟨le_sup_left, fun a ha b hb => by
    rw [Gal_sup] at hb ⊢
    have hb := Subgroup.mem_inf.1 hb
    refine Subgroup.mem_inf.2 ⟨(Gal k).mul_mem ((Gal k).mul_mem ha hb.1) ((Gal k).inv_mem ha), mem_Gal_adjoin.2 ?_⟩
    have := WeilDeligneTheory.B.fix_mu' hm hζ (mem_Gal_adjoin.1 hb.2) (e := a⁻¹ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl⟩
  obtain ⟨Q, hQ, hQB, -, φ, hφ, hφg⟩ := hC k _ inferInstance hgal g hg B' hB
  refine ⟨insert (placeUnderMaximalIdeal₃ k Q) T, Finset.disjoint_insert_left.2 ⟨(hB' Q hQB).1, hd⟩, fun u hu hTu => ?_⟩
  obtain ⟨y, hy, hf⟩ := hT u hu fun t ht => hTu t (Finset.mem_insert_of_mem ht)
  obtain ⟨c, hc⟩ := hTu _ (Finset.mem_insert_self _ _)
  obtain ⟨ε, hε, hφy⟩ := fix_root (hB' Q hQB).2 u hc hy hφ.1 (frob_Dec hφ)
  have hfix : ∀ h ∈ Gal k, h ζ = ζ → h (ε * y) = ε * y := fun h hh e => by
    rw [map_mul, hf h hh e, WeilDeligneTheory.B.fix_mu' hm hζ e hε]
  have hθφ : θ φ = θ g := hθ2 _ _ (by
    have := mem_Gal_adjoin.1 ((Gal_sup _ _ ▸ hφg : _ ∈ Gal k ⊓ _).2)
    rw [AlgEquiv.mul_apply] at this
    have h3 := congrArg φ this
    rw [← AlgEquiv.mul_apply, mul_inv_cancel] at h3
    exact h3.symm)
  have hall : ∀ h ∈ Gal k, h (ε * y) = ε * y := fun h hh => by
    obtain ⟨i, hi⟩ := hgen ⟨θ h, h, hh, rfl⟩
    have hi' : θ g ^ i = θ h := congrArg Subtype.val hi
    have h1 : (φ ^ (-i) * h) ζ = ζ := by
      have : θ (φ ^ (-i) * h) = θ 1 := by
        rw [map_mul, map_zpow, hθφ, zpow_neg, hi', inv_mul_cancel, map_one]
      exact hθ1 _ _ this
    have h2 := hfix _ (mul_mem (zpow_mem hφ.1 _) hh) h1
    have h3 : ∀ j : ℤ, (φ ^ j) (ε * y) = ε * y := fun j => by
      have : φ ∈ MulAction.stabilizer G (ε * y) := hφy
      exact zpow_mem this j
    rw [AlgEquiv.mul_apply] at h2
    have h4 := congrArg (φ ^ i) h2
    rw [← AlgEquiv.mul_apply, zpow_neg, mul_inv_cancel, h3] at h4
    exact h4
  have hmem := mem_of_fixed hall
  have h0 : (⟨ε * y, hmem⟩ : k) ^ m = u := Subtype.ext (by
    change (ε * y) ^ m = _
    rw [mul_pow, hε, one_mul, hy])
  have h00 : (⟨ε * y, hmem⟩ : k) ≠ 0 := fun e => u.ne_zero (by rw [← h0, e, zero_pow hm.ne'])
  exact ⟨Units.mk0 _ h00, Units.ext (by simpa using h0.symm)⟩

theorem selmer {N : ℕ} (hN : Odd N) (S B : Finset (HeightOneSpectrum (𝓞 k))) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ ∀ u : kˣ, (∀ v ∉ S, (N : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ c : k, t.valuation k (c ^ N / u - 1) < 1) → ∃ b : kˣ, u = b ^ N := by
  induction N using Nat.recOnPosPrimePosCoprime generalizing B with
  | prime_pow p e hp he =>
    exact selmer_prime_power_trivial hC k hp (fun h => by
      subst h
      exact (Nat.not_even_iff_odd.2 hN) (Even.pow_of_ne_zero (by decide) he.ne')) he S B
  | zero => exact absurd hN (by decide)
  | one => exact ⟨∅, by simp, fun u _ _ => ⟨u, by simp⟩⟩
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨h1, h2⟩ := Nat.odd_mul.1 hN
    obtain ⟨T₁, d₁, p₁⟩ := iha h1 B
    obtain ⟨T₂, d₂, p₂⟩ := ihb h2 B
    refine ⟨T₁ ∪ T₂, Finset.disjoint_union_left.2 ⟨d₁, d₂⟩, fun u hu hT => ?_⟩
    obtain ⟨x, hx⟩ := p₁ u (fun v hv => dvd_trans (by simp) (hu v hv)) fun t ht => by
      obtain ⟨c, hc⟩ := hT t (Finset.mem_union_left _ ht)
      exact ⟨c ^ b, by rw [← pow_mul, mul_comm b]; exact hc⟩
    obtain ⟨y, hy⟩ := p₂ u (fun v hv => dvd_trans (by simp) (hu v hv)) fun t ht => by
      obtain ⟨c, hc⟩ := hT t (Finset.mem_union_right _ ht)
      exact ⟨c ^ a, by rw [← pow_mul]; exact hc⟩
    have hz : (a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b = 1 := by
      have := Nat.gcd_eq_gcd_ab a b
      rw [Nat.Coprime.gcd_eq_one hab] at this
      exact_mod_cast this.symm
    refine ⟨y ^ Nat.gcdA a b * x ^ Nat.gcdB a b, ?_⟩
    have h3 : u = u ^ ((a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b) := by rw [hz, zpow_one]
    rw [zpow_add] at h3
    have e1 : (y ^ Nat.gcdA a b) ^ ((a * b : ℕ) : ℤ) = u ^ ((a : ℤ) * Nat.gcdA a b) := by
      rw [hy, ← zpow_natCast y b, ← zpow_mul, ← zpow_mul]
      congr 1
      push_cast
      ring
    have e2 : (x ^ Nat.gcdB a b) ^ ((a * b : ℕ) : ℤ) = u ^ ((b : ℤ) * Nat.gcdB a b) := by
      rw [hx, ← zpow_natCast x a, ← zpow_mul, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, ← zpow_natCast, ← zpow_natCast, e1, e2]
    exact h3
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
section

open scoped NumberField Pointwise Classical Topology WithZeroTopology
open IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

lemma approx' {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (u : kˣ)
    (x : v.adicCompletion k) (h : Valued.v (x ^ r / algebraMap k _ (u : k) - 1) < 1) :
    ∃ c : k, v.valuation k (c ^ r / u - 1) < 1 := by
  have hu0 : algebraMap k (v.adicCompletion k) (u : k) ≠ 0 := by simp
  have hc : Continuous fun w : v.adicCompletion k => w ^ r / algebraMap k _ (u : k) - 1 := by fun_prop
  have ho : IsOpen {y : v.adicCompletion k | Valued.v y < 1} := (isOpen_Iio (a := (1 : WithZero (Multiplicative ℤ)))).preimage
    (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective k))
  have hn := (hc.isOpen_preimage _ ho).mem_nhds (show x ∈ _ from h)
  obtain ⟨c, hc⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).mem_nhds hn
  refine ⟨c, ?_⟩
  rw [← valued_loc]
  have e : algebraMap k (v.adicCompletion k) (c ^ r / u - 1) = algebraMap k _ c ^ r / algebraMap k _ (u : k) - 1 := by simp
  rw [e]
  exact hc

lemma ord_eq_od_loc {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) : ord v u = od (CharactersWithLocalConditions.loc v u) := by
  rw [ord_eq]; rfl

lemma units_div (n : ℕ) (hn : n ≠ 0) : Function.Surjective fun a : ℂˣ => a ^ n := fun a => by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (Nat.pos_of_ne_zero hn)
  have : y ≠ 0 := fun e => a.ne_zero (by rw [← hy, e, zero_pow hn])
  exact ⟨Units.mk0 y this, Units.ext hy⟩

theorem ex_mu (hC : Chebotarev) (k : Fld) [NumberField k] {N : ℕ} (hN : Odd N)
    (A : Finset (HeightOneSpectrum (𝓞 k))) (z : ℂˣ) (hz : z ^ N = 1) (g : HeightOneSpectrum (𝓞 k) → ℤ) :
    ∃ ω : IdeleGroup₄ k →* ℂˣ, ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω ∧ (∀ a, ω a ^ N = 1) ∧ ∀ v ∈ A, ∀ x, ω (atI v x) = z ^ (g v * od x) := by
  obtain ⟨T, hd, hT⟩ := selmer hC k hN A A
  have N0 : N ≠ 0 := hN.pos.ne'
  let lv : HeightOneSpectrum (𝓞 k) → IdeleGroup₄ k →* ℂˣ := fun v => MonoidHom.mk'
    (fun a => z ^ (g v * od (evI v a))) fun a b => by
      rw [map_mul, completion_ord_mul, mul_add, zpow_add]
  let l₀ : IdeleGroup₄ k →* ℂˣ := ∏ v ∈ A, lv v
  have hl₀ : ∀ a, l₀ a = ∏ v ∈ A, z ^ (g v * od (evI v a)) := fun a => by
    simp only [l₀, MonoidHom.finsetProd_apply]; rfl
  let U : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ (A : Set _) ⊓ ⨅ t, ⨅ _ : t ∈ T, (U1 t).comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (A : Set _) ∧ ∀ t ∈ T, evI t a ∈ U1 t := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  have hod : ∀ (v : HeightOneSpectrum (𝓞 k)) (a : (FinitePlaceCompletion v)ˣ), Valued.v (a : FinitePlaceCompletion v) = 1 → od a = 0 := fun v a h => by
    change -WithZero.log (Valued.v (a : FinitePlaceCompletion v)) = 0
    rw [h, WithZero.log_one, neg_zero]
  obtain ⟨μ, hμ⟩ := extend_div units_div (U.subtype.coprod ((principalIdele₄ k).coprod (powMonoidHom N : IdeleGroup₄ k →* IdeleGroup₄ k)))
    ((l₀.comp U.subtype).comp (MonoidHom.fst U (kˣ × IdeleGroup₄ k))) (by
    rintro ⟨b, u, w⟩ hz'
    have hz1 : (b : IdeleGroup₄ k) * (principalIdele₄ k u * w ^ N) = 1 := hz'
    obtain ⟨h1, h2⟩ := (mU _).1 b.2
    have ev : ∀ v, evI v (b : IdeleGroup₄ k) * (CharactersWithLocalConditions.loc v u * evI v w ^ N) = 1 := fun v => by
      have := congrArg (evI v) hz1
      rwa [map_mul, map_mul, map_pow, ideleComponent_principalIdele₂, map_one] at this
    have ev2 : ∀ v, od (evI v (b : IdeleGroup₄ k)) + (ord v u + N * od (evI v w)) = 0 := fun v => by
      have := congrArg od (ev v)
      rw [completion_ord_mul, completion_ord_mul, ← zpow_natCast, completion_ord_zpow, hod v 1 (by simp)] at this
      rw [ord_eq_od_loc v u]
      exact this
    obtain ⟨b₀, hb₀⟩ := hT u (fun v hv => by
      have := ev2 v
      rw [hod _ _ (mem_idelesUnitOutside₂.1 h1 v (by simpa using hv))] at this
      exact ⟨-od (evI v w), by linarith⟩) fun t ht => by
        apply approx' t u ((evI t w)⁻¹ : (FinitePlaceCompletion t)ˣ)
        have h3 := h2 t ht
        have h4 : ((((evI t w)⁻¹ : (FinitePlaceCompletion t)ˣ) : FinitePlaceCompletion t) ^ N / algebraMap k _ (u : k)) = (evI t (b : IdeleGroup₄ k) : FinitePlaceCompletion t) := by
          have := congrArg (Units.val) (ev t)
          simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at this
          have e3 : ((CharactersWithLocalConditions.loc t u : (FinitePlaceCompletion t)ˣ) : FinitePlaceCompletion t) = algebraMap k _ (u : k) := rfl
          rw [e3] at this
          have e0 : algebraMap k (FinitePlaceCompletion t) (u : k) ≠ 0 := by simp
          have e1 : ((evI t w : (FinitePlaceCompletion t)ˣ) : FinitePlaceCompletion t) ≠ 0 := Units.ne_zero _
          rw [Units.val_inv_eq_inv_val, inv_pow]
          field_simp
          linear_combination -this
        rw [h4]
        exact h3
    change l₀ (b : IdeleGroup₄ k) = 1
    rw [hl₀]
    refine Finset.prod_eq_one fun v _ => ?_
    have h5 := ev2 v
    have h6 : ord v u = N * ord v b₀ := by
      rw [hb₀, ord_eq_od_loc, ord_eq_od_loc, map_pow, ← zpow_natCast, completion_ord_zpow]
    have h7 : od (evI v (b : IdeleGroup₄ k)) = N * (-(ord v b₀ + od (evI v w))) := by
      rw [h6] at h5; linarith
    rw [h7, mul_left_comm, zpow_mul, zpow_natCast, hz, one_zpow])
  have hU : ∀ a ∈ U, μ a = l₀ a := fun a ha => by simpa using hμ (⟨a, ha⟩, 1, 1)
  have hp : ∀ u, μ (principalIdele₄ k u) = 1 := fun u => by simpa using hμ (1, u, 1)
  have hN' : ∀ a, μ a ^ N = 1 := fun a => by
    have := hμ (1, 1, a)
    simpa using this
  refine ⟨μ, ⟨?_, hp⟩, hN', fun v hv x => ?_⟩
  · refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ T, evI v a ∈ U1 v := (eventually_all_finset T).2 fun v _ =>
      ((open_U1 v).preimage (continuous_ideleComponent₄ v)).mem_nhds (by simp)
    filter_upwards [this, (isOpen_idelesUnitOutside (∅ : Set _)).mem_nhds (one_mem _)] with a h1 h2
    have h3 : a ∈ U := (mU a).2 ⟨mem_idelesUnitOutside₂.2 fun v _ => mem_idelesUnitOutside₂.1 h2 v (by simp), h1⟩
    change μ a = 1
    rw [hU a h3, hl₀]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [hod _ _ (mem_idelesUnitOutside₂.1 h2 v (by simp))]
    simp
  · have h1 : atI v x ∈ U := (mU _).2 ⟨mem_idelesUnitOutside₂.2 fun w hw => by
      have hne : w ≠ v := fun e => hw (by rw [e]; exact hv)
      rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hne]; simp,
      fun t ht => by
        have hne : t ≠ v := fun e => Finset.disjoint_left.1 hd ht (by rw [e]; exact hv)
        rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hne]
        exact one_mem _⟩
    rw [hU _ h1, hl₀, Finset.prod_eq_single v, ClassFieldsTheory.B.finiteComponent_localIdele]
    · intro w _ hw
      rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hw]
      simp [od]
    · exact fun h => (h hv).elim
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped NumberField Pointwise Classical Topology WithZeroTopology
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

theorem hy : ClassFieldsTheory.S.Hy := ClassFieldsTheory.S.hy ClassFieldsTheory.firstInequality_holds ClassFieldsTheory.heckeFunctionalEquation_holds₃
theorem cheb : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂

section
variable {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K)

theorem od_nW_eq_one_or_two_mul (hi : (Gal K).relIndex (Gal F) = 2) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ placesOver₅ h v) : ∃ f : ℕ, (f = 1 ∨ f = 2) ∧ ∀ b, od (localNormAtPlace h v w b) = f * od b := by
  let x := mvP (ptV F v) _ (ptV K w).max (over_of hw)
  have l : x.IsLocalExtension (ptV K w) := ⟨h, rfl⟩
  obtain ⟨-, f, f0, hf, -⟩ := weil.sub _ _ l
  refine ⟨f, ?_, fun b => WeilDeligneTheory.L.ord_localNorm l f0 (hf.trans rfl) (coe_localUnitNorm hw b)⟩
  have h1 := WeilDeligneTheory.L.relIndex_eq_inertia_relIndex_mul l f0 (hf.trans rfl)
  rw [ab_D l, Subgroup.inf_relIndex_left] at h1
  have hD : x.D ≤ Gal F := loc_le
  have : ((Gal K).subgroupOf (Gal F)).Normal := Subgroup.normal_of_index_eq_two hi
  have h2 : (Gal K).relIndex x.D ∣ 2 := by
    have := Subgroup.relIndex_dvd_index_of_normal ((Gal K).subgroupOf (Gal F)) (x.D.subgroupOf (Gal F))
    rwa [Subgroup.relIndex_subgroupOf hD, show ((Gal K).subgroupOf (Gal F)).index = 2 from hi] at this
  have h3 : (Gal K).relIndex x.D = _ := h1
  rw [h3] at h2
  exact (Nat.dvd_prime Nat.prime_two).1 (dvd_trans (Dvd.intro_left _ rfl) h2)
end

theorem ex_L {F : Fld} [NumberField F] {N : ℕ} (hN : Odd N)
    (A : Finset (HeightOneSpectrum (𝓞 F))) (z : ℂˣ) (hz : z ^ N = 1) (g : HeightOneSpectrum (𝓞 F) → ℤ) :
    ∃ (ω : IdeleGroup₄ F →* ℂˣ) (χ : Gal F →* ℂˣ) (F' : Fld), IsOpenKernelHeckeCharacter₃ ω ∧ (∀ a, ω a ^ N = 1) ∧
      (∀ v ∈ A, ∀ x, ω (atI v x) = z ^ (g v * od x)) ∧ AbG F F' ∧ Cut χ F' ∧ IsArtinMapAlmostEverywhere F χ ω ∧ ∀ s, χ s ^ N = 1 := by
  obtain ⟨ω, hk, h1, h2⟩ := ex_mu cheb F hN A z hz g
  have H := hy
  have hfi := (H.os F _ hk.1).2.2.1 (by rintro _ ⟨u, rfl⟩; exact hk.2 u)
  obtain ⟨L₀, hL₀, e⟩ := H.ge F ω.ker hk.1 hfi (by rintro _ ⟨u, rfl⟩; exact hk.2 u)
  have hle : IdeleNormGroup F L₀ ≤ ω.ker := sup_le ((Subgroup.closure_le _).2 fun a ha =>
    (e a).2 ⟨1, a, ha, by simp⟩) (by rintro _ ⟨u, rfl⟩; exact hk.2 u)
  obtain ⟨χ, o, hw⟩ := isOfGaloisCharacter_of_ideleNormGroup_le H.toHyp hL₀ hle
  obtain ⟨F', hF', c⟩ := o.cut
  obtain ⟨-, -, r⟩ := hw.spec H.toHyp hF' c
  refine ⟨ω, χ, F', hk, h1, h2, hF', c, hw, fun s => ?_⟩
  obtain ⟨a, ha⟩ : χ s ∈ ω.range := r ▸ ⟨s, rfl⟩
  rw [← ha]; exact h1 a
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped NumberField Pointwise Classical Topology WithZeroTopology
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

section
variable {k : Type} [Field k] [NumberField k]
def HigherUnitGroup₃ (v : HeightOneSpectrum (𝓞 k)) (m : ℕ) : Subgroup (v.adicCompletion k)ˣ where
  carrier := {b | Valued.v ((b : v.adicCompletion k) - 1) < WithZero.exp (-(m : ℤ))}
  one_mem' := by simp [WithZero.exp_ne_zero]
  mul_mem' {x y} hx hy := by
    have hm : WithZero.exp (-(m : ℤ)) ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have h1 : Valued.v (x : v.adicCompletion k) = 1 := v_one (hx.trans_le hm)
    simp only [Set.mem_setOf_eq, Units.val_mul] at hx hy ⊢
    rw [show (x : v.adicCompletion k) * y - 1 = x * (y - 1) + (x - 1) by ring]
    exact Valuation.map_add_lt _ (by rwa [map_mul, h1, one_mul]) hx
  inv_mem' {x} hx := by
    have hm : WithZero.exp (-(m : ℤ)) ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have h1 : Valued.v (x : v.adicCompletion k) = 1 := v_one (hx.trans_le hm)
    have h0 := x.ne_zero
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val] at hx ⊢
    rw [show (x : v.adicCompletion k)⁻¹ - 1 = -(x - 1) * (x : v.adicCompletion k)⁻¹ by field_simp; ring,
      map_mul, map_inv₀, h1, Valuation.map_neg]
    simpa using hx

lemma isOpen_higherUnitGroup₃ (v : HeightOneSpectrum (𝓞 k)) (m : ℕ) : IsOpen (HigherUnitGroup₃ v m : Set (v.adicCompletion k)ˣ) := by
  have hc : Continuous fun b : (v.adicCompletion k)ˣ => Valued.v ((b : v.adicCompletion k) - 1) :=
    (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective k)).comp (by fun_prop)
  exact (isOpen_Iio (a := WithZero.exp (-(m : ℤ)))).preimage hc

lemma exists_higherUnitGroup_le {v : HeightOneSpectrum (𝓞 k)} {V : Subgroup (v.adicCompletion k)ˣ} (h : IsOpen (V : Set (v.adicCompletion k)ˣ)) :
    ∃ m, HigherUnitGroup₃ v m ≤ V := by
  have h1 : (V : Set (v.adicCompletion k)ˣ) ∈ 𝓝 1 := h.mem_nhds (one_mem _)
  rw [Units.isEmbedding_val₀.nhds_eq_comap, mem_comap] at h1
  obtain ⟨s, hs, hV⟩ := h1
  have h2 : (fun y : v.adicCompletion k => y + 1) ⁻¹' s ∈ 𝓝 0 :=
    (continuous_add_right (1 : v.adicCompletion k)).continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 h2
  have hne : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 := by simp
  refine ⟨(WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)).natAbs, fun x hx => hV ?_⟩
  have := hγ (show (x : v.adicCompletion k) - 1 ∈ _ by
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    refine lt_of_lt_of_le hx (le_of_le_of_eq ?_ (WithZero.exp_log hne))
    rw [WithZero.exp_le_exp]
    omega)
  simpa using this
end

section
variable {K : Fld} [NumberField K]

theorem ex_q (H : ClassFieldsTheory.S.Hy) (ν : IdeleGroup₄ K →* ℂˣ) (hν : IsOpenKernelHeckeCharacter₃ ν) (β : IdeleGroup₄ K) (hβ : ν β = 1)
    (R : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) (X : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (π : (FinitePlaceCompletion q)ˣ) (b : Kˣ) (x : IdeleGroup₄ K), q ∉ X ∧ od π = 1 ∧
      β * atI q π = x * principalIdele₄ K b ∧ x ∈ IdelesUnitOutside₂ (∅ : Set _) ∧ (∀ t ∈ R, evI t x ∈ HigherUnitGroup₃ t m) ∧ ν x = 1 := by
  let U : Subgroup (IdeleGroup₄ K) := IdelesUnitOutside₂ (∅ : Set _) ⊓ (⨅ t, ⨅ _ : t ∈ R, (HigherUnitGroup₃ t m).comap (evI t)) ⊓ ν.ker
  have mU : ∀ a, a ∈ U ↔ (a ∈ IdelesUnitOutside₂ (∅ : Set _) ∧ ∀ t ∈ R, evI t a ∈ HigherUnitGroup₃ t m) ∧ ν a = 1 := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  have hUo : IsOpen (U : Set (IdeleGroup₄ K)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1, ∀ v ∈ R, evI v a ∈ HigherUnitGroup₃ v m := (eventually_all_finset R).2 fun v _ =>
      ((isOpen_higherUnitGroup₃ v m).preimage (continuous_ideleComponent₄ v)).mem_nhds (by simp)
    filter_upwards [this, (isOpen_idelesUnitOutside (∅ : Set _)).mem_nhds (one_mem _), hν.1.mem_nhds (one_mem _)] with a h1 h2 h3
    exact (mU a).2 ⟨⟨h2, h1⟩, h3⟩
  let Z : Subgroup (IdeleGroup₄ K) := U ⊔ (principalIdele₄ K).range
  have hZo : IsOpen (Z : Set (IdeleGroup₄ K)) := Subgroup.isOpen_mono le_sup_left hUo
  have hfi := (H.os K _ hZo).2.2.1 le_sup_right
  obtain ⟨M, hM, e⟩ := H.ge K Z hZo hfi le_sup_right
  obtain ⟨A, _, _, χ, ω, s₁, s₂, c, art, n⟩ := exists_artinMap_of_abelian H.toHyp hM
  have hZ : ∀ a, ω a = 1 → a ∈ Z := fun a ha => by
    have h1 : a ∈ IdeleNormGroup K M := n ▸ ha
    exact (e a).2 (((H.ng K M hM.2.1 (galois_of_abelian hM)).2 a).1 h1)
  obtain ⟨g, hg⟩ := s₁ (ω β)⁻¹
  obtain ⟨B', hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B X (one_ne_zero (α := ℕ))
  have := hM.2.1
  obtain ⟨Q, hQ, hQB, hI, φ, hφ, hφg⟩ := cheb K M hM.2.1 (galois_of_abelian hM) g g.2 B' hB
  obtain ⟨p, hp⟩ := (placeUnderMaximalIdeal₃ K Q).valuation_exists_uniformizer K
  have hp' : Valued.v (algebraMap K (FinitePlaceCompletion (placeUnderMaximalIdeal₃ K Q)) p) = WithZero.exp (-1 : ℤ) := by rw [valued_loc, hp]
  have hp0 : algebraMap K (FinitePlaceCompletion (placeUnderMaximalIdeal₃ K Q)) p ≠ 0 := fun e => by
    rw [e, map_zero] at hp'; exact WithZero.exp_ne_zero hp'.symm
  let π : (FinitePlaceCompletion (placeUnderMaximalIdeal₃ K Q))ˣ := Units.mk0 _ hp0
  have hπ : od π = 1 := completion_ord_eq_iff.2 hp'
  have h1 := art.2 (placeUnderMaximalIdeal₃ K Q) Q hQ rfl (fun s hs => (c s).2 (hI ⟨hs, s.2⟩)) ⟨φ, hφ.1⟩ hφ π
  rw [hπ, zpow_one] at h1
  have h2 : χ ⟨φ, hφ.1⟩ = χ g := by
    have e : (((⟨φ, hφ.1⟩ : Gal K)⁻¹ * g : Gal K) : G) = φ⁻¹ * g := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
    have := (c (⟨φ, hφ.1⟩⁻¹ * g)).2 (by rw [e]; exact hφg)
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  have h3 : ω (β * atI (placeUnderMaximalIdeal₃ K Q) π) = 1 := by
    rw [map_mul, h1, h2, hg, mul_inv_cancel]
  obtain ⟨x, hx, y, ⟨b, rfl⟩, hxy⟩ := Subgroup.mem_sup.1 (hZ _ h3)
  obtain ⟨⟨x1, x2⟩, x3⟩ := (mU x).1 hx
  exact ⟨placeUnderMaximalIdeal₃ K Q, π, b, x, (hB' Q hQB).1, hπ, hxy.symm, x1, x2, x3⟩
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped NumberField Pointwise Classical Topology WithZeroTopology
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B ClassFieldsTheory.I

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

section
variable {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K)

def un (w : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 F) :=
  have := (ptV K w).max
  placeUnderMaximalIdeal₃ F (ptV K w).P

lemma mem_placesOver_under (w : HeightOneSpectrum (𝓞 K)) : w ∈ placesOver₅ h (un (F := F) w) := by
  have e : (ptV K w).P.under (𝓞 K) = w.asIdeal := (ptV K w).ov
  rw [mem_plOver]
  conv_lhs => rw [← e]
  rfl
end

structure Ch (F K : Fld) [NumberField F] where
  le : F ≤ K
  ω : IdeleGroup₄ F →* ℂˣ
  χ : Gal F →* ℂˣ
  F' : Fld
  hk : IsOpenKernelHeckeCharacter₃ ω
  ab : AbG F F'
  cut : Cut χ F'
  art : IsArtinMapAlmostEverywhere F χ ω

namespace Ch
variable {F K : Fld} [NumberField F] [NumberField K] (c : Ch F K)
def L : Fld := c.F' ⊔ K
def ν : IdeleGroup₄ K →* ℂˣ := c.ω.comp (nI c.le)
abbrev ρ : Gal K →* ℂˣ := res c.le c.χ

lemma character_cuts_out_field : Cut c.ρ c.L := fun g => by
  rw [L, mem_Gal_sup]
  exact ⟨fun e => ⟨(c.cut ⟨g, Gal_anti c.le g.2⟩).1 e, g.2⟩, fun e => (c.cut ⟨g, Gal_anti c.le g.2⟩).2 e.1⟩

lemma abL : AbG K c.L := by
  have := c.ab.2.1
  refine ⟨le_sup_right, IntermediateField.finiteDimensional_sup _ _, fun a ha b hb => ?_⟩
  rw [L, mem_Gal_sup]
  exact ⟨c.ab.2.2 a (Gal_anti c.le ha) b (Gal_anti c.le hb),
    mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩

instance nfL : NumberField c.L := { to_finiteDimensional := c.abL.2.1 }

variable (H : ClassFieldsTheory.S.Hy)
include H
lemma weak_artin_reciprocity_character : IsArtinMapAlmostEverywhere K c.ρ c.ν := IsArtinMapAlmostEverywhere.norm H.toHyp (isN c.le) c.art
lemma isArtin_ker_eq_normGroup_range_eq : IsArt K c.ρ c.ν ∧ c.ν.ker = IdeleNormGroup K c.L ∧ c.ν.range = c.ρ.range :=
  (c.weak_artin_reciprocity_character H).spec H.toHyp c.abL c.character_cuts_out_field
omit H in
lemma nu_at {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 K)} (hw : w ∈ placesOver₅ c.le v) (x) :
    c.ν (atI w x) = c.ω (atI v (localNormAtPlace c.le v w x)) := by
  rw [ν, MonoidHom.comp_apply, ideleNormMap_localIdele hw]

lemma mem_localNormGroup_iff (t : HeightOneSpectrum (𝓞 K)) (y : (FinitePlaceCompletion t)ˣ) : y ∈ LocalNormGroupAt c.L t ↔ c.ν (atI t y) = 1 := by
  have l : (ptV K t).IsLocalExtension (yV c.L t) := ⟨c.abL.1, rfl⟩
  have h1 := (H.lg (ptV K t) (yV c.L t) l c.abL ℂˣ c.ρ c.ν c.character_cuts_out_field (c.isArtin_ker_eq_normGroup_range_eq H).1).1 y
  have h2 := Set.ext_iff.1 (localNorms_eq_localNormGroupAt (galois_of_abelian c.abL) t l rfl) y
  exact h2.symm.trans h1.symm

lemma ex_D (t : HeightOneSpectrum (𝓞 K)) (y : (FinitePlaceCompletion t)ˣ) : ∃ g ∈ (ptV K t).D, ∃ hg, c.ρ ⟨g, hg⟩ = c.ν (atI t y) := by
  have l : (ptV K t).IsLocalExtension (yV c.L t) := ⟨c.abL.1, rfl⟩
  obtain ⟨g, h1, h2⟩ := ((H.lg (ptV K t) (yV c.L t) l c.abL ℂˣ c.ρ c.ν c.character_cuts_out_field (c.isArtin_ker_eq_normGroup_range_eq H).1).2 _).1 ⟨y, rfl⟩
  exact ⟨g, h1, g.2, h2⟩
end Ch

section
variable {F K : Fld} [NumberField F] [NumberField K] (c : Ch F K)
  (hi : (Gal K).relIndex (Gal F) = 2) {N : ℕ} (hN : Odd N) (hp : ∀ a, c.ω a ^ N = 1)
  {v : HeightOneSpectrum (𝓞 F)} (hv : ∀ y, od y = 0 → c.ω (atI v y) = 1)
include hv hi

lemma nu_unit {w : HeightOneSpectrum (𝓞 K)} (hw : w ∈ placesOver₅ c.le v) (x) (hx : od x = 0) :
    c.ν (atI w x) = 1 := by
  obtain ⟨f, -, hf⟩ := od_nW_eq_one_or_two_mul c.le hi hw
  rw [c.nu_at hw, hv _ (by rw [hf, hx, mul_zero])]

include hN hp in
lemma nu_triv {w : HeightOneSpectrum (𝓞 K)} (hw : w ∈ placesOver₅ c.le v) (π) (hπ : od π = 1)
    (h1 : c.ν (atI w π) = 1) (y) : c.ω (atI v y) = 1 := by
  obtain ⟨f, hf1, hf⟩ := od_nW_eq_one_or_two_mul c.le hi hw
  rw [c.nu_at hw] at h1
  set y₀ := localNormAtPlace c.le v w π
  have hy₀ : od y₀ = f := by rw [hf, hπ, mul_one]
  have h2 : c.ω (atI v y) ^ f = 1 := by
    have h3 := hv (y ^ (f : ℤ) * y₀ ^ (-(od y))) (by
      rw [completion_ord_mul, completion_ord_zpow, completion_ord_zpow, hy₀]; ring)
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h1, one_zpow, mul_one, zpow_natCast] at h3
    exact h3
  have h3 := pow_gcd_eq_one.2 ⟨h2, hp (atI v y)⟩
  have h4 : Nat.gcd f N = 1 := by
    rcases hf1 with rfl | rfl
    · simp
    · exact Nat.Coprime.symm (Nat.coprime_two_right.2 hN)
  rwa [h4, pow_one] at h3
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped NumberField Pointwise Classical Topology WithZeroTopology
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B ClassFieldsTheory.I

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

section
variable {F K : Fld} [NumberField F] [NumberField K] (c : Ch F K) (H : ClassFieldsTheory.S.Hy) {N : ℕ}

include H in
lemma step_S (hN : 0 < N) {z : ℂˣ} (hz : IsPrimitiveRoot z N) {w : HeightOneSpectrum (𝓞 K)}
    (hw : ∀ y, c.ν (atI w y) = z ^ od y) (π : (FinitePlaceCompletion w)ˣ) (hπ : od π = 1) (a : Kˣ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (ha : od (evI w (principalIdele₄ K a)) = ε) :
    (∃ φ ∈ (ptV K w).D, ∃ hφ : φ ∈ Gal K, c.ρ ⟨φ, hφ⟩ = z ∧ ∀ j : ℕ, φ ^ j ∈ Gal c.L → N ∣ j) ∧
      ∀ j : ℕ, 0 < j → j < N → evI w (principalIdele₄ K (a ^ j)) ∉ LocalNormGroupAt c.L w := by
  refine ⟨?_, fun j j0 jN hj => ?_⟩
  · obtain ⟨g, h1, h2, h3⟩ := c.ex_D H w π
    rw [hw, hπ, zpow_one] at h3
    refine ⟨g, h1, h2, h3, fun j hj => ?_⟩
    have h4 := (c.character_cuts_out_field (⟨g, h2⟩ ^ j)).2 (by simpa using hj)
    rw [map_pow, h3] at h4
    exact hz.dvd_of_pow_eq_one j h4
  · rw [c.mem_localNormGroup_iff H, hw, map_pow, map_pow, ← zpow_natCast, completion_ord_zpow, ha] at hj
    have h1 : (N : ℤ) ∣ j * ε := (hz.zpow_eq_one_iff_dvd _).1 hj
    have h2 : (N : ℤ) ∣ j := by
      rcases hε with rfl | rfl
      · simpa using h1
      · simpa using h1
    have h3 : N ∣ j := by exact_mod_cast h2
    exact absurd (Nat.le_of_dvd j0 h3) (not_le.2 jN)

lemma cyc_of (hN : 0 < N) (hc : ∀ s, c.χ s ^ N = 1) {z : ℂˣ} (hz : IsPrimitiveRoot z N) (s : Gal K) (hs : c.ρ s = z) :
    (Gal c.L).relIndex (Gal K) = N ∧ IsCyclicQuotient₂ (Gal K) (Gal c.L) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hr : ∀ g, c.ρ g ∈ Subgroup.zpowers z := fun g => by
    rw [hz.zpowers_eq]
    exact (mem_rootsOfUnity _ _).2 (hc _)
  have hk : (Gal c.L).subgroupOf (Gal K) = c.ρ.ker := Subgroup.ext fun g => (c.character_cuts_out_field g).symm
  refine ⟨?_, s, s.2, fun g hg => ?_⟩
  · rw [Subgroup.relIndex, hk, Subgroup.index_ker]
    have : c.ρ.range = Subgroup.zpowers z := le_antisymm (by rintro _ ⟨g, rfl⟩; exact hr g)
      ((Subgroup.zpowers_le).2 ⟨s, hs⟩)
    rw [this, Nat.card_zpowers, hz.eq_orderOf]
  · obtain ⟨n, hn⟩ := hr ⟨g, hg⟩
    refine ⟨n, ?_⟩
    have hn' : z ^ n = c.ρ ⟨g, hg⟩ := hn
    have := (c.character_cuts_out_field ((s ^ n)⁻¹ * ⟨g, hg⟩)).1 (by
      rw [map_mul, map_inv, map_zpow, hs, hn', inv_mul_cancel])
    simpa using this
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped NumberField Pointwise Classical Topology WithZeroTopology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B ClassFieldsTheory.I

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

section
variable {K : Fld} [NumberField K]

lemma ord_eval_localIdele (w t : HeightOneSpectrum (𝓞 K)) (y : (FinitePlaceCompletion w)ˣ) :
    od (evI t (atI w y)) = if t = w then od y else 0 := by
  by_cases h : t = w
  · subst h
    rw [finiteComponent_localIdele, if_pos rfl]
  · rw [finiteComponent_localIdele_of_ne h, if_neg h]
    simp [od]

lemma ord_finset_prod {t : HeightOneSpectrum (𝓞 K)} {ι : Type} (s : Finset ι) (y : ι → (FinitePlaceCompletion t)ˣ) :
    od (∏ i ∈ s, y i) = ∑ i ∈ s, od (y i) := by
  induction s using Finset.induction_on with
  | empty => simp [od]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, completion_ord_mul, ih]

lemma ord_eval_principalIdele (t : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    od (evI t (principalIdele₄ K u)) = -WithZero.log (t.valuation K (u : K)) := by
  rw [ideleComponent_principalIdele₂]
  change -WithZero.log (Valued.v (algebraMap K (FinitePlaceCompletion t) (u : K))) = _
  rw [WeilDeligneTheory.F.val_alg]

lemma od_evI_prin_eq_sum_ite (Sh : Finset (HeightOneSpectrum (𝓞 K))) (u q : HeightOneSpectrum (𝓞 K))
    (π : ∀ t : HeightOneSpectrum (𝓞 K), (FinitePlaceCompletion t)ˣ) (hπ : ∀ t, od (π t) = 1) (πq : (FinitePlaceCompletion q)ˣ) (hπq : od πq = 1)
    (b : Kˣ) (x : IdeleGroup₄ K) (hE : ((∏ w ∈ Sh, atI w (π w)) * atI u (π u)) * atI q πq = x * principalIdele₄ K b)
    (hx : x ∈ IdelesUnitOutside₂ (∅ : Set _)) (t : HeightOneSpectrum (𝓞 K)) :
    od (evI t (principalIdele₄ K b)) = (if t ∈ Sh then 1 else 0) + (if t = u then 1 else 0) + (if t = q then 1 else 0) := by
  have h1 := congrArg (fun y => od (evI t y)) hE
  simp only [map_mul, map_prod, completion_ord_mul, ord_finset_prod, ord_eval_localIdele, hπ, hπq] at h1
  have h2 : od (evI t x) = 0 := by
    change -WithZero.log (Valued.v (evI t x : FinitePlaceCompletion t)) = 0
    rw [mem_idelesUnitOutside₂.1 hx t (by simp), WithZero.log_one, neg_zero]
  rw [h2, zero_add, Finset.sum_ite_eq] at h1
  exact h1.symm
end

section
variable {K : Fld} [NumberField K] [IsCMField ↥K]

lemma od_evI_prin_star (t : HeightOneSpectrum (𝓞 K)) (b bs : Kˣ) (h : (bs : K) = star (b : K)) :
    od (evI t (principalIdele₄ K bs)) = od (evI (conjPlace K t) (principalIdele₄ K b)) := by
  rw [ord_eval_principalIdele, ord_eval_principalIdele, h]
  exact congrArg (fun y => -WithZero.log y) (val_cPl t (b : K))

variable {F : Fld} [NumberField F] (hFK : F ≤ K) (hi : (Gal K).relIndex (Gal F) = 2)
  {c₀ : G} (hc1 : c₀ ∈ Gal F) (hstar : ∀ x : K, c₀ (x : Qb) = ((star x : K) : Qb))
include hFK hc1 hstar

lemma fix_star (y : F) : star (⟨y, hFK y.2⟩ : K) = ⟨y, hFK y.2⟩ :=
  Subtype.ext ((hstar _).symm.trans (mem_Gal.1 hc1 _ y.2))

lemma under_conjPlace (w : HeightOneSpectrum (𝓞 K)) : un (F := F) (conjPlace K w) = un w := by
  have h1 := mem_placesOver_under hFK w
  refine eq_of_mem_placesOver (mem_placesOver_under hFK (conjPlace K w)) ((mem_plOver hFK _).2 ?_)
  rw [← (mem_plOver hFK _).1 h1]
  ext x
  simp only [Ideal.mem_comap]
  have e : IsCMField.ringOfIntegersComplexConj K (RingOfIntegers.mapRingHom (IntermediateField.inclusion hFK).toRingHom x) =
      RingOfIntegers.mapRingHom (IntermediateField.inclusion hFK).toRingHom x := RingOfIntegers.ext
    (fix_star hFK hc1 hstar (x : F))
  change IsCMField.ringOfIntegersComplexConj K _ ∈ w.asIdeal ↔ _
  rw [e]

include hi in
lemma ex_u (X : Finset (HeightOneSpectrum (𝓞 F))) : ∃ (P : Ideal Zb) (_ : P.IsMaximal),
    placeUnderMaximalIdeal₃ F P ∉ X ∧ conjPlace K (placeUnderMaximalIdeal₃ K P) = placeUnderMaximalIdeal₃ K P := by
  obtain ⟨B', hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B X (one_ne_zero (α := ℕ))
  have hn : ((Gal K).subgroupOf (Gal F)).Normal := Subgroup.normal_of_index_eq_two hi
  have hG : GalOver F K := ⟨hFK, fun g hg n hn' => by
    have := hn.conj_mem ⟨n, Gal_anti hFK hn'⟩ hn' ⟨g, hg⟩
    simpa [Subgroup.mem_subgroupOf] using this⟩
  obtain ⟨Q, hQ, hQB, -, φ, hφ, hφg⟩ := cheb F K inferInstance hG c₀ hc1 B' hB
  refine ⟨Q, hQ, (hB' Q hQB).1, ?_⟩
  have hφK : ∀ x : K, φ (x : Qb) = c₀ x := fun x => by
    have := mem_Gal.1 hφg _ x.2
    rw [AlgEquiv.mul_apply] at this
    conv_lhs => rw [← this]
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl
  apply HeightOneSpectrum.ext
  ext a
  have e : algebraMap (𝓞 K) Zb (IsCMField.ringOfIntegersComplexConj K a) = φ • algebraMap (𝓞 K) Zb a :=
    RingOfIntegers.ext (by
      have h1 := hφK (a : K)
      rw [hstar] at h1
      exact h1.symm)
  have := frob_Dec hφ
  change algebraMap (𝓞 K) Zb (IsCMField.ringOfIntegersComplexConj K a) ∈ Q ↔ algebraMap (𝓞 K) Zb a ∈ Q
  rw [e]
  exact smul_mem_iff_of_Dec this _
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped NumberField Pointwise Classical Topology WithZeroTopology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B ClassFieldsTheory.I

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

lemma ex_z {N : ℕ} (hN : 0 < N) : ∃ z : ℂˣ, IsPrimitiveRoot z N := by
  have h := Complex.isPrimitiveRoot_exp N hN.ne'
  exact ⟨Units.mk0 _ (h.ne_zero hN.ne'), IsPrimitiveRoot.coe_units_iff.1 h⟩

lemma ex_unif {K : Type} [Field K] [NumberField K] (t : HeightOneSpectrum (𝓞 K)) : ∃ π : (FinitePlaceCompletion t)ˣ, od π = 1 := by
  obtain ⟨p, hp⟩ := t.valuation_exists_uniformizer K
  have hp' : Valued.v (algebraMap K (FinitePlaceCompletion t) p) = WithZero.exp (-1 : ℤ) := by rw [WeilDeligneTheory.F.val_alg, hp]
  have hp0 : algebraMap K (FinitePlaceCompletion t) p ≠ 0 := fun e => by
    rw [e, map_zero] at hp'; exact WithZero.exp_ne_zero hp'.symm
  exact ⟨Units.mk0 _ hp0, completion_ord_eq_iff.2 hp'⟩

lemma prod_z {ι : Type} (z : ℂˣ) (s : Finset ι) (e : ι → ℤ) : ∏ i ∈ s, z ^ e i = z ^ ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

section
variable {K : Fld} [NumberField K] [IsCMField ↥K] {F : Fld} [NumberField F] (hFK : F ≤ K)
  (hi : (Gal K).relIndex (Gal F) = 2) {c₀ : G} (hc1 : c₀ ∈ Gal F)
  (hstar : ∀ x : K, c₀ (x : Qb) = ((star x : K) : Qb))
include hFK hi hc1 hstar

theorem stage1 {N : ℕ} (hN : Odd N) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∈ S, conjPlace K w ≠ w ∧ conjPlace K w ∈ S) :
    ∃ (c : Ch F K) (z : ℂˣ) (A : Finset (HeightOneSpectrum (𝓞 F))) (u : HeightOneSpectrum (𝓞 K))
      (Sh : Finset (HeightOneSpectrum (𝓞 K))) (π : ∀ t : HeightOneSpectrum (𝓞 K), (FinitePlaceCompletion t)ˣ)
      (f : HeightOneSpectrum (𝓞 K) → ℕ),
      IsPrimitiveRoot z N ∧ (∀ a, c.ω a ^ N = 1) ∧ (∀ s, c.χ s ^ N = 1) ∧ conjPlace K u = u ∧ u ∉ S ∧
      (∀ t, od (π t) = 1) ∧ (∀ w ∈ S, un w ∈ A ∧ (∀ y, c.ν (atI w y) = (z ^ f w) ^ od y) ∧ (f w = 1 ∨ f w = 2)) ∧
      un u ∈ A ∧ (∀ v ∈ A, ∀ y, od y = 0 → c.ω (atI v y) = 1) ∧ (∀ w, w ∈ S ↔ w ∈ Sh ∨ conjPlace K w ∈ Sh) ∧
      (∀ w ∈ Sh, conjPlace K w ∉ Sh) ∧ c.ν ((∏ w ∈ Sh, atI w (π w)) * atI u (π u)) = 1 := by
  obtain ⟨z, hz⟩ := ex_z hN.pos
  let Sp := S.image (un (F := F))
  obtain ⟨P₀, hP₀, hu₁, hu₂⟩ := ex_u hFK hi hc1 hstar Sp
  set u := placeUnderMaximalIdeal₃ K P₀ with hud
  set u₀ := placeUnderMaximalIdeal₃ F P₀ with hu₀d
  have huu : un (F := F) u = u₀ := eq_of_mem_placesOver (mem_placesOver_under hFK u) ((mem_plOver hFK _).2 rfl)
  have huS : u ∉ S := fun e => (hS u e).1 hu₂
  choose f hf1 hf using fun w => od_nW_eq_one_or_two_mul hFK hi (mem_placesOver_under hFK w)
  obtain ⟨T, -, hT1, hT2⟩ := DefiniteUnitaryGroup.ex_half (conjPlace K) cPl_cPl (S : Set _) ∅ hS (Set.empty_subset _) (by simp)
  let Sh := S.filter (· ∈ T)
  have hSh : ∀ w, w ∈ S ↔ w ∈ Sh ∨ conjPlace K w ∈ Sh := fun w => by
    have h1 := hT1 w
    have h2 : conjPlace K w ∈ (S : Set _) ↔ w ∈ (S : Set _) := ⟨fun e => by
      simpa [cPl_cPl] using (hS _ e).2, fun e => (hS w e).2⟩
    simp only [Sh, Finset.mem_filter]
    simp only [Finset.mem_coe] at h1 h2
    tauto
  have hSh2 : ∀ w ∈ Sh, conjPlace K w ∉ Sh := fun w hw hc =>
    hT2 w (Finset.mem_filter.1 hw).2 (Finset.mem_filter.1 hc).2
  have hcop : Nat.gcd (f u) N = 1 := by
    rcases hf1 u with e | e <;> rw [e]
    · simp
    · exact Nat.Coprime.symm (Nat.coprime_two_right.2 hN)
  let Sg : ℤ := ∑ w ∈ Sh, (f w : ℤ)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℤ, (N : ℤ) ∣ g₀ * f u + Sg := by
    have h1 := Nat.gcd_eq_gcd_ab (f u) N
    rw [hcop] at h1
    refine ⟨-Sg * Nat.gcdA (f u) N, Sg * Nat.gcdB (f u) N, ?_⟩
    push_cast at h1
    linear_combination Sg * h1
  let g : HeightOneSpectrum (𝓞 F) → ℤ := fun v => if v = u₀ then g₀ else 1
  let A := insert u₀ Sp
  obtain ⟨ω, χ, F', hk, hp, hval, hab, hcut, hart, hχN⟩ := ex_L hN A z (hz.pow_eq_one) g
  let c : Ch F K := ⟨hFK, ω, χ, F', hk, hab, hcut, hart⟩
  have hν : ∀ t, un (F := F) t ∈ A → ∀ y, c.ν (atI t y) = z ^ (g (un t) * (f t * od y)) := fun t ht y => by
    rw [c.nu_at (mem_placesOver_under hFK t), show c.ω = ω from rfl, hval _ ht, hf]
  have hg1 : ∀ w ∈ S, un (F := F) w ∈ A ∧ g (un w) = 1 := fun w hw => by
    have h1 : un (F := F) w ∈ Sp := Finset.mem_image_of_mem _ hw
    exact ⟨Finset.mem_insert_of_mem h1, if_neg (fun e : un (F := F) w = u₀ => hu₁ (e ▸ h1))⟩
  choose π hπ using fun t : HeightOneSpectrum (𝓞 K) => ex_unif t
  refine ⟨c, z, A, u, Sh, π, f, hz, hp, hχN, hu₂, huS, hπ, fun w hw => ⟨(hg1 w hw).1, fun y => ?_, hf1 w⟩,
    huu ▸ Finset.mem_insert_self _ _, fun v hv y hy => ?_, hSh, hSh2, ?_⟩
  · rw [hν w (hg1 w hw).1, (hg1 w hw).2, one_mul, ← zpow_natCast, ← zpow_mul]
  · change ω _ = 1
    rw [hval v hv, hy, mul_zero, zpow_zero]
  · have e1 : ∀ w ∈ Sh, c.ν (atI w (π w)) = z ^ (f w : ℤ) := fun w hw => by
      have hwS := (Finset.mem_filter.1 hw).1
      rw [hν w (hg1 w hwS).1, (hg1 w hwS).2, hπ, one_mul, mul_one]
    have e2 : c.ν (atI u (π u)) = z ^ (g₀ * f u) := by
      rw [hν u (huu ▸ Finset.mem_insert_self _ _), hπ, mul_one, huu]
      simp only [g, if_true]
    rw [map_mul, map_prod, Finset.prod_congr rfl e1, e2, prod_z, ← zpow_add]
    exact (hz.zpow_eq_one_iff_dvd _).2 (by rw [add_comm]; exact hg₀)
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped NumberField Pointwise Classical Topology WithZeroTopology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B ClassFieldsTheory.I

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

lemma evI_prin_mem_Um_iff {K : Fld} [NumberField K] (t : HeightOneSpectrum (𝓞 K)) (u : Kˣ) (m : ℕ) :
    evI t (principalIdele₄ K u) ∈ HigherUnitGroup₃ t m ↔ t.valuation K ((u : K) - 1) < WithZero.exp (-(m : ℤ)) := by
  rw [ideleComponent_principalIdele₂]
  change Valued.v (algebraMap K (FinitePlaceCompletion t) (u : K) - 1) < _ ↔ _
  rw [← map_one (algebraMap K (FinitePlaceCompletion t)), ← map_sub, WeilDeligneTheory.F.val_alg]

lemma higherUnitGroup_antitone {K : Type} [Field K] [NumberField K] (t : HeightOneSpectrum (𝓞 K)) {m m' : ℕ} (h : m ≤ m') :
    HigherUnitGroup₃ t m' ≤ HigherUnitGroup₃ t m := fun _ hx => lt_of_lt_of_le hx (WithZero.exp_le_exp.2 (by omega))

lemma od_inv_eq_neg {K : Type} [Field K] [NumberField K] {t : HeightOneSpectrum (𝓞 K)} (y : (FinitePlaceCompletion t)ˣ) : od y⁻¹ = -od y := by
  have := completion_ord_zpow y (-1)
  simpa using this

section
variable {K : Fld} [NumberField K] [IsCMField ↥K] {F : Fld} [NumberField F] (hFK : F ≤ K)
  (hi : (Gal K).relIndex (Gal F) = 2) {c₀ : G} (hc1 : c₀ ∈ Gal F)
  (hstar : ∀ x : K, c₀ (x : Qb) = ((star x : K) : Qb))
include hFK hi hc1 hstar

theorem main_fld {N : ℕ} (hN : Odd N) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∈ S, conjPlace K w ≠ w ∧ conjPlace K w ∈ S) (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀ : w₀ ∈ S) :
    ∃ (c : Ch F K) (a : Kˣ), (∀ s, c.χ s ^ N = 1) ∧ (Gal c.L).relIndex (Gal K) = N ∧ IsCyclicQuotient₂ (Gal K) (Gal c.L) ∧
      (a : K) * star (a : K) = 1 ∧ (∀ t ∉ S, evI t (principalIdele₄ K a) ∈ LocalNormGroupAt c.L t) ∧
      ∀ w ∈ S, (∃ φ ∈ (ptV K w).D, ∀ j : ℕ, φ ^ j ∈ Gal c.L → N ∣ j) ∧
        ∀ j : ℕ, 0 < j → j < N → evI w (principalIdele₄ K (a ^ j)) ∉ LocalNormGroupAt c.L w := by
  have H := hy
  obtain ⟨c, z, A, u, Sh, π, f, hz, hp, hχ, hcu, huS, hπ, hSv, huA, hAu, hSh, hSh2, hβ⟩ :=
    stage1 hFK hi hc1 hstar hN S hS
  have hν := (c.isArtin_ker_eq_normGroup_range_eq H).1.1
  obtain ⟨S₀, hS₀⟩ := (H.os F _ c.hk.1).2.1
  have hunr : ∀ v, (v ∈ A ∨ v ∉ S₀) → ∀ y, od y = 0 → c.ω (atI v y) = 1 := by
    rintro v (hv | hv) y hy
    · exact hAu v hv y hy
    · refine hS₀ (atI v y) (localIdele_fst₂ v y) (fun v' => ?_) fun v' h' => ?_
      · change od _ = 0
        rw [ord_eval_localIdele]
        split_ifs
        · exact hy
        · rfl
      · exact finiteComponent_localIdele_of_ne (fun e : v' = v => hv (e ▸ h')) y
  let R := (S₀ \ A).biUnion (placesOver₅ c.le)
  choose mm hmm using fun t => exists_higherUnitGroup_le (V := (c.ν.comp (atI t)).ker) (hν.1.preimage (continuous_localIdele₄ t))
  let m := R.sup mm
  have hUm : ∀ t ∈ R, ∀ y ∈ HigherUnitGroup₃ t m, c.ν (atI t y) = 1 := fun t ht y hy =>
    hmm t (higherUnitGroup_antitone t (Finset.le_sup ht) hy)
  let X := (A ∪ S₀).biUnion (placesOver₅ c.le)
  obtain ⟨q, πq, b, x, hqX, hπq, hE, hx1, hx2, hx3⟩ := ex_q H c.ν hν _ hβ R m X
  have hq : c.ν (atI q πq) = 1 := by
    have := congrArg c.ν hE
    rwa [map_mul, hβ, one_mul, map_mul, hx3, hν.2, one_mul] at this
  have hod := od_evI_prin_eq_sum_ite Sh u q π hπ πq hπq b x hE hx1
  have hqA : un (F := F) q ∉ A ∪ S₀ := fun e => hqX (Finset.mem_biUnion.2 ⟨_, e, mem_placesOver_under hFK q⟩)
  have hqA1 : un (F := F) q ∉ A := fun e => hqA (Finset.mem_union_left _ e)
  have hqA2 : un (F := F) q ∉ S₀ := fun e => hqA (Finset.mem_union_right _ e)
  have hSq : ∀ w ∈ S, w ≠ q := fun w hw e => hqA1 (e ▸ (hSv w hw).1)
  have huq : u ≠ q := fun e => hqA1 (e ▸ huA)
  have hcS : ∀ t, conjPlace K t ∈ S ↔ t ∈ S := fun t =>
    ⟨fun e => by simpa [cPl_cPl] using (hS _ e).2, fun e => (hS t e).2⟩
  have hShS : ∀ t ∈ Sh, t ∈ S := fun t ht => (hSh t).2 (.inl ht)
  have hcu' : ∀ t, conjPlace K t = u ↔ t = u := fun t =>
    ⟨fun e => by rw [← cPl_cPl t, e, hcu], fun e => by rw [e, hcu]⟩
  let bs : Kˣ := Units.mk0 (star (b : K)) (star_ne_zero.2 b.ne_zero)
  let a : Kˣ := b * bs⁻¹
  have hoa : ∀ t, od (evI t (principalIdele₄ K a)) = od (evI t (principalIdele₄ K b)) - od (evI (conjPlace K t) (principalIdele₄ K b)) := fun t => by
    simp only [a, map_mul, map_inv, completion_ord_mul, od_inv_eq_neg]
    rw [od_evI_prin_star t b bs rfl, sub_eq_add_neg]
  have hW : ∀ w ∈ S, (∃ φ ∈ (ptV K w).D, ∃ hφ : φ ∈ Gal K, c.ρ ⟨φ, hφ⟩ = z ^ f w ∧ ∀ j : ℕ, φ ^ j ∈ Gal c.L → N ∣ j) ∧
      ∀ j : ℕ, 0 < j → j < N → evI w (principalIdele₄ K (a ^ j)) ∉ LocalNormGroupAt c.L w := fun w hw => by
    obtain ⟨-, h1, h2⟩ := hSv w hw
    have hz' : IsPrimitiveRoot (z ^ f w) N := hz.pow_of_coprime _ (by
      rcases h2 with e | e <;> rw [e]
      · simp
      · exact Nat.coprime_two_left.2 hN)
    have hcw : conjPlace K w ∈ S := (hS w hw).2
    have n1 : w ≠ u := fun e => huS (e ▸ hw)
    have n2 : conjPlace K w ≠ u := fun e => n1 ((hcu' w).1 e)
    have n3 := hSq w hw
    have n4 := hSq _ hcw
    obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ od (evI w (principalIdele₄ K a)) = ε := by
      rw [hoa, hod, hod]
      by_cases hh : w ∈ Sh
      · exact ⟨1, .inl rfl, by simp [hh, hSh2 w hh, n1, n2, n3, n4]⟩
      · have h3 : conjPlace K w ∈ Sh := ((hSh w).1 hw).resolve_left hh
        exact ⟨-1, .inr rfl, by simp [hh, h3, n1, n2, n3, n4]⟩
    exact step_S c H hN.pos hz' h1 (π w) (hπ w) a ε hε hεa
  obtain ⟨⟨φ, -, hφ, h3, -⟩, -⟩ := hW w₀ hw₀
  have hz0 : IsPrimitiveRoot (z ^ f w₀) N := hz.pow_of_coprime _ (by
    rcases (hSv w₀ hw₀).2.2 with e | e <;> rw [e]
    · simp
    · exact Nat.coprime_two_left.2 hN)
  obtain ⟨c1, c2⟩ := cyc_of c hN.pos hχ hz0 ⟨φ, hφ⟩ h3
  refine ⟨c, a, hχ, c1, c2, ?_, fun t ht => (c.mem_localNormGroup_iff H t _).2 ?_,
    fun w hw => ⟨let ⟨φ, h1, _, _, h4⟩ := (hW w hw).1; ⟨φ, h1, h4⟩, (hW w hw).2⟩⟩
  · have e : (a : K) = (b : K) * (star (b : K))⁻¹ := by simp [a, bs]
    have b0 : (b : K) ≠ 0 := b.ne_zero
    have b1 : star (b : K) ≠ 0 := star_ne_zero.2 b0
    rw [e, star_mul', star_inv₀, star_star]
    field_simp
  by_cases e1 : un (F := F) t = un q
  · have hall := nu_triv c hi hN hp (hunr _ (.inr hqA2)) (mem_placesOver_under hFK q) πq hπq hq
    have h1 : t ∈ placesOver₅ c.le (un q) := e1 ▸ mem_placesOver_under hFK t
    rw [c.nu_at h1, hall]
  by_cases e2 : un (F := F) t ∈ S₀ \ A
  · have hRun : ∀ t' ∈ R, un (F := F) t' ∈ S₀ \ A := fun t' ht' => by
      obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 ht'
      rwa [eq_of_mem_placesOver (mem_placesOver_under hFK t') hw]
    have htR : t ∈ R := Finset.mem_biUnion.2 ⟨_, e2, mem_placesOver_under hFK t⟩
    have hcR : conjPlace K t ∈ R := Finset.mem_biUnion.2 ⟨_, e2, under_conjPlace hFK hc1 hstar t ▸ mem_placesOver_under hFK (conjPlace K t)⟩
    have hb : ∀ t' ∈ R, evI t' (principalIdele₄ K b) ∈ HigherUnitGroup₃ t' m := fun t' ht' => by
      have h1 := Finset.mem_sdiff.1 (hRun t' ht')
      have n1 : t' ∉ Sh := fun e => h1.2 (hSv t' (hShS t' e)).1
      have n2 : t' ≠ u := fun e => h1.2 (e ▸ huA)
      have n3 : t' ≠ q := fun e => hqA2 (e ▸ h1.1)
      have h2 := congrArg (evI t') hE
      rw [map_mul, map_mul, map_mul, finiteComponent_localIdele_of_ne n2, finiteComponent_localIdele_of_ne n3, map_prod,
        Finset.prod_eq_one (fun w hw => finiteComponent_localIdele_of_ne (fun e : t' = w => n1 (e ▸ hw)) _), one_mul, one_mul] at h2
      have h3 : evI t' (principalIdele₄ K b) = (evI t' x)⁻¹ := eq_inv_of_mul_eq_one_right h2.symm
      rw [h3]
      exact inv_mem (hx2 t' ht')
    have hbs : evI t (principalIdele₄ K bs) ∈ HigherUnitGroup₃ t m := by
      rw [evI_prin_mem_Um_iff]
      have h1 := (evI_prin_mem_Um_iff _ _ _).1 (hb _ hcR)
      have h2 := val_cPl t ((b : K) - 1)
      have h3 : IsCMField.complexConj K ((b : K) - 1) = (bs : K) - 1 := by
        rw [map_sub, map_one]; rfl
      rw [h3] at h2
      rw [h2]
      exact h1
    refine hUm t htR _ ?_
    simp only [a, map_mul, map_inv]
    exact mul_mem (hb t htR) (inv_mem hbs)
  · have hv := hunr (un t) (by
      by_contra hc
      exact e2 (Finset.mem_sdiff.2 ⟨by_contra fun h => hc (.inr h), fun h => hc (.inl h)⟩))
    refine nu_unit c hi hv (mem_placesOver_under hFK t) _ ?_
    have n1 : t ∉ Sh := fun e => ht (hShS t e)
    have n2 : conjPlace K t ∉ Sh := fun e => ht ((hcS t).1 (hShS _ e))
    have n3 : t ≠ q := fun e => e1 (e ▸ rfl)
    have n4 : conjPlace K t ≠ q := fun e => e1 (by rw [← e, under_conjPlace hFK hc1 hstar])
    rw [hoa, hod, hod]
    simp [n1, n2, n3, n4, hcu']
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped NumberField Pointwise Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B ClassFieldsTheory.I

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

theorem ex_KF (E : Type) [Field E] [NumberField E] [IsCMField E] :
    ∃ (K F : Fld) (_ : NumberField K) (_ : IsCMField ↥K) (_ : NumberField F) (eK : E ≃+* K) (hFK : F ≤ K) (c₀ : G) (ψ₀ : Qb →+* ℂ),
      (∀ z, ψ₀ (c₀ z) = conj (ψ₀ z)) ∧ (Gal K).relIndex (Gal F) = 2 ∧ c₀ ∈ Gal F ∧ (∀ x : K, c₀ (x : Qb) = ((star x : K) : Qb)) ∧
      (∀ x : E, eK (star x) = star (eK x)) ∧
      ∀ (ψ : Qb →+* ℂ) (c₁ : G), (∀ z, ψ (c₁ z) = conj (ψ z)) →
        c₁ ∈ Gal F ∧ ∀ x : K, c₁ (x : Qb) = ((star x : K) : Qb) := by
  let f : E →ₐ[ℚ] Qb := IsAlgClosed.lift
  let K : Fld := f.fieldRange
  let eA : E ≃ₐ[ℚ] K := AlgEquiv.ofInjectiveField f
  let eK : E ≃+* K := eA.toRingEquiv
  have nK : NumberField K := NumberField.of_ringEquiv E K eK
  let Ep := maximalRealSubfield E
  let f' : Ep →ₐ[ℚ] Qb := (f.toRingHom.comp Ep.subtype).toRatAlgHom
  let F : Fld := f'.fieldRange
  let eF : Ep ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField f'
  have nF : NumberField F := NumberField.of_ringEquiv Ep F eF.toRingEquiv
  have hFK : F ≤ K := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  let _ : Algebra Ep K := (eK.toRingHom.comp Ep.subtype).toAlgebra
  have tc : IsTotallyComplex K := by
    let _ : Algebra E K := eK.toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra E K
  have qd : Algebra.IsQuadraticExtension Ep K := ⟨by
    rw [← Algebra.IsQuadraticExtension.finrank_eq_two Ep E]
    exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl Ep) eK (RingHom.ext fun _ => rfl)).symm⟩
  have cm : IsCMField K := IsCMField.ofCMExtension Ep K
  have hi : (Gal K).relIndex (Gal F) = 2 := by
    have h1 := Subgroup.relIndex_mul_index (Gal_anti hFK)
    have h3 : Module.finrank ℚ F = (Gal F).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb F
    have h4 : Module.finrank ℚ K = (Gal K).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb K
    rw [← h3, ← h4, ← eF.toLinearEquiv.finrank_eq, ← eA.toLinearEquiv.finrank_eq,
      ← Module.finrank_mul_finrank ℚ Ep E, Algebra.IsQuadraticExtension.finrank_eq_two Ep E, mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1
  let ψ₀ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c₀, hc₀⟩ := exists_conj ψ₀
  have hall : ∀ (ψ : Qb →+* ℂ) (c₁ : G), (∀ z, ψ (c₁ z) = conj (ψ z)) → ∀ x : K, c₁ (x : Qb) = ((star x : K) : Qb) :=
    fun ψ c₁ h x => ψ.injective (by
      have := IsCMField.complexEmbedding_complexConj K (ψ.comp K.val.toRingHom) x
      rw [h]
      exact this.symm)
  have hes : ∀ x : E, eK (star x) = star (eK x) := fun x => Subtype.ext (ψ₀.injective (by
    have h1 := IsCMField.complexEmbedding_complexConj E ((ψ₀.comp K.val.toRingHom).comp eK.toRingHom) x
    have h2 := IsCMField.complexEmbedding_complexConj K (ψ₀.comp K.val.toRingHom) (eK x)
    exact h1.trans h2.symm))
  have hF : ∀ (ψ : Qb →+* ℂ) (c₁ : G), (∀ z, ψ (c₁ z) = conj (ψ z)) → c₁ ∈ Gal F := fun ψ c₁ h => by
    refine mem_Gal.2 ?_
    rintro _ ⟨x, rfl⟩
    have h1 := hall ψ c₁ h (eK (x : E))
    rw [← hes, show star (x : E) = x from IsCMField.complexConj_apply_eq_self E x] at h1
    exact h1
  exact ⟨K, F, nK, cm, nF, eK, hFK, c₀, ψ₀, hc₀, hi, hF _ _ hc₀, hall _ _ hc₀, hes, fun ψ c₁ h => ⟨hF ψ c₁ h, hall ψ c₁ h⟩⟩
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped TensorProduct NumberField
open DefiniteUnitaryGroup.CyclicAlgebraConstruction

namespace TameTaylorWilesSystems.DivisionAlgebraExistence

theorem tensor_norm' {E L F F' : Type} [Field E] [Field L] [Field F] [Field F'] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] [Algebra E F] [Algebra F F'] [Algebra L F'] [Algebra E F'] [IsScalarTower E F F']
    [IsScalarTower E L F'] [FiniteDimensional F F'] [IsGalois F F']
    (hi : ∀ δ : F' ≃ₐ[F] F', (∀ x : L, δ (algebraMap L F' x) = algebraMap L F' x) → δ = 1) (b : F') :
    ∃ y : F ⊗[E] L, Algebra.norm F y = Algebra.norm F b := by
  classical
  let θ : F ⊗[E] L →ₐ[F] F' := Algebra.TensorProduct.lift (Algebra.ofId F F') (IsScalarTower.toAlgHom E L F')
    fun _ _ => Commute.all _ _
  let ρ : (F' ≃ₐ[F] F') →* (L ≃ₐ[E] L) := (AlgEquiv.restrictNormalHom L).comp
    (MonoidHom.mk' (fun δ : F' ≃ₐ[F] F' => δ.restrictScalars E) fun _ _ => rfl)
  have hρ : ∀ δ x, algebraMap L F' (ρ δ x) = δ (algebraMap L F' x) := fun δ x =>
    AlgEquiv.restrictNormal_commutes (δ.restrictScalars E) L x
  have h : ∀ (δ : F' ≃ₐ[F] F') g y, δ (θ (T F g y)) = θ (T F (ρ δ * g) y) := by
    intro δ g y
    induction y with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a x => simp [θ, T_tmul, hρ]
  have hρi : Function.Injective ρ :=
    (injective_iff_map_eq_one _).2 fun δ e => hi δ fun x => by rw [← hρ, e]; rfl
  have hθ1 : ∀ x : L, θ (1 ⊗ₜ x) = algebraMap L F' x := fun x => by simp [θ]
  have hs : Function.Surjective θ := by
    let J := IntermediateField.adjoin F (Set.range (algebraMap L F'))
    have hJ : J = ⊤ := by
      have e1 : J.fixingSubgroup = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun δ hδ => hi δ fun x =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hδ _
          (IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩)
      rw [← IsGalois.fixedField_fixingSubgroup J, e1]
      exact IntermediateField.fixedField_bot
    have e2 : J.toSubalgebra ≤ θ.range := by
      rw [IntermediateField.adjoin_toSubalgebra]
      exact Algebra.adjoin_le fun _ ⟨x, e⟩ => ⟨1 ⊗ₜ x, (hθ1 x).trans e⟩
    intro z
    exact e2 (by rw [hJ]; exact IntermediateField.mem_top) 
  have hTm : ∀ (g g' : L ≃ₐ[E] L) (y : F ⊗[E] L), T F g (T F g' y) = T F (g * g') y := fun g g' y => by
    induction y with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a x => simp [T_tmul]
  have hT1 : ∀ y : F ⊗[E] L, T F (1 : L ≃ₐ[E] L) y = y := fun y => by
    induction y with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a x => simp [T_tmul]
  have hT : ∀ g : L ≃ₐ[E] L, Function.Surjective (T F g) := fun g z =>
    ⟨T F g⁻¹ z, by rw [hTm, mul_inv_cancel, hT1]⟩
  have key : ∀ g, ∃ z, (g ∉ ρ.range → θ (T F g z) = 0) ∧ θ z ≠ 0 := fun g => by
    by_cases hg : g ∈ ρ.range
    · exact ⟨1, fun h => (h hg).elim, by simp⟩
    by_contra! hz
    let θg : F ⊗[E] L →ₐ[F] F' := θ.comp (T F g)
    have hsur : Function.Surjective θg := hs.comp (hT g)
    let e := Ideal.quotientKerAlgEquivOfSurjective (f := θg) hsur
    let q := Ideal.Quotient.liftₐ (RingHom.ker θg) θ (fun a ha => hz a fun _ => ha)
    let δ₀ : F' →ₐ[F] F' := q.comp e.symm.toAlgHom
    have hδ : ∀ x, δ₀ (θg x) = θ x := fun x => by
      have : e (Ideal.Quotient.mk _ x) = θg x := rfl
      rw [← this]
      change q (e.symm (e _)) = _
      rw [e.symm_apply_apply]
      rfl
    let δ : F' ≃ₐ[F] F' := AlgEquiv.ofBijective δ₀ (Algebra.IsAlgebraic.algHom_bijective δ₀)
    refine hg ⟨δ⁻¹, AlgEquiv.ext fun x => (algebraMap L F').injective ?_⟩
    rw [hρ]
    apply δ.injective
    change δ (δ.symm _) = δ₀ _
    rw [δ.apply_symm_apply, ← hθ1, ← hθ1, ← hδ]
    rfl
  choose z z1 z2 using key
  let e₀ := ∏ g, z g
  have he : θ e₀ ≠ 0 := by
    simp only [e₀, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun g _ => z2 g
  have he' : ∀ g ∉ ρ.range, θ (T F g e₀) = 0 := fun g hg => by
    simp only [e₀, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (z1 g hg)
  obtain ⟨c, hc⟩ := hs (θ e₀)⁻¹
  obtain ⟨b', hb'⟩ := hs b
  let y := (b' - 1) * c * e₀ + 1
  have hy : θ y = b := by
    simp only [y, map_add, map_mul, map_sub, map_one, hb', hc]
    field_simp
    ring
  have hy' : ∀ g ∉ ρ.range, θ (T F g y) = 1 := fun g hg => by
    simp only [y, map_add, map_mul, map_one, he' g hg, mul_zero, zero_add]
  refine ⟨y, (algebraMap F F').injective ?_⟩
  rw [← θ.commutes, norm_eq, map_prod, Algebra.norm_eq_prod_automorphisms]
  refine (Fintype.prod_of_injective ρ hρi (fun δ => δ b) _ (fun g hg => hy' g hg) fun δ => ?_).symm
  have := h δ 1 y
  rw [hT1, hy, mul_one] at this
  exact this

theorem tensor_field {E L F F' : Type} [Field E] [Field L] [Field F] [Field F'] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] [Algebra E F] [Algebra F F'] [Algebra L F'] [Algebra E F'] [IsScalarTower E F F']
    [IsScalarTower E L F'] [FiniteDimensional F F'] [IsGalois F F']
    (hi : ∀ δ : F' ≃ₐ[F] F', (∀ x : L, δ (algebraMap L F' x) = algebraMap L F' x) → δ = 1)
    (hd : Module.finrank E L ≤ Module.finrank F F') : IsField (F ⊗[E] L) := by
  let θ : F ⊗[E] L →ₐ[F] F' := Algebra.TensorProduct.lift (Algebra.ofId F F') (IsScalarTower.toAlgHom E L F')
    fun _ _ => Commute.all _ _
  have hθ1 : ∀ x : L, θ (1 ⊗ₜ x) = algebraMap L F' x := fun x => by simp [θ]
  have hs : Function.Surjective θ := by
    let J := IntermediateField.adjoin F (Set.range (algebraMap L F'))
    have hJ : J = ⊤ := by
      have e1 : J.fixingSubgroup = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun δ hδ => hi δ fun x =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hδ _
          (IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩)
      rw [← IsGalois.fixedField_fixingSubgroup J, e1]
      exact IntermediateField.fixedField_bot
    have e2 : J.toSubalgebra ≤ θ.range := by
      rw [IntermediateField.adjoin_toSubalgebra]
      exact Algebra.adjoin_le fun _ ⟨x, e⟩ => ⟨1 ⊗ₜ x, (hθ1 x).trans e⟩
    intro z
    exact e2 (by rw [hJ]; exact IntermediateField.mem_top)
  have hle : Module.finrank F (F ⊗[E] L) ≤ Module.finrank F F' := by rwa [Module.finrank_baseChange]
  have hinj : Function.Injective θ := by
    have h1 := θ.toLinearMap.finrank_range_add_finrank_ker
    have h2 : Module.finrank F (LinearMap.range θ.toLinearMap) = Module.finrank F F' := by
      have : LinearMap.range θ.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hs
      rw [this, finrank_top]
    have h3 : Module.finrank F (LinearMap.ker θ.toLinearMap) = 0 := by omega
    have := Submodule.finrank_eq_zero.1 h3
    exact LinearMap.ker_eq_bot.1 this
  have := (AlgEquiv.ofBijective θ ⟨hinj, hs⟩).toMulEquiv.isField (Field.toIsField F')
  exact this

section
open IsDedekindDomain NumberField WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement ClassFieldsTheory ClassFieldsTheory.I
variable {K M : Type} [Field K] [NumberField K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
  {k L : Fld} [NumberField k] [NumberField L] (eK : K ≃+* k) (eM : M ≃+* L)
  (he : ∀ a, (eM (algebraMap K M a) : Qb) = eK a)
include he
theorem local_norm_and_isField_tensor (hG : GalOver k L) (v : HeightOneSpectrum (𝓞 k)) (w : HeightOneSpectrum (𝓞 K))
    (hw : w = v.comap (RingOfIntegers.mapRingHom eK.toRingHom) (RingOfIntegers.mapRingEquiv eK).surjective) :
    (∀ a : Kˣ, evI v (principalIdele₄ k (Units.map eK.toMonoidHom a)) ∈ LocalNormGroupAt L v →
      ∃ t : FinitePlaceCompletion w ⊗[K] M, Algebra.norm (FinitePlaceCompletion w) t = algebraMap K _ (a : K)) ∧
    (∀ a : Kˣ, (∃ t : FinitePlaceCompletion w ⊗[K] M, Algebra.norm (FinitePlaceCompletion w) t = algebraMap K _ (a : K)) →
      evI v (principalIdele₄ k (Units.map eK.toMonoidHom a)) ∈ LocalNormGroupAt L v) ∧
    ∀ φ ∈ (ptV k v).D, (∀ j : ℕ, φ ^ j ∈ Gal L → Module.finrank K M ∣ j) → IsField (FinitePlaceCompletion w ⊗[K] M) := by
  subst hw
  let x := ptV k v
  let y := yV L v
  have l : x.IsLocalExtension y := ⟨hG.1, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x y l
  obtain ⟨g, r, rs, rk, -, rc⟩ := locGal x y l (fun g hg h hh => by
    rw [ab_D l] at hh ⊢
    exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), hG.2 g hg.2 h hh.2⟩) f hf
  obtain ⟨F, hF⟩ := PlaceLiesOverAlong₂.equiv (σ := eK) (v := v.comap (RingOfIntegers.mapRingHom eK.toRingHom) (RingOfIntegers.mapRingEquiv eK).surjective) (w := v) rfl
  let _ := f.toAlgebra
  have := fin_ext l.1 hf
  let _ : Algebra K x.K := ((algebraMap x.k x.K).comp eK.toRingHom).toAlgebra
  let _ : Algebra M y.K := ((algebraMap y.k y.K).comp eM.toRingHom).toAlgebra
  let _ : Algebra K y.K := (f.comp (algebraMap K x.K)).toAlgebra
  have : IsScalarTower K x.K y.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M y.K := IsScalarTower.of_algebraMap_eq fun c => hf.2 (eK c) (eM (algebraMap K M c)) (he c).symm
  let F' : FinitePlaceCompletion _ ≃ₐ[K] x.K := AlgEquiv.ofRingEquiv (f := F) hF.2
  let e := Algebra.TensorProduct.congr F' (AlgEquiv.refl : M ≃ₐ[K] M)
  have hi : ∀ δ : y.K ≃ₐ[x.K] y.K, (∀ c : M, δ (algebraMap M y.K c) = algebraMap M y.K c) → δ = 1 := fun δ hδ => by
    obtain ⟨s, rfl⟩ := rs δ
    refine (rk s).2 ?_
    rw [ab_D l]
    refine Subgroup.mem_inf.2 ⟨s.2, mem_Gal.2 fun c hc => ?_⟩
    have := (rc s ⟨c, hc⟩ ⟨_, map_mem hG ⟨s, s.2.2⟩ ⟨c, hc⟩⟩ rfl).symm
    have h2 := hδ (eM.symm ⟨c, hc⟩)
    change r s (algebraMap y.k y.K (eM (eM.symm _))) = algebraMap y.k y.K (eM (eM.symm _)) at h2
    rw [eM.apply_symm_apply] at h2
    exact congrArg Subtype.val ((algebraMap y.k y.K).injective (this.trans h2))
  have hN : ∀ t : FinitePlaceCompletion _ ⊗[K] M, Algebra.norm (FinitePlaceCompletion _) t = F.symm (Algebra.norm x.K (e t)) := fun t =>
    Algebra.norm_eq_of_equiv_equiv (A₂ := x.K) F e.toRingEquiv (RingHom.ext fun _ => rfl) t
  refine ⟨fun a ha => ?_, fun a ⟨t, ht⟩ => ?_, fun φ hφ ho => ?_⟩
  · have h1 : _ ∈ x.LocalNormGroup y := (Set.ext_iff.1 (localNorms_eq_localNormGroupAt hG v l rfl) _).2 ha
    obtain ⟨b, hb⟩ := h1
    rw [localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf)] at hb
    obtain ⟨t, ht⟩ := tensor_norm' (E := K) (L := M) (F := x.K) (F' := y.K) hi (b : y.K)
    refine ⟨e.symm t, ?_⟩
    rw [hN, e.apply_symm_apply, ht, ← hb]
    exact F.injective ((F.apply_symm_apply _).trans (hF.2 a).symm)
  · obtain ⟨b, hb⟩ := tensor_norm (E := K) (L := M) (F := x.K) (F' := y.K) hi (e t)
    have h3 := hN t
    rw [ht] at h3
    replace h3 := (congrArg F h3).trans (F.apply_symm_apply _)
    have h4 : (evI v (principalIdele₄ k (Units.map eK.toMonoidHom a)) : FinitePlaceCompletion v) = Algebra.norm x.K b :=
      (hF.2 a).symm.trans (h3.trans hb.symm)
    have b0 : b ≠ 0 := fun z => Units.ne_zero _ (h4.trans (by rw [z, Algebra.norm_zero]; rfl))
    exact Subgroup.subset_closure ⟨Units.mk0 b b0, h4.trans (localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf) b).symm⟩
  · have h5 : IsField (x.K ⊗[K] M) := tensor_field (E := K) (L := M) (F := x.K) (F' := y.K) hi (by
      rw [← IsGalois.card_aut_eq_finrank x.K y.K]
      have h6 : Module.finrank K M ∣ orderOf (r ⟨φ, hφ⟩) := ho _ (by
        have h7 : r (⟨φ, hφ⟩ ^ orderOf (r ⟨φ, hφ⟩)) = 1 := by rw [map_pow, pow_orderOf_eq_one]
        have h8 := (rk _).1 h7
        rw [ab_D l] at h8
        exact h8.2)
      exact (Nat.le_of_dvd Nat.card_pos (h6.trans (orderOf_dvd_natCard _))))
    exact e.toMulEquiv.isField h5
end
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
section

open scoped NumberField Pointwise Classical Topology TensorProduct
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B Filter ClassFieldsTheory ClassFieldsTheory.K ClassFieldsTheory.B ClassFieldsTheory.I

noncomputable section
namespace TameTaylorWilesSystems.DivisionAlgebraExistence

structure Cyc' (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E] (S : Finset (AutomorphyLiftingStatement.Pl E))
    (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] (σ : L ≃ₐ[E] L) (cL : L ≃+* L) (a : E) :
    Prop where
  gal : IsGalois E L
  dim : Module.finrank E L = n
  gen : ∀ τ : L ≃ₐ[E] L, τ ∈ Subgroup.zpowers σ
  conj : ∀ (φ : L →+* ℂ) x, φ (cL x) = star (φ x)
  norm1 : a * star a = 1
  out : ∀ w ∉ S, ∃ y : DefiniteUnitaryGroup.Ew E w ⊗[E] L, Algebra.norm (DefiniteUnitaryGroup.Ew E w) y = algebraMap E _ a
  fld : ∀ w ∈ S, IsField (DefiniteUnitaryGroup.Ew E w ⊗[E] L)
  inn : ∀ w ∈ S, ∀ j, 0 < j → j < n → ∀ y : DefiniteUnitaryGroup.Ew E w ⊗[E] L, Algebra.norm (DefiniteUnitaryGroup.Ew E w) y ≠ algebraMap E _ (a ^ j)

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Fld} [NumberField K] [IsCMField ↥K]
  (eK : E ≃+* K) (hes : ∀ x : E, eK (star x) = star (eK x))
include hes
theorem placeEquiv_conjPlace (v : HeightOneSpectrum (𝓞 K)) : AutomorphicRepresentationsGL.plE eK (conjPlace K v) = conjPlace E (AutomorphicRepresentationsGL.plE eK v) := by
  apply HeightOneSpectrum.ext
  ext x
  have e : RingOfIntegers.mapRingEquiv eK (IsCMField.ringOfIntegersComplexConj E x) =
      IsCMField.ringOfIntegersComplexConj K (RingOfIntegers.mapRingEquiv eK x) :=
    RingOfIntegers.ext (hes (x : E))
  change IsCMField.ringOfIntegersComplexConj K (RingOfIntegers.mapRingEquiv eK x) ∈ v.asIdeal ↔
    RingOfIntegers.mapRingEquiv eK (IsCMField.ringOfIntegersComplexConj E x) ∈ v.asIdeal
  rw [e]
end

section
variable {F K : Fld} [NumberField F] [NumberField K] (c : Ch F K) (hi : (Gal K).relIndex (Gal F) = 2)
include c hi
lemma conj_mem_galois_of_mem {g n : G} (hg : g ∈ Gal F) (hn : n ∈ Gal K) : g * n * g⁻¹ ∈ Gal K := by
  have h : ((Gal K).subgroupOf (Gal F)).Normal := Subgroup.normal_of_index_eq_two hi
  have := h.conj_mem ⟨n, Gal_anti c.le hn⟩ hn ⟨g, hg⟩
  simpa [Subgroup.mem_subgroupOf] using this
lemma conj_mem_galois_cutField {g n : G} (hg : g ∈ Gal F) (hn : n ∈ Gal c.L) : g * n * g⁻¹ ∈ Gal c.L := by
  have h1 := mem_Gal_sup.1 hn
  exact mem_Gal_sup.2 ⟨(galois_of_abelian c.ab).2 g hg n h1.1, conj_mem_galois_of_mem c hi hg h1.2⟩
lemma stab {g : G} (hg : g ∈ Gal F) {x : Qb} (hx : x ∈ c.L) : g x ∈ c.L := by
  refine mem_of_fixed fun n hn => ?_
  have h1 := mem_Gal.1 (conj_mem_galois_cutField c hi ((Gal F).inv_mem hg) hn) x hx
  have h2 := congrArg g h1
  simpa [AlgEquiv.mul_apply] using h2
omit hi
lemma complexConj_mem_galois_of_odd_order {N : ℕ} (hN : Odd N) (hχ : ∀ s, c.χ s ^ N = 1) (ψ : Qb →+* ℂ) {c₁ : G}
    (hc : ∀ z, ψ (c₁ z) = starRingEnd ℂ (ψ z)) (h1 : c₁ ∈ Gal F) : c₁ ∈ Gal c.F' := by
  have hsq : c₁ * c₁ = 1 := AlgEquiv.ext fun z => ψ.injective (by simp [hc])
  have e : c.χ ⟨c₁, h1⟩ ^ 2 = 1 := by
    have : (⟨c₁, h1⟩ * ⟨c₁, h1⟩ : Gal F) = 1 := Subtype.ext hsq
    rw [sq, ← map_mul, this, map_one]
  have h3 := pow_gcd_eq_one.2 ⟨e, hχ ⟨c₁, h1⟩⟩
  rw [Nat.Coprime.symm (Nat.coprime_two_right.2 hN) |> Nat.Coprime.gcd_eq_one, pow_one] at h3
  exact (c.cut _).1 h3
end

theorem exCyc {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} (hN : Odd N) (S : Finset (AutomorphyLiftingStatement.Pl E))
    (hS : S.Nonempty) (hs : ∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : FiniteDimensional E L) (σ : L ≃ₐ[E] L) (cL : L ≃+* L) (a : E),
      Cyc' N E S L σ cL a := by
  obtain ⟨K, F, nK, cm, nF, eK, hFK, c₀, ψ₀, hc₀, hi, hc1, hstar, hes, hconj⟩ := ex_KF E
  let e := AutomorphicRepresentationsGL.plE eK
  have he : ∀ v : HeightOneSpectrum (𝓞 K), e v = v.comap (RingOfIntegers.mapRingHom eK.toRingHom)
      (RingOfIntegers.mapRingEquiv eK).surjective := fun v => HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
  let S₁ := S.map e.symm.toEmbedding
  have hS₁ : ∀ v, v ∈ S₁ ↔ e v ∈ S := fun v => by
    simp only [S₁, Finset.mem_map_equiv, Equiv.symm_symm]
  have hcS : ∀ w ∈ S₁, conjPlace K w ≠ w ∧ conjPlace K w ∈ S₁ := fun w hw => by
    have h1 := hs _ ((hS₁ w).1 hw)
    refine ⟨fun h => h1.1 ?_, (hS₁ _).2 ?_⟩
    · rw [← placeEquiv_conjPlace eK hes, h]
    · rw [placeEquiv_conjPlace eK hes]; exact h1.2
  obtain ⟨w₀, hw₀⟩ := hS
  obtain ⟨c, a, hχ, hdeg, hcyc, ha1, hout, hin⟩ := main_fld hFK hi hc1 hstar hN S₁ hcS (e.symm w₀)
    ((hS₁ _).2 (by simpa using hw₀))
  have hG : GalOver K c.L := galois_of_abelian c.abL
  let M := IntermediateField.extendScalars hG.1
  have gal : IsGalois K M := DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.gal_ext hG
  have fd : FiniteDimensional K M := (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.nf_ext hG.1 c.abL.2.1).2
  let eM : M ≃+* c.L :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra E M := ((algebraMap K M).comp eK.toRingHom).toAlgebra
  have he' : ∀ x, (eM (algebraMap E M x) : Qb) = eK x := fun _ => rfl
  have hcomp : (algebraMap E M).comp (eK.symm : K →+* E) = ((RingEquiv.refl M : M ≃+* M) : M →+* M).comp (algebraMap K M) :=
    RingHom.ext fun x => by
      change algebraMap K M (eK (eK.symm x)) = _
      rw [eK.apply_symm_apply]; rfl
  have fdE : FiniteDimensional E M := Module.Finite.of_equiv_equiv eK.symm (RingEquiv.refl M) hcomp
  have galE : IsGalois E M := IsGalois.of_equiv_equiv hcomp
  have dim : Module.finrank E M = N :=
    ((Algebra.finrank_eq_of_equiv_equiv eK.symm (RingEquiv.refl M) hcomp).symm.trans
      (DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.deg_ext hG.1)).trans hdeg
  obtain ⟨ρ, rs, rk⟩ := ClassFieldsTheory.I.res_hom eK eM he'
  obtain ⟨σ₀, hσ₀, hgen⟩ := hcyc
  have gen : ∀ τ : M ≃ₐ[E] M, τ ∈ Subgroup.zpowers (ρ ⟨σ₀, hσ₀⟩) := fun τ => by
    obtain ⟨g, rfl⟩ := rs τ
    obtain ⟨n, hn⟩ := hgen g g.2
    have h1 : ρ ((⟨σ₀, hσ₀⟩ ^ n)⁻¹ * g) = 1 := (rk _).2 (by simpa using hn)
    rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at h1
    exact ⟨n, h1⟩
  have st : ∀ x : M, c₀ (x : Qb) ∈ c.L := fun x => stab c hi hc1 x.2
  have st' : ∀ x : M, c₀⁻¹ (x : Qb) ∈ c.L := fun x => stab c hi ((Gal F).inv_mem hc1) x.2
  let cL : M ≃+* M :=
    { toFun := fun x => ⟨c₀ x, st x⟩, invFun := fun x => ⟨c₀⁻¹ x, st' x⟩
      left_inv := fun x => Subtype.ext (by simp [AlgEquiv.aut_inv])
      right_inv := fun x => Subtype.ext (by simp [AlgEquiv.aut_inv])
      map_mul' := fun x y => Subtype.ext (map_mul c₀ (x : Qb) y)
      map_add' := fun x y => Subtype.ext (map_add c₀ (x : Qb) y) }
  let au : Eˣ := Units.map eK.symm.toRingHom.toMonoidHom a
  have hau : Units.map eK.toMonoidHom au = a := Units.ext (eK.apply_symm_apply _)
  have hv : ∀ w : AutomorphyLiftingStatement.Pl E, w = (e.symm w).comap (RingOfIntegers.mapRingHom eK.toRingHom)
      (RingOfIntegers.mapRingEquiv eK).surjective := fun w => by
    rw [← he, e.apply_symm_apply]
  have hvS : ∀ w : AutomorphyLiftingStatement.Pl E, e.symm w ∈ S₁ ↔ w ∈ S := fun w => by
    rw [hS₁, e.apply_symm_apply]
  refine ⟨M, inferInstance, inferInstance, fdE, ρ ⟨σ₀, hσ₀⟩, cL, eK.symm a, galE, dim, gen, fun φ x => ?_,
    eK.injective ?_, fun w hw => ?_, fun w hw => ?_, fun w hw j j0 jN y hy => ?_⟩
  · let _ : Algebra M ℂ := φ.toAlgebra
    have : Algebra.IsAlgebraic M Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) M
    let ψ : Qb →ₐ[M] ℂ := IsAlgClosed.lift
    have hψ : ∀ y : M, ψ (y : Qb) = φ y := fun y => ψ.commutes y
    obtain ⟨c₁, hc⟩ := exists_conj ψ.toRingHom
    obtain ⟨h1, h2⟩ := hconj _ c₁ hc
    have f1 := complexConj_mem_galois_of_odd_order c hN hχ _ hc h1
    have f0 := complexConj_mem_galois_of_odd_order c hN hχ ψ₀ hc₀ hc1
    have hn : c₁⁻¹ * c₀ ∈ Gal c.L := mem_Gal_sup.2 ⟨(Gal c.F').mul_mem ((Gal c.F').inv_mem f1) f0,
      mem_Gal.2 fun y hy => by
        have e1 := hstar ⟨y, hy⟩
        have e2 := h2 ⟨y, hy⟩
        change c₀ y = _ at e1
        change c₁ y = _ at e2
        rw [AlgEquiv.mul_apply, e1, ← e2]
        change (c₁⁻¹ * c₁) y = y
        rw [inv_mul_cancel]; rfl⟩
    have h3 := mem_Gal.1 hn (x : Qb) x.2
    have h4 : c₀ (x : Qb) = c₁ x := by
      have h6 := congrArg c₁ h3
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h6
      exact h6
    have h5 : ψ (c₀ (x : Qb)) = φ (cL x) := hψ (cL x)
    rw [← h5, h4, ← hψ x]
    exact hc _
  · rw [map_mul, hes, eK.apply_symm_apply, map_one]
    exact ha1
  · exact (local_norm_and_isField_tensor eK eM he' hG (e.symm w) w (hv w)).1 au (hau.symm ▸ hout _ (fun h => hw ((hvS w).1 h)))
  · obtain ⟨φ, h1, h2⟩ := (hin _ ((hvS w).2 hw)).1
    exact (local_norm_and_isField_tensor eK eM he' hG (e.symm w) w (hv w)).2.2 φ h1 (by rw [dim]; exact h2)
  · have := (local_norm_and_isField_tensor eK eM he' hG (e.symm w) w (hv w)).2.1 (au ^ j) ⟨y, by rw [Units.val_pow_eq_pow_val]; exact hy⟩
    rw [map_pow, hau] at this
    exact (hin _ ((hvS w).2 hw)).2 j j0 jN this
end TameTaylorWilesSystems.DivisionAlgebraExistence
end
end
section

open scoped TensorProduct NumberField WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction

namespace TameTaylorWilesSystems.DivisionAlgebraExistence

theorem fixed_p {k : Type} [Field k] [StarRing k] [Valued k ℤᵐ⁰] (hv : ∀ x : k, Valued.v (star x) = Valued.v x)
    {x b : k} (hx : Valued.v x = exp (-1 : ℤ)) (hb : Valued.v b ≤ 1) (hb' : Valued.v (star b - b) = 1) :
    ∃ p : k, star p = p ∧ Valued.v p = exp (-1 : ℤ) := by
  have hsx : Valued.v (star x) = exp (-1 : ℤ) := (hv x).trans hx
  have hbx : Valued.v (b * x) ≤ exp (-1 : ℤ) := by
    rw [map_mul, hx]; exact mul_le_of_le_one_left' hb
  have h1 : Valued.v (x + star x) ≤ exp (-1 : ℤ) := (Valuation.map_add _ _ _).trans (max_le hx.le hsx.le)
  have h2 : Valued.v (b * x + star (b * x)) ≤ exp (-1 : ℤ) :=
    (Valuation.map_add _ _ _).trans (max_le hbx (by rw [hv]; exact hbx))
  by_cases e1 : Valued.v (x + star x) = exp (-1 : ℤ)
  · exact ⟨x + star x, by simp [add_comm], e1⟩
  by_cases e2 : Valued.v (b * x + star (b * x)) = exp (-1 : ℤ)
  · exact ⟨b * x + star (b * x), by simp [add_comm], e2⟩
  exfalso
  have l1 := lt_of_le_of_ne h1 e1
  have l2 := lt_of_le_of_ne h2 e2
  have e3 : (b * x + star (b * x)) - b * (x + star x) = (star b - b) * star x := by
    rw [star_mul']; ring
  have h3 : Valued.v ((b * x + star (b * x)) - b * (x + star x)) < exp (-1 : ℤ) :=
    Valuation.map_sub_lt _ l2 (by
      rw [map_mul]; exact (mul_le_of_le_one_left' hb).trans_lt l1)
  rw [e3, map_mul, hb', one_mul, hsx] at h3
  exact lt_irrefl _ h3

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w : Pl E} (hw : conjPlace E w = w) {n : ℕ} (hU : UnitaryLift.Unr E)

include hU in
theorem ex_data : letI := placeCompletionStarRing C hw; ∃ b p : Ew E w, Valued.v b ≤ 1 ∧ Valued.v (star b - b) = 1 ∧
    star p = p ∧ Valued.v p = exp (-1 : ℤ) := by
  let _ := placeCompletionStarRing C hw
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  obtain ⟨b, hb⟩ := hU w hw
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer E
  have h1 : Valued.v (algebraMap E (Ew E w) (b : E)) ≤ 1 := by rw [v_alg]; exact w.valuation_le_one b
  have h2 : Valued.v (star (algebraMap E (Ew E w) (b : E)) - algebraMap E _ (b : E)) = 1 := by
    have : star (algebraMap E (Ew E w) (b : E)) = algebraMap E _ (star (b : E)) := cw_algebraMap_eq_algebraMap_star C hw _
    rw [this, ← map_sub, v_alg]
    exact hb
  obtain ⟨p, p1, p2⟩ := fixed_p hv (x := algebraMap E (Ew E w) π) (by rw [v_alg]; exact hπ) h1 h2
  exact ⟨_, p, h1, h2, p1, p2⟩

include hU in
theorem loc_std (ho : Odd n) (ψ₀ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) :
    ∃ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ := by
  let _ := placeCompletionStarRing C hw
  let _ := localAlgebraStarRing (B := B) C hw
  have : StarModule (Ew E w) (LocalAlgebraAt B w) := ⟨localDagger_smul C hw⟩
  obtain ⟨b, p, hb, hb', hps, hp⟩ := ex_data C hw hU
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  have hδ : star b - b ≠ 0 := by rintro h; simp [h] at hb'
  have hδ' : star (star b - b) = -(star b - b) := by simp
  have ho' : Odd (Fintype.card (Fin n)) := by simpa using ho
  have : Nonempty (Fin n) := ⟨⟨0, ho.pos⟩⟩
  obtain ⟨h, h1, h2, h3⟩ := exists_herm hδ hδ' ψ₀
  have hlt : exp (-1 : ℤ) < (1 : ℤᵐ⁰) := by
    rw [← exp_zero, exp_lt_exp]; norm_num
  obtain ⟨x, hx⟩ := hN (p - 1) (by simp [hps]) (by
    rw [Valuation.map_sub_swap]; exact Valuation.map_one_sub_of_lt _ (hp ▸ hlt))
  obtain ⟨y, a, ⟨y, rfl⟩, h4, h5⟩ := herm_odd (p := p) (x := x) hβ (by rw [hx]; ring)
    (by rintro h; rw [h, map_zero] at hp; exact exp_ne_zero hp.symm) (norm_or hps hp hN) ho' h1 h2
  exact ⟨_, std_of h3 y h4 h5⟩

include hU in
theorem exists_J' : ∃ y : (Matrix (Fin n) (Fin n) (Ew E w))ˣ,
    y.1ᵀ.map (cw C hw) * CyclicAlgebraConstruction.J _ n * y.1 = 1 := by
  let _ := placeCompletionStarRing C hw
  obtain ⟨b, p, hb, hb', hps, hp⟩ := ex_data C hw hU
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  have hi : IsIntegralMatrix₆ Valued.v (CyclicAlgebraConstruction.J (Ew E w) n) := fun i j => by
    simp only [CyclicAlgebraConstruction.J, of_apply]; split_ifs <;> simp
  obtain ⟨y, -, -, hy⟩ := herm_int hv hβ hβ' hN (h := CyclicAlgebraConstruction.J _ n) (g := CyclicAlgebraConstruction.J _ n)
    (Matrix.ext fun i j => by
      simp only [CyclicAlgebraConstruction.J, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero]
      exact if_congr (eq_comm.trans Fin.rev_eq_iff) rfl rfl)
    hi hi (Matrix.ext fun i j => by rw [J_mul]; simp [CyclicAlgebraConstruction.J, one_apply, eq_comm])
  exact ⟨y, hy⟩

include hU hw in
theorem qs' (ho : Odd n) (ψ₀ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) : IsQuasiSplitAt B n C w := by
  obtain ⟨ψ, hψ⟩ := loc_std C hw hU ho ψ₀
  obtain ⟨y, hy⟩ := exists_J' (n := n) C hw hU
  let e : LocalAlgebraAt B w ≃ₗ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w) :=
    ψ.toLinearEquiv.trans (y.mulLeftLinearEquiv (Ew E w) _)
  have he : ∀ x, e x = y * ψ x := fun x => rfl
  refine ⟨fun i => (rows _ n i).comap e.toLinearMap, fun i j hij x hx k hk => hx k (le_trans hij hk),
    fun i => ?_, fun i x hx z k hk => ?_, fun i x z hx hz => ?_⟩
  · beta_reduce
    rw [← rows_dim (Ew E w) i.is_le, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  · have := hx k hk
    simp only [LinearEquiv.coe_coe, he] at this ⊢
    funext l
    rw [map_mul, ← mul_assoc, mul_apply]
    simp [this]
  · rw [map_mul, pr_dagger_eq_localDagger C hw]
    apply ψ.injective
    let _ := placeCompletionStarRing C hw
    have h1 : ψ (localDagger C hw (pr B w x)) = (ψ (pr B w x))ᴴ := hψ _
    have h2 : y.1ᴴ * CyclicAlgebraConstruction.J _ n * y.1 = 1 := hy
    rw [map_mul, map_zero, h1, ← mul_one (_ᴴ), ← h2, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc,
      ← conjTranspose_mul, ← he, ← he]
    refine Matrix.ext fun k l => ?_
    rw [mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [J_mul, conjTranspose_apply]
    by_cases hm : (i : ℕ) ≤ m
    · rw [show e (pr B w x) m = 0 from hx m hm]; simp
    · rw [show e (pr B w z) m.rev = 0 from hz m.rev (by simp only [Fin.val_rev]; omega)]; simp

end

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {S : Finset (Pl E)}
  {L : Type} [Field L] [Algebra E L] [FiniteDimensional E L] {σ : L ≃ₐ[E] L} {cL : L ≃+* L} {a : E}

theorem arch {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
    (h : ∀ φ : E →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ,
      (∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) ∧ ∀ b, ψ (star b) = (ψ b)ᴴ) :
    Nonempty (UnitaryTraceComparison.Arch N (E := E) B) := by
  classical
  choose ψ h1 h2 using h
  exact ⟨{ I := InfinitePlace E
           φ := fun i => i.embedding
           bij := by
            simp only [InfinitePlace.mk_embedding]
            exact Function.bijective_id
           ψ := fun i => ψ i.embedding
           scal := fun i a => h1 _ a
           adj := fun i b => h2 _ b }⟩

theorem datum_of (hN : Odd N) (hU : UnitaryLift.Unr E) (C : AdConj E) (hS : S.Nonempty)
    (hs : ∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S) (h : Cyc' N E S L σ cL a) :
    ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra E B) (_ : StarRing B) (_ : StarModule E B)
      (_ : FiniteDimensional E B) (ι : L →ₐ[E] B) (u : B), Pres N σ a ι u ∧ Datum B N C S ∧
      Nonempty (UnitaryTraceComparison.Arch N (E := E) B) := by
  have := h.gal
  obtain ⟨B, _, _, _, _, _, ι, u, hP, h1, h3⟩ := exists_B h.dim h.gen h.conj h.norm1
  have ha : a ≠ 0 := by rintro rfl; simpa using h.norm1
  obtain ⟨_, hd⟩ := hP.dim h.dim h.gen ha
  have hc := hP.central h.dim h.gen ha
  have hdiv := fun w (hw : w ∈ S) => Pres.div' (Ew E w) hP h.dim h.gen ha (h.fld w hw) (h.inn w hw)
  obtain ⟨w₀, hw₀⟩ := id hS
  let _ : DivisionRing B := DivisionRing.ofIsUnitOrEqZero (div_desc _ (hdiv w₀ hw₀))
  have hsp : ∀ w ∉ S, Nonempty (LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin N) (Fin N) (Ew E w)) := fun w hw => by
    obtain ⟨y, hy⟩ := h.out w hw
    have := isSimpleRing_baseChange (E := E) (B := B) (Ew E w)
    exact hP.split _ h.dim h.gen ha hy
  have hdef : ∀ φ : E →+* ℂ, ∃ ψ : B →+* Matrix (Fin N) (Fin N) ℂ,
      (∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) ∧ ∀ b, ψ (star b) = (ψ b)ᴴ := fun φ => by
    obtain ⟨j, U, m1, m2, m3, m4, m5⟩ := model h.dim h.gen h.conj h.norm1 φ
    obtain ⟨F, f1, f2⟩ := hP.lift h.dim h.gen ha m1 m2
    have f3 : F (star u) = Uᴴ := by
      have : F (star u) * U = 1 := by rw [← f2, ← map_mul, h3, map_one]
      rw [← mul_one (F _), ← mul_eq_one_comm.1 m5, ← mul_assoc, this, one_mul]
    refine ⟨F, fun e => by rw [← ι.commutes, f1, m3], fun b => ?_⟩
    obtain ⟨f, rfl⟩ := hP.surj b
    simp [Phi_apply, star_sum, conjTranspose_sum, ← h1, f1, f2, f3, m4]
  refine ⟨B, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ι, u, hP, ⟨hc, hd, hS, hs, hsp, hdiv, hdef, fun w hw => ?_⟩, arch hdef⟩
  obtain ⟨ψ⟩ := hsp w fun e => (hs w e).1 hw
  exact qs' C hw hU hN ψ

theorem Cyc'.toCyc (h : Cyc' N E S L σ cL a) (h1 : 1 < N) : Cyc N E S L σ cL a :=
  ⟨h.gal, h.dim, h.gen, h.conj, h.norm1, h.out, h.fld, fun w hw y => by
    simpa using h.inn w hw 1 one_pos h1 y⟩
end
end TameTaylorWilesSystems.DivisionAlgebraExistence

open TameTaylorWilesSystems.DivisionAlgebraExistence in
theorem TameTaylorWilesSystems.exB : UnitaryBaseChange.ExB := by
  intro E _ _ _ N C S hU hN h1 hS hs
  obtain ⟨L, _, _, _, σ, cL, a, h⟩ := exCyc hN S hS hs
  obtain ⟨B, _, _, _, _, _, -, -, -, hD, hA⟩ := datum_of hN hU C hS hs h
  exact ⟨B, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hD, hA⟩

open TameTaylorWilesSystems.DivisionAlgebraExistence in
theorem TameTaylorWilesSystems.SupercuspidalCongruence.existsKneserDatum_holds : TameTaylorWilesSystems.SupercuspidalCongruence.ExistsKneserDatum := by
  intro E _ _ _ n C S hU hp h2 hS hs
  have hN := hp.odd_of_ne_two h2
  obtain ⟨L, _, _, _, σ, cL, a, h⟩ := exCyc hN S hS hs
  obtain ⟨B, _, _, _, _, _, ι, u, hP, hD, hA⟩ := datum_of hN hU C hS hs h
  have := hD.central
  have N := reducedNormStatement_holds n E B hp.pos hD.central hD.dim
  exact ⟨B, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hD, HasseNormPrinciple.reducedNormSurjectiveNormOne_of_odd N hN (HasseNormPrinciple.exists_reducedNorm_eq_of_cyclic N ClassFieldsTheory.hasseNorm hp hS (h.toCyc hp.one_lt) hP
    fun w hw => tDiv n E B w hp hD.central hD.dim N (hD.div w hw)), hA⟩
end
