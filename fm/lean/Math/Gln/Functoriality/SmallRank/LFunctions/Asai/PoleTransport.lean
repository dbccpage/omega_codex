import Gln.Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiPoleTransport
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem eval_eulerPoly_eq_inverseEulerFactor (s : Multiset ℂ) (x : ℂ) : (eulerPolynomial₂ s).eval x = inverseEulerFactor s x := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂, inverseEulerFactor]
  | cons a s ih =>
    simp only [eulerPolynomial₂, inverseEulerFactor, Multiset.map_cons, Multiset.prod_cons, eval_mul] at ih ⊢
    rw [ih]
    simp
theorem eval_asaiPoly_eq_mul_exteriorSquare (t : Multiset ℂ) (c X : ℂ) (hc : c ^ 2 = 1) :
    (CMBaseChange.asP t).eval (c * X) = inverseEulerFactor t (c * X) * inverseEulerFactor (exteriorSquareProducts t) (X ^ 2) := by
  rw [CMBaseChange.asP, eval_mul, expand_eval, eval_eulerPoly_eq_inverseEulerFactor, eval_eulerPoly_eq_inverseEulerFactor, mul_pow, hc, one_mul]
  rfl
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {k k' : Fld} [NumberField k]
  [NumberField k'] {e : k ≃+* F} {e' : k' ≃+* K} {pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k} {pl' : RamanujanSelberg.Pl K ≃ RamanujanSelberg.Pl k'}
theorem under_transportPlace (h : k ≤ k')
    (hi : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (e : k →+* F) x ∈ v.asIdeal)
    (hi' : ∀ v x, x ∈ (pl' v).asIdeal ↔ RingOfIntegers.mapRingHom (e' : k' →+* K) x ∈ v.asIdeal)
    (c : ∀ x, e' (incl h x) = algebraMap F K (e x)) (w : RamanujanSelberg.Pl K) : und h (pl' w) = pl (w.under (𝓞 F)) := by
  refine BaseChangeAndInduction.below_eq.2 ?_
  ext x
  rw [hi, Ideal.mem_comap, hi']
  have : RingOfIntegers.mapRingHom (e' : k' →+* K) (RingOfIntegers.mapRingHom (incl h) x) =
      algebraMap (𝓞 F) (𝓞 K) (RingOfIntegers.mapRingHom (e : k →+* F) x) := RingOfIntegers.ext (c x)
  rw [this]
  exact Iff.rfl
theorem galoisConj_transportPlace {σ' : k' ≃+* k'} {σ : K ≃ₐ[F] K}
    (hi' : ∀ v x, x ∈ (pl' v).asIdeal ↔ RingOfIntegers.mapRingHom (e' : k' →+* K) x ∈ v.asIdeal)
    (c : ∀ x, e' (σ' x) = σ (e' x)) {w w' : RamanujanSelberg.Pl K}
    (r : ∀ x, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* K) x ∈ w.asIdeal) : CMBaseChange.tau σ' (pl' w) = pl' w' := by
  refine BaseChangeAndInduction.below_eq.2 ?_
  ext x
  rw [hi', r, Ideal.mem_comap, hi']
  have : RingOfIntegers.mapRingHom (e' : k' →+* K) (RingOfIntegers.mapRingHom σ'.toRingHom x) =
      RingOfIntegers.mapRingHom (σ : K →+* K) (RingOfIntegers.mapRingHom (e' : k' →+* K) x) := RingOfIntegers.ext (c x)
  rw [this]
theorem tau_rel {σ' : k' ≃+* k'} {σ : K ≃ₐ[F] K}
    (hi' : ∀ v x, x ∈ (pl' v).asIdeal ↔ RingOfIntegers.mapRingHom (e' : k' →+* K) x ∈ v.asIdeal)
    (c : ∀ x, e' (σ' x) = σ (e' x)) (w : RamanujanSelberg.Pl K) (x : 𝓞 K) :
    x ∈ (pl'.symm (CMBaseChange.tau σ' (pl' w))).asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* K) x ∈ w.asIdeal := by
  obtain ⟨y, rfl⟩ : ∃ y, RingOfIntegers.mapRingHom (e' : k' →+* K) y = x :=
    ⟨RingOfIntegers.mapRingHom (e'.symm : K →+* k') x, RingOfIntegers.ext (e'.apply_symm_apply _)⟩
  rw [← hi', Equiv.apply_symm_apply]
  have s := BaseChangeAndInduction.below_spec σ'.toRingHom (pl' w)
  have m : y ∈ (CMBaseChange.tau σ' (pl' w)).asIdeal ↔ RingOfIntegers.mapRingHom σ'.toRingHom y ∈ (pl' w).asIdeal := by
    rw [CMBaseChange.tau, s]
    exact Iff.rfl
  rw [m, hi']
  have : RingOfIntegers.mapRingHom (e' : k' →+* K) (RingOfIntegers.mapRingHom σ'.toRingHom y) =
      RingOfIntegers.mapRingHom (σ : K →+* K) (RingOfIntegers.mapRingHom (e' : k' →+* K) y) := RingOfIntegers.ext (c y)
  rw [this]
theorem d_iff {σ' : k' ≃+* k'} {σ : K ≃ₐ[F] K} (hq : ∀ v, SymplecticTransfer.qv (pl' v) = RamanujanSelberg.q v)
    (hi' : ∀ v x, x ∈ (pl' v).asIdeal ↔ RingOfIntegers.mapRingHom (e' : k' →+* K) x ∈ v.asIdeal)
    (c : ∀ x, e' (σ' x) = σ (e' x)) (T : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (b : RamanujanSelberg.Pl K → Multiset ℂ)
    (hb : ∀ᶠ w in cofinite, T (pl' w) = b w) (t : ℝ) :
    (∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ w' : RamanujanSelberg.Pl K,
      (∀ x, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* K) x ∈ w.asIdeal) →
      b w' = (b w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (t * Complex.I) / z) ↔
    ∀ᶠ W in cofinite, T (CMBaseChange.tau σ' W) = (T W).map fun a => (SymplecticTransfer.qv W : ℂ) ^ (t * Complex.I) * a⁻¹ := by
  have hb' : ∀ᶠ W in cofinite, T W = b (pl'.symm W) :=
    (pl'.symm.injective.tendsto_cofinite.eventually hb).mono fun W h => by rwa [Equiv.apply_symm_apply] at h
  have hbt : ∀ᶠ W in cofinite, T (CMBaseChange.tau σ' W) = b (pl'.symm (CMBaseChange.tau σ' W)) := BaseChangeAndInduction.ae_below hb'
  constructor
  · intro H
    filter_upwards [pl'.symm.injective.tendsto_cofinite.eventually H, hb', hbt] with W h1 h2 h3
    have r := tau_rel (σ := σ) (σ' := σ') hi' c (pl'.symm W)
    simp only [Equiv.apply_symm_apply] at r
    have qe : RamanujanSelberg.q (pl'.symm W) = SymplecticTransfer.qv W := by rw [← hq, Equiv.apply_symm_apply]
    rw [h3, h1 _ r, ← h2, qe]
    exact Multiset.map_congr rfl fun z _ => div_eq_mul_inv _ _
  · intro H
    filter_upwards [pl'.injective.tendsto_cofinite.eventually H, hb, pl'.injective.tendsto_cofinite.eventually hbt] with w h1 h2 h3 w' r
    rw [galoisConj_transportPlace hi' c r, Equiv.symm_apply_apply] at h3
    rw [← h3, ← galoisConj_transportPlace hi' c r, h1, h2, hq]
    exact Multiset.map_congr rfl fun z _ => div_eq_mul_inv _ _
theorem asai_eq (h : k ≤ k')
    (hi : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (e : k →+* F) x ∈ v.asIdeal)
    (hi' : ∀ v x, x ∈ (pl' v).asIdeal ↔ RingOfIntegers.mapRingHom (e' : k' →+* K) x ∈ v.asIdeal)
    (c : ∀ x, e' (incl h x) = algebraMap F K (e x)) (T : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (b : RamanujanSelberg.Pl K → Multiset ℂ) (v : RamanujanSelberg.Pl F)
    (ε a X : ℂ) (hε : ε ^ 2 = 1) (g : ∀ W ∈ ov h (pl v), T W = b (pl'.symm W))
    (hv : (a = 1 ∧ ∃ w₁ w₂, w₁ ≠ w₂ ∧ ov h (pl v) = {w₁, w₂}) ∨ (a = ε ∧ ∃ w, ov h (pl v) = {w})) :
    (CMBaseChange.aE h T (pl v)).eval (a * X) = asaiLocalFactor ε b v X := by
  have mem : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v ↔ pl' w ∈ ov h (pl v) := fun w => by
    rw [BaseChangeAndInduction.mem_placesOver₆, under_transportPlace h hi hi' c, pl.apply_eq_iff_eq]
  rcases hv with ⟨rfl, w₁, w₂, ne, e2⟩ | ⟨rfl, W, e1⟩
  · have m1 : w₁ ∈ ov h (pl v) := by rw [e2]; simp
    have m2 : w₂ ∈ ov h (pl v) := by rw [e2]; simp
    have ex : ∃ p : RamanujanSelberg.Pl K × RamanujanSelberg.Pl K, p.1 ≠ p.2 ∧ p.1.under (𝓞 F) = v ∧ p.2.under (𝓞 F) = v :=
      ⟨(pl'.symm w₁, pl'.symm w₂), fun e => ne (pl'.symm.injective e), (mem _).2 (by simpa using m1), (mem _).2 (by simpa using m2)⟩
    rw [asaiLocalFactor, dif_pos ex, CMBaseChange.asaiFactor_split h T _ ne e2, one_mul, eval_eulerPoly_eq_inverseEulerFactor, g _ m1, g _ m2]
    have sp := ex.choose_spec
    generalize ex.choose = p at sp ⊢
    obtain ⟨n, u1, u2⟩ := sp
    have a1 := (mem _).1 u1
    have a2 := (mem _).1 u2
    rw [e2, Finset.mem_insert, Finset.mem_singleton] at a1 a2
    have s1 : ∀ {x : RamanujanSelberg.Pl K} {y}, pl' x = y → x = pl'.symm y := fun e => by rw [← e]; simp
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · exact absurd (pl'.injective (a1.trans a2.symm)) n
    · rw [s1 a1, s1 a2]
      rfl
    · rw [s1 a1, s1 a2, b7_tens_comm]
      rfl
    · exact absurd (pl'.injective (a1.trans a2.symm)) n
  · have m : W ∈ ov h (pl v) := by rw [e1]; simp
    have ex : ¬ ∃ p : RamanujanSelberg.Pl K × RamanujanSelberg.Pl K, p.1 ≠ p.2 ∧ p.1.under (𝓞 F) = v ∧ p.2.under (𝓞 F) = v := by
      rintro ⟨p, n, u1, u2⟩
      have a1 := (mem _).1 u1
      have a2 := (mem _).1 u2
      rw [e1, Finset.mem_singleton] at a1 a2
      exact n (pl'.injective (a1.trans a2.symm))
    have st : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v} = {pl'.symm W} := by
      ext w
      rw [Set.mem_ofPred_eq, mem, e1, Finset.mem_singleton, Set.mem_singleton_iff, Equiv.eq_symm_apply]
    rw [asaiLocalFactor, dif_neg ex, st, finprod_mem_singleton, CMBaseChange.asaiFactor_of_unique_place h T _ e1, eval_asaiPoly_eq_mul_exteriorSquare _ _ _ hε, g _ m]
end CyclicBaseChange.A.AsaiPoleTransport
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace AsaiPoleTransport
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem heckeUniformizerValue_one (v : AutomorphicTensorProduct.Pl k) : cx (Hecke.one k) v = 1 :=
  congrArg Units.val (Hecke.loc_apply (Hecke.one k) v (SymplecticTransfer.unif v))
theorem unitary_hecke_one₂ : UH (Hecke.one k) := fun a => by
  show ‖(((1 : _ →* ℂˣ) a : ℂˣ) : ℂ)‖ = 1
  simp
theorem eventually_cofinite_forall_over (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k' → Prop} (H : ∀ᶠ w in cofinite, p w) : ∀ᶠ v in cofinite, ∀ w ∈ ov h v, p w := by
  filter_upwards [((Filter.eventually_cofinite.1 H).image (und h)).compl_mem_cofinite] with v hv w hw
  by_contra c
  exact hv ⟨w, c, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw⟩
theorem sign (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) : ∀ᶠ v in cofinite,
    (cx η v = 1 ∧ ∃ w₁ w₂, w₁ ≠ w₂ ∧ ov C.le v = {w₁, w₂}) ∨ (cx η v = -1 ∧ ∃ w, ov C.le v = {w}) := by
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η] with v hur
  rcases BaseChangeAndInduction.UnitarityOfLifts.place_cases hP C Nat.prime_two v hur with ⟨-, e, hc, hf⟩ | ⟨w, hw, hf, e⟩
  · obtain ⟨w₁, w₂, ne, e'⟩ := Finset.card_eq_two.1 hc
    exact .inl ⟨e, w₁, w₂, ne, e'⟩
  · exact .inr ⟨e.eq_neg_one_of_two_right, w, hw⟩
theorem conjugateDual_iff (h : k ≤ k') (ρ : CF k') (t : ℝ) : IsConjugateSelfDualTwist₂ (fun _ => True) h σ ρ (cx (Hecke.one k)) t ↔
    ∀ᶠ W in cofinite, satI {ρ} (CMBaseChange.tau σ W) = (satI {ρ} W).map fun a => (SymplecticTransfer.qv W : ℂ) ^ (t * Complex.I) * a⁻¹ := by
  refine eventually_congr (.of_forall fun W => ?_)
  simp only [heckeUniformizerValue_one, one_pow, one_mul, Multiset.map_id', forall_const]
end
theorem hp_tr {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k) (S : Finset (RamanujanSelberg.Pl F))
    (g : AutomorphicTensorProduct.Pl k → ℂ) (g' : RamanujanSelberg.Pl F → ℂ) (hg : ∀ v ∉ S, g (pl v) = g' v) {a : ℂ}
    (H : HasProd (fun V : {V // V ∉ S.map pl.toEmbedding} => g V.1) a) : HasProd (fun v : {v // v ∉ S} => g' v.1) a := by
  let E : {v // v ∉ S} ≃ {V // V ∉ S.map pl.toEmbedding} := pl.subtypeEquiv fun v => by simp
  have := (E.hasProd_iff).2 H
  convert this using 1
  funext v
  exact (hg v.1 v.2).symm
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ' : k' ≃+* k'} {η : Hecke k}
def gg (h : k ≤ k') (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (z : ℂ) (V : AutomorphicTensorProduct.Pl k) : ℂ :=
  ((CMBaseChange.asE h {ρ} V).eval (c V * (SymplecticTransfer.qv V : ℂ) ^ (-z)))⁻¹
theorem continuation_of_asaiL (h : k ≤ k') (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (S : Finset (AutomorphicTensorProduct.Pl k)) (P : ℂ → ℂ) (H : AsL h ρ c S P) :
    HasEntireNonvanishingContinuation (fun (z : ℂ) (V : {V // V ∉ S}) => gg h ρ c z V.1) P := H
theorem eul {F : Type} [Field F] [NumberField F] (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k) (S : Finset (RamanujanSelberg.Pl F)) (g : ℂ → AutomorphicTensorProduct.Pl k → ℂ)
    (P : RamanujanSelberg.Pl F → ℂ → ℂ) (x : ℝ) (L : ℂ → ℂ)
    (hg : ∀ z, ∀ v ∉ S, g z (pl v) = (P v ((RamanujanSelberg.q v : ℂ) ^ (-z)))⁻¹)
    (H : ∀ z : ℂ, x < z.re → HasProd (fun V : {V // V ∉ S.map pl.toEmbedding} => g z V.1) (L z)) : Euler P S x L :=
  fun z hz => hp_tr pl S (g z) (fun v => (P v ((RamanujanSelberg.q v : ℂ) ^ (-z)))⁻¹) (hg z) (H z hz)
theorem isobaricSatake_singleton_eq_satake_local (ρ : CF k') (v : AutomorphicTensorProduct.Pl k') : satI {ρ} v = sat (ρ.f.loc v) := by simp [satI]
theorem fac {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {e : k ≃+* F} {e' : k' ≃+* K}
    {pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k} {pl' : RamanujanSelberg.Pl K ≃ RamanujanSelberg.Pl k'} (h : k ≤ k')
    (q1 : ∀ v, SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v)
    (i1 : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (e : k →+* F) x ∈ v.asIdeal)
    (i2 : ∀ v x, x ∈ (pl' v).asIdeal ↔ RingOfIntegers.mapRingHom (e' : k' →+* K) x ∈ v.asIdeal)
    (c1 : ∀ x, e' (incl h x) = algebraMap F K (e x)) (ρ : CF k') (b : RamanujanSelberg.Pl K → Multiset ℂ) (v : RamanujanSelberg.Pl F) (z : ℂ)
    (g1 : (cx η (pl v) = 1 ∧ ∃ w₁ w₂, w₁ ≠ w₂ ∧ ov h (pl v) = {w₁, w₂}) ∨ (cx η (pl v) = -1 ∧ ∃ w, ov h (pl v) = {w}))
    (g2 : ∀ W ∈ ov h (pl v), satI {ρ} W = b (pl'.symm W)) :
    (CMBaseChange.asE h {ρ} (pl v)).eval (cx (Hecke.one k) (pl v) * (SymplecticTransfer.qv (pl v) : ℂ) ^ (-z)) = asaiLocalFactor 1 b v ((RamanujanSelberg.q v : ℂ) ^ (-z)) ∧
    (CMBaseChange.asE h {ρ} (pl v)).eval (cx (Hecke.one k) (pl v) * cx η (pl v) * (SymplecticTransfer.qv (pl v) : ℂ) ^ (-z)) =
      asaiLocalFactor (-1) b v ((RamanujanSelberg.q v : ℂ) ^ (-z)) := by
  rw [CMBaseChange.asaiEuler_eq_asaiFactor_satake, q1 v]
  refine ⟨AsaiPoleTransport.asai_eq h i1 i2 c1 _ b v 1 _ _ (one_pow 2) g2 ?_, AsaiPoleTransport.asai_eq h i1 i2 c1 _ b v (-1) _ _ (by norm_num) g2 ?_⟩
  · rcases g1 with ⟨-, w⟩ | ⟨-, w⟩
    · exact .inl ⟨heckeUniformizerValue_one _, w⟩
    · exact .inr ⟨heckeUniformizerValue_one _, w⟩
  · rcases g1 with ⟨a, w⟩ | ⟨a, w⟩
    · exact .inl ⟨by rw [heckeUniformizerValue_one, one_mul, a], w⟩
    · exact .inr ⟨by rw [heckeUniformizerValue_one, one_mul, a], w⟩
end
end AsaiPoleTransport
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace AsaiPoleTransport
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ' : k' ≃+* k'} {η : Hecke k}
theorem core {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {σ : K ≃ₐ[F] K}
    {e : k ≃+* F} {e' : k' ≃+* K} {pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k} {pl' : RamanujanSelberg.Pl K ≃ RamanujanSelberg.Pl k'} (C : CycExt k k' 2 s σ' η)
    (q1 : ∀ v, SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v) (q2 : ∀ v, SymplecticTransfer.qv (pl' v) = RamanujanSelberg.q v)
    (i1 : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (e : k →+* F) x ∈ v.asIdeal)
    (i2 : ∀ v x, x ∈ (pl' v).asIdeal ↔ RingOfIntegers.mapRingHom (e' : k' →+* K) x ∈ v.asIdeal)
    (c1 : ∀ x, e' (incl C.le x) = algebraMap F K (e x)) (c2 : ∀ x, e' (σ' x) = σ (e' x)) (ρ : CF k')
    (b : RamanujanSelberg.Pl K → Multiset ℂ) (hb' : ∀ᶠ w in cofinite, satI {ρ} (pl' w) = b w) (S0 : Finset (AutomorphicTensorProduct.Pl k))
    (H : ∀ S' ⊇ S0,
      ((∀ t, ¬ IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ' ρ (cx (Hecke.one k)) t) → AsL C.le ρ (cx (Hecke.one k)) S' 1 ∧
        AsL C.le ρ (fun v => cx (Hecke.one k) v * cx η v) S' 1) ∧
      ∀ t : ℝ, IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ' ρ (cx (Hecke.one k)) t →
        (AsL C.le ρ (cx (Hecke.one k)) S' (fun s => s - 1 - t * Complex.I) ∧ AsL C.le ρ (fun v => cx (Hecke.one k) v * cx η v) S' 1) ∨
        (AsL C.le ρ (cx (Hecke.one k)) S' 1 ∧ AsL C.le ρ (fun v => cx (Hecke.one k) v * cx η v) S' fun s => s - 1 - t * Complex.I)) :
    ∀ᶠ S : Finset (RamanujanSelberg.Pl F) in atTop, ∃ (L L' : ℂ → ℂ) (x : ℝ), Euler (asaiLocalFactor 1 b) S x L ∧ Euler (asaiLocalFactor (-1) b) S x L' ∧
      (∀ s : ℂ, s.re ≠ 1 → AnalyticAt ℂ L s ∧ AnalyticAt ℂ L' s) ∧
      Share L L' fun t => ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ w' : RamanujanSelberg.Pl K,
        (∀ x, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* K) x ∈ w.asIdeal) →
        b w' = (b w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (t * Complex.I) / z := by
  have hW : ∀ᶠ W in cofinite, satI {ρ} W = b (pl'.symm W) :=
    (pl'.symm.injective.tendsto_cofinite.eventually hb').mono fun W h => by rwa [Equiv.apply_symm_apply] at h
  have good := (sign AutomorphicTensorProduct.places C).and (eventually_cofinite_forall_over C.le hW)
  filter_upwards [eventually_ge_atTop ((S0 ∪ (Filter.eventually_cofinite.1 good).toFinset).map pl.symm.toEmbedding)] with S hS
  have hS0 : S0 ⊆ S.map pl.toEmbedding := fun V hV => Finset.mem_map.2 ⟨pl.symm V,
    hS (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hV)), by simp⟩
  have hg : ∀ v ∉ S, ((cx η (pl v) = 1 ∧ ∃ w₁ w₂, w₁ ≠ w₂ ∧ ov C.le (pl v) = {w₁, w₂}) ∨
      (cx η (pl v) = -1 ∧ ∃ w, ov C.le (pl v) = {w})) ∧ ∀ W ∈ ov C.le (pl v), satI {ρ} W = b (pl'.symm W) := fun v hv => by
    by_contra c
    refine hv (hS (Finset.mem_map.2 ⟨pl v, Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 c), by simp⟩))
  have H' := H _ hS0
  obtain ⟨L, L', x, hp, ha, hsh⟩ := AsaiPoleTransport.main
    (fun (z : ℂ) (V : {V // V ∉ S.map pl.toEmbedding}) => gg C.le ρ (cx (Hecke.one k)) z V.1)
    (fun (z : ℂ) (V : {V // V ∉ S.map pl.toEmbedding}) => gg C.le ρ (fun v => cx (Hecke.one k) v * cx η v) z V.1)
    (fun t => IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ' ρ (cx (Hecke.one k)) t)
    (fun n => ⟨continuation_of_asaiL _ _ _ _ _ (H'.1 n).1, continuation_of_asaiL _ _ _ _ _ (H'.1 n).2⟩)
    (fun t ht => (H'.2 t ht).imp (fun p => ⟨continuation_of_asaiL _ _ _ _ _ p.1, continuation_of_asaiL _ _ _ _ _ p.2⟩) fun p => ⟨continuation_of_asaiL _ _ _ _ _ p.1, continuation_of_asaiL _ _ _ _ _ p.2⟩)
  have hD : ∀ t : ℝ, (∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ w' : RamanujanSelberg.Pl K,
        (∀ x, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* K) x ∈ w.asIdeal) →
        b w' = (b w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (t * Complex.I) / z) ↔ IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ' ρ (cx (Hecke.one k)) t :=
    fun t => (d_iff q2 i2 c2 (satI {ρ}) b hb' t).trans (conjugateDual_iff C.le ρ t).symm
  have e1 : Euler (asaiLocalFactor 1 b) S x L := eul pl S (gg C.le ρ (cx (Hecke.one k))) _ x L (fun z v hv => by
    obtain ⟨g1, g2⟩ := hg v hv
    exact congrArg (·⁻¹) (fac C.le q1 i1 i2 c1 ρ b v z g1 g2).1) fun z hz => (hp z hz).1
  have e2 : Euler (asaiLocalFactor (-1) b) S x L' := eul pl S (gg C.le ρ fun v => cx (Hecke.one k) v * cx η v) _ x L' (fun z v hv => by
    obtain ⟨g1, g2⟩ := hg v hv
    exact congrArg (·⁻¹) (fac C.le q1 i1 i2 c1 ρ b v z g1 g2).2) fun z hz => (hp z hz).2
  refine ⟨L, L', x, e1, e2, ha, ?_⟩
  rw [funext fun t => propext (hD t)]
  exact hsh
end
end AsaiPoleTransport
open AsaiPoleTransport in
theorem asaiPole (hA : AsF) (hC : FieldModelCorrespondenceExists) (hM : CMQuadraticExtensionModelExists) (_ : PlK) : CyclicBaseChange.AsaiPole := by
  intro F K _ _ _ _ _ _ σ h2 hσ f b hb
  obtain ⟨k, k', _, _, s, σ', η, C, e, e', hcm, c1, c2⟩ := hM F K σ h2 hσ
  obtain ⟨pl, q1, i1, -⟩ := hC F k e
  obtain ⟨pl', q2, i2, c3, -⟩ := hC K k' e'
  obtain ⟨π, -, hs, -⟩ := c3 f
  have hb' : ∀ᶠ w in cofinite, satI {(⟨π.1, π.2.1⟩ : CF k')} (pl' w) = b w := hb.mono fun w h =>
    (isobaricSatake_singleton_eq_satake_local _ _).trans (hs w _ h).2
  obtain ⟨S0, H⟩ := hA k k' s σ' η C hcm ⟨π.1, π.2.1⟩ (Hecke.one k) π.2.2 unitary_hecke_one₂
  exact core C q1 q2 i1 i2 c1 c2 _ b hb' S0 H
end CyclicBaseChange.A
end
end
