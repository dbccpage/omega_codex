import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.Clauses
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Bound
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Unitary
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.RamificationResidueDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.XiExponent
section
open Finset
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.UnramifiedSymmetricPower
open WeilDeligneTheory WeilDeligneTheory.P CharactersWithLocalConditions SymmetricPowerDeduction.Loc TotallyRealAndCMFunctoriality
variable {x : Pt}
def sv (x : Pt) (a : IrrF x × ℝ) : ℂ := a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(a.2 : ℂ))
theorem sat_eq (φ : WeilDeligneTheory.Par x) : SymmetricPowerDeduction.Loc.sat φ = φ.map (sv x) := rfl
theorem Zi_eq_zpow_of_unramified (a : IrrF x × ℝ) (h : (locOf x).unr a.1) (t) (w : x.W) :
    TwistedIrreducibleInvariant x a t w = sv x a ^ (-deg x.k x.P w) := by
  show a.1.1.1 w * nrm x.k x.P a.2 w * sg a.1.2 t = _
  rw [h.1, symPowTrace_zero, mul_one, IsUnramifiedIrreducible.val weil x h.2 w.2, sv, mul_zpow, ← Complex.cpow_int_mul, nrm]
  congr 2; push_cast; ring
theorem Z_unr (φ : WeilDeligneTheory.Par x) (h : Unr φ) (t) (w : x.W) :
    Z x φ t w = ((SymmetricPowerDeduction.Loc.sat φ).map (· ^ (-deg x.k x.P w))).sum := by
  rw [Z_apply, sat_eq, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a ha => Zi_eq_zpow_of_unramified a (h a ha) t w)
def Ok (x : Pt) (z : ℂ) : Prop := ∃ c : IrrF x × ℝ, (locOf x).unr c.1 ∧ sv x c = z
theorem Ok.mul {z z' : ℂ} (h : Ok x z) (h' : Ok x z') : Ok x (z * z') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  obtain ⟨c, -, h1, h2⟩ := tensor_unramified weil x ha hb
  refine ⟨(c, a.2 + b.2), h1, ?_⟩
  have e : c.1.1 (Phi x.k x.P) = a.1.1.1 (Phi x.k x.P) * b.1.1.1 (Phi x.k x.P) := h2
  simp only [sv, e]
  push_cast
  rw [neg_add, Complex.cpow_add _ _ (q_ne weil x)]; ring
theorem Ok.pow {z : ℂ} (h : Ok x z) (n : ℕ) : Ok x (z ^ n) := by
  induction n with
  | zero => exact ⟨((locOf x).one, 0), ⟨rfl, fun g hg => trivialIrreducibleWeilCharacter_apply ((weil.le x).1 hg)⟩, by
      have : (trivialIrreducibleWeilCharacter x.k x.P).1 (Phi x.k x.P) = 1 := trivialIrreducibleWeilCharacter_apply (weil.phi x).1
      simp [sv, locOf, this]⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem hs_congr {a d A B : ℂ} (h1 : a + d = A + B) (h2 : a * d = A * B) (k : ℕ) : hs a d k = hs A B k := by
  have : ∀ k, hs a d k = hs A B k ∧ hs a d (k + 1) = hs A B (k + 1) := fun k => by
    induction k with
    | zero => simp [hs, sum_range_succ, h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have r := hs_rec a d k
      rw [ih.1, ih.2, h1, h2, hs_rec] at r
      exact (add_right_cancel r).symm
  exact (this k).1
theorem N_zero (V : WeilDeligneRep₂ x.k x.P ℂ 2) (f : V.IsFrobeniusSemisimple) (h : Unr (l := locOf x) V.par) : V.N = 0 := by
  obtain ⟨V0, f0, p, hN⟩ := normal (x := x) V.par (par_dim V)
  rcases id hN with e | e
  · obtain ⟨X, hX, -⟩ := (parFacts.inj x 2 V V0).2 f f0 p.symm
    rw [e, zero_mul] at hX
    simpa using congrArg (X⁻¹.val * ·) hX
  · have z := fun t => Z_E V0 hN e 1 t 1
    simp only [symPowerWeilDeligne_one, p, Z_unr _ h] at z
    have := (z 1).symm.trans (z (-1))
    rw [OneMemClass.coe_one, nrm_I weil x _ (one_mem _), map_one] at this
    norm_num [sg, sum_range_succ] at this
theorem symmetricPower_unramified_satake {k : ℕ} {φ ψ : WeilDeligneTheory.Par x} (H : IsSymPowerFinitePlace x k φ ψ) (h : Unr φ) {α β : ℂ} (e : SymmetricPowerDeduction.Loc.sat φ = {α, β}) :
    Unr ψ ∧ SymmetricPowerDeduction.Loc.sat ψ = (Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j := by
  obtain ⟨V, U, f, rfl, hρ, hN, rfl⟩ := H
  have n := N_zero V f h
  rw [n, symPowerDerivation_zero] at hN
  have o : ∀ z ∈ SymmetricPowerDeduction.Loc.sat (l := locOf x) V.par, Ok x z := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨a, h a ha, rfl⟩
  choose c c1 c2 using fun j : ℕ => ((o α (by simp [e])).pow (k - j)).mul ((o β (by simp [e])).pow j)
  have u : Unr (l := locOf x) ((Multiset.range (k + 1)).map c) := fun a ha => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ha
    exact c1 j
  have s : SymmetricPowerDeduction.Loc.sat (l := locOf x) ((Multiset.range (k + 1)).map c) =
      (Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j := by
    rw [sat_eq, Multiset.map_map]; exact Multiset.map_congr rfl fun j _ => c2 j
  have tr : ∀ w : x.W, (V.ρ w).trace = α ^ (-deg x.k x.P w) + β ^ (-deg x.k x.P w) := fun w => by
    rw [← Z_N0 V n 1, Z_unr _ h, e]; simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
  have : U.par = (Multiset.range (k + 1)).map c := parameter_ext_of_forall_eq fun t w => by
    obtain ⟨a, d, h1, h2, h3⟩ := tr_sym (V.ρ w)
    have t1 := tr w
    have t2 := tr (w * w)
    rw [map_mul, Subgroup.coe_mul, weil.mul x _ w.2 _ w.2, show ∀ m : ℤ, -(m + m) = -m * 2 from fun m => by ring,
      zpow_mul, zpow_mul] at t2
    rw [Z_N0 U hN, hρ, h3, Z_unr _ u, s, Multiset.map_map,
      hs_congr (A := α ^ (-deg x.k x.P w)) (B := β ^ (-deg x.k x.P w)) (h2.trans t1) ?_]
    · refine congrArg _ (Multiset.map_congr rfl fun j _ => ?_)
      simp only [Function.comp, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm]
    · simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, zpow_two] at h1 t1 t2
      linear_combination h1 + (V.ρ w 0 0 + V.ρ w 1 1 + α ^ (-deg x.k x.P w) + β ^ (-deg x.k x.P w)) / 2 * t1 - t2 / 2
  rw [this]; exact ⟨u, s⟩
end RamanujanSelberg.UnramifiedSymmetricPower
end
end
section
open Finset NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
namespace UnramifiedSymmetricPower
open AutomorphicRepresentationsGL TotallyRealAndCMFunctoriality
theorem fold {M : Type} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) : ∑ j ∈ range (k + 1), f j =
    ∑ j ∈ range ((k + 1) / 2), (f j + f (k - j)) + if Even k then f (k / 2) else 0 := by
  rw [sum_add_distrib, ← sum_range_reflect (fun j => f (k - j))]
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · rw [if_pos (even_two_mul n), show (2 * n + 1) / 2 = n by omega, show 2 * n / 2 = n by omega,
      show 2 * n + 1 = n + (n + 1) by omega, sum_range_add, sum_range_succ', add_assoc]
    congr 2
    exact sum_congr rfl fun j hj => congrArg f (by have := mem_range.1 hj; omega)
  · rw [if_neg (by simp), show (2 * n + 1 + 1) / 2 = n + 1 by omega, add_zero,
      show 2 * n + 1 + 1 = n + 1 + (n + 1) by omega, sum_range_add]
    congr 1
    exact sum_congr rfl fun j hj => congrArg f (by have := mem_range.1 hj; omega)
theorem map_range_eq_sum_singleton (f : ℕ → ℂ) (n : ℕ) : (Multiset.range n).map f = ∑ j ∈ range n, {f j} := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih, Multiset.range_succ, Multiset.map_cons, add_comm, Multiset.singleton_add]
def tg (k : ℕ) (s t : ℂ) : Multiset ℂ := (Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t
theorem tg_congr_of_multiset_eq (k : ℕ) {a b s t : ℂ} (h : ({a, b} : Multiset ℂ) = {s, t}) : tg k a b = tg k s t := by
  rcases Multiset.cons_eq_cons.1 h with ⟨rfl, h0⟩ | ⟨-, c, h1, h2⟩
  · rw [Multiset.singleton_inj.1 h0]
  · obtain ⟨rfl, -⟩ := (Multiset.singleton_eq_cons_iff _).1 h1
    obtain ⟨rfl, -⟩ := (Multiset.singleton_eq_cons_iff _).1 h2
    rw [tg, tg, map_range_eq_sum_singleton, map_range_eq_sum_singleton, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => congrArg _ ?_
    rw [Nat.add_sub_cancel, Nat.cast_sub (by have := mem_range.1 hj; omega)]; ring
def pr : Multiset (SymmetricPowerDeduction.RI × ℝ) →+ Multiset ℂ where
  toFun φ := pz (restrictRealParameterToComplex φ)
  map_zero' := rfl
  map_add' a b := by simp [pz, restrictRealParameterToComplex, Multiset.add_bind]
theorem pr_eq_holomorphicExponents_restrict (φ) : pr φ = pz (restrictRealParameterToComplex φ) := rfl
theorem pr_map_D_eq_add (a : ℕ) (t x : ℝ) : pr ((SymmetricPowerDeduction.RI.D a t).map fun c => (c, x)) =
    {x + t * Complex.I + a / 2} + {x + t * Complex.I - a / 2} := by
  show pz (restrictRealParameterToComplex _) = _
  unfold SymmetricPowerDeduction.RI.D
  split_ifs with h
  · simp [pz, restrictRealParameterToComplex, sub_eq_add_neg, neg_div]
  · obtain rfl : a = 0 := by omega
    simp [pz, restrictRealParameterToComplex]
theorem holomorphicExponents_restrict_symmetricPower {k : ℕ} {φ ψ} (H : IsSymPowerRealPlace k φ ψ) {s t : ℂ} (e : pz (restrictRealParameterToComplex φ) = {s, t}) : pz (restrictRealParameterToComplex ψ) = tg k s t := by
  rcases H with ⟨e, e', u, u', x, x', rfl, rfl⟩ | ⟨m, u, x, rfl, rfl⟩
  · rw [← tg_congr_of_multiset_eq k (a := x + u * Complex.I) (b := x' + u' * Complex.I) (.trans (by simp [pz, restrictRealParameterToComplex]) e)]
    simp only [pz, restrictRealParameterToComplex, Multiset.bind_map, Multiset.bind_singleton, Multiset.map_map, tg]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp]; push_cast; ring
  · rw [← tg_congr_of_multiset_eq k (a := x + u * Complex.I + (m : ℕ) / 2) (b := x + u * Complex.I - (m : ℕ) / 2)
      (.trans (by simp [pz, restrictRealParameterToComplex, sub_eq_add_neg, neg_div]) e), tg, map_range_eq_sum_singleton, fold]
    change pr _ = _
    rw [Multiset.map_add, map_add]
    congr 1
    · change pr ((∑ j ∈ range ((k + 1) / 2), SymmetricPowerDeduction.RI.D ((m : ℕ) * (k - 2 * j)) (k * u)).map _) = _
      rw [WeilDeligneTheory.P.multiset_map_finset_sum₂₅, map_sum]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [pr_map_D_eq_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      congr 2 <;> push_cast <;> ring
    · split_ifs with h
      · obtain ⟨n, rfl⟩ := h
        rw [show (n + n) / 2 = n by omega]
        simp only [pr_eq_holomorphicExponents_restrict, pz, restrictRealParameterToComplex, Multiset.map_singleton, Multiset.singleton_bind]
        congr 1; push_cast; ring
      · rfl
end UnramifiedSymmetricPower
theorem b4 : B4 := by
  intro hU hS F _ _ H π h k
  obtain ⟨S, u, f, r⟩ := H F π h k
  refine ⟨S, u, fun v α β hv e => ?_, fun τ s t e => ?_⟩
  · obtain ⟨a, b⟩ := UnramifiedSymmetricPower.symmetricPower_unramified_satake (f v) ((hU F π v).1.1 hv) (((hU F π v).2 hv).trans e)
    exact b ▸ (hS hU F S).1 v a
  · have hτ := IsTotallyReal.isReal (InfinitePlace.mk τ)
    rw [(hS hU F S).2.1 τ hτ]
    exact UnramifiedSymmetricPower.holomorphicExponents_restrict_symmetricPower (r ⟨_, hτ⟩) ((dif_pos hτ).symm.trans e)
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace RamanujanSelberg
open CharactersWithLocalConditions (Fld Qb Zb)
open AlgebraicClosureModel
theorem g5 : G5 := by
  intro tr H F _ _ _ N ρ hc hN hirr hconj
  obtain ⟨f, θ, σ, h⟩ := ex_model F
  have : NumberField f := NumberField.of_ringEquiv _ _ σ
  have : IsTotallyReal f := IsTotallyReal.ofRingEquiv σ
  obtain ⟨pl, hpl, htr⟩ := tr F f σ
  obtain ⟨π, hn, hv, hi⟩ := H f N ((Units.coeHom _).comp (ρ.comp (Φ θ σ h)))
    (Units.continuous_val.comp (hc.comp (Φ_cont θ σ h)))
    ⟨hN, fun W hW => hirr W fun s y hy => by
      obtain ⟨g, rfl⟩ := Φ_surj θ σ h s
      exact hW g y hy⟩
    (fun v c ⟨φ, _, hφ⟩ => hconj (Φ θ σ h c) (φ.comp θ.toRingHom) fun z => by
      change φ (θ _) = star (φ (θ z))
      rw [Φ_app]; exact hφ _)
  obtain ⟨π', hn', hi', hv'⟩ := htr π
  refine ⟨π', hn'.trans hn, ?_, fun τ => ?_⟩
  · intro v P s hP hu hI hF
    obtain ⟨w, rfl⟩ := pl.surjective v
    obtain ⟨g, rfl⟩ := Φ_surj θ σ h s
    let Q : Ideal Zb := P.comap (T θ).symm.toRingHom
    have hQ : ∀ x, T θ x ∈ Q ↔ x ∈ P := fun x => by simp [Q, Ideal.mem_comap]
    have hQu : Q.under (𝓞 f) = w.asIdeal := by
      ext x
      obtain ⟨y, rfl⟩ := (RingOfIntegers.mapRingEquiv σ).surjective x
      change algebraMap _ Zb (RingOfIntegers.mapRingHom (σ : F →+* f) y) ∈ Q ↔
        RingOfIntegers.mapRingHom (σ : F →+* f) y ∈ _
      rw [← T_alg θ σ h, hQ, ← hpl, ← hu]; rfl
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    have hm : Q.IsMaximal := by
      refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 f) Q ?_
      change (Q.under (𝓞 f)).IsMaximal
      rw [hQu]; exact w.isMaximal
    have hcard : Nat.card (𝓞 f ⧸ Q.under (𝓞 f)) = Ideal.absNorm (pl w).asIdeal := by
      rw [hQu, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      refine (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ) ?_).toEquiv).symm
      have : (pl w).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingEquiv σ : 𝓞 F →+* 𝓞 f) := Ideal.ext (hpl w)
      rw [this]
      exact (Ideal.map_comap_of_surjective (RingOfIntegers.mapRingEquiv σ : 𝓞 F →+* 𝓞 f)
        (RingOfIntegers.mapRingEquiv σ).surjective _).symm
    obtain ⟨h1, h2⟩ := hv w Q g hm hQu (fun s hs => by
      have := hI (Φ θ σ h s) fun x => by
        rw [← hQ, map_sub, T_smul]; exact hs (T θ x)
      change (ρ (Φ θ σ h s)).val = 1
      rw [this]; rfl) ⟨g.2, fun x => by
      obtain ⟨y, rfl⟩ := (T θ).surjective x
      rw [hcard, ← T_smul θ σ h, ← map_pow, ← map_sub, hQ]; exact hF y⟩
    exact ⟨(hv' w).1.2 h1, ((hv' w).2.1 h1).trans h2⟩
  · have := hi' (τ.comp (σ.symm : f →+* F))
    rw [hi, RingHom.comp_assoc] at this
    simpa using this
end RamanujanSelberg
end
end
section
open NumberField
namespace RamanujanSelberg
section
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
theorem representation_clauses_hold : R2 F ∧ R3' F ∧ R4 F ∧ R3u F := by
  obtain ⟨f, _, _, _, _, _, s, -⟩ := mod.1 F F
  have t := transportAlongFieldIso_holds tr f F s
  exact ⟨t.1 (b2 parU parS satakeLocalComponentProperties_holds f LocalLanglandsCorrespondence.Top.theoremC.c2 LocalLanglandsCorrespondence.Top.tensor.1), t.2.2.1 ((b3 parU jacB).2 f LocalLanglandsCorrespondence.Top.theoremC.c3c),
    t.2.2.2 (b4 parU parS f LocalLanglandsCorrespondence.Top.theoremC.c4), t3u f F s fun π ⟨v, h⟩ =>
      (b3 parU jacB).1 f π (LocalLanglandsCorrespondence.Top.theoremC.c3c f π (.inl ⟨v, unitary_jacquet_exponents f π v h⟩))⟩
theorem r5 : R5 F := g5 tr (fun f _ _ => b5 parU f LocalLanglandsCorrespondence.Top.theoremC.c5) F
variable (K : Type) [Field K] [NumberField K] [Algebra F K]
theorem r16 (h : IsTotallyReal K ∨ IsCMField K) : R1 F K ∧ R6 F K := by
  obtain ⟨f, k, _, _, _, _, s, σ, i, c, a, b⟩ := mod.1 F K
  have t := t16 tr f k F K s σ c
  exact ⟨t.1 (b1 parU parS unramifiedParameterInduction_holds f k i (h.imp a b) LocalLanglandsCorrespondence.Top.theoremC), t.2 (b6 parU parS unramifiedParameterRestriction_holds f k i (h.imp a b) LocalLanglandsCorrespondence.Top.theoremC)⟩
theorem r3 (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L]
    (h : Group.IsSolvable (L ≃ₐ[F] L)) : R3 K := by
  obtain ⟨f, k, l, _, _, _, ⟨σ⟩, a, b, c⟩ := mod.2 F K L h
  exact (transportAlongFieldIso_holds tr k K σ).2.1 fun π hn => (b3 parU jacB).1 k π (LocalLanglandsCorrespondence.Top.theoremC.c3b f k l a b c π hn)
end
end RamanujanSelberg
end
section
open NumberField
namespace RamanujanSelberg
theorem dnF : DnF := dnF_of quotientMeasurePeterssonProduct_holds l2I
theorem main : TotallyRealFunctorialityTheorem := fun F _ _ _ =>
  have e := representationToFormClauses_holds dnF up upS' rkL rks
  ⟨(e F).1 (representation_clauses_hold F).1, (e F).2.1 (representation_clauses_hold F).2.1 (representation_clauses_hold F).2.2.2, (e F).2.2.1 (representation_clauses_hold F).2.2.1, (e F).2.2.2.1 (r5 F), fun K _ _ _ =>
    ⟨fun L _ _ _ _ _ _ h => (e K).2.2.2.2.1 (r3 F K L h), fun h =>
      ⟨((e F).2.2.2.2.2 K).1 (r16 F K h).1, ((e F).2.2.2.2.2 K).2 (r16 F K h).2⟩⟩⟩
end RamanujanSelberg
end
