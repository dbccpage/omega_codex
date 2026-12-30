import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingStatements
import Gln.Functoriality.SmallRank.PadicGroups.FintzenShin.DegreeOneReduction
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

noncomputable section
namespace DerivedPatching.FiniteLocalHeckeRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {T₀ T M : Type} [CommRing T₀] [CommRing T]
  [AddCommGroup M] [Module T M]

def act (M : Type) [AddCommGroup M] [Module T M] (i : T₀ →+* T) : T₀ →+* AddMonoid.End M :=
  (Module.toAddMonoidEnd T M).comp i

theorem act_pow (i : T₀ →+* T) {t : T₀} {k : ℕ} (h : ∀ y : M, i t ^ k • y = 0) : act M i t ^ k = 0 := by
  show Module.toAddMonoidEnd T M (i t) ^ k = 0
  rw [← map_pow]
  ext y
  exact h y

theorem res_zero [Algebra (OE E) T₀] [Nontrivial M] (i : T₀ →+* T) (res : T →+* kl l)
    (h1 : ∀ o, res (i (algebraMap _ _ o)) = rs E o) (h2 : ∀ t, ∃ o, res (i t) = rs E o)
    (h3 : ∀ t, res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) {t : T₀} (ht : act M i t = 0) :
    res (i t) = 0 := by
  by_contra h
  obtain ⟨o, ho⟩ := h2 t
  have hu : IsUnit o := unit_iff.2 fun hl => h (ho.trans (res_iff.2 hl))
  obtain ⟨k, hk⟩ := h3 (i (t - algebraMap _ _ o)) (by simp [h1, ho])
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  have : Nontrivial (AddMonoid.End M) :=
    ⟨0, 1, fun e => hy (by simpa using (DFunLike.congr_fun e y).symm)⟩
  have hn : IsNilpotent (act M i (t - algebraMap _ _ o)) := ⟨k, act_pow i hk⟩
  rw [map_sub, ht, zero_sub] at hn
  exact (by simpa using hn.neg : IsNilpotent (act M i (algebraMap _ _ o))).not_isUnit
    ((hu.map _).map _)

end DerivedPatching.FiniteLocalHeckeRing
open DerivedPatching.FiniteLocalHeckeRing in
theorem ArithmeticGroupCohomology.localHeckeRingExists_holds : ArithmeticGroupCohomology.LocalHeckeRingExists := fun l _ E T₀ T M _ _ _ _ _ i res fM nM h1 h2 h3 => by
  let I := RingHom.ker (act M i)
  let r : T₀ ⧸ I →+* kl l := Ideal.Quotient.lift I (res.comp i) fun t ht => res_zero i res h1 h2 h3 ht
  have inj := RingHom.kerLift_injective (act M i)
  have : Finite (AddMonoid.End M) := Finite.of_injective (fun f : AddMonoid.End M => (f : M → M)) DFunLike.coe_injective
  have fin : Finite (T₀ ⧸ I) := Finite.of_injective _ inj
  have : Nontrivial (T₀ ⧸ I) := r.domain_nontrivial
  have nil : RingHom.ker r ≤ (⊥ : Ideal (T₀ ⧸ I)).radical := fun b hb => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨k, hk⟩ := h3 (i t) hb
    exact ⟨k, by
      rw [← map_pow, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, map_pow]
      exact act_pow i hk⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg nil (IsNoetherian.noetherian _)
  have lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ (T₀ ⧸ I) o ∈ RingHom.ker r := fun o ho =>
    (h1 o).trans (res_iff.2 ho)
  have residueDatum : ∀ b : T₀ ⧸ I, ∃ o : OE E, b - algebraMap _ _ o ∈ RingHom.ker r := fun b => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨o, ho⟩ := h2 t
    refine ⟨o, ?_⟩
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.2 (ho.trans (h1 o).symm)
  have hN' := le_bot_iff.1 hN
  refine ⟨artinianCompleteLocal hN' lam residueDatum, Ideal.Quotient.mkₐ _ I, RingHom.kerLift (act M i), fin,
    Ideal.Quotient.mkₐ_surjective _ _, inj, fun t y => rfl, fun t => ?_⟩
  obtain ⟨o, ho⟩ := h2 t
  have h0 : Ideal.Quotient.mk I t - algebraMap (OE E) (T₀ ⧸ I) o ∈ RingHom.ker r :=
    (map_sub r _ _).trans (sub_eq_zero.2 (ho.trans (h1 o).symm))
  exact ⟨o, (artinianCompleteLocal_max hN' lam residueDatum).ge h0, ho.symm⟩

end
end
section
open Matrix NumberField
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.DeterminantOneFiniteIndex
theorem relIndex_ne_zero_of_finite_labelling {G T : Type} [Group G] [Finite T] (A B : Subgroup G) (f : G → T)
    (h : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x⁻¹ * y ∈ B) : B.relIndex A ≠ 0 := by
  have : Finite (A ⧸ B.subgroupOf A) := Finite.of_injective (fun q : A ⧸ B.subgroupOf A => f q.out.1)
    fun q q' e => by
      rw [← q.out_eq', ← q'.out_eq']
      exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using h _ q.out.2 _ q'.out.2 e))
  exact Subgroup.index_ne_zero_of_finite
theorem index_two {G : Type} [Group G] (P : Subgroup G) (hf : P.index ≠ 0) (h : ∀ x, x ^ 2 ∈ P) :
    ∃ n : ℕ, P.index = 2 ^ n := by
  have : P.Normal := ⟨fun p hp x => by
    have e : x * p * x⁻¹ = (x * p) ^ 2 * p⁻¹ * (x⁻¹) ^ 2 := by rw [sq, sq]; group
    rw [e]; exact P.mul_mem (P.mul_mem (h _) (P.inv_mem hp)) (h _)⟩
  have : P.FiniteIndex := ⟨hf⟩
  have hp : IsPGroup 2 (G ⧸ P) := fun q => ⟨1, by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact h x⟩
  exact IsPGroup.iff_card.1 hp
variable {F : Type} [Field F] [NumberField F]
abbrev principalFiniteIdele : Fˣ →* (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ := Units.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).toMonoidHom
abbrev scA : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* GLa F 2 := GeneralLinearGroup.scalar (Fin 2)
theorem mem_stab {K : Subgroup (GLa F 2)} {g : GLa F 2} {γ : GLq F 2} :
    γ ∈ stabAt (rationalToAdelicGL₅ F 2) K g ↔ g⁻¹ * rationalToAdelicGL₅ F 2 γ * g ∈ K := by
  simp [stabAt]
theorem sc_comm (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (x : GLa F 2) : scA z * x = x * scA z := by
  have : scA z ∈ Subgroup.center (GLa F 2) := by
    rw [GeneralLinearGroup.center_eq_range_scalar]; exact ⟨z, rfl⟩
  exact (Subgroup.mem_center_iff.1 this x).symm
theorem rat_sc (a : Fˣ) : rationalToAdelicGL₅ F 2 (GeneralLinearGroup.scalar (Fin 2) a) = scA (principalFiniteIdele a) := by
  ext i j
  simp [rationalToAdelicGL₅, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite]
theorem det_sc {A : Type} [CommRing A] (z : Aˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) z) = z ^ 2 := by
  ext
  simp [sq]
theorem det_rat (γ : GLq F 2) :
    GeneralLinearGroup.det (rationalToAdelicGL₅ F 2 γ) = principalFiniteIdele (GeneralLinearGroup.det γ) :=
  GeneralLinearGroup.map_det _ _
theorem mk_sc {A : Type} [CommRing A] (z : Aˣ) :
    ProjGenLinGroup.mk (GeneralLinearGroup.scalar (Fin 2) z) = 1 := by
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]; exact ⟨z, rfl⟩
theorem lift {K : Subgroup (GLa F 2)} {g : GLa F 2} {γ : GLq F 2}
    (h : ProjGenLinGroup.mk γ ∈ stabAt (rationalToAdelicPGL F) (K.map ProjGenLinGroup.mk) (ProjGenLinGroup.mk g)) :
    ∃ z : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ, ∃ k ∈ K, g⁻¹ * rationalToAdelicGL₅ F 2 γ * g = scA z * k := by
  obtain ⟨k, hk, e⟩ := h
  have e' : ProjGenLinGroup.mk k = ProjGenLinGroup.mk (g⁻¹ * rationalToAdelicGL₅ F 2 γ * g) := by
    rw [e]; simp only [map_mul, map_inv]; simp [rationalToAdelicPGL]; rfl
  have : ProjGenLinGroup.mk (k⁻¹ * (g⁻¹ * rationalToAdelicGL₅ F 2 γ * g)) = 1 := by
    rw [map_mul, ← e', map_inv, inv_mul_cancel]
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at this
  obtain ⟨z, hz⟩ := this
  refine ⟨z, k, hk, ?_⟩
  rw [sc_comm, show scA z = _ from hz, mul_inv_cancel_left]
theorem sq_mem {K : Subgroup (GLa F 2)} (hK : ∀ k ∈ K, scA (GeneralLinearGroup.det k) ∈ K) {g : GLa F 2} {x : PGq F}
    (hx : x ∈ stabAt (rationalToAdelicPGL F) (K.map ProjGenLinGroup.mk) (ProjGenLinGroup.mk g)) :
    x ^ 2 ∈ (stabAt (rationalToAdelicGL₅ F 2) K g ⊓ (GeneralLinearGroup.det : GLq F 2 →* Fˣ).ker).map ProjGenLinGroup.mk := by
  obtain ⟨γ, rfl⟩ := ProjGenLinGroup.mk_surjective x
  obtain ⟨z, k, hk, e⟩ := lift hx
  set d := GeneralLinearGroup.det γ with hd
  have ed : principalFiniteIdele d = z ^ 2 * GeneralLinearGroup.det k := by
    rw [hd, ← det_rat]
    have := congrArg GeneralLinearGroup.det e
    simp only [map_mul, map_inv, det_sc] at this
    rw [← this, mul_comm (GeneralLinearGroup.det g)⁻¹, mul_assoc, mul_comm _ (GeneralLinearGroup.det g), mul_inv_cancel, mul_one]
  refine ⟨(GeneralLinearGroup.scalar (Fin 2) d)⁻¹ * γ ^ 2, ⟨mem_stab.2 ?_, ?_⟩, ?_⟩
  · have e2 : g⁻¹ * rationalToAdelicGL₅ F 2 ((GeneralLinearGroup.scalar (Fin 2) d)⁻¹ * γ ^ 2) * g =
        (scA (GeneralLinearGroup.det k))⁻¹ * k ^ 2 := by
      have h2 : g⁻¹ * rationalToAdelicGL₅ F 2 γ ^ 2 * g = (g⁻¹ * rationalToAdelicGL₅ F 2 γ * g) ^ 2 := by rw [sq, sq]; group
      have h3 : g⁻¹ * (scA (principalFiniteIdele d)⁻¹ * rationalToAdelicGL₅ F 2 γ ^ 2) * g = scA (principalFiniteIdele d)⁻¹ * (g⁻¹ * rationalToAdelicGL₅ F 2 γ ^ 2 * g) := by
        rw [← mul_assoc g⁻¹, ← sc_comm, mul_assoc, mul_assoc, mul_assoc]
      rw [map_mul, map_inv, map_pow, rat_sc, ← map_inv scA, h3, h2, e, (show Commute (scA z) k from sc_comm z k).mul_pow,
        ← mul_assoc, ← map_pow, ← map_mul, ed, ← map_inv, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [e2]; exact K.mul_mem (K.inv_mem (hK _ hk)) (K.pow_mem hk 2)
  · show _ ∈ MonoidHom.ker _
    rw [MonoidHom.mem_ker, map_mul, map_inv, det_sc, map_pow, ← hd, inv_mul_cancel]
  · rw [map_mul, map_inv, mk_sc, inv_one, one_mul, map_pow]
end DerivedPatching.DeterminantOneFiniteIndex
end
end
section
open Matrix
namespace DerivedPatching.ResidueMatrixBasis

variable {G : Type} [AddCommGroup G] {r s N : ℕ}

noncomputable def resMat (κ : G →+ (Fin r → ZMod N)) (b : Module.Basis (Fin s) ℤ G) :
    Matrix (Fin s) (Fin r) (ZMod N) := Matrix.of fun i j => κ (b i) j

theorem res_sum (κ : G →+ (Fin r → ZMod N)) (b : Module.Basis (Fin s) ℤ G) (x : Fin s → ℤ) :
    κ (∑ i, x i • b i) = (fun i => (x i : ZMod N)) ᵥ* resMat κ b := by
  ext j
  simp [map_sum, Matrix.vecMul, dotProduct, resMat, Finset.sum_apply]

theorem res_surj (κ : G →+ (Fin r → ZMod N)) (b : Module.Basis (Fin s) ℤ G)
    (hs : Function.Surjective κ) : Function.Surjective (resMat κ b).vecMul := by
  intro y
  obtain ⟨g, rfl⟩ := hs y
  refine ⟨fun i => (b.repr g i : ZMod N), ?_⟩
  exact (res_sum κ b _).symm.trans (by rw [b.sum_repr])

theorem res_inj [NeZero N] (κ : G →+ (Fin r → ZMod N)) (b : Module.Basis (Fin s) ℤ G)
    (hk : ∀ g, κ g = 0 → ∃ h, g = N • h) (w : Fin s → ZMod N) (hw : w ᵥ* resMat κ b = 0) : w = 0 := by
  have e : w = fun i => (((w i).val : ℤ) : ZMod N) := by ext i; simp
  rw [e, ← res_sum] at hw
  obtain ⟨h, hh⟩ := hk _ hw
  ext i
  have := congrArg (fun g => b.repr g i) hh
  simp only [b.repr_sum_self, map_nsmul, Finsupp.smul_apply] at this
  rw [e]
  simp only [this, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem rank_eq [Nontrivial (ZMod N)] [NeZero N] (κ : G →+ (Fin r → ZMod N)) (b : Module.Basis (Fin s) ℤ G)
    (hs : Function.Surjective κ) (hk : ∀ g, κ g = 0 → ∃ h, g = N • h) : s = r := by
  refine le_antisymm (le_of_fin_injective (ZMod N) (resMat κ b).vecMulLinear ?_)
    (le_of_fin_surjective (ZMod N) (resMat κ b).vecMulLinear (res_surj κ b hs))
  refine (injective_iff_map_eq_zero _).2 fun w hw => res_inj κ b hk w hw

theorem basis_of_unit {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V]
    (B₀ : Module.Basis (Fin r) Λ V) (T : (Matrix (Fin r) (Fin r) Λ)ˣ) :
    ∃ B : Module.Basis (Fin r) Λ V, ∀ i, B i = ∑ j, T.val j i • B₀ j := by
  refine ⟨B₀.map (LinearEquiv.ofLinearMap (Matrix.toLin B₀ B₀ T.val) (Matrix.toLin B₀ B₀ T⁻¹.val) ?_ ?_), fun i => ?_⟩
  · rw [← Matrix.toLin_mul, T.mul_inv, Matrix.toLin_one]
  · rw [← Matrix.toLin_mul, T.inv_mul, Matrix.toLin_one]
  · simp [Matrix.toLin_self]

theorem ringHom_val {Λ : Type} [CommRing Λ] [NeZero N] (h : (N : Λ) = 0) :
    ∃ f : ZMod N →+* Λ, ∀ x, f x = (x.val : Λ) :=
  ⟨ZMod.castHom (ringChar.dvd h) Λ, fun x => by rw [ZMod.castHom_apply, ZMod.natCast_val]⟩

end DerivedPatching.ResidueMatrixBasis

open DerivedPatching.ResidueMatrixBasis in
theorem ArithmeticGroupCohomology.latticeBasisLift_holds : ArithmeticGroupCohomology.LatticeBasisLift := by
  intro Λ G V _ _ _ _ r N κ B₀ hN hΛ hfg htf hs hk
  have : Fact (1 < N) := ⟨hN⟩
  have : NeZero N := ⟨by omega⟩
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 hfg
  have : IsAddTorsionFree G := ⟨fun n hn a c h => sub_eq_zero.1 (htf n _ (Nat.pos_of_ne_zero hn)
    (by simpa [smul_sub, sub_eq_zero] using h))⟩
  have hk' : ∀ g, κ g = 0 → ∃ h, g = N • h := fun g => (hk g).1
  have hr : Module.finrank ℤ G = r := rank_eq κ (Module.finBasis ℤ G) hs hk'
  let b := Module.finBasisOfFinrankEq ℤ G hr
  obtain ⟨f, hf⟩ := ringHom_val (N := N) hΛ
  have hU : IsUnit (resMat κ b)ᵀ := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    have e : (resMat κ b)ᵀ.mulVec = fun v => v ᵥ* resMat κ b := by
      ext1 v; exact Matrix.mulVec_transpose _ _
    rw [e]; exact res_surj κ b hs
  obtain ⟨T, hT⟩ := hU.map f.mapMatrix
  obtain ⟨B, hB⟩ := basis_of_unit B₀ T
  refine ⟨b.equivFun.symm.toAddEquiv, B, fun i => ?_⟩
  rw [hB]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [hT, hf, resMat, b.equivFun_symm_apply, Pi.single_apply]

end
section
open Polynomial TrivSqZeroExt ArithmeticGroupCohomology
noncomputable section
namespace DerivedPatching.GeometricSumRingMaps
variable {n : ℕ} {S₀ Λ : Type} [CommRing S₀] [CommRing Λ] [Algebra (GeometricSumRing S₀ n) Λ]

abbrev tt (Λ : Type) [CommRing Λ] : TrivSqZeroExt Λ Λ := 1 + inr 1

abbrev rt (S₀ : Type) [CommRing S₀] (n : ℕ) : GeometricSumRing S₀ n := AdjoinRoot.root _

theorem tt_pow (i : ℕ) : tt Λ ^ i = 1 + inr (i : Λ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih]
    ext <;> simp [tt]
    ring

theorem sum_odd {k : ℕ} : ∑ i ∈ Finset.range (2 * k + 1), i = (2 * k + 1) * k := by
  have h := Finset.sum_range_id_mul_two (2 * k + 1)
  simp only [Nat.add_sub_cancel] at h
  nlinarith

theorem tt_sum (h : (n : Λ) = 0) (ho : Odd n) : ∑ i ∈ Finset.range n, tt Λ ^ i = 0 := by
  obtain ⟨k, rfl⟩ := ho
  have hs := congrArg (Nat.cast : ℕ → Λ) (sum_odd (k := k))
  push_cast at hs h
  simp only [tt_pow]
  ext
  · simpa [fst_sum] using h
  · simp [snd_sum, hs, h]

theorem adjoinedRoot_geom_sum_eq_zero : ∑ i ∈ Finset.range n, rt S₀ n ^ i = 0 := by
  simpa [eval₂_finsetSum] using AdjoinRoot.eval₂_root (∑ i ∈ Finset.range n, X ^ i : S₀[X])

theorem adjoinedRoot_pow_eq_one : rt S₀ n ^ n = 1 := by
  have := mul_geom_sum (rt S₀ n) n
  rw [adjoinedRoot_geom_sum_eq_zero, mul_zero] at this
  exact (sub_eq_zero.mp this.symm)

theorem char_eq (hr : algebraMap (GeometricSumRing S₀ n) Λ (rt S₀ n) = 1) : (n : Λ) = 0 := by
  simpa [hr] using congrArg (algebraMap (GeometricSumRing S₀ n) Λ) (adjoinedRoot_geom_sum_eq_zero (S₀ := S₀) (n := n))

def psi (h : (n : Λ) = 0) (ho : Odd n) : GeometricSumRing S₀ n →+* TrivSqZeroExt Λ Λ :=
  AdjoinRoot.lift ((inlHom Λ Λ).comp ((algebraMap (GeometricSumRing S₀ n) Λ).comp (AdjoinRoot.of _))) (tt Λ)
    (by simpa [eval₂_finsetSum] using tt_sum h ho)

theorem fst_psi (h : (n : Λ) = 0) (ho : Odd n) (hr : algebraMap (GeometricSumRing S₀ n) Λ (rt S₀ n) = 1)
    (a : GeometricSumRing S₀ n) : (psi h ho a).fst = algebraMap (GeometricSumRing S₀ n) Λ a := by
  have : (fstHom Λ Λ Λ).toRingHom.comp (psi h ho) = algebraMap (GeometricSumRing S₀ n) Λ := by
    apply AdjoinRoot.ringHom_ext
    · ext c; simp [psi]
    · simp [psi, hr]
  exact congrArg (· a) this

def rmap (h : (n : Λ) = 0) (ho : Odd n) (hr : algebraMap (GeometricSumRing S₀ n) Λ (rt S₀ n) = 1) :
    RingHom.ker (algebraMap (GeometricSumRing S₀ n) Λ) →ₗ[GeometricSumRing S₀ n] Λ where
  toFun x := (psi h ho x.1).snd
  map_add' x y := by simp
  map_smul' a x := by
    have hx : algebraMap (GeometricSumRing S₀ n) Λ x.1 = 0 := x.2
    simp [snd_mul, fst_psi h ho hr, hx, Algebra.smul_def]

theorem rmap_u (h : (n : Λ) = 0) (ho : Odd n) (hr : algebraMap (GeometricSumRing S₀ n) Λ (rt S₀ n) = 1)
    (x : RingHom.ker (algebraMap (GeometricSumRing S₀ n) Λ)) (s : GeometricSumRing S₀ n) (hx : x.1 = (rt S₀ n - 1) * s) :
    rmap h ho hr x = algebraMap (GeometricSumRing S₀ n) Λ s := by
  have : psi h ho (rt S₀ n) = tt Λ := by simp [psi]
  show (psi h ho x.1).snd = _
  rw [hx, map_mul, map_sub, this, map_one]
  simp [snd_mul, fst_psi h ho hr]

theorem rmap_of (h : (n : Λ) = 0) (ho : Odd n) (hr : algebraMap (GeometricSumRing S₀ n) Λ (rt S₀ n) = 1)
    (x : RingHom.ker (algebraMap (GeometricSumRing S₀ n) Λ)) (hx : x.1 ∈ (AdjoinRoot.of (∑ i ∈ Finset.range n, X ^ i : S₀[X])).range) :
    rmap h ho hr x = 0 := by
  obtain ⟨c, hc⟩ := hx
  show (psi h ho x.1).snd = 0
  rw [← hc]
  simp [psi]

def uu (h : n ≠ 0) : (GeometricSumRing S₀ n)ˣ := Units.ofPowEqOne (rt S₀ n) n adjoinedRoot_pow_eq_one h

def baseSubringCharacter {K : Type} [Group K] (χ₀ : K →* S₀ˣ) :
    K →* ((AdjoinRoot.of (∑ i ∈ Finset.range n, X ^ i : S₀[X])).range)ˣ :=
  (Units.map ((AdjoinRoot.of (∑ i ∈ Finset.range n, X ^ i : S₀[X])).rangeRestrict : S₀ →* _)).comp χ₀

end DerivedPatching.GeometricSumRingMaps

open DerivedPatching.GeometricSumRingMaps in
theorem ArithmeticGroupCohomology.bocksteinDataExists_holds : ArithmeticGroupCohomology.BocksteinDataExists := by
  intro n S₀ Λ Pa _ _ _ _ L lam χ₀ ell h3 ho hr hs hχ hl
  have hn : (n : Λ) = 0 := char_eq hr
  have h0 : n ≠ 0 := by omega
  exact ⟨{ S₀ := (AdjoinRoot.of _).range
           onto := fun c => (hs c).elim fun s h => ⟨_, ⟨s, rfl⟩, h⟩
           u := uu h0
           pow := Units.pow_ofPowEqOne _ _
           red := hr
           chr := hn
           r := rmap hn ho hr
           r_u := fun x s hx => rmap_u hn ho hr x s hx
           r_0 := fun x hx => rmap_of hn ho hr x hx
           lam := lam
           χ₀ := baseSubringCharacter χ₀
           fac := hχ
           ell := ell
           ellK := hl }, rfl⟩

end
end
section
open NumberField IsDedekindDomain
open scoped Classical
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.FractionalIdealFiniteness
variable {F : Type} [Field F] [NumberField F]

theorem coe_eq (v : Pl F) (x : F) : (x : Fv v) = algebraMap F (Fv v) x := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]; rfl

theorem val_coe (v : Pl F) (x : F) : Valued.v (x : Fv v) = v.valuation F x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

theorem val_le_of_mem (v : Pl F) {b : 𝓞 F} {E : ℕ} (h : b ∈ v.asIdeal ^ E) :
    v.valuation F (algebraMap (𝓞 F) F b) ≤ WithZero.exp (-(E : ℤ)) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact (HeightOneSpectrum.intValuation_le_pow_iff_mem v b E).2 h

theorem exists_E (s : Finset (Pl F)) (d : 𝓞 F) (hd : d ≠ 0) (n : ℕ) :
    ∃ E : ℕ, ∀ v ∈ s, WithZero.exp (-(E : ℤ)) ≤ WithZero.exp (-(n : ℤ)) * v.valuation F (algebraMap (𝓞 F) F d) := by
  have hne : ∀ v : Pl F, v.valuation F (algebraMap (𝓞 F) F d) ≠ 0 := fun v => by
    simpa using hd
  refine ⟨n + ∑ v ∈ s, (-WithZero.log (v.valuation F (algebraMap (𝓞 F) F d))).toNat, fun v hv => ?_⟩
  have h1 := Finset.single_le_sum (f := fun v : Pl F => (-WithZero.log (v.valuation F (algebraMap (𝓞 F) F d))).toNat)
    (fun _ _ => Nat.zero_le _) hv
  rw [← WithZero.exp_log (hne v), ← WithZero.exp_add, WithZero.exp_le_exp]
  have h2 : WithZero.log (v.valuation F (algebraMap (𝓞 F) F d)) ≤ 0 := by
    have := HeightOneSpectrum.valuation_le_one (K := F) v d
    rw [← WithZero.exp_log (hne v), ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    exact this
  omega

theorem approx (X : Finset (Pl F)) (x : Pl F → F) (n : ℕ) :
    ∃ a : F, (∀ w ∈ X, w.valuation F (a - x w) ≤ WithZero.exp (-(n : ℤ))) ∧ ∀ w, w ∉ X → w.valuation F a ≤ 1 := by
  obtain ⟨⟨d, hdm⟩, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) X x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hdm
  have hdF : algebraMap (𝓞 F) F d ≠ 0 := by simpa using hd0
  simp only [IsLocalization.IsInteger, Algebra.smul_def] at hd
  choose! p hp using hd
  have hfin : {v : Pl F | v.valuation F (algebraMap (𝓞 F) F d) ≠ 1}.Finite := by
    refine (HeightOneSpectrum.Support.finite (𝓞 F) (algebraMap (𝓞 F) F d)⁻¹).subset fun v hv => ?_
    have h1 := lt_of_le_of_ne (HeightOneSpectrum.valuation_le_one (K := F) v d) hv
    have h0 : 0 < v.valuation F (algebraMap (𝓞 F) F d) := zero_lt_iff.2 (by simpa using hd0)
    change 1 < v.valuation F _
    rw [map_inv₀]
    exact (one_lt_inv₀ h0).2 h1
  set s := X ∪ hfin.toFinset with hs
  obtain ⟨E, hE⟩ := exists_E s d hd0 n
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) (fun v : Pl F => v.asIdeal)
    (fun _ => E) (fun v _ => Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (fun v _ u _ h e => h (HeightOneSpectrum.ext e)) (fun v => if (v.1 : Pl F) ∈ X then p v.1 else 0)
  have hdv : ∀ v : Pl F, v.valuation F (algebraMap (𝓞 F) F d) ≠ 0 := fun v => by simpa using hd0
  have key : ∀ v ∈ s, ∀ y : 𝓞 F, b - y ∈ v.asIdeal ^ E →
      v.valuation F ((algebraMap (𝓞 F) F b - algebraMap (𝓞 F) F y) / algebraMap (𝓞 F) F d) ≤ WithZero.exp (-(n : ℤ)) := by
    intro v hv y hy
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (hdv v)), ← map_sub]
    exact (val_le_of_mem v hy).trans (hE v hv)
  refine ⟨algebraMap (𝓞 F) F b / algebraMap (𝓞 F) F d, fun w hw => ?_, fun w hw => ?_⟩
  · have hws : w ∈ s := Finset.mem_union_left _ hw
    have h1 := hb w hws
    simp only [hw, if_true] at h1
    have := key w hws (p w) h1
    have e : algebraMap (𝓞 F) F b / algebraMap (𝓞 F) F d - x w =
        (algebraMap (𝓞 F) F b - algebraMap (𝓞 F) F (p w)) / algebraMap (𝓞 F) F d := by
      rw [hp w hw]; field_simp
    rwa [e]
  · by_cases hws : w ∈ s
    · have h1 := hb w hws
      simp only [hw, if_false] at h1
      have := key w hws 0 h1
      simp only [map_zero, sub_zero] at this
      exact this.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    · have h1 : w.valuation F (algebraMap (𝓞 F) F d) = 1 := by
        by_contra hc
        exact hws (Finset.mem_union_right _ (hfin.mem_toFinset.2 hc))
      rw [map_div₀, h1, div_one]
      exact HeightOneSpectrum.valuation_le_one w b

theorem close (w : Pl F) (z : Fv w) (n : ℕ) : ∃ x : F, Valued.v ((x : Fv w) - z) ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have hb := val_le_of_mem w (Ideal.pow_mem_pow hπ n)
  have hb0 : algebraMap (𝓞 F) F (π ^ n) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ (by simpa using hπ0)
  rw [← val_coe] at hb
  set u : Fv w := ((algebraMap (𝓞 F) F (π ^ n) : F) : Fv w) with hu
  have hu0 : Valued.v u ≠ 0 := by rw [hu, val_coe]; exact (map_ne_zero _).2 hb0
  have hc : Continuous fun y : Fv w => (y - z) * u⁻¹ :=
    (continuous_mul_const u⁻¹).comp (continuous_sub_right z)
  have h0 : {y : Fv w | Valued.v y < 1} ∈ nhds ((z - z) * u⁻¹) := by
    rw [sub_self, zero_mul, Valued.mem_nhds]; exact ⟨1, fun y hy => by simpa using hy⟩
  obtain ⟨x, hx⟩ := (w.denseRange_algebraMap F).mem_nhds (hc.continuousAt.preimage_mem_nhds h0)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_inv₀] at hx
  refine ⟨x, ?_⟩
  rw [coe_eq]
  exact ((mul_inv_lt_iff₀ (zero_lt_iff.2 hu0)).1 hx |>.trans_eq (one_mul _)).le.trans hb

theorem strApx (X : Finset (Pl F)) (t : ∀ w : Pl F, Fv w) (n : ℕ) :
    ∃ a : F, (∀ w ∈ X, Valued.v ((a : Fv w) - t w) ≤ WithZero.exp (-(n : ℤ))) ∧ ∀ w, w ∉ X → Valued.v (a : Fv w) ≤ 1 := by
  choose x hx using fun w => close w (t w) n
  obtain ⟨a, h1, h2⟩ := approx X x n
  refine ⟨a, fun w hw => ?_, fun w hw => (val_coe w a).trans_le (h2 w hw)⟩
  have e : (a : Fv w) - t w = ((a - x w : F) : Fv w) + ((x w : Fv w) - t w) := by
    rw [coe_eq w a, coe_eq w (a - x w), coe_eq w (x w), map_sub]; ring
  rw [e]
  exact Valuation.map_add_le _ ((val_coe w _).trans_le (h1 w hw)) (hx w)

theorem exists_den (N : Pl F → ℤ) (hN : Set.Finite {v | N v ≠ 0}) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v : Pl F, v.valuation F (algebraMap (𝓞 F) F d) ≤ WithZero.exp (-N v) := by
  choose π hπ hπ0 using fun v : Pl F => Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨∏ v ∈ hN.toFinset, π v ^ (N v).toNat, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hπ0 v), fun v => ?_⟩
  by_cases hv : v ∈ hN.toFinset
  · have h1 := Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun v => π v ^ (N v).toNat) hv) (Ideal.pow_mem_pow (hπ v) (N v).toNat)
    refine (val_le_of_mem v h1).trans (WithZero.exp_le_exp.2 ?_)
    omega
  · have h0 : N v = 0 := by simpa using hv
    rw [h0, neg_zero, WithZero.exp_zero]
    exact HeightOneSpectrum.valuation_le_one v _

theorem fracFG (N : Pl F → ℤ) (hN : Set.Finite {v | N v ≠ 0}) :
    ∃ s : Finset F, ∀ x : F, (∀ v, Valued.v (x : Fv v) ≤ WithZero.exp (N v)) → x ∈ AddSubgroup.closure (s : Set F) := by
  obtain ⟨d, hd0, hd⟩ := exists_den N hN
  have hdF : algebraMap (𝓞 F) F d ≠ 0 := by simpa using hd0
  obtain ⟨g, hg⟩ := (Module.Finite.iff_addGroup_fg.1 inferInstance : AddGroup.FG (𝓞 F)).out
  let φ : 𝓞 F →+ F := (AddMonoidHom.mulLeft (algebraMap (𝓞 F) F d)⁻¹).comp (algebraMap (𝓞 F) F).toAddMonoidHom
  refine ⟨g.image φ, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (algebraMap (𝓞 F) F d * x) fun v => by
    rw [map_mul]
    refine (mul_le_mul' (hd v) ((val_coe v x).symm.trans_le (hx v))).trans (le_of_eq ?_)
    rw [← WithZero.exp_add]; simp
  have e : x = φ y := by
    change x = (algebraMap (𝓞 F) F d)⁻¹ * algebraMap (𝓞 F) F y
    rw [hy]; field_simp
  rw [e, Finset.coe_image, ← AddMonoidHom.map_closure]
  exact AddSubgroup.mem_map_of_mem φ (by rw [hg]; trivial)

end DerivedPatching.FractionalIdealFiniteness
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.ValuationDivisibility
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {l : ℕ}

theorem int_le (w : Pl F) (z : ℤ) : Valued.v (z : Fv w) ≤ 1 := by
  have e : (z : Fv w) = ((algebraMap (𝓞 F) F (z : 𝓞 F) : F) : Fv w) := by
    rw [DerivedPatching.FractionalIdealFiniteness.coe_eq]; simp
  rw [e, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact HeightOneSpectrum.valuation_le_one w _

theorem val_pow (h : ArithmeticGroupCohomology.DegOne l w) (m : ℕ) : Valued.v ((l : Fv w) ^ m) = WithZero.exp (-(m : ℤ)) := by
  rw [map_pow, h.2.2, ← WithZero.exp_nsmul]; simp

theorem res_int (hl : l.Prime) (h : ArithmeticGroupCohomology.DegOne l w) (a : 𝓞 F) : ∃ c : ℤ, a - (c : 𝓞 F) ∈ w.asIdeal := by
  have := Fact.mk hl
  have : Nontrivial (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1
    (mem_zmultiples_of_prime_card h.2.1 (g := (1 : 𝓞 F ⧸ w.asIdeal)) (g' := Ideal.Quotient.mk _ a) one_ne_zero)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc]; simp

theorem step (hl : l.Prime) (h : ArithmeticGroupCohomology.DegOne l w) (y : Fv w) (hy : Valued.v y ≤ 1) :
    ∃ c : ℤ, Valued.v (y - c) ≤ WithZero.exp (-1 : ℤ) := by
  obtain ⟨a, ha⟩ := ArithmeticGroupCohomology.FintzenShinCharacter.ex_glob y hy
  obtain ⟨c, hc⟩ := res_int hl h a
  refine ⟨c, ArithmeticGroupCohomology.FintzenShinCharacter.lt_one_le ?_⟩
  have h1 : Valued.v ((algebraMap (𝓞 F) F (a - (c : 𝓞 F)) : F) : Fv w) < 1 := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w _).2 hc
  have e : y - (c : Fv w) = (y - ((algebraMap (𝓞 F) F a : F) : Fv w)) + ((algebraMap (𝓞 F) F (a - (c : 𝓞 F)) : F) : Fv w) := by
    rw [DerivedPatching.FractionalIdealFiniteness.coe_eq w (algebraMap (𝓞 F) F a), DerivedPatching.FractionalIdealFiniteness.coe_eq w (algebraMap (𝓞 F) F (a - (c : 𝓞 F)))]
    simp only [map_sub, map_intCast]; ring
  rw [e]
  exact Valuation.map_add_lt _ (by rwa [DerivedPatching.FractionalIdealFiniteness.coe_eq]) h1

theorem lift (hl : l.Prime) (h : ArithmeticGroupCohomology.DegOne l w) (m : ℕ) (x : Fv w) (hx : Valued.v x ≤ 1) :
    ∃ n : ℤ, ArithmeticGroupCohomology.CongruentIntModPow w m x n := by
  induction m with
  | zero => exact ⟨0, by simpa [ArithmeticGroupCohomology.CongruentIntModPow] using hx⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := ih
    have hl0 : ((l : Fv w) ^ m) ≠ 0 := by
      intro e; have := val_pow h m; rw [e, map_zero] at this; exact WithZero.exp_ne_zero this.symm
    have hv := val_pow h m
    obtain ⟨c, hc⟩ := step hl h ((x - n) / (l : Fv w) ^ m) (by
      rw [map_div₀, hv, div_le_iff₀ (by simp), one_mul]; exact hn)
    refine ⟨n + l ^ m * c, ?_⟩
    have e : x - ((n + l ^ m * c : ℤ) : Fv w) = (l : Fv w) ^ m * ((x - n) / (l : Fv w) ^ m - c) := by
      push_cast; field_simp; ring
    unfold ArithmeticGroupCohomology.CongruentIntModPow
    rw [e, map_mul, hv]
    refine (mul_le_mul' le_rfl hc).trans (le_of_eq ?_)
    rw [← WithZero.exp_add]; congr 1; push_cast; ring

theorem dvd_of_lt (hl : l.Prime) (h : ArithmeticGroupCohomology.DegOne l w) (n : ℤ) (hn : Valued.v (n : Fv w) < 1) : (l : ℤ) ∣ n := by
  by_contra hc
  obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.1 hl).coprime_iff_not_dvd).2 hc
  have e : (a : Fv w) * l + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Fv w) hab
  have h1 : Valued.v ((a : Fv w) * l) < 1 := by
    rw [map_mul, h.2.2]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (int_le w a)) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have h2 : Valued.v ((b : Fv w) * n) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (int_le w b)) hn
  have := Valuation.map_add_lt _ h1 h2
  rw [e, map_one] at this
  exact lt_irrefl _ this

theorem dvd_pow (hl : l.Prime) (h : ArithmeticGroupCohomology.DegOne l w) (m : ℕ) : ∀ n : ℤ, Valued.v (n : Fv w) ≤ WithZero.exp (-(m : ℤ)) → (l : ℤ) ^ m ∣ n := by
  induction m with
  | zero => intro n _; simp
  | succ m ih =>
    intro n hn
    have h1 : Valued.v (n : Fv w) < 1 := lt_of_le_of_lt hn (by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; push_cast; omega)
    obtain ⟨k, rfl⟩ := dvd_of_lt hl h n h1
    rw [pow_succ', ]
    refine mul_dvd_mul_left _ (ih k ?_)
    rw [Int.cast_mul, Int.cast_natCast, map_mul, h.2.2] at hn
    refine le_of_mul_le_mul_left (a := WithZero.exp (-1 : ℤ)) (hn.trans (le_of_eq ?_)) (by simp)
    rw [← WithZero.exp_add]; congr 1; push_cast; ring

end DerivedPatching.ValuationDivisibility
end
end
section
namespace ArithmeticGroupCohomology

theorem residueMap_holds : ResMap := fun _ _ _ w _ _ hl h =>
  ⟨fun x hx => DerivedPatching.ValuationDivisibility.lift hl h _ x hx,
   fun n hn => DerivedPatching.ValuationDivisibility.dvd_pow hl h _ n (by simpa [CongruentIntModPow] using hn)⟩

theorem additiveStrongApproximation_holds : AdditiveStrongApproximation₂ := fun _ _ _ X t n => DerivedPatching.FractionalIdealFiniteness.strApx X t n

theorem fractional_finitelyGenerated_holds : FracFG := fun _ _ _ N hN => DerivedPatching.FractionalIdealFiniteness.fracFG N hN

end ArithmeticGroupCohomology
end
section
open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.DeterminantOneFiniteIndex
variable {F : Type} [Field F] [NumberField F]
theorem sc_integralGLSubgroup {w : Pl F} (x : (Fv F w)ˣ) :
    GeneralLinearGroup.scalar (Fin 2) x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ↔ ‖x.val‖ = 1 := by
  have : GeneralLinearGroup.scalar (Fin 2) x = SymplecticTransfer.dg fun _ => x := by
    ext i j; simp [SymplecticTransfer.dg, Matrix.scalar_apply]
  rw [this, SymplecticTransfer.diagonal_mem_integralGL_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩
theorem cmp_sc (w : Pl F) (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) :
    localComponentGL w (scA z) = GeneralLinearGroup.scalar (Fin 2) (Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom z) := by
  ext i j
  by_cases h : i = j <;> simp [localComponentGL, Matrix.scalar_apply, h]
theorem norm_one {w : Pl F} {x : Fv F w} (h : Valued.v x = 1) : ‖x‖ = 1 := by
  have x0 : x ≠ 0 := by rintro rfl; simp at h
  have a := (SymplecticTransfer.mem_int_iff x).1 h.le
  have b := (SymplecticTransfer.mem_int_iff x⁻¹).1 (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, h, inv_one])
  rw [norm_inv] at b
  exact le_antisymm a ((inv_le_one₀ (norm_pos_iff.2 x0)).1 b)
theorem unit_of {J : ∀ w : Pl F, Subgroup (GL (Fin 2) (Fv F w))} (hJ : IsLev J) {a : Fˣ}
    (h : scA (principalFiniteIdele a) ∈ prodGL J) : a ∈ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := by
  have n : ∀ v : Pl F, ‖toV v (a : F)‖ = 1 := fun v => by
    have := (hJ.1 v).2 ((Subgroup.mem_iInf.1 h) v)
    rw [cmp_sc, sc_integralGLSubgroup] at this
    exact this
  obtain ⟨x, hx⟩ := LocalHarmonicAnalysis.Red.int_of (fun v => (n v).le)
  obtain ⟨y, hy⟩ := LocalHarmonicAnalysis.Red.int_of (x := (a : F)⁻¹) fun v => by
    rw [map_inv₀, norm_inv, n, inv_one]
  refine ⟨⟨x, y, ?_, ?_⟩, Units.ext hx⟩
  · apply RingOfIntegers.ext; simp [hx, hy]
  · apply RingOfIntegers.ext; simp [hx, hy]
theorem sub_fg {A : Type} [CommGroup A] [Group.FG A] (E : Subgroup A) : Group.FG E := by
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 inferInstance)
  exact (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff_add_fg _).2 ((Submodule.fg_iff_addSubgroup_fg
    (AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup E))).1 (IsNoetherian.noetherian _)))
theorem fin_sq {E : Subgroup Fˣ} (hE : E ≤ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range) :
    Finite (E ⧸ (powMonoidHom 2 : E →* E).range) := by
  have : Group.FG (𝓞 F)ˣ := GroupFG.iff_add_fg.2 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have h1 : Group.FG (E.comap (Units.map (algebraMap (𝓞 F) F).toMonoidHom)) := sub_fg _
  have h2 : Group.FG ((E.comap (Units.map (algebraMap (𝓞 F) F).toMonoidHom)).map
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom)) :=
    Group.fg_of_surjective (MonoidHom.subgroupMap_surjective _ _)
  rw [Subgroup.map_comap_eq_self hE] at h2
  refine CommGroup.finite_of_fg_isMulTorsion _ fun q => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨x, rfl⟩
theorem det_conj {g : GLa F 2} (x : GLa F 2) :
    GeneralLinearGroup.det (g⁻¹ * x * g) = GeneralLinearGroup.det x := by
  rw [map_mul, map_mul, map_inv, mul_comm _ (GeneralLinearGroup.det x), mul_assoc, inv_mul_cancel, mul_one]
theorem relIndex_det_ker_stabilizer_ne_zero {K : Subgroup (GLa F 2)} (hK : ∀ k ∈ K, scA (GeneralLinearGroup.det k) ∈ K)
    (hE : K.comap (scA.comp principalFiniteIdele) ≤ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range) (g : GLa F 2) :
    (((stabAt (rationalToAdelicGL₅ F 2) K g ⊓ (GeneralLinearGroup.det : GLq F 2 →* Fˣ).ker).map ProjGenLinGroup.mk).comap
      ProjGenLinGroup.mk).relIndex (stabAt (rationalToAdelicGL₅ F 2) K g) ≠ 0 := by
  have := fin_sq hE
  have hd : ∀ δ : stabAt (rationalToAdelicGL₅ F 2) K g, GeneralLinearGroup.det δ.1 ∈ K.comap (scA.comp principalFiniteIdele) := fun δ => by
    have := hK _ (mem_stab.1 δ.2)
    rwa [det_conj, det_rat] at this
  let θ : stabAt (rationalToAdelicGL₅ F 2) K g →* K.comap (scA.comp principalFiniteIdele) :=
    (GeneralLinearGroup.det.comp (stabAt (rationalToAdelicGL₅ F 2) K g).subtype).codRestrict _ hd
  let ψ := (QuotientGroup.mk' (powMonoidHom 2 : K.comap (scA.comp principalFiniteIdele) →* _).range).comp θ
  have hle : ψ.ker ≤ ((((stabAt (rationalToAdelicGL₅ F 2) K g ⊓ (GeneralLinearGroup.det : GLq F 2 →* Fˣ).ker).map
      ProjGenLinGroup.mk).comap ProjGenLinGroup.mk).subgroupOf (stabAt (rationalToAdelicGL₅ F 2) K g)) := fun δ hδ => by
    obtain ⟨e, he⟩ := (QuotientGroup.eq_one_iff _).1 hδ
    have he' : (e : Fˣ) ^ 2 = GeneralLinearGroup.det δ.1 := congrArg Subtype.val he
    refine Subgroup.mem_subgroupOf.2 ⟨(GeneralLinearGroup.scalar (Fin 2) (e : Fˣ))⁻¹ * δ.1, ⟨mem_stab.2 ?_, ?_⟩, ?_⟩
    · have : g⁻¹ * rationalToAdelicGL₅ F 2 ((GeneralLinearGroup.scalar (Fin 2) (e : Fˣ))⁻¹ * δ.1) * g =
          scA (principalFiniteIdele (e : Fˣ))⁻¹ * (g⁻¹ * rationalToAdelicGL₅ F 2 δ.1 * g) := by
        rw [map_mul, map_inv, rat_sc, ← map_inv scA, ← mul_assoc g⁻¹, ← sc_comm, mul_assoc, mul_assoc, mul_assoc]
      rw [this, map_inv]
      exact K.mul_mem (K.inv_mem e.2) (mem_stab.1 δ.2)
    · show _ ∈ MonoidHom.ker _
      rw [MonoidHom.mem_ker, map_mul, map_inv, det_sc, he', inv_mul_cancel]
    · rw [map_mul, map_inv, mk_sc, inv_one, one_mul]
  have : ψ.ker.FiniteIndex := inferInstance
  have := Subgroup.finiteIndex_of_le hle
  exact Subgroup.FiniteIndex.index_ne_zero
end DerivedPatching.DeterminantOneFiniteIndex
end
end
section
open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open ArithmeticGroupCohomology ModularityOverCMFields.PGLTwoReductionCM
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.DeterminantOneFiniteIndex
variable {F : Type} [Field F] [NumberField F]
theorem kf_of {u : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (h : ∀ v, AutomorphyLiftingStatement.vl v u = 1) : scA u ∈ BoundedDenominatorMatrices F (Fin 2) 1 := by
  refine mem_boundedDenominatorMatrices_one (AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => ?_)
  show localComponentGL v (scA u) ∈ _
  rw [cmp_sc, sc_integralGLSubgroup]
  exact norm_one (h v)
theorem data {J : ∀ w : Pl F, Subgroup (GL (Fin 2) (Fv F w))} (hJ : IsLev J) (g : GLa F 2) :
    ∃ X : Finset (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ, ∃ R : Set (GLa F 2), R.Finite ∧
      ∀ x ∈ stabAt (rationalToAdelicPGL F) (prodSubgroupPGL J) (ProjGenLinGroup.mk g), ∃ z ∈ X, ∃ r ∈ R, ∃ γ : GLq F 2,
        ProjGenLinGroup.mk γ = x ∧ ∃ k ∈ prodGL J, g⁻¹ * rationalToAdelicGL₅ F 2 γ * g = scA z * r * k := by
  obtain ⟨X, hX⟩ := ClassFieldsTheory.B.idele_fin' (E := F)
  obtain ⟨R, hR, hc⟩ := reps (MonoidHom.id _) (prodGL J) (prodGL J) (prodGL_open hJ) le_rfl
    (isCompact_CB₂ (E := F) (ι := Fin 2) (d := 1) one_ne_zero)
  refine ⟨X, R, hR, fun x hx => ?_⟩
  obtain ⟨γ, rfl⟩ := ProjGenLinGroup.mk_surjective x
  obtain ⟨y, k, hk, e⟩ := lift hx
  obtain ⟨z, hz, a, ha⟩ := hX y
  have ha' : ∀ v, AutomorphyLiftingStatement.vl v (y * (principalFiniteIdele a * z)⁻¹) = 1 := ha
  obtain ⟨r, hr, k1, hk1, e1⟩ := hc (scA (y * (principalFiniteIdele a * z)⁻¹)) (kf_of ha')
  have ey : y = principalFiniteIdele a * z * (y * (principalFiniteIdele a * z)⁻¹) := by rw [mul_comm y, mul_inv_cancel_left]
  refine ⟨z, hz, r, hr, (GeneralLinearGroup.scalar (Fin 2) a)⁻¹ * γ, ?_, k1 * k, (prodGL J).mul_mem hk1 hk, ?_⟩
  · rw [map_mul, map_inv, mk_sc, inv_one, one_mul]
  · have h1 : g⁻¹ * rationalToAdelicGL₅ F 2 ((GeneralLinearGroup.scalar (Fin 2) a)⁻¹ * γ) * g =
        scA (principalFiniteIdele a)⁻¹ * (g⁻¹ * rationalToAdelicGL₅ F 2 γ * g) := by
      rw [map_mul, map_inv, rat_sc, ← map_inv scA, ← mul_assoc g⁻¹, ← sc_comm, mul_assoc, mul_assoc, mul_assoc]
    have h2 : scA y = scA (principalFiniteIdele a) * scA z * (r * k1) := by
      rw [← e1, ← map_mul, ← map_mul]; exact congrArg scA ey
    rw [h1, e, h2]
    simp only [map_inv, mul_assoc, inv_mul_cancel_left]
theorem relIndex_stabilizer_map_pgl_ne_zero {J : ∀ w : Pl F, Subgroup (GL (Fin 2) (Fv F w))} (hJ : IsLev J) (g : GLa F 2) :
    ((stabAt (rationalToAdelicGL₅ F 2) (prodGL J) g).map ProjGenLinGroup.mk).relIndex
      (stabAt (rationalToAdelicPGL F) (prodSubgroupPGL J) (ProjGenLinGroup.mk g)) ≠ 0 := by
  obtain ⟨X, R, hR, h⟩ := data hJ g
  have := hR.to_subtype
  have h' : ∀ x, ∃ t : X × R, x ∈ stabAt (rationalToAdelicPGL F) (prodSubgroupPGL J) (ProjGenLinGroup.mk g) → ∃ γ : GLq F 2,
      ProjGenLinGroup.mk γ = x ∧ ∃ k ∈ prodGL J, g⁻¹ * rationalToAdelicGL₅ F 2 γ * g = scA t.1.1 * t.2.1 * k := fun x => by
    by_cases hx : x ∈ stabAt (rationalToAdelicPGL F) (prodSubgroupPGL J) (ProjGenLinGroup.mk g)
    · obtain ⟨z, hz, r, hr, q⟩ := h x hx
      exact ⟨(⟨z, hz⟩, ⟨r, hr⟩), fun _ => q⟩
    · obtain ⟨z, hz, r, hr, -⟩ := h 1 (one_mem _)
      exact ⟨(⟨z, hz⟩, ⟨r, hr⟩), fun c => (hx c).elim⟩
  choose f hf using h'
  refine relIndex_ne_zero_of_finite_labelling _ _ f fun x hx y hy e => ?_
  obtain ⟨γ, rfl, k, hk, e1⟩ := hf x hx
  obtain ⟨γ', rfl, k', hk', e2⟩ := hf y hy
  rw [← e] at e2
  refine ⟨γ⁻¹ * γ', mem_stab.2 ?_, by rw [map_mul, map_inv]⟩
  have : g⁻¹ * rationalToAdelicGL₅ F 2 (γ⁻¹ * γ') * g = (g⁻¹ * rationalToAdelicGL₅ F 2 γ * g)⁻¹ * (g⁻¹ * rationalToAdelicGL₅ F 2 γ' * g) := by
    simp only [map_mul, map_inv]; group
  rw [this, e1, e2, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact (prodGL J).mul_mem ((prodGL J).inv_mem hk) hk'
end DerivedPatching.DeterminantOneFiniteIndex
namespace ArithmeticGroupCohomology.SiegelCocycleIndex
open DerivedPatching.DeterminantOneFiniteIndex in
theorem idxFin : IdxFin := by
  intro F _ _ J hJ hK g
  have h1 : Subgroup.relIndex ((stabAt (rationalToAdelicGL₅ F 2) (prodGL J) g ⊓ (GeneralLinearGroup.det : GLq F 2 →* Fˣ).ker).map
      ProjGenLinGroup.mk) ((stabAt (rationalToAdelicGL₅ F 2) (prodGL J) g).map ProjGenLinGroup.mk) ≠ 0 := by
    rw [← Subgroup.relIndex_comap]
    exact relIndex_det_ker_stabilizer_ne_zero hK (fun a ha => unit_of hJ ha) g
  have h2 := Subgroup.relIndex_ne_zero_trans h1 (relIndex_stabilizer_map_pgl_ne_zero hJ g)
  exact ⟨⟨h2⟩, index_two _ h2 fun x => Subgroup.mem_subgroupOf.2 (by
    simpa using sq_mem hK x.2)⟩
end ArithmeticGroupCohomology.SiegelCocycleIndex
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
def OpsEx' : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLCohomologyData F E q N m Λ) (D : Shape F) (κ) (Y : UnitaryHeckeSystem D (Aco E q N m) κ)
  (lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))), U.Ok → D.Ok → D.Y = U.Y → D.Z = U.Zs → D.ϖ = U.ϖ → D.I = U.I4 → U.Lev D.J →
  U.Kap D.J lam κ → FintzenShinPair U.w₀ l m (D.J U.w₀) lam →
  (∀ w, w ∉ D.Z → cP (E := F) w ≠ w → (Y.L.res (D.j w)).K = D.J w ∧ IsLocLev (Y.L.res (D.j w)) (iwahoriFourCharacter U.ch w) ∧
    ∀ x ∈ Y.L.K, ∃ k, D.j w k ∈ Y.L.K ∧ ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h)) →
  ∃ Sa ιP LM χ₀ aM o sat, U.Ops Y Sa ιP LM χ₀ aM o sat
def DegreeOneRingHomExists : Prop := ∀ (F : Fld) [NumberField F] (w : Pl F) (l : ℕ) [Fact l.Prime], DegOne l w →
  ∃ r : w.adicCompletionIntegers F →+* ℤ_[l], ∀ (x : w.adicCompletionIntegers F) (m : ℕ) (n : ℤ),
    CongruentIntModPow w m (x : Fv w) n → (l : ℤ_[l]) ^ m ∣ r x - n
namespace LocalComponentCharacters
variable {F : Fld} [NumberField F] {w : Pl F} {l : ℕ}
theorem v_int (n : ℤ) : Valued.v (n : Fv w) ≤ 1 := by
  have : (n : Fv w) ∈ w.adicCompletionIntegers F := intCast_mem _ n
  exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 this
theorem cong_add {m : ℕ} {x y : Fv w} {a b : ℤ} (h : CongruentIntModPow w m x a) (h' : CongruentIntModPow w m y b) : CongruentIntModPow w m (x + y) (a + b) := by
  have e : x + y - ((a + b : ℤ) : Fv w) = (x - a) + (y - b) := by push_cast; ring
  unfold CongruentIntModPow at *
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le h h')
theorem cong_mul {m : ℕ} {x y : Fv w} {a b : ℤ} (hx : Valued.v x ≤ 1) (h : CongruentIntModPow w m x a) (h' : CongruentIntModPow w m y b) :
    CongruentIntModPow w m (x * y) (a * b) := by
  have e : x * y - ((a * b : ℤ) : Fv w) = x * (y - b) + (b : Fv w) * (x - a) := by push_cast; ring
  unfold CongruentIntModPow at *
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact (mul_le_mul' hx h').trans (by simp)
  · rw [map_mul]; exact (mul_le_mul' (v_int b) h).trans (by simp)
theorem cong_mono {a b : ℕ} (h : a ≤ b) {x : Fv w} {n : ℤ} (hc : CongruentIntModPow w b x n) : CongruentIntModPow w a x n :=
  le_trans hc (WithZero.exp_le_exp.2 (by omega))
theorem cong_eq (hl : l.Prime) (hd : DegOne l w) {m : ℕ} {x : Fv w} {a b : ℤ} (h : CongruentIntModPow w m x a) (h' : CongruentIntModPow w m x b) :
    (a : ZMod (l ^ m)) = b := by
  have e : (0 : Fv w) - ((a - b : ℤ) : Fv w) = (x - a) - (x - b) := by push_cast; ring
  have h0 : CongruentIntModPow w m 0 (a - b) := by
    unfold CongruentIntModPow at *
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le h h')
  have := (residueMap_holds F w l m hl hd).2 _ h0
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast this
variable (hl : l.Prime) (hd : DegOne l w)
include hl hd
def reductionModPrimePow₃ (k : ℕ) : w.adicCompletionIntegers F →+* ZMod (l ^ k) where
  toFun x := ((residueMap_holds F w l k hl hd).1 x.1 x.2).choose
  map_one' := by
    have h := ((residueMap_holds F w l k hl hd).1 (1 : w.adicCompletionIntegers F).1 (1 : w.adicCompletionIntegers F).2).choose_spec
    have h1 : CongruentIntModPow w k ((1 : w.adicCompletionIntegers F).1) 1 := by simp [CongruentIntModPow]
    simpa using cong_eq hl hd h h1
  map_zero' := by
    have h := ((residueMap_holds F w l k hl hd).1 (0 : w.adicCompletionIntegers F).1 (0 : w.adicCompletionIntegers F).2).choose_spec
    have h1 : CongruentIntModPow w k ((0 : w.adicCompletionIntegers F).1) 0 := by simp [CongruentIntModPow]
    simpa using cong_eq hl hd h h1
  map_add' x y := by
    have h := ((residueMap_holds F w l k hl hd).1 (x + y).1 (x + y).2).choose_spec
    have hx := ((residueMap_holds F w l k hl hd).1 x.1 x.2).choose_spec
    have hy := ((residueMap_holds F w l k hl hd).1 y.1 y.2).choose_spec
    have := cong_eq hl hd h (cong_add hx hy)
    simpa using this
  map_mul' x y := by
    have h := ((residueMap_holds F w l k hl hd).1 (x * y).1 (x * y).2).choose_spec
    have hx := ((residueMap_holds F w l k hl hd).1 x.1 x.2).choose_spec
    have hy := ((residueMap_holds F w l k hl hd).1 y.1 y.2).choose_spec
    have := cong_eq hl hd h (cong_mul x.2 hx hy)
    simpa using this
theorem reductionModPrimePow_eq (k : ℕ) (x : w.adicCompletionIntegers F) {n : ℤ} (h : CongruentIntModPow w k x.1 n) : reductionModPrimePow₃ hl hd k x = n :=
  cong_eq hl hd ((residueMap_holds F w l k hl hd).1 x.1 x.2).choose_spec h
end LocalComponentCharacters
theorem degreeOneRingHomExists_holds : DegreeOneRingHomExists := fun F _ w l _ hd => by
  have hl : l.Prime := Fact.out
  have hc : ∀ (a b : ℕ) (h : a ≤ b), (ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ a))).comp (LocalComponentCharacters.reductionModPrimePow₃ hl hd b) = LocalComponentCharacters.reductionModPrimePow₃ hl hd a := by
    intro a b h
    ext x
    have hx := ((residueMap_holds F w l b hl hd).1 x.1 x.2).choose_spec
    rw [RingHom.comp_apply, LocalComponentCharacters.reductionModPrimePow_eq hl hd b x hx, map_intCast, LocalComponentCharacters.reductionModPrimePow_eq hl hd a x (LocalComponentCharacters.cong_mono h hx)]
  refine ⟨PadicInt.lift hc, fun x m n h => ?_⟩
  have e := RingHom.congr_fun (PadicInt.lift_spec hc m) x
  rw [RingHom.comp_apply, LocalComponentCharacters.reductionModPrimePow_eq hl hd m x h] at e
  have : PadicInt.lift hc x - n ∈ RingHom.ker (PadicInt.toZModPow (p := l) m) := by
    rw [RingHom.mem_ker, map_sub, e, map_intCast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
  exact_mod_cast this
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace UnitaryHeckeDataExistence
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ]
theorem hpoly_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n q : ℕ) (t : ℕ → A) :
    (UnitarySimilitudeShimura.hpoly n q t).map f = UnitarySimilitudeShimura.hpoly n q (fun i => f (t i)) := by
  simp [UnitarySimilitudeShimura.hpoly, Polynomial.map_sum, Polynomial.map_monomial]
theorem hpoly_congr {A : Type} [CommRing A] (n q : ℕ) (t t' : ℕ → A) (h : ∀ j ≤ n, t j = t' j) :
    UnitarySimilitudeShimura.hpoly n q t = UnitarySimilitudeShimura.hpoly n q t' := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (by simpa [Nat.lt_succ_iff] using hj)]
theorem union_subset_badPlaces (U : PGLCohomologyData F E q N m Λ) (hU : U.Ok) : U.Y ∪ U.Zs ⊆ U.B4 := by
  intro w hw
  have h0 := hU.sub.2.2.1 hU.w0.1
  have h1 := hU.cjB _ h0
  simp only [PGLCohomologyData.Zs, PGLCohomologyData.B4, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at *
  rcases hw with h | ((⟨h, -⟩ | h) | h | h)
  · exact Or.inl (Or.inl (hU.sub.2.1 h))
  · exact Or.inr h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl (h ▸ h0))
  · exact Or.inl (Or.inl (h ▸ h1))
theorem conjPlace_mem_badPlaces (U : PGLCohomologyData F E q N m Λ) (hU : U.Ok) (w : Pl F) (hw : w ∈ U.B4) : cP (E := F) w ∈ U.B4 := by
  simp only [PGLCohomologyData.B4, Finset.mem_union] at *
  rcases hw with (h | h) | h
  · exact Or.inl (Or.inl (hU.cjB _ h))
  · exact Or.inl (Or.inr (hU.cj U.Xs (by simp) w h).1)
  · exact Or.inr (hU.cj U.Rs (by simp) w h).1
theorem residue_satake_mem_subring (U : PGLCohomologyData F E q N m Λ) (S₀ : Subring (kl l)) (hc : ∀ s, U.res (C s) ∈ S₀) (hv : ∀ w, U.res (U.var w) ∈ S₀)
    (w : Pl F) (i : ℕ) : U.res (U.sphericalSatakeImage w i) ∈ S₀ := by
  have hvec : ∀ x y z : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ, U.res x ∈ S₀ → U.res y ∈ S₀ → U.res z ∈ S₀ →
      ∀ j : Fin 3, U.res (![x, y, z] j) ∈ S₀ := by
    intro x y z hx hy hz j
    fin_cases j
    · simpa using hx
    · simpa using hy
    · simpa using hz
  have h1 : U.res 1 ∈ S₀ := by simpa using S₀.one_mem
  have hm : ∀ a b, U.res (C a * U.var b) ∈ S₀ := fun a b => by
    rw [map_mul]; exact S₀.mul_mem (hc _) (hv _)
  unfold PGLCohomologyData.sphericalSatakeImage
  rw [map_sum]
  refine S₀.sum_mem fun a _ => ?_
  rw [map_sum]
  refine S₀.sum_mem fun b _ => ?_
  split_ifs
  · rw [map_mul, map_mul]
    exact S₀.mul_mem (S₀.mul_mem (hc _) (hvec _ _ _ h1 (hm _ _) (hc _) _)) (hvec _ _ _ h1 (hm _ _) (hc _) _)
  · simp
theorem runEx2_main (hA : ShapeEx) (hB : OpsEx') (hC : SubEx) (hS : SatAlg) : RunEx2 := by
  intro l _ F _ _ E q N m Λ _ _ U b n hU hb hd
  obtain ⟨D, κ, Y, lam, hDok, hDY, hDZ, hDϖ, hDI, hLev, hKap, hFSX, hFSP, hyp454, hker, hchi, hloc⟩ := hA l F E q N m Λ U hU
  obtain ⟨Sa, ιP, LM, χ₀, aM, o, sat, hO⟩ := hB l F E q N m Λ U D κ Y lam hU hDok hDY hDZ hDϖ hDI hLev hKap hFSX hloc
  let σ : MvPolynomial D.I (Aco E q N m) →+* MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ :=
    eval₂Hom (C.comp (algebraMap _ Λ)) sat
  have hσC : ∀ s, σ (C s) = C (algebraMap _ Λ s) := fun s => by simp [σ]
  have hσX : ∀ x, σ (X x) = sat x := fun x => by simp [σ]
  have hIm : ∀ x, x ∈ D.I ↔ x ∈ U.I4 := fun x => by rw [hDI]
  have hseq : ∀ w i (h : (w, i) ∈ D.I), σ (seqAt (D := D) X w i) = sat ⟨(w, i), h⟩ := fun w i h => by
    rw [seqAt, dif_pos h, hσX]
  have hsub := union_subset_badPlaces U hU
  refine ⟨⟨D, κ, Y, U.w₀, lam, U.B4, U.res.comp σ⟩, σ, ⟨⟨hDY, hDZ, rfl, hDϖ, rfl, rfl⟩, ?_, hσC, ?_, hchi, ?_, ?_⟩, ?_, ?_⟩
  · intro hs hg hn
    refine { ok := hDok, pos := hU.pos.1, fs := ⟨hFSP, ?_, hU.w0.1⟩, neat := hyp454, at₀ := hKap.w0,
             atc := ⟨hLev.c0, hKap.c0⟩, ker := hker, sub := ⟨?_, ?_, conjPlace_mem_badPlaces U hU⟩, full := ⟨?_, ?_⟩, resS := hs, resT := ?_, gen := hg, auxiliaryCondition₂ := hn }
    · show U.w₀ ∈ D.Z
      rw [hDZ]; simp [PGLCohomologyData.Zs]
    · show D.Y ∪ D.Z ⊆ U.B4
      rw [hDY, hDZ]; exact hsub
    · exact hU.sub.2.2.1.trans fun w h => Finset.mem_coe.2 (by
        simp only [PGLCohomologyData.B4, Finset.mem_union]; exact Or.inl (Or.inl (Finset.mem_coe.1 h)))
    · exact fun w hw hc i h1 h4 => (hIm _).2 (Or.inl ⟨hw, hc, h1, h4⟩)
    · intro x hx
      rcases (hIm x).1 hx with h | h
      · exact Or.inl h.1
      · exact Or.inr (by show x.1 ∈ D.Y; rw [hDY]; exact hU.sub.1 h.1)
    · show U.res (σ (C (AdjoinRoot.root _))) = 1
      rw [hσC, hU.root, map_one, map_one]
  · intro w hw hc η' hη
    show (UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (seqAt (D := D) X w)).map σ = _
    rw [hpoly_map, ← hS l F E q N m Λ U w η' hη (LatticeHeightProductFormula.absNorm_cPl w)]
    refine hpoly_congr _ _ _ _ fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h0 : (w, 0) ∉ D.I := fun h => by have := (hDok.idx _ h).2.2.1; simp at this
      simp [seqAt, h0]
    · have hm : (w, j) ∈ D.I := (hIm _).2 (Or.inl ⟨hw, hc, hj0, hj⟩)
      rw [hseq w j hm, if_neg (by omega)]
      exact hO.sph ⟨(w, j), hm⟩ hw
  · intro w hw
    have h : (w, 1) ∈ D.I := (hIm _).2 (Or.inr ⟨hw, Or.inl rfl⟩)
    exact ⟨h, (hseq w 1 h).trans (hO.u₁ ⟨(w, 1), h⟩ hw rfl)⟩
  · intro w hw hc h1 h2
    have hi : ∀ i, 1 ≤ i → i ≤ 4 → (w, i) ∈ D.I := fun i a b => (hIm _).2 (Or.inr ⟨hw, Or.inr ⟨hc, h1, h2, a, b⟩⟩)
    refine ⟨hi, ?_, ?_, ?_⟩
    · show U.res (σ _) = _
      rw [hseq w 2 (hi 2 (by norm_num) (by norm_num))]
      exact (hO.u₂ ⟨(w, 2), _⟩ hw hc h1 h2).1 rfl
    · show U.res (σ _) = _
      rw [hseq w 3 (hi 3 (by norm_num) (by norm_num))]
      exact (hO.u₂ ⟨(w, 3), _⟩ hw hc h1 h2).2.1 rfl
    · show U.res (σ _) = _
      rw [hseq w 4 (hi 4 (by norm_num) (by norm_num))]
      exact (hO.u₂ ⟨(w, 4), _⟩ hw hc h1 h2).2.2 rfl
  · intro S₀ hc hv z
    show U.res (σ (X z)) ∈ S₀
    rw [hσX]
    obtain ⟨⟨w, i⟩, hz⟩ := z
    have hm : ∀ a b, U.res (C a * U.var b) ∈ S₀ := fun a b => by
      rw [map_mul]; exact S₀.mul_mem (hc _) (hv _)
    rcases (hIm _).1 hz with h | ⟨hw, h⟩
    · rw [hO.sph ⟨(w, i), hz⟩ h.1]
      exact residue_satake_mem_subring U S₀ hc hv _ _
    · by_cases hi : i = 1
      · subst hi
        rw [hO.u₁ ⟨(w, 1), hz⟩ hw rfl]
        exact hm _ _
      · obtain ⟨hcw, h1, h2, a, b⟩ := h.resolve_left hi
        have hu := hO.u₂ ⟨(w, i), hz⟩ hw hcw h1 h2
        have : i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl
        · rw [hu.1 rfl]; exact hc _
        · rw [hu.2.1 rfl]; exact hm _ _
        · rw [hu.2.2 rfl]; exact hc _
  · exact hC l F E q N m Λ U D κ Y lam Sa ιP LM χ₀ aM o sat b n σ hU hDok hLev hFSX hO hσC hσX hb hd
end UnitaryHeckeDataExistence
end ArithmeticGroupCohomology
end
end
section
namespace ArithmeticGroupCohomology
theorem runEx2_of (hA : ShapeEx) (hB : OpsEx') (hC : SubEx) (hS : SatAlg) : RunEx2 :=
  UnitaryHeckeDataExistence.runEx2_main hA hB hC hS
end ArithmeticGroupCohomology
end
