import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ChoiceOfFieldsNoncongruent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CharacterExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ActionOnRootsOfUnity
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.AuxiliaryPrimesNoncongruent
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.Q.InertiaFrobeniusCongruence
open DworkFamily DworkFamily.M

variable {N n u : ℕ}

lemma frob_perm {k : Type} [Field k] (p f' : ℕ) [Fact p.Prime] [CharP k p] (c : kˣ) (Y D : GL (Fin n) k)
    (d : Fin n → k) (hD : D.val = Matrix.diagonal d) (hR : HasFrobeniusFixedEntries (p ^ f') (c • (Y * D * Y⁻¹))) (i : Fin n) :
    ∃ i', ((c : k) * d i') ^ (p ^ f') = (c : k) * d i := by
  let φ : k →+* k := iterateFrobenius k p f'
  have hφ : ∀ x, φ x = x ^ p ^ f' := fun x => iterateFrobenius_def p f' x
  let A : Matrix (Fin n) (Fin n) k := (c • (Y * D * Y⁻¹)).val
  have hA : A.map φ = A := by
    ext a b
    rw [Matrix.map_apply, hφ]
    exact hR a b
  have hA2 : A = Y.val * Matrix.diagonal (fun i => (c : k) * d i) * (Y⁻¹).val := by
    have h1 : A = (c : k) • (Y.val * D.val * (Y⁻¹).val) := rfl
    have h2 : Matrix.diagonal (fun i => (c : k) * d i) = (c : k) • Matrix.diagonal d := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.diagonal_apply_ne _ hab]
    rw [h1, hD, h2, Matrix.mul_smul, Matrix.smul_mul]
  have hP : A.charpoly = ∏ i, (X - C ((c : k) * d i)) := by
    rw [hA2]
    have := Matrix.charpoly_units_conj Y (Matrix.diagonal fun i => (c : k) * d i)
    rw [Matrix.charpoly_diagonal, ← Matrix.coe_units_inv] at this
    exact this
  have hP2 : A.charpoly = ∏ i, (X - C (φ ((c : k) * d i))) := by
    conv_lhs => rw [← hA, Matrix.charpoly_map, hP]
    simp [Polynomial.map_prod]
  have hroot : IsRoot A.charpoly ((c : k) * d i) := by
    rw [hP, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hP2, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i', -, h⟩ := hroot
  refine ⟨i', ?_⟩
  simp only [eval_sub, eval_X, eval_C] at h
  rw [← hφ]
  exact (sub_eq_zero.1 h).symm

lemma sum_u (P : Par N n u) : ∑ i : Fin n, (u : ZMod N) ^ i.val = 0 := by
  have hn : 1 < n := P.np.one_lt
  have h1 := (P.unit 1 one_pos hn)
  rw [pow_one] at h1
  apply h1.mul_left_cancel
  rw [mul_zero, Fin.sum_univ_eq_sum_range (fun i => (u : ZMod N) ^ i) n, ← neg_sub (u : ZMod N) 1,
    neg_mul, mul_comm, geom_sum_mul, ← P.ord, pow_orderOf_eq_one, sub_self, neg_zero]

lemma core {k : Type} [Field k] (P : Par N n u) (p f' : ℕ) [Fact p.Prime] [CharP k p] (hnN : ¬ n ∣ N)
    (w : k) (hw : IsPrimitiveRoot w N) (e : ZMod N) (he : IsUnit e) (c : kˣ) (Y D : GL (Fin n) k)
    (hD : D.val = Matrix.diagonal fun i : Fin n => w ^ (e * (u : ZMod N) ^ i.val).val)
    (hR : HasFrobeniusFixedEntries (p ^ f') (c • (Y * D * Y⁻¹))) :
    ∃ b : ℕ, (p : ZMod N) ^ f' = (u : ZMod N) ^ b := by
  have h0 : 0 < N := by have := P.three; omega
  have : NeZero N := ⟨h0.ne'⟩
  have hn0 : 0 < n := P.np.pos
  let W : ZMod N → k := fun a => w ^ a.val
  have hWadd : ∀ a b, W (a + b) = W a * W b := fun a b => by
    show w ^ _ = w ^ _ * w ^ _
    rw [← pow_add, ZMod.val_add, ← Nat.mod_add_div (a.val + b.val) N, pow_add, pow_mul, hw.pow_eq_one, one_pow,
      mul_one, Nat.mod_add_div]
  have hW0 : W 0 = 1 := by simp [W]
  have hWinj : ∀ a b, W a = W b → a = b := fun a b h =>
    ZMod.val_injective _ (hw.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
  have hWq : ∀ (m : ℕ) a, W a ^ m = W ((m : ZMod N) * a) := fun m a => by
    induction m with
    | zero => simp [hW0]
    | succ m ih =>
      rw [pow_succ, ih, ← hWadd]
      congr 1
      push_cast
      ring
  let E : Fin n → ZMod N := fun i => e * (u : ZMod N) ^ i.val
  have hperm := frob_perm (n := n) p f' c Y D (fun i => W (E i)) hD hR
  choose π hπ using hperm
  have hc0 : (c : k) ≠ 0 := c.ne_zero
  have hEinj : Function.Injective E := fun i i' h => by
    have h2 := he.mul_left_cancel h
    have hu : IsUnit (u : ZMod N) := IsUnit.of_pow_eq_one (P.ord ▸ pow_orderOf_eq_one (u : ZMod N)) hn0.ne'
    have hord : orderOf hu.unit = n := by rw [← orderOf_units, IsUnit.unit_spec, P.ord]
    have h3 : hu.unit ^ i.val = hu.unit ^ i'.val := Units.ext (by simpa using h2)
    exact Fin.ext (pow_injOn_Iio_orderOf (by simp [hord]) (by simp [hord]) h3)
  have hπinj : Function.Injective π := fun i i' h => by
    have h1 := hπ i
    rw [h, hπ i'] at h1
    exact hEinj (hWinj _ _ (mul_left_cancel₀ hc0 h1).symm)
  have hπb : Function.Bijective π := Finite.injective_iff_bijective.1 hπinj
  let i₀ : Fin n := ⟨0, hn0⟩
  obtain ⟨i₁, hi₁⟩ := hπb.2 i₀
  set q : ℕ := p ^ f' with hq
  have hkey : ∀ i, (q : ZMod N) * E (π i) + E i₁ = E i + (q : ZMod N) * E i₀ := fun i => by
    apply hWinj
    rw [hWadd, hWadd, ← hWq, ← hWq]
    have a1 := hπ i
    have a2 := hπ i₁
    rw [hi₁] at a2
    rw [mul_pow] at a1 a2
    have hcq : (c : k) ^ q ≠ 0 := pow_ne_zero _ hc0
    apply mul_left_cancel₀ (mul_ne_zero hcq hc0)
    calc (c : k) ^ q * c * (W (E (π i)) ^ q * W (E i₁))
        = ((c : k) ^ q * W (E (π i)) ^ q) * (c * W (E i₁)) := by ring
      _ = (c * W (E i)) * ((c : k) ^ q * W (E i₀) ^ q) := by rw [a1, a2]
      _ = (c : k) ^ q * c * (W (E i) * W (E i₀) ^ q) := by ring
  have hsE : ∑ i, E i = 0 := by
    show ∑ i : Fin n, e * (u : ZMod N) ^ i.val = 0
    rw [← Finset.mul_sum, sum_u P, mul_zero]
  have hsπ : ∑ i, E (π i) = 0 := by rw [hπb.sum_comp E, hsE]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) (fun i _ => hkey i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsπ, hsE, mul_zero, zero_add, zero_add,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hnu : IsUnit (n : ZMod N) := (ZMod.isUnit_iff_coprime n N).2 ((Nat.Prime.coprime_iff_not_dvd P.np).2 hnN)
  have h5 := hnu.mul_left_cancel hsum
  refine ⟨i₁.val, ?_⟩
  have h6 : E i₀ = e := by simp [E, i₀]
  rw [h6] at h5
  have h7 : e * (u : ZMod N) ^ i₁.val = e * (q : ZMod N) := by rw [mul_comm e (q : ZMod N)]; exact h5
  have h8 := he.mul_left_cancel h7
  rw [h8, hq, Nat.cast_pow]

lemma prim_res {p : ℕ} [Fact p.Prime] [CharP (kl p) p] (hpN : ¬ p ∣ N) (h0 : 0 < N) (w : Ol p)
    (hw : IsPrimitiveRoot w N) : IsPrimitiveRoot (IsLocalRing.residue (Ol p) w) N := by
  refine IsPrimitiveRoot.mk_of_lt _ h0 (by rw [← map_pow, hw.pow_eq_one, map_one]) fun l hl hlN h1 => ?_
  have hv : w ^ l ≠ 1 := hw.pow_ne_one_of_pos_of_lt hl.ne' hlN
  have hvN : (w ^ l) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow]
  have gs : ∑ i ∈ Finset.range N, (w ^ l) ^ i = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hv)
    rw [mul_geom_sum, hvN, sub_self, mul_zero]
  have := congrArg (IsLocalRing.residue (Ol p)) gs
  rw [map_sum, map_zero] at this
  simp only [map_pow, ← pow_mul] at this
  have h3 : ∀ i, IsLocalRing.residue (Ol p) w ^ (l * i) = 1 := fun i => by rw [pow_mul, h1, one_pow]
  simp only [h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  exact hpN ((CharP.cast_eq_zero_iff (kl p) p N).1 this)

end DworkFamily.Q.InertiaFrobeniusCongruence

namespace DworkFamily.Q
open DworkFamily DworkFamily.M

theorem fqn : ResidueCardCongruentOne := by
  intro N n u p f' _ j J F Xp P hpN hnN hf hint hrat
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have h0 : 0 < N := by have := P.three; omega
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (0 : Qb)
  obtain ⟨z, hz⟩ := MonodromyDecompositionGroup.ex_prim (N := N) h0
  obtain ⟨g, hov, hgt, hdec, -⟩ := MonodromyTraceIdentity.exists_decomposition_elt_scaling p0 1 z (hz.ne_zero h0.ne') (by simp)
  have hzN := hz.pow_eq_one
  have hg : ScalesParameterByRootOfUnity N n u g := ⟨1, 1, z, hov, MonodromyDecompositionGroup.memPowersMod_one₄ P, MonodromyDecompositionGroup.actsOnRootsOfUnityByPow_one₂ P, hzN, hgt⟩
  obtain ⟨X, hX⟩ := F.spec0 p0
  have hr := hX g 1 z hg hdec hgt
  obtain ⟨c, hc⟩ := hrat g hg
  obtain ⟨e, he, hv⟩ := F.v0z
  have hw : j z ^ N = 1 := by rw [← map_pow, hzN, map_one]
  let w' : Ol p := ⟨j z, MonodromyDecompositionGroup.mem_integers_of_pow_eq_one_of_ne_zero h0.ne' hw⟩
  have hw' : IsPrimitiveRoot w' N := by
    have h1 : IsPrimitiveRoot (j z) N := hz.map_of_injective j.injective
    exact h1.of_map_of_injective (f := (Ol p).subtype) Subtype.val_injective
  have hprim := InertiaFrobeniusCongruence.prim_res hpN h0 w' hw'
  let ζ₀ : kl p := IsLocalRing.residue (Ol p) w'
  have hD : (rd (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => ζ₀ ^ (e * (u : ZMod N) ^ i.val).val := by
    ext i i'
    have hvv := congrFun (congrFun (hv z hzN) i) i'
    rw [MonodromyDecompositionGroup.genericFibreGL_val] at hvv
    by_cases hii : i = i'
    · subst hii
      rw [Matrix.diagonal_apply_eq] at hvv ⊢
      have h4 : (F.V0 1 z).val i i = w' ^ (e * (u : ZMod N) ^ i.val).val := Subtype.ext hvv
      show IsLocalRing.residue (Ol p) ((F.V0 1 z).val i i) = _
      rw [h4, map_pow]
    · rw [Matrix.diagonal_apply_ne _ hii] at hvv ⊢
      have h4 : (F.V0 1 z).val i i' = 0 := Subtype.ext hvv
      show IsLocalRing.residue (Ol p) ((F.V0 1 z).val i i') = _
      rw [h4, map_zero]
  have hR : M.HasFrobeniusFixedEntries (p ^ f') (c • ((Xp * X) * rd (F.V0 1 z) * (Xp * X)⁻¹)) := by
    have h1 : (Xp * X) * rd (F.V0 1 z) * (Xp * X)⁻¹ = Xp * F.rhob g * Xp⁻¹ := by
      rw [hr]; group
    rw [h1]; exact hc
  obtain ⟨b, hb⟩ := InertiaFrobeniusCongruence.core P p f' hnN ζ₀ hprim e he c (Xp * X) (rd (F.V0 1 z)) hD hR
  have h9 := hint f' b hb
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  push_cast
  exact h9

end DworkFamily.Q

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.SquarefreeCyclotomicAction
open PolarisedDeformation DworkFamily

lemma sum_range_primitiveRoot_pow_eq_ite {N : ℕ} {ζ : Qb} (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    ∑ k ∈ Finset.range N, (ζ ^ m) ^ k = ((if N ∣ m then N else 0 : ℕ) : Qb) := by
  split_ifs with h
  · have : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).2 h
    simp [this]
  · have ne : ζ ^ m ≠ 1 := mt (hζ.pow_eq_one_iff_dvd m).1 h
    have := geom_sum_mul (ζ ^ m) N
    rw [← pow_mul, mul_comm m N, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at this
    simpa using (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 ne)

lemma ex_prim {N : ℕ} (hN : 0 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  have : NeZero N := ⟨hN.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

lemma exists_actsOnRootsOfUnityByPow {N : ℕ} (hN : 0 < N) (g : G) : ∃ a : ZMod N, DworkFamily.ActsOnRootsOfUnityByPow N g a := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 : (g ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨(i : ZMod N), fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

lemma memPowersMod_of_mem_gal {N n u : ℕ} (hp : Par N n u) {t : G} (ht : t ∈ Gal (K0 N n u))
    {b : ZMod N} (hb : DworkFamily.ActsOnRootsOfUnityByPow N t b) : MemPowersMod N n u b := by
  have N0 : 0 < N := by have := hp.three; omega
  have : NeZero N := ⟨N0.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim N0
  have n0 : 0 < n := hp.np.pos
  have un : (u : ZMod N) ^ n = 1 := hp.ord ▸ pow_orderOf_eq_one _
  have key : ∀ k : ℕ, ∑ j ∈ Finset.range n, ζ ^ (k * (b.val * u ^ j)) =
      ∑ j ∈ Finset.range n, ζ ^ (k * u ^ j) := fun k => by
    have hz : (ζ ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have fix : t (∑ j ∈ Finset.range n, (ζ ^ k) ^ (u ^ j)) = ∑ j ∈ Finset.range n, (ζ ^ k) ^ (u ^ j) :=
      CharactersWithLocalConditions.mem_Gal.1 ht _ (IntermediateField.subset_adjoin _ _ ⟨ζ ^ k, hz, rfl⟩)
    rw [map_sum] at fix
    simp only [map_pow, hb ζ hζ.pow_eq_one, ← pow_mul] at fix
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) fix
    congr 1
    ring
  have tw : ∀ x k : ℕ, (ζ ^ (x + (N - 1))) ^ k = ζ ^ (k * x) * ζ ^ (k * (N - 1)) := fun x k => by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have tot : ∑ j ∈ Finset.range n, ((if N ∣ b.val * u ^ j + (N - 1) then N else 0 : ℕ) : Qb) =
      ∑ j ∈ Finset.range n, ((if N ∣ u ^ j + (N - 1) then N else 0 : ℕ) : Qb) := by
    simp only [← sum_range_primitiveRoot_pow_eq_ite hζ]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [tw]
    rw [← Finset.sum_mul, ← Finset.sum_mul, key k]
  have tot' : ∑ j ∈ Finset.range n, (if N ∣ b.val * u ^ j + (N - 1) then N else 0 : ℕ) =
      ∑ j ∈ Finset.range n, (if N ∣ u ^ j + (N - 1) then N else 0 : ℕ) := by
    exact_mod_cast tot
  have pos : 0 < ∑ j ∈ Finset.range n, (if N ∣ u ^ j + (N - 1) then N else 0 : ℕ) := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.2 n0, ?_⟩
    have : N ∣ u ^ 0 + (N - 1) := by
      rw [pow_zero, show 1 + (N - 1) = N by omega]
    rw [if_pos this]
    exact N0
  rw [← tot'] at pos
  obtain ⟨j, hj, hd⟩ : ∃ j < n, N ∣ b.val * u ^ j + (N - 1) := by
    by_contra hno
    push Not at hno
    rw [Finset.sum_eq_zero fun j hj => if_neg (hno j (Finset.mem_range.1 hj))] at pos
    exact lt_irrefl _ pos
  have e1 : b * (u : ZMod N) ^ j = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_add, Nat.cast_sub N0] at this
    push_cast at this
    rw [ZMod.natCast_zmod_val] at this
    simp only [ZMod.natCast_self, zero_sub] at this
    exact (add_neg_eq_zero.1 this)
  refine ⟨(n - j) % n, Nat.mod_lt _ n0, ?_⟩
  rw [← hp.ord, pow_mod_orderOf, hp.ord]
  have e2 : (u : ZMod N) ^ j * (u : ZMod N) ^ (n - j) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hj.le, un]
  calc b = b * ((u : ZMod N) ^ j * (u : ZMod N) ^ (n - j)) := by rw [e2, mul_one]
    _ = (u : ZMod N) ^ (n - j) := by rw [← mul_assoc, e1, one_mul]

end DworkFamily.Q.SquarefreeCyclotomicAction

namespace DworkFamily.Q
open PolarisedDeformation DworkFamily

theorem omNegS : DworkFamily.Q.ConjActsByNegSquarefree := by
  intro L N n u fL hp _ hK s hs hs'
  have N0 : 0 < N := by have := hp.three; omega
  obtain ⟨c, hc⟩ := hu.conj_ex
  have sc : s * c ∈ Gal L := fL.1.two s hs c (hu.conj_mem hc) hs' (fL.1.cx c hc)
  obtain ⟨b, hb⟩ := SquarefreeCyclotomicAction.exists_actsOnRootsOfUnityByPow N0 (s * c)
  refine ⟨b, SquarefreeCyclotomicAction.memPowersMod_of_mem_gal hp (Gal_anti hK sc) hb, fun z hz => ?_⟩
  have : NeZero N := ⟨N0.ne'⟩
  have e1 : s z⁻¹ = z ^ b.val := by
    rw [← hb z hz, AlgEquiv.mul_apply, DworkFamily.SolubleExtensionTower.conj_root hc N0 hz]
  have z0 : z ≠ 0 := fun e => by
    rw [e, zero_pow N0.ne'] at hz
    exact zero_ne_one hz
  have e2 : z ^ (b.val + (-b).val) = 1 := by
    have : N ∣ b.val + (-b).val := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; simp)
    obtain ⟨m, hm⟩ := this
    rw [hm, pow_mul, hz, one_pow]
  rw [map_inv₀] at e1
  rw [pow_add] at e2
  rw [← e1] at e2
  have sz : s z ≠ 0 := (_root_.map_ne_zero _).2 z0
  field_simp at e2
  exact e2.symm

end DworkFamily.Q

end
end
section

open Finset

noncomputable section
namespace DworkFamily.Q.GaussPeriodStabiliser

variable {L : Type*} [Field L] [CharZero L]

set_option linter.unusedSectionVars false

def v (z : L) (N : ℕ) (b : (ZMod N)ˣ) : L := z ^ (b : ZMod N).val

lemma pow_cast_val {z : L} {N : ℕ} (hz : z ^ N = 1) (a : ℕ) : z ^ (a : ZMod N).val = z ^ a := by
  rw [ZMod.val_natCast]
  exact (pow_eq_pow_mod a hz).symm

lemma pow_mem_span {z : L} {N : ℕ} (N0 : 0 < N) (sq : Squarefree N) (hz : IsPrimitiveRoot z N) (g : ℕ) :
    ∀ a : ℕ, Nat.gcd a N = g → z ^ a ∈ Submodule.span ℚ (Set.range (v z N)) := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro a ha
  by_cases h1 : g = 1
  · subst h1
    refine Submodule.subset_span ⟨ZMod.unitOfCoprime a ha, ?_⟩
    simp only [v, ZMod.coe_unitOfCoprime]
    exact pow_cast_val hz.pow_eq_one a
  · obtain ⟨p, pp, pg⟩ := Nat.exists_prime_and_dvd h1
    have pN : p ∣ N := pg.trans (ha ▸ Nat.gcd_dvd_right a N)
    have pa : p ∣ a := pg.trans (ha ▸ Nat.gcd_dvd_left a N)
    obtain ⟨m, rfl⟩ := pN
    have m0 : 0 < m := Nat.pos_of_mul_pos_left N0 |> fun h => by
      rcases Nat.eq_zero_or_pos m with h' | h'
      · simp [h'] at N0
      · exact h'
    have cpm : Nat.Coprime p m := (Nat.squarefree_mul_iff.1 sq).1
    have y : IsPrimitiveRoot (z ^ m) p := hz.pow N0 (mul_comm _ _)
    have hs : ∑ i ∈ range p, (z ^ m) ^ i = 0 := y.geom_sum_eq_zero pp.one_lt
    have e1 : z ^ a = - ∑ i ∈ range (p - 1), z ^ (a + m * (i + 1)) := by
      have h2 : z ^ a * ∑ i ∈ range p, (z ^ m) ^ i = 0 := by rw [hs, mul_zero]
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel pp.one_lt.le).symm⟩
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum] at h2
      simp only [Nat.add_sub_cancel]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [pow_add, pow_mul] using h2
    rw [e1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
    have il : i + 1 < p := by
      have := Finset.mem_range.1 hi
      have := pp.one_lt
      omega
    have nd : ¬ p ∣ a + m * (i + 1) := fun h => by
      have h3 : p ∣ m * (i + 1) := (Nat.dvd_add_right pa).1 h
      rcases (Nat.Prime.dvd_mul pp).1 h3 with h4 | h4
      · exact (Nat.Prime.coprime_iff_not_dvd pp).1 cpm h4
      · exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)
    have g1 : Nat.gcd (a + m * (i + 1)) (p * m) = Nat.gcd a m := by
      rw [Nat.Coprime.gcd_mul _ cpm, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd pp).2 nd), one_mul]
      simp
    have g2 : g = p * Nat.gcd a m := by
      rw [← ha, Nat.Coprime.gcd_mul _ cpm, Nat.gcd_eq_right pa]
    have g3 : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_right _ m0
    refine ih _ ?_ _ g1 
    rw [g2]
    exact lt_mul_of_one_lt_left g3 pp.one_lt

lemma linInd {z : L} {N : ℕ} [NeZero N] (sq : Squarefree N) (hz : IsPrimitiveRoot z N) :
    LinearIndependent ℚ (v z N) := by
  have N0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have mp : (minpoly ℚ z).natDegree = N.totient := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hz N0, Polynomial.natDegree_cyclotomic]
  have fin : FiniteDimensional ℚ (Submodule.span ℚ (Set.range (v z N))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  rw [linearIndependent_iff_card_eq_finrank_span, ZMod.card_units_eq_totient]
  refine le_antisymm ?_ (by
    have := finrank_range_le_card (R := ℚ) (v z N)
    rwa [ZMod.card_units_eq_totient] at this)
  have li : LinearIndependent ℚ fun i : Fin (minpoly ℚ z).natDegree => z ^ (i : ℕ) :=
    linearIndependent_pow z
  have h1 := finrank_span_eq_card li
  rw [Fintype.card_fin, mp] at h1
  rw [← h1]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact pow_mem_span N0 sq hz _ _ rfl

lemma sub_of_sum {z : L} {N : ℕ} [NeZero N] (sq : Squarefree N) (hz : IsPrimitiveRoot z N)
    {A B : Finset (ZMod N)ˣ} (h : ∑ b ∈ A, v z N b = ∑ b ∈ B, v z N b) : ∀ x ∈ B, x ∈ A := by
  classical
  intro x xB
  by_contra hn
  let g : (ZMod N)ˣ → ℚ := fun b => (if b ∈ A then (1 : ℚ) else 0) - (if b ∈ B then 1 else 0)
  have g0 : g x = 0 := by
    have li := linInd sq hz
    rw [Fintype.linearIndependent_iff] at li
    refine li g ?_ x
    simp only [g, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter, h, sub_self]
  have g1 : g x = -1 := by
    show (if x ∈ A then (1 : ℚ) else 0) - (if x ∈ B then 1 else 0) = -1
    rw [if_neg hn, if_pos xB]
    norm_num
  rw [g0] at g1
  norm_num at g1

lemma mem_of_fix {N n u q : ℕ} [NeZero N] (sq : Squarefree N) (ord : orderOf (u : ZMod N) = n) (n0 : 0 < n)
    {z : L} (hz : IsPrimitiveRoot z N) (cop : q.Coprime N)
    (h : ∑ j ∈ range n, (z ^ q) ^ (u ^ j) = ∑ j ∈ range n, z ^ (u ^ j)) :
    ∃ j < n, (q : ZMod N) = (u : ZMod N) ^ j := by
  have uu : IsUnit (u : ZMod N) :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, ord ▸ pow_orderOf_eq_one _⟩).isUnit
  obtain ⟨U, hU⟩ := uu
  let Q : (ZMod N)ˣ := ZMod.unitOfCoprime q cop
  have oU : orderOf U = n := by rw [← orderOf_units, hU, ord]
  have inj : Set.InjOn (fun j : ℕ => U ^ j) (range n : Set ℕ) := fun a ha b hb e => by
    refine pow_injOn_Iio_orderOf (x := U) ?_ ?_ e
    · simpa [oU] using ha
    · simpa [oU] using hb
  have inj2 : Set.InjOn (fun j : ℕ => Q * U ^ j) (range n : Set ℕ) := fun a ha b hb e =>
    inj ha hb (mul_left_cancel e)
  have vU : ∀ j : ℕ, v z N (U ^ j) = z ^ (u ^ j) := fun j => by
    simp only [v, Units.val_pow_eq_pow_val, hU]
    rw [← Nat.cast_pow]
    exact pow_cast_val hz.pow_eq_one _
  have vQ : ∀ j : ℕ, v z N (Q * U ^ j) = (z ^ q) ^ (u ^ j) := fun j => by
    simp only [v, Units.val_mul, Units.val_pow_eq_pow_val, hU, Q, ZMod.coe_unitOfCoprime]
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← pow_mul]
    exact pow_cast_val hz.pow_eq_one _
  have QA : Q ∈ (range n).image fun j : ℕ => U ^ j := by
    refine sub_of_sum (B := (range n).image fun j : ℕ => Q * U ^ j) sq hz ?_ Q
      (Finset.mem_image.2 ⟨0, Finset.mem_range.2 n0, by simp⟩)
    rw [Finset.sum_image inj, Finset.sum_image inj2, Finset.sum_congr rfl fun j _ => vU j,
      Finset.sum_congr rfl fun j _ => vQ j, h]
  obtain ⟨j, hj, e⟩ := Finset.mem_image.1 QA
  refine ⟨j, Finset.mem_range.1 hj, ?_⟩
  have := congrArg (fun w : (ZMod N)ˣ => (w : ZMod N)) e
  simpa [Q, ZMod.coe_unitOfCoprime, hU] using this.symm

end DworkFamily.Q.GaussPeriodStabiliser
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily

theorem normMemPowersSquarefree_holds : NormMemPowersSquarefree := by
  intro K N n u P fd par sq hK hP hNP
  have N0 : 0 < N := by have := par.three; omega
  have : NeZero N := ⟨N0.ne'⟩
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  obtain ⟨z, hz⟩ : ∃ z : Qb, IsPrimitiveRoot z N := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have fz : φ z = z ^ GaloisComparison.qq K P := InitialDataFieldChoice.frob_root hφ hNP hz.pow_eq_one
  have cop : (GaloisComparison.qq K P).Coprime N := by
    have h1 : IsPrimitiveRoot (φ z) N := hz.map_of_injective φ.injective
    rw [fz] at h1
    exact (hz.pow_iff_coprime N0 _).1 h1
  have mem : (∑ j ∈ Finset.range n, z ^ (u ^ j)) ∈ K0 N n u :=
    IntermediateField.subset_adjoin _ _ ⟨z, hz.pow_eq_one, rfl⟩
  have fix : φ (∑ j ∈ Finset.range n, z ^ (u ^ j)) = ∑ j ∈ Finset.range n, z ^ (u ^ j) :=
    (Gal_anti hK hφ.1) ⟨_, mem⟩
  rw [map_sum] at fix
  simp only [map_pow, fz] at fix
  exact GaussPeriodStabiliser.mem_of_fix sq par.ord par.np.pos hz cop fix

end DworkFamily.Q
end
end
section

namespace DworkFamily.Q

open DworkFamily.F AutomorphicTensorProduct.TensorProductFromCohomology in
theorem fontaineMazur_incongruent_case (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.Q.FontaineMazurIncongruentCase :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have dT : DescTC := descTC (AutomorphyLifting.tower_descent s)
  have dC : GaloisAutomorphicDescent := galoisAutomorphicDescent_holds dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : BiquadraticCMDescent := biquadraticCMDescent_of_inputs O.op4.op1.dn (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWc := automorphy_prime_switch_of_lifting (AutomorphyLifting.automorphy_lifting_odd_rank s) (AutomorphyLifting.automorphy_lifting_split s) (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialDataIncongruent := step0c1 DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_incongruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaine_mazur_reduction_assembly DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn s0

end DworkFamily.Q

end
