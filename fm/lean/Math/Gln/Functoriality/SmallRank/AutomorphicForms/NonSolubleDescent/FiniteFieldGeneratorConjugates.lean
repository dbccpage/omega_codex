import Mathlib
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionResidueField
import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.Main
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.LocalDivisionAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GaloisDescentStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
section
open Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
namespace NonSolubleDescent.FiniteFieldGeneratorConjugates
variable {F κ : Type} [Field F] [Fintype F] [Field κ] [Fintype κ] [Algebra F κ]

theorem pow_conj (P : F[X]) (x : κ) (h : aeval x P = 0) (i : ℕ) :
    aeval (x ^ (Fintype.card F) ^ i) P = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have := congrArg (FiniteField.frobeniusAlgHom F κ) ih
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at this
    rw [pow_succ, pow_mul]
    simpa [FiniteField.coe_frobeniusAlgHom] using this

theorem frob_iter (i : ℕ) (x : κ) : ((FiniteField.frobeniusAlgHom F κ) ^ i) x = x ^ (Fintype.card F) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, FiniteField.coe_frobeniusAlgHom]
    simp only [pow_succ, pow_mul]

theorem deg_le {n : ℕ} (hn : 0 < n) {z : κ} (hz : z ^ (Fintype.card F) ^ n = z) :
    (minpoly F z).natDegree ≤ n := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  set Q := Fintype.card F ^ n with hQ
  have hQ1 : 1 < Q := Nat.one_lt_pow hn.ne' hq
  have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hle : ∀ x ∈ Algebra.adjoin F {z}, x ^ Q = x := fun x hx => by
    have h1 : Algebra.adjoin F {z} ≤ AlgHom.equalizer ((FiniteField.frobeniusAlgHom F κ) ^ n) (AlgHom.id F κ) :=
      Algebra.adjoin_le (by
        intro y hy
        rw [Set.mem_singleton_iff.1 hy]
        change _ = _
        rw [frob_iter]; exact hz)
    have h2 := h1 hx
    change _ = _ at h2
    rwa [frob_iter] at h2
  let A := IntermediateField.adjoin F {z}
  have : Fintype A := Fintype.ofFinite _
  have hA : ∀ x : A, (x : κ) ^ Q = x := fun x => hle x (by
    have h5 : (x : κ) ∈ A.toSubalgebra := x.2
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at h5)
  have hc : Fintype.card A = Fintype.card F ^ (minpoly F z).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint]
    exact Module.card_eq_pow_finrank
  have hcard : Fintype.card A ≤ Q := by
    have hp : (X ^ Q - X : κ[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero κ hQ1
    have hd : (X ^ Q - X : κ[X]).natDegree = Q := FiniteField.X_pow_card_sub_X_natDegree_eq κ hQ1
    have := Polynomial.card_roots' (X ^ Q - X : κ[X])
    rw [hd] at this
    refine le_trans ?_ this
    have h3 : (Finset.univ.image fun x : A => (x : κ)) ⊆ (X ^ Q - X : κ[X]).roots.toFinset := fun y hy => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      rw [Multiset.mem_toFinset, mem_roots hp]
      simp [IsRoot, hA x]
    calc Fintype.card A = (Finset.univ.image fun x : A => (x : κ)).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective]; rfl
      _ ≤ _ := Finset.card_le_card h3
      _ ≤ _ := Multiset.toFinset_card_le _
  rw [hc] at hcard
  exact (Nat.pow_le_pow_iff_right hq).1 hcard

theorem conj_roots {n : ℕ} (hn : 0 < n) {z : κ} (hz : IsPrimitiveRoot z ((Fintype.card F) ^ n - 1)) :
    (minpoly F z).natDegree = n ∧ ∀ x : κ, aeval x (minpoly F z) = 0 → ∃ i < n, x = z ^ (Fintype.card F) ^ i := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F with hqd
  have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hQ1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have hfix : z ^ q ^ n = z := by
    have : q ^ n = (q ^ n - 1) + 1 := by omega
    rw [this, pow_succ, hz.pow_eq_one, one_mul]
  have hle := deg_le hn hfix
  set P := minpoly F z with hP
  have hP0 : P ≠ 0 := minpoly.ne_zero hint
  let PK : κ[X] := P.map (algebraMap F κ)
  have hPK0 : PK ≠ 0 := (Polynomial.map_ne_zero hP0)
  have hroot : ∀ i, z ^ q ^ i ∈ PK.roots.toFinset := fun i => by
    rw [Multiset.mem_toFinset, mem_roots hPK0, IsRoot, eval_map_algebraMap]
    exact pow_conj P z (minpoly.aeval F z) i
  have hinj : Set.InjOn (fun i : ℕ => z ^ q ^ i) (Finset.range n : Set ℕ) := by
    have key : ∀ a b : ℕ, a < b → b < n → z ^ q ^ a ≠ z ^ q ^ b := fun a b hab hb e => by
      have h2 : q ^ a < q ^ b := Nat.pow_lt_pow_right hq hab
      have h3 : q ^ b < q ^ n - 1 := by
        have h4 : q ^ (b + 1) ≤ q ^ n := Nat.pow_le_pow_right (by omega) hb
        have h5 : q ^ (b + 1) = q ^ b * q := pow_succ _ _
        have h6 : q ^ b * 2 ≤ q ^ b * q := Nat.mul_le_mul_left _ hq
        have h7 : 1 < q ^ b := by
          have : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
          omega
        omega
      exact h2.ne (hz.pow_inj (by omega) h3 e)
    intro a ha b hb e
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e (key a b h hb)
    · exact h
    · exact absurd e.symm (key b a h ha)
  have himg : (Finset.range n).image (fun i : ℕ => z ^ q ^ i) ⊆ PK.roots.toFinset := fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact hroot i
  have hcard1 : ((Finset.range n).image (fun i : ℕ => z ^ q ^ i)).card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard2 : PK.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (natDegree_map_le))
  have hdeg : P.natDegree = n := le_antisymm hle (by
    calc n = _ := hcard1.symm
      _ ≤ _ := Finset.card_le_card himg
      _ ≤ _ := hcard2)
  refine ⟨hdeg, fun x hx => ?_⟩
  have heq : (Finset.range n).image (fun i : ℕ => z ^ q ^ i) = PK.roots.toFinset :=
    Finset.eq_of_subset_of_card_le himg (by rw [hcard1]; omega)
  have hxm : x ∈ PK.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hPK0, IsRoot, eval_map_algebraMap]; exact hx
  rw [← heq] at hxm
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hxm
  exact ⟨i, Finset.mem_range.1 hi, rfl⟩
end NonSolubleDescent.FiniteFieldGeneratorConjugates
end
section
open Polynomial DefiniteUnitaryGroup
open scoped Classical
set_option linter.unusedSectionVars false
namespace NonSolubleDescent.LocalDivisionAlgebraExists
section
variable {k L F κ : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [NormedField L] [IsUltrametricDist L]
  [NormedAlgebra k L] [Field F] [Fintype F] [Field κ] [Fintype κ] [Algebra F κ]

variable (k L) in
def jb : closedUnitBallSubring₉ k →+* closedUnitBallSubring₉ L :=
  ((algebraMap k L).comp (closedUnitBallSubring₉ k).subtype).codRestrict (closedUnitBallSubring₉ L) fun x => by
    show ‖algebraMap k L x‖ ≤ 1
    rw [norm_algebraMap']; exact x.2

theorem coe_jb_eq_algebraMap (x : closedUnitBallSubring₉ k) : (jb k L x : L) = algebraMap k L x := rfl

theorem red_inj (R : Res L κ) {N : ℕ} (hN : (N : κ) ≠ 0) {a b : closedUnitBallSubring₉ L} (ha : a ^ N = 1) (hb : b ^ N = 1)
    (h : R.red a = R.red b) : a = b := by
  have h0 : N ≠ 0 := by rintro rfl; simp at hN
  set y : closedUnitBallSubring₉ L := a * b ^ (N - 1) with hy
  have hbN : b * b ^ (N - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega), hb]
  have hyN : y ^ N = 1 := by rw [hy, mul_pow, ha, one_mul, ← pow_mul, mul_comm, pow_mul, hb, one_pow]
  have hr : R.red y = 1 := by rw [hy, map_mul, map_pow, h, ← map_pow, ← map_mul, hbN, map_one]
  have hy1 : y = 1 := by
    by_contra hne
    have hL : (y : L) ≠ 1 := fun e => hne (Subtype.ext e)
    have hyL : (y : L) ^ N = 1 := by
      have := congrArg (closedUnitBallSubring₉ L).subtype hyN
      simpa using this
    have hg : ∑ j ∈ Finset.range N, (y : L) ^ j = 0 := by
      have := mul_neg_geom_sum (y : L) N
      rw [hyL, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hL.symm)
    have hg' : ∑ j ∈ Finset.range N, y ^ j = 0 := Subtype.ext (by simpa using hg)
    have := congrArg R.red hg'
    rw [map_sum, map_zero] at this
    simp only [map_pow, hr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact hN this
  calc a = a * (b ^ (N - 1) * b) := by rw [mul_comm (b ^ (N - 1)), hbN, mul_one]
    _ = y * b := by rw [hy, mul_assoc]
    _ = b := by rw [hy1, one_mul]

theorem red_prim (R : Res L κ) {N : ℕ} (hN : (N : κ) ≠ 0) {ζ : closedUnitBallSubring₉ L} (hζ : IsPrimitiveRoot (ζ : L) N) :
    IsPrimitiveRoot (R.red ζ) N := by
  have hζN : ζ ^ N = 1 := Subtype.ext (by simpa using hζ.pow_eq_one)
  refine ⟨by rw [← map_pow, hζN, map_one], fun l hl => ?_⟩
  have h1 : ζ ^ l = 1 := red_inj R hN (by rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]) (one_pow _)
    (by rw [map_pow, hl, map_one])
  exact hζ.dvd_of_pow_eq_one l (by simpa using congrArg (closedUnitBallSubring₉ L).subtype h1)

theorem ortho (r : Res k F) (R : Res L κ) (hsq : ∀ x, R.red (jb k L x) = algebraMap F κ (r.red x)) {n : ℕ}
    {z : closedUnitBallSubring₉ L} (hli : LinearIndependent F fun i : Fin n => R.red z ^ (i : ℕ)) (a : Fin n → closedUnitBallSubring₉ k) (i0 : Fin n)
    (hi0 : ‖(a i0 : k)‖ = 1) : ‖∑ i, algebraMap k L (a i) * (z : L) ^ (i : ℕ)‖ = 1 := by
  set s : closedUnitBallSubring₉ L := ∑ i, jb k L (a i) * z ^ (i : ℕ) with hs
  have hc : (s : L) = ∑ i, algebraMap k L (a i) * (z : L) ^ (i : ℕ) := by
    have := congrArg (closedUnitBallSubring₉ L).subtype hs
    simpa [coe_jb_eq_algebraMap] using this
  rw [← hc]
  refine R.ne.1 fun h0 => ?_
  have h1 : ∑ i, r.red (a i) • R.red z ^ (i : ℕ) = 0 := by
    rw [← h0, hs, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hsq, map_pow, Algebra.smul_def]
  have := Fintype.linearIndependent_iff.1 hli _ h1 i0
  exact r.ne.2 hi0 this
end
end NonSolubleDescent.LocalDivisionAlgebraExists
end
section
open Polynomial DefiniteUnitaryGroup
open scoped Classical
set_option linter.unusedSectionVars false
namespace NonSolubleDescent.LocalDivisionAlgebraExists
section
variable {k L F κ : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [NormedField L] [IsUltrametricDist L]
  [NormedAlgebra k L] [Field F] [Fintype F] [Field κ] [Fintype κ] [Algebra F κ]

theorem cast_ne {n : ℕ} (hn : 0 < n) : (((Fintype.card F ^ n - 1 : ℕ)) : κ) ≠ 0 := by
  have hq : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow _ _ Fintype.card_pos
  have h1 : (((Fintype.card F ^ n - 1 : ℕ)) : F) + 1 = 0 := by
    have : ((Fintype.card F ^ n - 1 + 1 : ℕ) : F) = 0 := by
      rw [Nat.sub_add_cancel hq]; push_cast; simp [hn.ne']
    exact_mod_cast this
  have h2 : (((Fintype.card F ^ n - 1 : ℕ)) : F) ≠ 0 := fun h => by simp [h] at h1
  have := (map_ne_zero (algebraMap F κ)).2 h2
  rwa [map_natCast] at this

theorem red_eval (r : Res k F) (R : Res L κ) (hsq : ∀ x, R.red (jb k L x) = algebraMap F κ (r.red x))
    (G : (closedUnitBallSubring₉ k)[X]) (y : closedUnitBallSubring₉ L) : R.red (G.eval₂ (jb k L) y) = aeval (R.red y) (G.map r.red) := by
  have : R.red.comp (jb k L) = (algebraMap F κ).comp r.red := RingHom.ext hsq
  rw [hom_eval₂, this, aeval_def, eval₂_map]

theorem eval_conj (τ : L ≃ₐ[k] L) (G : (closedUnitBallSubring₉ k)[X]) (y t : closedUnitBallSubring₉ L) (ht : (t : L) = τ y) :
    ((G.eval₂ (jb k L) t : closedUnitBallSubring₉ L) : L) = τ (G.eval₂ (jb k L) y : closedUnitBallSubring₉ L) := by
  have h1 : ∀ w : closedUnitBallSubring₉ L, ((G.eval₂ (jb k L) w : closedUnitBallSubring₉ L) : L) =
      G.eval₂ ((algebraMap k L).comp (closedUnitBallSubring₉ k).subtype) (w : L) := fun w => by
    have := hom_eval₂ G (jb k L) (closedUnitBallSubring₉ L).subtype w
    exact this
  rw [h1, h1, ht]
  have h2 := hom_eval₂ G ((algebraMap k L).comp (closedUnitBallSubring₉ k).subtype) (τ : L →+* L) (y : L)
  have h3 : (τ : L →+* L).comp ((algebraMap k L).comp (closedUnitBallSubring₉ k).subtype) = (algebraMap k L).comp (closedUnitBallSubring₉ k).subtype :=
    RingHom.ext fun x => by simp
  rw [h3] at h2
  exact h2.symm

theorem cyc (r : Res k F) (R : Res L κ) (hsq : ∀ x, R.red (jb k L x) = algebraMap F κ (r.red x))
    [FiniteDimensional k L] [IsGalois k L] {n : ℕ} (hn : 0 < n) {ζ : closedUnitBallSubring₉ L}
    (hζ : IsPrimitiveRoot (ζ : L) (Fintype.card F ^ n - 1))
    (hnorm : ∀ (τ : L ≃ₐ[k] L) x, ‖τ x‖ = ‖x‖) (hgen : ∀ τ τ' : L ≃ₐ[k] L, τ ζ = τ' ζ → τ = τ')
    {π : k} (h0π : π ≠ 0) (hπ : ∀ z : k, z ≠ 0 → ∃ m : ℤ, ‖z‖ = ‖π‖ ^ m) :
    Module.finrank k L = n ∧ (∃ σ : L ≃ₐ[k] L, ∀ τ, τ ∈ Subgroup.zpowers σ) ∧
      ∀ l : L, l ≠ 0 → ∃ m : ℤ, ‖l‖ = ‖π‖ ^ m := by
  set q := Fintype.card F with hqd
  set N := q ^ n - 1 with hNd
  have hq1 : 1 < q := Fintype.one_lt_card
  have hN : (N : κ) ≠ 0 := cast_ne hn
  have hz := red_prim R hN hζ
  obtain ⟨hdeg, hroots⟩ := FiniteFieldGeneratorConjugates.conj_roots (F := F) hn hz
  have hli : LinearIndependent F fun i : Fin n => R.red ζ ^ (i : ℕ) := hdeg ▸ linearIndependent_pow (R.red ζ)
  have hζN : ζ ^ N = 1 := Subtype.ext (by simpa using hζ.pow_eq_one)
  have key : ∀ g : Fin n → k, g ≠ 0 → ∃ m : ℤ, ‖∑ i, g i • (ζ : L) ^ (i : ℕ)‖ = ‖π‖ ^ m := fun g hg => by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖g i‖) Finset.univ_nonempty
    have hg0 : g i0 ≠ 0 := fun h => hg (funext fun i => by
      have := hmax i (Finset.mem_univ _)
      rw [h, norm_zero] at this
      simpa using this)
    have hgn : 0 < ‖g i0‖ := norm_pos_iff.2 hg0
    obtain ⟨m, hm⟩ := hπ _ hg0
    refine ⟨m, ?_⟩
    let a : Fin n → closedUnitBallSubring₉ k := fun i => ⟨(g i0)⁻¹ * g i, by
      show ‖(g i0)⁻¹ * g i‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ hgn, mul_one]
      exact hmax i (Finset.mem_univ _)⟩
    have h1 := ortho r R hsq hli a i0 (by simp [a, hg0])
    have h2 : ∑ i, g i • (ζ : L) ^ (i : ℕ) =
        algebraMap k L (g i0) * ∑ i, algebraMap k L (a i) * (ζ : L) ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
      simp [a, hg0]
    rw [h2, norm_mul, h1, mul_one, norm_algebraMap', hm]
  have hπ0 : ‖π‖ ≠ 0 := norm_ne_zero_iff.2 h0π
  have hLI : LinearIndependent k fun i : Fin n => (ζ : L) ^ (i : ℕ) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    by_contra hi
    obtain ⟨m, hm⟩ := key g fun h => hi (by rw [h]; rfl)
    rw [hg, norm_zero] at hm
    exact zpow_ne_zero m hπ0 hm.symm
  have hle : n ≤ Module.finrank k L := by simpa using hLI.fintype_card_le_finrank
  have hA : ∀ τ : L ≃ₐ[k] L, ∃ i : Fin n, τ ζ = (ζ : L) ^ q ^ (i : ℕ) := fun τ => by
    obtain ⟨G, hG⟩ := Polynomial.map_surjective r.red r.surj (minpoly F (R.red ζ))
    let t : closedUnitBallSubring₉ L := ⟨τ ζ, by show ‖τ ζ‖ ≤ 1; rw [hnorm]; exact ζ.2⟩
    have e1 := red_eval r R hsq G ζ
    have e2 := red_eval r R hsq G t
    rw [hG, minpoly.aeval, R.ker] at e1
    have e3 : R.red (G.eval₂ (jb k L) t) = 0 := by
      rw [R.ker, eval_conj τ G ζ t rfl, hnorm]; exact e1
    rw [e3, hG] at e2
    obtain ⟨i, hi, hx⟩ := hroots _ e2.symm
    refine ⟨⟨i, hi⟩, ?_⟩
    have htN : t ^ N = 1 := Subtype.ext (by
      have : (τ ζ : L) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      simpa [t] using this)
    have := red_inj R hN (a := t) (b := ζ ^ q ^ i) htN
      (by rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]) (by rw [hx, map_pow])
    simpa [t] using congrArg (closedUnitBallSubring₉ L).subtype this
  choose f hf using hA
  have hfi : Function.Injective f := fun τ τ' h => hgen τ τ' (by rw [hf, hf, h])
  have hc : Nat.card (L ≃ₐ[k] L) = Module.finrank k L := IsGalois.card_aut_eq_finrank k L
  have hcn : Nat.card (L ≃ₐ[k] L) ≤ n := by simpa using Nat.card_le_card_of_injective f hfi
  have hfr : Module.finrank k L = n := by omega
  have hbij : Function.Bijective f := hfi.bijective_of_nat_card_le (by rw [Nat.card_fin]; omega)
  refine ⟨hfr, ?_, fun l hl => ?_⟩
  · have hi1 : ∃ i : Fin n, (ζ : L) ^ q = (ζ : L) ^ q ^ (i : ℕ) := by
      rcases Nat.lt_or_ge 1 n with h | h
      · exact ⟨⟨1, h⟩, by simp⟩
      · obtain rfl : n = 1 := by omega
        refine ⟨⟨0, hn⟩, ?_⟩
        have : q = N + 1 := by simp only [hNd, pow_one]; omega
        simp only [pow_zero, pow_one]
        conv_lhs => rw [this, pow_succ, hζ.pow_eq_one, one_mul]
    obtain ⟨i1, hi1⟩ := hi1
    obtain ⟨σ, hσ⟩ := hbij.2 i1
    have hσζ : σ ζ = (ζ : L) ^ q := by rw [hf, hσ, hi1]
    have hpow : ∀ i : ℕ, (σ ^ i) ζ = (ζ : L) ^ q ^ i := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hσζ, ← pow_mul, ← pow_succ']
    refine ⟨σ, fun τ => ?_⟩
    have : τ = σ ^ (f τ : ℕ) := hgen _ _ (by rw [hf, hpow])
    rw [this]
    exact Subgroup.npow_mem_zpowers σ _
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    let b := basisOfLinearIndependentOfCardEqFinrank hLI (by simpa using hfr.symm)
    have hb : ∑ i, b.repr l i • (ζ : L) ^ (i : ℕ) = l := by
      have := b.sum_repr l
      simpa [b] using this
    obtain ⟨m, hm⟩ := key (b.repr l) (fun h => hl (by
      have := (b.repr.map_eq_zero_iff (x := l)).1 (by ext i; simp [h])
      exact this))
    exact ⟨m, by rw [← hm, hb]⟩
end
end NonSolubleDescent.LocalDivisionAlgebraExists
end
section
open Polynomial IsDedekindDomain NumberField DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction AutomorphyLiftingStatement
open scoped Classical NumberField Valued
set_option linter.unusedSectionVars false
namespace NonSolubleDescent.LocalDivisionAlgebraExists

theorem exists_unr {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] [CharZero k]
    {F : Type} [Field F] [Fintype F] (r : Res k F) {π : k} (h0π : π ≠ 0)
    (hπ : ∀ z : k, z ≠ 0 → ∃ m : ℤ, ‖z‖ = ‖π‖ ^ m) {n : ℕ} (hn : 0 < n) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L) (_ : IsGalois k L)
      (σ : L ≃ₐ[k] L), Module.finrank k L = n ∧ (∀ τ, τ ∈ Subgroup.zpowers σ) ∧
      ∀ l : L, l ≠ 0 → ∃ m : ℤ, spectralNorm k L l = ‖π‖ ^ m := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hqn : 1 < Fintype.card F ^ n := Nat.one_lt_pow hn.ne' hq1
  have hN : NeZero (Fintype.card F ^ n - 1) := ⟨by omega⟩
  let N := Fintype.card F ^ n - 1
  let L := CyclotomicField N k
  have hfd : FiniteDimensional k L := IsCyclotomicExtension.finiteDimensional {N} k L
  have hgal : IsGalois k L := IsCyclotomicExtension.isGalois {N} k L
  let nf : NormedField L := spectralNorm.normedField k L
  let na : NormedAlgebra k L := spectralNorm.normedAlgebra k L
  have hum : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (fun x y => isNonarchimedean_spectralNorm x y)
  have hpr : ProperSpace L := FiniteDimensional.proper k L
  obtain ⟨κ, _, _, ⟨R⟩⟩ := exists_res L
  have hker : RingHom.ker r.red ≤ RingHom.ker (R.red.comp (jb k L)) := fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    rw [RingHom.comp_apply, R.ker, coe_jb_eq_algebraMap, norm_algebraMap']
    exact (r.ker x).1 hx
  let φ : F →+* κ := r.red.liftOfSurjective r.surj ⟨R.red.comp (jb k L), hker⟩
  let _ : Algebra F κ := φ.toAlgebra
  have hsq : ∀ x, R.red (jb k L x) = algebraMap F κ (r.red x) := fun x =>
    (RingHom.liftOfRightInverse_comp_apply r.red _ _ ⟨R.red.comp (jb k L), hker⟩ x).symm
  have hζ := IsCyclotomicExtension.zeta_spec N k L
  set z := IsCyclotomicExtension.zeta N k L with hzd
  have hz1 : ‖z‖ ≤ 1 := by
    have e : ‖z‖ ^ N = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.out).1 e).le
  have hnorm : ∀ (τ : L ≃ₐ[k] L) x, ‖τ x‖ = ‖x‖ := fun τ x => (spectralNorm_eq_of_equiv τ x).symm
  have hgen : ∀ τ τ' : L ≃ₐ[k] L, τ z = τ' z → τ = τ' := fun τ τ' h => by
    have ht : Algebra.adjoin k {z} = ⊤ := IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    have : (τ : L →ₐ[k] L) = (τ' : L →ₐ[k] L) := AlgHom.ext_of_adjoin_eq_top ht
      (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact h)
    exact AlgEquiv.coe_toAlgHom_injective this
  obtain ⟨hfr, ⟨σ, hσ⟩, hval⟩ := cyc (ζ := ⟨z, hz1⟩) r R hsq hn hζ hnorm hgen h0π hπ
  exact ⟨L, inferInstance, inferInstance, hfd, hgal, σ, hfr, hσ, hval⟩

theorem exists_local_central_divisionAlgebra {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] [CharZero k]
    {F : Type} [Field F] [Fintype F] (r : Res k F) (π : k) (h0π : π ≠ 0) (h1 : ‖π‖ < 1)
    (hπ : ∀ z : k, z ≠ 0 → ∃ m : ℤ, ‖z‖ = ‖π‖ ^ m) {c : ℕ} (h0 : 0 < c) :
    ∃ (D : Type) (_ : Ring D) (_ : Algebra k D) (_ : FiniteDimensional k D) (_ : TopologicalSpace D)
      (_ : IsModuleTopology k D), (∀ y : D, y ≠ 0 → IsUnit y) ∧ Algebra.IsCentral k D ∧
      Module.finrank k D = c ^ 2 := by
  obtain ⟨L, _, _, _, _, σ, hn, hσ, hdiscL⟩ := exists_unr r h0π hπ h0
  obtain ⟨B, iR, _, _, ι, y, hP⟩ := BaseChangeAndInduction.LocalFieldAuxiliary.exists_pres hn hσ π
  let nL : L → ℝ := spectralNorm k L
  have nn : ∀ l, 0 ≤ nL l := fun l => spectralNorm_nonneg l
  have nmul : ∀ x y, nL (x * y) = nL x * nL y := fun x y => by
    simpa [spectralMulAlgNorm_def] using map_mul (spectralMulAlgNorm k L) x y
  have nadd : ∀ x y, nL (x + y) ≤ max (nL x) (nL y) := fun x y => isNonarchimedean_spectralNorm x y
  have nK : ∀ t, nL (algebraMap k L t) = ‖t‖ := fun t => spectralNorm_extends t
  have nσ : ∀ x, nL (σ x) = nL x := fun x => (spectralNorm_eq_of_equiv σ x).symm
  have nalg : ∀ l : L, IsAlgebraic k l := fun l => Algebra.IsAlgebraic.isAlgebraic l
  have n0 : ∀ l, nL l = 0 ↔ l = 0 := fun l => ⟨fun h => by_contra fun hl =>
    (spectralNorm_zero_lt hl (nalg l)).ne' h, fun h => by rw [h]; exact spectralNorm_zero⟩
  have nneg : ∀ l, nL (-l) = nL l := fun l => spectralNorm_neg (nalg l)
  have n1 : nL 1 = 1 := spectralNorm_one
  have hπ0 : 0 < ‖π‖ := norm_pos_iff.2 h0π
  set ρ : ℝ := ‖π‖ ^ ((c : ℝ)⁻¹) with hρ
  have hρc : ρ ^ c = ‖π‖ := Real.rpow_inv_natCast_pow hπ0.le h0.ne'
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hπ0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hπ0.le h1 (by positivity)
  have hdisc' : ∀ l : L, l ≠ 0 → ∃ m : ℤ, nL l = ρ ^ (c * m) := fun l hl => by
    obtain ⟨m, hm⟩ := hdiscL l hl
    exact ⟨m, by rw [show nL l = _ from hm, zpow_mul, zpow_natCast, hρc]⟩
  have hdiv : ∀ x : B, x ≠ 0 → IsUnit x := BaseChangeAndInduction.LocalFieldAuxiliary.pres_div hn hσ h0π hP nL n0 nn nneg n1 nmul nadd nσ ρ hρ0 hρ1
    (by rw [nK, hρc]) hdisc'
  obtain ⟨i, rfl⟩ : ∃ i : DivisionRing B, i.toRing = iR :=
    ⟨DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 (hdiv x), rfl⟩
  have hfd := (hP.dim hn hσ h0π).1
  have hz := hP.central hn hσ h0π
  let τB : TopologicalSpace B := moduleTopology k B
  exact ⟨B, _, _, hfd, τB, ⟨rfl⟩, hdiv, hz, (hP.dim hn hσ h0π).2⟩

end NonSolubleDescent.LocalDivisionAlgebraExists

namespace NonSolubleDescent

theorem exD : ExD := by
  intro F _ _ v n hn
  have := DefiniteUnitaryGroup.res_fin v
  have := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
  have := DefiniteUnitaryGroup.properSpace_adicCompletion₂ v
  obtain ⟨r⟩ := DefiniteUnitaryGroup.nonempty_residueData_adicCompletion v
  obtain ⟨π, hπ⟩ := AutomorphyLiftingStatement.exists_unif v
  have h0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have : CharZero (v.adicCompletion F) := charZero_of_injective_algebraMap (algebraMap F _).injective
  exact LocalDivisionAlgebraExists.exists_local_central_divisionAlgebra r π h0
    ((DefiniteUnitaryGroup.nlt π).2 (by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp)) (DefiniteUnitaryGroup.nzpow hπ) hn

end NonSolubleDescent
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
def FrC : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
  (∀ χ : (AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) →* ℂˣ, Continuous χ → ∀ᶠ v : RamanujanSelberg.Pl K in cofinite,
    ∀ σ σ', IsFrobeniusOverPlace₂ v σ → IsFrobeniusOverPlace₂ v σ' → χ σ = χ σ') ∧
  (∀ (e : ℕ) (θ : (AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) →* GL (Fin e) ℂ), Continuous θ → ∀ᶠ v : RamanujanSelberg.Pl K in cofinite,
    ∀ σ σ', IsFrobeniusOverPlace₂ v σ → IsFrobeniusOverPlace₂ v σ' → (θ σ).val.charpoly.roots = (θ σ').val.charpoly.roots) ∧
  (∀ v : RamanujanSelberg.Pl K, IsFrobeniusOverPlace₂ v (GaloisDescentGLN.frob (AlgebraicClosure L) v)) ∧
  ∀ (f : RamanujanSelberg.Form K) v a a', RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v f.φ a' → a = a'
def ComplementExponentsVanish : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  IsTotallyReal L ∨ IsCMField L → ∀ (Pi : RamanujanSelberg.Form L) (π : RamanujanSelberg.Form F), (∃ S : RamanujanSelberg.RealIsobaricSum L, ∀ᶠ w : RamanujanSelberg.Pl L in cofinite,
    ∃ a b c, RamanujanSelberg.Sat (w.under (𝓞 F)) π.φ a ∧ RamanujanSelberg.Sat w Pi.φ b ∧ S.HasIsobaricSatakeParameters w c ∧
      a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = b + c) → Summand Pi π
def IrreducibleIsoOfCharacterEq : Prop := ∀ (H : Type) [Group H] (e e' : ℕ) (θ : H →* GL (Fin e) ℂ) (θ' : H →* GL (Fin e') ℂ), 0 < e → 0 < e' →
  (∀ W : Submodule ℂ (Fin e → ℂ), (∀ σ, ∀ y ∈ W, (θ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∀ W : Submodule ℂ (Fin e' → ℂ), (∀ σ, ∀ y ∈ W, (θ' σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∀ σ, (θ σ).val.trace = (θ' σ).val.trace) →
  ∃ T : (Fin e → ℂ) ≃ₗ[ℂ] (Fin e' → ℂ), ∀ σ y, T ((θ σ).val *ᵥ y) = (θ' σ).val *ᵥ T y
def ForAllNumberFieldExtensions₂ (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L], Prop) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
    IsTotallyReal L ∨ IsCMField L → P F L
def DescentFirstPart : Prop := ForAllNumberFieldExtensions₂ fun F L _ _ _ _ _ => GaloisDescentGLN.D1 F L
def DescentIntermediateFieldPart : Prop := ForAllNumberFieldExtensions₂ fun F L _ _ _ _ _ =>
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L], GaloisDescentGLN.D2 F L K
def DescentThirdPart : Prop := ForAllNumberFieldExtensions₂ fun F L _ _ _ _ _ => GaloisDescentGLN.D3 F L
end NonSolubleDescent
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem irreducibleIsoOfCharacterEq_holds : IrreducibleIsoOfCharacterEq := by
  intro H _ e e' θ θ' he he' hi hi' ht
  obtain ⟨A, B, h1, h2, h3⟩ := WeilDeligneTheory.bn ℂ H e e' ((Units.coeHom _).comp θ) ((Units.coeHom _).comp θ')
    ⟨he, hi⟩ ⟨he', hi'⟩ ht
  have h3' : ∀ σ, (θ σ).val * A = A * (θ' σ).val := h3
  have key : ∀ σ, B * (θ σ).val = (θ' σ).val * B := fun σ => by
    calc B * (θ σ).val = B * ((θ σ).val * (A * B)) := by rw [h1, Matrix.mul_one]
      _ = B * (A * (θ' σ).val) * B := by rw [← Matrix.mul_assoc (θ σ).val, h3']; simp only [Matrix.mul_assoc]
      _ = (θ' σ).val * B := by rw [← Matrix.mul_assoc B A, h2, Matrix.one_mul]
  refine ⟨LinearEquiv.ofLinearMap (Matrix.toLin' B) (Matrix.toLin' A) ?_ ?_, fun σ y => ?_⟩
  · ext1 y; simp [← Matrix.toLin'_mul, h2]
  · ext1 y; simp [← Matrix.toLin'_mul, h1]
  · show Matrix.toLin' B _ = _ *ᵥ Matrix.toLin' B y
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, key]

theorem frC (hM : SubfieldModelExists) (hF : FormsTransferToModel) (hT : FsT) (hC : FsC) : FrC := by
  intro K L _ _ _ _ _
  obtain ⟨ι⟩ := hM.1 L
  obtain ⟨⟨m⟩, hm⟩ := hM.2 (AlgebraicClosure L) ι K
  obtain ⟨-, hχ, hθ, hFr, hex⟩ := hm m
  refine ⟨fun χ hc => ?_, fun e θ hc => ?_, fun v => ?_, fun f v a a' h h' => ?_⟩
  · obtain ⟨z, -, hz⟩ := hC m.k m.k le_rfl _ ((hχ χ).1.1 hc)
    filter_upwards [m.pl.injective.tendsto_cofinite.eventually hz] with v hv σ σ' hσ hσ'
    obtain ⟨P, hP, e, f⟩ := (hFr v σ).1 hσ
    obtain ⟨P', hP', e', f'⟩ := (hFr v σ').1 hσ'
    have a := hv P hP (m.γ σ) e f
    have b := hv P' hP' (m.γ σ') e' f'
    have := a.trans b.symm
    simpa using this
  · obtain ⟨t, -, -, hz⟩ := hT m.k m.k le_rfl e _ ((hθ e θ).1 hc)
    filter_upwards [m.pl.injective.tendsto_cofinite.eventually hz] with v hv σ σ' hσ hσ'
    obtain ⟨P, hP, e, f⟩ := (hFr v σ).1 hσ
    obtain ⟨P', hP', e', f'⟩ := (hFr v σ').1 hσ'
    have a := hv P hP (m.γ σ) e f
    have b := hv P' hP' (m.γ σ') e' f'
    have := a.trans b.symm
    simpa using this
  · obtain ⟨σ, hσ⟩ := hex v
    exact Classical.epsilon_spec (p := fun σ : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L => ∃ P : Ideal (𝓞 (AlgebraicClosure L)), P.IsPrime ∧
      P.under (𝓞 K) = v.asIdeal ∧ ∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) ⟨σ, hσ⟩
  · obtain ⟨π, -, -, hs, -⟩ := (hF (AlgebraicClosure L) ι K m).1 f
    exact (hs v a h).symm.trans (hs v a' h')

namespace SatakeAbsNorm
theorem val_abs {k : Fld} [NumberField k] (x : ℝ) (v : AutomorphicTensorProduct.Pl k) :
    val (Hecke.abs k (x : ℂ)) v = ((SymplecticTransfer.qv v ^ (-x) : ℝ) : ℂ) := by
  show ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ (x : ℂ) = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, ← Complex.ofReal_cpow (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le),
    Real.inv_rpow (SymplecticTransfer.residueCard_pos₃ v).le, ← Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le]
theorem isobaricSatake_family_eq_sum {k : Fld} [NumberField k] {r : ℕ} (τ : Fin r → CF k) (v : AutomorphicTensorProduct.Pl k) :
    satI ((Finset.univ : Finset (Fin r)).val.map τ) v = ∑ i, satI {τ i} v := by
  simp [satI, Multiset.bind, Finset.sum, Multiset.join]
  rfl
theorem absNorm_eq {A B : Type} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]
    [Module.Free ℤ A] [Module.Free ℤ B] (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (h : ∀ x, x ∈ I ↔ e x ∈ J) : Ideal.absNorm I = Ideal.absNorm J := by
  have hJ : J = I.map (e : A →+* B) := by
    ext y
    change y ∈ J ↔ y ∈ Ideal.map e I
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro hy; exact ⟨e.symm y, (h _).2 (by simpa using hy), by simp⟩
    · rintro ⟨x, hx, rfl⟩; exact (h x).1 hx
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I J e hJ).toEquiv
end SatakeAbsNorm
open SatakeAbsNorm in
theorem complementExponentsVanish_holds (hM : SubfieldModelExists) (hP : SubfieldModelExtension) (hF : FormsTransferToModel) (bc : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (sm : TotallyRealFunctoriality.IsobaricStrongMultiplicityOne) (hl : Fl) (hU : AuA) : ComplementExponentsVanish := by
  intro F L _ _ _ _ _ hL Pi π ⟨S, hS⟩
  obtain ⟨ι⟩ := hM.1 L
  obtain ⟨⟨mF⟩, -⟩ := hM.2 (AlgebraicClosure L) ι F
  obtain ⟨⟨mL⟩, BL⟩ := hM.2 (AlgebraicClosure L) ι L
  obtain ⟨hTR, -⟩ := BL mL
  obtain ⟨h, -, hpl, -⟩ := hP (AlgebraicClosure L) ι F L mF mL
  obtain ⟨hup, hdown, -⟩ := hF _ ι L mL
  obtain ⟨π₀, πU, -, πS, -⟩ := (hF _ ι F mF).1 π
  obtain ⟨P₀, -, -, PS, -⟩ := hup Pi
  choose ρ ρU ρn ρS ρC using fun i => hup (S.f i)
  let τ : Fin S.r → CF mL.k := fun i => cf ((ρ i).f.tw (Hecke.abs mL.k (S.x i))) (ρ i).2
  let A : AutomorphicTensorProduct.Isob mL.k := (Finset.univ : Finset (Fin S.r)).val.map τ
  have hq : ∀ w : RamanujanSelberg.Pl L, SymplecticTransfer.qv (mL.pl w) = RamanujanSelberg.q w := fun w => by
    have := absNorm_eq (RingOfIntegers.mapRingEquiv mL.s) (mL.pl w).asIdeal w.asIdeal (mL.hpl w)
    simp only [SymplecticTransfer.qv, RamanujanSelberg.q, this]
  have ht : ∀ᶠ v : AutomorphicTensorProduct.Pl mL.k in cofinite, ∀ i, satI {τ i} v = (satI {ρ i} v).map (val (Hecke.abs mL.k (S.x i)) v * ·) :=
    eventually_all.2 fun i => by
      have := ((hU mL.k).1 {ρ i}).2.2.2 (Hecke.abs mL.k (S.x i))
      simpa [twI] using this
  have ht' := mL.pl.injective.tendsto_cofinite.eventually ht
  have hA : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, ∀ c, S.HasIsobaricSatakeParameters w c → satI A (mL.pl w) = c := by
    filter_upwards [ht'] with w hw c ⟨b, hb, hc⟩
    rw [isobaricSatake_family_eq_sum, hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i, ρS i w _ (hb i), val_abs, hq]
    exact Multiset.map_congr rfl fun z _ => mul_comm _ _
  have tF := (hl.2.1 mF.k mL.k h).1 (hTR hL)
  obtain ⟨A', uA, hW⟩ := bc mF.k mL.k h tF (hTR hL) {π₀} (by simpa [AutomorphicTensorProduct.Unit] using πU)
  have hW' := mL.pl.injective.tendsto_cofinite.eventually hW
  have hE : A' = {P₀} + A := by
    refine sm mL.k _ _ ?_
    have e : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, satI A' (mL.pl w) = satI ({P₀} + A) (mL.pl w) := by
      filter_upwards [hS, hA, hW'] with w ⟨a, b, c, h1, h2, h3, h4⟩ h5 h6
      have e0 : satI ({P₀} + A) (mL.pl w) = satI {P₀} (mL.pl w) + satI A (mL.pl w) := by simp [satI]
      rw [h6, (hpl w).1, (hpl w).2, πS _ _ h1, h4, e0, PS w b h2, h5 c h3]
    have e' := mL.pl.symm.injective.tendsto_cofinite.eventually e
    simpa using e'
  have hτ : ∀ i, (τ i).f.Unitary := fun i => uA _ (by
    rw [hE]; exact Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ (Finset.mem_univ i))))
  choose f fn fS using fun i => hdown (τ i) (hτ i)
  refine ⟨⟨S.r, f, 0⟩, fun _ => rfl, ?_⟩
  filter_upwards [hS, hA, eventually_all.2 fS] with w ⟨a, b, c, h1, h2, h3, h4⟩ h5 h6
  refine ⟨a, b, c, h1, h2, ⟨fun i => satI {τ i} (mL.pl w), h6, ?_⟩, h4⟩
  rw [← h5 c h3, isobaricSatake_family_eq_sum]
  simp
end NonSolubleDescent
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise nonZeroDivisors
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace BaseChangeCharacterTensor
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem under_surj (v : RamanujanSelberg.Pl F) : ∃ w : RamanujanSelberg.Pl L, w.under (𝓞 F) = v := by
  obtain ⟨p, hp, hne⟩ := v
  obtain ⟨P, hP, rfl⟩ := p.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L) (by simp)
  exact ⟨⟨P, hP, by aesop⟩, rfl⟩

theorem ev_down {q : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, q (w.under (𝓞 F))) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, q v := by
  filter_upwards [((eventually_cofinite.1 h).image fun w : RamanujanSelberg.Pl L => w.under (𝓞 F)).compl_mem_cofinite] with v hv
  obtain ⟨w, rfl⟩ := under_surj (L := L) v
  by_contra c
  exact hv ⟨w, c, rfl⟩

theorem ev_over {q : RamanujanSelberg.Pl L → Prop} (h : ∀ᶠ w in cofinite, q w) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl L, w.under (𝓞 F) = v → q w := by
  filter_upwards [((eventually_cofinite.1 h).image fun w : RamanujanSelberg.Pl L => w.under (𝓞 F)).compl_mem_cofinite] with v hv w hw
  by_contra c
  exact hv ⟨w, c, hw⟩

theorem over_fin (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl L | w.under (𝓞 F) = v}.Finite := by
  refine Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal)
    ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).subset ?_) (fun a _ b _ h => HeightOneSpectrum.ext h)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w.isPrime, ⟨by rw [← hw]; rfl⟩⟩

theorem ev_under {q : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ v in cofinite, q v) :
    ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, q (w.under (𝓞 F)) :=
  (Filter.Tendsto.cofinite_of_finite_preimage_singleton (f := fun w : RamanujanSelberg.Pl L => w.under (𝓞 F))
    fun v => over_fin v).eventually h

theorem card_quot (v : RamanujanSelberg.Pl F) : Nat.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem frob_conj [IsGalois F L] : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ τ₁ τ₂ : L ≃ₐ[F] L, IsFrobeniusOverPlace₂ v τ₁ → IsFrobeniusOverPlace₂ v τ₂ →
    ∃ h : L ≃ₐ[F] L, τ₂ = h * τ₁ * h⁻¹ := by
  let _ : Algebra (FractionRing (𝓞 F)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  have : Algebra.IsSeparable (FractionRing (𝓞 F)) (FractionRing (𝓞 L)) := inferInstance
  have hfin := (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))).compl_mem_cofinite
  filter_upwards [ev_over (F := F) hfin] with v hv τ₁ τ₂ ⟨P₁, i₁, u₁, f₁⟩ ⟨P₂, i₂, u₂, f₂⟩
  have n₂ : P₂ ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← u₂]
    simp [Ideal.under, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))]
  have hw := hv ⟨P₂, i₂, n₂⟩ (HeightOneSpectrum.ext u₂)
  have hu : Algebra.IsUnramifiedAt (𝓞 F) P₂ := not_dvd_differentIdeal_iff.1 hw
  have l₁ : P₁.LiesOver v.asIdeal := ⟨u₁.symm⟩
  have l₂ : P₂.LiesOver v.asIdeal := ⟨u₂.symm⟩
  obtain ⟨h, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal P₁ P₂ (L ≃ₐ[F] L)
  have a₁ : IsArithFrobAt (𝓞 F) τ₁ P₁ := fun x => by
    rw [u₁, card_quot]; exact f₁ x
  have a₂ : IsArithFrobAt (𝓞 F) τ₂ (h • P₁) := fun x => by
    rw [u₂, card_quot]; exact f₂ x
  have e := (a₁.conj h).eq_of_isUnramifiedAt a₂ (Ideal.primeCompl_le_nonZeroDivisors _)
  have hg : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := inferInstance
  have := hg.faithful
  refine ⟨h, (eq_of_smul_eq_smul (α := 𝓞 L) fun x => ?_).symm⟩
  exact DFunLike.congr_fun e x

variable (F L) in
abbrev res [IsGalois F L] : (AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) →* (L ≃ₐ[F] L) :=
  AlgEquiv.restrictNormalHom L

variable [IsGalois F L]

instance instNormalAlgebraicClosure : Normal F (AlgebraicClosure L) := IsAlgClosure.normal F _

theorem res_surj : Function.Surjective (res F L) := AlgEquiv.restrictNormalHom_surjective _

theorem res_apply (s : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) (x : L) :
    algebraMap L (AlgebraicClosure L) (res F L s x) = s (algebraMap L _ x) :=
  AlgEquiv.restrictNormal_commutes s L x

theorem res_eq_one {s : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L}
    (h : ∀ x : L, s (algebraMap L _ x) = algebraMap L _ x) : res F L s = 1 := by
  ext x
  apply (algebraMap L (AlgebraicClosure L)).injective
  rw [res_apply, h]; rfl

theorem res_restrictScalars (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) : res F L (σ.restrictScalars F) = 1 :=
  res_eq_one fun x => σ.commutes x

theorem res_frob {v : RamanujanSelberg.Pl F} {σ : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L} (h : IsFrobeniusOverPlace₂ v σ) :
    IsFrobeniusOverPlace₂ v (res F L σ) := by
  obtain ⟨Q, iQ, uQ, fQ⟩ := h
  refine ⟨Q.under (𝓞 L), Ideal.IsPrime.under _ _, ?_, fun x => ?_⟩
  · rw [← uQ]
    ext y
    have : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) (algebraMap (𝓞 F) (𝓞 L) y) =
        algebraMap (𝓞 F) (𝓞 (AlgebraicClosure L)) y :=
      RingOfIntegers.ext (IsScalarTower.algebraMap_apply F L (AlgebraicClosure L) (y : F)).symm
    simp only [Ideal.under, Ideal.mem_comap, this]
  · have e : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) (res F L σ • x) =
        σ • algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) x :=
      RingOfIntegers.ext (res_apply σ (x : L))
    have := fQ (algebraMap (𝓞 L) _ x)
    rw [← e, ← map_pow, ← map_sub] at this
    exact this

theorem frob_spec {v : RamanujanSelberg.Pl F} {τ : L ≃ₐ[F] L} (h : IsFrobeniusOverPlace₂ v τ) : IsFrobeniusOverPlace₂ v (GaloisDescentGLN.frob L v) :=
  Classical.epsilon_spec (p := fun σ : L ≃ₐ[F] L => ∃ P : Ideal (𝓞 L), P.IsPrime ∧
    P.under (𝓞 F) = v.asIdeal ∧ ∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) ⟨τ, h⟩

theorem ev_frob (ξ : (L ≃ₐ[F] L) →* ℂˣ) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite,
    ∀ σ : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L, IsFrobeniusOverPlace₂ v σ → ξ (res F L σ) = ξ (GaloisDescentGLN.frob L v) := by
  filter_upwards [frob_conj (F := F) (L := L)] with v hv σ hσ
  have h1 := res_frob hσ
  obtain ⟨h, e⟩ := hv _ _ h1 (frob_spec h1)
  rw [e, map_mul, map_mul, map_inv, mul_comm (ξ h), mul_inv_cancel_right]

theorem exists_desc (ξ₀ : (AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) →* ℂˣ)
    (h : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, ξ₀ (σ.restrictScalars F) = 1) :
    ∃ ξ : (L ≃ₐ[F] L) →* ℂˣ, ∀ s, ξ (res F L s) = ξ₀ s := by
  have hk : (res F L).ker ≤ ξ₀.ker := fun s hs => by
    let σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L := AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun x => by
      have e := res_apply s x
      rw [MonoidHom.mem_ker.1 hs] at e
      exact e.symm
    have e : σ.restrictScalars F = s := by ext x; rfl
    rw [MonoidHom.mem_ker, ← e]
    exact h σ
  exact ⟨(res F L).liftOfSurjective res_surj ⟨ξ₀, hk⟩, fun s =>
    (res F L).liftOfRightInverse_comp_apply _ _ ⟨ξ₀, hk⟩ s⟩

theorem cont_res (ξ : (L ≃ₐ[F] L) →* ℂˣ) : Continuous (ξ.comp (res F L)) := by
  let E : IntermediateField F (AlgebraicClosure L) := (IsScalarTower.toAlgHom F L (AlgebraicClosure L)).fieldRange
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have : FiniteDimensional F E := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F L (AlgebraicClosure L))).toLinearEquiv.finiteDimensional
  refine continuous_of_continuousAt_one _ ?_
  refine ContinuousAt.congr (f := fun _ => 1) continuousAt_const ?_
  filter_upwards [(E.fixingSubgroup_isOpen).mem_nhds E.fixingSubgroup.one_mem] with s hs
  have : res F L s = 1 := res_eq_one fun x => hs ⟨_, x, rfl⟩
  simp [this]
end BaseChangeCharacterTensor
end NonSolubleDescent
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace BaseChangeCharacterTensor
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

abbrev cm (g : L ≃ₐ[F] L) (w : RamanujanSelberg.Pl L) : RamanujanSelberg.Pl L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem mem_cm (g : L ≃ₐ[F] L) (w : RamanujanSelberg.Pl L) (x : 𝓞 L) : x ∈ (cm g w).asIdeal ↔ g • x ∈ w.asIdeal := Iff.rfl

theorem cm_inj (g : L ≃ₐ[F] L) : Function.Injective (cm g) := fun a b h => by
  ext x
  have e : g • (g⁻¹ • x) = x := smul_inv_smul g x
  have := (mem_cm g a (g⁻¹ • x)).symm.trans ((h ▸ Iff.rfl : _ ↔ _).trans (mem_cm g b (g⁻¹ • x)))
  rwa [e] at this

theorem fixedBy_of {f : RamanujanSelberg.Form L} {P : GaloisDescentGLN.Par L} (hP : GaloisDescentGLN.Has f P) (g : L ≃ₐ[F] L)
    (h : GaloisDescentGLN.Iso (GaloisDescentGLN.conj g⁻¹ P) P) : FixedBy g f := by
  filter_upwards [hP, (cm_inj g⁻¹).tendsto_cofinite.eventually hP, h] with w a b c w' hw
  have e : w' = cm g⁻¹ w := by
    ext x
    rw [mem_cm, hw (g⁻¹ • x), smul_inv_smul]
  subst e
  have c' : P (cm g⁻¹ w) = P w := c
  rw [c'] at b
  exact ⟨P w, a, b⟩

theorem isTwistedBaseChange_one_of_iso {f : RamanujanSelberg.Form L} {π : RamanujanSelberg.Form F} {P : GaloisDescentGLN.Par L} {p : GaloisDescentGLN.Par F} (hf : GaloisDescentGLN.Has f P) (hπ : GaloisDescentGLN.Has π p)
    (h : GaloisDescentGLN.Iso (GaloisDescentGLN.bc L p) P) :
    IsTwistedBaseChange π f (1 : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* ℂˣ) := by
  filter_upwards [hf, ev_under hπ, h] with w a b c
  refine ⟨_, _, b, a, fun σ _ => ?_⟩
  have : GaloisDescentGLN.bc L p w = P w := c
  simp only [GaloisDescentGLN.bc] at this
  simp [this]

theorem bind_map_singleton_eq_map_mul {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (a : Multiset ℂ) (c : ℂ) :
    (a.bind fun z => ({c} : Multiset ℂ).map (z * ·)) = a.map (c * ·) := by
  simp [Multiset.bind_singleton, mul_comm]
end BaseChangeCharacterTensor

theorem bl1 (hD : NumberFieldDescent) (hc : FrC) : DescentFirstPart := by
  intro F L _ _ _ _ _ _ hL
  show GaloisDescentGLN.D1 F L
  intro f P hP hg hs
  obtain ⟨χ, π, c, fo, inv, hn, bc⟩ := hD F L hL f (fun g => BaseChangeCharacterTensor.fixedBy_of hP g (hg g⁻¹))
    (hs.imp id fun h => by rwa [← IsGalois.card_aut_eq_finrank F L])
  let p : GaloisDescentGLN.Par F := fun v => if h : ∃ a, RamanujanSelberg.Sat v π.φ a then h.choose else 0
  have hp : ∀ v a, RamanujanSelberg.Sat v π.φ a → RamanujanSelberg.Sat v π.φ (p v) := fun v a h => by
    have h' : ∃ a, RamanujanSelberg.Sat v π.φ a := ⟨a, h⟩
    simp only [p, dif_pos h']
    exact h'.choose_spec
  refine ⟨χ, π, p, ⟨c, fo, fun s σ σ' e => ?_⟩, hn, ?_, ?_⟩
  · refine inv s σ σ' fun x => ?_
    have := DFunLike.congr_fun e (s x)
    simpa using this
  · refine BaseChangeCharacterTensor.ev_down (L := L) ?_
    filter_upwards [bc] with w ⟨a, b, h, _⟩
    exact hp _ _ h
  · filter_upwards [bc, hP] with w ⟨a, b, h1, h2, h3⟩ h4
    have e1 := (hc F L).2.2.2 π _ _ _ h1 (hp _ _ h1)
    have e2 := (hc L L).2.2.2 f _ _ _ h2 h4
    have e3 := h3 _ ((hc L L).2.2.1 w)
    show (p (w.under (𝓞 F))).map _ = _
    rw [← e1, e3, e2]
    exact (BaseChangeCharacterTensor.bind_map_singleton_eq_map_mul (E := L) (Ω := L) _ _).symm

theorem bl3 (hT : EndT) (hc : FrC) : DescentThirdPart := by
  intro F L _ _ _ _ _ _ hL
  show GaloisDescentGLN.D3 F L
  rintro P p p' ⟨f, hf⟩ ⟨π, hπ⟩ ⟨π', hπ'⟩ h1 h2
  obtain ⟨ξ₀, ⟨c₀, e₀, t₀⟩, u₀⟩ := (hT F L hL f π 1 continuous_const (fun _ _ _ _ => rfl)
    (BaseChangeCharacterTensor.isTwistedBaseChange_one_of_iso hf hπ h1)).2 π' (BaseChangeCharacterTensor.isTwistedBaseChange_one_of_iso hf hπ' h2)
  obtain ⟨ξ, hξ⟩ := BaseChangeCharacterTensor.exists_desc ξ₀ (fun σ => by simpa using e₀ σ)
  have uq := (hc F L).2.2.2
  refine ⟨ξ, ?_, fun ξ' h' => ?_⟩
  · filter_upwards [t₀, hπ, hπ', BaseChangeCharacterTensor.ev_frob ξ] with v ⟨a, ha, hs⟩ b1 b2 hk
    have hσ := (hc F L).2.2.1 v
    have e1 := uq π _ _ _ ha b1
    have e2 := uq π' _ _ _ b2 (hs _ hσ)
    show p' v = (p v).bind _
    rw [e2, e1, ← hξ, hk _ hσ]
    exact (BaseChangeCharacterTensor.bind_map_singleton_eq_map_mul (E := L) (Ω := L) _ _).symm
  · have e := u₀ (ξ'.comp (BaseChangeCharacterTensor.res F L)) ⟨BaseChangeCharacterTensor.cont_res ξ', fun σ => by simp [BaseChangeCharacterTensor.res_restrictScalars], ?_⟩
    · ext g
      obtain ⟨s, rfl⟩ := BaseChangeCharacterTensor.res_surj g
      rw [hξ, ← e]; rfl
    · filter_upwards [h', hπ, hπ', BaseChangeCharacterTensor.ev_frob ξ'] with v a1 b1 b2 hk
      refine ⟨p v, b1, fun σ hσ => ?_⟩
      have : p' v = (p v).map ((ξ' (GaloisDescentGLN.frob L v) : ℂ) * ·) := a1.trans (BaseChangeCharacterTensor.bind_map_singleton_eq_map_mul (E := L) (Ω := L) _ _)
      rw [MonoidHom.comp_apply, hk σ hσ, ← this]
      exact b2
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace CosetOrbitSums
theorem nsmul_cancel {d : ℕ} (hd : 0 < d) {s t : Multiset ℂ} (h : d • s = d • t) : s = t :=
  Multiset.ext.2 fun a => Nat.eq_of_mul_eq_mul_left hd (by
    rw [← Multiset.count_nsmul, ← Multiset.count_nsmul, h])
theorem coset_sum {Γ : Type} [Group Γ] [Fintype Γ] (H : Subgroup Γ) [Fintype (Γ ⧸ H)] [Fintype H]
    (φ : Γ → Multiset ℂ) (h : ∀ g, ∀ x : H, φ (g * x) = φ g) :
    ∑ g, φ g = Fintype.card H • ∑ q : Γ ⧸ H, φ q.out := by
  have bij : Function.Bijective (fun p : (Γ ⧸ H) × H => p.1.out * (p.2 : Γ)) := by
    constructor
    · rintro ⟨q, x⟩ ⟨q', x'⟩ e
      have e' : q.out * (x : Γ) = q'.out * (x' : Γ) := e
      have hq : q = q' := by
        have := congrArg (QuotientGroup.mk : Γ → Γ ⧸ H) e'
        rwa [QuotientGroup.mk_mul_of_mem _ x.2, QuotientGroup.mk_mul_of_mem _ x'.2,
          QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      subst hq
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel e'))
    · intro g
      refine ⟨(QuotientGroup.mk g, ⟨(QuotientGroup.mk g : Γ ⧸ H).out⁻¹ * g,
        QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩), ?_⟩
      show (QuotientGroup.mk g : Γ ⧸ H).out * ((QuotientGroup.mk g : Γ ⧸ H).out⁻¹ * g) = g
      group
  rw [← bij.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [h, Finset.sum_const, Finset.card_univ]
section pl
abbrev P (F : Type) [Field F] := HeightOneSpectrum (𝓞 F)
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
def ovE (v : P F) : {w : P K | w.under (𝓞 F) = v} ≃ v.asIdeal.primesOver (𝓞 K) where
  toFun w := ⟨w.1.asIdeal, w.1.isPrime, ⟨(congrArg (·.asIdeal) w.2).symm⟩⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, have := Q.2.2; Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1⟩,
    HeightOneSpectrum.ext Q.2.2.over.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem finite_primes_over (v : P F) : {w : P K | w.under (𝓞 F) = v}.Finite :=
  have := v.isMaximal
  have : Finite (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).to_subtype
  Finite.of_equiv _ (ovE v).symm
theorem sum_f (v : P F) (h : ∀ w : P K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ w ∈ (finite_primes_over (K := K) v).toFinset, w.asIdeal.inertiaDeg (𝓞 F) = Module.finrank F K := by
  have := v.isMaximal
  let _ : Fintype (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).fintype
  let _ := (finite_primes_over (K := K) v).fintype
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal,
    Finset.sum_subtype (p := (· ∈ {w : P K | w.under (𝓞 F) = v})) _ (fun _ => Set.Finite.mem_toFinset _)]
  refine Fintype.sum_equiv (ovE v) _ _ fun w => ?_
  change _ = w.1.asIdeal.ramificationIdx (𝓞 F) * _
  rw [h _ w.2, one_mul]; rfl
theorem eventually_forall_primes_over {p : P K → Prop} (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : P F in cofinite, ∀ w : P K, w.under (𝓞 F) = v → p w := by
  filter_upwards [((eventually_cofinite.1 h).image fun w : P K => w.under (𝓞 F)).compl_mem_cofinite] with v hv w hw
  by_contra c
  exact hv ⟨w, c, hw⟩
theorem eventually_under_of_eventually {p : P F → Prop} (h : ∀ᶠ v in cofinite, p v) : ∀ᶠ w : P K in cofinite, p (w.under (𝓞 F)) :=
  (Filter.Tendsto.cofinite_of_finite_preimage_singleton (f := fun w : P K => w.under (𝓞 F))
    fun v => (finite_primes_over v).to_subtype).eventually h
theorem e_ae : ∀ᶠ w : P K in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)
end pl
section act
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
def cj (g : L ≃ₐ[F] L) (w : RamanujanSelberg.Pl L) : RamanujanSelberg.Pl L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w
theorem conj_eq (g : L ≃ₐ[F] L) (b : GaloisDescentGLN.Par L) (w : RamanujanSelberg.Pl L) : GaloisDescentGLN.conj g b w = b (cj g w) := rfl
theorem mem_conj_place_iff (g : L ≃ₐ[F] L) (w : RamanujanSelberg.Pl L) (x : 𝓞 L) : x ∈ (cj g w).asIdeal ↔ g • x ∈ w.asIdeal := Iff.rfl
theorem place_ext₂ {w w' : RamanujanSelberg.Pl L} (h : ∀ x, x ∈ w.asIdeal ↔ x ∈ w'.asIdeal) : w = w' :=
  HeightOneSpectrum.ext (Ideal.ext h)
theorem conj_place_mul (g h : L ≃ₐ[F] L) (w : RamanujanSelberg.Pl L) : cj (g * h) w = cj h (cj g w) := place_ext₂ fun x => by
  rw [mem_conj_place_iff, mem_conj_place_iff, mem_conj_place_iff, mul_smul]
theorem conj_place_one (w : RamanujanSelberg.Pl L) : cj (1 : L ≃ₐ[F] L) w = w := place_ext₂ fun x => by rw [mem_conj_place_iff, one_smul]
theorem conj_place_inv_conj_place (g : L ≃ₐ[F] L) (w : RamanujanSelberg.Pl L) : cj g⁻¹ (cj g w) = w := by
  rw [← conj_place_mul, mul_inv_cancel, conj_place_one]
theorem conj_place_injective (g : L ≃ₐ[F] L) : Function.Injective (cj g) := Function.LeftInverse.injective (conj_place_inv_conj_place g)
theorem eventually_conj_place (g : L ≃ₐ[F] L) {p : RamanujanSelberg.Pl L → Prop} (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ w in cofinite, p (cj g w) :=
  (conj_place_injective g).tendsto_cofinite.eventually h
theorem under_conj_place₂ (g : L ≃ₐ[F] L) (w : RamanujanSelberg.Pl L) : (cj g w).under (𝓞 F) = w.under (𝓞 F) :=
  place_ext₂ fun x => by
    show algebraMap (𝓞 F) (𝓞 L) x ∈ (cj g w).asIdeal ↔ algebraMap (𝓞 F) (𝓞 L) x ∈ w.asIdeal
    have : g • algebraMap (𝓞 F) (𝓞 L) x = algebraMap (𝓞 F) (𝓞 L) x := RingOfIntegers.ext (g.commutes x)
    rw [mem_conj_place_iff, this]
variable [IsGalois F L]
theorem exists_conj_place_eq_of_under_eq (w w' : RamanujanSelberg.Pl L) (h : w.under (𝓞 F) = w'.under (𝓞 F)) :
    ∃ g : L ≃ₐ[F] L, cj g w = w' := by
  have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 L) (L ≃ₐ[F] L) w'.asIdeal w.asIdeal
    (congrArg (·.asIdeal) h.symm)
  refine ⟨τ, place_ext₂ fun x => ?_⟩
  rw [mem_conj_place_iff, hτ, Ideal.smul_mem_pointwise_smul_iff]
theorem f_eq (w w' : RamanujanSelberg.Pl L) (h : w'.under (𝓞 F) = w.under (𝓞 F)) :
    w'.asIdeal.inertiaDeg (𝓞 F) = w.asIdeal.inertiaDeg (𝓞 F) := by
  obtain ⟨g, rfl⟩ := exists_conj_place_eq_of_under_eq w w' h.symm
  have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have : (cj g w).asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨congrArg (·.asIdeal) h.symm⟩
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup (w.under (𝓞 F)).asIdeal _ _ (L ≃ₐ[F] L)
theorem orbit_sum [Fintype (L ≃ₐ[F] L)] (P : RamanujanSelberg.Pl L → Multiset ℂ) (w : RamanujanSelberg.Pl L)
    (he : ∀ w' : RamanujanSelberg.Pl L, w'.under (𝓞 F) = w.under (𝓞 F) → w'.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ g : L ≃ₐ[F] L, P (cj g w) =
      w.asIdeal.inertiaDeg (𝓞 F) • ∑ᶠ w' ∈ {w' : RamanujanSelberg.Pl L | w'.under (𝓞 F) = w.under (𝓞 F)}, P w' := by
  have fin := finite_primes_over (K := L) (w.under (𝓞 F))
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  have mem : ∀ w', w' ∈ fin.toFinset ↔ w'.under (𝓞 F) = w.under (𝓞 F) := fun w' => by simp
  have mp : ∀ g ∈ (Finset.univ : Finset (L ≃ₐ[F] L)), cj g w ∈ fin.toFinset :=
    fun g _ => (mem _).2 (under_conj_place₂ g w)
  set n := (Finset.univ.filter fun g : L ≃ₐ[F] L => cj g w = w).card with hn
  have hc : ∀ w' ∈ fin.toFinset, (Finset.univ.filter fun g : L ≃ₐ[F] L => cj g w = w').card = n := by
    intro w' hw'
    obtain ⟨h, rfl⟩ := exists_conj_place_eq_of_under_eq w w' ((mem _).1 hw').symm
    symm
    refine Finset.card_bij (fun g _ => g * h) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [conj_place_mul, hg]
    · intro a _ b _ e
      exact mul_right_cancel e
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨b * h⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [conj_place_mul, hb, ← conj_place_mul, mul_inv_cancel, conj_place_one]
  have h1 : ∑ g : L ≃ₐ[F] L, P (cj g w) = n • ∑ w' ∈ fin.toFinset, P w' := by
    rw [← Finset.sum_fiberwise_of_maps_to mp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w' hw' => ?_
    rw [Finset.sum_congr rfl (g := fun _ => P w') (fun g hg => by
      rw [(Finset.mem_filter.1 hg).2]), Finset.sum_const, hc w' hw']
  have h2 : Fintype.card (L ≃ₐ[F] L) = fin.toFinset.card * n := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise mp, Finset.sum_congr rfl hc,
      Finset.sum_const, smul_eq_mul]
  have h3 : Module.finrank F L = fin.toFinset.card * w.asIdeal.inertiaDeg (𝓞 F) := by
    rw [← sum_f (K := L) (w.under (𝓞 F)) he, Finset.sum_congr rfl fun w' hw' => f_eq w w' ((mem _).1 hw'),
      Finset.sum_const, smul_eq_mul]
  have h4 : Fintype.card (L ≃ₐ[F] L) = Module.finrank F L := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have pos : 0 < fin.toFinset.card := Finset.card_pos.2 ⟨w, (mem w).2 rfl⟩
  have : n = w.asIdeal.inertiaDeg (𝓞 F) := Nat.eq_of_mul_eq_mul_left pos (by rw [← h2, h4, h3])
  rw [h1, this]
end act
section gam
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {K : Type} [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L]
theorem mem_Γ₀ {g : L ≃ₐ[F] L} : g ∈ GaloisDescentGLN.Γ₀ F L K ↔ ∀ x : K, g (algebraMap K L x) = algebraMap K L x := by
  rw [GaloisDescentGLN.Γ₀, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x
    exact h _ ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    exact h x
theorem card_Γ₀ [IsGalois F L] : Nat.card (GaloisDescentGLN.Γ₀ F L K) = Module.finrank K L := by
  rw [GaloisDescentGLN.Γ₀, IsGalois.card_fixingSubgroup_eq_finrank]
  have h1 := Module.finrank_mul_finrank F (IsScalarTower.toAlgHom F K L).fieldRange L
  have h2 := Module.finrank_mul_finrank F K L
  have h3 : Module.finrank F (IsScalarTower.toAlgHom F K L).fieldRange = Module.finrank F K :=
    (show K ≃ₐ[F] (IsScalarTower.toAlgHom F K L).fieldRange from AlgEquiv.ofInjectiveField _).symm.toLinearEquiv.finrank_eq
  rw [h3, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1
end gam
end CosetOrbitSums
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain Filter Matrix GaloisDescentGLN
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace CosetOrbitSums
section br
variable {F L K : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L]
theorem invariant_of {χ : AbsoluteGaloisGroupOf L →* ℂˣ} (h : InvChar K χ) : Invariant K χ := fun g σ σ' e =>
  h.2.2 g σ σ' (by
    ext x
    have := e (g⁻¹ x)
    rwa [show g (g⁻¹ x) = x from g.apply_symm_apply x] at this)
theorem isTwistedBaseChange_of_iso_tens (hc : FrC) {π₀ : RamanujanSelberg.Form K} {Pi : RamanujanSelberg.Form L} {p₀ : Par K} {P : Par L} (hp : Has π₀ p₀) (hP : Has Pi P)
    {χ : AbsoluteGaloisGroupOf L →* ℂˣ} (hχ : Continuous χ) (hb : Iso (bc L p₀) (tens P (characterFrobeniusParameters χ))) : IsTwistedBaseChange π₀ Pi χ := by
  obtain ⟨c1, -, c3, -⟩ := hc L L
  filter_upwards [hb, eventually_under_of_eventually hp, hP, c1 χ hχ] with w hw h1 h2 h3
  refine ⟨_, _, h1, h2, fun σ hσ => ?_⟩
  have e : (p₀ (w.under (𝓞 K))).map (· ^ w.asIdeal.inertiaDeg (𝓞 K)) = tens P (characterFrobeniusParameters χ) w := hw
  rw [e, h3 σ _ hσ (c3 w)]
  simp only [tens, characterFrobeniusParameters, Multiset.map_singleton, mul_comm]
  exact Multiset.bind_singleton _ _
theorem iso_of_fixed (hc : FrC) {Pi : RamanujanSelberg.Form L} {P : Par L} (hP : Has Pi P) (g : L ≃ₐ[F] L) (h : FixedBy g Pi) :
    Iso (conj g P) P := by
  have u := (hc L L).2.2.2
  filter_upwards [eventually_conj_place g h, eventually_conj_place g hP, hP] with w a b c
  obtain ⟨s, s1, s2⟩ := a w (mem_conj_place_iff g w)
  exact (u Pi _ _ _ b s1).trans (u Pi _ _ _ s2 c)
theorem lift_iff (hc : FrC) {π₀ : RamanujanSelberg.Form K} {p₀ : Par K} (hp : Has π₀ p₀) (θ : Artin K (AlgebraicClosure L)) (π : RamanujanSelberg.Form F) :
    IsLift π₀ θ.ρ π ↔ Has π (ai F (tens p₀ θ.par)) := by
  obtain ⟨-, c2, c3, un⟩ := hc K L
  constructor
  · intro h
    filter_upwards [h, eventually_forall_primes_over (F := F) hp] with v hv hs
    exact hv p₀ (fun u => frob (AlgebraicClosure L) u) fun u hu => ⟨hs u hu, c3 u⟩
  · intro h
    filter_upwards [h, eventually_forall_primes_over (F := F) hp, eventually_forall_primes_over (F := F) (c2 θ.d θ.ρ θ.cont)] with v hv h1 h2 a σ hs
    have : (∑ᶠ u ∈ {u : RamanujanSelberg.Pl K | u.under (𝓞 F) = v},
        ((a u).bind fun z => (θ.ρ (σ u)).val.charpoly.roots.map (z * ·)).bind
          (Polynomial.nthRoots (u.asIdeal.inertiaDeg (𝓞 F)))) = ai F (tens p₀ θ.par) v := by
      refine finsum_mem_congr rfl fun u hu => ?_
      rw [un π₀ _ _ _ (hs u hu).1 (h1 u hu), h2 u hu (σ u) _ (hs u hu).2 (c3 u)]
      rfl
    rw [← this] at hv
    exact hv
theorem over_of {χ : AbsoluteGaloisGroupOf L →* ℂˣ} {θ : Artin K (AlgebraicClosure L)} (h : GaloisDescentGLN.Over θ χ) : NonSolubleDescent.Over χ θ.ρ :=
  ⟨θ.cont, θ.pos, θ.irr, fun σ => by rw [h σ, Units.val_inv_eq_inv_val]⟩
theorem orbit_bridge [IsGalois F L] {Pi : RamanujanSelberg.Form L} {P : Par L} (hP : Has Pi P)
    (hg : ∀ h ∈ Γ₀ F L K, Iso (conj h P) P) {π : RamanujanSelberg.Form F} {A : Par F} (hA : Has π A) {e : ℕ}
    (ho : IsOrbit π Pi e (Module.finrank K L)) :
    Iso (bc L A) fun w => e • ∑ᶠ q : (L ≃ₐ[F] L) ⧸ Γ₀ F L K, conj q.out P w := by
  let _ : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
  let _ : Fintype ((L ≃ₐ[F] L) ⧸ Γ₀ F L K) := Fintype.ofFinite _
  let _ : Fintype (Γ₀ F L K) := Fintype.ofFinite _
  have he : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, ∀ w' : RamanujanSelberg.Pl L, w'.under (𝓞 F) = w.under (𝓞 F) →
      w'.asIdeal.ramificationIdx (𝓞 F) = 1 := eventually_under_of_eventually (eventually_forall_primes_over e_ae)
  have hs : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, ∀ w' : RamanujanSelberg.Pl L, w'.under (𝓞 F) = w.under (𝓞 F) →
      RamanujanSelberg.Sat w' Pi.φ (P w') := eventually_under_of_eventually (eventually_forall_primes_over hP)
  have hh : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, ∀ (g : L ≃ₐ[F] L) (x : Γ₀ F L K), P (cj (g * (x : L ≃ₐ[F] L)) w) = P (cj g w) := by
    rw [eventually_all]
    intro g
    rw [eventually_all]
    intro x
    filter_upwards [eventually_conj_place g (hg x x.2)] with w hw
    rw [conj_place_mul]
    exact hw
  have hd : Fintype.card (Γ₀ F L K) = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card, card_Γ₀]
  filter_upwards [ho, he, hs, hh, eventually_under_of_eventually hA] with w h1 h2 h3 h4 h5
  refine nsmul_cancel (Module.finrank_pos (R := K) (M := L)) ?_
  rw [finsum_eq_sum_of_fintype]
  have o := orbit_sum (F := F) P w h2
  have c := coset_sum (Γ₀ F L K) (fun g => P (cj g w)) (h4 · ·)
  rw [hd] at c
  calc Module.finrank K L • bc L A w = (e * w.asIdeal.inertiaDeg (𝓞 F)) • _ := h1 _ P h5 h3
    _ = e • ∑ g : L ≃ₐ[F] L, P (cj g w) := by rw [o, mul_nsmul]; exact nsmul_left_comm _ _ _
    _ = _ := by rw [c]; exact nsmul_left_comm _ _ _
theorem bl2_aux (hF : NumberFieldFibres) (hc : FrC) (hs : ComplementExponentsVanish) (hi : IrreducibleIsoOfCharacterEq) [IsGalois F L]
    (hL : IsTotallyReal L ∨ IsCMField L) : D2 F L K := by
  rintro P p₀ χ ⟨Pi, hP⟩ hg ⟨π₀, hp⟩ hχ hb
  have u := (hc F F).2.2.2
  have stab : ∀ g : L ≃ₐ[F] L, FixedBy g Pi → ∀ x : K, g (algebraMap K L x) = algebraMap K L x :=
    fun g h => mem_Γ₀.1 ((hg g).1 (iso_of_fixed hc hP g h))
  obtain ⟨h1, h2⟩ := hF F L hL K Pi π₀ χ hχ.1 (invariant_of hχ) (isTwistedBaseChange_of_iso_tens hc hp hP hχ.1 hb) stab
  refine ⟨fun θ hθ => ?_, ?_⟩
  · obtain ⟨⟨π, -, hl⟩, h3⟩ := h1 θ.d θ.ρ (over_of hθ)
    have hA := (lift_iff hc hp θ π).1 hl
    obtain ⟨ho, ht⟩ := h3 π hl
    refine ⟨⟨π, hA⟩, orbit_bridge hP (fun h hh => (hg h).2 hh) hA ho, fun θ' hθ' hI => ?_⟩
    have hl' : IsLift π₀ θ'.ρ π := (lift_iff hc hp θ' π).2 (by
      filter_upwards [hA, hI] with v a b
      rw [← b]
      exact a)
    exact hi _ θ.d θ'.d θ.ρ θ'.ρ θ.pos θ'.pos θ.irr θ'.irr (ht θ'.d θ'.ρ (over_of hθ') hl')
  · rintro p ⟨π, hπ⟩ ⟨S, hS⟩
    have hsum : NonSolubleDescent.Summand Pi π := hs F L hL Pi π ⟨S, by
      filter_upwards [hS, hP, eventually_under_of_eventually hπ] with w ⟨c, c1, c2⟩ a b
      exact ⟨_, _, c, b, a, c1, c2⟩⟩
    obtain ⟨e, θ, hθ, hl⟩ := h2 π hsum
    let θ' : Artin K (AlgebraicClosure L) := ⟨e, hθ.2.1, θ, hθ.1, hθ.2.2.1⟩
    have hA := (lift_iff hc hp θ' π).1 hl
    refine ⟨θ', fun σ => by
      have := hθ.2.2.2 σ
      rw [← Units.val_inv_eq_inv_val] at this
      exact this, ?_⟩
    filter_upwards [hπ, hA] with v a b
    exact u π _ _ _ a b
end br
end CosetOrbitSums
theorem bl2 (hF : NumberFieldFibres) (hc : FrC) (hs : ComplementExponentsVanish) (hi : IrreducibleIsoOfCharacterEq) : DescentIntermediateFieldPart :=
  fun F L _ _ _ _ _ _ hL K _ _ _ _ _ => CosetOrbitSums.bl2_aux hF hc hs hi hL
end NonSolubleDescent
end
end
