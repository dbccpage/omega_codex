import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TameCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
section

open scoped Matrix
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PolarisedDeformation.kf
variable {F : Type} [Field F] {n : ℕ} {L : Subgroup G} {M : G → GL (Fin n) F}

theorem mono_irr (hM : IsHom L M) {g0 φ : G} (h0 : g0 ∈ L) (hφ : φ ∈ L) (D0 : Fin n → F)
    (inj : Function.Injective D0) (s : Fin n → Fin n) (e0 : (M g0).val = diagonal D0)
    (e1 : (M (φ⁻¹ * g0 * φ)).val = diagonal (D0 ∘ s)) (cyc : ∀ i j, ∃ a : ℕ, s^[a] i = j) :
    Irr L M ∧ ∀ (a : ℕ) j, (M (φ ^ a)).val (s^[a] j) j ≠ 0 ∧ ∀ i, i ≠ s^[a] j → (M (φ ^ a)).val i j = 0 := by
  set A := (M φ).val
  have comm : diagonal D0 * A = A * diagonal (D0 ∘ s) := by
    rw [← e0, ← e1, ← Units.val_mul, ← Units.val_mul, ← hM _ h0 _ hφ,
      ← hM _ hφ _ (mul_mem (mul_mem (inv_mem hφ) h0) hφ)]
    congr 2; group
  have key : ∀ i j, A i j ≠ 0 → i = s j := fun i j h => by
    have := congrFun (congrFun comm i) j
    simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at this
    exact inj (mul_left_cancel₀ h (by rw [mul_comm] at this; exact this))
  have col : ∀ j, A (s j) j ≠ 0 := fun j h => by
    have : A.det = 0 := det_eq_zero_of_column_eq_zero j fun i => by
      by_cases e : i = s j
      · rw [e]; exact h
      · by_contra h'; exact e (key i j h')
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (M φ).isUnit).ne_zero this
  have pw : ∀ a : ℕ, (M (φ ^ a)).val = A ^ a := fun a => by rw [hM.pow hφ a, Units.val_pow_eq_pow_val]
  have mono : ∀ (a : ℕ) j, (A ^ a) (s^[a] j) j ≠ 0 ∧ ∀ i, i ≠ s^[a] j → (A ^ a) i j = 0 := by
    intro a
    induction a with
    | zero => intro j; exact ⟨by simp, fun i h => by simp only [Function.iterate_zero, id] at h; simp [Matrix.one_apply, h]⟩
    | succ a ih =>
      intro j
      have e : ∀ i, (A ^ (a + 1)) i j = A i (s^[a] j) * (A ^ a) (s^[a] j) j := fun i => by
        rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (s^[a] j)]
        · intro k _ hk; rw [(ih j).2 k hk, mul_zero]
        · simp
      rw [Function.iterate_succ_apply']
      refine ⟨by rw [e]; exact mul_ne_zero (col _) (ih j).1, fun i hi => ?_⟩
      rw [e]
      by_contra h
      exact hi (key _ _ (left_ne_zero_of_mul h))
  refine ⟨fun V hV => ?_, fun a j => by rw [pw]; exact mono a j⟩
  by_cases hb : V = ⊥
  · exact .inl hb
  right
  have st1 : ∀ v ∈ V, ∀ j, v j ≠ 0 → (Pi.single j 1 : Fin n → F) ∈ V := by
    intro v hv j hj
    have step : ∀ t : Finset (Fin n), (fun k => (∏ i ∈ t, (D0 k - D0 i)) * v k) ∈ V := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using hv
      | insert a t ha ih =>
        have := sub_mem (hV g0 h0 _ ih) (V.smul_mem (D0 a) ih)
        convert this using 1
        funext k
        simp only [e0, mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_insert ha]
        ring
    have w := step (Finset.univ.erase j)
    have c0 : (∏ i ∈ Finset.univ.erase j, (D0 j - D0 i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi =>
      sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hi) (inj e).symm
    have : (fun k => (∏ i ∈ Finset.univ.erase j, (D0 k - D0 i)) * v k) =
        ((∏ i ∈ Finset.univ.erase j, (D0 j - D0 i)) * v j) • (Pi.single j 1 : Fin n → F) := by
      funext k
      by_cases e : k = j
      · subst e; simp
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (sub_self _)]; simp [e]
    rw [this] at w
    have := V.smul_mem ((∏ i ∈ Finset.univ.erase j, (D0 j - D0 i)) * v j)⁻¹ w
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero c0 hj), one_smul] at this
  have st2 : ∀ j, (Pi.single j 1 : Fin n → F) ∈ V → (Pi.single (s j) 1 : Fin n → F) ∈ V := fun j h =>
    st1 _ (hV φ hφ _ h) (s j) (by rw [mulVec_single_one]; exact col j)
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
  have all : ∀ i, (Pi.single i 1 : Fin n → F) ∈ V := fun i => by
    obtain ⟨a, rfl⟩ := cyc j i
    induction a with
    | zero => exact st1 v hv j hj
    | succ a ih => rw [Function.iterate_succ_apply']; exact st2 _ ih
  refine eq_top_iff.2 fun x _ => ?_
  rw [pi_eq_sum_univ x]
  exact Submodule.sum_mem _ fun i _ => V.smul_mem _ (by
    convert all i using 1; funext k; simp [Pi.single_apply, eq_comm])
end PolarisedDeformation.kf
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PolarisedDeformation.kf
variable {K : Fld} {P : Ideal Zb} {e n : ℕ} {ϑ : G → ℂˣ}

theorem prime_dvd_residueCard (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime)
    (pP : (p : Zb) ∈ P) : p ∣ GaloisComparison.qq K P := by
  haveI := hP
  have qP : (GaloisComparison.qq K P : Zb) ∈ P := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP K fd P hP)
  by_contra h
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((hp.coprime_iff_not_dvd).2 h)
  have : ((u * p + v * GaloisComparison.qq K P : ℤ) : Zb) ∈ P := by
    push_cast; exact add_mem (Ideal.mul_mem_left _ _ pP) (Ideal.mul_mem_left _ _ qP)
  rw [e, Int.cast_one] at this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem tame_th (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) (ht : Tm K P e ϑ)
    (hc : e.Coprime (GaloisComparison.qq K P)) {g τ : G} {a : ℕ} (hg : g ∈ loc K P)
    (ha : ∀ x : Zb, g • x - x ^ a ∈ P) (hτ : τ ∈ Ine P ⊓ Gal K) : ϑ (g * τ * g⁻¹) = ϑ τ ^ a := by
  haveI := hP
  obtain ⟨p, hp, pP⟩ := exists_prime_under P
  obtain ⟨N, fN, hN⟩ := ht.2.1
  obtain ⟨j, hj⟩ := (LocalLiftingRing.tm p P N hp hP pP fN).1 g a hg.1 ha τ hτ.1
  set x := g * τ * g⁻¹ * (τ ^ a)⁻¹
  have hτ1 : τ ∈ Ine P := (Subgroup.mem_inf.1 hτ).1
  have hτ2 : τ ∈ Gal K := (Subgroup.mem_inf.1 hτ).2
  have hg2 : g ∈ Gal K := (Subgroup.mem_inf.1 hg).2
  have hx : x ∈ Ine P ⊓ Gal K := Subgroup.mem_inf.2 ⟨mul_mem (LocalLiftingRing.B.conj_mem_inertia₅ hg.1 hτ1)
    (inv_mem (pow_mem hτ1 a)), mul_mem (mul_mem (mul_mem hg2 hτ2) (inv_mem hg2)) (inv_mem (pow_mem hτ2 a))⟩
  have h1 : ϑ x ^ p ^ j = 1 := by rw [← ht.1.pow hx]; exact hN _ (pow_mem hx _) hj
  have h2 : ϑ x ^ e = 1 := ht.2.2.1 x hx
  have cop : Nat.Coprime (p ^ j) e :=
    Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_left (prime_dvd_residueCard fd hP hp pP) hc.symm)
  have h3 : ϑ x = 1 := by
    rw [← pow_one (ϑ x), ← cop.gcd_eq_one]; exact pow_gcd_eq_one.2 ⟨h1, h2⟩
  have : g * τ * g⁻¹ = x * τ ^ a := by simp [x]
  rw [this, ht.1 _ hx _ (pow_mem hτ a), h3, one_mul, ht.1.pow hτ]

theorem pow_modEq {x : ℂˣ} (hx : x ^ e = 1) {a b : ℕ} (h : a ≡ b [MOD e]) : x ^ a = x ^ b := by
  rw [← Nat.mod_add_div a e, ← Nat.mod_add_div b e, show a % e = b % e from h, pow_add, pow_add,
    pow_mul, pow_mul, hx, one_pow, one_pow]

theorem qq_pow_modEq_iff (hc : e.Coprime (GaloisComparison.qq K P)) (ho : orderOf (GaloisComparison.qq K P : ZMod e) = n) {a b : ℕ} :
    GaloisComparison.qq K P ^ a ≡ GaloisComparison.qq K P ^ b [MOD e] ↔ a ≡ b [MOD n] := by
  set u := ZMod.unitOfCoprime _ hc.symm
  have hu : orderOf u = n := by rw [← orderOf_units]; exact ho
  rw [← hu, ← pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff, Units.ext_iff]
  push_cast; rfl

theorem orb_inj (hc : e.Coprime (GaloisComparison.qq K P)) (ho : orderOf (GaloisComparison.qq K P : ZMod e) = n) {g0 : G}
    (hg0 : orderOf (ϑ g0) = e) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : ϑ g0 ^ GaloisComparison.qq K P ^ a = ϑ g0 ^ GaloisComparison.qq K P ^ b) : a = b := by
  rw [pow_eq_pow_iff_modEq, hg0, qq_pow_modEq_iff hc ho] at h
  exact h.eq_of_lt_of_lt ha hb

theorem levels (hc : e.Coprime (GaloisComparison.qq K P)) (ho : orderOf (GaloisComparison.qq K P : ZMod e) = n) {g0 : G}
    (hg0 : orderOf (ϑ g0) = e) (χ : Fin n → G → ℂ)
    (hχ : Finset.univ.val.map χ = charPowerOrbit n (GaloisComparison.qq K P) ϑ) : ∃ κ : Fin n → Fin n, Function.Bijective κ ∧
      ∀ i, χ i = fun g => ((ϑ g ^ GaloisComparison.qq K P ^ (κ i).val : ℂˣ) : ℂ) := by
  have mem : ∀ i, ∃ k < n, χ i = fun g => ((ϑ g ^ GaloisComparison.qq K P ^ k : ℂˣ) : ℂ) := fun i => by
    have := Multiset.mem_map_of_mem χ (Finset.mem_univ_val i)
    rw [hχ, charPowerOrbit, Multiset.mem_map] at this
    obtain ⟨k, hk, e⟩ := this
    exact ⟨k, Multiset.mem_range.1 hk, e.symm⟩
  choose κ0 hκ0 hκ using mem
  have surj : Function.Surjective (fun i => (⟨κ0 i, hκ0 i⟩ : Fin n)) := by
    intro k
    have : (fun g => ((ϑ g ^ GaloisComparison.qq K P ^ k.val : ℂˣ) : ℂ)) ∈ Finset.univ.val.map χ := by
      rw [hχ, charPowerOrbit]; exact Multiset.mem_map_of_mem _ (Multiset.mem_range.2 k.2)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 this
    exact ⟨i, Fin.ext (orb_inj hc ho hg0 (hκ0 i) k.2 (Units.ext (congrFun ((hκ i).symm.trans hi) g0)))⟩
  exact ⟨_, ⟨Finite.injective_iff_surjective.2 surj, surj⟩, hκ⟩

theorem shift (hn : 0 < n) (κ : Fin n → Fin n) (hκ : Function.Bijective κ) :
    ∃ s : Fin n → Fin n, (∀ i, (κ (s i)).val + 1 ≡ (κ i).val [MOD n]) ∧ ∀ i j, ∃ a : ℕ, s^[a] i = j := by
  let E := Equiv.ofBijective κ hκ
  let s : Fin n → Fin n := fun i => E.symm ⟨((κ i).val + n - 1) % n, Nat.mod_lt _ hn⟩
  have hs : ∀ i, (κ (s i)).val + 1 ≡ (κ i).val [MOD n] := fun i => by
    have : κ (s i) = ⟨((κ i).val + n - 1) % n, Nat.mod_lt _ hn⟩ := E.apply_symm_apply _
    rw [this]
    calc ((κ i).val + n - 1) % n + 1 ≡ ((κ i).val + n - 1) + 1 [MOD n] := (Nat.mod_modEq _ _).add_right 1
      _ = (κ i).val + n := by omega
      _ ≡ (κ i).val [MOD n] := Nat.add_modEq_right
  have it : ∀ (a : ℕ) i, (κ (s^[a] i)).val + a ≡ (κ i).val [MOD n] := by
    intro a
    induction a with
    | zero => intro i; rfl
    | succ a ih =>
      intro i
      rw [Function.iterate_succ_apply', ← add_assoc, add_right_comm]
      exact ((hs _).add_right a).trans (ih i)
  refine ⟨s, hs, fun i j => ⟨((κ i).val + n - (κ j).val) % n, hκ.1 (Fin.ext ?_)⟩⟩
  refine Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' (((κ i).val + n - (κ j).val) % n) ?_)
    (κ _).2 (κ j).2
  refine (it _ i).trans ?_
  calc (κ i).val ≡ (κ i).val + n [MOD n] := Nat.add_modEq_right.symm
    _ = (κ j).val + ((κ i).val + n - (κ j).val) := by have := (κ j).2; omega
    _ ≡ _ [MOD n] := (Nat.mod_modEq _ _).symm.add_left _
end PolarisedDeformation.kf
end
section

open scoped Matrix
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PolarisedDeformation.kf
variable {l n : ℕ} [Fact l.Prime]

theorem int_diag {I' : Set G} (R : Rep n (Ol l)) (Y : GL (Fin n) (Ql l)) (c : Fin n → G → Ql l)
    (hY : ∀ τ ∈ I', (Y * gen R τ * Y⁻¹).val = diagonal fun j => c j τ) {g0 : G} (h0 : g0 ∈ I')
    (hd : ∀ i j, i ≠ j → 1 ≤ ‖c i g0 - c j g0‖) :
    ∃ Z : GL (Fin n) (Ol l), ∀ τ ∈ I', (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Z *
      gen R τ * (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Z)⁻¹).val =
        diagonal fun j => c j τ := by
  set Yv := Y.val
  have YG : ∀ τ ∈ I', Yv * (gen R τ).val = diagonal (fun j => c j τ) * Yv := fun τ hτ => by
    rw [← hY τ hτ]; simp [Yv, Matrix.mul_assoc]
  have row0 : ∀ j, ∃ i, Yv j i ≠ 0 := fun j => by
    by_contra! h
    exact ((Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit).ne_zero (det_eq_zero_of_row_eq_zero j h)
  choose im him using fun j => haveI : Nonempty (Fin n) := ⟨j⟩; Finite.exists_max fun i => ‖Yv j i‖
  have nz : ∀ j, Yv j (im j) ≠ 0 := fun j h => by
    obtain ⟨i, hi⟩ := row0 j
    exact hi (norm_le_zero_iff.1 ((him j i).trans (by rw [h, norm_zero])))
  set Zm : Matrix (Fin n) (Fin n) (Ql l) := diagonal (fun j => (Yv j (im j))⁻¹) * Yv
  have Zji : ∀ j i, Zm j i = (Yv j (im j))⁻¹ * Yv j i := fun j i => by simp [Zm]
  have Zle : ∀ j i, ‖Zm j i‖ ≤ 1 := fun j i => by
    rw [Zji, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (nz j)), mul_one]; exact him j i
  have Z1 : ∀ j, Zm j (im j) = 1 := fun j => by rw [Zji, inv_mul_cancel₀ (nz j)]
  have ZG : ∀ τ ∈ I', Zm * (gen R τ).val = diagonal (fun j => c j τ) * Zm := fun τ hτ => by
    simp only [Zm]
    rw [Matrix.mul_assoc, YG τ hτ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 2; funext j; ring
  have gint : ∀ τ i k, ‖(gen R τ).val i k‖ ≤ 1 := fun τ i k => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 ((R τ).val i k).2
  have cint : ∀ j, ‖c j g0‖ ≤ 1 := fun j => by
    have := congrFun (congrFun (ZG g0 h0) j) (im j)
    rw [diagonal_mul, Z1, mul_one, Matrix.mul_apply] at this
    rw [← this]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by
      rw [norm_mul]; exact mul_le_one₀ (Zle j k) (norm_nonneg _) (gint _ _ _)
  let Zo : Matrix (Fin n) (Fin n) (Ol l) := fun j i => ⟨Zm j i, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (Zle j i)⟩
  let c0 : Fin n → Ol l := fun j => ⟨c j g0, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (cint j)⟩
  have hZo : Zo.map (algebraMap (Ol l) (Ql l)) = Zm := rfl
  have inj : Function.Injective (fun M : Matrix (Fin n) (Fin n) (Ol l) => M.map (algebraMap (Ol l) (Ql l))) :=
    Matrix.map_injective (FaithfulSMul.algebraMap_injective _ _)
  have ZR : Zo * (R g0).val = diagonal c0 * Zo := inj (by
    simp only [Matrix.map_mul, hZo, diagonal_map (map_zero _)]
    exact ZG g0 h0)
  set Zb := Zo.map (residue (Ol l))
  have ZbR : Zb * (red R g0).val = diagonal (fun j => residue (Ol l) (c0 j)) * Zb := by
    have := congrArg (·.map (residue (Ol l))) ZR
    simp only [Matrix.map_mul, diagonal_map (map_zero _)] at this
    exact this
  have cinj : Function.Injective fun j => residue (Ol l) (c0 j) := fun i j h => by
    by_contra hij
    have := LocalLiftingRing.res_eq_zero.1 (by rw [map_sub, sub_eq_zero]; exact h : residue (Ol l) (c0 i - c0 j) = 0)
    exact absurd (hd i j hij) (not_le.2 this)
  have li : LinearIndependent (kl l) Zb.row := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' ((red R g0).val)ᵀ) _ cinj _
      fun j => ⟨?_, fun h => ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, mulVec_transpose]
      funext k
      have := congrFun (congrFun ZbR j) k
      rw [diagonal_mul, Matrix.mul_apply] at this
      simp only [Matrix.row, vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
      exact this
    · have e : Zo j (im j) = 1 := Subtype.ext (Z1 j)
      have := congrFun h (im j)
      simp only [Matrix.row, Zb, Matrix.map_apply, e, map_one, Pi.zero_apply] at this
      exact one_ne_zero this
  have uZb : IsUnit Zb := Matrix.linearIndependent_rows_iff_isUnit.1 li
  have uZo : IsUnit Zo := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 uZb).ne_zero)
  refine ⟨uZo.unit, fun τ hτ => ?_⟩
  have e1 : (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) uZo.unit).val = Zm := rfl
  rw [Units.val_mul, Units.val_mul, e1, ZG τ hτ, Matrix.mul_assoc, ← e1, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.mul_one]
end PolarisedDeformation.kf
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
section
variable {K F : Fld} [NumberField K] [NumberField F] {n : ℕ}
def BXa (π : Cusp K (Fin n)) (A : Cusp F (Fin n)) : Prop :=
  IsUnitaryConjSelfDual A ∧ IsWeakBaseChangeOf π A ∧ ∀ φ, A.inf (rsC F φ) = π.inf (rsC K φ)
variable (F) in
def HasTypedTransfer (π : Cusp K (Fin n)) (D : Set (Ideal Zb)) : Prop := ∃ A : Cusp F (Fin n), BXa π A ∧
  (∀ P, Sph π P → Sph A P) ∧ ∀ P ∈ D, IsSupercuspidalAt₂ A P ∧ ∃ Y, IsPotentiallyPrincipalSeries A P Y
end
def IsSplitChainField (K F : Fld) (D : Set (Ideal Zb)) : Prop := Fd F ∧ K ≤ F ∧ ∀ P ∈ D, loc K P ≤ Gal F
def BSeed {K : Fld} [NumberField K] {n : ℕ} (π₀ : Cusp K (Fin n)) (D : Set (Ideal Zb)) : Prop :=
  ∀ (K' F : Fld) [NumberField K'] [NumberField F] (π : Cusp K' (Fin n)), FieldTower₃ K K' → K' ≤ F → IsSplitChainField K F D →
    π.Unitary → IsWeakBaseChangeOf π₀ π → HasTypedTransfer F π D
variable {l : ℕ} [Fact l.Prime]
def CyclotomicImageCondition {m : ℕ} (c : ℕ) (F : Fld) (r : Rep m (Ol l)) : Prop := ImageBigOrPrimeToEll F (red r) ∧
  Irr (Gal F ⊓ Gal (cyc l)) (red r) ∧ (l ∣ c → TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal F ⊓ Gal (cyc l) : Subgroup G)))
structure Pk (m k : ℕ) : Prop where
  pm : m.Prime
  pk : k.Prime
  m2 : m ≠ 2
  k2 : k ≠ 2
  km : k ≠ m
structure TypePlaceRepresentatives (m h : ℕ) (K F : Fld) (T : Finset (Ideal Zb)) (ix : Ideal Zb → Fin 3) (q t : Fin 3 → ℕ)
    (S : Finset ℕ) : Prop where
  reps : GreenbergWilesCohomology.Reps (kp K) T
  sur : ∀ i, ∃ P ∈ T, ix P = i
  mem : ∀ P ∈ T, (q (ix P) : Zb) ∈ P
  dec : ∀ i, ∀ P : Ideal Zb, P.IsMaximal → (q i : Zb) ∈ P → Dec P ≤ Gal F
  pr : ∀ i, (q i).Prime ∧ (t i).Prime ∧ PrimeOrderBound m < t i ∧ m < t i ∧ q i ≡ 1 [MOD 4 * m ^ 2] ∧
    m.factorial * (t i * (h + 1)) + 1 < q i ∧ q i ∉ S
  inj : Function.Injective (Sum.elim q t)
  small : ∀ p : ℕ, p.Prime → (p ≤ m.factorial * (h + 1) + 1 ∨ ¬ UnramIn p F) → p ∈ S
  om : ∀ Ω : Fld, FiniteDimensional ℚ Ω → F ≤ Ω → F.relfinrank Ω ≤ m.factorial →
    (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → Ine P' ⊓ Gal F ≤ Gal Ω) → ∀ P ∈ T, loc F P ≤ Gal Ω

namespace B
def Tw : Prop := ∀ K K₁ F : Fld, Fd K → Fd F → K ≤ F → FieldTower₃ K K₁ → FieldTower₃ F (K₁ ⊔ F) ∧ Fd (K₁ ⊔ F) ∧
  ∀ X, F ≤ X → FiniteDimensional ℚ X → GalOver K X → LinearlyDisjointFromGalois K K₁ X → LinearlyDisjointFromGalois F (K₁ ⊔ F) X
def Clz : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (P₁ : Ideal Zb) (σ : ℂ ≃+* ℂ),
  Rg π → Spl K P₁ → IsSupercuspidalAt₂ π P₁ → ∃ π' : Cusp K (Fin n), IsUnitaryConjSelfDual π' ∧ Act σ π π' ∧
    (∀ φ, π'.inf φ = π.inf (σ.symm.toRingHom.comp φ)) ∧ ∀ P, Spl K P → IsSupercuspidalAt₂ π P → IsSupercuspidalAt₂ π' P
def PotentiallySphericalType : Prop := ∀ (l n e : ℕ) [Fact l.Prime] (F L : Fld) [NumberField F] [NumberField L] ι
  (A : Cusp F (Fin n)) (A' : Cusp L (Fin n)) (R : Rep n (Ol l)) (P P' : Ideal Zb) ϑ, Rg A →
  IsAttachedIntegerExponent A ι (hf n) R → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen R) → Spl F P' → IsSupercuspidalAt₂ A P' → (l : Zb) ∉ P' → Far P P' →
  P.IsMaximal → (l : Zb) ∉ P → Spl F P → e.Prime → Tm F P e ϑ → e.Coprime (GaloisComparison.qq F P) →
  orderOf (GaloisComparison.qq F P : ZMod e) = n → InT ι F P R (charPowerOrbit n (GaloisComparison.qq F P) ϑ) → FieldTower₃ F L → A'.Unitary →
  IsWeakBaseChangeOf A A' → Sph A' P → IsDepthZeroSupercuspidalType A P e ϑ
def TypesTransfer : Prop := ∀ (n u : ℕ) (K F : Fld) [NumberField K] [NumberField F] (π : Cusp K (Fin n))
  (A : Cusp F (Fin n)) D, IsSplitPlaceSetAwayFromEll 1 K D → Two D ∅ → IsSplitChainField K F D → Rg π → HasArithmeticProgressionWeights π u → (∀ P ∈ D, HasLargePrimeOrderType π 1 P) → 0 < u →
  BXa π A → (∀ P, Sph π P → ¬ Spl F P → Sph A P) → (∀ P ∈ D, IsSupercuspidalAt₂ A P ∧ ∃ Y, IsPotentiallyPrincipalSeries A P Y) →
  Rg A ∧ HasArithmeticProgressionWeights A u ∧ ∀ P ∈ D, ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType A P e ϑ
def TowerDescent₃ : Prop := ∀ (n u : ℕ) (K F L : Fld) [NumberField K] [NumberField F] [NumberField L]
  (π : Cusp K (Fin n)) (A' : Cusp L (Fin n)) D D', IsSplitPlaceSetAwayFromEll 1 K D → Two D ∅ → IsSplitPlaceSetAwayFromEll 1 K D' →
  IsSplitChainField K F (D ∪ D') → Rg π → HasArithmeticProgressionWeights π u → (∀ P ∈ D ∪ D', HasLargePrimeOrderType π 1 P) → 0 < u → FieldTower₃ F L → (∀ P ∈ D, loc F P ≤ Gal L) → BXa π A' →
  (∀ P ∈ D, ∃ g ∈ Gal (kp F), IsSupercuspidalAt₂ A' (g • P) ∧ ∃ Y, IsPotentiallyPrincipalSeries A' (g • P) Y) → (∀ P ∈ D', P ∉ D → Sph A' P) →
  (∀ P, Sph π P → ¬ Spl F P → Sph A' P) →
  ∃ A : Cusp F (Fin n), BXa π A ∧ IsWeakBaseChangeOf A A' ∧ (∀ P, Sph π P → Sph A' P → Sph A P) ∧
    ∀ P ∈ D ∪ D', IsSupercuspidalAt₂ A P ∧ ∃ Y, IsPotentiallyPrincipalSeries A P Y
def Up : Prop := ∀ (n : ℕ) (K K₁ F F₁ : Fld) [NumberField K] [NumberField K₁] [NumberField F] [NumberField F₁]
  (π : Cusp K (Fin n)) (π₁ : Cusp K₁ (Fin n)) (A : Cusp F (Fin n)) (P₁ : Ideal Zb), Fd F → K ≤ K₁ →
  K₁ ≤ F₁ → FieldTower₃ F F₁ → π.Unitary → π₁.Unitary → IsWeakBaseChangeOf π π₁ →
  (∀ φ, π₁.inf (rsC K₁ φ) = π.inf (rsC K φ)) → BXa π A → IsSupercuspidalAt₂ A P₁ → loc F P₁ ≤ Gal F₁ →
  ∃ A₁ : Cusp F₁ (Fin n), BXa π₁ A₁ ∧ IsWeakBaseChangeOf A A₁
def Dn : Prop := ∀ (n : ℕ) (K K₁ F : Fld) [NumberField K] [NumberField K₁] [NumberField F]
  (π : Cusp K (Fin n)) (π₁ : Cusp K₁ (Fin n)) (A : Cusp F (Fin n)), K₁ ≤ F → IsWeakBaseChangeOf π π₁ →
  (∀ φ, π₁.inf (rsC K₁ φ) = π.inf (rsC K φ)) → (BXa π₁ A ↔ BXa π A)
def Act' : Prop := ∀ (n u : ℕ) (K F : Fld) [NumberField K] [NumberField F] (x y : Cusp K (Fin n)) D
  (σ : ℂ ≃+* ℂ), IsSplitPlaceSetAwayFromEll 1 K D → Two D ∅ → IsSplitChainField K F D → IsTypedIwahoriForm x u 1 D ∅ → IsTypedIwahoriForm y u 1 D ∅ → 0 < u → Act σ x y →
  HasTypedTransfer F x D → HasTypedTransfer F y D
def HarrisStepSingleFactor : Prop := ∀ (l m k ua ub : ℕ) [Fact l.Prime] (K F : Fld) [NumberField K] [NumberField F] ι
  (πa πb : Cusp K (Fin m)) (ra rb : Rep m (Ol l)) D, Pk m k →
  ((ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → IsSplitChainField K F D →
  IsTypedIwahoriForm πa ua l D ∅ → IsTypedIwahoriForm πb ub l D ∅ → IsAttachedIntegerExponent πa ι (hf m) ra → IsAttachedIntegerExponent πb ι (hf m) rb →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) → Iso (Gal K) (red ra) (red rb) →
  CyclotomicImageCondition (2 * (m * k)) K ra → CyclotomicImageCondition (2 * (m * k)) F ra → HasTypedTransfer F πb D → HasTypedTransfer F πa D
def Trn : Prop := ∀ m k : ℕ, Pk m k → ∃ C : ℕ, ∀ (l u : ℕ) [Fact l.Prime] (K F : Fld) [NumberField K]
  [NumberField F] ι (πa πb : Cusp K (Fin m)) (ra rb : Rep m (Ol l)) D U, (u = 1 ∨ u = m * k) →
  Lrg C l F → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → IsSplitChainField K F D →
  (∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * k) ≡ 1 [MOD l]) → IsSplitPlaceSetAwayFromEll l K U → Disjoint D U → IsTypedIwahoriForm πa u l D U →
  IsTypedIwahoriForm πb u l D ∅ → IsAttachedIntegerExponent πa ι (hf m) ra → IsAttachedIntegerExponent πb ι (hf m) rb → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) → Iso (Gal K) (red ra) (red rb) → CyclotomicImageCondition 1 F ra → HasTypedTransfer F πb D →
  ∃ A : Cusp F (Fin m), BXa πa A ∧ (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A P) ∧
    ∀ P ∈ D, IsSupercuspidalAt₂ A P ∧ ∃ Y, IsPotentiallyPrincipalSeries A P Y
def Move : Prop := ∀ m k : ℕ, Pk m k → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K F : Fld) [NumberField K]
  [NumberField F] ι (πa πb : Cusp K (Fin m)) (ra rb : Rep m (Ol l)) (D Da Db : Set (Ideal Zb)),
  Lrg C l F → IsDivisionPlaceSet l m K D → (∀ P ∈ D, (k : Zb) ∉ P) → IsSplitChainField K F (D ∪ Da ∪ Db) →
  (∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * k) ≡ 1 [MOD l]) → IsSplitPlaceSetAwayFromEll l K Da → IsSplitPlaceSetAwayFromEll l K Db → Disjoint D (Da ∪ Db) →
  IsTypedIwahoriForm πa 1 1 (D ∪ Da) ∅ → IsTypedIwahoriForm πb 1 1 (D ∪ Db) ∅ → (∀ P ∈ D, HasLargePrimeOrderType πa l P ∧ HasLargePrimeOrderType πb l P) →
  IsAttachedIntegerExponent πa ι (hf m) ra → IsAttachedIntegerExponent πb ι (hf m) rb → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb) →
  Iso (Gal K) (red ra) (red rb) → HasTypedTransfer F πb (D ∪ Db) → HasTypedTransfer F πa (D ∪ Da)
def Link : Prop := ∀ (l m k : ℕ) [Fact l.Prime] (K F : Fld) [NumberField K] [NumberField F]
  (ι : Ql l ≃+* ℂ) T ix q t S (θ : Ideal Zb → G → ℂˣ) (x y : Cusp K (Fin m)), Pk m k → Fd K → Fd F →
  K ≤ F → TypePlaceRepresentatives m (m * k) K F T ix q t S → IsWeightZeroTypedForm T (fun P => t (ix P)) θ x → IsWeightZeroTypedForm T (fun P => t (ix P)) θ y →
  HasCongruentHeckePolynomials ι x y → HasTypedTransfer F y {P | ¬ GreenbergWilesCohomology.Out (kp K) T P} → HasTypedTransfer F x {P | ¬ GreenbergWilesCohomology.Out (kp K) T P}
def AuxiliaryPlaceExists₂ : Prop := ∀ m : ℕ, ∃ C₀ : ℕ, ∀ (t b : ℕ) [Fact t.Prime] (K N : Fld) ι (S : Finset ℕ)
  (r : Fin 2 → Rep m (Ol t)) (P : Ideal Zb) (s : ℕ), m.Prime → m ≠ 2 → C₀ < t → t ∉ S → K ≤ N →
  FiniteDimensional ℚ N → GalOver ⊥ N →
  (∀ P' : Ideal Zb, P'.IsMaximal → (t : Zb) ∈ P' → Dec P' ≤ Gal N) →
  (∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ m.factorial →
    (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → Ine P' ⊓ Gal K ≤ Gal Ω) → Ω ≤ N) →
  (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → ∃ e' : ℕ, e'.Coprime m.factorial ∧
    ∀ g ∈ Ine P' ⊓ Gal K, (t : Zb) ∉ P' → ∀ i, red (r i) g ^ e' = 1) → t ≡ 1 [MOD m] →
  (∀ i, IsRep (Gal K) (r i) ∧ Im K (red (r i)) ∧ TyG ι K P (r i) s ∧
    ∀ P' : Ideal Zb, P'.IsMaximal → (t : Zb) ∈ P' → PadicHodge.D.cris m t K P' (r i) ∧
      PadicHodge.D.dR m t K P' (r i) fun _ => (Multiset.range m).map fun j : ℕ => (j : ℤ)) →
  ∀ B : Finset ℕ, ∃ (w : Ideal Zb) (q : ℕ) (φ : G), w.IsMaximal ∧ q.Prime ∧ q ∉ B ∧ b < q ∧
    (q : Zb) ∈ w ∧ Dec w ≤ Gal N ∧ IsFrob ⊥ w φ ∧ orderOf (q : ZMod t) = m ∧
    ∀ i, Unram K w (red (r i)) → ∃ c : kl t, (red (r i) φ).val.charpoly = X ^ m - C c
def Core : Prop := ∀ (m k : ℕ) (K F : Fld) [NumberField K] [NumberField F] (πa πb : Cusp K (Fin m)) D,
  Pk m k → IsDivisionPlaceSet 1 m K D → (∀ P ∈ D, (k : Zb) ∉ P) → IsSplitChainField K F D → IsTypedIwahoriForm πa 1 1 D ∅ → IsTypedIwahoriForm πb 1 1 D ∅ →
  (∃ P ∈ D, HaveTypesOfSameOrder πa πb P) → HasTypedTransfer F πb D → HasTypedTransfer F πa D
def Main : Prop := ∀ (m k : ℕ) (K₀ K F : Fld) [NumberField K₀] [NumberField K] [NumberField F]
  (π₀ : Cusp K₀ (Fin m)) (τ : Cusp K (Fin m)) D U, Pk m k → Fd K₀ → FieldTower₃ K₀ K → W0 π₀ → IsDivisionPlaceSet 1 m K D →
  (∀ P ∈ D, (k : Zb) ∉ P) → IsSplitChainField K F D → (∀ P ∈ D, loc K₀ P ≤ Gal K ∧ HasLargePrimeOrderType π₀ 1 P) → BSeed π₀ D →
  (∃ P ∈ D, HaveTypesOfSameOrder π₀ τ P) → IsPotentiallySphericalOutside π₀ D → IsSplitPlaceSetAwayFromEll 1 K U → Disjoint D U → IsTypedIwahoriForm τ (m * k) 1 D U →
  ∃ A : Cusp F (Fin m), BXa τ A ∧ (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A P) ∧
    ∀ P ∈ D, IsSupercuspidalAt₂ A P ∧ ∃ Y, IsPotentiallyPrincipalSeries A P Y
def Seed : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] (T : Finset (Ideal Zb)) (s : Ideal Zb → ℕ)
  (θ : Ideal Zb → G → ℂˣ), m.Prime → m ≠ 2 → Fd K → GreenbergWilesCohomology.Reps (kp K) T → T.Nonempty →
  (∀ P ∈ T, Dec P ≤ Gal K ∧ (s P).Prime ∧ Tm K P (s P) (θ P) ∧ (s P).Coprime (GaloisComparison.qq K P) ∧
    orderOf (GaloisComparison.qq K P : ZMod (s P)) = m) →
  ∃ π₀ : Cusp K (Fin m), W0 π₀ ∧ (∀ P ∈ T, IsDepthZeroSupercuspidalType π₀ P (s P) (θ P)) ∧
    BSeed π₀ {P | ¬ GreenbergWilesCohomology.Out (kp K) T P} ∧ IsPotentiallySphericalOutside π₀ {P | ¬ GreenbergWilesCohomology.Out (kp K) T P}
end B
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
def L2r : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π' : AutomorphicRepresentationsGL.Cusp K (Fin a)) R' D (Y : TameTypeData l a) (T₁ : Finset (Ideal Zb)), Known K ι π' R' D → Two D ∅ → Lrg C l K →
  Y.Ok K D (red R') → Big K (red R') → (∀ P ∈ D, DivAt True K P R' R') → GreenbergWilesCohomology.Reps (kp K) T₁ →
  (∀ P ∈ T₁, (l : Zb) ∈ P) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ GreenbergWilesCohomology.Out (kp K) T₁ P) →
  (∀ (b : Bool) R, Tgt K R R' (D ∪ Y.U K) →
    (∀ P, (P ∈ T₁ ∨ P ∈ Y.T) → Y.S K b P R) →
    (b → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) →
    ∃ π, Out ι π' π R D (Y.U K) ∅ ∧ Y.Lev ι b π) ∧
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), IsLift E (Gal K) (red R') (maximalIdeal A.R) r →
      Pol (kp K) K (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ Y.U K → (l : Zb) ∉ P → Unram K P r) →
      (∀ P, (P ∈ T₁ ∨ P ∈ Y.T) → Lim (loc K P) (red R') A r (Y.S K false P)) →
      ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i)

namespace mk1

section tr
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {n : ℕ}

lemma aeval_mapM {B : Type} [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) (Q : A[X]) :
    aeval (M.map f) (Q.map f) = (aeval M Q).map f := by
  have e := Polynomial.hom_eval₂ Q (algebraMap A (Matrix (Fin n) (Fin n) A)) (f.mapMatrix) M
  simp only [aeval_def, eval₂_map]
  change _ = f.mapMatrix (eval₂ _ M Q)
  rw [e]
  congr 1
  ext a i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma tr_dom [IsDomain A] (M : Matrix (Fin n) (Fin n) A) (Q : A[X]) (hQ : Q.Monic)
    (hc : ∀ i, IsIntegral O (Q.coeff i)) (u v : A) (uv : v * u = 1) (hv : IsIntegral O v) (e : ℕ) (he : 0 < e)
    (hM : aeval (u • M ^ e) Q = 0) : IsIntegral O M.trace := by
  let F := AlgebraicClosure (FractionRing A)
  let f : A →+* F := algebraMap A F
  have fi : Function.Injective f := by
    refine (FaithfulSMul.algebraMap_injective (FractionRing A) F).comp (IsFractionRing.injective A _)
  let _ : Algebra O F := (f.comp (algebraMap O A)).toAlgebra
  let f' : A →ₐ[O] F := { f with commutes' := fun _ => rfl }
  have hf' : ∀ x, f' x = f x := fun _ => rfl
  let M' : Matrix (Fin n) (Fin n) F := M.map f
  let Q' : F[X] := Q.map f
  have hM' : aeval ((f u) • M' ^ e) Q' = 0 := by
    have e1 : (f u) • M' ^ e = (u • M ^ e).map f := by
      have : (M ^ e).map f = M' ^ e := by
        have := map_pow f.mapMatrix M e
        simpa using this
      rw [← this]
      ext i j
      simp
    rw [e1, aeval_mapM, hM]; simp
  let S := integralClosure O F
  have hQ' : Q'.Monic := hQ.map f
  have hl : Q' ∈ Polynomial.lifts (algebraMap S F) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
    ⟨⟨Q'.coeff i, by
      rw [coeff_map, ← hf']; exact (hc i).map f'⟩, rfl⟩
  obtain ⟨q, eq, -, mq⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hQ'
  have root : ∀ μ ∈ M'.charpoly.roots, IsIntegral O μ := fun μ hμ => by
    have sp : μ ∈ spectrum F M' := Matrix.mem_spectrum_iff_isRoot_charpoly.2 ((mem_roots'.1 hμ).2)
    have s1 := spectrum.subset_polynomial_aeval M' (C (f u) * Polynomial.X ^ e) ⟨μ, sp, rfl⟩
    have e1 : aeval M' (C (f u) * Polynomial.X ^ e) = (f u) • M' ^ e := by
      simp [Algebra.smul_def]
    rw [e1] at s1
    set x := eval μ (C (f u) * Polynomial.X ^ e) with hx
    have s2 := spectrum.subset_polynomial_aeval _ Q' ⟨x, s1, rfl⟩
    rw [hM'] at s2
    have z : Q'.eval x = 0 := by
      by_contra h
      apply s2
      simpa [spectrum.mem_resolventSet_iff] using (IsUnit.mk0 _ h).map (algebraMap F (Matrix (Fin n) (Fin n) F))
    have i1 : IsIntegral S x := ⟨q, mq, by
      rw [← eval_map, eq]; exact z⟩
    have i2 : IsIntegral O x := isIntegral_trans x i1
    have i3 : IsIntegral O (f v) := by rw [← hf']; exact hv.map f'
    have e2 : f v * x = μ ^ e := by
      have : f v * f u = 1 := by rw [← map_mul, uv, map_one]
      simp only [hx, eval_mul, eval_C, eval_pow, eval_X]
      rw [← mul_assoc, this, one_mul]
    have i4 : IsIntegral O (μ ^ e) := e2 ▸ i3.mul i2
    exact IsIntegral.of_pow he i4
  have t : f' M.trace = M'.trace := by
    simp [hf', Matrix.trace, M', map_sum]
  have : IsIntegral O (f' M.trace) := by
    rw [t, Matrix.trace_eq_sum_roots_charpoly]
    exact IsIntegral.multiset_sum root
  exact (isIntegral_algHom_iff f' fi).1 this

theorem tr_int [IsNoetherianRing A] (M : Matrix (Fin n) (Fin n) A) (Q : A[X]) (hQ : Q.Monic)
    (hc : ∀ i, IsIntegral O (Q.coeff i)) (u v : A) (uv : v * u = 1) (hv : IsIntegral O v) (e : ℕ) (he : 0 < e)
    (hM : aeval (u • M ^ e) Q = 0) : IsIntegral O M.trace := by
  have fin := (minimalPrimes.finite_of_isNoetherianRing A)
  have key : ∀ p ∈ minimalPrimes A, ∃ f : O[X], f.Monic ∧ aeval M.trace f ∈ p := fun p hp => by
    have : p.IsPrime := hp.1.1
    let mk : A →ₐ[O] A ⧸ p := Ideal.Quotient.mkₐ O p
    have i := tr_dom (O := O) (M.map mk) (Q.map (mk : A →+* A ⧸ p)) (hQ.map _)
      (fun i => by rw [coeff_map]; exact (hc i).map mk) (mk u) (mk v) (by rw [← map_mul, uv, map_one]) (hv.map mk) e he (by
        have := aeval_mapM (mk : A →+* A ⧸ p) (u • M ^ e) Q
        rw [hM] at this
        have e1 : mk u • (M.map mk) ^ e = (u • M ^ e).map (mk : A →+* A ⧸ p) := by
          have : (M ^ e).map mk = (M.map mk) ^ e := by
            have := map_pow (mk : A →+* A ⧸ p).mapMatrix M e
            simpa using this
          rw [← this]
          ext i j
          simp
        rw [e1]
        simpa using this)
    obtain ⟨f, mf, ef⟩ := i
    refine ⟨f, mf, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    have t : (M.map mk).trace = mk M.trace := by simp [Matrix.trace, map_sum]
    rw [t] at ef
    have := aeval_algHom_apply mk M.trace f
    change mk _ = 0
    rw [← this, aeval_def]
    exact ef
  choose! f mf hf using key
  let F : O[X] := ∏ p ∈ fin.toFinset, f p
  have mF : F.Monic := monic_prod_of_monic _ _ fun p hp => mf p (fin.mem_toFinset.1 hp)
  have nil : aeval M.trace F ∈ nilradical A := by
    change _ ∈ Ideal.radical ⊥
    rw [← Ideal.sInf_minimalPrimes]
    refine Ideal.mem_sInf.2 fun p hp => ?_
    have hp' : p ∈ minimalPrimes A := hp
    have : aeval M.trace (f p) ∣ aeval M.trace F := by
      simp only [F, map_prod]
      exact Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 hp')
    exact Ideal.mem_of_dvd _ this (hf p hp')
  obtain ⟨N, hN⟩ := nil
  exact ⟨F ^ N, mF.pow N, by rw [← aeval_def, map_pow, hN]⟩
end tr

theorem multiset_monoidHom_eq_of_sum_eq {M L : Type} [Monoid M] [Field L] [CharZero L] {n : ℕ} (f g : Fin n → M →* L)
    (h : ∀ x, ∑ i, f i x = ∑ i, g i x) : Finset.univ.val.map f = Finset.univ.val.map g := by
  let v : (M →* L) →₀ L := ∑ i, Finsupp.single (f i) 1 - ∑ i, Finsupp.single (g i) 1
  have li := linearIndependent_monoidHom M L
  have z : Finsupp.linearCombination L (fun φ : M →* L => (φ : M → L)) v = 0 := by
    funext x
    simp [v, map_sub, map_sum, Finsupp.linearCombination_single, h x]
  have v0 : v = 0 := (linearIndependent_iff.1 li) v z
  refine Multiset.ext.2 fun φ => ?_
  have c : ∀ u : Fin n → M →* L, (∑ i, Finsupp.single (u i) (1 : L)) φ =
      ((Finset.univ.val.map u).count φ : L) := fun u => by
    rw [Multiset.count_map, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_boole]
    simp only [Finset.card, Finset.filter_val, eq_comm]
  have := DFunLike.congr_fun v0 φ
  simp only [v, Finsupp.coe_sub, Pi.sub_apply, c, Finsupp.coe_zero, Pi.zero_apply] at this
  exact_mod_cast sub_eq_zero.1 this

theorem diag_of_tr {F : Type} [Field F] [CharZero F] {n N : ℕ} (n1 : 1 ≤ n) (hN : 0 < N) (X : GL (Fin n) F)
    (c : Fin n → F) (ci : Function.Injective c) (cN : ∀ j, c j ^ N = 1) (hX : X ^ N = 1)
    (ht : ∀ t : ℕ, ((X ^ t).val).trace = ∑ j, c j ^ t) :
    ∃ Z : GL (Fin n) F, (Z * X * Z⁻¹).val = Matrix.diagonal c := by
  have lin : ∀ p : F[X], (aeval X.val p).trace = ∑ j, p.eval (c j) := fun p => by
    simp only [aeval_eq_sum_range, Matrix.trace_sum, Matrix.trace_smul, eval_eq_sum_range, ← Units.val_pow_eq_pow_val, ht]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  refine LarsenPink.galois_exists_conj_diagonal_of_distinct_roots n1 X c ci fun j => ?_
  by_contra hr
  have hs : c j ∉ spectrum F X.val := fun h => hr (Matrix.mem_spectrum_iff_isRoot_charpoly.1 h)
  have hu : IsUnit (algebraMap F (Matrix (Fin n) (Fin n) F) (c j) - X.val) := by
    simpa [spectrum.mem_iff] using hs
  obtain ⟨f, hf⟩ : (Polynomial.X - C (c j)) ∣ (Polynomial.X ^ N - 1 : F[X]) :=
    dvd_iff_isRoot.2 (by simp [cN j])
  have e1 : aeval X.val (Polynomial.X ^ N - 1 : F[X]) = 0 := by
    have : X.val ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, hX]; rfl
    simp [this]
  have e2 : (algebraMap F _ (c j) - X.val) * aeval X.val f = 0 := by
    rw [hf, map_mul] at e1
    have : aeval X.val (Polynomial.X - C (c j)) = -(algebraMap F _ (c j) - X.val) := by simp
    rw [this, neg_mul, neg_eq_zero] at e1
    exact e1
  have e3 : aeval X.val f = 0 := (hu.mul_right_eq_zero).1 e2
  have e4 := lin f
  rw [e3, Matrix.trace_zero] at e4
  have e5 : ∀ i, i ≠ j → f.eval (c i) = 0 := fun i hi => by
    have := congrArg (eval (c i)) hf
    simp only [eval_sub, eval_pow, eval_X, eval_one, cN i, sub_self, eval_mul, eval_C, zero_eq_mul] at this
    rcases this with h | h
    · exact (hi (ci (sub_eq_zero.1 h))).elim
    · exact h
  rw [Finset.sum_eq_single j (fun i _ hi => e5 i hi) (by simp)] at e4
  have e6 : (N : F) * c j ^ (N - 1) = f.eval (c j) := by
    have := congrArg (fun p => eval (c j) (derivative p)) hf
    simpa [derivative_mul, derivative_X_pow] using this
  rw [← e4] at e6
  have c0 : c j ≠ 0 := fun h => by
    have := cN j
    rw [h, zero_pow hN.ne'] at this
    exact zero_ne_one this
  rcases mul_eq_zero.1 e6 with h | h
  · exact hN.ne' (by exact_mod_cast h)
  · exact c0 (eq_zero_of_pow_eq_zero h)

end mk1
end PolarisedDeformation
end
end
section
open NumberField
open scoped Classical
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem large_factor {m q b : ℕ} (hm : m.Prime) (hq : 1 < q) (h : q ≡ 1 [MOD m ^ 2 * b.factorial]) :
    ∃ s : ℕ, s.Prime ∧ b < s ∧ s.Coprime q ∧ orderOf (q : ZMod s) = m := by
  set Nn := ∑ i ∈ Finset.range m, q ^ i with hNn
  have h2 : q ≡ 1 [MOD m ^ 2] := h.of_mul_right _
  have e1 : Nn ≡ m [MOD m ^ 2] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have : (q : ZMod (m ^ 2)) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
      simpa using this
    simp [hNn, this]
  have lt : m < Nn := by
    have : ∑ i ∈ Finset.range m, 1 < ∑ i ∈ Finset.range m, q ^ i := by
      refine Finset.sum_lt_sum (fun i _ => Nat.one_le_pow _ _ (by omega)) ⟨1, ?_, by simpa using hq⟩
      simpa using hm.one_lt
    simpa using this
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' lt.le).1 e1.symm
  have hNa : Nn = m * (1 + m * a) := by
    have : Nn = m + m ^ 2 * a := by omega
    rw [this]; ring
  have a0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · simp at hNa; omega
    · exact h0
  have t1 : 1 + m * a ≠ 1 := by
    have := Nat.mul_pos hm.pos a0; omega
  set s := (1 + m * a).minFac with hs
  have sp : s.Prime := Nat.minFac_prime t1
  have sd : s ∣ 1 + m * a := Nat.minFac_dvd _
  have sm : s ≠ m := fun e => by
    rw [e] at sd
    have : m ∣ 1 := (Nat.dvd_add_left (Dvd.intro _ rfl)).1 sd
    exact hm.one_lt.ne' (Nat.dvd_one.1 this)
  have := Fact.mk sp
  set x := (q : ZMod s) with hx
  have s0 : (∑ i ∈ Finset.range m, x ^ i) = 0 := by
    have : ((Nn : ℕ) : ZMod s) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, hNa]; exact sd.mul_left _
    simpa [hNn, hx] using this
  have xm : x ^ m = 1 := by
    have := geom_sum_mul x m
    rw [s0, zero_mul] at this
    exact (sub_eq_zero.1 this.symm)
  have x1 : x ≠ 1 := fun e => by
    rw [e] at s0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at s0
    exact sm ((Nat.prime_dvd_prime_iff_eq sp hm).1 ((ZMod.natCast_eq_zero_iff _ _).1 s0))
  refine ⟨s, sp, ?_, ?_, ?_⟩
  · by_contra c
    have d1 : s ∣ b.factorial := (sp.dvd_factorial).2 (by omega)
    have : (q : ZMod s) = 1 := by
      have e := (Nat.modEq_iff_dvd' hq.le).1 h.symm
      have d2 : s ∣ q - 1 := (d1.mul_left _).trans e
      have : ((q - 1 : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d2
      rw [Nat.cast_sub hq.le] at this
      simpa [sub_eq_zero] using this
    exact x1 this
  · refine (Nat.Prime.coprime_iff_not_dvd sp).2 fun d => ?_
    have : x = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
    rw [this, zero_pow hm.ne_zero] at xm
    exact zero_ne_one xm
  · have := Fact.mk hm
    exact orderOf_eq_prime xm x1

theorem not_cop {P : Ideal Zb} (hP : P.IsMaximal) {a b : ℕ} (co : a.Coprime b) (ha : (a : Zb) ∈ P) (hb : (b : Zb) ∈ P) :
    False := by
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 co
  have e' := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e'
  have : (1 : Zb) ∈ P := e' ▸ P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hb)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem split_prime (hc : Chebotarev) (k : Fld) (fk : FiniteDimensional ℚ k) {M : ℕ} (hM : 0 < M) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) : ∃ (P : Ideal Zb) (p : ℕ), P.IsMaximal ∧ p.Prime ∧ (p : Zb) ∈ P ∧ p ∉ B ∧
      ∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → Dec P' ≤ Gal k ∧ GaloisComparison.qq k P' ≡ 1 [MOD M] := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have f0 : FiniteDimensional ℚ ↥(k ⊔ AutomorphyLiftingStatement.cyc M) := fd_sup fk (fd_cyc hM)
  obtain ⟨N, fN, le, nml, -⟩ := exists_normal' f0
  obtain ⟨P, hP, hB', hI, φ, hF, hg⟩ := hc ⊥ N fN (nml.over bot_le) 1 (Gal_bot _) (B ∪ M.primeFactors)
    (fun p m => by
      rcases Finset.mem_union.1 m with m | m
      · exact hB p m
      · exact Nat.prime_of_mem_primeFactors m)
  have := hP
  obtain ⟨p, pp, pP⟩ := exists_prime_under P
  have hφ : φ ∈ Gal N := by simpa using inv_mem hg
  have hD : Dec P ≤ Gal N := dec_le fN hP (fun g h => hI ⟨h, Gal_bot g⟩) hF hφ
  have pB : p ∉ B ∪ M.primeFactors := fun m => hB' p m pP
  have co : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd pp).2 fun d =>
    pB (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨pp, d, hM.ne'⟩))
  haveI : NumberField k := { to_finiteDimensional := fk }
  refine ⟨P, p, hP, pp, pP, fun m => pB (Finset.mem_union_left _ m), fun P' hP' h' => ?_⟩
  have := hP'
  have hD' := dec_all nml pp hP pP hD P' hP' h'
  have hk : Dec P' ≤ Gal k := hD'.trans (Gal_anti (le_sup_left.trans le))
  have hcy : Dec P' ≤ Gal (AutomorphyLiftingStatement.cyc M) := hD'.trans (Gal_anti (le_sup_right.trans le))
  have out : ClassFieldsTheory.R.Out M P' := fun e => not_cop hP' co h' e
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob k P'
  have e1 := ClassFieldsTheory.R.modCyclotomicChar_frobenius out hψ
  rw [ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 (hcy (frob_Dec hψ)), Units.val_one] at e1
  refine ⟨hk, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using e1.symm

theorem exists_tameType_of_coprime {k : Fld} {P : Ideal Zb} {s p : ℕ} (hP : P.IsMaximal) (fk : FiniteDimensional ℚ k) (hk : Dec P ≤ Gal k)
    (pp : p.Prime) (pP : (p : Zb) ∈ P) (sp : s.Prime) (co : s.Coprime (GaloisComparison.qq k P)) : ∃ ϑ, Tm k P s ϑ := by
  have ne : p ≠ s := fun e => by
    subst e
    have qin : (GaloisComparison.qq k P : Zb) ∈ P := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP k fk P hP)
    exact not_cop hP co pP qin
  obtain ⟨θ, a, b, ⟨g, gI, g1⟩, N, fN, c⟩ := tameExists P p s hP pp sp ne pP
  have := Fact.mk sp
  refine ⟨θ, fun x hx y hy => a x hx.1 y hy.1, ⟨N, fN, fun x hx hN => c x ⟨hx.1, hN⟩⟩, fun x _ => b x,
    g, ⟨gI, hk (Ine_le_Dec P gI)⟩, orderOf_eq_prime (b g) g1⟩

def TyD (r : ℕ) (k : Fld) (P : Ideal Zb) : Prop := ∃ (s : ℕ) (ϑ : G → ℂˣ), s.Prime ∧ PrimeOrderBound r < s ∧ Tm k P s ϑ ∧
  s.Coprime (GaloisComparison.qq k P) ∧ orderOf (GaloisComparison.qq k P : ZMod s) = r

theorem typeDatum_of_modEq {r : ℕ} (hr : r.Prime) {k : Fld} (fk : FiniteDimensional ℚ k) {P : Ideal Zb} {p : ℕ} (hP : P.IsMaximal)
    (pp : p.Prime) (pP : (p : Zb) ∈ P) (hd : Dec P ≤ Gal k)
    (hq : GaloisComparison.qq k P ≡ 1 [MOD r ^ 2 * (PrimeOrderBound r).factorial]) : TyD r k P := by
  have := hP
  have := fk
  obtain ⟨s, sp, b, co, o⟩ := large_factor hr (WeilDeligneTheory.one_lt_residueCard₁₃ k P) hq
  obtain ⟨ϑ, t⟩ := exists_tameType_of_coprime hP fk hd pp pP sp co
  exact ⟨s, ϑ, sp, b, t, co, o⟩

theorem place_ex (hc : Chebotarev) (k : Fld) (fk : FiniteDimensional ℚ k) {m m' : ℕ} (hm : m.Prime) (hm' : m'.Prime)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) : ∃ (P : Ideal Zb) (p : ℕ), P.IsMaximal ∧ p.Prime ∧ (p : Zb) ∈ P ∧ p ∉ B ∧
      (∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → Dec P' ≤ Gal k ∧ GaloisComparison.qq k P' ≡ 1 [MOD 4 * m ^ 2]) ∧
      TyD m k P ∧ TyD m' k P := by
  have pos : 0 < 4 * m ^ 2 * ((m ^ 2 * (PrimeOrderBound m).factorial) * (m' ^ 2 * (PrimeOrderBound m').factorial)) := by
    have := hm.pos; have := hm'.pos; have := (PrimeOrderBound m).factorial_pos; have := (PrimeOrderBound m').factorial_pos; positivity
  obtain ⟨P, p, hP, pp, pP, pB, h⟩ := split_prime hc k fk pos B hB
  obtain ⟨hd, hq⟩ := h P hP pP
  exact ⟨P, p, hP, pp, pP, pB, fun P' a b => ⟨(h P' a b).1, (h P' a b).2.of_mul_right _⟩,
    typeDatum_of_modEq hm fk hP pp pP hd ((hq.of_mul_left _).of_mul_right _),
    typeDatum_of_modEq hm' fk hP pp pP hd ((hq.of_mul_left _).of_mul_left _)⟩

end PolarisedDeformation.mm2
end
end
section

open AddMonoidAlgebra

noncomputable section
namespace PolarisedDeformation
namespace ke

variable {A : Type} [AddCommGroup A]

def ga (s : Multiset A) : AddMonoidAlgebra ℤ A := (s.map fun a => single a (1 : ℤ)).sum

theorem coeff_ga_eq_count [DecidableEq A] (s : Multiset A) (b : A) : (ga s).coeff b = s.count b := by
  induction s using Multiset.induction_on with
  | empty => simp [ga]
  | cons a s ih =>
    simp only [ga, Multiset.map_cons, Multiset.sum_cons, coeff_add] at ih ⊢
    rw [Finsupp.add_apply, ih, coeff_single, Finsupp.single_apply, Multiset.count_cons]
    clear ih; split_ifs <;> subst_vars <;> simp_all; omega

theorem groupAlgebraElement_injective (s s' : Multiset A) (h : ga s = ga s') : s = s' := by
  classical
  ext b
  have := congrArg (fun x => x.coeff b) h
  simp only [coeff_ga_eq_count] at this
  exact_mod_cast this

theorem ga_map_add (a : A) (t : Multiset A) : ga (t.map (a + ·)) = single a 1 * ga t := by
  induction t using Multiset.induction_on with
  | empty => simp [ga]
  | cons b t ih =>
    simp only [ga, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, mul_add, single_mul_single, one_mul]

theorem ga_sumM_eq_mul (s t : Multiset A) : ga (multisetSumset s t) = ga s * ga t := by
  induction s using Multiset.induction_on with
  | empty => simp [ga, multisetSumset]
  | cons a s ih =>
    have : multisetSumset (a ::ₘ s) t = t.map (a + ·) + multisetSumset s t := by simp [multisetSumset]
    rw [this]
    simp only [ga, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    have h2 := ga_map_add a t
    simp only [ga] at h2
    rw [h2, ih, add_mul]

theorem groupAlgebraElement_ne_zero (t : Multiset A) (h : t ≠ 0) : ga t ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h
  intro h0
  have := coeff_ga_eq_count t b
  rw [h0, coeff_zero, Finsupp.zero_apply] at this
  have : 0 < t.count b := Multiset.count_pos.2 hb
  omega

theorem cancel [UniqueSums A] (s s' t : Multiset A) (ht : t ≠ 0) (h : multisetSumset s t = multisetSumset s' t) :
    s = s' := by
  apply groupAlgebraElement_injective
  have h1 := congrArg ga h
  rw [ga_sumM_eq_mul, ga_sumM_eq_mul] at h1
  exact mul_right_cancel₀ (groupAlgebraElement_ne_zero t ht) h1

end ke
end PolarisedDeformation
end
end
section

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem range_grid (a b : ℕ) :
    ((Multiset.range a).bind fun i => (Multiset.range b).map fun j => i + a * j) =
      Multiset.range (a * b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Multiset.range_add (a * b), ← ih, Multiset.range_succ]
    simp only [Multiset.map_cons, Multiset.bind_cons]
    rw [add_comm]
    congr 1
    exact Multiset.map_congr rfl fun i _ => Nat.add_comm _ _

theorem sumset_arithProgression_mul (a b u : ℕ) : multisetSumset (apM a u) (apM b (u * a)) = apM (a * b) u := by
  conv_rhs => rw [apM, ← range_grid a b, Multiset.map_bind]
  simp only [multisetSumset, apM, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun i _ => Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp]
  push_cast
  ring

theorem multisetSumset_comm₃ {R : Type} [AddCommMonoid R] (s t : Multiset R) : multisetSumset s t = multisetSumset t s := by
  simp only [multisetSumset]
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun b _ => Multiset.map_congr rfl fun a _ => add_comm _ _

theorem multisetSumset_assoc {R : Type} [AddCommMonoid R] (r s t : Multiset R) :
    multisetSumset (multisetSumset r s) t = multisetSumset r (multisetSumset s t) := by
  simp only [multisetSumset, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  exact Multiset.bind_congr fun a _ => Multiset.bind_congr fun b _ =>
    Multiset.map_congr rfl fun c _ => add_assoc _ _ _

end ke

theorem K.monomialIrreducibility_statement : K.Til :=
  ⟨fun s s' t ht h => ke.cancel s s' t ht h, fun s s' t ht h => ke.cancel s s' t ht h,
    ke.sumset_arithProgression_mul, fun r s t => ⟨ke.multisetSumset_comm₃ s t, ke.multisetSumset_assoc r s t⟩⟩

end PolarisedDeformation
end
end
