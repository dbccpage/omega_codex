import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.TameInertia
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Hermite
open scoped NumberField Pointwise
noncomputable section
namespace ArtinSoluble
open FrobeniusInertiaGalois₂

namespace GQ
theorem exists_field {U : Subgroup GQ} (hU : IsOpen (U : Set GQ)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N = U := by
  have e : Gal (IntermediateField.fixedField U) = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hU⟩
  exact ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by
    change IsOpen (Gal (IntermediateField.fixedField U) : Set G); rwa [e]), e⟩

theorem isLocallyConstant_apply (x : Qb) : IsLocallyConstant fun g : GQ => g x := fun s => by
  rw [← isClosed_compl_iff]; exact closed_of x (· ∉ s)

theorem isLocallyConstant_smul (x : AlgebraicIntegers₃) : IsLocallyConstant fun g : GQ => g • x :=
  IsLocallyConstant.desc _ (fun y : AlgebraicIntegers₃ => (y : Qb)) (isLocallyConstant_apply x)
    fun _ _ h => NumberField.RingOfIntegers.ext h

instance : Countable Qb := Set.countable_univ_iff.1 <|
  (Algebraic.countable ℚ Qb).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x

theorem countable_open : {U : Subgroup GQ | IsOpen (U : Set GQ)}.Countable := by
  refine (Set.countable_range fun s : Finset Qb =>
    Gal (IntermediateField.adjoin ℚ (s : Set Qb))).mono fun U hU => ?_
  obtain ⟨N, hN, rfl⟩ := exists_field hU
  obtain ⟨s, hs⟩ : N.FG := IntermediateField.essFiniteType_iff.1 inferInstance
  exact ⟨s, congrArg Gal hs⟩
end GQ

namespace QPlace
variable {v w : QPlace} {g h φ τ : GQ} {U : Subgroup GQ}

theorem natCast_mem_iff (v : QPlace) (n : ℕ) : (n : AlgebraicIntegers₃) ∈ v.ideal ↔ v.char ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact ringChar.spec _ n

theorem char_mem (v : QPlace) : (v.char : AlgebraicIntegers₃) ∈ v.ideal := (v.natCast_mem_iff _).2 dvd_rfl

theorem char_eq_of_mem {l : ℕ} (hl : l.Prime) (h : (l : AlgebraicIntegers₃) ∈ v.ideal) : v.char = l :=
  ((Nat.dvd_prime hl).1 ((v.natCast_mem_iff l).1 h)).resolve_left fun e =>
    v.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [e] using v.char_mem))

theorem char_prime (v : QPlace) : v.char.Prime := by
  obtain ⟨l, hl, h⟩ := exists_prime_under v.ideal
  rwa [char_eq_of_mem hl h]

@[simp] theorem char_smul (g : GQ) (v : QPlace) : (g • v).char = v.char :=
  char_eq_of_mem v.char_prime (by
    have := Ideal.smul_mem_pointwise_smul g _ _ v.char_mem
    rwa [show g • (v.char : AlgebraicIntegers₃) = v.char from map_natCast (MulSemiringAction.toRingHom GQ AlgebraicIntegers₃ g) _]
      at this)

theorem exists_char_eq {l : ℕ} (hl : l.Prime) : ∃ v : QPlace, v.char = l := by
  have := Fact.mk hl
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₃)
    (Ideal.span {(l : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap ℤ AlgebraicIntegers₃)).1
        (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
  refine ⟨⟨P, hP⟩, char_eq_of_mem hl ?_⟩
  have := Ideal.mem_span_singleton_self (l : ℤ)
  rw [← e] at this
  simpa using this

instance instNonempty : Nonempty QPlace := (exists_char_eq Nat.prime_two).nonempty

theorem exists_smul_eq (h : v.char = w.char) : ∃ g : GQ, g • v = w := by
  obtain ⟨g, hg⟩ := same_bot v.char_prime v.isMaximal w.isMaximal v.char_mem (h ▸ w.char_mem)
  exact ⟨g, QPlace.ext hg.symm⟩

theorem mem_D : g ∈ v.D ↔ g • v = v := Iff.rfl
theorem D_eq (v : QPlace) : v.D = Dec v.ideal := Subgroup.ext fun _ => QPlace.ext_iff
theorem I_le_D (v : QPlace) : v.I ≤ v.D := v.D_eq ▸ Ine_le_Dec _
theorem mem_D_smul : h ∈ (g • v).D ↔ g⁻¹ * h * g ∈ v.D := by
  rw [D_eq, D_eq]; exact mem_Dec_smul
theorem mem_I_smul : h ∈ (g • v).I ↔ g⁻¹ * h * g ∈ v.I := mem_Ine_smul
theorem conj_mem_I (hg : g ∈ v.D) (hh : h ∈ v.I) : g * h * g⁻¹ ∈ v.I := by
  rw [← mem_D.1 hg, mem_I_smul]; simpa [mul_assoc] using hh
theorem isClosed_I (v : QPlace) : IsClosed (v.I : Set GQ) := closed_Ine _
theorem isClosed_D (v : QPlace) : IsClosed (v.D : Set GQ) := by
  have : (v.D : Set GQ) = ⋂ x : AlgebraicIntegers₃, (fun g : GQ => g • x) ⁻¹' {y | y ∈ v.ideal ↔ x ∈ v.ideal} := by
    ext g
    rw [D_eq, Set.mem_iInter]
    exact ⟨smul_mem_iff_of_Dec, mem_Dec_of⟩
  rw [this]
  exact isClosed_iInter fun x => isOpen_compl_iff.1 (GQ.isLocallyConstant_smul x _ᶜ)

theorem isFrob_iff_isFrob_ideal_inv : v.IsFrob φ ↔ FrobeniusInertiaGalois₂.IsFrob ⊥ v.ideal φ⁻¹ := by
  rw [FrobeniusInertiaGalois₂.IsFrob, card_bot v.char_prime v.isMaximal v.char_mem, and_iff_right (Gal_bot _)]; rfl

theorem exists_isFrob (v : QPlace) : ∃ φ, v.IsFrob φ := by
  have := nf ⊥
  obtain ⟨φ, h⟩ := exists_frob ⊥ v.ideal
  exact ⟨φ⁻¹, isFrob_iff_isFrob_ideal_inv.2 (by rwa [inv_inv])⟩

theorem IsFrob.mem_D (h : v.IsFrob φ) : φ ∈ v.D := by
  have := nf ⊥
  rw [D_eq]; exact inv_mem_iff.1 (frob_Dec (isFrob_iff_isFrob_ideal_inv.1 h))

theorem IsFrob.isFrob_iff (hφ : v.IsFrob φ) : v.IsFrob g ↔ φ⁻¹ * g ∈ v.I := by
  refine ⟨fun hg x => ?_, fun hg x => ?_⟩
  · simpa [mul_smul] using v.ideal.sub_mem (hφ (g • x)) (hg (g • x))
  · have h1 : (φ⁻¹ * g) • g⁻¹ • x - g⁻¹ • x ∈ v.ideal := hg (g⁻¹ • x)
    simpa [mul_smul] using v.ideal.sub_mem (hφ x) h1

theorem IsFrob.smul (hφ : v.IsFrob φ) (g : GQ) : (g • v).IsFrob (g * φ * g⁻¹) := fun x => by
  rw [char_smul, smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, mul_smul] using hφ (g⁻¹ • x)

theorem IsFrob.generates (hφ : v.IsFrob φ) [U.Normal] (hU : IsOpen (U : Set GQ)) (hg : g ∈ v.D) :
    ∃ j : ℕ, ∃ i ∈ v.I, (g : GQ ⧸ U) = (φ : GQ ⧸ U) ^ j * i := by
  have := U.quotient_finite_of_isOpen hU
  obtain ⟨N, hN, e⟩ := GQ.exists_field hU
  have := nf ⊥
  obtain ⟨j, i, hi, n, hn, rfl⟩ := cyc N bot_le (isFrob_iff_isFrob_ideal_inv.1 hφ) (Gal_bot g) (v.D_eq ▸ hg)
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2
    (pow_mem (inv_mem (Subgroup.mem_zpowers (φ : GQ ⧸ U))) j)
  refine ⟨k, i, hi.1, ?_⟩
  simp only at hk
  rw [hk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 (e ▸ hn)]; simp

theorem apply_root_of_mem_I (hg : g ∈ v.I) {n : ℕ} (hn : n.Coprime v.char) {z : Qb}
    (hz : z ^ n = 1) : g z = z := inertia_fixes_rootOfUnity_of_coprime v.isMaximal v.char_prime v.char_mem hn hz hg

theorem IsFrob.inv_apply_root (hφ : v.IsFrob φ) {n : ℕ} (hn : n.Coprime v.char) {z : Qb}
    (hz : z ^ n = 1) : φ⁻¹ z = z ^ v.char :=
  frob_fix v.isMaximal v.char_prime v.char_mem hn hz (isFrob_iff_isFrob_ideal_inv.1 hφ)

theorem exists_ram_bound (hU : IsOpen (U : Set GQ)) :
    ∃ n : ℕ, ∀ v : QPlace, n < v.char → v.I ≤ U := by
  obtain ⟨N, hN, rfl⟩ := GQ.exists_field hU
  obtain ⟨n, hn, h⟩ := ram_finite N
  exact ⟨n, fun v hv => h v.ideal fun hm =>
    hv.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((v.natCast_mem_iff n).1 hm))⟩

def IsTameGen (v : QPlace) (τ : GQ) : Prop := τ ∈ v.I ∧
  ∀ n : ℕ, n.Coprime v.char → ∀ y : Qb, y ^ n = v.char → IsPrimitiveRoot (τ y / y) n

theorem exists_isTameGen (v : QPlace) : ∃ τ, v.IsTameGen τ :=
  exists_gen v.isMaximal v.char_prime v.char_mem

theorem pow_apply_of_mem_I (hg : g ∈ v.I) {n : ℕ} (hn : n.Coprime v.char) {y : Qb}
    (hy : y ^ n = v.char) (k : ℕ) : (g ^ k) y = (g y / y) ^ k * y :=
  pow_root v.isMaximal v.char_prime v.char_mem hn hy hg k

theorem tame_key (v : QPlace) [U.Normal] (hU : IsOpen (U : Set GQ))
    (hc : (U.relIndex v.I).Coprime v.char) : ∃ (e : ℕ) (z : Qb), e.Coprime v.char ∧ z ^ e = v.char ∧
      ∀ a ∈ v.I, ∀ b ∈ v.I, a z = b z → (a : GQ ⧸ U) = b := by
  obtain ⟨N, hN, eN⟩ := GQ.exists_field hU
  obtain ⟨e, he, H⟩ := wild v.isMaximal v.char_prime v.char_mem N
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : Qb) (cop_pos v.char_prime he)
  refine ⟨e, z, he, hz, fun a ha b hb hab => ?_⟩
  have hw := mul_mem (inv_mem ha) hb
  obtain ⟨c, h⟩ := H z hz _ hw (by rw [AlgEquiv.mul_apply, ← hab]; exact a.symm_apply_apply z)
  rw [QuotientGroup.eq, ← QuotientGroup.eq_one_iff]
  refine (pow_eq_one_iff_of_coprime (hc.pow_right c)).1 ⟨?_, ?_⟩ <;>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  · exact U.pow_relIndex_mem hw
  · exact eN ▸ h

theorem IsTameGen.generates (hτ : v.IsTameGen τ) [U.Normal] (hU : IsOpen (U : Set GQ))
    (hc : (U.relIndex v.I).Coprime v.char) (hg : g ∈ v.I) :
    ∃ k : ℕ, (g : GQ ⧸ U) = (τ : GQ ⧸ U) ^ k := by
  obtain ⟨e, z, he, hz, key⟩ := v.tame_key hU hc
  have e0 := cop_pos v.char_prime he
  have z0 := root_ne v.char_prime e0 hz
  have : NeZero e := ⟨e0.ne'⟩
  obtain ⟨k, -, hk⟩ := (hτ.2 e he z hz).eq_pow_of_pow_eq_one (ratio_pow (g := g) v.char_prime hz)
  exact ⟨k, key g hg (τ ^ k) (pow_mem hτ.1 _) (by
    rw [pow_apply_of_mem_I hτ.1 he hz, hk]; field_simp)⟩

theorem IsFrob.tame_rel (hφ : v.IsFrob φ) [U.Normal] (hU : IsOpen (U : Set GQ))
    (hc : (U.relIndex v.I).Coprime v.char) (hg : g ∈ v.I) :
    (φ : GQ ⧸ U)⁻¹ * g * φ = (g : GQ ⧸ U) ^ v.char := by
  obtain ⟨e, z, he, hz, key⟩ := v.tame_key hU hc
  have z0 := root_ne v.char_prime (cop_pos v.char_prime he) hz
  refine key (φ⁻¹ * g * φ) (by simpa using conj_mem_I (inv_mem hφ.mem_D) hg) (g ^ v.char)
    (pow_mem hg _) ?_
  have e1 : φ z = φ z / z * z := by field_simp
  have e2 : g (φ z) = g z / z * φ z := by
    rw [e1, map_mul, apply_root_of_mem_I hg he (ratio_pow v.char_prime hz)]; field_simp
  rw [pow_apply_of_mem_I hg he hz, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e2, map_mul,
    hφ.inv_apply_root he (ratio_pow v.char_prime hz)]
  congr 1
  exact φ.symm_apply_apply z

end QPlace

namespace GQ
theorem hermite (B : Finset ℕ) (n : ℕ) : ∃ N : Subgroup GQ, N.Normal ∧ IsOpen (N : Set GQ) ∧
    ∀ U : Subgroup GQ, IsOpen (U : Set GQ) → U.index ≤ n →
      (∀ v : QPlace, v.char ∉ B → v.I ≤ U) → N ≤ U := by
  obtain ⟨N, hN, H⟩ := FrobeniusInertiaGalois₂.hermite ⊥ B n inferInstance
  obtain ⟨N', fd, le, nm⟩ := exists_normal N
  refine ⟨Gal N', ⟨fun n hn g => nm g n hn⟩, isOpen_Gal N', fun U hU hi hr => ?_⟩
  obtain ⟨M, hM, rfl⟩ := exists_field hU
  refine Gal_anti ((H M hM bot_le ?_ fun P hP ho => inf_le_left.trans (hr ⟨P, hP⟩ fun h =>
    ho _ h (QPlace.char_prime _) (QPlace.char_mem ⟨P, hP⟩))).trans le)
  rwa [IntermediateField.relfinrank_bot_left, IntermediateField.finrank_eq_fixingSubgroup_index]

end GQ
end ArtinSoluble
