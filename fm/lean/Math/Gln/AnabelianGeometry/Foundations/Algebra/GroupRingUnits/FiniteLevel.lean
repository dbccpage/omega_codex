import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.AugmentationDecomposition
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.AugmentationDecomposition
namespace PadicSections.G.GroupRingUnitsFiniteLevel
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {Γ T B : Type} [Group Γ] [Ring T] [Algebra O T] [Ring B] [Algebra O B]
theorem finite_of_pow_smul_eq_zero {M : Type} [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M] (c : ℕ) (h : ∀ x : M, l ^ c • x = 0) : Finite M := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[l]) (M := M)
  refine Finite.of_surjective (fun a : Fin n → ZMod (l ^ c) => ∑ i, (a i).val • s i) fun x => ?_
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).1 (show x ∈ Submodule.span ℤ_[l] (Set.range s) by rw [hs]; trivial)
  refine ⟨fun i => PadicInt.toZModPow c (a i), Finset.sum_congr rfl fun i _ => ?_⟩
  have : a i - ((PadicInt.toZModPow c (a i)).val : ℕ) ∈ RingHom.ker (PadicInt.toZModPow (p := l) c) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
  obtain ⟨b, hb⟩ := this
  have e := congrArg (· • s i) hb
  simp only [sub_smul, mul_smul] at e
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h, sub_eq_zero] at e
  exact e.symm
theorem fin_O [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M] (c : ℕ)
    (h : ∀ x : M, l ^ c • x = 0) : Finite M := by
  let : Module ℤ_[l] M := Module.compHom M (algebraMap ℤ_[l] O)
  have : IsScalarTower ℤ_[l] O M := IsScalarTower.of_compHom ℤ_[l] O M
  have : Module.Finite ℤ_[l] M := Module.Finite.trans O M
  exact finite_of_pow_smul_eq_zero c h
variable (O) in
def W (m : Γ →* Bˣ) : ℕ → Submodule O B
  | 0 => ⊥
  | k + 1 => ⨅ g, (W m k).comap (LinearMap.mulLeft O ((m g : B) - 1))
theorem mem_W {m : Γ →* Bˣ} {k : ℕ} {v : B} : v ∈ W O m (k + 1) ↔ ∀ g, ((m g : B) - 1) * v ∈ W O m k := by
  simp [W, Submodule.mem_iInf]
theorem W_mono (m : Γ →* Bˣ) (k : ℕ) : W O m k ≤ W O m (k + 1) := by
  induction k with
  | zero => exact bot_le
  | succ k ih => intro v hv; rw [mem_W] at *; exact fun g => ih (hv g)
theorem ik_mul_w_le_bot (m : Γ →* Bˣ) (k : ℕ) : AugmentationPower O m k * W O m k ≤ ⊥ := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    unfold AugmentationPower at *
    rw [pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_right ?_ _) ih
    rw [Submodule.mul_le]
    intro a ha v hv
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact mem_W.1 hv g
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul a b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hb
theorem nil_fin [Finite B] (hP : IsPGroup l Γ) (c : ℕ) (hc : ∀ x : B, l ^ c • x = 0) (m : Γ →* Bˣ) : ∃ n, AugmentationPower O m n = ⊥ := by
  have : Finite (Submodule O B) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨k, hk⟩ := WellFoundedGT.monotone_chain_condition ⟨W O m, monotone_nat_of_le_succ (W_mono m)⟩
  have hk' : W O m k = W O m (k + 1) := hk _ (Nat.le_succ _)
  have hs : ∀ g, W O m k ≤ (W O m k).comap (LinearMap.mulLeft O (m g : B)) := by
    intro g v hv
    have := add_mem (mem_W.1 (W_mono m k hv) g) hv
    simpa [sub_mul] using this
  let : MulAction Γ (B ⧸ W O m k) :=
    { smul := fun g => (W O m k).mapQ _ _ (hs g)
      one_smul := by
        rintro ⟨v⟩
        show (W O m k).mapQ _ _ (hs 1) (Submodule.Quotient.mk v) = Submodule.Quotient.mk v
        simp
      mul_smul := by
        rintro a b ⟨v⟩
        show (W O m k).mapQ _ _ (hs _) (Submodule.Quotient.mk v) = (W O m k).mapQ _ _ (hs _) ((W O m k).mapQ _ _ (hs _) (Submodule.Quotient.mk v))
        simp [mul_assoc] }
  have hsm : ∀ (g : Γ) (v : B), g • (Submodule.Quotient.mk v : B ⧸ W O m k) = Submodule.Quotient.mk (m g * v) := fun g v => rfl
  have : Finite (B ⧸ W O m k) := Finite.of_surjective _ (W O m k).mkQ_surjective
  have h1 : (1 : B) ∈ W O m k := by
    by_contra h1
    have hp : IsPGroup l (Multiplicative (B ⧸ W O m k)) := by
      intro v
      obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective v
      obtain ⟨v, rfl⟩ := (W O m k).mkQ_surjective v
      exact ⟨c, by rw [← ofAdd_nsmul, ← map_nsmul, hc]; simp⟩
    have : Nontrivial (B ⧸ W O m k) := ⟨Submodule.Quotient.mk 1, 0, fun e => h1 ((Submodule.Quotient.mk_eq_zero _).1 e)⟩
    obtain ⟨n, hn, e⟩ := hp.nontrivial_iff_card.1 inferInstance
    have hd : l ∣ Nat.card (B ⧸ W O m k) := by
      rw [show Nat.card (B ⧸ W O m k) = l ^ n from e]; exact dvd_pow_self _ hn.ne'
    obtain ⟨b, hb, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point (B ⧸ W O m k) hd
      (a := Submodule.Quotient.mk 0) (fun g => by rw [hsm, mul_zero])
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    apply hne.symm
    rw [Submodule.Quotient.eq, sub_zero, hk', mem_W]
    intro g
    have := hb g
    rw [hsm, Submodule.Quotient.eq] at this
    simpa [sub_mul] using this
  refine ⟨k, eq_bot_iff.2 fun z hz => ?_⟩
  simpa using ik_mul_w_le_bot m k (Submodule.mul_mem_mul hz h1)
theorem nil [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Finite Γ] (hP : IsPGroup l Γ) (c : ℕ) (hc : ∀ x : B, l ^ c • x = 0) (m : Γ →* Bˣ) :
    ∃ n, AugmentationPower O m n = ⊥ := by
  let f := (monoidAlgebraLiftUnits O m).rangeRestrict
  have : Module.Finite O (monoidAlgebraLiftUnits O m).range := Module.Finite.of_surjective f.toLinearMap (monoidAlgebraLiftUnits O m).rangeRestrict_surjective
  have hc' : ∀ x : (monoidAlgebraLiftUnits O m).range, l ^ c • x = 0 := fun x => Subtype.ext (hc x.1)
  have := fin_O (O := O) c hc'
  obtain ⟨n, hn⟩ := nil_fin (O := O) hP c hc' ((f : _ →* _).comp (MonoidAlgebra.of O Γ)).toHomUnits
  refine ⟨n, ?_⟩
  rw [← map_augmentationPower (m := ((f : _ →* _).comp (MonoidAlgebra.of O Γ)).toHomUnits) (monoidAlgebraLiftUnits O m).range.val (fun g => by simp [f]), hn, Submodule.map_bot]
theorem unip {S : Type} [Ring S] (c n : ℕ) (hc : (l : S) ^ c = 0) (x : S) (hx : x ^ n = 0) : (1 + x) ^ l ^ (n + c) = 1 := by
  have h1 : ((l : ℕ) : Polynomial ℤ) ∣ (1 + Polynomial.X) ^ l ^ n - (1 + Polynomial.X ^ l ^ n) := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : l.Prime) (1 : Polynomial ℤ) Polynomial.X n
    exact ⟨Polynomial.X * r, by rw [hr]; ring⟩
  obtain ⟨r, hr⟩ := dvd_sub_pow_of_dvd_sub h1 c
  have h2 := congrArg (Polynomial.aeval x) hr
  have h3 : x ^ l ^ n = 0 := pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le hx
  simp only [map_sub, map_pow, map_add, map_one, Polynomial.aeval_X, h3, map_mul, map_natCast, pow_succ, hc, zero_mul, add_zero, one_pow] at h2
  rw [pow_add, pow_mul]; exact sub_eq_zero.1 h2
theorem level [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] {m : Γ →* Tˣ} {n : ℕ} (hT : IsTruncatedGroupRing O m n) (c : ℕ) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (κ : Γ →* P), IsPGroup l P ∧ ∀ g, κ g = 1 → ∃ y, (m g : T) - 1 = (l : O) ^ c • y := by
  let I : Ideal T :=
    { carrier := {t | ∃ y, t = (l : O) ^ c • y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩
      smul_mem' := by rintro a _ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩ }
  have : I.IsTwoSided := ⟨by rintro _ b ⟨a, rfl⟩; exact ⟨a * b, by simp⟩⟩
  have := hT.2.1
  have hc : ∀ x : T ⧸ I, l ^ c • x = 0 := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨x, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]⟩
  have := fin_O (O := O) c hc
  let κ : Γ →* (T ⧸ I)ˣ := (Units.map (Ideal.Quotient.mk I : T →* T ⧸ I)).comp m
  refine ⟨κ.range, inferInstance, inferInstance, κ.rangeRestrict, ?_, fun g hg => ?_⟩
  · rintro ⟨_, g, rfl⟩
    refine ⟨n + c, Subtype.ext (Units.ext ?_)⟩
    have h1 : ((m g : T) - 1) ^ n ∈ AugmentationPower O m n := Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self g)) n
    rw [ik_eq_bot_of_tg hT, Submodule.mem_bot] at h1
    have := unip (l := l) c n (by simpa using hc 1) (Ideal.Quotient.mk I (m g - 1)) (by rw [← map_pow, h1, map_zero])
    simpa [κ] using this
  · have : Ideal.Quotient.mk I (m g) = Ideal.Quotient.mk I 1 := congrArg (fun z : κ.range => z.1.1) hg
    exact Ideal.Quotient.eq.1 this
end PadicSections.G.GroupRingUnitsFiniteLevel
