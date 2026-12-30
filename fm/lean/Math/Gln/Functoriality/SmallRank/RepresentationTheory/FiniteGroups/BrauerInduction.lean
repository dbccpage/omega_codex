import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.GaloisBrauerInduction
section
open scoped Classical
open SymmetricPowerDeduction SymmetricPowerDeduction.GlobalParameters₂ MulAction
noncomputable section
namespace WeilDeligneTheory.Br
variable {Γ : Type} [Group Γ] [Finite Γ]

def cs (H : Subgroup Γ) (F : Γ → ℂ) (g : Γ) : ℂ := ∑ᶠ x : Γ ⧸ H, F (x.out⁻¹ * g * x.out)
def MonomialCharacterSpan (Γ : Type) [Group Γ] (𝓗 : Subgroup Γ → Prop) : AddSubgroup (Γ → ℂ) :=
  AddSubgroup.closure {f | ∃ H χ, 𝓗 H ∧ f = indChar H χ}
abbrev Mon (Γ : Type) [Group Γ] : AddSubgroup (Γ → ℂ) := MonomialCharacterSpan Γ fun _ => True

lemma sum_cosets (H : Subgroup Γ) (F : Γ → ℂ) : ∑ᶠ x, F x = ∑ᶠ q : Γ ⧸ H, ∑ᶠ h : H, F (q.out * h) := by
  have := Fintype.ofFinite Γ
  have hb : Function.Bijective fun a : (Γ ⧸ H) × H => a.1.out * (a.2 : Γ) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun x => ⟨(x, ⟨(x : Γ ⧸ H).out⁻¹ * x, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩),
      by simp⟩, ?_⟩
    simp only [← Nat.card_eq_fintype_card, Nat.card_prod]
    exact H.card_eq_card_quotient_mul_card_subgroup.symm
  simp only [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type', ← hb.sum_comp]

lemma cs_mul (H : Subgroup Γ) (F : Γ → ℂ) (hF : ∀ h ∈ H, ∀ y, F (h⁻¹ * y * h) = F y) (g : Γ) :
    cs H F g * Nat.card H = ∑ᶠ x, F (x⁻¹ * g * x) := by
  have := Fintype.ofFinite Γ
  rw [sum_cosets H, cs]
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => F (q.out⁻¹ * g * q.out)) fun h _ => by
    rw [← hF h h.2 (q.out⁻¹ * g * q.out)]; congr 1; group]
  simp [mul_comm]

lemma orbit_mem {X : Type} [Finite X] [MulAction Γ X] (M : AddSubgroup (Γ → ℂ)) (t : X → Γ → ℂ)
    (h1 : ∀ (x : Γ) l g, t (x • l) g = t l (x⁻¹ * g * x)) (h2 : ∀ l, cs (stabilizer Γ l) (t l) ∈ M) :
    (fun g => ∑ᶠ l, t l g) ∈ M := by
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite X
  have : (fun g => ∑ᶠ l, t l g) = ∑ ω : orbitRel.Quotient Γ X, cs (stabilizer Γ ω.out) (t ω.out) := by
    funext g
    rw [finsum_eq_sum_of_fintype, ← (selfEquivSigmaOrbitsQuotientStabilizer Γ X).symm.sum_comp,
      Fintype.sum_sigma, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [cs, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← h1]
    congr 1
    conv_lhs => rw [← q.out_eq']
    rfl
  rw [this]
  exact sum_mem fun ω _ => h2 _

def ex (H : Subgroup Γ) (f : H → ℂ) (g : Γ) : ℂ := if h : g ∈ H then f ⟨g, h⟩ else 0

lemma ind_trans (H : Subgroup Γ) (K : Subgroup H) (χ : K →* ℂˣ) :
    ∃ χ', cs H (ex H (indChar K χ)) = indChar (K.map H.subtype) χ' := by
  have := Fintype.ofFinite Γ
  let χ' := χ.comp (K.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom
  refine ⟨χ', funext fun g => ?_⟩
  have e0 : ∀ y : H, extendCharacterByZero (K.map H.subtype) χ' y = extendCharacterByZero K χ y := fun y => by
    by_cases hy : y ∈ K
    · have hy' : (y : Γ) ∈ K.map H.subtype := ⟨y, hy, rfl⟩
      rw [extendCharacterByZero, extendCharacterByZero, dif_pos hy, dif_pos hy']
      have : (K.equivMapOfInjective H.subtype H.subtype_injective) ⟨y, hy⟩ = ⟨y, hy'⟩ := rfl
      simp [χ', ← this]
    · rw [extendCharacterByZero, extendCharacterByZero, dif_neg hy, dif_neg (by simpa using hy)]
  have e1 : ∀ y, ex H (indChar K χ) y * Nat.card K =
      ∑ᶠ h : H, extendCharacterByZero (K.map H.subtype) χ' ((h : Γ)⁻¹ * y * h) := fun y => by
    by_cases hy : y ∈ H
    · rw [ex, dif_pos hy]
      refine (cs_mul K (extendCharacterByZero K χ) (fun h hh y => extendCharacterByZero_conj χ hh y) _).trans ?_
      exact finsum_congr fun h => (e0 _).symm
    · rw [ex, dif_neg hy, zero_mul, finsum_eq_zero_of_forall_eq_zero]
      intro h
      refine dif_neg fun e => hy ?_
      simpa [mul_assoc] using H.mul_mem (H.mul_mem h.2 (Subgroup.map_subtype_le K e)) (H.inv_mem h.2)
  have hK : (Nat.card K : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine mul_right_cancel₀ hK ?_
  conv_rhs => rw [Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv]
  refine Eq.trans ?_ (cs_mul _ (extendCharacterByZero _ χ') (fun h hh y => extendCharacterByZero_conj χ' hh y) g).symm
  rw [sum_cosets H, cs, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [e1]
  refine finsum_congr fun h => ?_
  congr 1; group

lemma ind_mem (H : Subgroup Γ) (F : Γ → ℂ) (h0 : ∀ g ∉ H, F g = 0)
    (h : (fun g : H => F g) ∈ Mon H) : cs H F ∈ Mon Γ := by
  have := Fintype.ofFinite Γ
  let Φ : (H → ℂ) →+ (Γ → ℂ) := AddMonoidHom.mk' (fun f => cs H (ex H f)) fun a b => by
    funext g
    simp only [cs, finsum_eq_sum_of_fintype, Pi.add_apply, ← Finset.sum_add_distrib, ex]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have h1 : Mon H ≤ (Mon Γ).comap Φ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨K, χ, -, rfl⟩
    obtain ⟨χ', e⟩ := ind_trans H K χ
    exact AddSubgroup.subset_closure ⟨_, χ', trivial, e⟩)
  have : F = ex H fun g : H => F g := funext fun g => by
    by_cases hg : g ∈ H <;> simp [ex, hg, h0]
  rw [this]; exact h1 h

omit [Finite Γ] in
lemma comap_mem {Γ' : Type} [Group Γ'] (π : Γ →* Γ') (hπ : Function.Surjective π) {f : Γ' → ℂ}
    (h : f ∈ Mon Γ') : f ∘ π ∈ Mon Γ := by
  let Φ : (Γ' → ℂ) →+ (Γ → ℂ) := AddMonoidHom.mk' (fun f => f ∘ π) fun a b => rfl
  have h1 : Mon Γ' ≤ (Mon Γ).comap Φ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨K, χ, -, rfl⟩
    exact AddSubgroup.subset_closure ⟨K.comap π, χ.comp (π.subgroupComap K), trivial,
      funext fun g => (indChar_comap π hπ K _ (fun _ => Iff.rfl) χ _ (fun _ _ => rfl) g).symm⟩)
  exact h1 h

omit [Finite Γ] in
lemma unpack {𝓗 : Subgroup Γ → Prop} {f : Γ → ℂ} (h : f ∈ MonomialCharacterSpan Γ 𝓗) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (H : I → Subgroup Γ) (χ : ∀ i, H i →* ℂˣ),
      (∀ i, 𝓗 (H i)) ∧ ∀ g, ∑ i, (m i : ℂ) * indChar (H i) (χ i) g = f g := by
  induction h using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, χ, h, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => H, fun _ => χ, fun _ => h, by simp⟩
  | zero => exact ⟨Empty, inferInstance, fun _ => 1, fun _ => ⊥, fun _ => 1, nofun, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨I, _, m, H, χ, h, e⟩ := ha
    obtain ⟨I', _, m', H', χ', h', e'⟩ := hb
    exact ⟨I ⊕ I', inferInstance, Sum.elim m m', Sum.elim H H', fun i => Sum.rec χ χ' i,
      fun i => Sum.rec h h' i, fun g => by simp [← e, ← e']⟩
  | neg a _ ha =>
    obtain ⟨I, _, m, H, χ, h, e⟩ := ha
    exact ⟨I, inferInstance, -m, H, χ, h, fun g => by simp [← e]⟩
end WeilDeligneTheory.Br
end
end
section
open scoped Classical
open SymmetricPowerDeduction SymmetricPowerDeduction.GlobalParameters₂ MulAction
noncomputable section
namespace WeilDeligneTheory.Br
variable {Γ : Type} [Group Γ]

def IsAbelianByPGroup (H : Subgroup Γ) : Prop := ∃ (p : ℕ) (C : Subgroup Γ), p.Prime ∧ (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) ∧
  (∀ h ∈ H, ∀ c ∈ C, h * c * h⁻¹ ∈ C) ∧ ∀ h ∈ H, ∃ k, h ^ p ^ k ∈ C
lemma IsAbelianByPGroup.mono {H K : Subgroup Γ} (h : IsAbelianByPGroup H) (hK : K ≤ H) : IsAbelianByPGroup K := by
  obtain ⟨p, C, a, b, c, d⟩ := h
  exact ⟨p, C, a, b, fun h hh => c h (hK hh), fun h hh => d h (hK hh)⟩
lemma IsAbelianByPGroup.smul {X : Type} [MulAction Γ X] {x : X} (h : IsAbelianByPGroup (stabilizer Γ x)) (g : Γ) :
    IsAbelianByPGroup (stabilizer Γ (g • x)) := by
  obtain ⟨p, C, a, b, c, d⟩ := h
  have e : ∀ h ∈ stabilizer Γ (g • x), g⁻¹ * h * g ∈ stabilizer Γ x := fun h hh => by
    rw [mem_stabilizer_iff] at hh ⊢
    rw [mul_smul, mul_smul, hh, inv_smul_smul]
  refine ⟨p, C.comap (MulAut.conj g⁻¹).toMonoidHom, a, fun u hu v hv => ?_, fun h hh u hu => ?_,
    fun h hh => ?_⟩
  · exact (MulAut.conj g⁻¹).injective (by rw [map_mul, map_mul]; exact b _ hu _ hv)
  · have := c _ (e h hh) _ hu
    simpa [mul_assoc] using this
  · obtain ⟨k, hk⟩ := d _ (e h hh)
    refine ⟨k, ?_⟩
    rw [Subgroup.mem_comap, map_pow]; simpa using hk
lemma IsAbelianByPGroup.solv [Finite Γ] {H : Subgroup Γ} (h : IsAbelianByPGroup H) : Group.IsSolvable H := by
  obtain ⟨p, C, a, b, c, d⟩ := h
  have := Fact.mk a
  have hn : (C.subgroupOf H).Normal := ⟨fun n hn g => c g g.2 n hn⟩
  have h1 : IsPGroup p (H ⧸ C.subgroupOf H) := fun q => by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := d h h.2
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  have := h1.isNilpotent
  have : Group.IsSolvable (C.subgroupOf H) :=
    Group.isSolvable_of_comm fun u v => Subtype.ext (Subtype.ext (b _ u.2 _ v.2))
  exact Group.isSolvable_of_ker_le_range (C.subgroupOf H).subtype (QuotientGroup.mk' (C.subgroupOf H)) (by simp)

def fx (X : Type) [MulAction Γ X] (g : Γ) : ℤ := Nat.card {x : X // g • x = x}
def FX (Γ : Type) [Group Γ] : Set (Γ → ℤ) := {f | ∃ (X : Type) (_ : Finite X) (_ : MulAction Γ X),
  (∀ x : X, IsAbelianByPGroup (stabilizer Γ x)) ∧ f = fx X}
lemma mul_mem_fx {a b : Γ → ℤ} (ha : a ∈ FX Γ) (hb : b ∈ FX Γ) : a * b ∈ FX Γ := by
  obtain ⟨X, _, _, h, rfl⟩ := ha
  obtain ⟨Y, _, _, -, rfl⟩ := hb
  refine ⟨X × Y, inferInstance, inferInstance, fun x => (h x.1).mono fun g hg => congrArg Prod.fst hg,
    funext fun g => ?_⟩
  simp only [fx, Pi.mul_apply, ← Nat.cast_mul, ← Nat.card_prod]
  congr 1
  refine Nat.card_congr (Equiv.subtypeProdEquivProd.symm.trans (Equiv.subtypeEquivRight fun x => ?_))
  exact (Prod.ext_iff (x := g • x) (y := x)).symm

lemma banaschewski {X : Type} [Finite X] (R : NonUnitalSubring (X → ℤ))
    (h : ∀ x (p : ℕ), p.Prime → ∃ f ∈ R, ¬ (p : ℤ) ∣ f x) : 1 ∈ R := by
  have := Fintype.ofFinite X
  have h1 : ∀ x, ∃ f ∈ R, f x = 1 := fun x => by
    obtain ⟨a, ha⟩ := Int.subgroup_cyclic (R.toAddSubgroup.map (Pi.evalAddMonoidHom _ x))
    have hu : IsUnit a := by
      by_contra hu
      obtain ⟨p, hp, hd⟩ := Int.exists_prime_and_dvd (n := a) (by rwa [Ne, ← Int.isUnit_iff_natAbs_eq])
      obtain ⟨f, hf, hn⟩ := h x p.natAbs (Int.prime_iff_natAbs_prime.1 hp)
      have : f x ∈ AddSubgroup.closure {a} := ha ▸ ⟨f, hf, rfl⟩
      obtain ⟨n, e⟩ := AddSubgroup.mem_closure_singleton.1 this
      exact hn (by rw [← e, Int.natAbs_dvd]; exact hd.mul_left _)
    have : (1 : ℤ) ∈ AddSubgroup.closure {a} := by
      obtain ⟨u, rfl⟩ := hu
      exact AddSubgroup.mem_closure_singleton.2 ⟨(u⁻¹ : ℤˣ), by simp⟩
    rw [← ha] at this
    exact this
  choose f hf e using h1
  have h2 : ∀ s : Finset X, 1 - ∏ x ∈ s, (1 - f x) ∈ R := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      convert R.sub_mem (R.add_mem ih (hf a)) (R.mul_mem (hf a) ih) using 1
      ring
  convert h2 Finset.univ using 1
  funext x
  simp only [Pi.sub_apply, Finset.prod_apply]
  rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [e])]; simp

lemma exists_mem_not_dvd_apply [Finite Γ] (g : Γ) (p : ℕ) (hp : p.Prime) : ∃ f ∈ FX Γ, ¬ (p : ℤ) ∣ f g := by
  have := Fact.mk hp
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  let c := g ^ p ^ a
  have hc : c ^ m = 1 := by rw [← pow_mul, ← e, pow_orderOf_eq_one]
  let C := Subgroup.zpowers c
  let N := Subgroup.normalizer (C : Set Γ)
  let Q : Sylow p (N ⧸ C.subgroupOf N) := default
  let H' : Subgroup N := Q.1.comap (QuotientGroup.mk' _)
  let H := H'.map N.subtype
  have hH : ∀ h ∈ H, ∃ k, h ^ p ^ k ∈ C := by
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨k, hk⟩ := Q.isPGroup' ⟨_, hh⟩
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simp only [SubmonoidClass.coe_pow, QuotientGroup.mk'_apply, OneMemClass.coe_one] at this
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
    exact this
  have hCH : C ≤ H := fun x hx => ⟨⟨x, Subgroup.le_normalizer hx⟩, by
    have : QuotientGroup.mk' (C.subgroupOf N) ⟨x, Subgroup.le_normalizer hx⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).2 hx
    show _ ∈ Q.1
    rw [this]; exact one_mem _, rfl⟩
  have hQ : IsAbelianByPGroup H := ⟨p, C, hp, by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact (zpow_mul_comm _ _ _), by
    rintro _ ⟨h, -, rfl⟩ u hu; exact (h.2 u).1 hu, hH⟩
  refine ⟨fx (Γ ⧸ H), ⟨_, inferInstance, inferInstance, fun x => ?_, rfl⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have := IsAbelianByPGroup.smul (x := ((1 : Γ) : Γ ⧸ H)) (by rwa [stabilizer_quotient]) x
    simpa using this
  have key : QuotientGroup.mk ⁻¹' {x : Γ ⧸ H | c • x = x} = N := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Quotient.smul_mk, smul_eq_mul, SetLike.mem_coe]
    rw [eq_comm, QuotientGroup.eq]
    refine ⟨fun h => ?_, fun h => hCH ?_⟩
    · obtain ⟨k, hk⟩ := hH _ h
      have h1 : (x⁻¹ * (c * x)) ^ m = 1 := by
        have := conj_pow (a := x⁻¹) (b := c) (i := m)
        simpa [hc, mul_assoc] using this
      have h2 : x⁻¹ * (c * x) ∈ C := by
        obtain ⟨i, hi⟩ := exists_pow_eq_self_of_coprime (x := x⁻¹ * (c * x)) (n := p ^ k)
          (Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h1)
            (((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left k))
        rw [← hi]; exact C.pow_mem hk i
      rw [← N.inv_mem_iff]
      refine Subgroup.mem_normalizer_fintype ?_
      rintro _ ⟨i, rfl⟩
      have := C.zpow_mem h2 i
      rw [← conj_zpow]; simpa [mul_assoc] using this
    · have := (N.inv_mem h c).1 (Subgroup.mem_zpowers c)
      simpa [mul_assoc] using this
  have c1 := QuotientGroup.card_preimage_mk H {x : Γ ⧸ H | c • x = x}
  rw [key, ← Nat.card_congr (H'.equivMapOfInjective N.subtype N.subtype_injective).toEquiv] at c1
  have c2 : Nat.card {x : Γ ⧸ H | c • x = x} = H'.index :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (c1.symm.trans H'.card_mul_index.symm)
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)] at c2
  let f : Function.End {x : Γ ⧸ H | c • x = x} := fun x => ⟨g • x.1, by
    show c • g • x.1 = _
    rw [← mul_smul, ← pow_succ, pow_succ', mul_smul]; exact congrArg _ x.2⟩
  have hf : ∀ n x, ((f ^ n) x).1 = g ^ n • x.1 := fun n => by
    induction n with
    | zero => intro x; rw [pow_zero, pow_zero, one_smul]; rfl
    | succ n ih => intro x; rw [pow_succ', pow_succ', mul_smul, ← ih]; rfl
  have := Fintype.ofFinite {x : Γ ⧸ H | c • x = x}
  have c3 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := p) (n := a)
    (funext fun x => Subtype.ext ((hf _ x).trans x.2))
  have c4 : Nat.card f.fixedPoints = Nat.card {x : Γ ⧸ H // g • x = x} := Nat.card_congr
    ⟨fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩, fun x => ⟨⟨x.1,
      (stabilizer Γ x.1).pow_mem x.2 _⟩, Subtype.ext x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, c2, c4] at c3
  rw [fx, Int.natCast_dvd_natCast, ← c3.dvd_iff dvd_rfl]
  exact Q.not_dvd_index

theorem solomon [Finite Γ] (M : AddSubgroup (Γ → ℂ)) (θ : Γ → ℂ) (hθ : ∀ x g, θ (x⁻¹ * g * x) = θ g)
    (h : ∀ H : Subgroup Γ, IsAbelianByPGroup H → cs H (fun g => if g ∈ H then θ g else 0) ∈ M) : θ ∈ M := by
  let R : NonUnitalSubring (Γ → ℤ) := NonUnitalSubring.closure (FX Γ)
  have h1 : 1 ∈ R := banaschewski R fun g p hp => by
    obtain ⟨f, hf, e⟩ := exists_mem_not_dvd_apply g p hp
    exact ⟨f, NonUnitalSubring.subset_closure hf, e⟩
  rw [NonUnitalSubring.mem_closure_iff] at h1
  let S : Subsemigroup (Γ → ℤ) := ⟨FX Γ, mul_mem_fx⟩
  have h2 : Subsemigroup.closure (FX Γ) = S := Subsemigroup.closure_eq S
  let Φ : (Γ → ℤ) →+ (Γ → ℂ) := AddMonoidHom.mk' (fun f g => f g * θ g) fun a b => by
    funext g; simp [add_mul]
  have h3 : AddSubgroup.closure (FX Γ) ≤ M.comap Φ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨X, _, _, hX, rfl⟩
    have := Fintype.ofFinite X
    have := orbit_mem M (fun (x : X) g => if g ∈ stabilizer Γ x then θ g else 0) (fun x l g => by
      simp only [mem_stabilizer_iff, hθ, mul_smul, inv_smul_eq_iff]) fun l => h _ (hX l)
    show Φ _ ∈ M
    convert this using 1
    funext g
    simp [Φ, fx, finsum_eq_sum_of_fintype, Finset.sum_ite, Fintype.card_subtype])
  rw [h2] at h1
  have : Φ 1 ∈ M := h3 h1
  convert this using 1
  funext g; simp [Φ]
end WeilDeligneTheory.Br

namespace WeilDeligneTheory
theorem brauer0 : SymmetricPowerDeduction.Brauer := fun Γ _ _ => by
  refine Br.unpack (f := fun _ => 1) (Br.solomon _ _ (fun _ _ => rfl) fun H hH =>
    AddSubgroup.subset_closure ⟨H, 1, hH.solv, funext fun g => finsum_congr fun x => ?_⟩)
  split_ifs with h <;> simp [h]
end WeilDeligneTheory
end
end
