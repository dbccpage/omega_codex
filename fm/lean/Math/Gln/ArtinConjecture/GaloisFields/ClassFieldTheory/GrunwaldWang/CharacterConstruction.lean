import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.NonPowerCriterion
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
set_option autoImplicit false
noncomputable section
open ArtinSoluble
open scoped NumberField Classical

namespace ArtinGaloisProofs.GrunwaldWangClassField
open CharactersWithLocalConditions (Fld Gal)
open IsDedekindDomain WeilDeligneTheory

theorem eq_of_mul_eq_one_both {G : Type*} [Group G] {a b c : G} (h1 : a * b = 1) (h2 : b * c = 1) : a = c := by
  rw [← mul_one a, ← h2, ← mul_assoc, h1, one_mul]

section Main
variable {k : Fld} [NumberField k] {p n : ℕ} [hp : Fact p.Prime]

theorem exists_rayClass_character_split (hn : 0 < n) (S : Set (HeightOneSpectrum (𝓞 k))) (l u : HeightOneSpectrum (𝓞 k))
    (hl : l ∉ S) (hu : u ∉ S) (hul : u ≠ l) (x : kˣ) (hxu : IsGenAt S u x)
    (hgens : ∀ q, q ∉ S → ∃ y, IsGenAt S q y)
    (hSu : ∀ c : kˣ, (∀ v, v ∉ S → v.valuation k c = 1) → gl l c ∈ CompletionPowers l (p ^ n))
    (hζ : ∃ ζ : l.adicCompletion k, IsPrimitiveRoot ζ (p ^ n))
    (hxp : gl l x ∉ CompletionPowers l p)
    (hmv : Valued.v (((p ^ n : ℕ)) : l.adicCompletion k) = 1) :
    ∃ χ : Gal k →* Multiplicative (ZMod (p ^ n)), IsOpen (χ.ker : Set (Gal k)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 k)) (P : Ideal AlgebraicIntegers₃), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → v ∈ S →
        ∀ g : Gal k, (g : GQ) ∈ CharactersWithLocalConditions.Dec P → χ g = 1) ∧
      (∀ (v : HeightOneSpectrum (𝓞 k)) (P : Ideal AlgebraicIntegers₃), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → v ∉ S → v ≠ l →
        ∀ g : Gal k, (g : GQ) ∈ CharactersWithLocalConditions.Ine P → χ g = 1) ∧
      (∀ (P : Ideal AlgebraicIntegers₃), P.IsMaximal → P.under (𝓞 k) = u.asIdeal →
        ∀ a, ∃ g : Gal k, (g : GQ) ∈ CharactersWithLocalConditions.Dec P ∧ χ g = a) ∧
      (∀ (P : Ideal AlgebraicIntegers₃), P.IsMaximal → P.under (𝓞 k) = l.asIdeal →
        ∀ a, ∃ g : Gal k, (g : GQ) ∈ CharactersWithLocalConditions.Ine P ∧ χ g = a) := by
  set m := p ^ n with hm
  have hm0 : 0 < m := pow_pos hp.out.pos _
  obtain ⟨ζ, hζ⟩ := hζ
  have hxl : l.valuation k x = 1 := hxu.2 l hl (Ne.symm hul)
  have hx0 : F.od (gl l x) = 0 := F.completion_ord_eq_iff.2 (by rw [v_gl, hxl]; rfl)
  have hidx := index_completionPowers l hm0 hζ hmv
  have hstr : ∀ w : (l.adicCompletion k)ˣ, Valued.v (w : l.adicCompletion k) = 1 →
      ∃ j : ℤ, w * gl l x ^ (-j) ∈ CompletionPowers l m := fun w hw =>
    unit_mem_zpow l hn rfl hζ hxp hx0 hidx w (F.completion_ord_eq_iff.2 (by rw [hw]; rfl))
  obtain ⟨yl, hyl⟩ := hgens l hl
  have hord : F.atI l (gl l x) ^ (p ^ (n - 1)) ∉ SplitRayClassExponentSubgroup S l m :=
    not_mem_splitRayClassExponentSubgroup hl hyl hSu hxl (not_pow_mem l hn hζ hxp)
  set Z := SplitRayClassExponentSubgroup S l m with hZ
  have hZo : IsOpen (Z : Set (IdeleGroup₄ k)) := isOpen_splitRayClassExponentSubgroup hm0.ne'
  have hfi : Z.FiniteIndex := (ClassFieldsTheory.openSub k Z hZo).2.2.1 (by rintro _ ⟨c, rfl⟩; exact principal_mem_splitRayClassExponentSubgroup c)
  have : Finite (IdeleGroup₄ k ⧸ Z) := Subgroup.finite_quotient_of_finiteIndex
  set t : IdeleGroup₄ k ⧸ Z := ((F.atI l (gl l x) : IdeleGroup₄ k) : IdeleGroup₄ k ⧸ Z) with ht
  have t_gen : ∀ q : IdeleGroup₄ k ⧸ Z, ∃ j : ℤ, t ^ j = q := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨j, hj⟩ := exists_zpow_mem_splitRayClassExponentSubgroup hl hgens (gl l x) hstr a
    refine ⟨j, ?_⟩
    rw [ht, ← QuotientGroup.mk_zpow]
    refine (QuotientGroup.eq_iff_div_mem).2 ?_
    rw [div_eq_mul_inv]
    have := inv_mem hj
    rw [mul_inv, ← zpow_neg, neg_neg, mul_comm] at this
    exact this
  have t_pow : t ^ (p ^ n) = 1 := by
    rw [ht, ← QuotientGroup.mk_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (ideleAt_pow_mem_splitRayClassExponentSubgroup _)
  have t_pow' : ¬ t ^ (p ^ (n - 1)) = 1 := by
    rw [ht, ← QuotientGroup.mk_pow]
    exact fun h => hord ((QuotientGroup.eq_one_iff _).1 h)
  have t_ord : orderOf t = p ^ n := by
    have e : n = n - 1 + 1 := by omega
    rw [e] at t_pow ⊢
    exact orderOf_eq_prime_pow t_pow' t_pow
  have hcyc : IsCyclic (IdeleGroup₄ k ⧸ Z) := ⟨⟨t, fun q => t_gen q⟩⟩
  have hcard : Nat.card (IdeleGroup₄ k ⧸ Z) = Nat.card (Multiplicative (ZMod m)) := by
    have : NeZero m := ⟨hm0.ne'⟩
    rw [← orderOf_eq_card_of_forall_mem_zpowers (g := t) fun q => Subgroup.mem_zpowers_iff.2 (t_gen q), t_ord]
    simpa using hm.symm
  let e : (IdeleGroup₄ k ⧸ Z) ≃* Multiplicative (ZMod m) := mulEquivOfCyclicCardEq hcard
  have hμo : IsOpen ((QuotientGroup.mk' Z).ker : Set (IdeleGroup₄ k)) := by rw [QuotientGroup.ker_mk']; exact hZo
  have hμp : ∀ c : kˣ, QuotientGroup.mk' Z (principalIdele₄ k c) = 1 := fun c =>
    (QuotientGroup.eq_one_iff _).2 (principal_mem_splitRayClassExponentSubgroup c)
  have hH : WeilDeligneTheory.T.Hecke := WeilDeligneTheory.hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  have hg := WeilDeligneTheory.exists_gal hH (A := IdeleGroup₄ k ⧸ Z) (QuotientGroup.mk' Z) hμo hμp
  obtain ⟨χ0, N, hNfd, hN, hχo, hrest⟩ := hg
  obtain ⟨-, hloc⟩ := hrest
  have : FiniteDimensional ℚ N := hNfd
  let χ : Gal k →* Multiplicative (ZMod m) := e.toMonoidHom.comp χ0
  have hχ : ∀ g, χ g = e (χ0 g) := fun _ => rfl
  have rel : ∀ (v : HeightOneSpectrum (𝓞 k)) (P : Ideal AlgebraicIntegers₃) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
      (g : Gal k) (hw : (g : GQ) ∈ WeilDeligneTheory.WW k P),
      ((F.atI v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ ⟨g, hw⟩) : IdeleGroup₄ k) : IdeleGroup₄ k ⧸ Z) = χ0 g :=
    fun v P hP ho g hw => hloc v P hP ho ⟨g, hw⟩ g _ rfl (F.isLocalIdeleAtFinitePlace_localIdele v _)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · have hk : χ.ker = χ0.ker := by
      ext g
      simp only [MonoidHom.mem_ker, hχ, MulEquiv.map_eq_one_iff]
    rw [hk]
    exact hχo
  · intro v P hP ho hvS g hg
    have hgl : (g : GQ) ∈ AutomorphyLiftingStatement.loc k P := ⟨hg, g.2⟩
    obtain ⟨w, hw, hwN⟩ := WeilDeligneTheory.exists_mem_weilGroup_inv_mul_mem_gal (hP := hP) N hgl
    have hwk : w ∈ Gal k := (WeilDeligneTheory.weilGroup_le_loc (hP := hP) hw).2
    have e1 : g = ⟨w, hwk⟩ * ⟨w⁻¹ * g, mul_mem (inv_mem hwk) g.2⟩ := Subtype.ext (by simp)
    have h0 : χ0 g = 1 := by
      rw [e1, map_mul, hN ⟨w⁻¹ * g, mul_mem (inv_mem hwk) g.2⟩ hwN, ← rel v P hP ho ⟨w, hwk⟩ hw,
        (QuotientGroup.eq_one_iff _).2 (ideleAt_mem_splitRayClassExponentSubgroup_of_mem hl hvS _)]
      exact mul_one (1 : IdeleGroup₄ k ⧸ Z)
    rw [hχ, h0, map_one]
  · intro v P hP ho hvS hvl g hg
    have hII : (g : GQ) ∈ WeilDeligneTheory.LocalInertiaGroup k P := ⟨hg, g.2⟩
    have hw := WeilDeligneTheory.localInertiaGroup_le_weilGroup (hP := hP) hII
    have hod := WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ ⟨g, hw⟩
    rw [WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup (hP := hP) hII, neg_zero] at hod
    rw [hχ, ← rel v P hP ho g hw,
      (QuotientGroup.eq_one_iff _).2 (ideleAt_mem_splitRayClassExponentSubgroup_of_unit hvS hvl _ (F.mem_completionUnits_iff_valued.1 hod)), map_one]
  · intro P hP ho a
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
    have hφW : φ ∈ WeilDeligneTheory.WW k P := WeilDeligneTheory.mem_weilGroup_of_isFrob hφ
    have hφk : φ ∈ Gal k := hφ.1
    have hφD : φ ∈ CharactersWithLocalConditions.Dec P := (WeilDeligneTheory.frob_loc (hP := hP) hφ).1
    have hod := WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, u, P, hP, ho⟩ ⟨φ, hφW⟩
    rw [WeilDeligneTheory.deg_frob (hP := hP) hφ] at hod
    have hkey : χ0 ⟨φ, hφk⟩ = t := by
      rw [← rel u P hP ho ⟨φ, hφk⟩ hφW]
      have g1 := gen_rel (S := S) (l := l) (m := m) hu hul hxu
      have g2 := ideleAt_mem_splitRayClassExponentSubgroup_of_unit (S := S) (l := l) (m := m) hu hul
        (weilReciprocityMap ⟨k, inferInstance, u, P, hP, ho⟩ ⟨φ, hφW⟩ * gl u x)
        (F.mem_completionUnits_iff_valued.1 (by rw [F.mem_completionUnits_iff_ord, F.completion_ord_mul, hod, ord_local_eq_one_of_isGenAt hxu]; ring))
      have q1 := (QuotientGroup.eq_one_iff _).2 g1
      have q2 := (QuotientGroup.eq_one_iff _).2 g2
      rw [QuotientGroup.mk_mul] at q1
      rw [map_mul, QuotientGroup.mk_mul] at q2
      rw [ht]
      exact eq_of_mul_eq_one_both q2 q1
    obtain ⟨j, hj⟩ := t_gen (e.symm a)
    refine ⟨⟨φ, hφk⟩ ^ j, ?_, ?_⟩
    · rw [Subgroup.coe_zpow]
      exact zpow_mem hφD j
    · rw [hχ, map_zpow, hkey, hj, MulEquiv.apply_symm_apply]
  · intro P hP ho a
    obtain ⟨j, hj⟩ := t_gen (e.symm a)
    obtain ⟨w, hw⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, l, P, hP, ho⟩ (gl l x ^ j)
    have hod := WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, l, P, hP, ho⟩ w
    rw [hw, F.completion_ord_zpow, hx0, mul_zero] at hod
    have hII : (w : GQ) ∈ WeilDeligneTheory.LocalInertiaGroup k P := (WeilDeligneTheory.deg_eq_zero (hP := hP) w.2).1 (by simpa using hod.symm)
    refine ⟨⟨w, hII.2⟩, hII.1, ?_⟩
    rw [hχ, ← rel l P hP ho ⟨w, hII.2⟩ w.2]
    have hw' : weilReciprocityMap ⟨k, inferInstance, l, P, hP, ho⟩ ⟨(w : GQ), w.2⟩ = gl l x ^ j := hw
    rw [hw', map_zpow, QuotientGroup.mk_zpow, ← ht, hj, MulEquiv.apply_symm_apply]

end Main
end ArtinGaloisProofs.GrunwaldWangClassField
