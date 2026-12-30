import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
import Gln.ForMathlib.Compatibility.MemLp
open NumberField IsDedekindDomain Polynomial
open scoped Pointwise
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.AlgebraicClosurePlaces
open LocalCorrespondence LocalCorrespondence.LF
variable {F : Type} [Field F] [NumberField F]
abbrev FieldAlgebraicClosure (F : Type) [Field F] := AlgebraicClosure F
abbrev AbsoluteGaloisGroupOfField (F : Type) [Field F] := FieldAlgebraicClosure F ≃ₐ[F] FieldAlgebraicClosure F

theorem nmul {x : LF} (a b : x.Kb) : spectralNorm x.K x.Kb (a * b) =
    spectralNorm x.K x.Kb a * spectralNorm x.K x.Kb b := map_mul (spectralMulAlgNorm x.K x.Kb) a b
theorem spectralNorm_add_le_max₂ {x : LF} (a b : x.Kb) : spectralNorm x.K x.Kb (a + b) ≤
    max (spectralNorm x.K x.Kb a) (spectralNorm x.K x.Kb b) := isNonarchimedean_spectralNorm a b
theorem spectralNorm_le_one_of_isIntegral₂ {x : LF} {a : x.Kb} (h : IsIntegral ℤ a) : spectralNorm x.K x.Kb a ≤ 1 := by
  let : NormedField x.Kb := spectralNorm.normedField x.K x.Kb
  have : IsUltrametricDist x.Kb :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  let v : Valuation x.Kb NNReal := NormedField.valuation
  have hv : v.Integers v.valuationSubring := Valuation.valuationSubring.integers _
  exact hv.mem_of_integral h.tower_top

variable {v : RamanujanSelberg.Pl F}
def Lies (ι : FieldAlgebraicClosure F →+* (lf v).Kb) : Prop :=
  ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)
theorem nO (ι : FieldAlgebraicClosure F →+* (lf v).Kb) (z : 𝓞 (FieldAlgebraicClosure F)) : spectralNorm (lf v).K (lf v).Kb (ι z) ≤ 1 :=
  spectralNorm_le_one_of_isIntegral₂ (by convert map_isIntegral_int ι (RingOfIntegers.isIntegral_coe z) <;> first | rfl | exact Subsingleton.elim _ _)
def ix (ι : FieldAlgebraicClosure F →+* (lf v).Kb) : Ideal (𝓞 (FieldAlgebraicClosure F)) where
  carrier := {z | spectralNorm (lf v).K (lf v).Kb (ι z) < 1}
  add_mem' {a b} ha hb := by
    show spectralNorm _ _ (ι ((a + b : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F)) < 1
    rw [show ((a + b : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = a + b from rfl, map_add]
    exact (spectralNorm_add_le_max₂ _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp [spectralNorm_zero]
  smul_mem' c a ha := by
    show spectralNorm _ _ (ι ((c • a : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F)) < 1
    rw [show ((c • a : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = c * a from rfl, map_mul, nmul]
    exact (mul_le_of_le_one_left (spectralNorm_nonneg _) (nO ι c)).trans_lt ha
theorem mem_embeddingPrime_iff_spectralNorm_lt_one {ι : FieldAlgebraicClosure F →+* (lf v).Kb} {z : 𝓞 (FieldAlgebraicClosure F)} :
    z ∈ ix ι ↔ spectralNorm (lf v).K (lf v).Kb (ι z) < 1 := Iff.rfl
theorem isPrime_idealOfEmbedding (ι : FieldAlgebraicClosure F →+* (lf v).Kb) : (ix ι).IsPrime where
  ne_top' h := by
    have : (1 : 𝓞 (FieldAlgebraicClosure F)) ∈ ix ι := h ▸ Submodule.mem_top
    rw [mem_embeddingPrime_iff_spectralNorm_lt_one, show ((1 : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = 1 from rfl, map_one, spectralNorm_one] at this
    exact lt_irrefl _ this
  mem_or_mem' {a b} h := by
    rw [mem_embeddingPrime_iff_spectralNorm_lt_one, show ((a * b : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = a * b from rfl, map_mul, nmul] at h
    by_contra c
    rw [not_or] at c
    rw [le_antisymm (nO ι a) (not_lt.1 fun k => c.1 (mem_embeddingPrime_iff_spectralNorm_lt_one.2 k)),
      le_antisymm (nO ι b) (not_lt.1 fun k => c.2 (mem_embeddingPrime_iff_spectralNorm_lt_one.2 k))] at h
    simp at h
theorem under_ix_eq_asIdeal {ι : FieldAlgebraicClosure F →+* (lf v).Kb} (hι : Lies ι) : (ix ι).under (𝓞 F) = v.asIdeal := by
  refine (v.isMaximal.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _ (H := isPrime_idealOfEmbedding ι))) fun a ha => ?_).symm
  show spectralNorm _ _ (ι ((algebraMap (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) a : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F)) < 1
  rw [show ((algebraMap (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) a : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = algebraMap F (FieldAlgebraicClosure F) (a : F) from rfl, hι,
    spectralNorm_extends]
  exact (FinitePlace.norm_lt_one_iff_mem F v a).2 ha

theorem coe_smul (g : AbsoluteGaloisGroupOfField F) (x : 𝓞 (FieldAlgebraicClosure F)) : ((g • x : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = g x := rfl

theorem trans_primes (P Q : Ideal (𝓞 (FieldAlgebraicClosure F))) [P.IsPrime] [Q.IsPrime] (h : P.under (𝓞 F) = Q.under (𝓞 F)) :
    ∃ g : AbsoluteGaloisGroupOfField F, Q = g • P := by
  let _ : TopologicalSpace (𝓞 (FieldAlgebraicClosure F)) := ⊥
  have : DiscreteTopology (𝓞 (FieldAlgebraicClosure F)) := ⟨rfl⟩
  have : SMulCommClass (AbsoluteGaloisGroupOfField F) (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) := ⟨fun g a x => by
    refine RingOfIntegers.ext ?_
    show g ((algebraMap (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) a * x : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = _
    show g (algebraMap F (FieldAlgebraicClosure F) (a : F) * x) = algebraMap F (FieldAlgebraicClosure F) (a : F) * g x
    rw [map_mul, AlgEquiv.commutes]⟩
  have : ContinuousSMul (AbsoluteGaloisGroupOfField F) (𝓞 (FieldAlgebraicClosure F)) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    have : FiniteDimensional F (IntermediateField.adjoin F {(x : FieldAlgebraicClosure F)}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen
      (IntermediateField.adjoin F {(x : FieldAlgebraicClosure F)}))
    intro g hg
    refine RingOfIntegers.ext ?_
    exact hg ⟨_, IntermediateField.mem_adjoin_simple_self F _⟩
  have : Algebra.IsInvariant (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) (AbsoluteGaloisGroupOfField F) := ⟨fun x hx => by
    have hb : (x : FieldAlgebraicClosure F) ∈ (⊥ : IntermediateField F (FieldAlgebraicClosure F)) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 fun g => congrArg Subtype.val (hx g)
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hb
    have hi : IsIntegral ℤ a := by
      refine (isIntegral_algHom_iff (algebraMap F (FieldAlgebraicClosure F)).toIntAlgHom (RingHom.injective _)).1 ?_
      show IsIntegral ℤ (algebraMap F (FieldAlgebraicClosure F) a)
      rw [ha]
      exact RingOfIntegers.isIntegral_coe x
    exact ⟨⟨a, hi⟩, RingOfIntegers.ext ha⟩⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q h

theorem exists_emb (v : RamanujanSelberg.Pl F) (P : Ideal (𝓞 (FieldAlgebraicClosure F))) (hP : P.IsPrime) (hu : P.under (𝓞 F) = v.asIdeal) :
    ∃ ι : FieldAlgebraicClosure F →+* (lf v).Kb, Lies ι ∧ ix ι = P := by
  let j : FieldAlgebraicClosure F →ₐ[F] (lf v).Kb := IsAlgClosed.lift
  have hj : Lies (v := v) j.toRingHom := fun a => by
    show j (algebraMap F _ a) = _
    rw [j.commutes, IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb]
  have := isPrime_idealOfEmbedding j.toRingHom
  obtain ⟨g, hg⟩ := trans_primes (ix j.toRingHom) P ((under_ix_eq_asIdeal hj).trans hu.symm)
  refine ⟨j.toRingHom.comp (g⁻¹ : AbsoluteGaloisGroupOfField F).toAlgHom.toRingHom, fun a => ?_, ?_⟩
  · show j.toRingHom ((g⁻¹ : AbsoluteGaloisGroupOfField F) (algebraMap F _ a)) = _
    rw [AlgEquiv.commutes]
    exact hj a
  · ext z
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl

theorem exists_res {ι : FieldAlgebraicClosure F →+* (lf v).Kb} (hι : Lies ι) (w : (lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) :
    ∃ g : AbsoluteGaloisGroupOfField F, ∀ z, ι (g z) = w (ι z) := by
  let _ : Algebra (FieldAlgebraicClosure F) (lf v).Kb := ι.toAlgebra
  have : IsScalarTower F (FieldAlgebraicClosure F) (lf v).Kb := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb]
    exact (hι a).symm
  exact ⟨(w.restrictScalars F).restrictNormal (FieldAlgebraicClosure F), fun z => (w.restrictScalars F).restrictNormal_commutes (FieldAlgebraicClosure F) z⟩

def ofInt (z : FieldAlgebraicClosure F) (h : IsIntegral ℤ z) : 𝓞 (FieldAlgebraicClosure F) := ⟨z, h⟩

theorem exists_root (v : RamanujanSelberg.Pl F) (P : Ideal (𝓞 (FieldAlgebraicClosure F))) (hP : P.IsPrime) (hu : P.under (𝓞 F) = v.asIdeal)
    (x : 𝓞 (FieldAlgebraicClosure F)) : ∃ (ζ : 𝓞 (FieldAlgebraicClosure F)) (m : ℕ), 0 < m ∧
      (ζ : FieldAlgebraicClosure F) ^ (lf v).q ^ m = ζ ∧ x - ζ ∈ P := by
  have hm : P.LiesOver v.asIdeal := ⟨hu.symm⟩
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have : Algebra.IsIntegral (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) := ⟨fun y => by
    have h := RingOfIntegers.isIntegral_coe y
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (𝓞 F) (𝓞 (FieldAlgebraicClosure F)) (FieldAlgebraicClosure F))
      RingOfIntegers.coe_injective).1 h.tower_top⟩
  have hmax : P.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 F) P (by
    rw [← Ideal.under_def, hu]; exact v.isMaximal)
  let _ := Ideal.Quotient.field P
  let k := 𝓞 F ⧸ v.asIdeal
  have : Algebra.IsIntegral k (𝓞 (FieldAlgebraicClosure F) ⧸ P) := inferInstance
  set xb : 𝓞 (FieldAlgebraicClosure F) ⧸ P := Ideal.Quotient.mk P x
  have : Finite k := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let E := IntermediateField.adjoin k {xb}
  have : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : Finite E := Module.finite_of_finite k
  let _ : Fintype E := Fintype.ofFinite E
  have hq : Fintype.card E = (lf v).q ^ Module.finrank k E := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k)]
    rfl
  set N := (lf v).q ^ Module.finrank k E with hN
  have hpos : 0 < Module.finrank k E := Module.finrank_pos
  have hN1 : 1 < N := hq ▸ Fintype.one_lt_card
  have hx : x ^ N - x ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    have h := FiniteField.pow_card (⟨xb, IntermediateField.mem_adjoin_simple_self k xb⟩ : E)
    rw [hq] at h
    exact congrArg Subtype.val h
  let p : (FieldAlgebraicClosure F)[X] := X ^ N - X
  have hp : p.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1)
  have hr : ∀ z ∈ p.roots, z ^ N = z := fun z hz => by
    have := (mem_roots hp.ne_zero).1 hz
    simpa [p, sub_eq_zero] using this
  have hi : ∀ z ∈ p.roots, IsIntegral ℤ z := fun z hz =>
    ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1), by simp [hr z hz]⟩
  let L : Multiset (𝓞 (FieldAlgebraicClosure F)) := p.roots.attach.map fun z => ofInt z.1 (hi z.1 z.2)
  have hprod : (L.map fun z => x - z).prod = x ^ N - x := by
    refine RingOfIntegers.ext ?_
    have e := (IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp (x : FieldAlgebraicClosure F)
    show algebraMap (𝓞 (FieldAlgebraicClosure F)) (FieldAlgebraicClosure F) _ = algebraMap (𝓞 (FieldAlgebraicClosure F)) (FieldAlgebraicClosure F) _
    rw [map_multiset_prod, map_sub, map_pow, Multiset.map_map]
    simp only [L]
    rw [Multiset.map_map]
    simp only [p, eval_sub, eval_pow, eval_X] at e
    refine Eq.trans ?_ e.symm
    conv_rhs => rw [← Multiset.attach_map_val p.roots, Multiset.map_map]
    rfl
  have hmem : (L.map fun z => x - z).prod ∈ P := hprod ▸ hx
  obtain ⟨y, hy, hyP⟩ := hP.multiset_prod_mem_iff_exists_mem _ |>.1 hmem
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hζ
  exact ⟨ofInt z.1 (hi z.1 z.2), _, hpos, hr z.1 z.2, hyP⟩

theorem congr_pow {P : Ideal (𝓞 (FieldAlgebraicClosure F))} (hP : P.IsPrime) (hu : P.under (𝓞 F) = v.asIdeal) (g : AbsoluteGaloisGroupOfField F)
    (hg : ∀ y ∈ P, g • y ∈ P) (a : ℕ)
    (hζ : ∀ (ζ : FieldAlgebraicClosure F) (m : ℕ), 0 < m → ζ ^ (lf v).q ^ m = ζ → g ζ = ζ ^ a) (x : 𝓞 (FieldAlgebraicClosure F)) :
    g • x - x ^ a ∈ P := by
  obtain ⟨ζ, m, hm, hz, hxz⟩ := exists_root v P hP hu x
  have e : g • ζ = ζ ^ a := RingOfIntegers.ext (hζ _ m hm hz)
  have h1 : g • x - ζ ^ a ∈ P := by
    have := hg _ hxz
    rwa [smul_sub, e] at this
  have h2 : x ^ a - ζ ^ a ∈ P := Ideal.mem_of_dvd P (sub_dvd_pow_sub_pow x ζ a) hxz
  simpa using P.sub_mem h1 h2

theorem weilGroup_apply_of_pow_q_pow_eq_self {x : LF} (w : x.W) {ζ : x.Kb} {m : ℕ} (hm : 0 < m) (hz : ζ ^ x.q ^ m = ζ) :
    (deg w = 0 → w.1.1 ζ = ζ) ∧ (deg w = -1 → w.1.1 (ζ ^ x.q) = ζ) := by
  let U := {u : x.Kb // u ^ x.q ^ m = u}
  let f : Equiv.Perm U :=
    { toFun := fun u => ⟨u.1 ^ x.q, by rw [← pow_mul, mul_comm, pow_mul, u.2]⟩
      invFun := fun u => ⟨u.1 ^ x.q ^ (m - 1), by rw [← pow_mul, mul_comm, pow_mul, u.2]⟩
      left_inv := fun u => Subtype.ext (by
        show (u.1 ^ x.q) ^ x.q ^ (m - 1) = u.1
        rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hm, u.2])
      right_inv := fun u => Subtype.ext (by
        show (u.1 ^ x.q ^ (m - 1)) ^ x.q = u.1
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm, u.2]) }
  have key : ∀ a (ha : a ∈ x.W), ∀ u : U, a.1 u.1 = ((f ^ a.2.toAdd) u).1 := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      intro u
      rw [h.1, toAdd_ofAdd, zpow_one]
      exact h.2 u.1 m hm u.2
    | one =>
      intro u
      show u.1 = _
      simp
    | mul a b _ _ iha ihb =>
      intro u
      show a.1 (b.1 u.1) = _
      rw [ihb u, iha, Prod.snd_mul, toAdd_mul, zpow_add, Equiv.Perm.mul_apply]
    | inv a _ iha =>
      intro u
      have h := iha ((f ^ (-a.2.toAdd)) u)
      rw [zpow_neg, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
      show a.1.symm u.1 = _
      rw [Prod.snd_inv, toAdd_inv, zpow_neg]
      exact (AlgEquiv.symm_apply_eq _).2 h.symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := key w.1 w.2 ⟨ζ, hz⟩
    rw [show w.1.2.toAdd = 0 from h, zpow_zero] at this
    exact this
  · have := key w.1 w.2 (f ⟨ζ, hz⟩)
    rw [show w.1.2.toAdd = -1 from h, zpow_neg_one, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
    exact this

theorem deg_zero {ι : FieldAlgebraicClosure F →+* (lf v).Kb} (hι : Lies ι) {w : (lf v).W} (hw : deg w = 0) {g : AbsoluteGaloisGroupOfField F}
    (hg : ∀ z, ι (g z) = w.1.1 (ι z)) (x : 𝓞 (FieldAlgebraicClosure F)) : g • x - x ∈ ix ι := by
  have hs : ∀ y ∈ ix ι, g • y ∈ ix ι := fun y hy => by
    rw [mem_embeddingPrime_iff_spectralNorm_lt_one, coe_smul, hg, ← spectralNorm_eq_of_equiv]
    exact hy
  have := congr_pow (isPrime_idealOfEmbedding ι) (under_ix_eq_asIdeal hι) g hs 1 (fun ζ m hm hz => ι.injective (by
    rw [hg, pow_one]
    exact (weilGroup_apply_of_pow_q_pow_eq_self w hm (by rw [← map_pow, hz])).1 hw)) x
  rwa [pow_one] at this

theorem deg_neg_one {ι : FieldAlgebraicClosure F →+* (lf v).Kb} (hι : Lies ι) {w : (lf v).W} (hw : deg w = -1) {g σ : AbsoluteGaloisGroupOfField F}
    (hg : ∀ z, ι (g z) = w.1.1 (ι z))
    (hσ : ∀ x : 𝓞 (FieldAlgebraicClosure F), σ • x - x ^ Ideal.absNorm v.asIdeal ∈ ix ι) (x : 𝓞 (FieldAlgebraicClosure F)) :
    (g * σ) • x - x ∈ ix ι := by
  have hs : ∀ y ∈ ix ι, g • y ∈ ix ι := fun y hy => by
    rw [mem_embeddingPrime_iff_spectralNorm_lt_one, coe_smul, hg, ← spectralNorm_eq_of_equiv]
    exact hy
  have hs' : ∀ y ∈ ix ι, g⁻¹ • y ∈ ix ι := fun y hy => by
    rw [mem_embeddingPrime_iff_spectralNorm_lt_one, coe_smul, spectralNorm_eq_of_equiv w.1.1, ← hg,
      show g ((g⁻¹ : AbsoluteGaloisGroupOfField F) (y : FieldAlgebraicClosure F)) = y from g.apply_symm_apply _]
    exact hy
  have h1 := congr_pow (isPrime_idealOfEmbedding ι) (under_ix_eq_asIdeal hι) g⁻¹ hs' (lf v).q (fun ζ m hm hz => by
    apply g.injective
    rw [show g ((g⁻¹ : AbsoluteGaloisGroupOfField F) ζ) = ζ from g.apply_symm_apply _]
    apply ι.injective
    rw [hg, map_pow]
    exact ((weilGroup_apply_of_pow_q_pow_eq_self w hm (by rw [← map_pow, hz])).2 hw).symm) x
  have h2 := hs _ (Ideal.sub_mem _ (hσ x) h1)
  rw [show (lf v).q = Ideal.absNorm v.asIdeal from rfl, sub_sub_sub_cancel_right, smul_sub, smul_inv_smul,
    ← mul_smul] at h2
  exact h2

end ArtinGaloisProofs.AlgebraicClosurePlaces
end
