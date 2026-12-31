import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
section
open NumberField IsDedekindDomain Filter
open scoped Classical Topology WithZeroTopology Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence.fx
open WeilDeligneTheory BaseChangeAndInduction WithZero AutomorphicTensorProduct.InducedTypeExistence
variable {x : Pt}
def FiniteOrderCharacters (x : Pt) : Subgroup (Chr x) where
  carrier := {χ | Continuous χ ∧ IsOfFinOrder χ}
  one_mem' := ⟨continuous_const, IsOfFinOrder.one⟩
  mul_mem' {a b} h h' := ⟨show Continuous fun t => a t * b t from h.1.mul h'.1, h.2.mul h'.2⟩
  inv_mem' {a} h := ⟨show Continuous fun t => (a t)⁻¹ from h.1.inv, h.2.inv⟩
def CharactersFixedOnUnits (e : x.K ≃+* x.K) : Subgroup (FiniteOrderCharacters x) where
  carrier := {χ | ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → (χ : Chr x) (WeilDeligneTheory.A.un e.toRingHom u) = (χ : Chr x) u}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} h h' := fun u hu => by
    simp only [Subgroup.coe_mul, MonoidHom.mul_apply, h u hu, h' u hu]
  inv_mem' {a} h := fun u hu => by
    simp only [Subgroup.coe_inv, MonoidHom.inv_apply, h u hu]
theorem Uj_antitone {i j : ℕ} (h : i ≤ j) : HigherUnitGroup₂ x j ≤ HigherUnitGroup₂ x i := fun u hu => by
  have h1 : Valued.v ((u : x.K) - 1) < exp (-(j : ℤ)) := hu
  show Valued.v ((u : x.K) - 1) < exp (-(i : ℤ))
  exact h1.trans_le (by rw [exp_le_exp]; omega)
theorem small_fix (e : x.K ≃+* x.K) {j : ℕ} (h : ∀ u ∈ HigherUnitGroup₂ x j, WeilDeligneTheory.A.un e.toRingHom u = u) {c : x.K}
    (hc : Valued.v c < exp (-(j : ℤ))) : e c = c := by
  have h1 : Valued.v c < 1 := hc.trans_le (by rw [← exp_zero, exp_le_exp]; omega)
  have h2 : (1 + c) ≠ 0 := fun h0 => by
    have := Valuation.map_one_add_of_lt (Valued.v : Valuation x.K _) h1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have h3 := congrArg Units.val (h (Units.mk0 _ h2) (by
    show Valued.v ((1 + c) - 1) < _
    simpa using hc))
  have h4 : e (1 + c) = 1 + c := h3
  rw [map_add, map_one] at h4
  exact add_left_cancel h4
theorem fix_of (e : x.K ≃+* x.K) {j : ℕ} (h : ∀ u ∈ HigherUnitGroup₂ x j, WeilDeligneTheory.A.un e.toRingHom u = u) : ∀ a, e a = a := by
  intro a
  by_cases a0 : a = 0
  · rw [a0, map_zero]
  obtain ⟨π, hπ⟩ := F.ex_pi x.v
  have vπ : ∀ n : ℕ, Valued.v ((π : x.K) ^ n) = exp (-(n : ℤ)) := fun n => by
    have := F.completion_valued_eq_exp_neg_ord₂ π
    rw [map_pow, this, hπ, ← WithZero.exp_nsmul]
    simp
  have v0 : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 a0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = j + 1 + |log (Valued.v a)| := ⟨(j + 1 + (log (Valued.v a)).natAbs), by simp⟩
  have c1 : Valued.v ((π : x.K) ^ n) < exp (-(j : ℤ)) := by
    rw [vπ, exp_lt_exp]
    have := abs_nonneg (log (Valued.v a))
    omega
  have c2 : Valued.v ((π : x.K) ^ n * a) < exp (-(j : ℤ)) := by
    rw [map_mul, vπ]
    rw [← exp_log v0, ← exp_add, exp_lt_exp]
    have := le_abs_self (log (Valued.v a))
    omega
  have e1 := small_fix e h c1
  have e2 := small_fix e h c2
  rw [map_mul, e1] at e2
  exact mul_left_cancel₀ (pow_ne_zero _ π.ne_zero) e2
theorem mem_finiteOrderCharacters {χ : Chr x} : χ ∈ FiniteOrderCharacters x ↔ Continuous χ ∧ IsOfFinOrder χ := ⟨fun h => h, fun h => h⟩
theorem not_fin (e : x.K ≃+* x.K) (hv : ∀ a, Valued.v (e a) = Valued.v a) (hn : ∃ a, e a ≠ a) :
    ¬ (CharactersFixedOnUnits e).FiniteIndex := by
  intro hf
  obtain ⟨m, hm⟩ : ∃ m, m = (CharactersFixedOnUnits e).index := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ hf.index_ne_zero
  let t : x.Kˣ → x.Kˣ := fun u => WeilDeligneTheory.A.un e.toRingHom u * u⁻¹
  have key : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → t u ^ m = 1 := by
    intro u hu
    by_contra hy
    obtain ⟨ξ, c, ⟨n, n0, hn'⟩, h1⟩ := ex_sep hy
    have fo : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext fun a => by simpa using hn' a⟩
    have := Subgroup.pow_index_mem (CharactersFixedOnUnits e) (⟨ξ, mem_finiteOrderCharacters.2 ⟨c, fo⟩⟩ : FiniteOrderCharacters x) u hu
    simp only [Subgroup.coe_pow, MonoidHom.pow_apply, ← hm] at this
    apply h1
    simp only [t, map_pow, map_mul, map_inv, mul_pow, inv_pow]
    rw [this, mul_inv_cancel]
  have : NeZero m := ⟨m0⟩
  let f : rootsOfUnity m x.K → ℕ := fun ζ => if h : (ζ : x.Kˣ) = 1 then 0 else (ex_j h).choose
  obtain ⟨j, hj⟩ := (Set.finite_range f).bddAbove
  have ht : ∀ u ∈ HigherUnitGroup₂ x j, WeilDeligneTheory.A.un e.toRingHom u ∈ HigherUnitGroup₂ x j := fun u hu => by
    show Valued.v ((e (u : x.K)) - 1) < _
    have : e (u : x.K) - 1 = e ((u : x.K) - 1) := by simp
    rw [this, hv]; exact hu
  have hfix : ∀ u ∈ HigherUnitGroup₂ x j, WeilDeligneTheory.A.un e.toRingHom u = u := fun u hu => by
    have h1 : Valued.v (u : x.K) = 1 := v_one hu
    have h2 : t u ∈ HigherUnitGroup₂ x j := (HigherUnitGroup₂ x j).mul_mem (ht u hu) (inv_mem hu)
    have h3 : t u ∈ rootsOfUnity m x.K := (mem_rootsOfUnity _ _).2 (key u h1)
    by_contra h4
    have h5 : t u ≠ 1 := fun h => h4 (mul_inv_eq_one.1 h)
    have h6 : f ⟨_, h3⟩ ≤ j := hj ⟨_, rfl⟩
    simp only [f, dif_neg h5] at h6
    exact (ex_j h5).choose_spec (Uj_antitone h6 h2)
  obtain ⟨a, ha⟩ := hn
  exact ha (fix_of e hfix a)
theorem avoid (T : Finset (x.K ≃+* x.K)) (hT : ∀ e ∈ T, (∀ a, Valued.v (e a) = Valued.v a) ∧ ∃ a, e a ≠ a) :
    ∃ χ : Chr x, Continuous χ ∧ IsOfFinOrder χ ∧ ∀ e ∈ T, ∃ u : x.Kˣ, Valued.v (u : x.K) = 1 ∧
      χ (WeilDeligneTheory.A.un e.toRingHom u) ≠ χ u := by
  by_contra hall
  push Not at hall
  have hc : ⋃ e ∈ T, (1 : FiniteOrderCharacters x) • ((CharactersFixedOnUnits e : Subgroup (FiniteOrderCharacters x)) : Set (FiniteOrderCharacters x)) = Set.univ := by
    refine Set.eq_univ_of_forall fun χ => ?_
    obtain ⟨e, he, h⟩ := hall χ (mem_finiteOrderCharacters.1 χ.2).1 (mem_finiteOrderCharacters.1 χ.2).2
    simp only [Set.mem_iUnion, one_smul]
    exact ⟨e, he, h⟩
  obtain ⟨e, he, hf⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := CharactersFixedOnUnits) (g := fun _ => 1) hc
  exact not_fin e (hT e he).1 (hT e he).2 hf
end LocalLanglandsCorrespondence.fx
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Topology Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence.fx
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
theorem ex_sig {K : Fld} {g : G} (h : ∀ t ∈ Gal K, g * t * g⁻¹ ∈ Gal K) (h' : ∀ t ∈ Gal K, g⁻¹ * t * g ∈ Gal K) :
    ∃ σ : K ≃+* K, ∀ a, (σ a : Qb) = g a := by
  have e : K.map g.toAlgHom = K := by
    refine le_antisymm ?_ fun a ha => ⟨g⁻¹ a, mem_of_fixed fun t ht => ?_, by simp⟩
    · rintro _ ⟨a, ha, rfl⟩
      refine mem_of_fixed fun t ht => ?_
      have := mem_Gal.1 (h' t ht) a ha
      have := congrArg g this
      simpa using this
    · have := mem_Gal.1 (h t ht) a ha
      have := congrArg (g⁻¹ : G) this
      simpa using this
  refine ⟨((K.equivMap g.toAlgHom).trans (IntermediateField.equivOfEq e)).toRingEquiv, fun a => rfl⟩
theorem fin_aut (K : Fld) [NumberField K] : Finite (K ≃+* K) :=
  Finite.of_injective (fun σ : K ≃+* K => RingHom.toRatAlgHom (σ : K →+* K)) fun _ _ h =>
    RingEquiv.ext fun x => DFunLike.congr_fun h x
end LocalLanglandsCorrespondence.fx
namespace LocalLanglandsCorrespondence
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction fx
theorem regCh (_ : GaloisWeilCharacterProperties) : ExistsRegularChar := by
  intro x y l hn
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  obtain ⟨M, hM, le, nm⟩ := exists_normal y.k
  have : (Gal M).Normal := ⟨fun x hx g => nm g x hx⟩
  obtain ⟨z, lz, zD, zG⟩ := ClassFieldsTheory.S.model hM le
  obtain ⟨F0, f0, -, eW, er⟩ := ClassFieldsTheory.D.deg1 hc lz zD
  have yD : ∀ g ∈ x.D, ∀ t ∈ Gal z.k, g * t * g⁻¹ ∈ Gal z.k := fun g hg t ht => by
    rw [zG] at ht ⊢
    obtain ⟨u, hu, n, hn', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ht
    rw [show g * (u * n) * g⁻¹ = (g * u * g⁻¹) * (g * n * g⁻¹) by group]
    exact mul_mem (Subgroup.mem_sup_left (hn g hg u hu)) (Subgroup.mem_sup_right (nm g n hn'))
  have := fin_aut z.k
  let T0 : Set (z.k ≃+* z.k) := {σ | ∃ g ∈ x.D, g ∉ y.D ∧ ∀ a, (σ a : Qb) = g a}
  have hgP : ∀ g ∈ x.D, z.P = g • z.P := fun g hg => by
    have : g ∈ Dec z.P := by rw [← lz.2, ← l.2]; exact hg.1
    exact this.symm
  have ec : ∀ σ : z.k ≃+* z.k, ∃ c : z.K ≃+* z.K, σ ∈ T0 → WeilDeligneTheory.F.Ex σ.toRingHom c.toRingHom := fun σ => by
    by_cases h : σ ∈ T0
    · obtain ⟨g, hg, -, hs⟩ := h
      obtain ⟨c, hc'⟩ := WeilDeligneTheory.A.exists_localTransport (x := z) (x' := z) (σ := σ) hs (hgP g hg)
      exact ⟨c, fun _ => hc'.ex⟩
    · exact ⟨RingEquiv.refl _, fun e => absurd e h⟩
  choose c hcE using ec
  have tp : ∀ (σ : z.k ≃+* z.k) (g : G), g ∈ x.D → (∀ a, (σ a : Qb) = g a) → σ ∈ T0 → WeilDeligneTheory.A.Tp z z g σ (c σ) := fun σ g hg hs h =>
    ⟨hs, hgP g hg, hcE σ h⟩
  have hT : ∀ e ∈ (Set.toFinite T0).toFinset.image fun σ => (c σ).symm,
      (∀ a, Valued.v (e a) = Valued.v a) ∧ ∃ a, e a ≠ a := by
    intro e he
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 he
    have hσ : σ ∈ T0 := (Set.Finite.mem_toFinset _).1 hσ
    obtain ⟨g, hg, hy, hs⟩ := id hσ
    have t := tp σ g hg hs hσ
    refine ⟨fun a => ?_, ?_⟩
    · rw [← t.val]; simp
    by_contra hall
    push Not at hall
    refine hy (zD.le ⟨?_, ?_⟩)
    · rw [← lz.2, ← l.2] ; exact hg.1
    · refine mem_Gal.2 fun a ha => ?_
      have h1 := (hcE σ hσ).2 ⟨a, ha⟩
      have h2 : c σ (algebraMap z.k z.K ⟨a, ha⟩) = algebraMap z.k z.K ⟨a, ha⟩ := by
        have := hall (c σ (algebraMap z.k z.K ⟨a, ha⟩))
        simpa using this.symm
      have h3 : σ ⟨a, ha⟩ = ⟨a, ha⟩ := (algebraMap z.k (z.v.adicCompletion z.k)).injective (h1.symm.trans h2)
      have h4 := hs ⟨a, ha⟩
      rw [h3] at h4
      exact h4.symm
  obtain ⟨χ, cχ, oχ, hχ⟩ := avoid _ hT
  refine ⟨χ.comp (WeilDeligneTheory.A.un F0.toRingHom), cχ.comp (Continuous.units_map _ f0.1), ?_, ?_⟩
  · obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 oχ
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext fun a => by
      simpa using DFunLike.congr_fun e (WeilDeligneTheory.A.un F0.toRingHom a)⟩
  intro g hg hy
  obtain ⟨σ, hs⟩ := ex_sig (yD g hg) (fun t ht => by simpa using yD g⁻¹ (inv_mem hg) t ht)
  have hσ : σ ∈ T0 := ⟨g, hg, hy, hs⟩
  have t := tp σ g hg hs hσ
  obtain ⟨u, hu, hne⟩ := hχ _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 hσ))
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj z u
  have q := congrFun (ClassFieldsTheory.X.weilCharacter_transport hc t χ) w
  have hw2 : g⁻¹ * (w : G) * g ∈ z.W := (ClassFieldsTheory.X.mem_weilGroup_transport_iff hc t w).1 w.2
  have key : ∀ v : z.W, chQ y (χ.comp (WeilDeligneTheory.A.un F0.toRingHom)) v = chQ z χ v := fun v => by
    have hv : (v : G) ∈ y.W := eW ▸ v.2
    have e1 := er ⟨v, hv⟩ v rfl
    rw [DefiniteUnitaryGroup.weilCharacter_apply χ v, e1]
    exact DefiniteUnitaryGroup.weilCharacter_apply (χ.comp (WeilDeligneTheory.A.un F0.toRingHom)) ⟨v, hv⟩
  rw [restrictConjCharacter_of_mem w.2, DefiniteUnitaryGroup.weilCharacter_apply] at q
  have hw : (w : G) ∈ LocalInertiaGroup z.k z.P := LocalCoefficients.Lift.mem_inertia_of_norm_recL_eq_one z (by
    have := SymplecticTransfer.norm_of_val _ (hu.trans WithZero.exp_zero.symm)
    simpa using this)
  refine ⟨w, ⟨lz.2 ▸ hw.1, Gal_anti lz.1 hw.2⟩, ?_⟩
  rw [key ⟨_, hw2⟩, key w]
  show chQ z χ (g⁻¹ * w * g) ≠ _
  rw [q, DefiniteUnitaryGroup.weilCharacter_apply]
  exact fun e => hne (Units.ext e)
end LocalLanglandsCorrespondence
end
end
