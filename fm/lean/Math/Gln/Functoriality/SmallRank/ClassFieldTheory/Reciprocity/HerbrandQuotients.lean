import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNormCompatibility
import Mathlib.Analysis.SpecialFunctions.Exponential
section
open Subgroup
namespace ClassFieldsTheory.B
variable {M' M M'' : Type} [CommGroup M'] [CommGroup M] [CommGroup M''] {i : M' →* M} {p : M →* M''}
  {f' g' : M' →* M'} {f g : M →* M} {f'' g'' : M'' →* M''}
lemma h_mid (N : Subgroup M) (h : f.comp g = 1) :
    g.range.relIndex f.ker = g.range.relIndex (f.ker ⊓ N) * (g.range ⊔ N).relIndex f.ker := by
  have l : g.range ≤ f.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
  rw [← relIndex_sup_left (f.ker ⊓ N), ← inf_relIndex_right (g.range ⊔ N), inf_comm (g.range ⊔ N),
    show f.ker ⊓ (g.range ⊔ N) = g.range ⊔ f.ker ⊓ N by
      rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm],
    relIndex_mul_relIndex _ _ _ le_sup_left (sup_le l inf_le_left)]
lemma h_sub (hi : Function.Injective i) (h : f.comp g = 1) (e1 : i.comp f' = f.comp i) (e2 : i.comp g' = g.comp i) :
    g'.range.relIndex f'.ker = (i.range.map g).relIndex (i.range ⊓ g.range) * g.range.relIndex (f.ker ⊓ i.range) := by
  have l : g.range ≤ f.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
  have a : g'.range.map i = i.range.map g := by rw [MonoidHom.map_range, MonoidHom.map_range, e2]
  have b : f'.ker.map i = f.ker ⊓ i.range := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(DFunLike.congr_fun e1 y).symm.trans (by simpa using congrArg i hy), y, rfl⟩
    · rintro ⟨hy, y, rfl⟩
      exact ⟨y, hi ((DFunLike.congr_fun e1 y).trans (by simpa using hy)), rfl⟩
  rw [← relIndex_map_map_of_injective _ _ hi, a, b, ← inf_relIndex_right g.range,
    show g.range ⊓ (f.ker ⊓ i.range) = i.range ⊓ g.range by rw [← inf_assoc, inf_eq_left.2 l, inf_comm],
    relIndex_mul_relIndex _ _ _ (le_inf (a ▸ map_le_range _ _) (map_le_range _ _))
      (le_inf (inf_le_right.trans l) inf_le_left)]
lemma h_quo (hp : Function.Surjective p) (h : f.comp g = 1) (e1 : p.comp f = f''.comp p) (e2 : p.comp g = g''.comp p) :
    g''.range.relIndex f''.ker = (g.range ⊔ p.ker).relIndex f.ker * (p.ker.map f).relIndex (p.ker ⊓ f.range) := by
  have l : g.range ≤ f.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
  have a : g''.range = g.range.map p := by
    rw [MonoidHom.map_range, e2, ← MonoidHom.map_range, p.range_eq_top_of_surjective hp, MonoidHom.range_eq_map]
  have b : f''.ker = (p.ker.comap f).map p := by
    rw [MonoidHom.comap_ker, e1, ← MonoidHom.comap_ker, map_comap_eq_self_of_surjective hp]
  have c : p.ker ≤ p.ker.comap f := fun x hx => by
    simpa [show p x = 1 from hx] using DFunLike.congr_fun e1 x
  have d : f.ker ≤ p.ker.comap f := fun x hx => by simp [show f x = 1 from hx]
  rw [a, b, relIndex_map_map, sup_eq_left.2 c, inf_comm p.ker, ← map_comap_eq, relIndex_map_map, sup_eq_left.2 d,
    ← relIndex_mul_relIndex _ (p.ker ⊔ f.ker) _ (by rw [sup_comm]; exact sup_le_sup_left l _) (sup_le c d),
    ← relIndex_sup_right f.ker, sup_comm g.range, sup_comm f.ker, sup_right_comm, sup_assoc, sup_eq_left.2 l]
lemma h_fin [Finite M] (h : f.comp g = 1) : g.range.relIndex f.ker * (Nat.card g.range * Nat.card f.range) = Nat.card M := by
  have l : g.range ≤ f.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
  rw [← f.ker.card_mul_index, index_ker, ← mul_assoc, ← relIndex_bot_left, ← relIndex_bot_left f.ker,
    ← relIndex_mul_relIndex _ _ _ bot_le l, mul_comm (relIndex ⊥ _)]
end ClassFieldsTheory.B
namespace ClassFieldsTheory
theorem herbrandQuotientProperties_holds : T.HerbrandQuotientMultiplicativity := fun M' M M'' _ _ _ i p f' g' f g f'' g'' hi hp e fg gf a b c d => by
  dsimp only
  have fin : Finite M → g.range.relIndex f.ker = f.range.relIndex g.ker ∧ g.range.relIndex f.ker ≠ 0 := fun _ => by
    have x := B.h_fin fg
    have y := B.h_fin gf
    have z : Nat.card M ≠ 0 := Nat.card_pos.ne'
    rw [mul_comm (Nat.card f.range)] at y
    exact ⟨mul_right_cancel₀ (right_ne_zero_of_mul (x ▸ z)) (x.trans y.symm), left_ne_zero_of_mul (x ▸ z)⟩
  refine ⟨?_, ?_, ?_, ?_, fin⟩ <;>
  rw [B.h_sub hi fg a b, B.h_sub hi gf b a, B.h_quo hp fg c d, B.h_quo hp gf d c, e,
    B.h_mid p.ker fg, B.h_mid p.ker gf]
  · simp only [mul_ne_zero_iff]; tauto
  · simp only [mul_ne_zero_iff]; tauto
  · simp only [mul_ne_zero_iff]; tauto
  · intro _ _; ring
end ClassFieldsTheory
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace ClassFieldsTheory.Loc
variable {x y z : Pt}
def IsGaloisWithDecompositionGroup (x y : Pt) (f : x.K →+* y.K) : Prop :=
  letI := f.toAlgebra; IsGalois x.K y.K ∧ ∃ r : x.D →* (y.K ≃ₐ[x.K] y.K), Function.Surjective r ∧
    (∀ g, r g = 1 ↔ (g : G) ∈ y.D) ∧ (∀ g b, Valued.v (r g b) = Valued.v b) ∧
    ∀ (g : x.D) (a b : y.k), (b : Qb) = (g : G) a → r g (algebraMap y.k y.K a) = algebraMap y.k y.K b
lemma rel_ne (h : x.IsLocalExtension y) : y.D.relIndex x.D ≠ 0 := by
  obtain ⟨f, hf⟩ := (ext x y h).exists
  rw [← locDeg h hf]
  let _ := f.toAlgebra
  have := fin_ext h.1 hf
  exact Module.finrank_pos.ne'
lemma alg_inj (x : Pt) : Function.Injective (algebraMap x.k x.K) := (algebraMap x.k x.K).injective
lemma gal_top (h : x.IsLocalExtension z) [Normal ℚ z.k] {f} (hf : x.IsExt z f) : IsGaloisWithDecompositionGroup x z f := by
  let _ := f.toAlgebra
  have := fin_ext h.1 hf
  have hσ : ∀ (g : G) (a : z.k), ((g.restrictNormal z.k).toRingEquiv a : Qb) = g a := fun g a =>
    g.restrictNormal_commutes z.k a
  choose F hF using fun g : x.D => A.exists_localTransport (x := z) (x' := z) (hσ g)
    (by rw [← h.2]; exact (MulAction.mem_stabilizer_iff.1 g.2.1).symm)
  have p : ∀ (g : x.D) (a b : z.k), (b : Qb) = (g : G) a → F g (algebraMap z.k z.K a) = algebraMap z.k z.K b :=
    fun g a b e => ((hF g).ex.2 a).trans (congrArg _ (Subtype.ext ((hσ g a).trans e.symm)))
  have c : ∀ g, Continuous (F g) := fun g => (hF g).ex.1
  have cm : ∀ g a, F g (f a) = f a := fun g => dense_ext ((c g).comp hf.1) hf.1 fun a => by
    rw [hf.2 a (inc h.1 a) rfl]; exact p g _ _ (mem_Gal.1 g.2.2 _ a.2).symm
  let r : x.D →* (z.K ≃ₐ[x.K] z.K) := MonoidHom.mk' (fun g => AlgEquiv.ofRingEquiv (f := F g) (cm g))
    fun a b => AlgEquiv.ext (dense_ext (c _) ((c a).comp (c b)) fun u => by
      change F (a * b) _ = F a (F b _)
      rw [p b u _ (hσ b u), p a _ _ (hσ a _)]
      exact p _ _ _ ((hσ a _).trans (congrArg _ (hσ b u))))
  have k : ∀ g, r g = 1 ↔ (g : G) ∈ z.D := fun g => ⟨fun e => ⟨h.2 ▸ g.2.1, mem_Gal.2 fun a ha => by
      have := (p g ⟨a, ha⟩ _ (hσ g _)).symm.trans (DFunLike.congr_fun e _)
      exact (hσ g ⟨a, ha⟩).symm.trans (congrArg Subtype.val (alg_inj z this))⟩,
    fun e => AlgEquiv.ext (dense_ext (c g) continuous_id fun a => p g a a (mem_Gal.1 e.2 _ a.2).symm)⟩
  have e : r.ker = z.D.subgroupOf x.D := Subgroup.ext k
  have n : Nat.card r.range = Module.finrank x.K z.K := by
    rw [locDeg h hf, Subgroup.relIndex, ← e, Subgroup.index_ker]
  have l : Nat.card (z.K ≃ₐ[x.K] z.K) ≤ Module.finrank x.K z.K := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have l' := Subgroup.card_le_card_group r.range
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ (by omega), r,
    MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ (by omega)), k, fun g => (hF g).val, p⟩
lemma ex_top (y : Pt) : ∃ z : Pt, y.IsLocalExtension z ∧ Normal ℚ z.k :=
  ⟨ptP (IntermediateField.normalClosure ℚ y.k Qb) inferInstance y.P y.max,
    ⟨IntermediateField.le_normalClosure _, rfl⟩, normalClosure.normal ℚ y.k Qb⟩
lemma le_tr (h : x.IsLocalExtension y) (h' : y.IsLocalExtension z) : x.IsLocalExtension z := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
lemma ext_comp (h : x.k ≤ y.k) (h' : y.k ≤ z.k) {f g} (hf : x.IsExt y f) (hg : y.IsExt z g) :
    x.IsExt z (g.comp f) :=
  (isExt_iff (h.trans h')).2 (((isExt_iff h').1 hg).comp ((isExt_iff h).1 hf))
lemma ex_sup {y' : Pt} (e : y.P = y'.P) : ∃ t : Pt, y.IsLocalExtension t ∧ y'.IsLocalExtension t ∧ t.D = y.D ⊓ y'.D :=
  ⟨ptP (y.k ⊔ y'.k) inferInstance y.P y.max, ⟨le_sup_left, rfl⟩, ⟨le_sup_right, e.symm⟩, Subgroup.ext fun g => by
    change g ∈ Dec y.P ∧ g ∈ Gal (y.k ⊔ y'.k) ↔ (g ∈ Dec y.P ∧ _) ∧ g ∈ Dec y'.P ∧ _
    rw [mem_Gal_sup, ← e]; tauto⟩
lemma range_eq_localNorms {n : y.Kˣ →* x.Kˣ} (hn : ∀ b, (n b : x.K) = x.nm y b) :
    (n.range : Set x.Kˣ) = x.LocalNormGroup y := Set.ext fun _ =>
  ⟨fun ⟨b, e⟩ => ⟨b, e ▸ hn b⟩, fun ⟨b, e⟩ => ⟨b, Units.ext ((hn b).trans e.symm)⟩⟩
lemma localNormSubgroup_eq_range₂ (h : x.IsLocalExtension y) {n : y.Kˣ →* x.Kˣ} (hn : ∀ b, (n b : x.K) = x.nm y b) : NmS x y = n.range := by
  rw [NmS, ← range_eq_localNorms hn, Subgroup.closure_eq]
lemma coe_localNormSubgroup₂ (h : x.IsLocalExtension y) : (NmS x y : Set x.Kˣ) = x.LocalNormGroup y := by
  obtain ⟨n, hn⟩ := exists_localNorm_hom h
  rw [localNormSubgroup_eq_range₂ h hn, range_eq_localNorms hn]
lemma pow_relIndex_mem_localNorms (h : x.IsLocalExtension y) (a : x.Kˣ) : a ^ y.D.relIndex x.D ∈ x.LocalNormGroup y := by
  obtain ⟨f, hf⟩ := (ext x y h).exists
  refine ⟨A.un f a, ?_⟩
  rw [localNorm_eq₂ h.1 ((isExt_iff h.1).1 hf), ← locDeg h hf]
  let _ := f.toAlgebra
  exact (Algebra.norm_algebraMap (a : x.K)).symm
lemma localNorms_eq_univ (h : x.IsLocalExtension y) (e : y.D = x.D) : x.LocalNormGroup y = Set.univ := Set.eq_univ_of_forall fun a => by
  simpa [e] using pow_relIndex_mem_localNorms h a
lemma localNorms_subset_of_tower (h : x.IsLocalExtension y) (h' : y.IsLocalExtension z) : x.LocalNormGroup z ⊆ x.LocalNormGroup y := fun _ ⟨b, e⟩ => by
  obtain ⟨n, hn⟩ := exists_localNorm_hom h'
  exact ⟨n b, by rw [e, hn, L.localNorm_trans₂ h h']⟩
lemma localNorms_mono {y' : Pt} (h : x.IsLocalExtension y) (h' : x.IsLocalExtension y') (l : y'.D ≤ y.D) : x.LocalNormGroup y' ⊆ x.LocalNormGroup y := fun _ ⟨b, e⟩ => by
  obtain ⟨t, t1, t2, t3⟩ := ex_sup (h.2.symm.trans h'.2)
  obtain ⟨c, hc⟩ : b ∈ y'.LocalNormGroup t := by rw [localNorms_eq_univ t2 (t3.trans (inf_eq_right.2 l))]; trivial
  exact localNorms_subset_of_tower h t1 ⟨c, by rw [e, hc, L.localNorm_trans₂ h' t2]⟩
lemma isOpen_localNorms (h : x.IsLocalExtension y) : IsOpen (x.LocalNormGroup y) := by
  rw [← coe_localNormSubgroup₂ h]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ((pow_nhds x.v (rel_ne h)).mono ?_)
  rintro _ ⟨a, rfl⟩
  exact Subgroup.subset_closure (pow_relIndex_mem_localNorms h a)
end ClassFieldsTheory.Loc
namespace ClassFieldsTheory
open Loc
theorem locNm : T.LocalNormSubgroupOpen := fun _ _ h => ⟨coe_localNormSubgroup₂ h, isOpen_localNorms h, localNorms_eq_univ h, fun _ h' => localNorms_mono h h'⟩
theorem locGal : T.LocGal := fun x y h nm f hf => by
  obtain ⟨z, h', hz⟩ := ex_top y
  obtain ⟨j, hj⟩ := (ext y z h').exists
  obtain ⟨g1, r, rs, rk, rv, rp⟩ := gal_top (le_tr h h') (ext_comp h.1 h'.1 hf hj)
  obtain ⟨g2, s, ss, -, -, sp⟩ := gal_top h' hj
  let _ := f.toAlgebra
  let _ := j.toAlgebra
  let _ := (j.comp f).toAlgebra
  have : IsScalarTower x.K y.K z.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := fin_ext h'.1 hj
  have := fin_ext (h.1.trans h'.1) (ext_comp h.1 h'.1 hf hj)
  have c : ∀ g, Continuous (r g) := fun g => by
    have : ∀ a b, dist (r g a) (r g b) = dist a b := fun a b => by
      simp only [dist_eq_norm, ← map_sub]
      exact le_antisymm (Valued.toNormedField.norm_le_iff.2 (rv g _).le)
        (Valued.toNormedField.norm_le_iff.2 (rv g _).ge)
    exact (Isometry.of_dist_eq this).continuous
  have fx : ∀ g : x.D, (g : G) ∈ y.D → ∀ b, r g (j b) = j b := fun g hg =>
    dense_ext ((c g).comp hj.1) hj.1 fun a => by
      rw [hj.2 a (inc h'.1 a) rfl]; exact rp g _ _ (mem_Gal.1 hg.2 _ a.2).symm
  have rs' : ∀ (g : y.D) (g' : x.D), (g' : G) = g → ∀ b, s g b = r g' b := fun g g' e => by
    have cs : Continuous (s g) := by
      have := ((isExt_iff h'.1).1 hj).smul
      let _ : NontriviallyNormedField y.K := Valued.toNontriviallyNormedField _ _
      exact (s g).toLinearMap.continuous_of_finiteDimensional
    refine dense_ext cs (c g') fun a => ?_
    have := ((g : G).restrictNormal_commutes z.k a)
    rw [sp g a _ this, rp g' a _ (this.trans (by rw [e]; rfl))]
  have key : ∀ (g : x.D) b, ∃ b', j b' = r g (j b) := fun g b =>
    (IsGalois.mem_range_algebraMap_iff_fixed (F := y.K) _).2 fun τ => by
      obtain ⟨t, rfl⟩ := ss τ
      rw [rs' t ⟨t, L.D_le h t.2⟩ rfl]
      have := fx (g⁻¹ * ⟨t, L.D_le h t.2⟩ * g) (by simpa using nm _ (inv_mem g.2) _ t.2) b
      rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
      exact (AlgEquiv.symm_apply_eq _).1 this
  have : Normal x.K (IsScalarTower.toAlgHom x.K y.K z.K).fieldRange :=
    IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
      obtain ⟨g, rfl⟩ := rs σ
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact key g b
  have : Normal x.K y.K := Normal.of_algEquiv (h := this)
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom x.K y.K z.K)).symm
  have : Algebra.IsSeparable x.K y.K := Algebra.isSeparable_tower_bot_of_isSeparable x.K y.K z.K
  have cm : ∀ g b, j (AlgEquiv.restrictNormalHom y.K (r g) b) = r g (j b) := fun g b =>
    (r g).restrictNormal_commutes y.K b
  have p : ∀ (g : x.D) (a b : y.k), (b : Qb) = (g : G) a →
      AlgEquiv.restrictNormalHom y.K (r g) (algebraMap y.k y.K a) = algebraMap y.k y.K b := fun g a b e =>
    j.injective (by rw [cm, hj.2 a (inc h'.1 a) rfl, hj.2 b (inc h'.1 b) rfl]; exact rp g _ _ e)
  refine ⟨{}, (AlgEquiv.restrictNormalHom y.K).comp r,
    (AlgEquiv.restrictNormalHom_surjective z.K).comp rs, fun g => ⟨fun e => ⟨h.2 ▸ g.2.1, mem_Gal.2 fun a ha => ?_⟩,
    fun e => AlgEquiv.ext fun b => j.injective ((cm g b).trans (fx g e b))⟩, fun g b => ?_, p⟩
  · have h1 := (cm g (algebraMap y.k y.K ⟨a, ha⟩)).symm.trans (congrArg j (DFunLike.congr_fun e _))
    have h2 := (g : G).restrictNormal_commutes z.k (inc h'.1 ⟨a, ha⟩)
    rw [AlgEquiv.one_apply, hj.2 _ (inc h'.1 ⟨a, ha⟩) rfl, rp g _ _ h2] at h1
    exact h2.symm.trans (congrArg Subtype.val (alg_inj z h1))
  · obtain ⟨e, e0, he⟩ := ((isExt_iff h'.1).1 hj).val (liesOver_inclusion_of_le h')
    have := rv g (j b)
    rw [← cm, he, he] at this
    exact (pow_left_inj₀ zero_le zero_le e0).1 this
end ClassFieldsTheory
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace ClassFieldsTheory.Loc
section
open NormedSpace
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
lemma ex_prime : ∃ p : ℕ, p.Prime ∧ ∀ m : ℕ, p.Coprime m → ‖(m : F)‖ = 1 := by
  by_cases h : ∀ p : ℕ, p.Prime → ‖(p : F)‖ = 1
  · refine ⟨2, Nat.prime_two, fun m hm => ?_⟩
    have : m ≠ 0 := by rintro rfl; simp at hm
    clear hm
    induction m using Nat.recOnMul with
    | zero => simp at this
    | one => simp
    | prime p hp => exact h p hp
    | mul a b ha hb => rw [Nat.cast_mul, norm_mul, ha (by aesop), hb (by aesop), one_mul]
  push Not at h
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, hp, fun m hm => by_contra fun hn => ?_⟩
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 hm
  have e' : (a : F) * p + b * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) e
  have h1 := (IsUltrametricDist.norm_natCast_le_one F p).lt_of_ne h
  have h2 := (IsUltrametricDist.norm_natCast_le_one F m).lt_of_ne hn
  have := IsUltrametricDist.norm_add_le_max ((a : F) * p) (b * m)
  rw [e', norm_one, norm_mul, norm_mul] at this
  exact absurd this (not_le.2 (max_lt
    (mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one F a) (norm_nonneg _) h1)
    (mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one F b) (norm_nonneg _) h2)))
lemma rad_pos : 0 < (expSeries F F).radius := by
  obtain ⟨p, hp, h⟩ := ex_prime (F := F)
  have := Fact.mk hp
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine lt_of_lt_of_le (by simpa using hp.ne_zero.bot_lt.ne')
    ((expSeries F F).le_radius_of_bound 1 (r := ‖(p : F)‖₊) fun n => ?_)
  have e : ‖(n.factorial : F)‖ = ‖(p : F)‖ ^ padicValNat p n.factorial := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial p]
    rw [Nat.cast_mul, norm_mul, h _ (Nat.coprime_ordCompl hp n.factorial_ne_zero), mul_one, Nat.cast_pow,
      norm_pow, Nat.factorization_def _ hp]
  rw [expSeries, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, norm_inv, e, coe_nnnorm,
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F p)
    (padicValNat_factorial_le p n)
lemma exp_loc [CompleteSpace F] : ∃ E : F → F, map E (𝓝 0) = 𝓝 1 ∧ ∃ s ∈ 𝓝 (0 : F), s.InjOn E ∧
    (∀ a ∈ s, ∀ b ∈ s, E (a + b) = E a * E b) ∧
    ∀ σ : F →+* F, Continuous σ → ∀ a ∈ s, σ (E a) = E (σ a) := by
  have h := hasStrictDerivAt_exp_zero_of_radius_pos (rad_pos (F := F))
  have h' := h.hasStrictFDerivAt_equiv one_ne_zero
  refine ⟨NormedSpace.exp, by simpa using h.map_nhds_eq one_ne_zero,
    (h'.toOpenPartialHomeomorph _).source ∩ Metric.eball 0 (expSeries F F).radius,
    inter_mem ((h'.toOpenPartialHomeomorph _).open_source.mem_nhds h'.mem_toOpenPartialHomeomorph_source)
      (Metric.eball_mem_nhds _ rad_pos), (h'.toOpenPartialHomeomorph _).injOn.mono Set.inter_subset_left,
    fun a ha b hb => exp_add_of_mem_ball ha.2 hb.2, fun σ c a ha => map_exp_of_mem_ball (𝕂 := F) σ c a ha.2⟩
end
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
lemma exp_lat : ∃ (N : ℤ) (E : FinitePlaceCompletion v → FinitePlaceCompletion v), (∀ σ : FinitePlaceCompletion v →+* FinitePlaceCompletion v, Continuous σ → ∀ a, Valued.v a ≤ exp N →
    σ (E a) = E (σ a)) ∧ ∀ (A : Type) [CommGroup A] (j : A → FinitePlaceCompletion v), (∀ a b, j (a * b) = j a + j b) →
    Function.Injective j → (∀ a, Valued.v (j a) ≤ exp N) → Set.range j ∈ 𝓝 0 →
    ∃ i : A →* CompletionUnits v, Function.Injective i ∧ i.range.FiniteIndex ∧ ∀ a, ((i a : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = E (j a) := by
  let _ : NontriviallyNormedField (FinitePlaceCompletion v) := Valued.toNontriviallyNormedField _ _
  have : CharZero (FinitePlaceCompletion v) := algebraRat.charZero _
  obtain ⟨E, h1, s, hs, inj, add, eq⟩ := exp_loc (F := FinitePlaceCompletion v)
  have h2 : {x : FinitePlaceCompletion v | Valued.v (x - 1) ≤ exp (-1)} ∈ 𝓝 1 :=
    ((open_le v (-1)).preimage (continuous_sub_right 1)).mem_nhds (by simp)
  rw [← h1] at h2
  obtain ⟨N, hN⟩ := small v (inter_mem hs h2)
  refine ⟨N, E, fun σ c a ha => eq σ c a (hN a ha).1, fun A _ j ja ji jv jn => ?_⟩
  have u : ∀ a, Valued.v (E (j a)) = 1 := fun a => by
    rw [← add_sub_cancel 1 (E (j a))]
    exact Valuation.map_one_add_of_lt _ (lt_of_le_of_lt (hN _ (jv a)).2 (by rw [← exp_zero, exp_lt_exp]; omega))
  let i : A →* CompletionUnits v := MonoidHom.mk' (fun a => ⟨Units.mk0 (E (j a)) (fun e => by simpa [e] using u a), mem_completionUnits_iff_valued.2 (u a)⟩)
    fun a b => Subtype.ext (Units.ext (by simpa [ja] using add _ (hN _ (jv a)).1 _ (hN _ (jv b)).1))
  refine ⟨i, fun a b e => ji (inj (hN _ (jv a)).1 (hN _ (jv b)).1
    (congrArg (fun t : CompletionUnits v => ((t : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v)) e)), ?_, fun _ => rfl⟩
  have : CompactSpace (CompletionUnits v) := isCompact_iff_compactSpace.1 (isCompact_completionUnits v)
  have h3 : E '' Set.range j ∈ 𝓝 1 := h1 ▸ image_mem_map jn
  have : IsOpen (i.range : Set (CompletionUnits v)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
    ((Units.continuous_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds (x := 1) h3)
    (by rintro t ⟨_, ⟨a, rfl⟩, e⟩; exact ⟨a, Subtype.ext (Units.ext e)⟩))
  have := Subgroup.quotient_finite_of_isOpen _ this
  exact Subgroup.finiteIndex_of_finite_quotient
end ClassFieldsTheory.Loc
end
end
