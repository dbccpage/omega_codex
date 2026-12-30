import Gln.AnabelianGeometry.CoveringTowers.Exact.Chai.Square
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.FiniteSubring
import Gln.AnabelianGeometry.CoveringTowers.First.Conductor

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Iwasawa IsFree IsLocalRing
open Matrix (symplecticGroup)

variable {p g : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]

variable (p T) in
def difference (a : Iwasawa p T) : Iwasawa p (T × T) :=
  Iwasawa.map p (.inl T T) a - Iwasawa.map p (.inr T T) a

def differenceIdeal (S : Set (Iwasawa p T)) : Ideal (Iwasawa p (T × T)) :=
  .span (insert (p : Iwasawa p (T × T)) (difference p T '' S))

theorem differenceIdeal_le {S : Set (Iwasawa p T)} {P : Ideal (Iwasawa p (T × T))} :
    differenceIdeal S ≤ P ↔ (p : Iwasawa p (T × T)) ∈ P ∧ ∀ a ∈ S, difference p T a ∈ P := by
  rw [differenceIdeal, Ideal.span_le, Set.insert_subset_iff, Set.image_subset_iff]
  rfl

theorem map_prodMap_difference (f : T →ₜ* T) (a : Iwasawa p T) :
    Iwasawa.map p (f.prodMap f) (difference p T a) = difference p T (Iwasawa.map p f a) := by
  simp only [difference, map_sub, Iwasawa.map_map]
  congr 3 <;> ext <;> simp

variable [IsTopologicalGroup T]

theorem map_coprod_difference (f f' : T →ₜ* T) (a : Iwasawa p T) :
    Iwasawa.map p (f.coprod f') (difference p T a) = Iwasawa.map p f a - Iwasawa.map p f' a := by
  simp only [difference, map_sub, Iwasawa.map_map]
  congr 3 <;> ext <;> simp

variable [IsFree p T] {S : Set (Iwasawa p T)}

theorem exists_ringHom_difference {B : Type} [CommRing B] {φ ψ : Iwasawa p T →+* B} {m n : ℕ}
    (hφ : maximalIdeal _ ^ m ≤ RingHom.ker φ) (hψ : maximalIdeal _ ^ n ≤ RingHom.ker ψ) :
    ∃ Ψ : Iwasawa p (T × T) →+* B, ∀ a, Ψ (difference p T a) = φ a - ψ a := by
  have := IsFree.compactSpace p T
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have hc {φ : Iwasawa p T →+* B} {n : ℕ} (h : maximalIdeal _ ^ n ≤ RingHom.ker φ) : Continuous φ :=
    continuous_of_tendsto_nhds_zero φ (tendsto_nhds_of_eventually_eq
      (Filter.mem_of_superset ((isOpen_maximalIdeal_pow p T n).mem_nhds (zero_mem _)) h))
  let _ := (φ.comp (algebraMap ℤ_[p] _)).toAlgebra
  have := continuousSMul_of_algebraMap ℤ_[p] B ((hc hφ).comp (continuous_algebraMap _ _))
  let χ := (φ.toMonoidHom.comp (of p)).coprod (ψ.toMonoidHom.comp (of p))
  have hχ : IsOpen (χ.ker : Set (T × T)) := (isOpen_discrete {1}).preimage
    (((hc hφ).comp continuous_of).fst'.mul ((hc hψ).comp continuous_of).snd')
  have key (f : T →ₜ* T × T) {φ : Iwasawa p T →+* B} (h : Continuous φ) (hf : ∀ x, χ (f x) = φ (of p x)) :
      ∀ a, eval p χ hχ (Iwasawa.map p f a) = φ a :=
    DFunLike.congr_fun (Iwasawa.hom_ext (f := ((eval p χ hχ).comp (Iwasawa.map p f)).toRingHom)
      ((Iwasawa.continuous_eval χ hχ).comp (continuous_map f)) h (by simpa using hf))
  exact ⟨(eval p χ hχ).toRingHom, fun a => (map_sub _ _ _).trans
    (congrArg₂ _ (key _ (hc hφ) (by simp [χ]) a) (key _ (hc hψ) (by simp [χ]) a))⟩

theorem isNilpotent_sub_of_mem_radical {B : Type} [CommRing B] [Algebra (Iwasawa p T) B]
    [Module.Finite (Iwasawa p T) B] (hp : (p : B) = 0) {ψ : Iwasawa p T →+* B} {k : ℕ}
    (hψ : (maximalIdeal _ ^ k).map ψ ≤ (maximalIdeal _).map (algebraMap (Iwasawa p T) B))
    (hS : ∀ a ∈ S, algebraMap _ B a = ψ a) {a : Iwasawa p T}
    (ha : difference p T a ∈ (differenceIdeal S).radical) : IsNilpotent (algebraMap _ B a - ψ a) := by
  obtain ⟨j, hj⟩ := ha
  refine ⟨j, (Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := B) _
    (maximalIdeal.isMaximal (Iwasawa p T)).ne_top).le ((Submodule.mem_iInf _).2 fun n => ?_)⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  set q := Ideal.Quotient.mk ((maximalIdeal _ ^ n).map (algebraMap (Iwasawa p T) B))
  obtain ⟨Ψ, hΨ⟩ := exists_ringHom_difference (φ := q.comp (algebraMap _ B)) (ψ := q.comp ψ) (m := n)
    (n := k * n) (by rw [← RingHom.comap_ker, Ideal.mk_ker]; exact Ideal.le_comap_map) (by
      rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, pow_mul, Ideal.map_pow _ _ n,
        Ideal.map_pow _ _ n]
      exact Ideal.pow_right_mono hψ n)
  have : differenceIdeal S ≤ RingHom.ker Ψ := differenceIdeal_le.2
    ⟨by rw [RingHom.mem_ker, map_natCast, ← map_natCast q, hp, map_zero], fun a ha => by
      simp only [RingHom.mem_ker, hΨ, RingHom.comp_apply, hS a ha, sub_self]⟩
  simpa only [RingHom.mem_ker, map_pow, hΨ, RingHom.comp_apply, map_sub] using this hj

theorem mem_fieldDominion_of_mem_radical {A : Subring (Iwasawa p T)} [Module.Finite A (Iwasawa p T)] {k : ℕ}
    (hk : maximalIdeal _ ^ k ≤ ((maximalIdeal _).comap A.subtype).map A.subtype) (hS : S ⊆ A)
    {I : Ideal (Iwasawa p T)} (hp : (p : Iwasawa p T) ∈ I) {a : Iwasawa p T}
    (ha : difference p T a ∈ (differenceIdeal S).radical) : a ∈ fieldDominion A I := by
  refine (mem_fieldDominion A).2 fun Ω _ φ ψ hI h => ?_
  let _ := φ.toAlgebra
  have := finite_adjoin_range A (K := Iwasawa p T) ψ fun a ha => ⟨a, h ha⟩
  let ψ' := ψ.codRestrict (Algebra.adjoin (Iwasawa p T) (Set.range ψ)) fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  have h' (a) (ha : a ∈ A) : algebraMap _ _ a = ψ' a := Subtype.ext (h ha)
  refine congrArg Subtype.val (sub_eq_zero.1 (isNilpotent_sub_of_mem_radical (ψ := ψ')
    (Subtype.ext (by simpa using (hI hp).1)) ((Ideal.map_mono hk).trans ?_) (fun a ha => h' a (hS ha))
    ha).eq_zero)
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro a ha
  change ψ' a ∈ Ideal.map _ _
  exact h' a a.2 ▸ Ideal.mem_map_of_mem _ ha

def IsAdamsFixed (S : Set (Iwasawa p T)) (m : ℤ_[p]) : Prop :=
  ∀ a ∈ S, (p : Iwasawa p T) ∣ Iwasawa.map p (powerMap m) a - a

omit [IsTopologicalGroup T] in
theorem map_powerMap_mul (m n : ℤ_[p]) (a : Iwasawa p T) :
    Iwasawa.map p (powerMap (m * n)) a = Iwasawa.map p (powerMap m) (Iwasawa.map p (powerMap n) a) := by
  rw [Iwasawa.map_map]
  congr 2
  exact ContinuousMonoidHom.ext (powerMap_mul m n)

theorem map_powerMap_zero (a : Iwasawa p T) :
    Iwasawa.map p (powerMap (0 : ℤ_[p])) a = algebraMap _ _ (augmentation p T a) := by
  have := IsFree.compactSpace p T
  induction a using Iwasawa.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | of x => simp
  | add a b ha hb => simp [ha, hb]

omit [IsTopologicalGroup T] in
theorem IsAdamsFixed.mul_iff {m n : ℤ_[p]} (h : IsAdamsFixed S n) :
    IsAdamsFixed S (m * n) ↔ IsAdamsFixed S m :=
  forall₂_congr fun a ha => dvd_iff_dvd_of_dvd_sub <| by
    simpa [map_powerMap_mul] using map_dvd (Iwasawa.map p (powerMap m)) (h a ha)

omit [IsTopologicalGroup T] in
theorem IsAdamsFixed.zero {m : ℤ_[p]} (h : IsAdamsFixed S m) (hm : ¬IsUnit m) : IsAdamsFixed S 0 := by
  have hn (n : ℕ) : IsAdamsFixed S (m ^ n) := by
    induction n with
    | zero => simp [IsAdamsFixed, map_eq_self (powerMap_one (p := p))]
    | succ n ih => rwa [pow_succ, h.mul_iff]
  obtain ⟨c, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd m).1 (PadicInt.mem_nonunits.1 hm)
  refine fun a ha => Ideal.mem_span_singleton.1 ((isClosed_ideal _).closure_subset
    (mem_closure_iff_nhds.2 fun U hU => ?_))
  obtain ⟨N, hN⟩ := exists_fibre_subset hU
  obtain ⟨n, hT⟩ := (eventually_pow_mem (p := p) (N.isOpen.mem_nhds N.one_mem)).exists
  refine ⟨_, hN _ ?_, Ideal.mem_span_singleton.2 (hn n a ha)⟩
  rw [map_sub, map_sub, sub_left_inj, proj_map, proj_map]
  refine apply_proj_eq _ _ (fun x => ?_) a
  rw [← proj_of, ← proj_of, ← proj_map, ← proj_map, map_of, map_of, proj_of, proj_of, powerMap_zero,
    mul_pow, powerMap_mul, ← Nat.cast_pow, powerMap_natCast, (QuotientGroup.eq_one_iff _).2 (hT _)]
  rfl

variable (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]))
  (hS : ∀ A ∈ symplecticGroup (Fin g) ℤ_[p], ∀ a ∈ S, Iwasawa.map p (matrixHom b A) a ∈ S)
  (hm : ∀ m : ℤ_[p]ˣ, IsAdamsFixed S m → m = 1 ∨ m = -1)

include hm

omit [IsTopologicalGroup T] in
theorem not_isAdamsFixed_zero : ¬IsAdamsFixed S 0 := fun h => by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨m, hm'⟩ : IsUnit (1 + p : ℤ_[p]) := by
    simpa using isUnit_one_sub_self_of_mem_nonunits (-p : ℤ_[p]) (by simpa using PadicInt.p_nonunit (p := p))
  obtain rfl | rfl := hm m (h.mul_iff.1 (by rwa [mul_zero]))
  · simp [hp] at hm'
  · exact Nat.cast_add_one_ne_zero (R := ℤ_[p]) (p + 1) (by push_cast at hm' ⊢; linear_combination -hm')

include hS

theorem difference_mem_radical {a : Iwasawa p T} (ha : Iwasawa.map p (powerMap (-1 : ℤ_[p])) a = a) :
    difference p T a ∈ (differenceIdeal S).radical := by
  have h1 := map_eq_self (p := p) (powerMap_one (p := p) (T := T))
  have hfix (m : ℤ_[p]) (h : IsAdamsFixed S m) : Iwasawa.map p (powerMap m) a = a := by
    obtain ⟨m, rfl⟩ : IsUnit m := by_contra fun hu => not_isAdamsFixed_zero hm (h.zero hu)
    obtain rfl | rfl := hm m h
    exacts [h1 a, ha]
  have hI := differenceIdeal_le.1 (le_refl (differenceIdeal S))
  have hstable : ChaiPart1.IsDiagonallyStable b (differenceIdeal S) := fun A hA => ⟨1, one_pos,
    (differenceIdeal_le (P := (differenceIdeal S).comap (Iwasawa.map p _))).2 ⟨by simpa using hI.1,
      fun a ha => by simpa [map_prodMap_difference] using hI.2 _ (hS A hA a ha)⟩⟩
  rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro P hP
  have := hP.1.1
  obtain ⟨hp, hle⟩ := differenceIdeal_le.1 hP.1.2
  obtain rfl | rfl | ⟨m, n, hmn, h⟩ := (hstable.of_mem_minimalPrimes hP).trichotomy hp
  · refine (not_isAdamsFixed_zero hm fun a ha => ?_).elim
    simpa [map_coprod_difference] using map_dvd (Iwasawa.map p ((powerMap (0 : ℤ_[p])).coprod (.id T)))
      (Ideal.mem_span_singleton.1 (hle a ha))
  · exact mem_maximalIdeal_iff_dvd.2 (by simp [difference])
  · obtain rfl | rfl := hmn <;> simp only [h, map_coprod_difference, h1] at hle ⊢
    · simp [hfix n fun a ha => dvd_sub_comm.1 (hle a ha)]
    · simp [hfix m hle]

theorem exists_pow_le_map_comap {A : Subring (Iwasawa p T)} (hA : S ⊆ A)
    (hp : ∀ a : Iwasawa p T, p * a ∈ A) :
    ∃ k : ℕ, maximalIdeal _ ^ k ≤ ((maximalIdeal _).comap A.subtype).map A.subtype := by
  let I := Ideal.span ((fun a => a - algebraMap _ _ (augmentation p T a)) '' S)
  have hI : IsVirtuallyStable b I := fun B hB => ⟨1, one_pos,
    (Ideal.span_le (I := I.comap (Iwasawa.map p _))).2 (Set.forall_mem_image.2 fun a ha =>
      Ideal.mem_comap.2 (Ideal.subset_span ⟨_, hS B hB a ha, by simp⟩))⟩
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun q ⟨hq, _⟩ => ?_
  have hq' (a) (ha : a ∈ A) (h : a ∈ maximalIdeal _) : a ∈ q :=
    hq (Ideal.mem_map_of_mem A.subtype (x := ⟨a, ha⟩) h)
  refine (eq_maximalIdeal (hI.isMaximal_of_le (fun h => not_isAdamsFixed_zero hm fun a ha => ?_)
    (hq' _ (natCast_mem A p) (p_mem_maximalIdeal p T)) (Ideal.span_le.2 (Set.forall_mem_image.2 fun a ha =>
      hq' _ (sub_mem (hA ha) ?_) ((augmentationIdeal_lt_maximalIdeal p T).le (sub_augmentation_mem a)))))).ge
  · rw [map_powerMap_zero, dvd_sub_comm]
    exact Ideal.mem_span_singleton.1 (h (Ideal.subset_span ⟨a, ha, rfl⟩))
  · obtain ⟨n, d, h⟩ := First.exists_eq_natCast_add (augmentation p T a)
    simpa [h] using add_mem (natCast_mem A n) (hp (algebraMap _ _ d))

omit hS hm

variable (L : Type) [Field L] [Algebra (First.Reduced p T) L] [IsFractionRing (First.Reduced p T) L]

theorem exists_add_inv_mem_closure
    (hS : ∀ A ∈ symplecticGroup (Fin g) ℤ_[p], ∀ a ∈ S, Iwasawa.map p (matrixHom b A) a ∈ S)
    (hm : ∀ m : ℤ_[p]ˣ, (∀ a ∈ S, (p : Iwasawa p T) ∣ Iwasawa.map p (powerMap (m : ℤ_[p])) a - a) →
      m = 1 ∨ m = -1)
    (hD : ∀ D : L →+ L, (∀ x y, D (x * y) = x * D y + y * D x) →
      (∀ a ∈ S, D (First.genericPoint p T L a) = 0) → D = 0) :
    ∃ s : Iwasawa p T, ¬(p : Iwasawa p T) ∣ s ∧ ∀ (a : Iwasawa p T) (n : ℕ), ∃ c ∈ Subring.closure S,
      s * a + Iwasawa.map p (ContinuousMonoidHom.inv T) (s * a) - c ∈
        Ideal.span {(p : Iwasawa p T)} ⊔ augmentationIdeal p T ^ n := by
  have := IsFree.compactSpace p T
  obtain ⟨A, hc, hA⟩ : ∃ A : Subring (Iwasawa p T), IsClosed (A : Set (Iwasawa p T)) ∧ ∀ a, a ∈ A ↔
      ∀ n : ℕ, ∃ c ∈ Subring.closure S, a - c ∈ Ideal.span {(p : Iwasawa p T)} ⊔ augmentationIdeal p T ^ n := by
    let q (n : ℕ) := Ideal.Quotient.mk (Ideal.span {(p : Iwasawa p T)} ⊔ augmentationIdeal p T ^ n)
    refine ⟨⨅ n, ((Subring.closure S).map (q n)).comap (q n), ?_, fun a => Subring.mem_iInf.trans
      (forall_congr' fun n => exists_congr fun c => and_congr_right' (eq_comm.trans Ideal.Quotient.eq))⟩
    rw [Subring.coe_iInf]
    refine isClosed_iInter fun n => ?_
    refine AddSubgroup.isClosed_of_isOpen _ ((((Subring.closure S).map (q n)).comap (q n)).toAddSubgroup.isOpen_of_mem_nhds
      (Filter.mem_of_superset ((isOpen_maximalIdeal_pow p T (1 + n)).mem_nhds (zero_mem _)) fun a ha =>
        ⟨0, (Subring.closure S).zero_mem, (Ideal.Quotient.eq_zero_iff_mem.2 ?_).symm⟩))
    rw [maximalIdeal_eq_span_sup] at ha
    simpa using Ideal.sup_pow_add_le_pow_sup_pow ha
  have hSA : S ⊆ A := fun a ha => (hA a).2 fun n => ⟨a, Subring.subset_closure ha, by simp⟩
  have hp (a : Iwasawa p T) : p * a ∈ A := (hA _).2 fun n =>
    ⟨0, zero_mem _, Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (by simp))⟩
  obtain ⟨k, hk⟩ := exists_pow_le_map_comap b hS hm hSA hp
  have := finite_of_isClosed A hc (Submodule.isOpen_mono hk (isOpen_maximalIdeal_pow p T k)) fun U hU =>
    ((hasBasis_nhds_zero_maximalIdeal_pow p T).mem_iff.1 hU).imp fun n h =>
      .trans (Ideal.pow_right_mono Ideal.map_comap_le n) h.2
  have hinv : powerMap (-1 : ℤ_[p]) = ContinuousMonoidHom.inv T :=
    ContinuousMonoidHom.ext fun t => by simpa using powerMap_intCast (p := p) (-1) t
  have hι := map_leftInverse (p := p) (f := .inv T) (g := .inv T) inv_inv
  set ι := Iwasawa.map p (ContinuousMonoidHom.inv T)
  have hK (a) := mem_closure_of_mem_fieldDominion A (First.genericPoint p T L)
    (First.exists_genericPoint_mul p T) (fun D h h0 => hD D h fun a ha => h0 a (hSA ha))
    (mem_fieldDominion_of_mem_radical hk hSA (First.genericPoint_eq_zero.2 dvd_rfl)
      (difference_mem_radical b hS hm (a := a + ι a) (by rw [hinv, map_add, hι a, add_comm])))
  obtain ⟨d, hd, hd0, h⟩ := exists_common_denominator A (First.genericPoint p T L)
  rw [Ne, First.genericPoint_eq_zero] at hd0
  refine ⟨d * ι d, (prime_p p T).not_dvd_mul hd0 fun h => hd0 (by simpa [hι d] using map_dvd ι h),
    fun a => (hA _).1 ?_⟩
  obtain ⟨c, hc, h⟩ := h ((d + ι d - d) * (a + ι a)) (by
    rw [map_mul, map_sub]
    exact mul_mem (sub_mem (hK d) (Subfield.subset_closure ⟨d, hd, rfl⟩)) (hK a))
  rw [← sub_eq_zero, ← map_sub, First.genericPoint_eq_zero] at h
  obtain ⟨e, he⟩ := h
  convert sub_mem hc (hp e) using 1
  rw [← he, map_mul, map_mul, hι d]
  ring

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
