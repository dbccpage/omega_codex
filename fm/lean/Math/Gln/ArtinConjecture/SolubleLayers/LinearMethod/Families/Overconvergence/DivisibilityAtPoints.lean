import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LaurentCoefficients
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.DivisionWithRemainder
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatRegularElements
namespace ArtinSoluble.L.Fam.FamilyDivisibility
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {G A W : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G)
  [CommRing A] [IsNoetherianRing A]

theorem krull {I K : Ideal A} (hI : I ≤ Ideal.jacobson ⊥) {x} (h : ∀ n : ℕ, x ∈ K ⊔ I ^ n) : x ∈ K := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := A ⧸ K) _ hI).le ((Submodule.mem_iInf _).2 fun n => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h n)
  convert Submodule.smul_mem_smul hb (Submodule.mem_top (x := Submodule.Quotient.mk (p := K) 1)) using 1
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]; simpa

theorem exists_extend [CommRing W] [IsNoetherianRing W] {I : Ideal A} {T : A} {I' : Ideal W} {T' : W} [Bdry.Regular I T] [Bdry.Regular I' T']
    {F : Bdry I T →+* Bdry I' T'} {f : A →+* W} (h : Bdry.Extends F f) (hT : f T = T') (le : I' ≤ I.map f) (l : W →+ A)
    (hl : ∀ a b, l (f a * b) = a * l b) : ∃ L : Bdry I' T' →+ Bdry I T, (∀ x y, L (F x * y) = x * L y) ∧
      (∀ a, L (algebraMap W _ a) = algebraMap A _ (l a)) ∧
      ∀ x a (i k : ℕ), x - algebraMap W _ a * Bdry.inv I' T' ^ i ∈ Bdry.ideal I' T' ^ k → L x = 0 → l a ∈ I ^ k := by
  obtain ⟨L, h1 : ∀ a (i : ℕ), L _ = algebraMap A _ (l a) * Bdry.inv I T ^ i, h2⟩ := Bdry.exists_addHom (I := I') (T := T') (Bdry.ideal I T)
    (fun i => .mk' (fun a => algebraMap A _ (l a) * Bdry.inv I T ^ i) (by simp [add_mul])) (fun i a => by
      simp only [AddMonoidHom.mk'_apply, ← hT, hl, map_mul]
      rw [pow_succ', mul_mul_mul_comm, Bdry.T_mul_inv, one_mul]) fun i k a ha => Bdry.term_mem_iff.2 (by
      obtain ⟨n, y, b, rfl⟩ := Submodule.mem_span_set'.1 ((Ideal.map_pow f I k).ge (Ideal.pow_right_mono le k ha))
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      obtain ⟨c, hc, e⟩ := (b i).2
      rw [← e, smul_eq_mul, mul_comm, hl]; exact Ideal.mul_mem_right _ _ hc)
  refine ⟨L, fun x y => (IsHausdorff.eq_iff_smodEq (I := Bdry.ideal I T)).2 fun k => ?_, fun a => by simpa using h1 a 0,
    fun x a i k h e => by simpa only [map_sub, e, zero_sub, neg_mem_iff, h1, Bdry.term_mem_iff] using h2 k _ h⟩
  obtain ⟨a, i, ha⟩ := Bdry.approx x k
  obtain ⟨b, j, hb⟩ := Bdry.approx y k
  have e := h1 (f a * b) (i + j)
  rw [hl, RingHom.map_mul, RingHom.map_mul, pow_add, pow_add, mul_mul_mul_comm, ← h.term hT, mul_mul_mul_comm, ← h1] at e
  generalize algebraMap A _ a * Bdry.inv I T ^ i = u at ha e
  generalize algebraMap W _ b * Bdry.inv I' T' ^ j = v at hb e
  have := Ideal.sub_mem _ (h2 k _ (Ideal.mul_sub_mul_mem _ (map_sub F x u ▸ h.mem_pow ha) hb))
    (Ideal.mul_sub_mul_mem _ ha (map_sub L y v ▸ h2 k _ hb))
  simpa [SModEq.sub_mem, e] using this

variable [IsLocalRing A]

theorem step [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] {B B' : Type} [CommRing B] [CommRing B'] (f : A →+* W) [IsLocalHom f]
    (i : A →+* B) (j : W →+* B') (s : B →+* B') (hs : ∀ a, s (i a) = j (f a)) {Θ F : B} (dvd : s Θ ∣ s F)
    (reg : ∀ d ≠ 0, ∀ y, s Θ ∣ j d * y → s Θ ∣ y) {Q : Type} [CommRing Q] (σ : B →+* Q) (sur : Function.Surjective σ)
    (ker : RingHom.ker σ = (maximalIdeal A).map i)
    (forms : ∀ l : ResidueField W →+ ResidueField A, (∀ a b, l (ResidueField.map f a * b) = a * l b) → ∃ L : B' →+ Q,
      (∀ x y, L (s x * y) = σ x * L y) ∧ ∀ a c, l (residue W c) = residue A a → L (j c) = σ (i a))
    {J : Ideal A} (hJ : F ∈ Ideal.span {Θ} ⊔ J.map i) (n : ℕ) : F ∈ Ideal.span {Θ} ⊔ (J ⊓ (maximalIdeal W ^ n).comap f).map i := by
  induction n with
  | zero => simpa
  | succ n ih =>
  obtain ⟨d, d0, hd⟩ : ∃ d ≠ 0, maximalIdeal W ^ n = .span {d} :=
    let ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible W; ⟨_, pow_ne_zero n h.ne_zero, by rw [h.maximalIdeal_eq, Ideal.span_singleton_pow]⟩
  suffices ∀ K, J ⊓ (maximalIdeal W ^ (n + 1)).comap f ≤ K → K ≤ J ⊓ (maximalIdeal W ^ n).comap f → F ∈ Ideal.span {Θ} ⊔ K.map i from
    this _ le_rfl (inf_le_inf_left _ (Ideal.comap_mono (Ideal.pow_le_pow_right n.le_succ)))
  intro K
  induction K using IsNoetherian.induction with | hgt K IH
  intro lo hi
  obtain rfl | lt := hi.eq_or_lt
  · exact ih
  obtain ⟨a, ha, aK⟩ := SetLike.exists_of_lt lt
  specialize IH (Ideal.span {a} ⊔ K) (right_lt_sup.2 (mt (Ideal.span_singleton_le_iff_mem _).1 aK)) (lo.trans le_sup_right)
    (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ha) hi)
  simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_sup] at IH
  obtain ⟨u, _, ⟨m, y, hy, rfl⟩, rfl⟩ := IH
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hd.le ha.2)
  have small : ∀ b ∈ J, ∀ e ∈ maximalIdeal W, f b = d * e → b ∈ K := fun b h e k eq => lo ⟨h, Ideal.mem_comap.2 (by
    rw [eq, pow_succ]; exact Ideal.mul_mem_mul (hd.ge (Ideal.mem_span_singleton_self d)) k)⟩
  let _ := (ResidueField.map f).toAlgebra
  let V : Submodule (ResidueField A) (ResidueField W) :=
    { carrier := {v | ∃ b ∈ K, ∃ e, f b = d * e ∧ residue W e = v}
      zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
      add_mem' := by rintro _ _ ⟨b, h, e, k, rfl⟩ ⟨b', h', e', k', rfl⟩; exact ⟨_, add_mem h h', e + e', by simp [k, k', mul_add]⟩
      smul_mem' := by rintro ⟨r⟩ _ ⟨b, h, e, k, rfl⟩; exact ⟨_, K.smul_mem r h, f r * e, by simp [k, mul_left_comm], rfl⟩ }
  obtain ⟨l, l0, l1⟩ := LinearMap.exists_extend_of_notMem (p := V) (v := residue W c) 0 (fun ⟨b, h, e, k, eq⟩ =>
    aK ((K.sub_mem_iff_right h).1 (small _ (J.sub_mem (hi h).1 ha.1) _ (Ideal.Quotient.eq.1 eq) (by simp [k, hc, mul_sub])))) (1 : ResidueField A)
  obtain ⟨L, L1, L2⟩ := forms l.toAddMonoidHom l.map_smul
  obtain ⟨w, w1, w2⟩ : ∃ w, s y = j d * w ∧ L w = 0 := by
    refine Submodule.span_induction (p := fun y _ => ∃ w, s y = j d * w ∧ L w = 0) ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨w, a⟩ ⟨v, b⟩ => ⟨w + v, by simp [a, b, mul_add]⟩) (fun x _ _ ⟨w, a⟩ => ⟨s x * w, by simp [a, L1, mul_left_comm]⟩) hy
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 (hd.le (hi hb).2)
    exact ⟨j e, by simp [hs, he], by simpa using L2 0 e (LinearMap.congr_fun l0 ⟨_, b, hb, e, he, rfl⟩)⟩
  obtain ⟨q, hq⟩ := reg d d0 (s m * j c + w) ((dvd.sub (dvd_mul_left _ (s u))).trans (dvd_of_eq (by simp [hs, hc, w1]; ring)))
  obtain ⟨r, hr⟩ := sur (L q)
  have h1 := Ideal.mul_mem_mul (Ideal.mem_map_of_mem i (Ideal.mem_span_singleton_self a))
    (ker.le ((RingHom.sub_mem_ker_iff σ (x := m) (y := Θ * r)).2 (by simpa [L1, w2, L2 1 c l1, hr] using congrArg L hq)))
  rw [← Ideal.map_mul] at h1
  exact Ideal.mem_span_singleton_sup.2 ⟨u + i a * r, _, add_mem hy (Ideal.map_mono (Ideal.span_singleton_mul_le_iff.2 fun b h =>
    small _ (J.mul_mem_right b ha.1) _ (Ideal.mul_mem_left _ c (map_nonunit f b h)) (by simp [hc, mul_assoc])) h1), by ring⟩

variable [PComplete p A]

theorem le_jacobson : (maximalIdeal A).map (algebraMap A (E.𝔸 A)) ≤ Ideal.jacobson ⊥ := Ideal.map_le_iff_le_comap.2 fun _ h =>
  IsAdicComplete.le_jacobson_bot (E.𝕀 A) (Ideal.mem_map_of_mem (algebraMap (Iwasawa A G) _) (E.algebraMap_mem_I h))

section
variable {k k' : Type} [Field k] [Field k'] [PComplete p k] [PComplete p k'] (f : k →+* k')

include p in
theorem mem_map_of_mapAdd {I : Ideal (Iwasawa k G)} {a : Iwasawa k' G}
    (h : ∀ l : k' →+ k, (∀ a b, l (f a * b) = a * l b) → mapAdd G l a ∈ I) : a ∈ I.map (mapCoeff G f) := by
  classical
  refine krull (maximalIdeal_le_jacobson _) fun n => ?_
  obtain ⟨U, hU⟩ := AdicCont.of_sub_one_mem (χ := univChar k' G) (PComplete.mem_maximalIdeal p _)
    (fun g h => by simpa using IsUnit.map (aug k' G) h) n
  let _ := f.toAlgebra
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have b := Module.Free.chooseBasis k k'
  obtain ⟨s, hs⟩ := Finite.exists_le fun g => (b.repr ((proj U a).coeff g)).support
  refine Submodule.mem_sup.2 ⟨∑ i ∈ s, b i • mapCoeff G f (mapAdd G (b.coord i).toAddMonoidHom a), sum_mem fun i _ =>
    Submodule.smul_of_tower_mem _ _ (Ideal.mem_map_of_mem _ (h _ (b.coord i).map_smul)), _, ?_, add_sub_cancel _ _⟩
  refine ((ker_proj (p := p) U).trans_le (Ideal.span_le.2 (Set.image_subset_iff.2 hU))) ((RingHom.sub_mem_ker_iff _).2 ?_)
  ext g
  have := b.linearCombination_repr ((proj U a).coeff g)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hs g) _ (by simp)] at this
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at this
  simpa [mul_comm] using this.symm

theorem I_le_map : E.I k' ≤ (E.I k).map (mapCoeff G f) := E.I_le (by simp +contextual)
  fun d h e => by simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.of_sub_one_mem_I k h e)

theorem spec_mul_eq_zero_imp_eq_zero {x : E.𝔸 k} (h : ∀ y, x * y = 0 → y = 0) {y} (e : E.spec f x * y = 0) : y = 0 := by
  refine krull (K := ⊥) (IsAdicComplete.le_jacobson_bot (E.𝕀 k')) fun n => Ideal.mem_sup_right ?_
  obtain ⟨a, i, ha⟩ := Bdry.approx y n
  refine (Submodule.sub_mem_iff_left _ (Bdry.term_mem_iff.2 (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (E.extends_spec f).le) n ?_))).1 ha
  rw [← Ideal.map_pow]
  refine mem_map_of_mapAdd (p := p) f fun l hl => ?_
  obtain ⟨L, h1, -, h2⟩ := exists_extend (E.extends_spec f) (E.mapCoeff_T f) (I_le_map E f) _ (mapAdd_mapCoeff_mul f l hl)
  exact h2 _ _ _ _ ha (h _ (by rw [← h1, e, map_zero]))
end

local instance : PComplete p (ResidueField A) := have := charP_residueField A (Fact.out : p.Prime); .of_charP

variable (A) in
theorem ker_res : RingHom.ker (E.spec (residue A)) = (maximalIdeal A).map (algebraMap A _) := by
  rw [E.ker_spec_of_surjective _ residue_surjective, ker_residue]

theorem mem_inf [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [PComplete p W] (f : A →+* W) [IsLocalHom f] {Θ F : E.𝔸 A}
    (h : ∀ F, Θ * F ∈ (maximalIdeal A).map (algebraMap A (E.𝔸 A)) → F ∈ (maximalIdeal A).map (algebraMap A (E.𝔸 A)))
    (dvd : E.spec f Θ ∣ E.spec f F) {J : Ideal A} (hJ : F ∈ Ideal.span {Θ} ⊔ J.map (algebraMap A _)) (n : ℕ) :
    F ∈ Ideal.span {Θ} ⊔ (J ⊓ (maximalIdeal W ^ n).comap f).map (algebraMap A _) := by
  have sq x : E.spec (residue W) (E.spec f x) = E.spec (ResidueField.map f) (E.spec (residue A) x) :=
    (Edge.map_map _ E.isHom_id E.isHom_id _ E.isHom_id x).trans (Edge.map_map (residue A) E.isHom_id E.isHom_id (ResidueField.map f) E.isHom_id x).symm
  have sur := E.spec_surjective (residue A) residue_surjective
  refine step f _ (algebraMap W _) (E.spec f) (E.spec_algebraMap f) dvd (fun d d0 y ⟨w, e⟩ => ?_) _ sur (ker_res A E) (fun l hl => ?_) hJ n
  · have := @FlatRegular.of_le_jacobson W _ _ _ _ _ _ _ (E.spec f Θ) (fun y => by
      simp only [← ker_res, RingHom.mem_ker, map_mul, sq] at h ⊢
      exact spec_mul_eq_zero_imp_eq_zero E _ (sur.forall.2 h)) _ (le_jacobson E) (.span {d}) w
    simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
    obtain ⟨v, rfl⟩ := this ⟨y, e.symm⟩
    exact ⟨v, Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero d0)
      (by simp only [Algebra.smul_def]; rw [e, mul_left_comm])⟩
  · obtain ⟨L, h1, h2, -⟩ := exists_extend (E.extends_spec (ResidueField.map f)) (E.mapCoeff_T _) (I_le_map E _) _ (mapAdd_mapCoeff_mul _ l hl)
    refine ⟨L.comp (E.spec (residue W)).toAddMonoidHom, fun x y => by simp [sq, h1], fun a c e => ?_⟩
    change L (E.spec _ _) = _
    rw [E.spec_algebraMap, E.spec_algebraMap, IsScalarTower.algebraMap_apply _ (Iwasawa (ResidueField W) G), h2, mapAdd_algebraMap, e]; rfl

end ArtinSoluble.L.Fam.FamilyDivisibility
