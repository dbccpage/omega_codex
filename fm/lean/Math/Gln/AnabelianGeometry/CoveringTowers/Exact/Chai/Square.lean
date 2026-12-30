import Gln.AnabelianGeometry.CoveringTowers.Exact.Chai.Subtorus

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1

open Iwasawa Iwasawa.Rigidity Matrix IsFree IsLocalRing

theorem submodule_trichotomy {R V : Type*} [CommRing R] [PreValuationRing R] [AddCommGroup V] [Module R V]
    (ω : V →+ V →ₗ[R] R) (hω : ∀ v ≠ 0, ∃ s, ω s v ≠ 0) {K : Submodule R (V × V)}
    (hs : ∀ c : R, c ≠ 0 → ∀ z, c • z ∈ K → z ∈ K) (hK : ∀ s, ∀ z ∈ K, (ω s z.1 • s, ω s z.2 • s) ∈ K) :
    K = ⊥ ∨ K = ⊤ ∨ ∃ m n : R, (m = 1 ∨ n = 1) ∧ ∀ z, z ∈ K ↔ m • z.1 + n • z.2 = 0 := by
  have key (s) {z} (hz : z ∈ K) (v : V) : (ω s z.1 • v, ω s z.2 • v) ∈ K := by
    have h (v) (hv : ω v s ≠ 0) : (ω s z.1 • v, ω s z.2 • v) ∈ K :=
      hs _ hv _ (by simpa [smul_smul, mul_comm] using hK v _ (hK s z hz))
    obtain rfl | h0 := eq_or_ne s 0
    · simp [Prod.mk_zero_zero]
    obtain ⟨w, hw⟩ := hω s h0
    by_cases hv : ω v s = 0
    exacts [by simpa using sub_mem (h (v + w) (by simpa [hv])) (h w hw), h v hv]
  refine or_iff_not_imp_left.2 fun hne => or_iff_not_imp_left.2 fun htop => ?_
  obtain ⟨m, n, h1, h⟩ : ∃ m n : R, (m = 1 ∨ n = 1) ∧ ∀ v : V, (n • v, -m • v) ∈ K := by
    obtain ⟨z, hz, h0⟩ := K.ne_bot_iff.1 hne
    obtain ⟨s, h0⟩ := exists_or.2 ((not_and_or.1 (mt Prod.ext_iff.2 h0)).imp (hω z.1) (hω z.2))
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond (ω s z.1) (ω s z.2)
    · exact ⟨-c, 1, .inr rfl, fun v => hs (ω s z.1) (fun h => by simp [← hc, h] at h0) _
        (by simpa [smul_smul, hc] using key s hz v)⟩
    · exact ⟨1, -c, .inl rfl, fun v => hs (ω s z.2) (fun h => by simp [← hc, h] at h0) _
        (by simpa [smul_smul, hc] using key s hz (-v))⟩
  refine ⟨m, n, h1, fun ⟨x, y⟩ => ⟨fun hz => by_contra fun h0 => htop (eq_top_iff.2 fun w _ => ?_), fun hz => ?_⟩⟩
  · obtain ⟨s, h0⟩ := hω _ h0
    refine hs _ h0 _ ?_
    convert add_mem (key s hz (m • w.1 + n • w.2)) (h (ω s y • w.1 - ω s x • w.2)) using 1
    ext <;> simp <;> module
  · obtain rfl | rfl := h1
    · simpa [neg_eq_of_add_eq_zero_left hz] using h (-y)
    · simpa [neg_eq_of_add_eq_zero_right hz] using h x

variable {p g : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T']

instance isFree_prod [IsFree p T] [IsFree p T'] : IsFree p (T × T') :=
  of_equiv_pi (ι := Fin (IsFree.rank p T) ⊕ Fin (IsFree.rank p T')) <| .mk'
    (((homeomorph p T).prodCongr (homeomorph p T')).trans Homeomorph.sumArrowHomeomorphProdArrow.symm)
    fun x y => funext <| Sum.rec (congrFun (map_mul (isBasis p T).equiv x.1 y.1))
      (congrFun (map_mul (isBasis p T').equiv x.2 y.2))

variable (p g) in
theorem exists_aperiodic : ∃ A ∈ symplecticGroup (Fin g) ℤ_[p], ∀ j > 0, ∀ v, A ^ j *ᵥ v = v → v = 0 := by
  obtain ⟨u, hu⟩ : IsUnit ((p + 1 : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  refine ⟨diagonal (Sum.elim (fun _ => u) fun _ => u⁻¹.val), ?_, fun j hj v hv => funext fun i => ?_⟩
  · simp [SymplecticGroup.mem_iff, ← fromBlocks_diagonal, J, fromBlocks_transpose, fromBlocks_multiply,
      -diagonal_neg]
  have h : u ^ j ≠ 1 := by
    rw [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, hu, ← Nat.cast_pow, Units.val_one, Nat.cast_eq_one]
    simp [hj.ne', NeZero.ne p]
  replace hv := congrFun hv i
  rw [diagonal_pow, mulVec_diagonal] at hv
  refine eq_zero_of_mul_eq_self_left ?_ hv
  cases i
  exacts [Units.val_injective.ne h, Units.val_injective.ne (inv_ne_one.2 h)]

def IsDiagonallyStable (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]))
    (I : Ideal (Iwasawa p (T × T))) : Prop :=
  ∀ A ∈ symplecticGroup (Fin g) ℤ_[p], ∃ n, 0 < n ∧
    ∀ a ∈ I, Iwasawa.map p ((matrixHom b (A ^ n)).prodMap (matrixHom b (A ^ n))) a ∈ I

section

variable (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]}

theorem surjective_prodMap (hA : A ∈ symplecticGroup (Fin g) ℤ_[p]) :
    Function.Surjective ((matrixHom b A).prodMap (matrixHom b A)) :=
  have h : Function.Surjective (matrixHom b A) := fun x => ⟨matrixHom b A⁻¹ x, b.injective <|
    Multiplicative.toAdd.injective (by simp [mul_nonsing_inv _ (SymplecticGroup.symplectic_det hA)])⟩
  h.prodMap h

theorem iterate_prodMap (j : ℕ) :
    ((matrixHom b A).prodMap (matrixHom b A))^[j] = (matrixHom b (A ^ j)).prodMap (matrixHom b (A ^ j)) := by
  have h : (matrixHom b A)^[j] = matrixHom b (A ^ j) := funext fun x => b.injective <|
    Multiplicative.toAdd.injective (by induction j generalizing x <;> simp [*, pow_succ])
  exact (Prod.map_iterate _ _ j).trans (congrArg₂ Prod.map h h)

end

namespace IsDiagonallyStable

variable {b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])} {I P : Ideal (Iwasawa p (T × T))}

theorem of_finiteIndex {E : ProfiniteGrp.{0}} (ρ : FullRepresentation p g E) {α : E → T →ₜ* T}
    (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd) (H : Subgroup E) [H.FiniteIndex]
    (h : ∀ e ∈ H, ρ.hom e ∈ symplecticGroup (Fin g) ℤ_[p] →
      ∀ a ∈ I, Iwasawa.map p ((α e).prodMap (α e)) a ∈ I) :
    IsDiagonallyStable b I := fun A hA => by
  obtain ⟨e, rfl⟩ := ρ.full A hA
  obtain ⟨n, hn, -, he⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero e
  refine ⟨n, hn, ?_⟩
  rw [← map_pow, matrixHom_eq b (hα _)]
  exact h _ he (map_pow ρ.hom e n ▸ pow_mem hA n)

theorem of_mem_minimalPrimes (h : IsDiagonallyStable b I) (hP : P ∈ I.minimalPrimes) :
    IsDiagonallyStable b P := fun A hA => by
  have := of_equiv_pi b
  obtain ⟨n, hn, h⟩ := h A hA
  let e := (matrixHom b (A ^ n)).prodMap (matrixHom b (A ^ n))
  obtain ⟨m, hm, h⟩ := exists_iterate_mem (σ := (Iwasawa.map p e).toRingHom)
    (surjective_map p (surjective_prodMap b (pow_mem hA n))) h hP
  obtain ⟨f, hf, hf'⟩ := exists_eq_iterate p e m
  refine ⟨n * m, mul_pos hn hm, ?_⟩
  rwa [pow_mul, ← DFunLike.coe_injective (hf.trans (iterate_prodMap b m)), hf']

theorem exists_automorphism (h : IsDiagonallyStable b I) : ∃ e : T × T →ₜ* T × T, Function.Surjective e ∧
    (∀ j > 0, ∀ x, e^[j] x = x → x = 1) ∧ ∀ a ∈ I, Iwasawa.map p e a ∈ I := by
  obtain ⟨A, hA, hper⟩ := exists_aperiodic p g
  obtain ⟨n, hn, h⟩ := h A hA
  refine ⟨_, surjective_prodMap b (pow_mem hA n), fun j hj x hx => ?_, h⟩
  rw [iterate_prodMap, ← pow_mul] at hx
  have key (t : T) (ht : matrixHom b (A ^ (n * j)) t = t) : t = 1 := by
    simpa using hper _ (mul_pos hn hj) (b t).toAdd (by rw [← toAdd_matrixHom, ht])
  exact Prod.ext (key _ (congrArg Prod.fst hx)) (key _ (congrArg Prod.snd hx))

theorem ker_trichotomy [IsFree p T] (h : IsDiagonallyStable b P) [P.IsPrime]
    (hp : (p : Iwasawa p (T × T)) ∈ P) :
    (∀ z ∈ (character P).ker, z = 1) ∨ (∀ z, z ∈ (character P).ker) ∨ ∃ m n : ℤ_[p], (m = 1 ∨ n = 1) ∧
      ∀ z, z ∈ (character P).ker ↔ powerMap m z.1 * powerMap n z.2 = 1 := by
  have hpow (c : ℤ_[p]) (x y : T) : powerMap c (x, y) = (powerMap c x, powerMap c y) :=
    Prod.ext (map_powerMap (.fst T T) c _) (map_powerMap (.snd T T) c _)
  let i := (PadicModule.of p (T := T)).symm
  let K : Submodule ℤ_[p] (PadicModule p T × PadicModule p T) :=
    { carrier := {z | (i z.1, i z.2) ∈ (character P).ker}
      zero_mem' := (character P).ker.one_mem
      add_mem' := (character P).ker.mul_mem
      smul_mem' c z hz := (hpow c (i z.1) (i z.2)).subst (motive := (· ∈ (character P).ker))
        (powerMap_mem_ker_character c hz) }
  have hs (c : ℤ_[p]) (hc : c ≠ 0) (z) (hz : c • z ∈ K) : z ∈ K :=
    mem_ker_character_of_powerMap hp hc (t := (i z.1, i z.2)) (by rwa [hpow])
  let ω : PadicModule p T →+ PadicModule p T →ₗ[ℤ_[p]] ℤ_[p] :=
    .mk' (fun s => ⟨⟨fun v => (symplecticForm b (i s) (i v)).toAdd, by simp [i]⟩, by simp [i]⟩)
      fun _ _ => LinearMap.ext fun _ => by simp [i]
  refine (submodule_trichotomy ω (fun v hv => ?_) hs fun s z hz => ?_).imp (fun h _ hz => h.le hz)
    (.imp_left fun h => Submodule.eq_top_iff'.1 h)
  · contrapose! hv
    exact ext_dual p (s := i v) (t := 1) ((symplecticForm_surjective b).forall.2 fun s =>
      (hv (i.symm s)).trans (map_one (symplecticForm b s)).symm)
  obtain ⟨n, hn, h⟩ := h _ (symplecticTransvection_mem (b (i s)).toAdd)
  replace h := h (Iwasawa.of p (i z.1, i z.2) - 1) (mem_ker_character.1 hz)
  rw [matrixHom_symplecticTransvection_pow, map_sub, map_of, map_one, ← mem_ker_character] at h
  change z + (ω s z.1 • n • s, ω s z.2 • n • s) ∈ K at h
  refine hs n (Nat.cast_ne_zero.2 hn.ne') _ ?_
  rwa [K.add_mem_iff_right hz, smul_comm _ n, smul_comm _ n, ← Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℤ_[p]] at h

theorem trichotomy [IsTopologicalGroup T] [IsFree p T] (h : IsDiagonallyStable b P) [P.IsPrime]
    (hp : (p : Iwasawa p (T × T)) ∈ P) :
    P = .span {(p : Iwasawa p (T × T))} ∨ P = maximalIdeal _ ∨ ∃ m n : ℤ_[p], (m = 1 ∨ n = 1) ∧
      ∀ a, a ∈ P ↔ (p : Iwasawa p T) ∣ Iwasawa.map p ((powerMap m).coprod (powerMap n)) a := by
  obtain ⟨-, _, _⟩ := profinite p T
  obtain ⟨e, he, hper, heP⟩ := h.exists_automorphism
  have hle {J} := le_of_forall_of_sub_one_mem he hper hp heP (J := J)
  obtain h | h | ⟨m, n, h1, h⟩ := h.ker_trichotomy hp
  · exact .inl (le_antisymm (hle (Ideal.mem_span_singleton_self _) fun z hz => by
      simp [h z (mem_ker_character.2 hz)]) (P.span_singleton_le_iff_mem.2 hp))
  · exact .inr (.inl (eq_maximalIdeal (isMaximal_of_isOpen (by simp [(Subgroup.eq_top_iff' _).2 h]) hp)))
  refine .inr (.inr ⟨m, n, h1, fun a => ?_⟩)
  set F : T × T →ₜ* T := (powerMap m).coprod (powerMap n)
  replace h (z) : Iwasawa.of p z - 1 ∈ P ↔ F z = 1 := mem_ker_character.symm.trans (h z)
  refine ⟨fun ha => Ideal.mem_span_singleton.1 (hle (J := (Ideal.span {(p : Iwasawa p T)}).comap
    (Iwasawa.map p F)) (by simp) (fun z hz => by simp [(h z).1 hz]) ha), fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨c, rfl⟩ := surjective_map p (f := F)
    (fun t => h1.elim (fun h => ⟨(t, 1), by simp [F, h]⟩) fun h => ⟨(1, t), by simp [F, h]⟩) c
  exact (P.sub_mem_iff_left (P.mul_mem_right c hp)).1
    (ker_map_le F (isClosed_ideal P) (fun z => (h z).2) (by simp [hc]))

theorem exists_groupRing_mem (h : IsDiagonallyStable b I) (hp : (p : Iwasawa p (T × T)) ∈ I)
    (hI : ¬I ≤ .span {(p : Iwasawa p (T × T))}) :
    ∃ φ : T × T →₀ ZMod p, φ ≠ 0 ∧ (φ.sum fun x c => c.val • Iwasawa.of p x) ∈ I :=
  have := of_equiv_pi b
  have ⟨_, he, hper, h⟩ := h.exists_automorphism
  ChaiPart1.exists_groupRing_mem he hper hp h hI

end IsDiagonallyStable

end MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1
