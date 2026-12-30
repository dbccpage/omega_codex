import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Transvection

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Matrix IsLocalRing Rigidity

variable {p g : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]

section MatrixHom

variable {ι : Type} [Fintype ι] (b : T ≃ₜ* Multiplicative (ι → ℤ_[p]))

def matrixHom (A : Matrix ι ι ℤ_[p]) : T →ₜ* T where
  toFun x := b.symm (.ofAdd (A *ᵥ (b x).toAdd))
  map_one' := by simp
  map_mul' x y := by simp [mulVec_add]
  continuous_toFun := b.symm.continuous.comp <| continuous_ofAdd.comp <|
    continuous_const.matrix_mulVec (continuous_toAdd.comp b.continuous)

@[simp]
theorem toAdd_matrixHom (A : Matrix ι ι ℤ_[p]) (x : T) :
    (b (matrixHom b A x)).toAdd = A *ᵥ (b x).toAdd :=
  congrArg Multiplicative.toAdd (b.apply_symm_apply _)

theorem matrixHom_eq {A : Matrix ι ι ℤ_[p]} {f : T →ₜ* T}
    (h : ∀ x, (b (f x)).toAdd = A *ᵥ (b x).toAdd) : matrixHom b A = f :=
  ContinuousMonoidHom.ext fun x => b.injective <| Multiplicative.toAdd.injective <| by
    rw [toAdd_matrixHom, h]

theorem map_matrixHom_mul (A B : Matrix ι ι ℤ_[p]) (a : Iwasawa p T) :
    map p (matrixHom b (A * B)) a = map p (matrixHom b A) (map p (matrixHom b B) a) := by
  rw [map_map, matrixHom_eq b (f := (matrixHom b A).comp (matrixHom b B)) (by simp)]

@[simp]
theorem map_matrixHom_one [DecidableEq ι] (a : Iwasawa p T) : map p (matrixHom b 1) a = a := by
  rw [matrixHom_eq b (f := .id T) (by simp), map_id, AlgHom.id_apply]

theorem map_matrixHom_pow [DecidableEq ι] (A : Matrix ι ι ℤ_[p]) (n : ℕ) (a : Iwasawa p T) :
    map p (matrixHom b (A ^ n)) a = (map p (matrixHom b A))^[n] a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', map_matrixHom_mul, ih, Function.iterate_succ_apply']

theorem map_matrixHom_pow_mem [DecidableEq ι] {A : Matrix ι ι ℤ_[p]} {I : Ideal (Iwasawa p T)}
    (h : ∀ a ∈ I, map p (matrixHom b A) a ∈ I) (n : ℕ) {a : Iwasawa p T} (ha : a ∈ I) :
    map p (matrixHom b (A ^ n)) a ∈ I :=
  map_matrixHom_pow b A n a ▸ Set.MapsTo.iterate (s := (I : Set (Iwasawa p T))) h n ha

end MatrixHom

namespace Rigidity

theorem exists_iterate_mem {R : Type*} [CommRing R] [IsNoetherianRing R] {σ : R →+* R}
    (hσ : Function.Surjective σ) {I q : Ideal R} (h : I ≤ I.comap σ) (hq : q ∈ I.minimalPrimes) :
    ∃ m, 0 < m ∧ ∀ a ∈ q, σ^[m] a ∈ q := by
  have hF := Ideal.comap_injective_of_surjective σ hσ
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.2 ‹_›
    ⟨_, Monotone.monotone_iterate_of_le_map (f := Ideal.comap σ) (fun _ _ => Ideal.comap_mono) h⟩
  have hI : I = I.comap σ := hF.iterate k (hk (k + 1) k.le_succ)
  have hmin : Set.MapsTo (Ideal.comap σ) I.minimalPrimes I.minimalPrimes := fun r hr =>
    hI ▸ Ideal.minimalPrimes_comap_of_surjective hσ hr
  obtain ⟨i, j, hij, he⟩ := I.finite_minimalPrimes_of_isNoetherianRing.exists_lt_map_eq_of_forall_mem
    fun n => hmin.iterate n hq
  refine ⟨j - i, Nat.sub_pos_of_lt hij, fun a ha => ?_⟩
  rw [← Function.iterate_cancel hF he.symm] at ha
  generalize j - i = m at ha
  induction m generalizing a with
  | zero => exact ha
  | succ m ih => exact ih _ (by rwa [Function.iterate_succ_apply'] at ha)

def symplecticTransvection (v : Fin g ⊕ Fin g → ℤ_[p]) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p] :=
  1 + vecMulVec v (v ᵥ* J _ _)

theorem mulVec_J (v : Fin g ⊕ Fin g → ℤ_[p]) : J _ _ *ᵥ v = -(v ᵥ* J _ _) := by
  rw [← vecMul_transpose, J_transpose, vecMul_neg]

theorem vecMul_J_dotProduct_self (v : Fin g ⊕ Fin g → ℤ_[p]) : v ᵥ* J _ _ ⬝ᵥ v = 0 := by
  rw [← CharZero.neg_eq_self_iff, ← neg_dotProduct, ← mulVec_J, dotProduct_comm, dotProduct_mulVec]

theorem symplecticTransvection_mem (v : Fin g ⊕ Fin g → ℤ_[p]) :
    symplecticTransvection v ∈ symplecticGroup (Fin g) ℤ_[p] := by
  rw [SymplecticGroup.mem_iff', symplecticTransvection, transpose_add, transpose_one,
    transpose_vecMulVec, add_mul, one_mul, vecMulVec_mul, mul_add, mul_one, add_mul,
    vecMulVec_mul_vecMulVec, vecMul_J_dotProduct_self, mul_vecMulVec, mulVec_J]
  simp

variable (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]))

def symplecticForm : T →* T →ₜ* Multiplicative ℤ_[p] :=
  .mk' (fun s => ⟨.mk' (fun t => .ofAdd ((b s).toAdd ᵥ* J _ _ ⬝ᵥ (b t).toAdd)) (by simp),
    continuous_ofAdd.comp (continuous_const.dotProduct (continuous_toAdd.comp b.continuous))⟩)
    fun s s' => ContinuousMonoidHom.ext fun t =>
      show (b (s * s')).toAdd ᵥ* J _ _ ⬝ᵥ (b t).toAdd = _ ⬝ᵥ _ + _ ⬝ᵥ _ by simp [add_vecMul]

theorem toAdd_symplecticForm (s t : T) :
    (symplecticForm b s t).toAdd = (b s).toAdd ᵥ* J _ _ ⬝ᵥ (b t).toAdd := rfl

theorem symplecticForm_surjective : Function.Surjective (symplecticForm b) := fun φ =>
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  ⟨b.symm (.ofAdd ((fun i => (φ (b.symm (.ofAdd (Pi.single i 1)))).toAdd) ᵥ* -J _ _)),
    (IsBasis.of_equiv b).hom_ext fun i => Multiplicative.toAdd.injective <| by
      rw [toAdd_symplecticForm]
      simp [J_squared]⟩

theorem matrixHom_symplecticTransvection_pow [IsFree p T] (s : T) (n : ℕ) :
    matrixHom b (symplecticTransvection (b s).toAdd ^ n) = shear (symplecticForm b s) (s ^ n) := by
  refine matrixHom_eq b fun t => ?_
  have h (m : ℤ_[p]) (u : T) : (b (IsFree.powerMap m u)).toAdd = m • (b u).toAdd :=
    IsFree.toAdd_map_powerMap (b : T →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) m u
  rw [shear_apply, map_mul, toAdd_mul, h, toAdd_symplecticForm, map_pow, toAdd_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih, symplecticTransvection, add_mulVec, one_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
      vecMul_J_dotProduct_self]
    module

end Rigidity

def IsVirtuallyStable (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) (I : Ideal (Iwasawa p T)) :
    Prop :=
  ∀ A ∈ symplecticGroup (Fin g) ℤ_[p], ∃ n, 0 < n ∧ ∀ a ∈ I, map p (matrixHom b (A ^ n)) a ∈ I

namespace IsVirtuallyStable

variable {b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])} {I I' q : Ideal (Iwasawa p T)}

theorem of_finiteIndex {E : ProfiniteGrp.{0}} (ρ : FullRepresentation p g E) {α : E → T →ₜ* T}
    (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd) (H : Subgroup E) [H.FiniteIndex]
    (h : ∀ e ∈ H, ρ.hom e ∈ symplecticGroup (Fin g) ℤ_[p] → ∀ a ∈ I, map p (α e) a ∈ I) :
    IsVirtuallyStable b I := fun A hA => by
  obtain ⟨e, rfl⟩ := ρ.full A hA
  obtain ⟨n, hn, -, he⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero e
  refine ⟨n, hn, ?_⟩
  rw [← map_pow, matrixHom_eq b (hα _)]
  exact h _ he (map_pow ρ.hom e n ▸ pow_mem hA n)

theorem of_full {E : ProfiniteGrp.{0}} (ρ : FullRepresentation p g E) {α : E → T →ₜ* T}
    (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd) (h : ∀ e, ∀ a ∈ I, map p (α e) a ∈ I) :
    IsVirtuallyStable b I := of_finiteIndex ρ hα ⊤ fun e _ _ => h e

theorem of_mem_minimalPrimes (h : IsVirtuallyStable b I) (hq : q ∈ I.minimalPrimes) :
    IsVirtuallyStable b q := fun A hA => by
  have := IsFree.of_equiv_pi b
  obtain ⟨n, hn, h⟩ := h A hA
  obtain ⟨m, hm, h⟩ := exists_iterate_mem (σ := (map p (matrixHom b (A ^ n))).toRingHom)
    (fun a => ⟨map p (matrixHom b (A ^ n)⁻¹) a, (map_matrixHom_mul ..).symm.trans <| by
      rw [mul_nonsing_inv _ (SymplecticGroup.symplectic_det (pow_mem hA n)), map_matrixHom_one]⟩) h hq
  refine ⟨n * m, mul_pos hn hm, fun a ha => ?_⟩
  rw [pow_mul, map_matrixHom_pow]
  exact h a ha

theorem trichotomy (h : IsVirtuallyStable b q) [q.IsPrime] :
    q = ⊥ ∨ q = Ideal.span {(p : Iwasawa p T)} ∨ IsOpen ((character q).ker : Set T) := by
  have := IsFree.of_equiv_pi b
  refine Rigidity.trichotomy (symplecticForm_surjective b) fun s => ?_
  obtain ⟨n, hn, h⟩ := h _ (symplecticTransvection_mem (b s).toAdd)
  refine ⟨n, hn.ne', fun k a ha => ?_⟩
  rw [← pow_mul, ← matrixHom_symplecticTransvection_pow, pow_mul]
  exact map_matrixHom_pow_mem b h k ha

theorem trichotomy_of_le (h : IsVirtuallyStable b I) [q.IsPrime] (hq : I ≤ q) :
    I = ⊥ ∨ (I ≤ Ideal.span {(p : Iwasawa p T)} ∧ (p : Iwasawa p T) ∈ q) ∨
      IsOpen ((character q).ker : Set T) := by
  have := IsFree.of_equiv_pi b
  have := IsFree.isTopologicalGroup p T
  obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le hq
  have := hr.isPrime
  rcases (h.of_mem_minimalPrimes hr).trichotomy with rfl | rfl | ho
  · exact .inl (le_bot_iff.1 hr.le)
  · exact .inr (.inl ⟨hr.le, hrq (Ideal.mem_span_singleton_self _)⟩)
  · exact .inr (.inr (Subgroup.isOpen_mono
      (fun t ht => mem_ker_character.2 (hrq (mem_ker_character.1 ht))) ho))

theorem isMaximal_of_le (h : IsVirtuallyStable b I) (hI : ¬I ≤ Ideal.span {(p : Iwasawa p T)})
    [q.IsPrime] (hp : (p : Iwasawa p T) ∈ q) (hq : I ≤ q) : q.IsMaximal := by
  have := IsFree.of_equiv_pi b
  rcases h.trichotomy_of_le hq with rfl | h | ho
  exacts [(hI bot_le).elim, (hI h.1).elim, isMaximal_of_isOpen ho hp]

theorem not_le_of_height_le (h : IsVirtuallyStable b I) (hI : ¬I ≤ Ideal.span {(p : Iwasawa p T)})
    [q.IsPrime] (hp : (p : Iwasawa p T) ∈ q) (hq : q.height ≤ (2 * g : ℕ)) : ¬I ≤ q := fun hle => by
  have := IsFree.of_equiv_pi b
  rw [eq_maximalIdeal (h.isMaximal_of_le hI hp hle), (IsBasis.of_equiv b).height_maximalIdeal,
    Nat.cast_le] at hq
  simp [two_mul] at hq

theorem exists_eq_ker_eval_of_le (h : IsVirtuallyStable b I) (hI : I ≠ ⊥) [q.IsPrime]
    (hp : (p : Iwasawa p T) ∉ q) (hq : I ≤ q) :
    ∃ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), q = RingHom.ker (eval p χ hχ) :=
  have := IsFree.of_equiv_pi b
  exists_eq_ker_eval_of_isOpen (((h.trichotomy_of_le hq).resolve_left hI).resolve_left (hp ·.2)) hp

theorem isUnit_or_dvd {a : Iwasawa p T}
    (h : IsVirtuallyStable b (Ideal.span {a, (p : Iwasawa p T)})) :
    IsUnit a ∨ (p : Iwasawa p T) ∣ a := by
  classical
  have := IsFree.of_equiv_pi b
  refine or_iff_not_imp_left.2 fun (ha : a ∈ maximalIdeal _) => Ideal.mem_span_singleton.1 ?_
  rcases g.eq_zero_or_pos with rfl | hg
  · rwa [maximalIdeal_eq_span_sup, ← (IsBasis.of_equiv b).span_of_sub_one, Set.range_eq_empty,
      Ideal.span_empty, sup_bot_eq] at ha
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le (J := maximalIdeal _)
    (Ideal.span_le.2 (Set.pair_subset ha (p_mem_maximalIdeal p T)))
  have := hq.isPrime
  by_contra hn
  refine h.not_le_of_height_le (fun hI => hn (hI (Ideal.subset_span (by simp))))
    (hq.le (Ideal.subset_span (by simp))) ?_ hq.le
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := {a, (p : Iwasawa p T)})
    (by rwa [Finset.coe_pair])).trans (Nat.cast_le.2 (Finset.card_le_two.trans (by omega)))

end IsVirtuallyStable

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
