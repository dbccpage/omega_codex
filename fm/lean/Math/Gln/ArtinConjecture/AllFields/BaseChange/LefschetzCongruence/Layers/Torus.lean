import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.SmoothFunctions
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.DirectLimit
noncomputable section
namespace ArtinAllFields.Tr.IwasawaLayers
open ArtinSoluble Iwasawa IsLocalRing Function Classical
variable {p j : ℕ} [Fact p.Prime] {W R Γ : Type} [CommRing W] [PComplete p W] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  {φ : W →+* R} {L : Set Γ} {E : ModuleCat.{0} (Iwasawa W Γ)}

theorem exists_frame (L : Set Γ) : ∃ (s : ℕ) (q : Γ →ₜ* Multiplicative (Fin s → ℤ_[p])) (γ : Fin s → Γ) (U : OpenSubgroup Γ),
    (∀ i, γ i ∈ U ∧ q (γ i) = .ofAdd (Pi.single i 1)) ∧ (∀ g ∈ L, g ∈ U ∧ q g = 1) ∧ ∀ (n : ℕ) (V : OpenSubgroup Γ), L ⊆ V → (∀ i, γ i ^ p ^ n ∈ V) →
      ∀ x ∈ U, (∀ i, (p : ℤ_[p]) ^ n ∣ (q x).toAdd i) → x ∈ V := by
  let N := (Subgroup.closure L).topologicalClosure
  have : IsClosed (N : Set Γ) := Subgroup.isClosed_topologicalClosure _
  obtain ⟨G, _, _, _, π, sur, ker⟩ : ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G) (π : Γ →ₜ* G),
      Surjective π ∧ ∀ g, π g = 1 ↔ g ∈ N :=
    ⟨Γ ⧸ N, inferInstance, inferInstance, inferInstance, ⟨QuotientGroup.mk' N, continuous_quot_mk⟩, QuotientGroup.mk_surjective, QuotientGroup.eq_one_iff⟩
  obtain ⟨s, q, σ, hσ, tor⟩ := IsFiniteZpModule.exists_torus G
  choose γ hγ using fun i => sur (σ (.ofAdd (Pi.single i 1)))
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift γ
  have hπ : ∀ y, π (f y) = σ y := DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := π.comp f) (by simp [hf, hγ]))
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup Γ, ∀ x, x ∈ U ↔ π x = σ (q (π x)) := by
    refine ⟨⟨π.toMonoidHom.eqLocus (σ.comp (q.comp π)).toMonoidHom, ?_⟩, fun _ => .rfl⟩
    have : Continuous fun x => (⟨π x / σ (q (π x)), (tor _).2 (by simp [hσ])⟩ : CommGroup.torsion G) :=
      (π.continuous.div' (σ.comp (q.comp π)).continuous).subtype_mk _
    convert (isOpen_discrete {1}).preimage this using 1
    exact Set.ext fun x => (Subtype.ext_iff.trans div_eq_one).symm
  refine ⟨s, q.comp π, γ, U, by simp [hU, hγ, hσ], fun g m => ?_, fun n V hL hV x hx d => ?_⟩
  · simp [hU, (ker g).2 (subset_closure (Subgroup.subset_closure m))]
  choose y hy using d
  have e : q (π x) = .ofAdd y ^ p ^ n := Multiplicative.toAdd.injective (funext fun i => (hy i).trans (by simp))
  have a : f (.ofAdd y) ^ p ^ n ∈ V :=
    IsFiniteZpModule.apply_mem f (V.toSubgroup.comap (powMonoidHom (p ^ n))) (V.isClosed.preimage (continuous_pow _)) (fun i => hf i ▸ hV i) _
  have b : x / f (.ofAdd y) ^ p ^ n ∈ V := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le V.toSubgroup).2 hL) V.isClosed
    ((ker _).1 (by rw [map_div, div_eq_one, ← map_pow, hπ, ← e]; exact (hU x).1 hx))
  simpa using mul_mem b a

theorem sum_digit (n : ℕ) (y : ℤ_[p]) :
    ∑ k ∈ Finset.range p, (if (p : ℤ_[p]) ^ (n + 1) ∣ k * p ^ n + y then 1 else 0 : R) = if (p : ℤ_[p]) ^ n ∣ y then 1 else 0 := by
  split_ifs with h
  · obtain ⟨y, rfl⟩ := h
    have (k : ℕ) : (p : ℤ_[p]) ^ (n + 1) ∣ k * p ^ n + p ^ n * y ↔ (k : ZMod p) = -y.toZMod := by
      rw [mul_comm, ← mul_add, pow_succ, mul_dvd_mul_iff_left (NeZero.ne _), ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod]
      simp [eq_neg_iff_add_eq_zero]
    rw [Finset.sum_eq_single_of_mem (-y.toZMod).val (Finset.mem_range.2 (ZMod.val_lt _)), if_pos ((this _).2 (by simp))]
    exact fun k m ne => if_neg fun h => ne (by rw [← (this k).1 h, ZMod.val_cast_of_lt (Finset.mem_range.1 m)])
  · exact Finset.sum_eq_zero fun k _ => if_neg fun d => h ((dvd_add_right (dvd_mul_left ..)).1 ((pow_dvd_pow _ n.le_succ).trans d))

theorem Model.pure {e : E →+ (Γ → R)} (hφ : IsTrunc φ p j) (M : Model φ L e) {I : Ideal (Iwasawa W Γ)} {C} (rad : ∀ g, Iwasawa.of W g - 1 ∈ I.radical)
    (h : Pure I C (Iwasawa W Γ ⧸ .span {(p : Iwasawa W Γ) ^ j} ⊔ augIdeal W L)) : Pure I C E := by
  obtain ⟨s, q, γ, U₀, hγ, hL, min⟩ := exists_frame L
  have (m : Fin s → ℕ) : ∃ U : OpenSubgroup Γ, ∀ x, x ∈ U ↔ x ∈ U₀ ∧ ∀ i, (p : ℤ_[p]) ^ m i ∣ (q x).toAdd i :=
    ⟨U₀ ⊓ ⟨⟨⟨⟨{x | ∀ i, (p : ℤ_[p]) ^ m i ∣ (q x).toAdd i}, fun a b i => by simpa using (a i).add (b i)⟩, by simp⟩, by simp⟩, by
      dsimp only; rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => (IsFiniteZpModule.isClopen_dvd (m i)).2.preimage ((IsFiniteZpModule.coord i).comp q).continuous⟩, fun _ => .rfl⟩
  choose U hU using this
  have LU (m) : L ⊆ U m := fun g h => by simp [hU, hL g h]
  choose v hv ann gen using fun m => M.exists_ind hφ (LU m)
  have aug (t : Set (Fin s)) (n : ℕ) : augIdeal W L ⊔ .span ((fun i => Iwasawa.of W (γ i) ^ p ^ n - 1) '' t) = augIdeal W (L ∪ (γ · ^ p ^ n) '' t) := by
    simp [augIdeal, Set.image_union, Ideal.span_union, Set.image_image]
  obtain ⟨K, c, -, h, eq⟩ := h.lim Fact.out (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) (fun i => Iwasawa.of W (γ i)) (fun _ => rad _)
    (fun t i hi n m => by
      rw [sup_assoc, aug, ← map_pow]
      refine reg_sup hφ ((IsFiniteZpModule.coord i).comp q) ?_ fun e => by simpa [hγ, NeZero.ne p] using congrArg Multiplicative.toAdd e
      rintro g (h | ⟨k, hk, rfl⟩)
      · simp [hL g h]
      · simp [hγ, ne_of_mem_of_not_mem hk hi]) .univ
  have one (m i n) : nrm p (Iwasawa.of W (γ i)) n • v (update m i (n + 1)) = v (update m i n) := M.inj (funext fun x => by
    have (k a : ℕ) : γ i ^ a * x ∈ U (update m i k) ↔
        (x ∈ U₀ ∧ ∀ l ≠ i, (p : ℤ_[p]) ^ m l ∣ (q x).toAdd l) ∧ (p : ℤ_[p]) ^ k ∣ a + (q x).toAdd i := by
      rw [hU, mul_mem_cancel_left (pow_mem (hγ i).1 a), forall_update_iff m fun l k => (p : ℤ_[p]) ^ k ∣ (q (γ i ^ a * x)).toAdd l]
      simp +contextual [hγ]; tauto
    have z := this n 0
    rw [pow_zero, one_mul, Nat.cast_zero, zero_add] at z
    simp only [nrm, Finset.sum_smul, map_sum, Finset.sum_apply, ← map_pow, ← pow_mul', M.of, hv, this, z, Nat.cast_mul, Nat.cast_pow]
    by_cases h : x ∈ U₀ ∧ ∀ l ≠ i, (p : ℤ_[p]) ^ m l ∣ (q x).toAdd l
    · simp only [eq_true h, true_and, sum_digit]
    · simp only [h, false_and, if_false, Finset.sum_const_zero])
  have all (n) (t : Finset (Fin s)) : (∏ i ∈ t, nrm p (Iwasawa.of W (γ i)) n) • v (fun _ => n + 1) = v (t.piecewise (fun _ => n) fun _ => n + 1) := by
    induction t using Finset.induction with
    | empty => simp
    | insert i t hi ih => rw [Finset.prod_insert hi, mul_smul, ih, Finset.piecewise_insert, ← one, update_eq_self_iff.2 (by simp [hi])]
  refine h.congr (lim_equiv (fun n => v fun _ => n) (fun n => by rw [(eq n).2, all, Finset.piecewise_univ]) (fun n a => ?_) fun y => ?_).some
  · rw [ann, (eq n).1, sup_assoc, aug]
    congr! 2; ext a
    simp only [mem_augIdeal_iff, Set.union_subset_iff, Finset.coe_univ, Set.image_univ, Set.range_subset_iff]
    exact forall_congr' fun V => imp_congr_left ⟨fun le => ⟨(LU _).trans le, fun i => le ((hU _ _).2 ⟨pow_mem (hγ i).1 _, by simp⟩)⟩,
      fun h x m => ((hU _ _).1 m).elim (min n V h.1 h.2 x)⟩
  · obtain ⟨V, hV, inv⟩ := (M.range _).1 ⟨y, rfl⟩
    exact (IsFiniteZpModule.exists_pow_mem V).imp fun n H => gen _ y fun x m => inv x (((hU _ _).1 m).elim (min n V hV (fun _ => H _) x))

end ArtinAllFields.Tr.IwasawaLayers
