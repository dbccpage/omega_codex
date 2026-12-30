import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
noncomputable section
namespace ArtinAllFields.EF.Sh.HomotopyMultiplicities
open Module LinearMap
variable {L ι H H' H'' : Type} [Field L] [AddCommGroup H] [Module L H] [AddCommGroup H'] [Module L H'] [AddCommGroup H''] [Module L H'']

def eig (T : ι → End L H) (t : ι → L) : Submodule L H := ⨅ a, (T a).maxGenEigenspace (t a)

variable {T : ι → End L H} {T' : ι → End L H'} {T'' : ι → End L H''} {t : ι → L}

theorem mem_eig {v} : v ∈ eig T t ↔ ∀ a, ∃ k : ℕ, ((T a - t a • 1) ^ k) v = 0 := by simp [eig]
theorem map_mem (f : H →ₗ[L] H') (c : ∀ a v, f (T a v) = T' a (f v)) (v) (h : v ∈ eig T t) : f v ∈ eig T' t :=
  mem_eig.2 fun a => (mem_eig.1 h a).imp fun k e => by
    have : Function.Semiconj f (T a - t a • 1 : End L H) (T' a - t a • 1 : End L H') := fun v => by simp [c]
    rw [End.pow_apply, ← this.iterate_right, ← End.pow_apply, e, map_zero]
theorem eig_congr (f : H ≃ₗ[L] H') (c : ∀ a v, f (T a v) = T' a (f v)) : finrank L (eig T t) = finrank L (eig T' t) :=
  (f.ofSubmodules _ _ (le_antisymm (Submodule.map_le_iff_le_comap.2 (map_mem f.toLinearMap c))
    fun v h => ⟨f.symm v, map_mem f.symm.toLinearMap (fun a v => f.injective (by simp [c])) v h, by simp⟩)).finrank_eq

variable [FiniteDimensional L H]
section
variable {E : Type} [Ring E] (ρ : E →+* End L H) {n : ι → E} (e : ∀ a, ρ (n a) = T a - t a • 1)
include e
theorem eig_le_ker {r} (le : finrank L H ≤ r) {W} (h : W ∈ Ideal.span (Set.range fun a => n a ^ r)) : eig T t ≤ ker (ρ W) := fun v m => by
  rw [mem_ker]
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    have := (Submodule.mem_iInf _).1 m a
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat] at this
    rw [map_pow, e]; exact End.pow_map_zero_of_le le this
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]

open scoped IsMulCommutative in
theorem exists_ker_le (c : ∀ a b, Commute (T a) (T b)) (r : ℕ) : ∃ W ∈ Ideal.span (Set.range fun a => n a ^ r), ker (ρ W) ≤ eig T t := by
  obtain ⟨C, _, _, j, x, hx⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsArtinianRing C) (j : C →+* End L H) (x : ι → C), ∀ a, j (x a) = T a - t a • 1 := by
    have := Algebra.isMulCommutative_adjoin L (s := Set.range T) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; intros; exact c a b)
    exact ⟨Algebra.adjoin L (Set.range T), inferInstance, IsArtinianRing.of_finite L _, (Subalgebra.val _).toRingHom,
      fun a => ⟨T a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ - t a • 1, fun _ => rfl⟩
  let B := ρ.range.comap j
  let J : Ideal B :=
    { carrier := {b | ∃ W ∈ Ideal.span (Set.range fun a => n a ^ r), ρ W = j b}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, add_mem a a', by simp [b, b']⟩
      smul_mem' := fun ⟨_, y, h⟩ _ ⟨_, a, b⟩ => ⟨_, Ideal.mul_mem_left _ y a, by simp [h, b]⟩ }
  obtain ⟨w, ⟨W, m, hW⟩, av⟩ : ∃ w ∈ J, ∀ P : Ideal C, P.IsPrime → w.1 ∈ P → J ≤ P.comap B.subtype := by
    by_contra! h
    obtain ⟨P, a, b⟩ := (Ideal.subset_union_prime_finite (s := {P : Ideal C | P.IsPrime ∧ ¬ J ≤ P.comap B.subtype})
      ((IsArtinianRing.setOf_isPrime_finite C).subset fun _ h => h.1) (f := Ideal.comap B.subtype) ⊥ ⊥ (fun P h _ _ => h.1.comap _) (I := J)).1
      fun w m => let ⟨P, a, b, c⟩ := h w m; Set.mem_iUnion₂.2 ⟨P, ⟨a, c⟩, b⟩
    exact a.2 b
  refine ⟨W, m, fun v (z : _ = _) => mem_eig.2 fun a => ?_⟩
  have eq : ρ (n a ^ r) = j (x a ^ r) := by rw [map_pow, map_pow, e, hx]
  obtain ⟨k, hk⟩ : x a ∈ (Ideal.span {w.1}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    exact fun P h => h.2.mem_of_pow_mem r (@av P h.2 (h.1 (Ideal.mem_span_singleton_self _)) ⟨x a ^ r, _, eq⟩ ⟨_, Ideal.subset_span ⟨a, rfl⟩, eq⟩)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hk
  exact ⟨k, by rw [← hx, ← map_pow, ← hy, map_mul, ← hW, End.mul_apply, z, map_zero]⟩
end

theorem rank_add (f : H →ₗ[L] H') (U : Submodule L H) : finrank L (U.map f) + finrank L (U ⊓ ker f :) = finrank L U := by
  rw [← (f.domRestrict U).finrank_range_add_finrank_ker, range_domRestrict, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]; rfl

theorem eig_exact [FiniteDimensional L H''] {α : H →ₗ[L] H'} {β : H' →ₗ[L] H''} (ex : range α = ker β) (c : ∀ a b, Commute (T a) (T b))
    (ca : ∀ a v, α (T a v) = T' a (α v)) (cb : ∀ a v, β (T' a v) = T'' a (β v)) [FiniteDimensional L H'] :
    finrank L (eig T' t) ≤ finrank L (eig T t) + finrank L (eig T'' t) := by
  let E : Subring (End L H × End L H') :=
    { carrier := {W | ∀ v, α (W.1 v) = W.2 (α v)}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' a b v := by simp [a v, b v]
      neg_mem' a v := by simp [a v]
      mul_mem' a b v := (a _).trans (congrArg _ (b v)) }
  let n (a) : E := ⟨(T a - t a • 1, T' a - t a • 1), fun v => by simp [ca]⟩
  obtain ⟨W, m, l⟩ := exists_ker_le (t := t) ((RingHom.fst _ _).comp E.subtype) (n := n) (fun _ => rfl) c (finrank L H')
  have l' := eig_le_ker (T := T') (t := t) ((RingHom.snd _ _).comp E.subtype) (n := n) (fun _ => rfl) le_rfl m
  have h1 := rank_add β (eig T' t)
  have h2 := rank_add α ((eig T' t).comap α)
  rw [Submodule.map_comap_eq, ex, inf_comm, inf_of_le_right (ker_le_comap α)] at h2
  have h3 := rank_add W.1.1 ((eig T' t).comap α)
  have := Submodule.finrank_mono (show (eig T' t).map β ≤ eig T'' t from Submodule.map_le_iff_le_comap.2 (map_mem β cb))
  have := Submodule.finrank_mono (show ((eig T' t).comap α).map W.1.1 ≤ ker α from Submodule.map_le_iff_le_comap.2 fun v h => (W.2 v).trans (l' h))
  have := Submodule.finrank_mono ((inf_le_right (a := (eig T' t).comap α) (b := ker W.1.1)).trans l)
  omega

section
variable {A X Y Z : Type} [CommRing A] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
def blk [Module A X] [Module A Y] [Module A Z] (d : X →ₗ[A] Y) (d' : Y →ₗ[A] Z) (W : Y →ₗ[A] Y) : Y × X →ₗ[A] Z × Y :=
  (d' ∘ₗ fst _ _ _).prod (W.coprod d)

theorem ker_blk [Module L X] [Module L Y] [Module L Z] [FiniteDimensional L X] {d : X →ₗ[L] Y} {d' : Y →ₗ[L] Z} {W}
    {i : H →ₗ[L] Y} {τ : X →ₗ[L] H} {π : H →ₗ[L] H'} {w : End L H} {w' : End L H'} (inj : Function.Injective i) (sur : Function.Surjective π)
    (ei : range i = ker d') (eπ : range τ = ker π) (hτ : ∀ x, i (τ x) = d x) (hi : ∀ x, i (w x) = W (i x)) (hπ : π ∘ₗ w = w' ∘ₗ π) :
    finrank L (ker (blk d d' W)) = finrank L (ker w') + finrank L X := by
  have := Module.Finite.of_surjective π sur
  have k : ker (blk d d' W) = (ker (w.coprod τ)).map (i.prodMap .id) := by
    ext ⟨y, x⟩
    have z (a) : w a + τ x = 0 ↔ W (i a) + d x = 0 := by rw [← inj.eq_iff, map_add, map_zero, hi, hτ]
    have : d' y = 0 ↔ ∃ a, i a = y := (SetLike.ext_iff.1 ei y).symm
    simp [blk, z, this]; grind
  have r : range (w.coprod τ) = (range w').comap π := by
    rw [range_coprod, eπ, ← Submodule.comap_map_eq, ← range_comp, hπ, range_comp_of_range_eq_top _ (range_eq_top.2 sur)]
  rw [k, ← (Submodule.equivMapOfInjective (i.prodMap .id) (inj.prodMap Function.injective_id) _).finrank_eq]
  have h1 := (w.coprod τ).finrank_range_add_finrank_ker
  rw [r, ← rank_add π, Submodule.map_comap_eq_of_surjective sur, inf_of_le_right (ker_le_comap π), finrank_prod] at h1
  have h2 := π.finrank_range_add_finrank_ker
  rw [range_eq_top.2 sur, finrank_top] at h2
  have := w'.finrank_range_add_finrank_ker
  omega

variable (L) in
theorem ker_blk_le [Module A X] [Module A Y] [Module A Z] [Free A X] [Free A Y] [Free A Z] [Module.Finite A X] [Module.Finite A Y] [Module.Finite A Z]
    [Algebra A L] (d : X →ₗ[A] Y) (d' : Y →ₗ[A] Z) (W : Y →ₗ[A] Y) : ∃ c, algebraMap A L c ≠ 0 ∧ ∀ (K : Type) [Field K] [Algebra A K], algebraMap A K c ≠ 0 →
      finrank K (ker (blk (d.baseChange K) (d'.baseChange K) (W.baseChange K))) ≤ finrank L (ker (blk (d.baseChange L) (d'.baseChange L) (W.baseChange L))) := by
  classical
  have := (algebraMap A L).domain_nontrivial
  have x := Free.chooseBasis A X; have y := Free.chooseBasis A Y; have z := Free.chooseBasis A Z
  let M := toMatrix (y.prod x) (z.prod y) (blk d d' W)
  have key (K : Type) [Field K] [Algebra A K] : (M.map (algebraMap A K)).rank +
      finrank K (ker (blk (d.baseChange K) (d'.baseChange K) (W.baseChange K))) = finrank A Y + finrank A X := by
    let b := (y.baseChange K).prod (x.baseChange K); let b' := (z.baseChange K).prod (y.baseChange K)
    have : M.map (algebraMap A K) = toMatrix b b' (blk (d.baseChange K) (d'.baseChange K) (W.baseChange K)) := by
      ext (i | i) (j | j) <;> simp [M, b, b', blk, toMatrix_apply, Algebra.smul_def]
    rw [Matrix.rank_eq_finrank_range_toLin _ b' b, this, Matrix.toLin_toMatrix, finrank_range_add_finrank_ker, finrank_prod, finrank_baseChange, finrank_baseChange]
  obtain ⟨a, b, h⟩ := (ArtinSoluble.G.le_rank_iff (M.map (algebraMap A L)) _).1 le_rfl
  refine ⟨(M.submatrix a b).det, by rwa [RingHom.map_det], fun K _ _ h => ?_⟩
  rw [RingHom.map_det] at h
  have := (ArtinSoluble.G.le_rank_iff (M.map (algebraMap A K)) _).2 ⟨a, b, h⟩
  have := key K; have := key L
  omega
end

end ArtinAllFields.EF.Sh.HomotopyMultiplicities
