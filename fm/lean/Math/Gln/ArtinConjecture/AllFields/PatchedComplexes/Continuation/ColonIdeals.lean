import Mathlib
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity

set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.ColonsAlongFlatMaps
open IsLocalRing

variable {A R : Type} [CommRing A] [CommRing R] {f : A →+* R}

set_option maxHeartbeats 800000 in
theorem mem_map_colon_step (h : f.Flat) {I K : Ideal A} {x : R} (β : A) (hx : x ∈ K.map f) (hβ : f β * x ∈ I.map f) :
    x ∈ (K ⊓ I.colon ({β} : Set A)).map f := by
  classical
  letI := f.toAlgebra
  haveI : Module.Flat A R := h
  obtain ⟨n, a, r, e⟩ := Submodule.mem_span_set'.1 hx
  obtain ⟨m, c, q, e'⟩ := Submodule.mem_span_set'.1 hβ
  choose a₀ ha using fun i => (r i).2
  choose c₀ hc using fun i => (q i).2
  have key : ∑ l : Fin n ⊕ Fin m, (Sum.elim (fun i => β * a₀ i) (fun i => -c₀ i) l) • (Sum.elim a c l : R) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, map_neg, (ha _).2, (hc _).2]
    simp only [smul_eq_mul] at e e'
    rw [← sub_eq_zero.2 e'.symm, ← e, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨k, g, y, hy, hg⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := R) (ι := Fin n ⊕ Fin m)
    (f := Sum.elim (fun i => β * a₀ i) (fun i => -c₀ i)) (x := Sum.elim a c) key
  have ex : x = ∑ j, f (∑ i, a₀ i * g (.inl i) j) * y j := by
    simp only [smul_eq_mul] at e
    rw [← e]
    simp only [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hy (.inl i)
    simp only [Sum.elim_inl, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at this
    rw [this, ← (ha i).2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
  rw [ex]
  refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f ⟨?_, ?_⟩)
  · exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (ha i).1
  · refine Submodule.mem_colon_singleton.2 ?_
    have := hg j
    rw [Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, add_neg_eq_zero] at this
    rw [smul_eq_mul, mul_comm, Finset.mul_sum]
    simp only [← mul_assoc]
    rw [this]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (hc i).1

theorem mem_map_colon (h : f.Flat) {I K : Ideal A} (fg : K.FG) {x : R} (hx : ∀ β ∈ K, f β * x ∈ I.map f) :
    x ∈ (I.colon (K : Set A)).map f := by
  classical
  obtain ⟨s, rfl⟩ := fg
  suffices ∀ t ⊆ s, x ∈ (I.colon (t : Set A)).map f by
    have e : I.colon ((Submodule.span A (s : Set A) : Ideal A) : Set A) = I.colon (s : Set A) := Submodule.colon_span
    rw [e]; exact this s subset_rfl
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _
    rw [show I.colon ((∅ : Finset A) : Set A) = ⊤ from eq_top_iff.2 fun a _ => Submodule.mem_colon.2 (by simp), Ideal.map_top]
    trivial
  | insert β t _ ih =>
    intro sub
    refine Ideal.map_mono ?_ (mem_map_colon_step h β (ih ((Finset.subset_insert β t).trans sub))
      (hx β (Ideal.subset_span (sub (Finset.mem_insert_self β t)))))
    intro a ⟨u, v⟩
    refine Submodule.mem_colon.2 fun b hb => ?_
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact Submodule.mem_colon_singleton.1 v
    · exact Submodule.mem_colon.1 u b hb

theorem descend [IsLocalRing R] (h : f.Flat) {I : Ideal A} {b : A} (hb : f b ∈ I.map f) :
    ∃ d ∉ (maximalIdeal R).comap f, d * b ∈ I := by
  by_contra! k
  have one := mem_map_colon h (K := Ideal.span {b}) (I := I) ⟨{b}, by simp⟩ (x := 1) fun β hβ => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hβ
    rw [mul_one, map_mul]; exact Ideal.mul_mem_right _ _ hb
  refine (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.map_le_iff_le_comap.2 (fun d hd => ?_) one))
  by_contra hd'
  exact k d hd' (Ideal.mem_colon_span_singleton.1 hd)

theorem exists_colon_le [IsNoetherianRing R] (T J K : Ideal R) (m : ℕ) :
    ∃ M, (T ⊔ J ^ M).colon (K : Set R) ≤ J ^ m ⊔ T.colon (K : Set R) := by
  classical
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian K
  have col : ∀ T' : Ideal R, T'.colon ((Submodule.span R (s : Set R) : Ideal R) : Set R) = T'.colon (s : Set R) := fun T' => Submodule.colon_span
  let v : R →ₗ[R] (s → R ⧸ T) := LinearMap.pi fun β => (Submodule.mkQ T) ∘ₗ LinearMap.mulLeft R (β : R)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul J (LinearMap.range v)
  refine ⟨m + k, fun x hx => ?_⟩
  rw [col] at hx ⊢
  have mem : v x ∈ J ^ (m + k) • (⊤ : Submodule R (s → R ⧸ T)) := by
    rw [← Finset.univ_sum_single (v x)]
    refine sum_mem fun β _ => ?_
    obtain ⟨t, ht, u, hu, e⟩ := Submodule.mem_sup.1 (Submodule.mem_colon.1 hx β β.2)
    have : v x β = u • Submodule.Quotient.mk 1 := by
      change Submodule.Quotient.mk ((β : R) * x) = _
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      rw [smul_eq_mul] at e
      simpa [mul_comm (β : R) x, ← e] using ht
    rw [this, Pi.single_smul]
    exact Submodule.smul_mem_smul hu trivial
  have := (hk (m + k) (Nat.le_add_left k m)).le ⟨mem, LinearMap.mem_range_self v x⟩
  rw [Nat.add_sub_cancel] at this
  replace := Submodule.smul_mono le_rfl (inf_le_right : _ ≤ LinearMap.range v) this
  rw [LinearMap.range_eq_map, ← Submodule.map_smul'', Submodule.mem_map] at this
  obtain ⟨e, he, ev⟩ := this
  rw [smul_eq_mul, Ideal.mul_top] at he
  refine Submodule.mem_sup.2 ⟨e, he, x - e, Submodule.mem_colon.2 fun β hβ => ?_, add_sub_cancel _ _⟩
  have := congrFun ev ⟨β, hβ⟩
  change Submodule.Quotient.mk (β * e) = Submodule.Quotient.mk (β * x) at this
  rw [Submodule.Quotient.eq] at this
  rw [smul_eq_mul, show (x - e) * β = -(β * e - β * x) by ring]
  exact neg_mem this

theorem mem_of_forall_sup [IsLocalRing R] [IsNoetherianRing R] {I a : Ideal R} (ha : a ≤ maximalIdeal R) {x : R}
    (h : ∀ L, x ∈ I ⊔ a ^ L) : x ∈ I := by
  by_cases ne : I = ⊤
  · exact ne ▸ trivial
  haveI := Ideal.Quotient.nontrivial_iff.2 ne
  haveI : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (a.map (Ideal.Quotient.mk I)) (fun e => ?_), Ideal.mem_iInf]
  · intro L
    rw [← Ideal.map_pow, ← bot_sup_eq (a := (a ^ L).map _), ← Ideal.map_quotient_self I, ← Ideal.map_sup]
    exact Ideal.mem_map_of_mem _ (h L)
  · refine (maximalIdeal.isMaximal (R ⧸ I)).ne_top (top_le_iff.1 (e ▸ Ideal.map_le_iff_le_comap.2 (ha.trans ?_)))
    haveI : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
    exact le_of_eq (IsLocalRing.maximalIdeal_comap _).symm

def Cond (Q bd J : Ideal A) (I : ℕ → Ideal A) (m : ℕ) (b : A) : Prop :=
  ∃ k : ℕ, ∀ M, ∃ d ∉ Q, d * b ∈ J ^ m ⊔ (I M).colon ((bd ^ k : Ideal A) : Set A)

theorem exists_uniform {Q : Ideal A} [Q.IsPrime] {I I' : Ideal A} (fg : I.FG) (h : ∀ x ∈ I, ∃ d ∉ Q, d * x ∈ I') :
    ∃ d ∉ Q, ∀ x ∈ I, d * x ∈ I' := by
  classical
  obtain ⟨s, rfl⟩ := fg
  suffices ∀ t ⊆ s, ∃ d ∉ Q, ∀ x ∈ t, d * x ∈ I' by
    obtain ⟨d, hd, k⟩ := this s subset_rfl
    exact ⟨d, hd, fun x hx => (Submodule.span_le.2 fun y hy => Submodule.mem_colon_singleton.2 (show y * d ∈ I' by rw [mul_comm]; exact k y hy) :
      Submodule.span A (s : Set A) ≤ I'.colon ({d} : Set A)) hx |> Submodule.mem_colon_singleton.1 |> fun q => by rwa [smul_eq_mul, mul_comm] at q⟩
  intro t
  induction t using Finset.induction with
  | empty => exact fun _ => ⟨1, (Ideal.ne_top_iff_one Q).1 Ideal.IsPrime.ne_top', by simp⟩
  | insert x t _ ih =>
    intro sub
    obtain ⟨d, hd, k⟩ := ih ((Finset.subset_insert x t).trans sub)
    obtain ⟨d', hd', k'⟩ := h x (Ideal.subset_span (sub (Finset.mem_insert_self x t)))
    refine ⟨d * d', fun m => (Ideal.IsPrime.mem_or_mem inferInstance m).elim hd hd', fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ k'
    · rw [mul_comm d, mul_assoc]; exact Ideal.mul_mem_left _ _ (k y hy)

theorem Cond.mono [IsNoetherianRing A] {Q bd J : Ideal A} [Q.IsPrime] {I I' : ℕ → Ideal A} {m : ℕ} {b : A}
    (le : ∀ M, ∀ x ∈ I M, ∃ d ∉ Q, d * x ∈ I' M) (h : Cond Q bd J I m b) : Cond Q bd J I' m b := by
  obtain ⟨k, h⟩ := h
  refine ⟨k, fun M => ?_⟩
  obtain ⟨d, hd, mem⟩ := h M
  obtain ⟨d', hd', k'⟩ := exists_uniform (IsNoetherian.noetherian (I M)) (le M)
  refine ⟨d' * d, fun q => (Ideal.IsPrime.mem_or_mem inferInstance q).elim hd' hd, ?_⟩
  obtain ⟨e, he, c, hc, ec⟩ := Submodule.mem_sup.1 mem
  refine Submodule.mem_sup.2 ⟨d' * e, Ideal.mul_mem_left _ _ he, d' * c, Submodule.mem_colon.2 fun β hβ => ?_, by rw [mul_assoc, ← ec, mul_add]⟩
  rw [smul_eq_mul, mul_assoc]
  exact k' _ (by simpa using Submodule.mem_colon.1 hc β hβ)

theorem mem_sup_iff [IsNoetherianRing A] [IsNoetherianRing R] [IsLocalRing R] (fl : f.Flat) {bd J : Ideal A} {T X 𝔮 : Ideal R}
    (hX : ∀ r, r ∈ X ↔ ∃ k : ℕ, ∀ β ∈ bd ^ k, f β * r ∈ T) (le : 𝔮 ≤ maximalIdeal R)
    (prim : ∀ (m : ℕ) (y x : R), y ∉ 𝔮 → y * x ∈ X ⊔ J.map f ^ m → x ∈ X ⊔ J.map f ^ m)
    {I : ℕ → Ideal A} (hI : ∀ M, (I M).map f = T ⊔ J.map f ^ M) (m : ℕ) (b : A) :
    f b ∈ X ⊔ J.map f ^ m ↔ Cond (𝔮.comap f) bd J I m b := by
  constructor
  · intro h
    obtain ⟨x, hx, e, he, xe⟩ := Submodule.mem_sup.1 h
    obtain ⟨k, hk⟩ := (hX x).1 hx
    refine ⟨k, fun M => ?_⟩
    obtain ⟨d, hd, mem⟩ := descend fl (I := J ^ m ⊔ (I M).colon ((bd ^ k : Ideal A) : Set A)) (b := b) <| by
      rw [Ideal.map_sup, Ideal.map_pow, ← xe, add_comm]
      exact Submodule.add_mem_sup he (mem_map_colon fl (IsNoetherian.noetherian _) fun β hβ => (hI M).ge (Ideal.mem_sup_left (hk β hβ)))
    exact ⟨d, fun q => hd (Ideal.comap_mono le q), mem⟩
  · rintro ⟨k, h⟩
    obtain ⟨M, hM⟩ := exists_colon_le T (J.map f) ((bd ^ k).map f) m
    obtain ⟨d, hd, mem⟩ := h M
    refine prim m (f d) (f b) hd ?_
    rw [← map_mul]
    have := Ideal.mem_map_of_mem f mem
    rw [Ideal.map_sup, Ideal.map_pow] at this
    refine sup_le le_sup_right ((Ideal.map_le_iff_le_comap.2 fun c hc => ?_).trans (hM.trans (sup_le le_sup_right ?_))) this
    · refine Submodule.mem_colon.2 fun r hr => ?_
      rw [smul_eq_mul, ← hI]
      refine Submodule.span_induction (p := fun r _ => f c * r ∈ (I M).map f) ?_ (by simp) (fun u v _ _ a b => by rw [mul_add]; exact add_mem a b)
        (fun a u _ w => by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ w) hr
      rintro _ ⟨β, hβ, rfl⟩
      rw [← map_mul]
      exact Ideal.mem_map_of_mem f (by simpa using Submodule.mem_colon.1 hc β hβ)
    · intro r hr
      refine Ideal.mem_sup_left ((hX r).2 ⟨k, fun β hβ => ?_⟩)
      rw [mul_comm]
      exact Submodule.mem_colon.1 hr _ (Ideal.mem_map_of_mem f hβ)

theorem primary_of_regular [IsLocalRing R] [IsNoetherianRing R] {X J : Ideal R} [IsRegularLocalRing (R ⧸ X)]
    (h : IsRegularLocalRing (R ⧸ X ⊔ J)) (m : ℕ) {y x : R} (hy : y ∉ X ⊔ J) (e : y * x ∈ X ⊔ J ^ m) : x ∈ X ⊔ J ^ m := by
  let q := Ideal.Quotient.mk X
  haveI : IsRegularLocalRing ((R ⧸ X) ⧸ J.map q) := IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup X J).symm
  obtain ⟨n, t, ind, et⟩ := ArtinAllFields.RegularLocalRings.exists_indep (J.map q)
  have fr := (show ArtinAllFields.EisensteinContinuation₃.IsCoord t from ⟨inferInstance, ind.mem, ind.indep⟩).isFrame
  have key : ∀ (k : ℕ) z, z ∈ X ⊔ J ^ k ↔ q z ∈ J.map q ^ k := fun k z => by
    rw [← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]
  rw [key, et] at e ⊢
  rw [map_mul] at e
  refine fr.mem_of_mul_mem (fun k => hy ?_) e
  have := (key 1 y).2
  rw [pow_one, pow_one] at this
  exact this (et ▸ k)

end ArtinAllFieldsProofs.ColonsAlongFlatMaps
