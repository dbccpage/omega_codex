import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble IsLocalRing Order

namespace CutAux
variable {A B : Type} [CommRing A] [CommRing B]

theorem coheight_colon (I : Ideal A) (x : A) :
    coheight I = coheight (I.colon {x} : Ideal A) + coheight (I ⊔ Ideal.span {x}) := by
  let f : A →ₗ[A] A ⧸ I := I.mkQ ∘ₗ LinearMap.toSpanSingleton A A x
  have h1 : LinearMap.ker f = I.colon {x} := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]; ext a; simp
  have h2 : LinearMap.range f = Submodule.map I.mkQ (Ideal.span {x}) := by
    rw [LinearMap.range_comp, ← LinearMap.span_singleton_eq_range]
  rw [← Module.length_quotient, ← Module.length_quotient, ← Module.length_quotient, ← h1, f.quotKerEquivRange.length_eq,
    ← (Submodule.quotientQuotientEquivQuotientSup I _).length_eq, ← h2]
  exact Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)

theorem coheight_induction [IsLocalRing A] {P : Ideal A → ℕ → Prop} (top : ∀ n, P ⊤ n) (max : ∀ n, 0 < n → P (maximalIdeal A) n)
    (add : ∀ (I : Ideal A) x a b, P (I.colon {x}) a → P (I ⊔ Ideal.span {x}) b → P I (a + b)) (I : Ideal A) (n : ℕ)
    (h : coheight I ≤ n) : P I n := by
  induction n using Nat.strong_induction_on generalizing I with | _ n ih => ?_
  by_cases hI : I = ⊤
  · exact hI ▸ top n
  have pos : ∀ (K : Ideal A) (k : ℕ), K ≠ ⊤ → coheight K ≤ k → 0 < k := fun K k hK hk =>
    Nat.pos_of_ne_zero fun h0 => hK (by simpa [h0] using hk)
  rcases (le_maximalIdeal hI).eq_or_lt with e | e
  · exact e ▸ max n (pos I n hI h)
  obtain ⟨x, hx, hxI⟩ := SetLike.exists_of_lt e
  rw [coheight_colon I x] at h
  obtain ⟨a, ha, -⟩ := ENat.le_coe_iff.1 (le_self_add.trans h)
  obtain ⟨b, hb, -⟩ := ENat.le_coe_iff.1 (le_add_self.trans h)
  rw [ha, hb] at h
  norm_cast at h
  have h1 := pos _ a (by rw [Ideal.ne_top_iff_one]; simpa using hxI) ha.le
  have h2 := pos _ b (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    (sup_le e.le ((Ideal.span_singleton_le_iff_mem _).2 hx))) hb.le
  have := add I x a (n - a) (ih a (by omega) _ ha.le) (ih _ (by omega) _ (hb.le.trans (Nat.cast_le.2 (by omega))))
  rwa [Nat.add_sub_cancel' (by omega)] at this

theorem pow_le_of_coheight [IsLocalRing A] {I : Ideal A} {n : ℕ} (h : coheight I ≤ n) : maximalIdeal A ^ n ≤ I := by
  refine coheight_induction (P := fun I n => maximalIdeal A ^ n ≤ I) (fun _ => le_top) (fun n h => Ideal.pow_le_self h.ne')
    (fun I x a b ha hb => ?_) I n h
  rw [pow_add]
  refine (Ideal.mul_mono ha hb).trans (Ideal.mul_le.2 fun r hr s hs => ?_)
  rw [sup_comm] at hs
  obtain ⟨c, d, hd, rfl⟩ := Ideal.mem_span_singleton_sup.1 hs
  rw [mul_add, mul_left_comm]
  exact add_mem (I.mul_mem_left _ (by simpa using hr)) (I.mul_mem_left _ hd)

theorem coheight_le_of_le_sup [IsLocalRing A] [IsNoetherianRing A] {I J : Ideal A} {n : ℕ} (h : coheight I ≤ n)
    (hI : I ≤ J ⊔ maximalIdeal A ^ (n + 1)) : coheight J ≤ n := by
  have : maximalIdeal A ^ n ≤ J := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson _) (by rw [smul_eq_mul, ← pow_succ']; exact (pow_le_of_coheight h).trans hI)
  exact (coheight_anti (hI.trans (sup_le le_rfl ((Ideal.pow_le_pow_right n.le_succ).trans this)))).trans h

theorem coheight_fibre [IsLocalRing A] (f : A →+* B) {I : Ideal A} {J : Ideal B} {n k : ℕ} (h : coheight I ≤ n)
    (h' : coheight (J ⊔ (maximalIdeal A).map f) ≤ k) : coheight (J ⊔ I.map f) ≤ (n * k : ℕ) := by
  refine coheight_induction (P := fun I n => coheight (J ⊔ I.map f) ≤ (n * k : ℕ)) (fun _ => by simp [Ideal.map_top])
    (fun n h => h'.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h))) (fun I x a b ha hb => ?_) I n h
  rw [coheight_colon _ (f x), add_mul, Nat.cast_add]
  refine add_le_add ((coheight_anti (sup_le (fun y hy => ?_) (Ideal.map_le_iff_le_comap.2 fun y hy => ?_))).trans ha) ?_
  · exact Submodule.mem_colon_singleton.2 (Ideal.mem_sup_left (J.mul_mem_right _ hy))
  · refine Submodule.mem_colon_singleton.2 (Ideal.mem_sup_right ?_)
    simpa using Ideal.mem_map_of_mem f (Submodule.mem_colon_singleton.1 hy)
  · rwa [Ideal.map_sup, Ideal.map_span, Set.image_singleton, ← sup_assoc] at hb

theorem exists_coheight_le [IsLocalRing A] [IsNoetherianRing A] {I : Ideal A} (h : maximalIdeal A ≤ I.radical) :
    ∃ n : ℕ, coheight I ≤ n := by
  by_cases hI : I = ⊤
  · exact ⟨0, by simp [hI]⟩
  have := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I
    ⟨⟨inferInstance, le_maximalIdeal hI⟩, fun P hP _ => h.trans (hP.1.radical_le_iff.2 hP.2)⟩
  rw [← Module.length_quotient, Module.length_eq_of_surjective (S := A) (R := A ⧸ I) Ideal.Quotient.mk_surjective]
  exact ⟨_, (ENat.coe_toNat Module.length_ne_top).ge⟩

theorem cuts_iff [IsLocalRing A] {I : Ideal A} {m R : ℕ} :
    Cuts I m R ↔ ∃ h : Fin m → A, (∀ i, h i ∈ maximalIdeal A) ∧ coheight (I ⊔ Ideal.span (Set.range h)) ≤ R := by
  simp only [Cuts, Module.length_quotient]; rfl
end CutAux
open CutAux

theorem Cuts.of_le {A : Type} [CommRing A] {I J : Ideal A} {m R : ℕ} (h : Cuts I m R) (hI : I ≤ J) : Cuts J m R := by
  obtain ⟨x, hx, h⟩ := h
  refine ⟨x, hx, le_trans ?_ h⟩
  rw [Module.length_quotient, Module.length_quotient]
  exact coheight_anti (sup_le_sup_right hI _)

variable {A B : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
  {I J : Ideal A} {m m' R R' : ℕ}

theorem Cuts.of_sup {f : Fin m' → A} (hf : ∀ i, f i ∈ maximalIdeal A) (h : Cuts (I ⊔ Ideal.span (Set.range f)) m R) :
    Cuts I (m + m') R := by
  obtain ⟨x, hx, h⟩ := cuts_iff.1 h
  refine cuts_iff.2 ⟨Fin.append x f, Fin.addCases (by simpa using hx) (by simpa using hf), (coheight_anti ?_).trans h⟩
  rw [sup_assoc]
  refine sup_le_sup_left (sup_le (CA.span_range_le.2 fun i => ?_) (CA.span_range_le.2 fun i => ?_)) _
  exacts [Ideal.subset_span ⟨_, Fin.append_right _ _ i⟩, Ideal.subset_span ⟨_, Fin.append_left _ _ i⟩]

theorem Cuts.mono (h : Cuts I m R) (hI : I ≤ J) (hm : m ≤ m') (hR : R ≤ R') : Cuts J m' R' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨x, hx, h⟩ := Cuts.of_sup (f := fun _ : Fin k => (0 : A)) (fun _ => zero_mem _) (h.of_le (hI.trans le_sup_left))
  exact ⟨x, hx, h.trans (Nat.cast_le.2 hR)⟩

theorem cuts_zero_one : Cuts I 0 1 ↔ maximalIdeal A ≤ I := by
  rw [cuts_iff]
  refine ⟨fun ⟨x, _, h⟩ => by simpa [Set.range_eq_empty] using pow_le_of_coheight h,
    fun h => ⟨0, fun _ => zero_mem _, (coheight_anti (h.trans le_sup_left)).trans ?_⟩⟩
  rw [← Module.length_quotient, Module.length_eq_one_iff.2 (isSimpleModule_iff_isCoatom.2 (maximalIdeal.isMaximal A).1)]
  rfl

theorem exists_cuts_iff : (∃ R, Cuts I m R) ↔ ringKrullDim (A ⧸ I) ≤ m := by
  refine ⟨fun ⟨R, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, h⟩ := cuts_iff.1 h
    simpa using CA.dim_quot_le_card (I := I) hx fun y hy => ⟨R, pow_le_of_coheight h (Ideal.pow_mem_pow hy R)⟩
  by_cases hI : I = ⊤
  · exact ⟨1, (cuts_zero_one.2 (hI ▸ le_top)).mono le_rfl m.zero_le le_rfl⟩
  obtain ⟨n, y, hn, hy, hr⟩ := CA.exists_system_of_parameters (le_maximalIdeal hI)
  obtain ⟨R, hR⟩ := exists_coheight_le hr
  exact ⟨R, (cuts_iff.2 ⟨y, hy, hR⟩).mono le_rfl (by rw [hn] at h; exact_mod_cast h) le_rfl⟩

theorem Cuts.fibre (f : A →+* B) [IsLocalHom f] {J : Ideal B} (hI : I.map f ≤ J) (h : Cuts I m R)
    (h' : Cuts (J ⊔ (maximalIdeal A).map f) m' R') : Cuts J (m + m') (R * R') := by
  obtain ⟨x, hx, h⟩ := cuts_iff.1 h
  obtain ⟨y, hy, h'⟩ := cuts_iff.1 h'
  rw [sup_right_comm] at h'
  rw [add_comm]
  refine Cuts.of_sup (f := fun i => f (x i)) (fun i => map_nonunit f _ (hx i))
    (cuts_iff.2 ⟨y, hy, (coheight_anti ?_).trans (coheight_fibre f h h')⟩)
  rw [Ideal.map_sup, CA.map_span_range, sup_right_comm, ← sup_assoc, sup_eq_left.2 hI]

theorem cuts_map_iff (f : A →+* B) (hf : Function.Surjective f) : Cuts (I.map f) m R ↔ Cuts (I ⊔ RingHom.ker f) m R := by
  have := IsLocalHom.of_surjective f hf
  unfold Cuts
  rw [(hf.comp_left (α := Fin m)).exists]
  refine exists_congr fun x => and_congr (by simp) ?_
  rw [Module.length_quotient, Module.length_quotient, Set.range_comp, ← Ideal.map_span, ← Ideal.map_sup,
    ← Ideal.coheight_comap_of_surjective _ hf, Ideal.comap_map_of_surjective _ hf, sup_right_comm]
  rfl

end ArtinAllFields.BaseChange₃
