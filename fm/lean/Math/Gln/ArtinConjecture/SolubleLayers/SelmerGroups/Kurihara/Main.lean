import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
noncomputable section
namespace ArtinSoluble.System
open Iwasawa Expansion
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A A' B B' ι κ : Type} [CommRing A] [CommRing A'] [CommRing B]
  [CommRing B'] {S S' T U : Set (Place p)} {θ : System K.toSubgroup A} {Q : ι → Marked p}
  {f : Iwasawa A (Cl K.toSubgroup S) →+* B}

theorem KuriharaRichHypotheses.of_isUnit (h : θ.KuriharaRichHypotheses S f) {f' : Iwasawa A (Cl K.toSubgroup S) →+* B'}
    (hf : ∀ r, IsUnit (f r) → IsUnit (f' r)) : θ.KuriharaRichHypotheses S f' :=
  { h with rich := h.rich.imp fun _ => hf _ }

theorem Through.of_isUnit (h : θ.Through S Q f) {f' : Iwasawa A (Cl K.toSubgroup S) →+* B'}
    (hf : ∀ r, IsUnit (f r) → IsUnit (f' r)) (root : ∀ i, f' (θ.euler S (Q i).w (Q i).φ) = 0) : θ.Through S Q f' :=
  ⟨h.toKuriharaRichHypotheses.of_isUnit hf, h.deep, h.notMem, h.inj, root, fun i => hf _ (h.simple i)⟩

theorem Through.map (h : θ.Through S Q f) (g : B →+* B') : θ.Through S Q (g.comp f) :=
  h.of_isUnit (fun _ k => k.map g) fun i => by simp [h.root i]

theorem Through.comp (h : θ.Through S Q f) {e : κ → ι} (he : Function.Injective e) : θ.Through S (Q ∘ e) f :=
  ⟨h.toKuriharaRichHypotheses, fun _ => h.deep _, fun _ => h.notMem _, fun _ _ g hg k => he (h.inj _ _ g hg k), fun _ => h.root _,
    fun _ => h.simple _⟩

theorem KuriharaRichHypotheses.level (h : θ.KuriharaRichHypotheses S f) (hS' : IsLevel K S') (k : S ⊆ S') :
    θ.KuriharaRichHypotheses S' (f.comp (lower K A k).toRingHom) :=
  ⟨h.odd, h.complex, h.normRel.mono hS' k, by simpa using h.rich⟩

theorem Through.level (h : θ.Through S Q f) (hS' : IsLevel K S') (k : S ⊆ S') (hQ : ∀ i, (Q i).w ∉ S') :
    θ.Through S' Q (f.comp (lower K A k).toRingHom) :=
  ⟨h.toKuriharaRichHypotheses.level hS' k, h.deep, hQ, h.inj, by simpa using h.root, by simpa using h.simple⟩

theorem Through.mapCoeff {j : A →+* A'} {f : Iwasawa A' (Cl K.toSubgroup S) →+* B}
    (h : θ.Through S Q (f.comp (mapCoeff _ j))) : (θ.map j).Through S Q f :=
  ⟨⟨h.odd, h.complex, h.normRel.map j, by simpa using h.rich⟩, h.deep, h.notMem, h.inj, by simpa using h.root,
    by simpa using h.simple⟩

open Polynomial in
omit [Fact p.Prime] in
theorem of_factor {q : Marked p} {α : A} {H' : A[X]} (hH : θ.H q.w = (1 - C α * X) * H')
    (hf : f (algebraMap A _ α) * f (of A (cl K S q.φ)) = 1) :
    f (θ.euler S q.w q.φ) = 0 ∧ f (θ.cofactor S q) = f (aeval (of A (cl K S q.φ)) H') := by
  refine ⟨by simp [euler, hH, hf], ?_⟩
  simp [cofactor, hH, hf]
  linear_combination f (aeval (of A (cl K S q.φ)) H') * hf

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {D D' : Finset ι → B}

variable (θ Q f) in
def Expands (h : S ⊆ T) (r : Iwasawa A (Cl K.toSubgroup T)) (D : Finset ι → B) : Prop :=
  HasExpansion (f.comp (lower K A h).toRingHom) r (fun i => of A (cl K T (Q i).τ) - 1)
    (fun i => θ.euler T (Q i).w (Q i).φ) fun J => (∏ i ∈ J, f (θ.cofactor S (Q i))) * D J

theorem isKurihara_iff : θ.IsKurihara S Q f D ↔ ∀ T (h : S ⊆ T), IsLevel K T → (∀ i, (Q i).w ∈ T) →
    θ.Expands Q f h (θ.meas T) fun J => f (θ.eul S (T \ (S ∪ ⋃ i, (Q i).w.prime K))) * D J := by
  simp only [IsKurihara, Expands, mul_left_comm (f (θ.eul S _))]

section
variable {h : S ⊆ T} {r : Iwasawa A (Cl K.toSubgroup T)}

theorem Expands.push {k : T ⊆ U} {r} (e : θ.Expands Q f (h.trans k) r D) : θ.Expands Q f h (lower K A k r) D := by
  have := HasExpansion.push e (lower K A k).toRingHom (f.comp (lower K A h).toRingHom) (by simp)
  simpa [Expands] using this

theorem Expands.mul_left (e : θ.Expands Q f h r D) (a) :
    θ.Expands Q f h (a * r) fun J => f (lower K A h a) * D J := by
  simp only [Expands, ← mul_left_comm (f (lower K A h a))]
  exact HasExpansion.mul_left e a

theorem Expands.of_mul_left {a} (ha : IsUnit (f (lower K A h a)))
    (e : θ.Expands Q f h (a * r) fun J => f (lower K A h a) * D J) : θ.Expands Q f h r D := by
  simp only [Expands, ← mul_left_comm (f (lower K A h a))] at e
  exact HasExpansion.of_mul_left (a := a) ha e

theorem Expands.lead (e : θ.Expands Q f h r D) (t : θ.Through S Q f) {F x y} (hF : IsArc Q f h F x y) :
    Lead (Fintype.card ι) (F r) ((∏ i, f (θ.cofactor S (Q i))) * form D x y) := by
  convert HasExpansion.lead e F hF.const (fun i => hF.lead_tau (t.deep i) (t.notMem i))
    fun i => hF.lead_euler (t.root i) using 1
  rw [form, form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.prod_mul_prod_compl J, Expansion.mono, Expansion.mono, Finset.prod_mul_distrib]; ring

theorem Expands.unique [PComplete p A] (e : θ.Expands Q f h r D) (e' : θ.Expands Q f h r D') (t : θ.Through S Q f)
    (hT : IsLevel K T) (hQ : IsFree K T Q) : D = D' := form_injective fun x y => by
  obtain ⟨F, hF, -⟩ := hQ.exists_arc hT h f x y
  exact (IsUnit.prod_univ_iff.2 t.simple).mul_left_cancel ((e.lead t hF).unique (e'.lead t hF))
end

theorem eul_tower (θ : System K.toSubgroup A) (h0 : IsLevel K S') (hT : IsLevel K T) (hU : IsLevel K U)
    (h : S' ⊆ T) (k : T ⊆ U) : θ.eul S (U \ S') = θ.eul S (U \ T) * θ.eul S (T \ S') := by
  rw [← θ.eul_union (hU.toIsPrimeSet.diff hT.stable) (hT.toIsPrimeSet.diff h0.stable)
    (Set.disjoint_left.2 fun _ a b => a.2 b.1), Set.diff_union_diff_cancel k h]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mem_add (i : ι) : (Q i).w ∈ S ∪ ⋃ i, (Q i).w.prime K :=
  .inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)

theorem Through.exists_free (t : θ.Through S Q f) : ∃ T, IsLevel K T ∧ S ⊆ T ∧ (∀ i, (Q i).w ∈ T) ∧
    IsUnit (f (θ.eul S (T \ (S ∪ ⋃ i, (Q i).w.prime K)))) ∧ IsFree K T Q := by
  obtain ⟨T, h1, h2, h3, h4⟩ := t.toKuriharaRichHypotheses.exists_free
    (t.normRel.level.union (isPrimeSet_iUnion fun i => (Q i).w)) Set.subset_union_left
  exact ⟨T, h1, Set.subset_union_left.trans h2, fun i => h2 (mem_add i), θ.isUnit_eul f fun w hw => (h3 w hw).2,
    h4 Q t.deep mem_add t.inj⟩

theorem IsKurihara.map (h : θ.IsKurihara S Q f D) (g : B →+* B') :
    θ.IsKurihara S Q (g.comp f) fun J => g (D J) := fun T k hT hQ => by
  simpa only [map_mul, map_prod, RingHom.comp_apply, RingHom.comp_assoc] using (h T k hT hQ).map g

theorem IsKurihara.mapCoeff {j : A →+* A'} {f : Iwasawa A' (Cl K.toSubgroup S) →+* B}
    (h : θ.IsKurihara S Q (f.comp (mapCoeff _ j)) D) (hS : IsLevel K S) : (θ.map j).IsKurihara S Q f D :=
  fun T k hT hQ => by
  have := (h T k hT hQ).push (Iwasawa.mapCoeff _ j) (f.comp (lower K A' k).toRingHom) (by simp [push_mapCoeff])
  simpa [θ.mapCoeff_eul j (hT.toIsPrimeSet.diff (hS.union (isPrimeSet_iUnion fun i => (Q i).w)).stable)] using this

theorem IsKurihara.level (h : θ.IsKurihara S Q f D) (hS : IsLevel K S) (hS' : IsLevel K S') (k : S ⊆ S')
    (hQ : ∀ i, (Q i).w ∉ S') :
    θ.IsKurihara S' Q (f.comp (lower K A k).toRingHom) fun J => f (θ.eul S (S' \ S)) * D J := fun T l hT hQT => by
  have hZ := hT.toIsPrimeSet.diff (hS'.union (isPrimeSet_iUnion fun i => (Q i).w)).stable
  have d : Disjoint S' (⋃ i, (Q i).w.prime K) := Set.disjoint_iUnion_right.2 fun i => disjoint_prime hS'.stable (hQ i)
  have e : T \ (S ∪ ⋃ i, (Q i).w.prime K) = T \ (S' ∪ ⋃ i, (Q i).w.prime K) ∪ S' \ S := by
    generalize (⋃ i, (Q i).w.prime K) = Z at d; clear * - k l d; tauto_set
  convert h T (k.trans l) hT hQT using 1
  · exact RingHom.ext fun r => by simp
  · funext J
    rw [e, θ.eul_union hZ (hS'.toIsPrimeSet.diff hS.stable) (Set.disjoint_left.2 fun _ a b => a.2 (.inl b.1))]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, θ.lower_eul k hZ, lower_cofactor, map_mul]
    ring

theorem IsKurihara.reindex (h : θ.IsKurihara S Q f D) (e : κ ≃ ι) :
    θ.IsKurihara S (Q ∘ e) f fun J => D (J.map e.toEmbedding) := fun T k hT hQ => by
  have := (h T k hT (e.surjective.forall.2 hQ)).reindex e
  rw [← e.surjective.iUnion_comp] at this
  simpa using this

theorem isKurihara_conj {Q' : ι → Marked p} (hθ : θ.NormRel S) (hS : ∀ i, (Q i).w ∉ S)
    (hQ : ∀ i, ∃ g ∈ K.toSubgroup, Q' i = g • Q i) : θ.IsKurihara S Q' f = θ.IsKurihara S Q f := by
  choose g hg e using hQ
  have e1 : ∀ i, (g i • (Q i).w).prime K = (Q i).w.prime K := fun i => Place.prime_eq_of_mem ⟨_, hg i, rfl⟩
  funext D
  refine propext (forall₃_congr fun T k hT => ?_)
  simp only [e, euler, cofactor, Marked.smul_w, Marked.smul_τ, Marked.smul_φ, cl_conj (hg _), e1,
    hθ.H_smul _ (hS _) _ (hg _), hT.stable.smul_mem_iff (hg _)]

theorem kurihara_conj {Q' : ι → Marked p} (hθ : θ.NormRel S) (hS : ∀ i, (Q i).w ∉ S)
    (hQ : ∀ i, ∃ g ∈ K.toSubgroup, Q' i = g • Q i) : θ.kurihara S Q' f = θ.kurihara S Q f := by
  unfold kurihara; rw [isKurihara_conj hθ hS hQ]

open Polynomial in
theorem IsKurihara.of_root (h : θ.IsKurihara S Q f D) {α : ι → A} {H' : ι → A[X]}
    (hH : ∀ i, θ.H (Q i).w = (1 - C (α i) * X) * H' i)
    (hf : ∀ i, f (algebraMap A _ (α i)) * f (of A (cl K S (Q i).φ)) = 1) (k : S ⊆ T) (hT : IsLevel K T)
    (hQ : ∀ i, (Q i).w ∈ T) :
    HasExpansion (f.comp (lower K A k).toRingHom) (θ.meas T) (fun i => of A (cl K T (Q i).τ) - 1)
      (fun i => 1 - algebraMap A _ (α i) * of A (cl K T (Q i).φ))
      fun J => (∏ i, f (aeval (of A (cl K S (Q i).φ)) (H' i))) *
        (f (θ.eul S (T \ (S ∪ ⋃ i, (Q i).w.prime K))) * D J) := by
  have := h T k hT hQ
  rw [show (fun i => θ.euler T (Q i).w (Q i).φ) = fun i => (1 - algebraMap A _ (α i) * of A (cl K T (Q i).φ)) *
      aeval (of A (cl K T (Q i).φ)) (H' i) by simp [euler, hH],
    show (fun i => of A (cl K T (Q i).τ) - 1) = fun i => (of A (cl K T (Q i).τ) - 1) * 1 by simp] at this
  convert this.factor using 2 with J
  rw [← Finset.prod_mul_prod_compl J]
  simp only [fun i => (of_factor (hH i) (hf i)).2, Expansion.mono, Finset.prod_const_one, one_mul, map_prod,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algHom_apply, lower_of]
  ring

theorem IsKurihara.lead (h : θ.IsKurihara S Q f D) (t : θ.Through S Q f) {k : S ⊆ T} (hT : IsLevel K T)
    (hQ : ∀ i, (Q i).w ∈ T) {F x y} (hF : IsArc Q f k F x y) : Lead (Fintype.card ι) (F (θ.meas T))
      ((∏ i, f (θ.cofactor S (Q i))) * f (θ.eul S (T \ (S ∪ ⋃ i, (Q i).w.prime K))) * form D x y) := by
  rw [mul_assoc, mul_form]
  exact (isKurihara_iff.1 h T k hT hQ).lead t hF

variable [PComplete p A]

theorem Through.unique (t : θ.Through S Q f) (h : θ.IsKurihara S Q f D) (h' : θ.IsKurihara S Q f D') : D = D' := by
  obtain ⟨T, hT, k, hQ, u, free⟩ := t.exists_free
  exact funext fun J => u.mul_left_cancel
    (congrFun ((isKurihara_iff.1 h T k hT hQ).unique (isKurihara_iff.1 h' T k hT hQ) t hT free) J)

theorem Through.exists_isKurihara (t : θ.Through S Q f) : ∃ D, θ.IsKurihara S Q f D := by
  have ex : ∀ T (k : S ⊆ T), IsLevel K T → (∀ i, (Q i).w ∈ T) → IsFree K T Q →
      ∃ D, θ.Expands Q f k (θ.meas T) D := fun T k hT hQ free => by
    obtain ⟨c, hc⟩ := t.normRel.exists_form hT k t.deep t.notMem t.inj hQ free
    choose D hD using fun J : Finset ι =>
      (IsUnit.prod_iff.2 fun i (_ : i ∈ J) => t.simple i).dvd (a := f (lower K A k (c J)))
    exact ⟨D, by simp only [Expands, ← hD]; exact .of_eq _ hc⟩
  have h0 := t.normRel.level.union (isPrimeSet_iUnion (K := K.toSubgroup) fun i => (Q i).w)
  obtain ⟨T₁, h1, k1, u, free⟩ := t.toKuriharaRichHypotheses.exists_free h0 Set.subset_union_left
  have free := free Q t.deep mem_add t.inj
  have s1 : S ⊆ T₁ := Set.subset_union_left.trans k1
  obtain ⟨D₁, e1⟩ := ex T₁ s1 h1 (fun i => k1 (mem_add i)) free
  choose D hD using fun J => (θ.isUnit_eul f fun w hw => (u w hw).2).dvd (a := D₁ J)
  refine ⟨D, isKurihara_iff.2 fun T k hT hQ => ?_⟩
  have k0 : S ∪ ⋃ i, (Q i).w.prime K ⊆ T :=
    Set.union_subset k (Set.iUnion_subset fun i => prime_subset hT.stable (hQ i))
  have hU := hT.union h1.toIsPrimeSet
  obtain ⟨D₂, e2⟩ := ex (T ∪ T₁) (k.trans Set.subset_union_left) hU (fun i => .inl (hQ i))
    (free.mono Set.subset_union_right)
  have a := Expands.push (h := s1) (k := Set.subset_union_right) e2
  have b := Expands.push (h := k) (k := Set.subset_union_left) e2
  rw [(t.normRel.mono h1 s1).lower_meas hU] at a
  rw [(t.normRel.mono hT k).lower_meas hU, a.unique (e1.mul_left _) t h1 free] at b
  refine Expands.of_mul_left (a := θ.eul T ((T ∪ T₁) \ T)) ?_ ?_
  · rw [θ.lower_eul _ (hU.toIsPrimeSet.diff hT.stable)]
    exact θ.isUnit_eul f fun w hw => (u w ⟨hw.1.resolve_left hw.2, fun x => hw.2 (k0 x)⟩).2
  · refine (congrArg _ (funext fun J => ?_)).mp b
    rw [hD, θ.lower_eul _ (hU.toIsPrimeSet.diff hT.stable), θ.lower_eul _ (hU.toIsPrimeSet.diff h1.stable),
      ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← θ.eul_tower h0 hT hU k0 Set.subset_union_left,
      ← θ.eul_tower h0 h1 hU k1 Set.subset_union_right]

theorem Through.isKurihara (t : θ.Through S Q f) : θ.IsKurihara S Q f (θ.kurihara S Q f) := by
  rw [kurihara, dif_pos t.exists_isKurihara]; exact t.exists_isKurihara.choose_spec

theorem Through.eq (t : θ.Through S Q f) (h : θ.IsKurihara S Q f D) : θ.kurihara S Q f = D :=
  t.unique t.isKurihara h

theorem Through.kurihara_map (t : θ.Through S Q f) (g : B →+* B') (J) :
    θ.kurihara S Q (g.comp f) J = g (θ.kurihara S Q f J) := congrFun ((t.map g).eq (t.isKurihara.map g)) J

theorem Through.kurihara_level (t : θ.Through S Q f) (hS' : IsLevel K S') (k : S ⊆ S') (hQ : ∀ i, (Q i).w ∉ S') (J) :
    θ.kurihara S' Q (f.comp (lower K A k).toRingHom) J = f (θ.eul S (S' \ S)) * θ.kurihara S Q f J :=
  congrFun ((t.level hS' k hQ).eq (t.isKurihara.level t.normRel.level hS' k hQ)) J

theorem Through.kurihara_mapCoeff [PComplete p A'] {j : A →+* A'} {f : Iwasawa A' (Cl K.toSubgroup S) →+* B}
    (t : θ.Through S Q (f.comp (Iwasawa.mapCoeff _ j))) :
    (θ.map j).kurihara S Q f = θ.kurihara S Q (f.comp (Iwasawa.mapCoeff _ j)) :=
  t.mapCoeff.eq (t.isKurihara.mapCoeff t.normRel.level)

end ArtinSoluble.System
