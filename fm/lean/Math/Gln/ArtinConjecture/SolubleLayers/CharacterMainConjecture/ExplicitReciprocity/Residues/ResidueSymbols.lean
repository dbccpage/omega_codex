import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Wiebe
namespace ArtinSoluble.C.Rec.Sh
open Matrix
variable {R Q V ι : Type} [CommRing R] [CommRing Q] [AddCommGroup V]

abbrev sp (f : ι → R) : Ideal R := Ideal.span (Set.range f)
lemma spanRange_le_of_mem {f : ι → R} {J : Ideal R} (h : ∀ i, f i ∈ J) : sp f ≤ J := Ideal.span_le.2 (Set.range_subset_iff.2 h)
lemma mem_spanRange (f : ι → R) (i) : f i ∈ sp f := Ideal.subset_span ⟨i, rfl⟩
lemma map_eq_zero_of_mem_sp {f : ι → R} (φ : R →+* Q) (h : ∀ i, φ (f i) = 0) {x} (hx : x ∈ sp f) : φ x = 0 := spanRange_le_of_mem (J := RingHom.ker φ) h hx

def sat (N : Submonoid R) (J : Ideal R) : Ideal R where
  carrier := {x | ∃ t ∈ N, t * x ∈ J}
  zero_mem' := ⟨1, N.one_mem, by simp⟩
  add_mem' := fun ⟨t, a, b⟩ ⟨s, c, d⟩ => ⟨t * s, mul_mem a c, by convert J.add_mem (J.mul_mem_left s b) (J.mul_mem_left t d) using 1; ring⟩
  smul_mem' := fun c _ ⟨t, a, b⟩ => ⟨t, a, by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left c b⟩
lemma le_sat {N : Submonoid R} {J : Ideal R} : J ≤ sat N J := fun _ h => ⟨1, N.one_mem, by simpa⟩

lemma mem_sat {N : Submonoid R} {f : ι → R} {x : R}
    (h : ∀ (Q : Type) [CommRing Q] [IsLocalRing Q] (φ : R →+* Q), (∀ t ∈ N, IsUnit (φ t)) → (∀ i, φ (f i) = 0) → φ x = 0) : x ∈ sat N (sp f) := by
  have k (Q : Type) [CommRing Q] (φ : R →+* Q) (a : ∀ t ∈ N, IsUnit (φ t)) (b : ∀ i, φ (f i) = 0) : φ x = 0 :=
    eq_zero_of_localization _ fun P _ => h (Localization.AtPrime P) ((algebraMap Q _).comp φ) (fun t h => (a t h).map (algebraMap Q _)) (by simp [b])
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff N (Localization N) (sp f) x).1 (Ideal.Quotient.eq_zero_iff_mem.1
    (k _ ((Ideal.Quotient.mk ((sp f).map (algebraMap R (Localization N)))).comp (algebraMap R (Localization N)))
      (fun t h => (IsLocalization.map_units (Localization N) (⟨t, h⟩ : N)).map (Ideal.Quotient.mk _))
      fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (mem_spanRange f i))))

lemma sat_kill {N : Submonoid R} {f : ι → R} {x : R} (h : x ∈ sat N (sp f)) (φ : R →+* Q) (a : ∀ t ∈ N, IsUnit (φ t)) (c : Q)
    (b : ∀ i, c * φ (f i) = 0) : c * φ x = 0 := by
  obtain ⟨t, ht, h⟩ := h
  rw [← (a t ht).mul_right_eq_zero, mul_left_comm, ← map_mul]
  exact spanRange_le_of_mem (J := Ideal.comap φ (LinearMap.ker (LinearMap.mulLeft Q c))) b h

lemma idem_local [IsLocalRing Q] {f : ι → R} (φ : R →+* Q) (h : ∀ i, φ (f i) = 0) {e} (he : e * (e - 1) ∈ sp f) : φ e = 0 ∨ φ e = 1 := by
  have k : φ e * (φ e - 1) = 0 := by simpa using map_eq_zero_of_mem_sp φ h he
  exact (IsLocalRing.isUnit_or_isUnit_one_sub_self (φ e)).symm.imp (fun u => u.mul_left_cancel (by linear_combination -k))
    fun u => u.mul_left_cancel (by linear_combination k)

variable [Fintype ι] [DecidableEq ι]
variable (R V ι) in
structure Pol where
  d : R → R → V
  S : ι → Submonoid R
  N : Submonoid R
  ne : ∀ i, ∀ s ∈ S i, s ≠ 0
  neN : ∀ s ∈ N, s ≠ 0
  add : ∀ F ≠ 0, ∀ a b, d F (a + b) = d F a + d F b
  cancel : ∀ F ≠ 0, ∀ c ≠ 0, ∀ g, d (c * F) (c * g) = d F g
  miss : ∀ i, ∃ M : Submonoid R, N ≤ M ∧ (∀ l ≠ i, S l ≤ M) ∧ ∀ F ∈ M, ∀ g, d F g = 0

namespace Pol
variable [IsDomain R] (P : Pol R V ι) {s f : ι → R} {g : R} {α β : V}
lemma prod_ne (h : ∀ i, s i ∈ P.S i) (J : Finset ι) : ∏ i ∈ J, s i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => P.ne i _ (h i)
def hom (h : ∀ i, s i ∈ P.S i) : R →+ V := .mk' (P.d (∏ i, s i)) (P.add _ (P.prod_ne h _))
lemma kill (h : ∀ i, s i ∈ P.S i) (hg : g ∈ sat P.N (sp s)) : P.d (∏ i, s i) g = 0 := by
  obtain ⟨t, ht, hg⟩ := hg
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 hg
  have n (J) := mul_ne_zero (P.neN t ht) (P.prod_ne h J)
  rw [← P.cancel _ (P.prod_ne h _) t (P.neN t ht), ← e]
  refine (map_sum (AddMonoidHom.mk' _ (P.add _ (n _))) _ _).trans (Finset.sum_eq_zero fun i m => ?_)
  obtain ⟨M, a, b, z⟩ := P.miss i
  rw [AddMonoidHom.mk'_apply, ← Finset.mul_prod_erase _ _ m, mul_left_comm, mul_comm (c i), P.cancel _ (n _) _ (P.ne i _ (h i))]
  exact z _ (mul_mem (a ht) (prod_mem fun l k => b l (Finset.ne_of_mem_erase k) (h l))) _

def Res (f : ι → R) (g : R) (α : V) : Prop := ∃ (h : R) (s : ι → R) (A : Matrix ι ι R),
  (∀ i, s i ∈ P.S i) ∧ g * (h - 1) ∈ sat P.N (sp f) ∧ A *ᵥ f = h • s ∧ P.d (∏ i, s i) (g * A.det) = α

variable {P}
lemma Res.unique (a : P.Res f g α) (b : P.Res f g β) : α = β := by
  obtain ⟨h, s, A, hs, ⟨t, ht, hg⟩, hA, rfl⟩ := a
  obtain ⟨h', s', A', hs', ⟨t', ht', hg'⟩, hA', rfl⟩ := b
  have w := Div.mem_ann.1 (Div.res_unique (Q := fun i => s i * s' i) (f := f) (A := diagonal s' * A) (A' := diagonal s * A') (g := t * t' * g) (h := h) (h' := h')
    (by rw [← mulVec_mulVec, hA]; ext; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring)
    (by rw [← mulVec_mulVec, hA']; ext; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring)
    (by convert Ideal.mul_mem_left _ t' hg using 1; ring) (by convert Ideal.mul_mem_left _ t hg' using 1; ring))
  have m (i) := mul_mem (hs i) (hs' i)
  have k := P.kill (g := (∏ i, s i * s' i) * ((∏ i, s' i) * (g * A.det) - (∏ i, s i) * (g * A'.det))) (fun i => pow_mem (m i) 2)
    ⟨_, mul_mem ht ht', by convert w using 1; simp only [det_mul, det_diagonal]; ring⟩
  rw [Finset.prod_pow, sq, P.cancel _ (P.prod_ne m _) _ (P.prod_ne m _)] at k
  rw [← P.cancel _ (P.prod_ne hs _) _ (P.prod_ne hs' .univ), ← P.cancel _ (P.prod_ne hs' _) _ (P.prod_ne hs .univ), mul_comm, ← Finset.prod_mul_distrib]
  exact sub_eq_zero.1 ((map_sub (P.hom m) _ _).symm.trans k)

lemma Res.perm (σ : Equiv.Perm ι) (a : P.Res (f ∘ σ) g α) : P.Res f g ((Equiv.Perm.sign σ : ℤ) • α) := by
  obtain ⟨h, s, A, hs, hg, hA, rfl⟩ := a
  refine ⟨h, s, A.submatrix id σ.symm, hs, by simpa [sp] using hg, by rw [submatrix_mulVec_equiv]; exact hA, ?_⟩
  rw [det_permute', Equiv.Perm.sign_symm, mul_left_comm, ← zsmul_eq_mul]; exact map_zsmul (P.hom hs) _ _

open Function in
theorem split {u w n k ε : ι → R} {h : R} {A : Matrix ι ι R} {α : ι → V} (hs : ∀ i, s i ∈ P.S i) (hA : A *ᵥ (u * w) = h • s) (hg : g * (h - 1) ∈ sp (u * w))
    (res : ∀ i, P.Res (update w i (u i)) (n i) (α i))
    (piece : ∀ i (Q : Type) [CommRing Q] [IsLocalRing Q] (φ : R →+* Q), (∀ t ∈ P.N, IsUnit (φ t)) → φ (u i) = 0 → (∀ l ≠ i, φ (w l) = 0) →
      φ (n i - k i * g) = 0 ∧ φ ((∏ l, update u i (w i) l) * n i - ε i * g) = 0)
    (cover : ∀ (Q : Type) [CommRing Q] [IsLocalRing Q] (φ : R →+* Q), (∀ t ∈ P.N, IsUnit (φ t)) → (∀ i, φ (u i * w i) = 0) →
      φ g = 0 ∨ ∃ i, φ (ε i) = 1 ∧ φ (u i) = 0 ∧ ∀ l ≠ i, φ (w l) = 0) : P.d (∏ i, s i) (g * A.det) = ∑ i, α i := by
  have uw (i l) : update u i (w i) l * update w i (u i) l = (u * w) l := by by_cases e : l = i <;> simp [e, mul_comm]
  have p' (i) (Q : Type) [CommRing Q] [IsLocalRing Q] (φ : R →+* Q) (a) (b : ∀ l, φ (update w i (u i) l) = 0) :=
    piece i Q φ a (by simpa using b i) fun l e => by simpa [e] using b l
  have p1 (i) := mem_sat fun Q _ _ φ a b => (p' i Q φ a b).1
  obtain ⟨t, ht, δ⟩ : g - ∑ i, (∏ l, update u i (w i) l) * n i ∈ sat P.N (sp (u * w)) := mem_sat fun Q _ _ φ a b => by
    rw [map_sub, map_sum]
    rcases cover Q φ a b with z | ⟨i, e, z, z'⟩
    · rw [z, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
      simpa [z] using sat_kill (p1 i) φ a (φ (∏ l, update u i (w i) l)) fun l => by
        rw [← map_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_assoc, uw, map_mul, b, mul_zero]
    · rw [Fintype.sum_eq_single i fun l k => by simp [Finset.prod_update_of_mem, z' l k]]
      rw [sub_eq_zero.1 ((map_sub ..).symm.trans (piece i Q φ a z z').2), map_mul, e, one_mul, sub_self]
  have z : P.hom hs ((g - ∑ i, (∏ l, update u i (w i) l) * n i) * A.det) = 0 := P.kill hs ⟨t, ht, by
    rw [← mul_assoc, mul_comm]; exact Div.det_mul_mem A _ (fun i => hA ▸ Ideal.mul_mem_left _ h (mem_spanRange s i)) δ⟩
  rw [sub_mul, map_sub, sub_eq_zero, Finset.sum_mul, map_sum] at z
  refine z.trans (Finset.sum_congr rfl fun i _ => Res.unique ⟨h, s, A * diagonal (update u i (w i)), hs, ?_, ?_, congrArg (P.d _) ?_⟩ (res i))
  · convert Ideal.add_mem _ (Ideal.mul_mem_left _ (h - 1) (p1 i)) (Ideal.mul_mem_left _ (k i)
      (le_sat (spanRange_le_of_mem (fun l => uw i l ▸ Ideal.mul_mem_left _ _ (mem_spanRange _ l)) hg))) using 1; ring
  · rw [← hA, ← mulVec_mulVec]; congr 1; ext l; rw [mulVec_diagonal, uw]
  · rw [det_mul, det_diagonal]; ring
end Pol
end ArtinSoluble.C.Rec.Sh
