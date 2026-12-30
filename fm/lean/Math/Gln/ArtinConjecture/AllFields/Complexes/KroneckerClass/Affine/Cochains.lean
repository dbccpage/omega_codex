import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.ConeHomotopy
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open Filter Set
open ArtinSoluble.Z.K (cob cob_cons cob_nil cob_add cob_sub cob_mul cob_map cob_congr Witt)
variable {V V' X X' A : Type} [CommRing A] [TopologicalSpace X] [TopologicalSpace X'] {S : Site V X A} {S' : Site V' X' A}

structure Good (S : Site V X A) : Prop where
  allowed {s t} : S.allowed s → t ⊆ s → S.allowed t
  supp {s t} : S.allowed s → t ⊆ s → t ≠ [] → S.supp t ⊆ S.supp s
  sym : ∀ g ∈ S.sym, IsHomeomorph g.2.1 ∧ g.2.1 ⁻¹' S.dom ⊆ S.dom

theorem Good.prod (h : Good S) (k : Good S') : Good (S.prod S') where
  allowed a b := ⟨h.allowed a.1 (List.map_subset _ b), k.allowed a.2 (List.map_subset _ b)⟩
  supp a b n := Set.prod_mono (h.supp a.1 (List.map_subset _ b) (by simpa)) (k.supp a.2 (List.map_subset _ b) (by simpa))
  sym := by
    rintro _ (⟨g, a, rfl⟩ | ⟨g, a, rfl⟩)
    exacts [⟨(h.sym g a).1.prodMap .id, fun _ b => ⟨(h.sym g a).2 b.1, b.2⟩⟩, ⟨.prodMap .id (k.sym g a).1, fun _ b => ⟨b.1, (k.sym g a).2 b.2⟩⟩]

theorem test_preimage {e : X' → X} (he : IsHomeomorph e) {O O' U} (d : e ⁻¹' O ⊆ O') (h : IsTest O U) : IsTest O' (e ⁻¹' U) :=
  ⟨(he.homeomorph e).isCompact_preimage.2 h.compact, h.isOpen.preimage he.continuous, fun _ a => d (h.sub a)⟩

theorem supp_congr [T2Space X] {c s U U'} (h : S.IsCochain c) (a : S.allowed s) (t : IsTest S.dom U) (t' : IsTest S.dom U')
    (e : ∀ z ∈ S.supp s, z ∈ U ↔ z ∈ U') : c s U = c s U' := by
  have k {U U'} (t : IsTest S.dom U) (t' : IsTest S.dom U') (e : ∀ z ∈ S.supp s, z ∈ U → z ∈ U') : c s U = c s (U ∩ U') := by
    have d : IsTest S.dom (U \ U') := ⟨t.compact.diff t'.isOpen, t.isOpen.sdiff t'.compact.isClosed, fun _ a => t.sub a.1⟩
    have := h.dist s a _ (U ∩ U') d ⟨t.compact.inter t'.compact, t.isOpen.inter t'.isOpen, fun _ a => t.sub a.1⟩ disjoint_sdiff_inter
    simpa [h.supp s _ a d (disjoint_left.2 fun z x y => x.2 (e z y x.1))] using this
  rw [k t t' fun z a => (e z a).1, k t' t fun z a => (e z a).2, inter_comm]

theorem cochain_lim {I : Type} (L : (I → A) →ₗ[A] A) {c : I → _} (h : ∀ i, S.IsCochain (c i)) : S.IsCochain fun s U => L (c · s U) where
  nil := funext fun U => by simp [(h _).nil]
  dist s a U U' t t' d := by simp only [(h _).dist s a U U' t t' d, l_add]
  supp s U a t d := by simp [(h _).supp s U a t d]
  sym g m s U a t := by simp only [← l_mul, (h _).sym g m s U a t]

theorem cochain_comb {c c'} (h : S.IsCochain c) (h' : S.IsCochain c') (a b : A) : S.IsCochain fun s U => a * c s U + b * c' s U :=
  cochain_lim (a • .proj true + b • .proj false) (c := (cond · c c')) (Bool.forall_bool.2 ⟨h', h⟩)

theorem cochain_formula {c} (h : S'.IsCochain c) (Φ : List V → CochainFunctional V' A) {e : X' → X} (he : IsHomeomorph e) (d : e ⁻¹' S.dom ⊆ S'.dom)
    (nil : ∀ x, x [] = 0 → Φ [] x = 0)
    (car : ∀ s, S.allowed s → ∀ x, (∀ r, S'.allowed r → (r ≠ [] → S'.supp r ⊆ e ⁻¹' S.supp s) → x r = 0) → Φ s x = 0)
    (sym : ∀ g ∈ S.sym, ∃ g' ∈ S'.sym, g.2.2 = g'.2.2 ∧ (∀ z, e (g'.2.1 z) = g.2.1 (e z)) ∧ ∀ s x, Φ (List.map g.1 s) x = Φ s fun r => x (r.map g'.1)) :
    S.IsCochain fun s U => Φ s (c · (e ⁻¹' U)) where
  nil := funext fun U => nil _ (congrFun h.nil _)
  dist s a U U' t t' j := by
    rw [← sub_eq_zero, ← l_add, ← l_sub]
    exact car s a _ fun r b _ => sub_eq_zero.2 (h.dist r b _ _ (test_preimage he d t) (test_preimage he d t') (j.preimage e))
  supp s U a t j := car s a _ fun r b k => by
    obtain rfl | n := eq_or_ne r []
    exacts [congrFun h.nil _, h.supp r _ b (test_preimage he d t) ((j.preimage e).mono_right (k n))]
  sym g m s U a t := by
    obtain ⟨g', m', x, y, z⟩ := sym g m
    have : e ⁻¹' (g.2.1 '' U) = g'.2.1 '' (e ⁻¹' U) := he.injective.image_injective (by
      rw [image_comm y, he.surjective.image_preimage, he.surjective.image_preimage])
    rw [← sub_eq_zero, z, ← l_mul, ← l_sub, x, this]
    exact car s a _ fun r b _ => sub_eq_zero.2 (h.sym g' m' r _ b (test_preimage he d t))

def Closed (S : Site V X A) (c : List V → Set X → A) : Prop := ∀ s U, S.allowed s → IsTest S.dom U → cob (c · U) s = 0

def Coh (S : Site V X A) (c c' : List V → Set X → A) : Prop :=
  ∃ (u : ℤˣ) (h : _), S.IsCochain h ∧ ∀ s U, S.allowed s → IsTest S.dom U → c s U = (u : ℤ) * c' s U + cob (h · U) s

structure Mor (S : Site V X A) (S' : Site V' X' A) (f : V → V') (e : X' → X) : Prop where
  homeo : IsHomeomorph e
  dom : e ⁻¹' S.dom ⊆ S'.dom
  allowed {s} : S.allowed s → S'.allowed (s.map f)
  supp {s} : S.allowed s → s ≠ [] → ∀ z ∈ S'.supp (s.map f), e z ∈ S.supp s
  sym : ∀ g ∈ S.sym, ∃ g' ∈ S'.sym, g.2.2 = g'.2.2 ∧ (∀ z, e (g'.2.1 z) = g.2.1 (e z)) ∧ ∀ v, f (g.1 v) = g'.1 (f v)

def pull (f : V → V') (e : X' → X) (c : List V' → Set X' → A) (s : List V) (U : Set X) : A := c (s.map f) (e ⁻¹' U)

namespace Mor
variable {f : V → V'} {e : X' → X} (m : Mor S S' f e) {c c' : List V' → Set X' → A}
include m
theorem cochain (h : S'.IsCochain c) : S.IsCochain (pull f e c) :=
  cochain_formula h (fun s => ev (s.map f)) m.homeo m.dom (fun _ a => a) (fun s a x k => k _ (m.allowed a) fun n => m.supp a (by simpa using n))
    fun g a => (m.sym g a).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, by simp [Function.comp_def, d]⟩
theorem closed (h : Closed S' c) : Closed S (pull f e c) := fun s _ a t =>
  (cob_map f _ s).symm.trans (h _ _ (m.allowed a) (test_preimage m.homeo m.dom t))
theorem coh : Coh S' c c' → Coh S (pull f e c) (pull f e c') := fun ⟨u, h, k, j⟩ =>
  ⟨u, _, m.cochain k, fun s _ a t => by simpa only [cob_map, pull] using j _ _ (m.allowed a) (test_preimage m.homeo m.dom t)⟩
end Mor

theorem exists_normal (g : Good S) {n c} (h : S.IsCocycle n c) :
    ∃ c', S.IsCocycle n c' ∧ (∀ U, Normal (c' · U)) ∧ S.IsExact fun s U => c s U - c' s U := by
  have car (s) (x : List V → A) (k : ∀ r ⊆ s, x r = 0) : htp id nrm s x = 0 :=
    cone_homotopy_eq_zero_of_forall_mem id nrm (· ∈ s) (· ∈ s) (fun _ a => a) (fun t x a b => nrm_eq_zero_of_subset _ _ fun r c _ => b r fun v d => a v (c d)) s x (fun _ a => a) k
  refine ⟨fun s U => nrm s (c · U), ⟨cochain_formula h.1 nrm .id le_rfl (fun _ a => a)
    (fun s a x k => nrm_eq_zero_of_subset _ _ fun r b _ => k r (g.allowed a b) (g.supp a b)) fun g m => ⟨g, m, rfl, fun _ => rfl, nrm_map _⟩,
    fun s e => funext fun U => nrm_eq_zero_of_subset _ _ fun r _ l => congrFun (h.deg r (l ▸ e)) U,
    fun s U a t => (nrm_cob _ _).symm.trans (nrm_eq_zero_of_subset _ _ fun r b _ => h.closed r U (g.allowed a b) t)⟩, fun _ => normal_nrm _,
    fun s U => htp id nrm s (c · U), cochain_formula h.1 _ .id le_rfl (by simp) (fun s a x k => car _ _ fun r b => k r (g.allowed a b) (g.supp a b))
      fun g m => ⟨g, m, rfl, fun _ => rfl, coneHomotopy_map _ _ _ _ (fun _ => rfl) (nrm_map _)⟩, fun s U a t => ?_⟩
  simpa [cone_homotopy_cob id nrm (fun _ => rfl) nrm_cob, sub_eq_zero] using car s (cob (c · U)) fun r b => h.closed r U (g.allowed a b) t

theorem coh_drift {p : ℕ} [Fact p.Prime] {S : Site V X (Witt p)} {S' : Site V' X (Witt p)} {c} (h : S'.IsCochain c) (cl : Closed S' c) (d : S.dom ⊆ S'.dom)
    (f f' : V → V') (step : ∀ M ≠ 0, ∃ G : V × Multiset V → V', (∀ v, G (v, 0) = f v) ∧ (∀ v, G (v, .replicate M v) = f' v) ∧
      (∀ U a r, c ((List.map (ad a) r).map G) U = c (r.map G) U) ∧
      (∀ s, S.allowed s → ∀ r : List (V × Multiset V), (∀ v ∈ r, v.1 ∈ s ∧ v.2.card = M ∧ ∀ w ∈ v.2, w ∈ s) →
        S'.allowed (r.map G) ∧ (r ≠ [] → S'.supp (r.map G) ⊆ S.supp s)) ∧
      ∀ g ∈ S.sym, ∃ g' ∈ S'.sym, g.2 = g'.2 ∧ ∀ v, v.2.card = M → G (both g.1 v) = g'.1 (G v)) :
    Coh S (pull f' id c) (pull f id c) := by
  have (k : ℕ) : ∃ b, S.IsCochain b ∧ ∀ s U, S.allowed s → IsTest S.dom U → s.length ≤ k →
      (p : Witt p) ^ k ∣ c (s.map f') U - c (s.map f) U - cob (b · U) s := by
    obtain ⟨M, hM⟩ : ∃ M, (p ^ k) ^ k = M := ⟨_, rfl⟩
    obtain ⟨G, g0, g1, inv, al, sym⟩ := step M (hM ▸ NeZero.ne _)
    have car (s : List V) (x : _ → Witt p) := cone_homotopy_eq_zero_of_forall_mem (fun v => (v, .replicate M v)) (drift M) (· ∈ s) _
      (fun v a => by simp +contextual [Multiset.mem_replicate, a]) (fun t x => drift_eq_zero_of_forall_mem x (· ∈ s) M t) s x (fun _ a => a)
    refine ⟨_, cochain_formula h (fun s => bind (htp (fun v => (v, Multiset.replicate M v)) (drift M) s) fun r => ev (r.map G)) .id d (by simp)
      (fun s a x z => car s _ fun r b => z _ (al s a r b).1 fun n => (al s a r b).2 (by simpa using n)) fun g m => ?_, fun s U a t l => ?_⟩
    · obtain ⟨g', m', e, z⟩ := sym g m
      refine ⟨g', m', by rw [e], by simp [e], fun s x => ?_⟩
      simp only [bind_apply, ev_apply]
      rw [coneHomotopy_map _ _ g.1 (both g.1) (by simp [both]) fun s x => drift_map x _ _ s, ← sub_eq_zero, ← l_sub]
      exact car s _ fun r b => sub_eq_zero.2 (congrArg x (by simp only [List.map_map]; exact List.map_congr_left fun v a => z v (b v a).2.1))
    · have e := car s (cob fun r => c (r.map G) U) fun r b => (cob_map G _ r).symm.trans (cl _ U (al s a r b).1 (test_preimage .id d t))
      rw [cone_homotopy_cob _ _ (by simp) fun s x => drift_cob x _ s] at e
      have := drift_period (fun r => c (r.map G) U) (p ^ k) k (Ideal.Quotient.mk (.span {(p : Witt p) ^ k})).toAddMonoidHom
        (fun x => by rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), Nat.cast_pow, Ideal.Quotient.mk_singleton_self, zero_mul]) (inv U) s l 0
      refine (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 this)).trans (dvd_of_eq ?_)
      simp only [zero_add, hM, drift.eq_1, ev_apply, bind_apply, List.map_map, Function.comp_def, g0, g1, preimage_id] at e ⊢
      linear_combination -e
  choose b hb e using this
  obtain ⟨L, hL⟩ := ArtinSoluble.Z.K.Witt.exists_lim (p := p) (atTop (α := ℕ))
  refine ⟨1, _, cochain_lim L hb, fun s U a t => ?_⟩
  have z (x : ℕ → Witt p) (hx : ∀ k, s.length ≤ k → (p : Witt p) ^ k ∣ x k) : L x = 0 := by
    by_contra n
    obtain ⟨m, hm⟩ := FiniteMultiplicity.of_not_isUnit (ArtinSoluble.Z.K.Witt.irreducible (p := p)).1 n
    have (k) (l : s.length + (m + 1) ≤ k) : (p : Witt p) ^ (m + 1) ∣ x k := (pow_dvd_pow _ (by omega)).trans (hx k (by omega))
    choose! y hy using this
    refine hm ⟨L y, ?_⟩
    rw [← sub_eq_zero, ← l_mul, ← l_sub]
    exact hL _ _ (eventually_atTop.2 ⟨_, fun k l => sub_eq_zero.2 (hy k l)⟩)
  have := z _ (e · s U a t)
  rw [l_sub, l_cob, hL _ _ (.of_forall fun _ => rfl)] at this
  simp only [pull, preimage_id, Units.val_one, Int.cast_one]
  linear_combination this

end ArtinAllFields.Kron.AffineCocycles
