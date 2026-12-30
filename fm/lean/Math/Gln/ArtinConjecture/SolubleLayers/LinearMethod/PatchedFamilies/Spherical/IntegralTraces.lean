import Mathlib
namespace ArtinSoluble.SphericalTraceIntegrality
open Polynomial Matrix
variable {A L : Type} [CommRing A] [Field L]

variable (L) in
theorem sum_roots {Q : A[X]} (m : Q.Monic) (k : ℕ) : ∃ P : A[X], P.Monic ∧
    ∀ (y : A →+* L) (s : Multiset L), s.card = k → (∀ r ∈ s, Q.eval₂ y r = 0) → P.eval₂ y s.sum = 0 := by
  induction k with
  | zero => exact ⟨X, monic_X, by simp⟩
  | succ k ih =>
    obtain ⟨P, mP, h⟩ := ih
    let I := {i : (A →+* L) × L × L // Q.eval₂ i.1 i.2.1 = 0 ∧ P.eval₂ i.1 i.2.2 = 0}
    let f : A →+* I → L := RingHom.pi (·.1.1)
    have e (P : A[X]) (r : I → L) (i) : P.eval₂ f r i = P.eval₂ i.1.1 (r i) := hom_eval₂ P f (Pi.evalRingHom _ i) r
    obtain ⟨S, mS, z⟩ := RingHom.IsIntegralElem.add f (x := (·.1.2.1)) (y := (·.1.2.2)) ⟨Q, m, funext fun i => (e ..).trans i.2.1⟩
      ⟨P, mP, funext fun i => (e ..).trans i.2.2⟩
    refine ⟨S, mS, fun y s c r => ?_⟩
    induction s using Multiset.induction with
    | empty => simp at c
    | cons a s =>
      rw [Multiset.forall_mem_cons] at r
      have := congrFun z ⟨(y, a, s.sum), r.1, h y s (by simpa using c) r.2⟩
      rwa [e, Pi.add_apply, ← Multiset.sum_cons] at this

theorem root_sub {n d} {T : Matrix (Fin n) (Fin n) L} {M : Matrix (Fin d) (Fin d) L} {W : Submodule L (Fin n → L)} (st : ∀ v ∈ W, T *ᵥ v ∈ W)
    {x : Fin d → Fin n → L} (ind : ∀ a : Fin d → L, ∑ i, a i • x i ∈ W → a = 0) (h : ∀ j, T *ᵥ x j - ∑ i, M i j • x i ∈ W) {r}
    (z : M.charpoly.eval r = 0) : T.charpoly.eval r = 0 := by
  have e {n} (T : Matrix (Fin n) (Fin n) L) (v) : (scalar _ r - T) *ᵥ v = r • v - T *ᵥ v := by ext; simp [sub_mulVec]
  simp only [eval_charpoly, ← exists_mulVec_eq_zero_iff, e] at z ⊢
  obtain ⟨a, ne, z⟩ := z
  contrapose! ne
  let f : Module.End L (Fin n → L) := r • 1 - T.mulVecLin
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v => not_imp_not.1 (ne v)
  have eq : W.map f = W := Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun v m => W.sub_mem (W.smul_mem r m) (st v m))
    (W.equivMapOfInjective f inj).finrank_eq.symm
  refine ind a ((W.comap_map_eq_of_injective inj).le (eq.ge ?_))
  convert W.neg_mem (W.sum_mem (t := .univ) fun j _ => W.smul_mem (a j) (h j)) using 1
  have z (i) : a i * r = ∑ j, a j * M i j := by simpa [mulVec, dotProduct, mul_comm] using congrFun (sub_eq_zero.1 z) i
  simp only [map_sum, _root_.map_smul]
  simp only [show ∀ v, f v = r • v - T *ᵥ v from fun _ => rfl, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, z,
    Finset.sum_smul, neg_sub]
  rw [Finset.sum_comm]

theorem dvd_of_dense [IsDomain A] [IsIntegrallyClosed A] {ι : Type} {x : ι → A →+* L} (dense : ∀ a, (∀ j, x j a = 0) → a = 0) {u v : A} (v0 : v ≠ 0)
    {Q : A[X]} (m : Q.Monic) (h : ∀ j, ∃ r, x j u = x j v * r ∧ Q.eval₂ (x j) r = 0) : v ∣ u := by
  have z := dense ((Q.scaleRoots v).eval u) fun j => by
    obtain ⟨r, e, z⟩ := h j
    rw [← eval₂_at_apply, e, scaleRoots_eval₂_eq_zero _ z]
  let i := algebraMap A (FractionRing A)
  have inj : Function.Injective i := IsFractionRing.injective _ _
  have v0 := (map_ne_zero_iff i inj).2 v0
  have := scaleRoots_eval₂_mul (p := Q) i (i u / i v) v
  rw [mul_div_cancel₀ _ v0, eval₂_at_apply, z, map_zero] at this
  obtain ⟨a, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := i u / i v)).1 ⟨Q, m, (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ v0)⟩
  exact ⟨a, inj (by rw [map_mul, show i a = _ from e, mul_div_cancel₀ _ v0])⟩

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {K U : Subgroup G} {t g k : G}
open MulAction

variable (K t) in
def dc : Set G := {g | (g : G ⧸ K) ∈ orbit K (t : G ⧸ K)}
theorem mul_right_mem_doubleCoset_iff (m : k ∈ K) : g * k ∈ dc K t ↔ g ∈ dc K t := by simp [dc, QuotientGroup.mk_mul_of_mem _ m]
theorem mul_left_mem_doubleCoset_iff (m : k ∈ K) : k * g ∈ dc K t ↔ g ∈ dc K t := by
  change (⟨k, m⟩ : K) • (g : G ⧸ K) ∈ orbit K (t : G ⧸ K) ↔ (g : G ⧸ K) ∈ orbit K (t : G ⧸ K)
  simp only [← orbit_eq_iff, orbit_smul]

variable (K t) in
def Eig (π : Representation ℂ G V) (l : ℂ) : Prop := ∀ y, (∀ k ∈ K, π k y = y) → ∑ᶠ h ∈ orbit K (t : G ⧸ K), π h.out y = l • y

theorem out_apply {π : Representation ℂ G V} {y} (h : ∀ k ∈ K, π k y = y) (g : G) : π (g : G ⧸ K).out y = π g y := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K g
  simp [e, h]

theorem eig_central (c : ∀ g, Commute g t) {π : Representation ℂ G V} {l} : Eig K t π l ↔ ∀ y, (∀ k ∈ K, π k y = y) → π t y = l • y := by
  have : orbit K (t : G ⧸ K) = {(t : G ⧸ K)} := Set.range_eq_singleton fun k => (congrArg _ (c k)).trans (QuotientGroup.mk_mul_of_mem t k.2)
  exact forall₂_congr fun y h => by rw [this, finsum_mem_singleton, out_apply h]

theorem exists_reps (le : U ≤ K) [Finite (K ⧸ U.subgroupOf K)] (fin : (orbit K (t : G ⧸ K)).Finite) : ∃ R : Finset G, (∀ x ∈ R, x ∈ dc K t) ∧
    (∀ y ∈ dc K t, ∃! x, x ∈ R ∧ x⁻¹ * y ∈ U) ∧ ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {l}, Eig K t π l →
      ∀ y, (∀ u ∈ U, π u y = y) → (∀ k ∈ K, π k (∑ x ∈ R, π x y) = ∑ x ∈ R, π x y) ∧
        ((∀ k ∈ K, π k y = y) → ∑ x ∈ R, π x y = (l * U.relIndex K) • y) := by
  classical
  have := Fintype.ofFinite (K ⧸ U.subgroupOf K)
  let f (a : (G ⧸ K) × K ⧸ U.subgroupOf K) : G := a.1.out * a.2.out.1
  have mk (a) : (f a : G ⧸ K) = a.1 := (QuotientGroup.mk_mul_of_mem _ a.2.out.2).trans a.1.out_eq
  have inj (a b) (m : (f a)⁻¹ * f b ∈ U) : a = b := by
    have e := QuotientGroup.eq.2 (le m)
    rw [mk, mk] at e
    exact Prod.ext e (a.2.out_eq.symm.trans (.trans (QuotientGroup.eq.2 (by simpa [f, e, mul_assoc, Subgroup.mem_subgroupOf] using m)) b.2.out_eq))
  refine ⟨(fin.toFinset ×ˢ Finset.univ).image f, Finset.forall_mem_image.2 fun a m => by simpa [dc, mk] using m, fun y m => ?_, fun {V} _ _ π l h y hy => ?_⟩
  · let k : K := ⟨_, QuotientGroup.eq.1 (y : G ⧸ K).out_eq⟩
    have e : (f (y, k))⁻¹ * y ∈ U := by
      rw [_root_.mul_inv_rev, mul_assoc]; exact (QuotientGroup.eq (s := U.subgroupOf K)).1 (k : K ⧸ U.subgroupOf K).out_eq
    refine ⟨_, ⟨Finset.mem_image_of_mem f (by simpa [dc] using m), e⟩, fun x ⟨m, u⟩ => ?_⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 m
    exact congrArg f (inj _ _ (QuotientGroup.eq.1 ((QuotientGroup.eq.2 u).trans (QuotientGroup.eq.2 e).symm)))
  have fix (k) (m : k ∈ K) : π k (∑ a : K ⧸ U.subgroupOf K, π a.out.1 y) = ∑ a : K ⧸ U.subgroupOf K, π a.out.1 y := by
    have o (g : K) : π (g : K ⧸ U.subgroupOf K).out.1 y = π g y := out_apply (π := π.comp K.subtype) (K := U.subgroupOf K) (fun k => hy k) g
    refine (map_sum ..).trans (Fintype.sum_equiv (toPerm (⟨k, m⟩ : K)) _ _ (QuotientGroup.forall_mk.2 fun g => ?_))
    simp [o]
  rw [Finset.sum_image fun a _ b _ e => inj a b (by simp [e]), Finset.sum_product]
  have := h _ fix
  simp only [finsum_mem_eq_finite_toFinset_sum _ fin, map_sum, ← Module.End.mul_apply, ← map_mul] at this
  rw [this]
  exact ⟨fun k m => by rw [_root_.map_smul, fix k m], fun e => by simp [e, mul_smul, Nat.cast_smul_eq_nsmul, Subgroup.relIndex, Subgroup.index]⟩
end ArtinSoluble.SphericalTraceIntegrality
