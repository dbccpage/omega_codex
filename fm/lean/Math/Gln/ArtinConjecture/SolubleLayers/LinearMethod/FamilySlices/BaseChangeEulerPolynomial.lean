import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.RamifiedEulerPolynomial
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
namespace ArtinSoluble.L.Cut
open Filter Topology Polynomial Ultra Fam
open Z (ofRoots RootsPow)

theorem exists_rootsPow {A : Type} [CommRing A] [Nontrivial A] {f : ℕ} (f0 : f ≠ 0) {P : A[X]} (h : P.coeff 0 = 1) : ∃ Q, RootsPow f P Q := by
  have t : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (.inr (by simp [h]))
  have m : P.reverse.Monic := by rw [Monic, reverse_leadingCoeff, trailingCoeff, t, h]
  obtain ⟨n, M, rfl⟩ : ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) A), M.charpolyRev = P := by
    let b := AdjoinRoot.powerBasis' m
    refine ⟨_, Algebra.leftMulMatrix b.basis b.gen, ?_⟩
    rw [← Matrix.reverse_charpoly, charpoly_leftMulMatrix, eq_of_monic_of_dvd_of_natDegree_le m (minpoly.monic b.isIntegral_gen)
      (AdjoinRoot.mk_eq_zero.1 ((AdjoinRoot.aeval_eq _).symm.trans (minpoly.aeval A b.gen))) b.natDegree_minpoly.le, reverse, reverse_natDegree, t]
    exact reflect_reflect
  refine ⟨(M ^ f).charpolyRev, fun k _ j a e => ?_⟩
  obtain ⟨K, _, _, i, hi⟩ := Z.exists_algClosed k
  have mp (a : Multiset k) : (ofRoots a).map i = ofRoots (a.map i) := by simp [ofRoots, Polynomial.map_multiset_prod]
  have one := Z.charpolyRev_pow (i.comp j) M 1
  rw [pow_one, ← Polynomial.map_map, e, mp] at one
  refine Polynomial.map_injective i hi ?_
  rw [Polynomial.map_map, Z.charpolyRev_pow, mp]
  simpa using (Z.ofRoots_pow_congr one f0).symm

variable {p : ℕ} [hp : Fact p.Prime] {K L : LimitField p} {w : Place p} {τ x : 𝔾 p}

theorem mem_closure (m : w.IsMoving) (h : w.IsTau K τ) (hx : x ∈ w.I ⊓ K) : x ∈ closure (Set.range fun k : ℕ => τ ^ k) :=
  closure_range_zpow_eq_pow τ ▸ h.I_le m (Subgroup.zpowers τ).isClosed_topologicalClosure (subset_closure (Subgroup.mem_zpowers τ)) hx

theorem exists_near (L : LimitField p) (m : w.IsMoving) (h : w.IsTau K τ) (hx : x ∈ w.I ⊓ K) : ∃ k : ℕ, x⁻¹ * τ ^ k ∈ L := by
  obtain ⟨_, a, k, rfl⟩ := mem_closure_iff.1 (mem_closure m h hx) _ (L.isOpen.preimage (continuous_const_mul x⁻¹)) (by simp)
  exact ⟨k, a⟩

theorem isTau_pow (gal : IsGaloisExt K.toSubgroup L) (m : w.IsMoving) (h : w.IsTau K τ) : w.IsTau L (τ ^ L.toSubgroup.relIndex (w.I ⊓ K)) := by
  let N := L.toSubgroup.subgroupOf (w.I ⊓ K)
  have : N.Normal := ⟨fun g hg a => gal.conj_mem a a.2.2 g hg⟩
  have o : orderOf (QuotientGroup.mk (s := N) ⟨τ, h.1⟩) = L.toSubgroup.relIndex (w.I ⊓ K) := orderOf_eq_card_of_forall_mem_powers <|
    QuotientGroup.forall_mk.2 fun x => (exists_near L m h x.2).imp fun k a => by
      beta_reduce; rw [← QuotientGroup.mk_pow, eq_comm, QuotientGroup.eq]; exact a
  have dv (k : ℕ) : τ ^ k ∈ L ↔ L.toSubgroup.relIndex (w.I ⊓ K) ∣ k := by
    rw [← o, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; rfl
  refine ⟨⟨w.I.pow_mem h.1.1 _, (dv _).2 dvd_rfl⟩, fun x hx => Ideal.mem_span_singleton.1 ?_⟩
  refine closure_minimal ?_ ((IsNoetherianRing.isClosed_ideal _).preimage w.continuous_tame)
    (L.isOpen.inter_closure ⟨hx.2, mem_closure m h ⟨hx.1, gal.le hx.2⟩⟩)
  rintro _ ⟨a, k, rfl⟩
  refine Ideal.mem_span_singleton.2 ?_
  simp only [Cheb.tame_pow w (Place.eps_eq_one_of_mem_I m.not_mem_pPlaces h.1.1)]
  exact mul_dvd_mul_right (Nat.cast_dvd_cast ((dv k).1 a)) _

theorem exists_frob_pow (le : L ≤ K) {q : Marked p} (h : q.IsOver K) : ∃ k : ℕ, q.φ ^ (q.w.resDeg L / q.w.resDeg K) * q.τ ^ k ∈ L := by
  obtain ⟨φ, f⟩ := q.w.exists_isFrob L
  exact (exists_near L h.moving h.isTau (h.isFrob.of_le f le)).imp fun k a => by simpa [mul_assoc] using mul_mem (s := L) f.1 a

theorem hasDeg_pow {v : QPlace} {f t r} (h : Z.HasDeg v f r) (ht : t ∈ v.I) (n : ℕ) : Z.HasDeg v (f ^ n * t) (r * n) := by
  obtain ⟨φ, a, b⟩ := h
  refine ⟨φ, a, ?_⟩
  rw [← mul_assoc, pow_mul]
  refine mul_mem ?_ ht
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, mul_assoc] using mul_mem (QPlace.conj_mem_I (inv_mem (pow_mem a.mem_D r)) ih) b

def PolyLim (P : ℕ → ℂ_[p][X]) (Q : (Ultra ℂ_[p])[X]) : Prop := ∀ i, HasLim (fun m => (P m).coeff i) (Q.coeff i)

theorem PolyLim.mul {P P' : ℕ → ℂ_[p][X]} {Q Q'} (h : PolyLim P Q) (k : PolyLim P' Q') : PolyLim (fun m => P m * P' m) (Q * Q') := fun i => by
  simp only [coeff_mul]; exact .sum _ fun _ _ => (h _).mul (k _)

theorem polyLim_prod {σ : Type} (s : Finset σ) {a : σ → ℕ → ℂ_[p]} {z : σ → _} (h : ∀ j ∈ s, HasLim (a j) (z j)) :
    PolyLim (fun m => ∏ j ∈ s, (1 - C (a j m) * X)) (∏ j ∈ s, (1 - C (z j) * X)) := by
  have one : PolyLim (p := p) (fun _ => 1) 1 := fun i => by simp only [coeff_one]; split_ifs; exacts [.one, .zero]
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons j s n ih =>
    simp only [Finset.prod_cons, Finset.forall_mem_cons] at h ⊢
    refine .mul (fun i => ?_) (ih h.2)
    simp only [coeff_sub, coeff_C_mul_X]
    split_ifs; exacts [(one i).sub h.1, (one i).sub .zero]

variable {B : Base p} [IsIso B] {π π₁ : ℕ → Z.Form} {q : Marked p} {v : ℕ → QPlace} {t f : ℕ → GQ} {N : ℕ} {γ : ℕ → Fin N → GQ → ℂ_[p]}

theorem frob_mem {G v f} (h : Z.IsFrob G v f) : f ∈ v.D ⊓ G :=
  h.2.elim fun _ k => ⟨(v.D.mul_mem_cancel_left (inv_mem (pow_mem k.1.mem_D _))).1 (v.I_le_D k.2), h.1⟩

theorem IsSumLim.block (h : IsSumLim B.ι K π q v t f γ) {s : Finset (Fin N)} {δ P Q F} (lt : ∀ j ∈ s, HasLim (fun m => γ m j (t m)) δ)
    (lf : PolyLim (fun m => ∏ j ∈ s, (1 - C (γ m j (f m)) * X)) P) (r : RootsPow F P Q) (k : ℕ) :
    PolyLim (fun m => ∏ j ∈ s, (1 - C (γ m j (f m) ^ F * γ m j (t m) ^ k) * X)) (Q.comp (C (δ ^ k) * X)) := by
  choose z hz using fun j => exists_hasLim (a := fun m => γ m j (f m)) (h.sum.mono fun m a =>
    (FamilyFunctionalEquation.norm_char ((v m).isClosed_D.inter (IntermediateField.fixingSubgroup_isClosed _)) (a.2.2.1.1 j) (frob_mem a.2.1)).le)
  have e := r _ (.id _) (s.val.map z)
  simp only [Polynomial.map_id, ofRoots, Multiset.map_map, Finset.prod_map_val, Function.comp] at e
  rw [e (Polynomial.ext fun i => (lf i).unique (polyLim_prod s (fun j _ => hz j) i)), Polynomial.prod_comp]
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]
  exact polyLim_prod s fun j a => ((hz j).pow F).mul ((lt j a).pow k)

end ArtinSoluble.L.Cut
