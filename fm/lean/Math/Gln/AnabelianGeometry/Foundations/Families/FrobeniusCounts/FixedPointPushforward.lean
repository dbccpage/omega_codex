import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.VariableExtension
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FrobeniusCount.FixedPointPushforward
open PadicSections.G.FunctionFieldLanglands PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution VariableExtension FrobeniusElementExistence₄
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {σ τ : Type}
theorem fix_fin [Finite ka] (n : ℕ) (hn : 1 ≤ n) : {x : kb | x ^ Nat.card ka ^ n = x}.Finite := by
  have h : 1 < Nat.card ka ^ n := Nat.one_lt_pow (by omega) Finite.one_lt_card
  refine (Polynomial.X ^ Nat.card ka ^ n - Polynomial.X : Polynomial kb).roots.toFinset.finite_toSet.subset fun x hx => ?_
  have := FiniteField.X_pow_card_sub_X_ne_zero kb h
  simp [this, show x ^ Nat.card ka ^ n = x from hx]
theorem constructible_trace_comp (hp : Pts) (hPu : Pull) (hL : Lin) (hN : Nrm) (hb : Base ka kb l) {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
    [CommRing B] [IsDomain B] [Algebra ka B] (f : A →ₐ[ka] B) {a b} (h : Nice ka A a) (h' : Nice ka B b) (hd : f a ∣ b) {R : LadicGaloisSystem l A} (hR : R.IsNormalizedPureSystem ka kb a) (Λ) :
    IsCombinationOfNormalizedSystems Λ b fun n (z : B →ₐ[ka] kb) => R.tr n (z.comp f) := by
  obtain ⟨R', r1, -, r2⟩ := hPu ka kb l A B f a b R hb h h' hd hR.2.2.1
  obtain ⟨-, L, l1, l2⟩ := cb hp hb h' hN hL r1 fun io => (pure_iff hp hb h' r1 io).2 fun n hn z hz g hg x hx => by
    rw [← ev_eq hp hb h' r1 hz hg, r2 n hn z hz (rat hg)] at hx
    have := hR.2.2.2 io n hn (z.comp f) (fun h0 => hz (zero_dvd_iff.1 ((show z (f a) = 0 from h0) ▸ map_dvd z hd))) x hx
    rw [zero_mul, Real.rpow_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨h', L.map fun t => (Subring.inclusion bot_le t.1, t.2), List.forall_mem_map.2 l1, fun n hn z hz => ?_⟩
  rw [List.map_map]
  refine Eq.trans ?_ (l2 n hn z hz)
  simp only [LadicGaloisSystem.tr, r2 n hn z hz.1 hz.2]
theorem constructible_one (hp : Pts) (hL : Lin) (hN : Nrm) (hb : Base ka kb l) {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] {a} (h : Nice ka A a) :
    IsCombinationOfNormalizedSystems ⊥ a fun _ (_ : A →ₐ[ka] kb) => (1 : PadicAlgCl l) := by
  have u : (one l A).Unr kb ka a := fun _ _ _ _ => rfl
  have r : ∀ g, ((one l A).ρ g).val.charpoly.roots = {1} := fun g => by
    show (1 : Matrix (Fin 1) (Fin 1) (PadicAlgCl l)).charpoly.roots = _
    rw [Matrix.charpoly_one, Fintype.card_fin, pow_one]; exact Polynomial.roots_X_sub_C 1
  obtain ⟨-, L, l1, l2⟩ := cb hp hb h hN hL u fun io => (pure_iff hp hb h u io).2 fun n hn z hz g hg x hx => by
    rw [r, Multiset.mem_singleton] at hx; simp [hx]
  refine ⟨h, L, l1, fun n hn z hz => Eq.trans ?_ (l2 n hn z hz)⟩
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
  simp only [LadicGaloisSystem.tr, ev_eq hp hb h u hz.1 hg, r, Multiset.sum_singleton]
theorem blk (hR : RPush) (hb : Base ka kb l) [Finite σ] [Finite τ] {Λ} (h : ℕ → (σ ⊕ τ → kb) → PadicAlgCl l)
    (H : ∀ (ρ : Type) [Finite ρ] (e : σ ⊕ τ → ρ), IsGenericallySystemCombination ka Λ fun n (z : ρ → kb) => h n (z ∘ e)) :
    IsGenericallySystemCombination ka Λ fun n (z : σ → kb) => ∑ᶠ (t : τ → kb) (_ : (fun i => t i ^ Nat.card ka ^ n) = t), h n (Sum.elim z t) := by
  have := hb.1
  have := Fintype.ofFinite τ
  let Φ : ℕ → Finset kb := fun n => if hn : 1 ≤ n then (fix_fin (ka := ka) n hn).toFinset else ∅
  have hΦ : ∀ n, 1 ≤ n → ∀ x, x ∈ Φ n ↔ x ^ Nat.card ka ^ n = x := fun n hn x => by simp [Φ, hn]
  obtain ⟨k, ⟨ε⟩⟩ := Finite.exists_equiv_fin τ
  obtain ⟨a, b, E⟩ := ext_ex σ k
  have := op_fin σ k
  refine rationalRep_congr_on_fixed_points (push hR hb Φ hΦ k _ (H _ (Sum.elim b (a ∘ ε)))) fun n hn z _ => ?_
  rw [finsum_cond_eq_sum_of_cond_iff (t := Fintype.piFinset fun _ => Φ n) _ fun _ => by simp [hΦ n hn, funext_iff]]
  symm
  refine Finset.sum_bij (fun t _ i => (t (ε i)).1) (fun t _ => by simp) (fun t _ t' _ e => funext fun j => Subtype.ext (by simpa using congrFun e (ε.symm j)))
    (fun t ht => ⟨fun j => ⟨t (ε.symm j), Fintype.mem_piFinset.1 ht _⟩, Finset.mem_univ _, by simp⟩) fun t _ => ?_
  rw [Sum.comp_elim, ← Function.comp_assoc, (E _ _ _).1, (E _ _ _).2]; rfl
end PadicSections.G.FrobeniusCount.FixedPointPushforward
