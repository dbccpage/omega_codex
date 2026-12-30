import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.Undetected
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CocycleLift
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.FibreDimension
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}
open Det

theorem Det.exists_good (z : Point (Y n b S)) (l : S ≤ T) :
    ∃ U : F.Lev, S ≤ U ∧ U ≤ T ∧ ∀ w, w ∈ U.primes \ S.primes ↔ w ∈ T.primes ∧ z.pt.Good w S := by
  classical
  obtain ⟨U, e⟩ := Det.exists_lev S (T.primes.filter (z.pt.Good · S))
  refine ⟨U, primes_subset.1 (by simp [e]), primes_subset.1 (e ▸ Finset.union_subset (primes_subset.2 l) (Finset.filter_subset _ _)), fun w => ?_⟩
  rw [e, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, h.2.1.notMem⟩⟩

theorem Det.eventually_central {h0 : I0 n b S ≤ z.ker} (hs : z.pt.Spans) (a : Adj (Y n b S) z.k S (rep h0)) (ζ : MatrixVectorAlgebra n z.k) (h : ∀ c, ζ * c = c * ζ) :
    ∀ᶠ T in big F, ∀ y, (∀ w ∈ T.primes, z.pt.Good w S → a.D (frob w) y ζ = 0) → ∀ g, F.ε g = 1 → a.D g y ζ = 0 :=
  eventually_good h0 hs (fun g => (a.D g).flip ζ) fun y => (a.isCo (rep_cont h0) y).isCls (rep_unr h0) h

variable (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans)
include ok h0 hs

theorem eventually_free : ∀ᶠ T in big F, ∀ h : S ≤ T, IsFree S.primes (z.at h) := by
  obtain ⟨a⟩ := nonempty_adj (p_zero h0) (rep_cont h0) (rep_unr h0)
  filter_upwards [eventually_deep, eventually_central hs a 1 (by simp),
    Filter.eventually_all.2 fun j => eventually_central hs a (.z j) (MatrixVectorAlgebra.central rfl)] with T hT e1 ez h
  obtain ⟨U, l, l', hU⟩ := exists_good z h
  rw [show z.at h = (z.at l).at l' from congrArg (fun f => Point.mk (z.f.comp f)) (lower_comp n b l l').symm]
  have hp := (I0_le_at l).2 h0 p_mem_I0
  refine IsFree.at ⟨hp, primes_subset.2 l, by rw [z.pt_at]; exact hs, ?_⟩ l' hT
  have fd : FiniteDimensional z.k ((upt n b U).fib (z.f.comp (lower n b l)) S.primes) := finite_fib hp _
  show finrank z.k ((upt n b U).fib (z.f.comp (lower n b l)) S.primes) + _ + _ ≤ _
  obtain ⟨N, hN, le⟩ := Det.finrank_fib h0 ok l (fun w h => ((hU w).1 h).2) a
    (V := (upt n b U).fib (z.f.comp (lower n b l)) S.primes × (S.primes → Fin n → z.k)) (Submodule.subtype _ ∘ₗ .fst _ _ _) (.snd _ _ _)
    (fun x => x.1.2) fun x a c => Prod.ext (Subtype.ext a) c
  have co := finrank_co (rep_span h0 hs) (fun g => a.D g ∘ₗ N.subtype) (fun y => a.isCo (rep_cont h0) y.1) (fun y e => Subtype.ext (a.D_inj e))
    (fun y => e1 y fun w m g => hN y y.2 w ((hU w).2 ⟨m, g⟩) _ 1 (by simp))
    fun j y => ez j y fun w m g => hN y y.2 w ((hU w).2 ⟨m, g⟩) _ 0 (by simp)
  have : tamePrimeCount U.primes = (U.primes \ S.primes).card + tamePrimeCount S.primes := by
    rw [tamePrimeCount, tamePrimeCount, Finset.card_filter, Finset.card_filter, ← Finset.sum_sdiff (primes_subset.2 l), Finset.card_eq_sum_ones]
    exact congrArg (· + _) (Finset.sum_congr rfl fun w h => if_pos ((hU w).1 h).2.1.deep.not_wild)
  rw [finrank_prod, show finrank z.k (S.primes → Fin n → z.k) = S.primes.card * n by simp [finrank_pi_fintype]] at le
  rw [expectedDimension, this]
  linarith only [le, co]

theorem eventually_flow {r : Type} [Fintype r] (θ : r → F.G → z.k) (hc : ∀ s, IsCont (Y n b S) (θ s))
    (hconj : ∀ s g h, θ s (g * h) = θ s (h * g)) (hu : ∀ s g, ∀ h ∈ inertiaOff F.G S.set, θ s (g * h) = θ s g)
    (hθ : ∀ a : r → z.k, (∀ u u' : F.ε.ker →₀ z.k, (u.sum fun g c => c • (z.pt.x g).y) = 0 →
      (u'.sum fun g c => c • (z.pt.x g).y) = 0 →
      (u.sum fun g c => u'.sum fun g' c' => c * c' * ∑ s, a s * θ s (g * g')) = 0) → a = 0) :
    ∀ᶠ T in big F, ∀ (h : S ≤ T) (a : r → z.k), ∃ d ∈ (upt n b T).fib (z.f.comp (lower n b h)) S.primes, ∃ c : F.Prime → z.k,
      (∀ w ∈ T.primes \ S.primes, ((upt n b T).x (tau w)).y.map d.1 = c w • (z.pt.x (frob w)).y) ∧
      (∀ w, ¬ z.pt.Good w S → c w = 0 ∧ ∀ i, d.1 ((upt n b T).η w i) = 0) ∧
      ∀ s, ∑ w ∈ T.primes \ S.primes, c w * θ s (frob w) = a s := by
  classical
  obtain ⟨a⟩ := nonempty_adj (p_zero h0) (rep_cont h0) (rep_unr h0)
  have co := a.isCo (rep_cont h0)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : F.G → a.Z × (r → z.k) →ₗ[z.k] z.k, ∀ g y, Θ g y = a.D g y.1 1 + ∑ s, y.2 s * θ s g :=
    ⟨fun g => .coprod ((a.D g).flip 1) (Fintype.linearCombination z.k fun s => θ s g), fun _ _ => rfl⟩
  have cls (y) : IsCls S (Y n b S) fun g => Θ g y := by
    have c := (co y.1).isCls (rep_unr h0) (c := 1) (by simp)
    simp only [hΘ]
    exact ⟨c.cont.add (IsCont.sum _ fun s _ => (IsCont.const _).mul (hc s)), fun g h => by simp only [c.conj g h, hconj _ g h],
      fun g h m => by simp only [c.unr g h m, hu _ g h m]⟩
  have key (y) (e1 : ∀ g, F.ε g = 1 → Θ g y = 0) (ez : ∀ j g, F.ε g = 1 → a.D g y.1 (.z j) = 0) : y.2 = 0 := by
    have K (u : F.ε.ker →₀ z.k) (h : (u.sum fun g c => c • (z.pt.x g).y) = 0) (g : F.ε.ker) :
        ∑ x ∈ u.support, u x * a.D g y.1 (rep h0 x) = 0 := by
      simpa using MatrixVectorAlgebra.mem_of_z (W := LinearMap.ker (a.D g y.1)) (fun j => ez j g g.2) (a := ∑ x ∈ u.support, u x • rep h0 x)
        ((MatrixVectorAlgebra.sum_y ..).trans h)
    refine hθ _ fun u u' h h' => ?_
    have (g g' : F.ε.ker) : u g * u' g' * ∑ s, y.2 s * θ s (g * g') =
        -u g * (u' g' * a.D g y.1 (rep h0 g')) + -u' g' * (u g * a.D g' y.1 (rep h0 g)) := by
      have := e1 (g * g') (g * g').2
      rw [hΘ, (co y.1).mul, mul_one, one_mul] at this
      linear_combination u g * u' g' * this
    simp only [Finsupp.sum, this, Finset.sum_add_distrib, ← Finset.mul_sum, K u' h', mul_zero, zero_add]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, K u h, mul_zero, Finset.sum_const_zero]
  filter_upwards [eventually_good h0 hs Θ cls,
    Filter.eventually_all.2 fun j => eventually_central hs a (.z j) (MatrixVectorAlgebra.central rfl)] with T e1 ez h x
  obtain ⟨U, l, l', hU⟩ := exists_good z h
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : F.Prime → z.k × (Fin n → z.k) →ₗ[z.k] a.Z × (r → z.k) →ₗ[z.k] z.k, ∀ w u y,
      Φ w u y = u.1 * Θ (frob w) y + a.D (frob w) y.1 (.mk 0 u.2) :=
    ⟨fun w => .coprod (.toSpanSingleton _ _ (Θ (frob w))) ((a.D (frob w)).flip.compl₁₂ (MatrixVectorAlgebra.equiv.toLinearMap ∘ₗ .inr _ _ _) (.fst _ _ _)),
      fun _ _ _ => rfl⟩
  obtain ⟨u, u0, u1⟩ := exists_solution (U.primes \ S.primes) Φ (Fintype.linearCombination z.k x ∘ₗ .snd _ _ _) fun y H => by
    have := key y (e1 y fun w m g => by simpa [hΦ, show MatrixVectorAlgebra.mk 0 0 = (0 : MatrixVectorAlgebra n z.k) from rfl] using H w ((hU w).2 ⟨m, g⟩) (1, 0))
      fun j => ez j y.1 fun w m g => by simpa [hΦ, MatrixVectorAlgebra.z] using H w ((hU w).2 ⟨m, g⟩) (0, Pi.single j 1)
    simp [this]
  obtain ⟨H, tan, hM, hτ⟩ := a.exists_tan (rep_cont h0) (rep_unr h0) l (fun w h => ((hU w).1 h).2.1) (fun w => (u w).1 • 1 + .mk 0 (u w).2)
    (fun w c => by simp [mul_add, add_mul, MatrixVectorAlgebra.central (a := .mk 0 (u w).2) rfl c])
    fun y => by simpa [hΦ, hΘ] using u1 (y, 0)
  have τ (w) (d : ¬ Wild w) (m : w ∉ S.primes) : (H (tau w)).y = (u w).1 • (z.pt.x (frob w)).y := by
    by_cases c : w ∈ U.primes
    · simp [hτ w (by simp [c, m]), orderMul_smul]
    · simp [u0 w (by simp [c]), tan.unr (tau w) ⟨w.place, fun a => c (U.mem_primes.2 a), (isTau_tau d).1.1.1⟩]
  have (w : F.Prime) : ∃ η, (MatrixVectorAlgebra.poly η (rep h0 (frob w ^ b.deg w))).y = (u w).1 • (z.pt.x (frob w)).y ∧ (¬ (w ∈ T.primes ∧ z.pt.Good w S) → η = 0) := by
    by_cases c : w ∈ T.primes ∧ z.pt.Good w S
    · exact (good_poly h0 c.2 _).imp fun _ e => ⟨e, absurd c⟩
    · exact ⟨0, by simp [MatrixVectorAlgebra.poly, u0 w (mt (hU w).1 c)]⟩
  choose η η1 η0 using this
  obtain ⟨d, hd, dx, dη⟩ := exists_fib h0 h ⟨tan.mul, tan.cont, fun g m => tan.unr g (inertiaOff_anti l' m)⟩ η
    (fun w c => η0 w fun e => c ⟨e.2.1.deep, e.1, e.2.1.notMem⟩) hM fun w d m => (τ w d.not_wild m).trans (η1 w).symm
  refine ⟨d, hd, fun w => (u w).1, fun w m => ?_, fun w g => ?_, fun s => ?_⟩
  · have m := (Finset.mem_sdiff.1 m).2
    rw [dx, τ w (fun c => m (c.mem S)) m]
  · simp [dη, η0 w fun c => g c.2, u0 w fun c => g ((hU w).1 c).2]
  · rw [← Finset.sum_subset (Finset.sdiff_subset_sdiff (primes_subset.2 l') subset_rfl) fun w _ m => by simp [u0 w m]]
    simpa [hΦ, hΘ, Pi.single_apply] using u1 (0, Pi.single s 1)

end ArtinAllFields.Gal
