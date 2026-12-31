import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeVolume

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand.Count Grand.Volume Grand.Toric
open Chow (of)
open scoped Pointwise
variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {P Q : Val E → ℝ} {d : ℕ} {c : ℝ}

abbrev push (f : E →+ E') (P : Val E → ℝ) : Val E' → ℝ := fun G => P (G.comp f)

theorem vol_comap (Y : Numbers E' d) (f : E →+ E') (p : IsPolytope P) : vol (Y.comap f) P = vol Y (push f P) := by
  rw [Volume.vol, Volume.vol, Numbers.comap_num, map_pow, Chow.map_of f p.toric]

theorem vol_mono (Y : Numbers E d) (p : IsPolytope P) (q : IsPolytope Q) (l : P ≤ Q) : vol Y P ≤ vol Y Q :=
  div_le_div_of_nonneg_right (by simpa using Y.prod_mono (s := range d) (fun _ _ => p) (fun _ _ => q) fun _ _ => l) (by positivity)

open Polynomial in
theorem map_mul_pow_eq_zero {A : Type*} [CommRing A] [Algebra ℝ A] (f : A →ₗ[ℝ] ℝ) (x y : A) (h : ∀ t : ℕ, f ((t • y + x) ^ (d + 1)) = 0) : f (y * x ^ d) = 0 := by
  have : ∑ j ∈ range (d + 2), monomial j ((d + 1).choose j • f (y ^ j * x ^ (d + 1 - j))) = 0 := eq_zero_of_infinite_isRoot _ <|
    Set.infinite_of_injective_forall_mem Nat.cast_injective fun t => Eq.trans (by
      simp only [eval_finsetSum, eval_monomial]
      simp only [add_pow, map_sum, ← nsmul_eq_mul', _root_.smul_pow, smul_mul_assoc, map_nsmul, ← Nat.cast_pow, smul_comm (t ^ _)]) (h t)
  simpa [coeff_monomial, d.cast_add_one_ne_zero, -nsmul_eq_mul] using congrArg (coeff · 1) this

theorem num_eq_of_vol {Y Z : Numbers E d} (q : IsPolytope Q) (h : ∀ P, IsPolytope P → Q ≤ P → vol Y P = c * vol Z P) : Y.num = c • Z.num := by
  have main (j : ℕ) : ∀ f : Chow E →ₗ[ℝ] ℝ, (∀ P, IsPolytope P → Q ≤ P → f (of P ^ j) = 0) → ∀ P : Fin j → _, (∀ i, IsPolytope (P i)) → f (∏ i, of (P i)) = 0 := by
    induction j with
    | zero => exact fun f h _ _ => by simpa using h Q q le_rfl
    | succ j ih =>
      intro f h P p
      obtain ⟨ψ, -, m⟩ := (p 0).exists_vertex 0
      have r := (p 0).sub_unit ψ
      rw [Fin.prod_univ_succ]
      refine ih (f ∘ₗ .mulLeft ℝ _) (fun R a l => map_mul_pow_eq_zero f _ _ fun t => ?_) _ fun _ => p _
      rw [← Chow.of_sub_unit (p 0).toric ψ, ← Chow.of_nsmul r.toric, ← Chow.of_add (r.nsmul t).toric a.toric]
      exact h _ ((r.nsmul t).add a) (le_add_of_nonneg_of_le (nsmul_nonneg (fun G => sub_nonneg.2 (m G)) t) l)
  refine Chow.linearMap_ext fun j P p => ?_
  obtain rfl | ne := eq_or_ne j d
  · exact sub_eq_zero.1 (main j (Y.num - c • Z.num) (fun P p l => sub_eq_zero.2 (by simpa [Volume.vol, ← mul_div_assoc, j.factorial_ne_zero] using h P p l)) P p)
  · simp [Y.graded P ne, Z.graded P ne]

variable [Module ℚ E] [Module ℚ E']

theorem points_push (f : E →+ E') (p : IsPolytope P) : points (push f P) = f.toRatLinearMap '' points P := by
  classical
  obtain ⟨V, a, b⟩ := isPolytope_iff.1 p
  rw [points_eq a b, LinearMap.image_convexHull, ← coe_image]
  exact points_eq (forall_mem_image.2 fun ψ m G => a ψ m (G.comp f)) fun G => let ⟨ψ, m, e⟩ := b (G.comp f); ⟨_, mem_image_of_mem _ m, e⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [GaussianFoundations.Laurent.Products Ω] {k : SubField Ω} [Exact k] {I : Type} {φ : Scaling k} {H H' : Count.Sizes k}
  {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {u' : E' → I → InvertibleMatrixClass Ω}

theorem fills_push {E₀ : Type} [AddCommGroup E₀] [Module ℚ E₀] (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d) (f : E₀ →+ E) {P : Val E₀ → ℝ} (p : IsPolytope P) (z : 0 ≤ P)
    {s : Finset E₀} (e : ↑s + points P = (2 : ℚ) • points P) {a : s → I → Auto Ω} (h : ∀ ψ : s, U.Agrees (f ψ) (a ψ)) {o} (one : a o = 1) {X : I → Sys Ω}
    (r : ∀ n, Spans k (X n) fun b => (a b n).1) :
    ∀ᶠ l in slow (𝒰 : Filter I), U.Fills 𝓢 (fun n => φ.box (X n) (-l n) 0) (points (push f P)) ∧ H.Bounded 𝒰 fun n => φ.box (X n) (-l n) 0 :=
  (U.fills_row 𝓢 h one fun n => .of_spans (r n)).box (U.bounded_row h o r) (p.comp f) (fun _ => z _) (by
    rw [points_push f p, ← image_smul_set, ← e, Set.image_add]; congr 1; ext; simp)

theorem numbers_comap {E₀ : Type} [AddCommGroup E₀] [Module ℚ E₀] (U : IsUnits φ H 𝒰 u) (U' : IsUnits φ H' 𝒰 u') (𝓢 : Stable φ H 𝒰 d) (𝓢' : Stable φ H' 𝒰 d)
    (γ : SitedFieldEmbedding Ω Ω) (f : E₀ →+ E) (f' : E₀ →+ E') (const : ∀ {κ : Type} [Finite κ] (A : Ω.Sub κ), k A → γ A = A)
    (comm : ∀ t > 0, ∀ A : Ω.Sub Unit, γ (φ.emb t A) = φ.emb t (γ A)) (small : ∀ Z, H.Negligible 𝒰 Z → H'.Negligible 𝒰 fun n => sysMap γ (Z n))
    (agree : ∀ ψ, ∀ h ∈ H', h.matrixSizes.Agree 𝒰 (fun n => InvertibleMatrixClass.emb γ (u (f ψ) n)) (u' (f' ψ))) {Q} (q : IsPolytope Q) (z : 0 ≤ Q)
    (pos : 0 < vol (U.numbers 𝓢) (push f Q)) (pos' : 0 < vol (U'.numbers 𝓢') (push f' Q)) :
    ∃ c > (0 : ℝ), ((U'.numbers 𝓢').comap f').num = c • ((U.numbers 𝓢).comap f).num := by
  have both {P} (p : IsPolytope P) (z : 0 ≤ P) :
      ∃ X, U.Fills 𝓢 X (points (push f P)) ∧ H.Bounded 𝒰 X ∧ U'.Fills 𝓢' (fun n => sysMap γ (X n)) (points (push f' P)) := by
    obtain ⟨s, o, e⟩ := exists_digits p z
    have this (ψ : s) : ∃ a, U.Agrees (f ψ) a ∧ U'.Agrees (f' ψ) (fun n => Auto.hom γ.toHom (a n)) ∧ (ψ.1 = 0 → a = 1) := by
      by_cases e : ψ.1 = 0
      exacts [⟨1, by simpa [e] using U.agrees_one, by simpa [e, ← Pi.one_def] using U'.agrees_one⟩, ⟨_, U.agrees_rep _, agree ψ, by simp [e]⟩]
    choose a left right one using this
    have : Nonempty s := ⟨0, o⟩
    choose X r using fun n => exists_spans 𝓢.rich fun b => (a b n).1
    obtain ⟨l, ⟨x, w⟩, y, -⟩ := ((fills_push U 𝓢 f p z e left (one ⟨0, o⟩ rfl) r).and (fills_push U' 𝓢' f' p z e right (o := ⟨0, o⟩)
      (by simp [one ⟨0, o⟩ rfl, Pi.one_def]) fun n => (r n).map γ fun m => by rwa [const _ m])).exists
    refine ⟨_, x, w, ?_⟩
    convert y using 2 with n
    obtain ⟨N, A, e⟩ := (X n).exists_rep
    simp only [Scaling.box, map_prod, ← e, φ.flow_sys, sysMap_sys, comm _ (zpow_pos two_pos _)]
  have big {P} (p : IsPolytope P) (l : Q ≤ P) := And.intro (pos.trans_le (vol_mono _ (q.comp f) (p.comp f) fun _ => l _))
    (pos'.trans_le (vol_mono _ (q.comp f') (p.comp f') fun _ => l _))
  have le {P R} (p : IsPolytope P) (a : Q ≤ P) (r : IsPolytope R) (b : Q ≤ R) :
      vol (U'.numbers 𝓢') (push f' P) * vol (U.numbers 𝓢) (push f R) ≤ vol (U.numbers 𝓢) (push f P) * vol (U'.numbers 𝓢') (push f' R) := by
    obtain ⟨X, x, -, x'⟩ := both p (z.trans a)
    obtain ⟨W, w, bdd, w'⟩ := both r (z.trans b)
    obtain ⟨v, v'⟩ := big r b
    have l := (div_pos (big p a).2 v').le
    have := 𝓢'.compare 𝓢 γ const comm small bdd v' v (fun _ => w'.hull_eq (r.comp f')) (fun _ => w.hull_eq (r.comp f)) x.systems l
    grw [x.hull_eq (p.comp f) (mul_nonneg v.le l), x'.hull_eq (p.comp f') (mul_nonneg v'.le l), mul_div_cancel₀ _ v'.ne', min_self, min_le_left] at this
    exact (div_le_div_iff₀ v' v).1 this
  refine ⟨_, div_pos pos' pos, num_eq_of_vol q fun P p l => ?_⟩
  rw [vol_comap _ f p, vol_comap _ f' p, div_mul_eq_mul_div, eq_div_iff pos.ne']; linarith [le p l q le_rfl, le q le_rfl p l]

end Grand.Lower
