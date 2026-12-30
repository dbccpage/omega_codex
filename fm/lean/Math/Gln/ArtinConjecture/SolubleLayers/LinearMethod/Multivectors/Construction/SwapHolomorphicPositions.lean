import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
namespace ArtinSoluble.L.Multivectors.HolomorphicPositionSwap
open Filter Topology Chars
open Blk (H twist IsSec Off AvoidsH2Collisions Conj ofChar Weil gal weil recip)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' I : Type} [Fintype I] [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [IsScalarTower (PadicAlgCl p) C A] {U : Set (Chars G C)}

theorem exists_sec (hp : p ≠ 2) {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] (hU : Affinoid U) (η : Kˣ →ₜ* Aˣ) (φ : Kˣ →ₜ* G)
    (t : ∀ ψ : Chars G C, H (twist η φ ψ)) (F : Finset (Chars G C)) :
    ∃ s, IsSec (δ := twist η φ) (monomials G C) U s ∧ ∀ ψ ∈ F, ψ ∈ U ∧ AvoidsH2Collisions (twist η φ ψ) → s ψ = t ψ := by
  classical
  have fam := Blk.isFam_twist hU η φ
  induction F using Finset.induction with
  | empty => exact ⟨_, fam.isSec_zero, nofun⟩
  | insert χ F n ih =>
    obtain ⟨s, hs, e⟩ := ih
    simp only [Finset.forall_mem_insert]
    obtain h | h := em' (χ ∈ U ∧ AvoidsH2Collisions (twist η φ χ))
    · exact ⟨s, hs, h.elim, e⟩
    obtain ⟨r, hr, k⟩ := fam.exists_sec hp h.1 h.2 (t χ - s χ)
    choose g ne using fun ψ : F => DFunLike.ne_iff.1 (ne_of_mem_of_not_mem ψ.2 n).symm
    have a := UnifLim.prod hU.unif .univ fun (ψ : F) _ => (((Approx.apply (g ψ)).sub (.const (ψ.1 (g ψ) : C))).mul hU (.const (χ (g ψ) - ψ.1 (g ψ) : C)⁻¹)).unif
    refine ⟨_, hs.add (hr.smul (a.smul hU.unif (.const (1 : A)))), fun _ => ?_, fun ψ m h => ?_⟩
    · rw [Finset.prod_eq_one fun ψ _ => mul_inv_cancel₀ (sub_ne_zero.2 (Units.val_injective.ne (ne ψ))), one_smul, one_smul, k, add_sub_cancel]
    · rw [Finset.prod_eq_zero (Finset.mem_univ ⟨ψ, m⟩) (by simp), zero_smul, zero_smul, add_zero, e ψ m h]

variable (p) in
theorem eq_zero [IsFiniteZpModule p G] [IsMulTorsionFree G] {r : ℝ} (r0 : 0 < r) (r1 : r < 1) {f : Chars G C → A} (hf : Approx (ball C .univ r) f)
    (g : I → Chars G C → C) (hg : ∀ i, Approx (ball C .univ r) (g i) ∧ ∃ χ ∈ ball C .univ r, g i χ ≠ 0)
    (h : ∀ χ ∈ ball C .univ r, (∀ i, g i χ ≠ 0) → f χ = 0) {χ} (m : χ ∈ ball C .univ r) : f χ = 0 := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have a (s) := (UnifLim.prod (affinoid_ball (p := p) r1).unif s fun i _ => (hg i).1.unif).approx
  have (s : Finset I) : ∃ χ ∈ ball C .univ r, ∏ i ∈ s, g i χ ≠ 0 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨χ, m, one_ne_zero⟩
    | cons i s n ih =>
      by_contra! k
      obtain ⟨⟨x, mx, nx⟩, b, y, my, ny⟩ := ih, hg i
      exact ny (b.eq_zero_of_mul (p := p) (a s) r0 mx nx (fun z m => (mul_eq_zero.1 ((Finset.prod_cons n).symm.trans (k z m))).resolve_right) y my)
  obtain ⟨x, mx, nx⟩ := this .univ
  exact (Module.forall_dual_apply_eq_zero_iff C _).1 fun l => (hf.unif.map l.toContinuousLinearMap).approx.eq_zero_of_mul (p := p) (a _) r0 mx nx
    (fun z m n => by rw [h z m (by simpa [Finset.prod_eq_zero_iff] using n), map_zero]) χ m

section
variable {V : Type} {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] (β : Blocks N A K) (φ : ∀ v, (K v)ˣ →ₜ* G)

theorem blk_blk (χ : Chars G C) (π : G →ₜ* G') (ψ : Chars G' C) : blk (blk β φ χ) (fun v => π.comp (φ v)) ψ = blk β φ (χ * ψ.comp π) := by
  ext; simp [blk, mul_assoc]

def Reg (z : Chars G C → ∀ δ : Blocks N A K, Multi δ) : Prop :=
  ∀ U, Affinoid U → ∀ χ ∈ U, (∀ v i, Off (blk β φ χ v i)) → ∃ g : Chars G C → C, Approx U g ∧ g χ ≠ 0 ∧ (∀ ψ ∈ U, g ψ ≠ 0 → ∀ v i, Off (blk β φ ψ v i)) ∧
    ∀ s : ∀ ψ, Position (blk β φ ψ), (∀ a, IsSec (monomials G C) U (s · a)) → Approx U fun ψ => g ψ • z ψ _ (s ψ)

theorem exists_pos (ψ : Chars G C) (s : ∀ v (d : (K v)ˣ →ₜ* Aˣ), Fin (half (K v)) → H (twist d (φ v) ψ)) : ∃ x : AllPos A K, ∀ v d, x v _ = s v d := by
  choose x e using fun v => Function.Injective.surjective_comp_right' (f := fun d : (K v)ˣ →ₜ* Aˣ => twist d (φ v) ψ) (mul_left_injective _)
    (fun _ => (0 : AllPos A K) v) (open Classical in fun d => Pi.single (twist d (φ v) ψ) (s v d))
  exact ⟨fun v d => x v d d, fun v d => (congrFun₂ (e v) d _).trans (by simp)⟩
end

variable {B : Base p} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {a : 𝔾 p} {β : I → Blocks N A fun v : B.PrimesAboveP L => v.K}
  {β₁ : Blocks N A fun w : B.PrimesAboveP L₁ => w.K} {φ : ∀ v : B.PrimesAboveP L, v.Kˣ →ₜ* G} {φ₁ : ∀ w : B.PrimesAboveP L₁, w.Kˣ →ₜ* G}

theorem exists_sum (link : ∀ v w s, Link a v w s → ∃ j : v.K →ₐ[ℚ_[p]] w.K, (∀ x : v.K, gal s x = j x) ∧ ∀ u, φ₁ w u = φ v (Blk.normAlong j u))
    (hU : Affinoid U) {χ : Chars G C} {f : _ → Position (blk β₁ φ₁ χ)} (hf : IsSum a (fun k => blk (β k) φ χ) f) :
    ∃ F : ∀ ψ, _ → Position (blk β₁ φ₁ ψ), F χ = f ∧ (∀ ψ, IsSum a (fun k => blk (β k) φ ψ) (F ψ)) ∧ ∀ x : Chars G C → AllPos A fun v : B.PrimesAboveP L => v.K,
      (∀ v d j, IsSec (monomials G C) U fun ψ => x ψ v (twist d (φ v) ψ) j) → ∀ b, IsSec (monomials G C) U fun ψ => F ψ (x ψ) b := by
  have move {v w s} {d : _ →ₜ* Aˣ} {d₁} (l : Link a v w s) (h : Conj s (ofChar (twist d (φ v) χ)) (ofChar (twist d₁ (φ₁ w) χ))) (ψ : Chars G C) :
      Conj s (ofChar (twist d (φ v) ψ)) (ofChar (twist d₁ (φ₁ w) ψ)) := by
    obtain ⟨j, hj, e⟩ := link v w s l
    refine ⟨h.1, fun t => Matrix.ext fun _ _ => (?_ : (twist d (φ v) ψ _ : A) = twist d₁ (φ₁ w) ψ _)⟩
    have : (twist d (φ v) χ _ : A) = twist d₁ (φ₁ w) χ _ := congrFun₂ (h.2 t) () ()
    rw [Blk.twist_apply, Blk.twist_apply, Blk.recip_conj hj, e] at this ⊢
    rw [((Units.isUnit _).map (algebraMap C A)).mul_right_cancel this]
  choose n c g e using fun b => Submodule.mem_span_set'.1 (hf b)
  choose v s k i j h l eq using fun b t => (g b t).2
  refine ⟨fun ψ x b => ∑ t, c b t • (move (l b t) (h b t) ψ).pull (x (v b t) _ (j b t)), funext₂ fun x b => ?_, fun ψ b => ?_,
    fun x hx b => (Blk.isFam_twist hU (β₁ b.1 b.2.1) (φ₁ b.1)).isSec_sum _ fun t _ => ((hx _ _ _).pull (move (l b t) (h b t))).smul (.const _)⟩
  · simpa only [eq, Finset.sum_apply, Pi.smul_apply] using congrFun (e b) x
  · exact Submodule.mem_span_set'.2 ⟨n b, c b, fun t => ⟨_, v b t, s b t, k b t, i b t, j b t, move (l b t) (h b t) ψ, l b t, rfl⟩, Finset.sum_fn _ _⟩

theorem eq_of_span {X M : Type} [AddCommGroup M] [Module A M] {s : Set (X → M)} {f} (m : f ∈ Submodule.span A s) (x y : X) (h : ∀ g ∈ s, g x = g y) : f x = f y :=
  LinearMap.eqOn_span (f := (LinearMap.proj x : (X → M) →ₗ[A] M)) (g := (LinearMap.proj y : (X → M) →ₗ[A] M)) h m

theorem cross {a b : I → A} {u c x y : A} (un : IsUnit u) (hx : x * u = (∏ k, a k) * c) (hy : y * u = (∏ k, b k) * c) (k₀) (h : ∀ k ≠ k₀, a k = b k) :
    x * b k₀ = y * a k₀ := by
  classical
  rw [Fintype.prod_eq_mul_prod_compl k₀] at hx hy
  rw [Finset.prod_congr rfl fun k m => h k (by simpa using m)] at hx
  exact un.mul_right_cancel (by linear_combination b k₀ * hx - a k₀ * hy)

theorem swap [IsFiniteZpModule p G] [IsMulTorsionFree G] {z : I → Chars G C → _} {z₁ : Chars G C → _} (hz : ∀ k, Reg (β k) φ (z k)) (hz₁ : Reg β₁ φ₁ z₁)
    (link : ∀ v w s, Link a v w s → ∃ j : v.K →ₐ[ℚ_[p]] w.K, (∀ x : v.K, gal s x = j x) ∧ ∀ u, φ₁ w u = φ v (Blk.normAlong j u))
    (u : AllPos A fun v : B.PrimesAboveP L => v.K) (nz : ∀ k, ∃ ψ, (∀ v i, Off (blk (β k) φ ψ v i)) ∧ IsUnit (z k ψ (blk (β k) φ ψ) (u.at _)))
    (m : ∀ ψ : Chars G C, (∀ k v i, Off (blk (β k) φ ψ v i)) → (∀ v i, Off (blk β₁ φ₁ ψ v i)) → ∀ f, IsSum a (fun k => blk (β k) φ ψ) f → ∀ x y,
      z₁ ψ (blk β₁ φ₁ ψ) (f x) * ∏ k, z k ψ (blk (β k) φ ψ) (y.at _) = (∏ k, z k ψ (blk (β k) φ ψ) (x.at _)) * z₁ ψ _ (f y))
    (χ : Chars G C) {δ δ₁} (hδ : δ = fun k => blk (β k) φ χ) (hδ₁ : δ₁ = blk β₁ φ₁ χ) (off : ∀ k v i, Off (δ k v i)) (off₁ : ∀ w i, Off (δ₁ w i))
    {f : _ → Position δ₁} (hf : IsSum a δ f) {x y : AllPos A fun v : B.PrimesAboveP L => v.K} {k₀ : I} (same : ∀ k ≠ k₀, x.at (δ k) = y.at (δ k)) :
    z₁ χ δ₁ (f x) * z k₀ χ (δ k₀) (y.at _) = z₁ χ δ₁ (f y) * z k₀ χ (δ k₀) (x.at _) := by
  classical
  subst hδ hδ₁
  have odd : p ≠ 2 := by have := B.seven_le; omega
  choose ψ o un using nz
  obtain ⟨r, r0, r1, hU, mem, mψ⟩ : ∃ r, 0 < r ∧ r < 1 ∧ Affinoid (ball C (.univ : Set G) r) ∧ χ ∈ ball C .univ r ∧ ∀ k, ψ k ∈ ball C .univ r := by
    let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
    choose r r0 r1 m using fun k => exists_ball (p := p) (Option.elim' χ ψ k)
    obtain ⟨k, le⟩ := Finite.exists_max r
    exact ⟨_, r0 k, r1 k, affinoid_ball (p := p) (r1 k), Option.forall.1 fun l => ball_mono (le l) (m l)⟩
  choose s hs es using fun (v : B.PrimesAboveP L) d j => exists_sec odd hU d (φ v) (fun _ => u v _ j) (Finset.univ.image ψ)
  have (k : I) : ∃ g : Chars G C → C, (Approx (ball C .univ r) g ∧ ∃ χ ∈ ball C .univ r, g χ ≠ 0) ∧ ∀ χ ∈ ball C .univ r, g χ ≠ 0 →
      (∀ v i, Off (blk (β k) φ χ v i)) ∧ IsUnit (z k χ (blk (β k) φ χ) fun b => s b.1 _ b.2.2 χ) := by
    obtain ⟨res, j, nil⟩ := AnalyticCoordinates.exists_res C A
    have unit {a : A} (h : res a ≠ 0) : IsUnit a := by
      simpa using (IsNilpotent.neg ⟨j, nil a⟩).isUnit_add_left_of_commute (h.isUnit.map (algebraMap C A)) (.all _ _)
    obtain ⟨g, -, ne, of, ap⟩ := hz k _ hU _ (mψ k) (o k)
    refine ⟨fun χ => g χ * res (z k χ (blk (β k) φ χ) fun b => s b.1 _ b.2.2 χ), ⟨((ap (fun χ b => s b.1 _ b.2.2 χ) fun _ => hs ..).unif.map
      res.toLinearMap.toContinuousLinearMap).approx.congr fun _ _ => map_smul res _ _, _, mψ k, mul_ne_zero ne (IsUnit.map res ?_).ne_zero⟩,
      fun χ m n => ⟨of χ m (left_ne_zero_of_mul n), unit (right_ne_zero_of_mul n)⟩⟩
    convert un k using 2
    exact funext fun b => es _ _ _ _ (by simp) ⟨mψ k, (o k _ _).2⟩
  choose g hg good using this
  have (v : B.PrimesAboveP L) (d : _ →ₜ* Aˣ) (c) : ∃ t, IsSec (δ := twist d (φ v)) (monomials G C) (ball C .univ r) t ∧ (AvoidsH2Collisions (twist d (φ v) χ) → t χ = c) :=
    (exists_sec odd hU d (φ v) (Pi.single χ c) {χ}).imp fun t h => ⟨h.1, fun n => (h.2 χ (by simp) ⟨mem, n⟩).trans (Pi.single_eq_same _ _)⟩
  choose t ht et using this
  choose X eX using fun (x : AllPos A fun v : B.PrimesAboveP L => v.K) ψ => exists_pos φ ψ fun v d j => t v d (x v _ j) ψ
  have sec (x v d j) : IsSec (monomials G C) (ball C .univ r) fun ψ => X x ψ v (twist d (φ v) ψ) j := by simp only [eX]; exact ht ..
  have val (x k v i j) : X x χ v (blk (β k) φ χ v i) j = x v _ j := (congrFun (eX ..) j).trans (et _ _ _ (off k v i).2)
  have v₀ (x) : (X x χ).at (blk (β k₀) φ χ) = x.at _ := funext fun _ => val ..
  have v₁ (x) : f (X x χ) = f x := funext fun b => eq_of_span (hf b) (X x χ) x
    (by rintro _ ⟨v, s, k, i, j, h, -, rfl⟩; exact congrArg h.pull (val x k v i j))
  obtain ⟨F, eF, sum, hF⟩ := exists_sum link hU hf
  obtain ⟨g₀, -, n₀, -, a₀⟩ := hz k₀ _ hU χ mem (off k₀)
  obtain ⟨g₁, h₁, n₁, o₁, a₁⟩ := hz₁ _ hU χ mem off₁
  have ap (x y) := (a₁ (fun ψ => F ψ (X x ψ)) (hF (X x) (sec x))).mul hU (a₀ (fun ψ => (X y ψ).at _) fun b => sec y b.1 (β k₀ b.1 b.2.1) b.2.2)
  simp only [smul_mul_smul_comm] at ap
  have := eq_zero p r0 r1 ((ap x y).sub (ap y x)) (Option.elim' g₁ g) (Option.forall.2 ⟨⟨h₁, χ, mem, n₁⟩, hg⟩) (fun ψ mem ne => ?_) mem
  · simp only [eF, v₀, v₁] at this
    exact smul_right_injective A (mul_ne_zero n₁ n₀) (sub_eq_zero.1 this)
  have o (k) := (good k ψ mem (ne (some k))).1
  have un (k) := (good k ψ mem (ne (some k))).2
  obtain ⟨w, e⟩ := exists_pos (A := A) (K := fun v : B.PrimesAboveP L => v.K) φ ψ fun v d j => s v d j ψ
  have e (k) : w.at (blk (β k) φ ψ) = fun b : Slot N fun v : B.PrimesAboveP L => v.K => s b.1 (β k b.1 b.2.1) b.2.2 ψ := by
    funext b; exact congrFun (e b.1 (β k b.1 b.2.1)) b.2.2
  have un : IsUnit (∏ k, z k ψ (blk (β k) φ ψ) (w.at (blk (β k) φ ψ))) := by simp only [IsUnit.prod_univ_iff, e]; exact un
  replace m := fun x => m ψ o (o₁ ψ mem (ne none)) _ (sum ψ) (X x ψ) w
  refine sub_eq_zero.2 (congrArg _ (cross un (m x) (m y) k₀ fun k n => congrArg _ (funext fun b => ?_)))
  simp only [AllPos.at, blk, eX]
  exact congrArg (t b.1 (β k b.1 b.2.1) · ψ) (congrFun (same k n) b)

end ArtinSoluble.L.Multivectors.HolomorphicPositionSwap
