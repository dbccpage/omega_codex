import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Tame
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker

noncomputable section

open Function

namespace ArtinSoluble.D.ChartCoefficients

open Lines C.Gal Selmer
open Z (Coords binom)

local instance completeNoetherianLocalRing {p : ℕ} [Fact p.Prime] : CA.IsCNL ℤ_[p] := {}

variable {p : ℕ} [Fact p.Prime] {K M : LimitField p} {S T Z : Set (Place p)} {z : Place p} {O B ι σ : Type} [CommRing O] [CommRing B]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {Q : σ → Marked p}

instance (Λ : C.BigChar M S) : IsLocalHom (algebraMap ℤ_[p] Λ.A) :=
  ((IsLocalRing.local_hom_TFAE _).out 1 4).2 (by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]; exact Λ.rep.p_mem)

def expo (J : Finset σ) : σ ⊕ σ →₀ ℕ := ∑ i ∈ J, .single (.inl i) 1 + ∑ i ∈ Jᶜ, .single (.inr i) 1

@[simp] theorem exponent_inl_eq_ite (J : Finset σ) (i) : expo J (.inl i) = if i ∈ J then 1 else 0 := by simp [expo, Finsupp.single_apply]
@[simp] theorem exponent_inr_eq_ite (J : Finset σ) (i) : expo J (.inr i) = if i ∈ Jᶜ then 1 else 0 := by simp [expo, Finsupp.single_apply]

def IsChartFor (t : Coords K (σ ⊕ σ)) (Q : σ → Marked p) : Prop :=
  ∀ i, (t (inK _ (Q i).τ)).toAdd = Pi.single (.inl i) 1 ∧ (t (inK _ (Q i).φ)).toAdd = Pi.single (.inr i) 1

section

open MvPowerSeries

theorem choose_single (a : σ) (m : σ →₀ ℕ) :
    (m.prod fun i k => Ring.choose ((Pi.single a 1 : σ → ℤ_[p]) i) k) = coeff m (1 + X a : MvPowerSeries σ ℤ_[p]) := by
  obtain rfl | h0 := eq_or_ne m 0; · simp
  obtain rfl | h1 := eq_or_ne m (.single a 1); · simp [coeff_one]
  rw [map_add, coeff_one, coeff_X, if_neg h0, if_neg h1, add_zero]
  obtain ⟨i, hi⟩ : ∃ i, (if i = a then 1 else 0) < m i := by
    by_contra! h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 h0
    obtain ⟨j, hj⟩ := DFunLike.ne_iff.1 h1
    rw [Finsupp.single_apply] at hj; rw [Finsupp.zero_apply] at hi
    have := h i; have := h j; grind
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt hi)) ?_
  have := Ring.choose_natCast (R := ℤ_[p]) (if i = a then 1 else 0) (m i)
  rw [Nat.choose_eq_zero_of_lt hi] at this
  simpa [Pi.single_apply] using this

theorem coeff_sum_monomials_eq (a : Finset σ → MvPowerSeries (σ ⊕ σ) B) (I : Finset σ) :
    coeff (expo I) (∑ J, a J * ((∏ i ∈ J, X (.inl i)) * ∏ i ∈ Jᶜ, -X (.inr i))) = constantCoeff (a I) * (-1) ^ Iᶜ.card := by
  have : ∀ J : Finset σ, (∏ i ∈ J, X (.inl i)) * ∏ i ∈ Jᶜ, -X (.inr i) = monomial (expo J) ((-1 : B) ^ Jᶜ.card) := fun J => by
    simp only [X_def, ← map_neg, prod_monomial, monomial_mul_monomial]; simp [expo]
  simp only [this, map_sum, coeff_mul_monomial]
  rw [Fintype.sum_eq_single I fun J n => if_neg fun le => n (Finset.ext fun i => ?_)]; · simp
  have a := le (.inl i); have b := le (.inr i)
  simp only [exponent_inl_eq_ite, exponent_inr_eq_ite, Finset.mem_compl] at a b; grind

theorem nums_of_isXi [IsLocalRing O] [Algebra ℤ_[p] O] {r : MatRep M.toSubgroup Unit O} {c : ι → _} {t : Coords K (σ ⊕ σ)} {ξ}
    (hp : p ≠ 2) (h : C.IsTwistedSelmerDeterminant r (T ∪ primes M Q) (Z ∪ primes M Q) z c t ξ) (hZ : Defect M T Z z (Fintype.card ι)) (hQ : IsNew M T Q)
    (hr : r.IsRep ℤ_[p] T) (φ : ∀ i, r (inK _ (Q i).φ) () () = 1) (ht : IsChartFor t Q) (j : O →+* B) (u : MvPowerSeries _ B) :
    ∃ (Δ : _) (v : Oˣ), IsGal ℤ_[p] r (T ∪ primes M Q) Z z Δ ∧
      ∀ J, coeff (expo J) (u * ξ.map j) = (-1) ^ Jᶜ.card * (constantCoeff u * j v * j (num Δ c Q J)) := by
  obtain ⟨Λ, Δ, f, G, e, rfl⟩ := h
  have τ : ∀ q, r (inK _ (Q q).τ) () () = 1 := fun q => by
    rw [inK, dif_pos (show _ ∈ M.toSubgroup from (hQ.deep q).isTau.1.2), hr.unr _ ⟨_, hQ.not_mem q, (hQ.deep q).isTau.1.1⟩]; rfl
  have k : ∀ g ∈ M.toSubgroup, ∀ a, r (inK _ g) () () = 1 → (t (inK _ g)).toAdd = Pi.single a 1 → f (Λ.ρ (inK _ g) () ()) = 1 + X a :=
    fun g hg a e1 e2 => by
      ext m
      rw [e, e1, show (inK M.toSubgroup g).1 = g by rw [inK, dif_pos hg], e2, choose_single, one_mul, ← coeff_map]; simp
  have kτ := fun i => k _ (hQ.deep i).isTau.1.2 _ (τ i) (ht i).1
  have kφ := fun i => k _ (hQ.deep i).isFrob.1 _ (φ i) (ht i).2
  have hr' := hr.mono (Set.subset_union_left (t := primes M Q))
  obtain ⟨Δ₁, G₁, P₁⟩ := exists_plucker (ι := ι) hp hZ Λ.rep hQ
  obtain ⟨Δ₀, -, P₀⟩ := exists_plucker (ι := ι) hp hZ hr' hQ
  have G₀ : IsGal ℤ_[p] r _ Z z Δ₀ := P₀ O (.id _ _) fun i => ⟨τ i, φ i⟩
  obtain ⟨a, rfl⟩ := G₁.unique G
  let _ := (constantCoeff.comp f.toRingHom).toAlgebra
  have e₀ : ∀ g, algebraMap Λ.A O (Λ.ρ g () ()) = r g () () := fun g => (e g 0).trans (by simp)
  have G₂ := P₁ O (Algebra.ofId _ _) fun i => ⟨(e₀ _).trans (τ i), (e₀ _).trans (φ i)⟩
  rw [show Λ.ρ.map (Algebra.ofId Λ.A O).toRingHom = r.map (.id O) from DFunLike.ext _ _ fun g => Matrix.ext fun _ _ => e₀ g] at G₂
  obtain ⟨b, hb⟩ := (IsDet.map G₀ (hZ.level.1.union (isPrimeSet_primes _ _)) hZ.stable hr' (.id O) (algebraMap ℤ_[p] Λ.A)
    fun a => by simp [RingHom.algebraMap_toAlgebra, MvPowerSeries.algebraMap_apply]).unique G₂
  refine ⟨Δ₀, Units.map (algebraMap Λ.A O).toMonoidHom a * b, G₀, fun J => ?_⟩
  have n : constantCoeff (num (f ∘ Δ₁) (fun i => (c i).mapRange MvPowerSeries.C (map_zero _)) Q J) = b * num Δ₀ c Q J := by
    rw [num, num, ← app_mul, ← show _ = fun g => b * Δ₀ g from hb, map_app]
    exact congrArg _ (funext (Sum.forall.2 ⟨fun i => by ext; simp, fun i => by simp⟩))
  have : (f ∘ fun g : ι → 𝔾 p => a * app Δ₁ (Sum.elim (fun i => .single (g i) 1) fun w =>
      line (Q w) (Λ.ρ (inK _ (Q w).τ) () () - 1) (1 - Λ.ρ (inK _ (Q w).φ) () ()))) =
      fun g => f a * app (f ∘ Δ₁) (Sum.elim (fun i => .single (g i) 1) fun w => line (Q w) (X (.inl w)) (-X (.inr w))) := funext fun g => by
    refine (map_mul f _ _).trans (congrArg _ ((map_app f.toRingHom _).trans (congrArg _ (funext (Sum.forall.2 ⟨by simp, fun w => ?_⟩)))))
    simp only [Sum.elim_inr, line, Finsupp.mapRange_add (map_add f.toRingHom), Finsupp.mapRange_single]
    congr 2 <;> simp [kτ, kφ]
  rw [this, app_mul, app_app, app_line]
  generalize num (f ∘ Δ₁) (fun i => (c i).mapRange MvPowerSeries.C (map_zero _)) Q = N at n
  refine (congrArg _ ?_).trans ((coeff_sum_monomials_eq (fun J => u * (f a * N J).map j) J).trans ?_)
  · simp [Finset.mul_sum, mul_assoc]
  · simp [n, RingHom.algebraMap_toAlgebra]; ring

end

theorem exists_chart [Algebra (PadicAlgCl p) B] {θ : Sys K B} (h : θ.NormRel T) (inj : Injective Q) (n : New K T (.image Q .univ))
    (ch : HasChart K T (.image Q .univ)) (h0 : ∀ i, (θ.H (Q i).w).eval 1 = 0) :
    ∃ t : Coords K (σ ⊕ σ), C.IsTame (lev K T (.image Q .univ)) t ∧ IsChartFor t Q ∧
      ∀ J, θ.m (lev K T (.image Q .univ)) (binom t (expo J)) = (-1) ^ Jᶜ.card * ((∏ i ∈ Jᶜ, θ.cof (Q i)) * θ.raw T (J.image Q)) := by
  have mem := fun i => Finset.mem_image_of_mem Q (Finset.mem_univ i)
  have sub := fun J : Finset σ => Finset.image_subset_image (f := Q) J.subset_univ
  obtain ⟨x, hx⟩ := ch.x
  choose y ty y1 y0 using fun i => ch.y _ (mem i)
  have out : ∀ (J : Finset σ), ∀ i ∉ J, (Q i).w ∉ lev K T (J.image Q) := fun J i hi =>
    (n.mono (Finset.insert_subset (mem i) (sub J)) le_rfl).head (mt inj.mem_finset_image.1 hi) le_rfl
  have tx : ∀ (J : Finset σ), ∀ i ∈ J, x (Q i) ∈ Tame K (lev K T (J.image Q)) := fun J i hi =>
    Tame.mono (add_subset_lev (Finset.mem_image_of_mem Q hi)) (hx.tame _ (mem i))
  have tm : ∀ a, Sum.elim (x ∘ Q) y a ∈ Tame K (lev K T (.image Q .univ)) :=
    Sum.forall.2 ⟨fun i => tx _ i (by simp), fun i => Tame.mono subset_lev (ty i)⟩
  obtain ⟨t, et⟩ : ∃ t : Coords K (σ ⊕ σ), ∀ g a, (t g).toAdd a = Sum.elim (x ∘ Q) y a g :=
    ⟨⟨.mk' (fun g => .ofAdd (Sum.elim (x ∘ Q) y · g)) fun a b => congrArg Multiplicative.ofAdd (funext fun i => (tm i).1.1 a b),
      continuous_ofAdd.comp (continuous_pi fun i => (tm i).1.2.1)⟩, fun _ _ => rfl⟩
  refine ⟨t, ⟨fun w hw g hg => funext fun a => (et g a).trans ((tm a).1.2.2 w hw g hg),
    fun w hw g hg => funext fun a => (et g a).trans ((tm a).2 w hw g hg)⟩, fun i => ⟨funext ?_, funext ?_⟩, fun J => ?_⟩
  · rintro (j | j)
    · obtain rfl | ne := eq_or_ne j i
      · simp [et, hx.τ _ (mem j)]
      · simp [et, ne, Homs.τ (tx {j} j (by simp)).1 (n.std _ (mem i)) (out _ i (by simp [ne.symm]))]
    · simp [et, Homs.τ (ty j).1 (n.std _ (mem i)) (n.not_mem _ (mem i))]
  · rintro (j | j)
    · simp [et, hx.φ _ (mem j) _ (mem i)]
    · obtain rfl | ne := eq_or_ne j i
      · simp [et, y1]
      · simp [et, ne, y0 j _ (mem i) (inj.ne ne.symm)]
  have key : ∀ I : Finset σ, Disjoint I J → θ.m (lev K T ((I ∪ J).image Q)) ((∏ i ∈ J, up (x (Q i))) * ∏ i ∈ I, up (y i)) =
      (-1) ^ I.card * ((∏ i ∈ I, θ.cof (Q i)) * θ.raw T (J.image Q)) := fun I => by
    induction I using Finset.induction with
    | empty => simp [h.kuriharaNumber_eq_moment (n.mono (sub J) le_rfl) (by simp [h0]) (hx.mono (sub J) le_rfl), Finset.prod_image inj.injOn]
    | insert i I hi ih =>
      intro d
      rw [Finset.disjoint_insert_left] at d
      rw [Finset.insert_union, Finset.image_insert, lev_insert, lev_add, Finset.prod_insert hi, mul_comm (up (y i)), ← mul_assoc,
        (h.lev _).mul_unram (P := {Q i}) (n.std _ (mem i)) (out _ i (by simp [hi, d.1])) (h0 i) _ (by simp) (Tame.mono subset_lev (ty i)),
        ih d.2, y1]
      · simp [hi]; ring
      exact mul_mem (prod_mem fun j hj => Fn.mem ⟨tx _ j (by simp [hj]), by simp [hx.φ _ (mem j) _ (mem i)]⟩)
        (prod_mem fun j hj => Fn.mem ⟨Tame.mono subset_lev (ty j), by simp [y0 j _ (mem i) (inj.ne (ne_of_mem_of_not_mem hj hi).symm)]⟩)
  rw [← key _ disjoint_compl_left, Finset.union_comm, Finset.union_compl]
  refine congrArg _ (funext fun g => ?_)
  simp only [← map_prod up, ← map_mul up]
  refine congrArg zq ?_
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp only [exponent_inl_eq_ite, exponent_inr_eq_ite, apply_ite, Ring.choose_one_right, Ring.choose_zero_right, Finset.prod_ite_mem_eq]
  simp [et]

end ArtinSoluble.D.ChartCoefficients
