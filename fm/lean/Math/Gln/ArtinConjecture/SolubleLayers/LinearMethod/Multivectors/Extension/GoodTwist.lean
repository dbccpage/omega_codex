import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.SectionValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.MultilinearMaps
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Chars Function
open Blk (H twist IsSec AvoidsH2Collisions)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A R : Type}
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  [(retr ℂ_[p] C).NeBot]

section One
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]

variable (N R K E) in
structure Spot where
  β : Fin N → Kˣ →ₜ* Rˣ
  T : Chars Kˣ ℂ_[p] → Set E
  forms : Chars Kˣ ℂ_[p] → Set (E →ₗ[ℂ_[p]] R)
  z : ∀ ψ : Chars Kˣ ℂ_[p], (E →ₗ[ℂ_[p]] R) → MultilinearMap R (fun a : Fin N × Fin (half K) => H (twist (β a.1) (.id _) ψ)) R

namespace Spot
variable (P : Spot N R K E) (U : Set (Chars Kˣ ℂ_[p])) (Ψ : Chars Kˣ C) (x : (C → ℂ_[p]) → Chars Kˣ ℂ_[p]) {δ : Fin N → Kˣ →ₜ* Aˣ}

abbrev IsGood (ψ : Chars Kˣ ℂ_[p]) : Prop := Good fun i => twist (P.β i) (.id _) ψ

def Den (g : Chars Kˣ ℂ_[p] → ℂ_[p]) : Prop :=
  Approx U g ∧ ∀ s : ∀ a : Fin N × Fin (half K), TwistSections₂ (P.β a.1), (∀ a, IsSec (monomials Kˣ ℂ_[p]) U (s a)) →
    ∃ (n : ℕ) (r : Fin n → R) (t : Fin n → Chars Kˣ ℂ_[p] → E), (∀ j, Approx U (t j)) ∧
      ∀ ψ ∈ U, Reps (P.T ψ) (P.forms ψ) (fun ℓ => algebraMap ℂ_[p] R (g ψ) * P.z ψ ℓ (s · ψ)) r (t · ψ)

structure Ok : Prop where
  alt : ∀ ψ, P.IsGood ψ → ∀ ℓ ∈ P.forms ψ, ∀ (y : ∀ a : Fin N × Fin (half K), H (twist (P.β a.1) (.id _) ψ)) i j j', j ≠ j' →
    y (i, j) = y (i, j') → P.z ψ ℓ y = 0
  den : ∀ ψ, P.IsGood ψ → ∀ U, Affinoid U → ψ ∈ U → ∃ g, P.Den U g ∧ g ψ ≠ 0

def Adm : Prop := ∃ (g : _) (c : C), P.Den U g ∧ IsScalarLimit (fun ρ => g (x ρ)) c ∧ c ≠ 0

def Gives (y : ∀ a : Fin N × Fin (half K), H (δ a.1)) (c : A) {n : ℕ} (r : Fin n → R) (t : Fin n → (C → ℂ_[p]) → E) : Prop :=
  ∃ (U : _) (s : ∀ a : Fin N × Fin (half K), TwistSections₂ (P.β a.1)) (g : (C → ℂ_[p]) → R), To U Ψ x ∧ P.Adm U x ∧ (∀ a, Val U Ψ (s a) (y a)) ∧
    Lim (fun ρ => algebraMap R A (g ρ)) c ∧
    ∀ᶠ ρ in retr ℂ_[p] C, Reps (P.T (x ρ)) (P.forms (x ρ)) (fun ℓ => g ρ * P.z (x ρ) ℓ (s · (x ρ))) r (t · ρ)

variable {P U Ψ x} [HasQuad K]

theorem good (h : To U Ψ x) (t : ∀ i, IsTw Ψ (P.β i) (δ i)) (g : Good δ) : ∀ᶠ ρ in retr ℂ_[p] C, P.IsGood (x ρ) := by
  obtain ⟨f, c, -, l, ne, k⟩ := h.exists_good t g
  filter_upwards [h.mem, l.norm.eventually_ne (norm_ne_zero_iff.2 ne)] with ρ m n using k _ m (norm_ne_zero_iff.1 n)

theorem Ok.adm (ok : P.Ok) (h : To U Ψ x) (null : Null x U) (t : ∀ i, IsTw Ψ (P.β i) (δ i)) (g : Good δ) : P.Adm U x := by
  obtain ⟨f, c, a, l, ne, k⟩ := h.exists_good t g
  obtain ⟨ψ, m, ne, z⟩ := null f a (mt l.eq_zero_iff.2 ne)
  obtain ⟨g, d, ne⟩ := ok.den ψ (k ψ m ne) U h.aff m
  obtain ⟨c, l⟩ := h.scalar d.1
  exact ⟨g, c, d, l x h, fun e => ne (z g d.1 ((l x h).eq_zero_iff.1 e))⟩

theorem Ok.reps (ok : P.Ok) (hp : p ≠ 2) {ψ} (g : P.IsGood ψ) (y) : ∃ (n : ℕ) (r : Fin n → R) (t : _), Reps (P.T ψ) (P.forms ψ) (P.z ψ · y) r t := by
  obtain ⟨f, d, ne⟩ := ok.den ψ g _ (.singleton ψ) rfl
  choose s hs e using fun a : Fin N × Fin (half K) =>
    (Blk.isFam_twist (.singleton ψ) (P.β a.1) (.id _)).exists_sec hp (Set.mem_singleton ψ) (g.1 a.1).2 (y a)
  obtain ⟨n, r, t, -, h⟩ := d.2 s hs
  refine ⟨n, fun j => (f ψ)⁻¹ • r j, _, (h ψ rfl).1, fun ℓ m => ?_⟩
  have := (h ψ rfl).2 ℓ m
  simp only [e, ← Algebra.smul_def] at this
  simp only [smul_mul_assoc, ← Finset.smul_sum, ← this, inv_smul_smul₀ ne]

end Spot
end One

variable {V : Type} [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {Ψ : ∀ v, Chars (K v)ˣ C} {x : ∀ v, (C → ℂ_[p]) → Chars (K v)ˣ ℂ_[p]}

theorem exists_limit (hp : p ≠ 2) {U : ∀ v, Set (Chars (K v)ˣ ℂ_[p])} {β : ∀ v, (K v)ˣ →ₜ* Rˣ} {δ : ∀ v, (K v)ˣ →ₜ* Aˣ}
    (h : ∀ v, To (U v) (Ψ v) (x v)) (t : ∀ v, IsTw (Ψ v) (β v) (δ v)) (o : ∀ v, AvoidsH2Collisions (δ v))
    (L : ∀ ρ, MultilinearMap R (fun v => H (twist (β v) (.id _) (x v ρ))) A)
    (hL : ∀ s : ∀ v, TwistSections₂ (β v), (∀ v, IsSec (monomials (K v)ˣ ℂ_[p]) (U v) (s v)) → ∃ a, Lim (fun ρ => L ρ fun v => s v _) a) :
    ∃ Z : MultilinearMap A (fun v => H (δ v)) A, ∀ (s : ∀ v, TwistSections₂ (β v)) (y : ∀ v, H (δ v)), (∀ v, Val (U v) (Ψ v) (s v) (y v)) →
      Lim (fun ρ => L ρ fun v => s v _) (Z y) := by
  let X (v) := {a : TwistSections₂ (β v) × H (δ v) // Val (U v) (Ψ v) a.1 a.2}
  choose F hF using fun a : ∀ v, X v => hL _ fun v => (a v).2.isSec
  refine (exists_of_linear (R := A) F (fun v (a : X v) => a.1.2) (fun v => eq_top_mono (Submodule.span_mono ?_) ((h v).span hp (t v) (o v)))
    fun a v => ?_).imp fun Z e s y k => ?_
  · exact fun y ⟨s, k⟩ => ⟨⟨(s, y), k⟩, rfl⟩
  · refine ((h v).exists_linear hp (t v) (o v) (fun ρ => (L ρ).toLinearMap (fun v => (a v).1.1 _) v) fun s k => ?_).imp fun l k b =>
      (hF _).eq (k _ _ b.2) (.of_forall fun ρ => congrArg (L ρ) (funext (apply_update (fun v (a : X v) => a.1.1 (x v ρ)) a v b)))
    refine (hL (update (fun v => (a v).1.1) v s) fun w => ?_).imp fun _ l =>
      l.congr (.of_forall fun ρ => congrArg (L ρ) (funext (apply_update (fun v (s : TwistSections₂ (β v)) => s (x v ρ)) _ v s)))
    rcases eq_or_ne w v with rfl | ne
    · rwa [update_self]
    · rw [update_of_ne ne]; exact (a w).2.isSec
  · have := hF fun v => ⟨(s v, y v), k v⟩
    rwa [← e] at this

variable {E : V → Type} [∀ v, NormedAddCommGroup (E v)] [∀ v, NormedSpace ℂ_[p] (E v)] (P : ∀ v, Spot N R (K v) (E v))

def IsEquivariantAtAllPlaces (ψ : ∀ v, Chars (K v)ˣ ℂ_[p]) (L : MultilinearMap ℂ_[p] E A) : Prop :=
  ∀ t : ∀ v, E v, (∀ v, t v ∈ (P v).T (ψ v)) → ∀ v (l : A →ₗ[R] R), l.restrictScalars ℂ_[p] ∘ₗ L.toLinearMap t v ∈ (P v).forms (ψ v)

variable {P} [Module.Free R A]

set_option maxHeartbeats 800000 in
theorem exists_point (hp : p ≠ 2) (ok : ∀ v, (P v).Ok) (L : (C → ℂ_[p]) → MultilinearMap ℂ_[p] E A) (equi : ∀ ρ, IsEquivariantAtAllPlaces P (x · ρ) (L ρ))
    (hL : ∀ (U : ∀ v, Set (Chars (K v)ˣ ℂ_[p])) (t : ∀ v, Chars (K v)ˣ ℂ_[p] → E v), (∀ v, To (U v) (Ψ v) (x v)) → (∀ v, Approx (U v) (t v)) →
      ∃ a, Lim (fun ρ => L ρ fun v => t v (x v ρ)) a) (δ : Blocks N A K) :
    ∃ Z : Multi δ, Alt Z ∧ ((∀ v i, IsTw (Ψ v) ((P v).β i) (δ v i)) → (∀ v, Good (δ v)) →
      ∀ (y : Position δ) (c : V → A) (n : V → ℕ) (r : ∀ v, Fin (n v) → R) (t : ∀ v, Fin (n v) → (C → ℂ_[p]) → E v),
        (∀ v, (P v).Gives (δ := δ v) (Ψ v) (x v) (fun a => y ⟨v, a⟩) (c v) (r v) (t v)) →
        Lim (fun ρ => ∑ j : ∀ v, Fin (n v), (∏ v, r v (j v)) • L ρ fun v => t v (j v) ρ) ((∏ v, c v) * Z y)) := by
  by_cases h : (∀ v i, IsTw (Ψ v) ((P v).β i) (δ v i)) ∧ (∀ v, Good (δ v)) ∧ ∀ v, ∃ U, To U (Ψ v) (x v) ∧ (P v).Adm U (x v)
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ => rfl, fun a b _ _ _ _ _ k => (h ⟨a, b, fun v => (k v).imp fun _ ⟨_, _, a, b, _⟩ => ⟨a, b⟩⟩).elim⟩
  obtain ⟨tw, gd, h⟩ := h
  choose U₀ h₀ adm₀ using h
  have good := eventually_all.2 fun v => Spot.good (h₀ v) (tw v) (gd v)
  choose! z hz using fun ρ (g : ∀ v, (P v).IsGood (x v ρ)) => exists_transfer (L ρ) (fun v => (P v).T (x v ρ)) (fun v => (P v).forms (x v ρ))
    (fun v => (P v).z (x v ρ)) (equi ρ) fun v => (ok v).reps hp (g v)
  have key (U : ∀ v, Set (Chars (K v)ˣ ℂ_[p])) (h : ∀ v, To (U v) (Ψ v) (x v)) (adm : ∀ v, (P v).Adm (U v) (x v)) :=
    exists_limit (V := Slot N K) (K := fun a => K a.1) hp (fun a => h a.1) (fun a => tw a.1 a.2.1) (fun a => ((gd a.1).1 a.2.1).2) z fun s hs => by
      choose g c den l ne using adm
      choose n r t ht rep using fun v => (den v).2 (fun a => s ⟨v, a⟩) fun a => hs ⟨v, a⟩
      choose a ha using fun j : ∀ v, Fin (n v) => hL U _ h fun v => ht v (j v)
      refine ⟨_, ((Lim.prod .univ fun v => ((l v).inv (ne v)).lim A).mul
        (Lim.sum .univ fun j : ∀ v, Fin (n v) => .mul (.const (algebraMap R A (∏ v, r v (j v)))) (ha j))).congr ?_⟩
      filter_upwards [good, eventually_all.2 fun v => (h v).mem, eventually_all.2 fun v => (l v).norm.eventually_ne (norm_ne_zero_iff.2 (ne v))]
        with ρ gd m ne
      have := (hz ρ gd fun a => s a _).2 _ n r _ fun v => rep v _ (m v)
      simp only [Algebra.smul_def] at this
      rw [← this, ← mul_assoc, map_prod, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun v _ => ?_, one_mul]
      rw [← IsScalarTower.algebraMap_apply, ← map_mul, inv_mul_cancel₀ (norm_ne_zero_iff.1 (ne v)), map_one]
  obtain ⟨Z, hZ⟩ := key U₀ h₀ adm₀
  refine ⟨Z, fun y v i j j' ne e => ?_, fun _ _ y c n r t k => ?_⟩
  · refine alt_of_span Z _ (fun a => (h₀ a.1).span hp (tw a.1 a.2.1) ((gd a.1).1 a.2.1).2) (a := ⟨v, i, j⟩) (b := ⟨v, i, j'⟩) (by simpa)
      .id (fun _ h => h) (fun _ ⟨_, a⟩ _ ⟨_, b⟩ => ⟨_, Val.add a b (h₀ v)⟩) (fun y m e => ?_) y e
    choose! s hs using fun v i (y : H (δ v i)) (h : ∃ s : TwistSections₂ ((P v).β i), Val (U₀ v) (Ψ v) s y) => h
    exact (hZ _ y fun a => hs _ _ _ (m a)).eq (.const 0) (good.mono fun ρ g => (hz ρ g _).1 v fun ℓ m =>
      (ok v).alt _ (g v) ℓ m _ i j j' ne (congrArg (s v i · (x v ρ)) e))
  choose U s g h adm val l rep using k
  obtain ⟨Z', hZ'⟩ := key U h adm
  have un (v) : To (U₀ v ∪ U v) (Ψ v) (x v) := ⟨(h₀ v).aff.union (h v).aff, (h v).lim, (h v).mem.mono fun _ => .inr⟩
  rw [eq_of_span (Z := Z) (Z' := Z') (y := y) _ (fun y m => ?_) fun a => ((un a.1).span hp (tw a.1 a.2.1) ((gd a.1).1 a.2.1).2).ge trivial]
  · refine ((Lim.prod .univ l).mul (hZ' (fun a => s a.1 a.2) y fun a => val a.1 a.2)).congr ?_
    filter_upwards [good, eventually_all.2 rep] with ρ gd rep
    rw [← map_prod, ← Algebra.smul_def]
    exact (hz ρ gd fun a => s a.1 a.2 _).2 _ n r _ rep
  choose s hs using m
  exact (hZ s y fun a => (hs a).mono Set.subset_union_left (un _).aff (h₀ _) (tw _ _)).unique
    (hZ' s y fun a => (hs a).mono Set.subset_union_right (un _).aff (h _) (tw _ _))

end ArtinSoluble.L.Multivectors.MultivectorExtension
