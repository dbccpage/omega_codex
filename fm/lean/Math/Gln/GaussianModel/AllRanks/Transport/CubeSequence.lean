import Gln.GaussianModel.AllRanks.Transport.CubeFaces

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Filter Function
open Variety (late ev od)
open scoped Pointwise

attribute [local irreducible] spread

variable {K E Γ ι 𝔟 : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [AddCommMonoid Γ] [Finite ι] {dim s : ℕ} (X : Variety K E dim) (Δ : Γ →+ (Val E → ℝ))
  {D : Val E → ℝ} {Box : Set Γ} {L : Lin} [Tensor L] [Complete L] [Products L]

def IsSection (a : Term (ℕ → X.F) (Γ × (Fin s → ℕ))) : Prop := Tendsto (fun n => {a.f n}) late (X.sections (Δ a.l.1))

def terms (H : Finset (Term (ℕ → X.F) (Γ × (Fin s → ℕ)))) (n : ℕ) : Finset (Term X.F (Γ × (Fin s → ℕ))) := H.image fun a => ⟨a.f n, a.l⟩

theorem isSection_one (w : Fin s → ℕ) : IsSection X Δ ⟨1, 0, w⟩ := fun _ h => Eventually.of_forall (f := late.1) fun _ => X.one_mem_sections (map_zero Δ ▸ h)

theorem eventually_within {H} (h : ∀ a ∈ H, IsSection (s := s) X Δ a) (k : ℕ) (le : ∀ l ∈ Box, Δ l ≤ D) {𝒮} (mem : 𝒮 ∈ X.sections D) :
    ∀ᶠ n in late, ∃ N ∈ 𝒮, ∃ d, Within Box (shape (terms X H n) ^ k) N d := by
  classical
  obtain ⟨P, sec, l⟩ : ∃ P, (∀ a ∈ P, IsSection (s := s) X Δ a) ∧ ∀ n, shape (terms X H n) ^ k ≤ shape (terms X P n) := by
    induction k with
    | zero => exact ⟨{⟨1, 0, 0⟩}, by simp [isSection_one], fun _ => one_le_shape (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))⟩
    | succ k ih =>
      obtain ⟨P, sec, l⟩ := ih
      refine ⟨.image₂ (fun a b => ⟨fun n => ev (a.f n) * od (b.f n), a.l + b.l⟩) P H, Finset.forall_mem_image₂.2 fun a m b n => ?_, fun n =>
        (mul_le_mul' (l n) le_rfl).trans (Term.Fits.of_subset (Finset.forall_mem_image₂.2 (Finset.forall_mem_image.2 <| Finset.forall_mem_image.2 fun a p =>
          Finset.forall_mem_image.2 <| Finset.forall_mem_image.2 fun b q => Finset.mem_image.2 ⟨_, Finset.mem_image₂_of_mem p q, rfl⟩)))⟩
      simpa [IsSection, comp_def, Variety.tens] using X.tendsto_tens.comp ((sec a m).prodMk (h b n))
  obtain ⟨𝒰, u, union⟩ := exists_unions X P mem
  obtain ⟨d, deg⟩ := Finite.exists_le fun p : P × Fin s => p.1.1.l.2 p.2
  have (a : P) : ∀ᶠ n in late, {f | f = a.1.f n ∧ a.1.l.1 ∈ Box} ∈ 𝒰 := by
    by_cases m : a.1.l.1 ∈ Box
    · simpa [m] using (sec a a.2).eventually_mem (X.sections_mono (le _ m) u)
    · exact ((X.tendsto_pad D).eventually (eventually_part X u)).mono fun _ h => h 1 _ (by simp [m])
  exact (eventually_all.2 this).mono fun n h => ⟨_, union _ h, d, _, l n, Finset.forall_mem_image.2 fun a m k =>
    ⟨Set.mem_iUnion.2 ⟨⟨a, m⟩, rfl, k⟩, fun i => deg (⟨a, m⟩, i)⟩⟩

structure Stages {𝒢 : Space K X.F L s} (ℓ : Labels Γ 𝒢) (B : 𝔟 → Set Γ) (M : 𝔟 → L.Sub ι) (η : ℕ → ℝ) where
  I : Type
  𝒰 : Ultrafilter I
  t : I → ℕ
  g : I → Laurent.Sym
  𝒯 : I → Bool → Finset (Set Γ)
  𝒟 : I → Finset (Finset (Term X.F (Γ × (Fin s → ℕ))) × ℕ)
  n : ℕ
  C : ∀ k, Cube ℓ B M η (𝒯 k) (𝒟 k) s n
  tendsto : Tendsto t 𝒰 late
  mem : ∀ A, ∀ᶠ k in 𝒰, A ∈ 𝒯 k true
  leak : ∀ a A A', IsSection X Δ a → (∀ l ∈ A, a.l.1 + l ∈ A') → ∀ ε > 0, ∀ᶠ k in 𝒰, ∀ j κ,
    imageDefectLeak (fun b => ℓ.act ((C k).Θ (update κ j b)) ⟨g k • a.f (t k), a.l⟩) ((C k).𝒳 j κ A) ((C k).𝒳 j κ A') ≤ ε

variable {𝒢 : Space K X.F L s} {ℓ : Labels Γ 𝒢} {B : 𝔟 → Set Γ} {M : 𝔟 → L.Sub ι} {η : ℕ → ℝ}

theorem nonempty_stages (le : ∀ l ∈ Box, Δ l ≤ D) {𝒯₀ n}
    (h : ∀ᶠ N in X.sections D, ∀ 𝒯 𝒟 d, (∀ x ∈ 𝒟, 1 ∈ Prod.fst x) → Within Box (cost 𝒟) N d → Nonempty (Cube ℓ B M η (cond · 𝒯 𝒯₀) 𝒟 s n)) :
    Nonempty (Stages X Δ ℓ B M η) := by
  classical
  let I := Finset (Term (ℕ → X.F) (Γ × (Fin s → ℕ))) × Finset (Set Γ) × Finset (Set ℕ) × ℕ
  have (k : I) : ∃ (t : ℕ) (g : Laurent.Sym) (𝒟 : _) (C : Cube ℓ B M η (cond · k.2.1 𝒯₀) 𝒟 s n), (∀ A ∈ k.2.2.1, A ∈ late → t ∈ A) ∧
      ∀ a ∈ k.1, ∀ A ∈ k.2.1, ∀ A' ∈ k.2.1, IsSection X Δ a → (∀ l ∈ A, a.l.1 + l ∈ A') → ∀ j κ,
        imageDefectLeak (fun b => ℓ.act (C.Θ (update κ j b)) ⟨g • a.f t, a.l⟩) (C.𝒳 j κ A) (C.𝒳 j κ A') ≤ 1 / (k.2.2.2 + 1) := by
    obtain ⟨H, 𝒯, S, k⟩ := k
    let P := insert ⟨1, 0, 0⟩ (H.filter (IsSection X Δ))
    obtain ⟨t, ⟨N, cube, d, wide⟩, mem⟩ := ((eventually_within X Δ (H := P) (by simp [P, isSection_one]) (4 * 𝒯.card * (k + 1) + 1) le h).and
      (S.eventually_all.2 fun A _ => eventually_imp_distrib_left.2 fun m : A ∈ late => m)).exists
    obtain ⟨C⟩ := cube 𝒯 {(terms X P t, 4 * 𝒯.card * (k + 1))} d (fun x m => Finset.mem_singleton.1 m ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_self ..))
      (by rwa [cost, Finset.prod_singleton])
    have := away_neBot (terms X P t).finite_toSet
    obtain ⟨g, h⟩ := (eventually_all.2 fun j : Fin s => eventually_all.2 fun κ => C.smooth j j.2 κ true _ (Finset.mem_singleton_self _)).exists
    refine ⟨t, g, _, C, mem, fun a m A p A' q sec sub j κ => le_trans (excess_mono₃ (Lin.Map.image_le_iff.2 fun x mem => Lin.Map.mem_preimage.2 ?_) le_rfl)
      ((h j κ A p A' q).trans ?_)⟩
    · exact mem_spread (ρ := fun t b => ℓ.act (C.Θ (update κ j b)) (g • t)) (f := ⟨a.f t, a.l⟩) ⟨Finset.mem_image_of_mem _ (by simp [P, m, sec]), sub⟩ mem
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; simp
  choose t g 𝒟 C mem leak using this
  have ge (k : I) : ∀ᶠ j in Ultrafilter.of (atTop : Filter I), k ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop k)
  refine ⟨I, .of atTop, t, g, _, 𝒟, n, C, fun A m => (ge (∅, ∅, {A}, 0)).mono fun k l => mem k A (l.2.2.1 (by simp)) m,
    fun A => (ge (∅, {A}, ∅, 0)).mono fun k l => l.2.1 (by simp), fun a A A' sec sub ε pos => ?_⟩
  obtain ⟨m, small⟩ := exists_nat_one_div_lt pos
  exact (ge ({a}, {A, A'}, ∅, m)).mono fun k l j κ =>
    (leak k a (l.1 (by simp)) A (l.2.1 (by simp)) A' (l.2.1 (by simp)) sec sub j κ).trans ((Nat.one_div_le_one_div l.2.2.2).trans small.le)

variable {X Δ} in
theorem Stages.exists_const (S : Stages X Δ ℓ B M η) : ∃ T ρ, ∀ᶠ k in S.𝒰, (S.C k).T = T ∧ (S.C k).ρ = ρ :=
  let ⟨_, _, h⟩ := (Ultrafilter.eventually_exists_mem_iff (f := S.𝒰) (P := fun p k => (S.C k).T = p.1 ∧ (S.C k).ρ = p.2)
    (Set.finite_Iic (fun (_ : Fin s) (_ : Bool) => Finset.Icc 1 S.n, fun _ : Fin s => S.n))).1
      (.of_forall fun k => ⟨(_, _), ⟨fun j b => (((S.C k).roots j j.2).2.2 b).1, fun j => ((S.C k).roots j j.2).1⟩, rfl, rfl⟩)
  ⟨_, _, h⟩

end Grand.Transport
