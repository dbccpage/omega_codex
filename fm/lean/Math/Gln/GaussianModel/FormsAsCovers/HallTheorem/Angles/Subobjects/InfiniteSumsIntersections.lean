import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Subobjects.SumIntersectionRanks
import Gln.GaussianModel.Ramanujan.Stability.Straightening.OptimalSubobject

noncomputable section

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing Filter Topology

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {θ b t ε w : ℝ} {X Y Q : D}

variable (σ b t X) in
structure Piece where
  {N Q : D}
  {f : N ⟶ X}
  {g : X ⟶ Q}
  tri : IsTri f g
  below : σ.below t N
  above : σ.above b Q

namespace Piece

theorem bounded (s : ℕ → Piece σ b t X) : σ.Bounded fun n => (s n).N :=
  have ⟨a, h⟩ := σ.exists_above X
  ⟨min a (b + π), _, fun n => ⟨(s n).tri.isExt.above₁ (h.mono (min_le_left ..)) (s n).above (min_le_right ..), (s n).below⟩⟩

variable (σ X) in
theorem exists_gauge (l : b ≤ t) (l' : t < b + π) : ∃ (ρ : Piece σ b t X → ℝ) (c c' : ℝ), (∀ p, c ≤ ρ p ∧ ρ p ≤ c') ∧
    ∀ (p p' : Piece σ b t X) u, u ≫ p'.f = p.f → ρ p ≤ ρ p' ∧ ConeLE σ.mass u (ρ p' - ρ p) := by
  have pos : 0 < cos ((t - b) / 2) := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩
  let ρ (p : Piece σ b t X) := σ.proj ((b + t) / 2) p.N / cos ((t - b) / 2)
  have key (p p' : Piece σ b t X) (u) (e : u ≫ p'.f = p.f) : ρ p ≤ ρ p' ∧ ConeLE σ.mass u (ρ p' - ρ p) := by
    obtain ⟨C, v, s⟩ := IsTri.cone u
    obtain ⟨_, _, s', -⟩ := s.exists_octahedron p'.tri (e ▸ p.tri)
    have w : σ.Between b t C := ⟨s'.isExt.above₁ p.above p'.above, s.isExt.below₃ p.below p'.below⟩
    have : σ.mass C ≤ ρ p' - ρ p := by
      rw [← sub_div, le_div_iff₀ pos, σ.proj_additive _ s.isExt, add_sub_cancel_left]
      exact σ.mass_mul_cos_le w.mono (by angles)
    exact ⟨by linarith [σ.mass_nonneg C], C, v, s, this⟩
  let bot : Piece σ b t X := ⟨σ.isTri b X, (σ.below_lo ..).mono, σ.above_hi ..⟩
  let top : Piece σ b t X := ⟨σ.isTri t X, σ.below_lo .., (σ.above_hi ..).mono⟩
  exact ⟨ρ, ρ bot, ρ top, fun p => ⟨(key bot p _ (p.tri.lift (σ.loι b X) ((σ.below_lo b X).perp p.above le_rfl _)).choose_spec).1,
    (key p top _ (p.below.lift_ι p.f)).1⟩, key⟩

theorem exists_inf (c : σ.Complete σ.mass) (l : b ≤ t) (l' : t < b + π) (s : ℕ → Piece σ b t X) (h : ∀ k, (s (k + 1)).f ≫ (s k).g = 0)
    (big : ∀ k, w ≤ (σ.rankFn θ).r (s k).f) : ∃ (N : D) (n : N ⟶ X), (∀ k, n ≫ (s k).g = 0) ∧ w ≤ (σ.rankFn θ).r n := by
  obtain ⟨ρ, a, _, bd, key⟩ := exists_gauge σ X l l'
  choose u e using fun k => (s k).tri.lift _ (h k)
  have m := Straightening.summable_steps (r := fun n => -ρ (s n)) (c := -a) (fun n => neg_le_neg (key _ _ _ (e n)).1) fun n => neg_le_neg (bd _).1
  obtain ⟨L, i, d, c, -⟩ := c.limit _ u (bounded s) m fun n => (key _ _ _ (e n)).2.mono (by linarith)
  have d (n) : i n ≫ (s n).f = i 0 ≫ (s 0).f := by
    induction n with
    | zero => rfl
    | succ n k => rw [← e, reassoc_of% d, k]
  refine ⟨L, i 0 ≫ (s 0).f, fun k => by rw [← d k, Category.assoc, (s k).tri.zero, comp_zero], le_of_forall_pos_le_add fun ε p => ?_⟩
  obtain ⟨k, h⟩ := (c ε p).exists
  exact (big k).trans (d k ▸ rank_le_of_coneLE h _)

theorem exists_sup (c : σ.Complete σ.mass) (l : b ≤ t) (l' : t < b + π) (s : ℕ → Piece σ b t X) (h : ∀ k, (s k).f ≫ (s (k + 1)).g = 0)
    (big : ∀ k, w ≤ (σ.rankFn θ).r (s k).g) : ∃ (Q : D) (q : X ⟶ Q), (∀ k, (s k).f ≫ q = 0) ∧ w ≤ (σ.rankFn θ).r q := by
  obtain ⟨ρ, _, a, bd, key⟩ := exists_gauge σ X l l'
  choose u e using fun k => (s (k + 1)).tri.lift _ (h k)
  have m := Straightening.summable_steps (r := fun n => ρ (s n)) (fun n => (key _ _ _ (e n)).1) fun n => (bd _).2
  obtain ⟨L, i, -, c, d⟩ := c.colimit _ u (bounded s) m fun n => (key _ _ _ (e n)).2
  obtain ⟨f, d⟩ := d X (fun n => (s n).f) e
  obtain ⟨Q, q, T⟩ := IsTri.cone f
  refine ⟨Q, q, fun k => by rw [← d k, Category.assoc, T.zero, comp_zero], le_of_forall_pos_le_add fun ε p => ?_⟩
  obtain ⟨k, h⟩ := (c ε p).exists
  linarith [big k, d k ▸ rank_le_of_coneLE (θ := θ) h f, (σ.rankFn θ).exact T, (σ.rankFn θ).exact (s k).tri]

theorem exists_meet (p : Piece σ b (θ + π / 2) X) (l : b ≤ θ + π / 2) (q : X ⟶ Q) (h : σ.above b Q) : ∃ p' : Piece σ b (θ + π / 2) X,
    p'.f ≫ p.g = 0 ∧ p'.f ≫ q = 0 ∧ (σ.rankFn θ).r p.f ≤ (σ.rankFn θ).r p'.f + (σ.rankFn θ).r (p.f ≫ q) := by
  obtain ⟨K, k, s⟩ := IsTri.cocone (p.f ≫ q)
  obtain ⟨_, _, s₁⟩ := IsTri.cone (k ≫ p.f)
  obtain ⟨_, _, s₂⟩ := IsTri.cone (σ.loι (θ + π / 2) K ≫ k ≫ p.f)
  obtain ⟨_, _, o₁, -⟩ := s.exists_octahedron p.tri s₁
  obtain ⟨_, _, o₂, -⟩ := (σ.isTri _ K).exists_octahedron s₁ s₂
  refine ⟨⟨s₂, σ.below_lo .., o₂.isExt.above₂ (σ.above_hi ..).mono (o₁.isExt.above₂ h p.above)⟩, by simp [p.tri.zero], by simp [s.zero], ?_⟩
  dsimp only
  rw [rank_lo_comp _]
  linarith [(σ.rankFn θ).sylvester k p.f, (σ.rankFn θ).exact s]

theorem exists_span (l : b ≤ t) (y : Y ⟶ X) (h : σ.below t Y) : ∃ p : Piece σ b t X, y ≫ p.g = 0 ∧
    ∀ {Q} (q : X ⟶ Q), σ.above b Q → y ≫ q = 0 → p.f ≫ q = 0 := by
  obtain ⟨C, g, s⟩ := IsTri.cone y
  obtain ⟨_, f, s'⟩ := IsTri.cocone (g ≫ σ.hiπ b C)
  obtain ⟨_, _, o, -⟩ := s.octahedral_cocone (σ.isTri b C) s'
  refine ⟨⟨s', o.isExt.below₂ h (σ.below_lo ..).mono, σ.above_hi ..⟩, by simp [s.zero_assoc], fun q k z => ?_⟩
  obtain ⟨v, rfl⟩ := s.desc q z
  simpa using s'.zero =≫ k.desc v

end Piece

theorem exists_kernel (c : σ.Complete σ.mass) (l : θ - π / 2 < b) (l' : b ≤ θ + π / 2) {Q : ℕ → D} (q : ∀ k, X ⟶ Q k) (h : ∀ k, σ.above b (Q k))
    {δ : ℕ → ℝ} (pos : ∀ k, 0 ≤ δ k) (near : ∀ k, (σ.rankFn θ).r (biprod.lift (q k) (q (k + 1))) ≤ (σ.rankFn θ).r (q k) + (δ k - δ (k + 1))) :
    ∃ (N : D) (n : N ⟶ X), (∀ k, n ≫ q k = 0) ∧ σ.rk θ X - (σ.rankFn θ).r (q 0) - δ 0 ≤ (σ.rankFn θ).r n := by
  obtain ⟨s, e, k⟩ := Straightening.exists_chain (fun k (p : Piece σ b (θ + π / 2) X) => p.exists_meet l' (q k) (h k))
    ⟨σ.isTri (θ + π / 2) X, σ.below_lo .., (σ.above_hi ..).mono⟩
  have big (j) : σ.rk θ X - (σ.rankFn θ).r (q 0) - δ 0 + δ j ≤ (σ.rankFn θ).r (s (j + 1)).f := by
    induction j with
    | zero =>
      have : (σ.rankFn θ).r (s 0).f = σ.rk θ X := by rw [e]; simpa using rank_lo_comp (σ := σ) (θ := θ) (𝟙 X) le_rfl
      linarith [(k 0).2.2, (σ.rankFn θ).right (s 0).f (q 0)]
    | succ j ih => linarith [(k (j + 1)).2.2, (σ.rankFn θ).le_lift (k j).2.1 (q (j + 1)), near j]
  obtain ⟨N, n, z, w⟩ := Piece.exists_inf (θ := θ) c l' (by angles) (fun j => s (j + 1)) (fun j => (k _).1)
    fun j => (le_add_of_nonneg_right (pos j)).trans (big j)
  refine ⟨N, n, fun j => ?_, w⟩
  obtain ⟨v, rfl⟩ := (s (j + 1)).tri.lift n (z j)
  simp [(k j).2.1]

theorem exists_cokernel (c : σ.Complete σ.mass) (l : θ - π / 2 ≤ t) (l' : t < θ + π / 2) {S : Type} (y : S → (Y ⟶ X)) (h : σ.below t Y)
    (fin : ∀ A : Finset S, ∃ (Q : D) (q : X ⟶ Q), (∀ s ∈ A, y s ≫ q = 0) ∧ w ≤ (σ.rankFn θ).r q) :
    ∃ (Q : D) (q : X ⟶ Q), σ.above (θ - π / 2) Q ∧ (∀ s, y s ≫ q = 0) ∧ w ≤ (σ.rankFn θ).r q := by
  classical
  have ex (A : Finset S) : ∃ p : Piece σ (θ - π / 2) t X, (∀ s ∈ A, y s ≫ p.g = 0) ∧
      ∀ {Q} (q : X ⟶ Q), σ.above (θ - π / 2) Q → (∀ s ∈ A, y s ≫ q = 0) → p.f ≫ q = 0 := by
    obtain ⟨p, a, b⟩ := Piece.exists_span l (biproduct.desc fun s : A => y s) (below.biproduct fun _ => h)
    exact ⟨p, fun s m => by simpa using biproduct.ι _ ⟨s, m⟩ ≫= a, fun q k z => b q k (by ext s; simpa using z s s.2)⟩
  choose p kills least using ex
  have big (A) : w ≤ (σ.rankFn θ).r (p A).g := by
    obtain ⟨Q, q, z, le⟩ := fin A
    have := (σ.rankFn θ).add_le_dim (least A (q ≫ σ.hiπ _ Q) (σ.above_hi ..) fun s m => by simp [reassoc_of% z s m])
    rw [rank_comp_hi _] at this
    linarith [(σ.rankFn θ).exact (p A).tri]
  have sub {A B} (k : A ⊆ B) : (p A).f ≫ (p B).g = 0 := least A _ (p B).above fun s m => kills B s (k m)
  have step {A B} (k : A ⊆ B) {Z} (v : Z ⟶ X) (z : v ≫ (p B).g = 0) :
      (σ.rankFn θ).r (v ≫ (p A).g) + (σ.rankFn θ).r (p B).g ≤ (σ.rankFn θ).r (p A).g := by
    obtain ⟨u, e⟩ := (p A).tri.desc _ (sub k)
    simpa [e, z] using (σ.rankFn θ).frobenius v (p A).g u
  have bdd : BddBelow (Set.range fun A => (σ.rankFn θ).r (p A).g) := ⟨w, Set.forall_mem_range.2 big⟩
  obtain ⟨A, -, hA⟩ := Straightening.exists_chain (R := fun k (A B : Finset S) => A ⊆ B ∧
      ∀ C, (σ.rankFn θ).r (p B).g ≤ (σ.rankFn θ).r (p C).g + 1 / (k + 1)) (fun k A => by
    obtain ⟨B, lt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ A, (σ.rankFn θ).r (p A).g) (Nat.one_div_pos_of_nat (n := k)))
    refine ⟨A ∪ B, Finset.subset_union_left, fun C => ?_⟩
    linarith [ciInf_le bdd C, step (Finset.subset_union_right (s₁ := A) (s₂ := B)) (0 : X ⟶ X) zero_comp,
      (σ.rankFn θ).nonneg ((0 : X ⟶ X) ≫ (p B).g)]) ∅
  obtain ⟨Q, q, z, le⟩ := Piece.exists_sup c l (by angles) (fun k => p (A k)) (fun k => sub (hA k).1) fun k => big _
  refine ⟨_, q ≫ σ.hiπ _ Q, σ.above_hi .., fun s => eq_zero_of_rank h (σ.above_hi ..) l l' (le_of_forall_pos_le_add fun ε pos => ?_),
    by rwa [rank_comp_hi _]⟩
  obtain ⟨k, lt⟩ := exists_nat_one_div_lt pos
  obtain ⟨v, rfl⟩ := (p (A (k + 1))).tri.desc q (z _)
  have := (σ.rankFn θ).left (y s ≫ (p (A (k + 1))).g) (v ≫ σ.hiπ (θ - π / 2) Q)
  simp only [Category.assoc] at this ⊢
  linarith [step (Finset.subset_insert s (A (k + 1))) (y s) (kills _ s (by simp)), (hA k).2 (insert s (A (k + 1)))]

end FormsAsCovers.Hall.Angles
