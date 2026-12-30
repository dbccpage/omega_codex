import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart

noncomputable section

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing MeasureTheory

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {N X Q Y Z : D} {n : N ⟶ X} {q : X ⟶ Q}

namespace RankFn

variable (F : RankFn D)

theorem le_of_left {f : X ⟶ Y} {g : X ⟶ Z} (w : Y ⟶ Z) (e : f ≫ w = g := by simp) : F.r g ≤ F.r f := e ▸ F.left f w

theorem le_of_right {f : Y ⟶ X} {g : Z ⟶ X} (w : Z ⟶ Y) (e : w ≫ f = g := by simp) : F.r g ≤ F.r f := e ▸ F.right w f

theorem add_le_dim (h : n ≫ q = 0) : F.r n + F.r q ≤ F.dim X := by simpa [h] using F.sylvester n q

theorem of_fac (t : IsTri n q) {v : X ⟶ Y} (w : Y ⟶ Q) (e : v ≫ w = q) : F.r v = F.r q + F.r (n ≫ v) := by
  have := F.frobenius n v w
  rw [e, t.zero, F.zero] at this
  linarith [F.sylvester n v, F.exact t]

theorem of_fac' (t : IsTri n q) {v : Y ⟶ X} (w : N ⟶ Y) (e : w ≫ v = n) : F.r v = F.r n + F.r (v ≫ q) := by
  have := F.frobenius w v q
  rw [reassoc_of% e, e, t.zero, F.zero] at this
  linarith [F.sylvester v q, F.exact t]

theorem lift (t : IsTri n q) (u : X ⟶ Y) : F.r (biprod.lift q u) = F.r q + F.r (n ≫ u) := by
  rw [F.of_fac t biprod.fst (biprod.lift_fst q u)]
  exact congrArg _ (le_antisymm (F.le_of_left biprod.inr (by ext <;> simp [t.zero])) (F.le_of_left biprod.snd))

theorem desc (t : IsTri n q) (u : Y ⟶ X) : F.r (biprod.desc n u) = F.r n + F.r (u ≫ q) := by
  rw [F.of_fac' t biprod.inl (biprod.inl_desc n u)]
  exact congrArg _ (le_antisymm (F.le_of_right biprod.snd (by ext <;> simp [t.zero])) (F.le_of_right biprod.inr))

theorem le_lift (h : n ≫ q = 0) (u : X ⟶ Y) : F.r q + F.r (n ≫ u) ≤ F.r (biprod.lift q u) := by
  obtain ⟨_, k, t⟩ := IsTri.cocone q
  obtain ⟨v, rfl⟩ := t.lift n h
  simpa [F.lift t] using F.right v _

end RankFn

variable [IsTriangulated D] (σ : Stability D) {θ a b η ε : ℝ}

theorem arch_le {t : ℝ} (p : 0 ≤ η) (h : π / 2 - η ≤ |t|) : Stability.arch t ≤ η := by
  obtain l | l := le_total (π / 2) |t|
  · rwa [Stability.arch_of_ge l]
  · rw [Stability.arch, min_eq_left l, ← sin_pi_div_two_sub]
    linarith [sin_le (sub_nonneg.2 l)]

theorem rk_le_of_above (h : σ.above a X) (p : 0 ≤ η) (l : θ + π / 2 - η ≤ a := by angles) : σ.rk θ X ≤ η * σ.mass X :=
  (integral_mono_ae (σ.integrable (by fun_prop) X) (integrable_const η)
    ((σ.ae_of_above h).mono fun t k => arch_le p (le_abs.2 (.inl (by linarith))))).trans (by simp [mul_comm])

theorem rk_le_of_below (h : σ.below a X) (p : 0 ≤ η) (l : a ≤ θ - π / 2 + η := by angles) : σ.rk θ X ≤ η * σ.mass X :=
  (integral_mono_ae (σ.integrable (by fun_prop) X) (integrable_const η)
    ((σ.ae_of_below h).mono fun t k => arch_le p (le_abs.2 (.inr (by linarith))))).trans (by simp [mul_comm])

variable {σ}

theorem rank_le_of_coneLE (h : ConeLE σ.mass n ε) (v : X ⟶ Y) : (σ.rankFn θ).r v ≤ (σ.rankFn θ).r (n ≫ v) + ε := by
  obtain ⟨C, g, t, l⟩ := h
  linarith [(σ.rankFn θ).sylvester n v, (σ.rankFn θ).exact t, (σ.rankFn θ).le_tgt g, dim_rankFn σ θ C, σ.rk_le_mass θ C]

theorem rank_comp_hi (q : X ⟶ Q) (l : a ≤ θ - π / 2 := by angles) : (σ.rankFn θ).r (q ≫ σ.hiπ a Q) = (σ.rankFn θ).r q :=
  RankFn.comp_inj _ _ (RankFn.inj _ (σ.isTri a Q) (by rw [dim_rankFn]; exact σ.rk_of_below (σ.below_lo a Q)))

theorem rank_lo_comp (n : N ⟶ X) (l : θ + π / 2 ≤ a := by angles) : (σ.rankFn θ).r (σ.loι a N ≫ n) = (σ.rankFn θ).r n :=
  RankFn.onto_comp _ (RankFn.onto _ (σ.isTri a N) (by rw [dim_rankFn]; exact σ.rk_of_above (σ.above_hi a N))) _

theorem exists_factor (θ : ℝ) (u : N ⟶ Q) (h : σ.below a N) (k : σ.above b Q) (l₁ : θ - π / 2 ≤ a := by angles) (l₂ : a ≤ θ + π / 2 := by angles)
    (l₃ : θ - π / 2 ≤ b := by angles) (l₄ : b ≤ θ + π / 2 := by angles) :
    ∃ (I : D) (p : N ⟶ I) (i : I ⟶ Q), p ≫ i = u ∧ σ.Between b a I ∧ σ.proj θ I = (σ.rankFn θ).r u := by
  obtain ⟨C, g, t⟩ := IsTri.cone u
  obtain ⟨I, p, i, rfl, w, s, _, s'⟩ := exists_image (θ := θ - π / 2) t h.mono k.mono
  refine ⟨I, p, i, rfl, ⟨s.isExt.above₁ k (σ.above_hi ..), s'.isExt.below₂ h (σ.below_lo ..).mono⟩, ?_⟩
  rw [RankFn.onto_comp _ (rank_of_below s' (σ.below_lo ..)), rank_of_above s (σ.above_hi ..), dim_rankFn, σ.rk_eq_proj w.mono]

theorem eq_zero_of_rank {u : N ⟶ Q} (h : σ.below a N) (k : σ.above (θ - π / 2) Q) (l : θ - π / 2 ≤ a) (l' : a < θ + π / 2)
    (z : (σ.rankFn θ).r u ≤ 0) : u = 0 := by
  obtain ⟨I, p, i, rfl, w, e⟩ := exists_factor θ u h k
  have : IsZero I := by_contra fun n => (σ.proj_pos w n).not_ge (e ▸ z)
  simp [this.eq_of_src i 0]

end FormsAsCovers.Hall.Angles
