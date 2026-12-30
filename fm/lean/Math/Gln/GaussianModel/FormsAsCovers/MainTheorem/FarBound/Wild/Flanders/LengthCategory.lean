import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

namespace FormsAsCovers.Summit.Far.Wild

open CategoryTheory Limits RamanujanBound

variable {C G : Type*} [Category C] [Abelian C] [SemiLength C] [Linear ℚ C] [AddCommMonoid G] {A B : C} {ε η : ℝ}

theorem exists_pencil (f g : A ⟶ B) (p : 0 < ε) : ∃ n : ℕ, rank f + rank (kernel.ι f ≫ g ≫ cokernel.π f) ≤ rank (n • f + g) + ε := by
  by_contra! h
  have pair := rank_frobenius (kernel.ι f) (biprod.lift f (g ≫ cokernel.π f)) biprod.fst
  have second := rank_comp_le_left (kernel.ι f ≫ biprod.lift f (g ≫ cokernel.π f)) biprod.snd
  rw [biprod.lift_fst, kernel.condition, RamanujanBound.rank_zero] at pair
  rw [Category.assoc, biprod.lift_snd] at second
  have grow (k : ℕ) : ∃ (T : C) (s : T ⟶ A), k * ε ≤ rank s ∧ s ≫ g ≫ cokernel.π f = 0 ∧ ∀ m ≥ k, ∃ e, e ≫ s ≫ (m • f + g) = s ≫ f := by
    induction k with
    | zero => exact ⟨A, 0, by simp, by simp, fun _ _ => ⟨0, by simp⟩⟩
    | succ k ih =>
      obtain ⟨T, s, l, z, e⟩ := ih
      have c : kernel.ι (k • f + g) ≫ g = -(k • kernel.ι (k • f + g) ≫ f) := eq_neg_of_add_eq_zero_right <| by
        rw [← Preadditive.comp_nsmul, ← Preadditive.comp_add, kernel.condition]
      refine ⟨_, biprod.desc (kernel.ι (k • f + g)) s, ?_, by ext <;> simp [z, reassoc_of% c], fun m lt => ?_⟩
      · obtain ⟨u, e⟩ := e k le_rfl
        have a := rank_frobenius biprod.inl (biprod.desc (kernel.ι (k • f + g)) s) (k • f + g)
        have b := rank_comp_le_right (u ≫ biprod.inr) (biprod.desc (kernel.ι (k • f + g)) s ≫ (k • f + g))
        have d := rank_sylvester s (biprod.lift f (g ≫ cokernel.π f))
        rw [biprod.inl_desc, biprod.inl_desc_assoc, kernel.condition, RamanujanBound.rank_zero, rank_of_mono (kernel.ι _)] at a
        rw [Category.assoc, biprod.inr_desc_assoc, e] at b
        rw [show s ≫ biprod.lift f (g ≫ cokernel.π f) = (s ≫ f) ≫ biprod.inl by ext <;> simp [z], rank_comp_mono] at d
        push_cast
        linarith [len_kernel (k • f + g), h k]
      obtain ⟨u, e⟩ := e m (by omega)
      refine ⟨biprod.map (((m : ℚ) - k)⁻¹ • 𝟙 _) u, biprod.hom_ext' _ _ ?_ (by rw [biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.inr_desc_assoc, e])⟩
      rw [biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.inl_desc_assoc, Linear.smul_comp, Category.id_comp,
        inv_smul_eq_iff₀ (sub_ne_zero.2 (mod_cast (Nat.lt_of_succ_le lt).ne')), Preadditive.comp_add, c, Preadditive.comp_nsmul, sub_smul,
        Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, sub_eq_add_neg]
  obtain ⟨k, l⟩ := exists_nat_gt (len A / ε)
  obtain ⟨_, s, le, -⟩ := grow k
  exact ((div_lt_iff₀ p).1 l).not_ge (le.trans (rank_le_tgt s))

theorem exists_greatest (f : G →+ (A ⟶ B)) (p : 0 < ε) : ∃ a, ∀ b, rank (kernel.ι (f a) ≫ f b ≫ cokernel.π (f a)) ≤ ε := by
  obtain ⟨a, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ a, rank (f a)) (half_pos p))
  refine ⟨a, fun b => ?_⟩
  obtain ⟨n, k⟩ := exists_pencil (f a) (f b) (half_pos p)
  have := le_ciSup (f := fun a => rank (f a)) ⟨len A, Set.forall_mem_range.2 fun _ => rank_le_src _⟩ (n • a + b)
  rw [map_add, map_nsmul] at this
  linarith

variable (A B) in
structure Corner where
  {K Q : C}
  k : K ⟶ A
  q : B ⟶ Q
  [mono : Mono k]
  [epi : Epi q]

attribute [instance] Corner.mono Corner.epi

namespace Corner

def IsLarge (c : Corner A B) (η : ℝ) : Prop := len A ≤ len c.K + η ∧ len B ≤ len c.Q + η

def Within (c e : Corner A B) : Prop := (∃ u, u ≫ e.k = c.k) ∧ ∃ v, e.q ≫ v = c.q

theorem exists_within (f : G →+ (A ⟶ B)) {e : Corner A B} {x : ℝ} (h : e.IsLarge x) (l : ∀ b, rank (e.k ≫ f b ≫ e.q) ≤ η) (p : 0 < ε) :
    ∃ c : Corner A B, c.Within e ∧ c.IsLarge (x + η) ∧ ∀ b, rank (c.k ≫ f b ≫ c.q) ≤ ε := by
  obtain ⟨a, k⟩ := exists_greatest (.mk' (fun b => e.k ≫ f b ≫ e.q) (by simp)) p
  refine ⟨⟨kernel.ι (e.k ≫ f a ≫ e.q) ≫ e.k, e.q ≫ cokernel.π (e.k ≫ f a ≫ e.q)⟩, ⟨⟨_, rfl⟩, _, rfl⟩, ⟨?_, ?_⟩, fun b => le_of_eq_of_le ?_ (k b)⟩
  · linarith [h.1, l a, len_kernel (e.k ≫ f a ≫ e.q)]
  · linarith [h.2, l a, len_cokernel (e.k ≫ f a ≫ e.q)]
  · change _ = rank (kernel.ι (e.k ≫ f a ≫ e.q) ≫ (e.k ≫ f b ≫ e.q) ≫ cokernel.π (e.k ≫ f a ≫ e.q))
    simp only [Category.assoc]

theorem exists_chain (f : G →+ (A ⟶ B)) (l : ∀ b, rank (f b) ≤ η) (p : 0 < ε) :
    ∃ c : ℕ → Corner A B, ∀ n, (c (n + 1)).Within (c n) ∧ (c n).IsLarge (η + ε) ∧ ∀ b, rank ((c n).k ≫ f b ≫ (c n).q) ≤ ε / 2 ^ (n + 1) := by
  let S (n : ℕ) := {c : Corner A B // c.IsLarge (η + ε - ε / 2 ^ n) ∧ ∀ b, rank (c.k ≫ f b ≫ c.q) ≤ ε / 2 ^ (n + 1)}
  obtain ⟨c, -, first⟩ := exists_within (e := ⟨𝟙 A, 𝟙 B⟩) (x := 0) (η := η) f (by simp [IsLarge]) (by simpa using l) (half_pos p)
  have step n (e : S n) : ∃ c : S (n + 1), c.1.Within e.1 := by
    obtain ⟨c, w, large, small⟩ := exists_within (ε := ε / 2 ^ (n + 1 + 1)) f e.2.1 e.2.2 (by positivity)
    exact ⟨⟨c, by convert large using 1; ring, small⟩, w⟩
  choose next within using step
  let s : ∀ n, S n := Nat.rec ⟨c, by simpa using first⟩ next
  refine ⟨fun n => (s n).1, fun n => ⟨within n (s n), ?_, (s n).2.2⟩⟩
  have : 0 < ε / 2 ^ n := by positivity
  exact ⟨by linarith [(s n).2.1.1], by linarith [(s n).2.1.2]⟩

end Corner

end FormsAsCovers.Summit.Far.Wild
