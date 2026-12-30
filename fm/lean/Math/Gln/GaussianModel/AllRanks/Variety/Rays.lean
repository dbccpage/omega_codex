import Gln.GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function MulOpposite
open scoped Pointwise

variable {K K₁ K₂ F F' G : Type} [OpField K] [OpField K₁] [OpField K₂] [OpField F] [OpField F'] [OpField G] {Λ μ μ' δ : ℝ} {e e' : ℕ}

theorem one_le_excess [Consts K F] {V : Set F} (m : 1 ∈ V) (l : Λ ≤ 1) : 1 ≤ excess K Λ V ∅ := le_trans (b := excess K 1 {(1 : F)} ∅) (le_excess fun y r p h => by
  refine sub_le_iff_le_add.1 ((ENNReal.ofReal_le_ofReal_iff p).1 (le_trans ?_ (one_mul r ▸ h)))
  rw [Rk_span]
  refine le_iInf₂ fun a m => ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _)
  obtain ⟨c, e⟩ : y ∣ emb K F a := by simpa using m
  simpa [← e] using rank_mul_le_left y c) (excess_mono l (by simpa) subset_rfl)

theorem apart_tens {a b c d : F} (h : a ⫫ c) (k : b ⫫ d) : ev a * od b ⫫ ev c * od d := by
  have m J {a b : F} : a ⫫ b → move J a ⫫ move J b := fun ⟨_, x, y⟩ =>
    (lies_move J x).apart (lies_move J y) (disjoint_image_of_injective J.injective disjoint_compl_right)
  exact mul_apart (mul_apart (m _ h.symm) (evenEmbedding_apart_oddEmbedding ..).symm).symm (mul_apart (evenEmbedding_apart_oddEmbedding ..) (m _ k.symm)).symm

theorem tens_mul (A B C D : Set F) : tens (A * B) (C * D) = tens A C * tens B D := by
  simp only [tens_eq, ← image2_mul]; exact image2_image2_image2_comm fun _ _ _ _ => by simpa using (commute_evenEmbedding_oddEmbedding ..).mul_mul_mul_comm ..

theorem Ray.subset_prod [Consts K F] (R : Ray K F e μ δ) {L : List (ℕ × ℕ)} (n : L.Nodup) : (L.map R.V).prod ⊆ R.prod := fun _ m => ⟨L, n, m⟩

theorem Ray.prod_subset [Consts K F] (R : Ray K F e μ δ) {L : List (ℕ × ℕ)} (h : ∀ k, R.V k ≠ 1 → k ∈ L) : R.prod ⊆ (L.map R.V).prod := by
  classical
  rintro z ⟨M, n, m⟩
  obtain ⟨N, p, s⟩ := (n.filter (R.V · ≠ 1)).subperm (l₂ := L) fun k m => h k (by simpa using (List.mem_filter.1 m).2)
  refine (s.map R.V).prod_le_prod (by simp +contextual [eq_comm, R.one_mem]) ?_
  rw [← (p.symm.map R.V).prod_eq' (List.Pairwise.map _ (fun k l (n : k ≠ l) => image2_congr (fun a i b j => (R.apart n a i b j).commute) |>.trans (image2_swap ..)) (n.filter _))]
  convert m using 1; clear * -
  induction M with
  | nil => rfl
  | cons k M i => by_cases e : R.V k = 1 <;> simp [e, ← i]

theorem Ray.exists_tens [Consts K₁ F] [Consts K₂ F'] [Consts K G] (R : Ray K₁ F e μ (δ / 3)) (R' : Ray K₂ F' e' μ' (δ / 3)) (ι : F →ₒ G) (ι' : F' →ₒ G)
    (z : 0 < μ) (z' : 0 < μ') (p : 0 < δ) (h : ∀ {V V'} {Λ Λ' t : ℝ}, V.Finite → V'.Finite → 0 < Λ → 0 < Λ' → t ∈ Ioo 0 1 →
      excess K₁ Λ V ∅ ≤ excess K (t * (Λ * Λ')) (tens (ι '' V) (ι' '' V')) ∅ + (1 - excess K₂ Λ' V' ∅) / (1 - t)) :
    ∃ W : Ray K G (e + e') (max 1 (μ * μ' / 2)) δ, W.prod ⊆ tens (ι '' R.prod) (ι' '' R'.prod) := by
  have one k : 1 ∈ tens (ι '' R.V k) (ι' '' R'.V k) := mem_tens.2 ⟨_, ⟨1, R.one_mem k, rfl⟩, _, ⟨1, R'.one_mem k, rfl⟩, by simp⟩
  let W : Ray K G (e + e') (max 1 (μ * μ' / 2)) δ := ⟨_, one, fun k => finite_tens ((R.finite k).image _) ((R'.finite k).image _),
    (R.trivial.union R'.trivial).subset fun k => by contrapose; simp +contextual [tens, singleton_one], fun k k' n => by
      simp only [tens_eq, forall_mem_image2, forall_mem_image]
      intro a i b j c u f v
      exact apart_tens (ι.toNHom.apart (ι.toNHom.apart (R.apart n a i c u).symm).symm) (ι'.toNHom.apart (ι'.toNHom.apart (R'.apart n b j f v).symm).symm),
    fun {l k} i => by
      obtain c | c := max_choice 1 (μ * μ' / 2) <;> rw [c]
      · exact (sub_le_self _ (by positivity)).trans (one_le_excess (one _) (div_le_self zero_le_one (one_le_pow₀ one_le_two)))
      have := (R.rich i).trans (h (Λ' := μ' / 2 ^ (e' * l)) (t := 1 / 2) (R.finite _) (R'.finite (l, k)) (by positivity) (by positivity) (by norm_num))
      grw [← R'.rich i] at this
      exact le_of_eq_of_le (by ring) ((sub_le_iff_le_add.2 this).trans_eq (by congr 1; ring))⟩
  have le : W.prod ⊆ tens (ι '' R.prod) (ι' '' R'.prod) := fun z ⟨L, n, m⟩ => by
    refine tens_mono (image_mono (R.subset_prod n)) (image_mono (R'.subset_prod n)) ?_
    convert m; clear * -
    induction L with
    | nil => simp [tens, singleton_one]
    | cons k L i => simp only [List.map_cons, List.prod_cons, image_mul, tens_mul, i, W]
  exact ⟨W, le⟩

end Grand.Variety
