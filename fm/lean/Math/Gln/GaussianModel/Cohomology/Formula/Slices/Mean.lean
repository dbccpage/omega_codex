import Gln.GaussianModel.Cohomology.Formula.GenericMaps

namespace GaussianCohomology.Formula.Slices
open GaussianFoundations GaussianFoundations.Laurent Filter
open FormsAsCovers.Hall (wild wild_commute)
variable {R N J : Type} [OpField R] [Ring N] {ρ : R →+* N} {S S' T D : Set Site} {z : J → R} {e f g : R} {A A' C C' U V W : Submodule N N}

abbrev allWords (ρ : R →+* N) (S : Set Site) (z : J → R) : Subring N := words (ρ ∘ z) (off ρ S)

theorem off_anti (l : D ⊆ S) : off ρ S ≤ off ρ D := fun _ m => let ⟨T, c, d, w⟩ := mem_off.1 m; mem_off.2 ⟨T, c, d.mono_left l, w⟩
theorem wild_le_off (c : T.Countable) (d : Disjoint S T) : wild ρ T ≤ off ρ S := fun _ w => mem_off.2 ⟨T, c, d, w⟩
theorem commute_off {w} (m : w ∈ off ρ D) (l : Lies D e) : Commute (ρ e) w := let ⟨_, _, d, w⟩ := mem_off.1 m; wild_commute w l d.symm
theorem keeps_off (h : Definable (off ρ D) U) (l : Lies D e) : ρ e ∈ keeping U := h.keeps fun _ m => (commute_off m l).symm
theorem lies_one_sub (l : Lies D e) : Lies D (1 - e) := (lying R D).sub_mem (one_mem _) l
theorem allWords_le_off (l : Lies Dᶜ z) (s : D ⊆ S) : allWords ρ S z ≤ off ρ D := words_le (fun j => act_mem_off (l.apply j)) (off_anti s)

variable (S z) in
def homRing : Subring R := (lying R S ⊓ .centralizer (.range z)).copy {f | IsHom S z f} <| Set.ext fun _ =>
  ⟨fun h => ⟨h.lies, Set.forall_mem_range.2 h.commute⟩, fun h => ⟨h.1, fun j => h.2 _ ⟨j, rfl⟩⟩⟩

theorem _root_.GaussianCohomology.Formula.IsHom.enlarge (h : IsHom S z f) (l : S ⊆ S') : IsHom S' z f := ⟨h.lies.mono l, h.commute⟩

theorem sup_img_idem {e : N} (k : e ∈ keeping U) : img U e ⊔ img U (1 - e) = U :=
  le_antisymm (sup_le (mem_keeping.1 k) (mem_keeping.1 (sub_mem (one_mem _) k))) (by simpa using img_add_le (U := U) (f := e) (g := 1 - e))

theorem img_comm {e f : N} (c : Commute e f) : img (img U e) f = img (img U f) e := by rw [img_img, img_img, c.eq]

variable [Norm N] [Neumann N]

theorem dim_img_off (h : Definable (off ρ D) U) (l : Lies D e) : rdim N (img U (ρ e)) = ‖e‖ * rdim N U := by
  obtain ⟨T, c, d⟩ := Site.exists_large (h.eventually (C := fun T => wild ρ (T \ D)) fun _ m => m)
  exact (d.lying le_rfl).dim_img (c.mono Set.sdiff_subset) (l.mono fun _ m n => n.2 m)

theorem relDim_img_img_eq_norm_mul (a : Definable (off ρ D) A) (c : Definable (off ρ D) C) (l : Lies D e) : exc (img A (ρ e)) (img C (ρ e)) = ‖e‖ * exc A C := by
  rw [exc, ← img_sup, dim_img_off c l, dim_img_off (a.sup c) l, exc, mul_sub]

def mean (e : N) (A A' : Submodule N N) : Submodule N N := img A e ⊔ img A' (1 - e)

theorem dim_mean (a : Definable (off ρ D) A) (a' : Definable (off ρ D) A') (l : Lies D e) (i : e * e = e) :
    rdim N (mean (ρ e) A A') = ‖e‖ * rdim N A + (1 - ‖e‖) * rdim N A' := by
  have : img A (ρ e) ⊓ img A' (ρ (1 - e)) = ⊥ := bot_unique <| by
    rintro _ ⟨⟨u, -, rfl⟩, v, -, (h : v * _ = u * _)⟩
    simpa [mul_assoc, sub_mul, ← map_mul, i] using congr($h.symm * ρ e)
  rw [← rank_one_sub i, ← dim_img_off a l, ← dim_img_off a' (lies_one_sub l), ← dim_modular, this, map_sub, map_one]
  simp [mean]

theorem relDim_mean (a : Definable (off ρ D) A) (a' : Definable (off ρ D) A') (c : Definable (off ρ D) C) (c' : Definable (off ρ D) C') (l : Lies D e) (i : e * e = e) :
    exc (mean (ρ e) A A') (mean (ρ e) C C') = ‖e‖ * exc A C + (1 - ‖e‖) * exc A' C' := by
  have : mean (ρ e) A A' ⊔ mean (ρ e) C C' = mean (ρ e) (A ⊔ C) (A' ⊔ C') := by simp only [mean, img_sup]; exact sup_sup_sup_comm ..
  unfold exc; rw [this, dim_mean (a.sup c) (a'.sup c') l i, dim_mean c c' l i]; ring

variable (R) in
theorem exists_idem_off (t : T.Countable) {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) : ∃ (e : R) (D : Set Site), e * e = e ∧ ‖e‖ = r ∧ D.Countable ∧ Disjoint T D ∧ Lies D e := by
  obtain ⟨e, i, n, l⟩ := exists_fresh_idem R t a b
  obtain ⟨D, s, c, l⟩ := l.exists_countable
  exact ⟨e, D, i, n, c, Set.subset_compl_iff_disjoint_left.1 s, l⟩

variable (S z) in
def IsRanks (r : R → ℝ) : Prop := ∃ (N : Type) (_ : Ring N) (_ : Norm N) (_ : Neumann N) (ρ : R →+* N) (U V : Submodule N N),
  Definable (allWords ρ S z) U ∧ Definable (allWords ρ S z) V ∧ r = fun f => exc (img U (ρ f)) V

theorem isRanks (u : Definable (allWords ρ S z) U) (v : Definable (allWords ρ S z) V) : IsRanks S z fun f => exc (img U (ρ f)) V := ⟨N, _, _, _, ρ, U, V, u, v, rfl⟩

theorem IsRanks.anti {r} (h : IsRanks S' z r) (l : S ⊆ S') : IsRanks S z r := by
  obtain ⟨N, _, _, _, ρ, U, V, u, v, rfl⟩ := h
  exact isRanks (u.mono (words_mono (off_anti l))) (v.mono (words_mono (off_anti l)))

theorem exists_mix (c : S.Countable) (lies : Lies S z) (t : T.Countable) (d : Disjoint S T) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∃ S' ⊇ S, S'.Countable ∧ Disjoint S' T ∧ ∀ {f g}, IsHom S z f → IsHom S z g → ∃ h, IsHom S' z h ∧ (f * f = f → g * g = g → h * h = h) ∧
      ∀ r, IsRanks S' z r → r h = s * r f + (1 - s) * r g := by
  obtain ⟨e, D, i, rfl, cD, dD, l⟩ := exists_idem_off R (c.union t) s0 s1
  rw [Set.disjoint_union_left] at dD
  refine ⟨S ∪ D, Set.subset_union_left, c.union cD, d.union_left dD.2.symm, fun {f g} hf hg => ?_⟩
  have he : e ∈ homRing (S ∪ D) z := ⟨l.mono Set.subset_union_right, fun j => ((lies.apply j).apart l dD.1).commute⟩
  have cf := (hf.lies.apart l dD.1).commute
  have cg := (hg.lies.apart (lies_one_sub l) dD.1).commute
  have p : e * (f * e + g * (1 - e)) = f * e := by rw [cf.eq, cg.eq]; simp [mul_add, ← mul_assoc, mul_sub, i]
  have q : (1 - e) * (f * e + g * (1 - e)) = g * (1 - e) := by rw [sub_mul, p]; simp
  refine ⟨f * e + g * (1 - e), (homRing ..).add_mem (mul_mem (hf.enlarge Set.subset_union_left) he) (mul_mem (hg.enlarge Set.subset_union_left) (sub_mem (one_mem _) he)),
    fun a b => by rw [add_mul, mul_assoc, mul_assoc, p, q, ← mul_assoc, ← mul_assoc, a, b], ?_⟩
  rintro _ ⟨N, _, _, _, ρ, U, V, u, v, rfl⟩
  have le := allWords_le_off (ρ := ρ) (S := S ∪ D) (lies.mono dD.1.subset_compl_right) Set.subset_union_right
  have k {f} (h : IsHom S z f) := (u.mono le).img (act_mem_off (h.lies.mono dD.1.subset_compl_right))
  refine Eq.trans (congrArg₂ _ ?_ (sup_img_idem (keeps_off (v.mono le) l)).symm) (relDim_mean (k hf) (k hg) (v.mono le) (v.mono le) l i)
  have sub {e} (l : Lies D e) (h) : img U (ρ (e * h)) ≤ img U (ρ h) := by rw [map_mul, ← img_img]; exact img_mono (mem_keeping.1 (keeps_off (u.mono le) l))
  rw [mean, img_img, img_img, ← ρ.map_one, ← map_sub, ← map_mul, ← map_mul]
  exact le_antisymm (by rw [map_add]; exact img_add_le) (sup_le (le_of_eq_of_le (by rw [p]) (sub l _)) (le_of_eq_of_le (by rw [q]) (sub (lies_one_sub l) _)))

variable (S z) in
inductive IsGain (weight : Prop) : ((R → ℝ) → ℝ) → Prop
  | single (a : ℝ) {f} : IsHom S z f → (weight ∨ 0 < a → f * f = f) → IsGain weight fun r => a * r f
  | add {μ ν} : IsGain weight μ → IsGain weight ν → IsGain weight fun r => μ r + ν r

variable (S z) in
abbrev IsWeight := IsGain S z True

namespace IsGain
variable {μ ν : (R → ℝ) → ℝ} {P : Prop}

theorem dim (h : IsHom S z f) (i : f * f = f) : IsGain S z P fun r => r f := by simpa using single 1 h fun _ => i

theorem mul (h : IsWeight S z ν) (a : ℝ) : IsGain S z P fun r => a * ν r := by
  induction h with
  | single b h i => simpa only [mul_assoc] using single (a * b) h fun _ => i (.inl trivial)
  | add _ _ p q => simpa only [mul_add] using p.add q

theorem sub (h : IsGain S z P μ) (k : IsWeight S z ν) : IsGain S z P fun r => μ r - ν r := by simpa [sub_eq_add_neg] using h.add (k.mul (-1))

theorem sum {ι : Type} {s : Finset ι} {ν : ι → (R → ℝ) → ℝ} (h : ∀ i ∈ s, IsGain S z P (ν i)) : IsGain S z P fun r => ∑ i ∈ s, ν i r := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => add) (by simpa using! single (weight := P) 0 (homRing S z).zero_mem (by simp)) h

theorem exists_gain (h : IsGain S z P ν) (c : S.Countable) (lies : Lies S z) (t : T.Countable) (d : Disjoint S T) :
    ∀ᶠ M : ℝ in atTop, ∃ S' ⊇ S, S'.Countable ∧ Disjoint S' T ∧ ∃ x f, IsHom S' z x ∧ IsHom S' z f ∧ x * x = x ∧ (P → f * f = f) ∧
      ∀ r, IsRanks S' z r → ν r = M * (r x - r f) := by
  induction h with
  | single a h i =>
    filter_upwards [eventually_gt_atTop |a|] with M big
    have pos := (abs_nonneg a).trans_lt big
    obtain ⟨S', l, c', d', mix⟩ := exists_mix (s := |a| / M) c lies t d (by positivity) (div_le_one_of_le₀ big.le pos.le)
    obtain ⟨g, hg, j, e⟩ := mix h (homRing S z).zero_mem
    have zero {r} : IsRanks S' z r → r 0 = 0 := by rintro ⟨N, _, _, _, ρ, U, V, -, -, rfl⟩; simp
    refine ⟨S', l, c', d', ?_⟩
    rcases lt_or_ge 0 a with p | p
    · exact ⟨g, 0, hg, (homRing ..).zero_mem, j (i (.inr p)) (by simp), by simp, fun r k => by rw [e r k, zero k, abs_of_pos p]; field_simp; ring⟩
    · exact ⟨0, g, (homRing ..).zero_mem, hg, by simp, fun p => j (i (.inl p)) (by simp), fun r k => by rw [e r k, zero k, abs_of_nonpos p]; field_simp; ring⟩
  | add _ _ p q =>
    filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually (p.and q)] with M ⟨⟨S₁, l₁, c₁, d₁, x₁, f₁, a₁, b₁, i₁, j₁, e₁⟩, S₂, _, c₂, d₂, x₂, f₂, a₂, b₂, i₂, j₂, e₂⟩
    have u : S₁ ⊆ S₁ ∪ S₂ := Set.subset_union_left
    have v : S₂ ⊆ S₁ ∪ S₂ := Set.subset_union_right
    obtain ⟨S', l, c', d', mix⟩ := exists_mix (s := 1 / 2) (c₁.union c₂) (lies.mono (l₁.trans u)) t (d₁.union_left d₂) (by norm_num) (by norm_num)
    obtain ⟨x, hx, i, ex⟩ := mix (a₁.enlarge u) (a₂.enlarge v)
    obtain ⟨f, hf, j, ef⟩ := mix (b₁.enlarge u) (b₂.enlarge v)
    refine ⟨S', (l₁.trans u).trans l, c', d', x, f, hx, hf, i i₁ i₂, fun p => j (j₁ p) (j₂ p), fun r k => ?_⟩
    rw [e₁ r (k.anti (u.trans l)), e₂ r (k.anti (v.trans l)), ex r k, ef r k, id]; ring

end IsGain
end GaussianCohomology.Formula.Slices
