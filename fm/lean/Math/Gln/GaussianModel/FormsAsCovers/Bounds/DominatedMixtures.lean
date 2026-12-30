import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.EigenvalueGenerators

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Hall Grand Grand.Variety
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength)
open QuaternionForms (NRing lies_mul lies_add lies_one lies_zero)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K 𝔄 B ι κ : Type} [OpField K] [NRing 𝔄] [Ring B] [Fintype ι] [Fintype κ] {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C']
  {X T : C} {X' : C'} {S : Set Site} {D : ℝ}

section ring
variable (ρ : B →+* End X) (a : ι → B) (b : Matrix κ ι B)

theorem exists_comp_solved (v : ι → (T ⟶ X)) (h : ∀ j, ∑ i, v i ≫ act ρ (b j i) = 0) : ∃ t, t ≫ solved ρ a b = ∑ i, v i ≫ act ρ (a i) :=
  ⟨kernel.lift _ (biproduct.lift v) (biproduct.hom_ext _ _ fun j => by simpa [mat, biproduct.lift_desc] using h j), by simp [solved, biproduct.lift_desc]⟩

theorem exists_solved_eq : ∃ v : ι → (kernel (mat ρ b) ⟶ X), (∀ j, ∑ i, v i ≫ act ρ (b j i) = 0) ∧ solved ρ a b = ∑ i, v i ≫ act ρ (a i) := by
  obtain ⟨v, e⟩ : ∃ v, kernel.ι (mat ρ b) = biproduct.lift v := ⟨fun i => kernel.ι _ ≫ biproduct.π _ i, by ext; simp⟩
  refine ⟨v, fun j => ?_, by rw [solved, e, biproduct.lift_desc]⟩
  have := kernel.condition (mat ρ b) =≫ biproduct.π _ j
  rw [e] at this
  simpa [mat, biproduct.lift_desc] using this

variable [SemiLength C]

theorem rank_solved_cons (z : B) : rank (solved ρ (Option.elim · z a) (.of fun j i => i.elim 0 (b j))) =
    rank (solved ρ a b) + rank (act ρ z ≫ cokernel.π (solved ρ a b)) := by
  rw [← rank_desc]
  apply le_antisymm
  · obtain ⟨v, h, e⟩ := exists_solved_eq ρ (Option.elim · z a) (.of fun j i => i.elim 0 (b j))
    obtain ⟨t, k⟩ := exists_comp_solved ρ a b (v ∘ some) (by simpa using h)
    convert RamanujanBound.rank_comp_le_right (biprod.lift t (v none)) _
    simp [e, k, add_comm]
  · obtain ⟨v, h, e⟩ := exists_solved_eq ρ a b
    obtain ⟨t, k⟩ := exists_comp_solved ρ (Option.elim · z a) (.of fun j i => i.elim 0 (b j)) (Option.elim · biprod.snd (biprod.fst ≫ v ·))
      (by simp [← Preadditive.comp_sum, h])
    convert RamanujanBound.rank_comp_le_right t _
    rw [k, biprod.desc_eq, e]; simp [Preadditive.comp_sum, add_comm]

theorem exists_quotient_eq (s : HasSpectators B) {e : B} (idem : e * e = e) : ∃ (u k : B) (n : ℕ), ∀ ρ : B →+* End X,
    rank (act ρ e ≫ cokernel.π (solved ρ a b)) = n * (size (ρ u) - size (ρ (u * (1 - k * e)))) := by
  classical
  let A (z) : Matrix (Option κ) (Option ι) B := .of fun j i => j.elim (i.elim z a) fun j => i.elim 0 (b j)
  obtain ⟨E, mul, sum, c⟩ := s (Option ι ⊕ Option κ) fun p : Bool × _ × _ => A (cond p.1 e 0) p.2.1 p.2.2
  refine ⟨∑ i, ∑ j, E (.inr j) (.inl i) * A e j i, E (.inl none) (.inl none), Fintype.card (Option ι ⊕ Option κ), fun ρ => ?_⟩
  have key (p : Bool) := rank_mat_eq ρ mul sum .inl .inr (A (cond p e 0)) fun k l j i => c k l (p, j, i)
  have cons (z) : rank (mat ρ (A z)) - _ = _ := (rank_solved ρ _ _).symm.trans (rank_solved_cons ρ a b z)
  have this (i j) : E (.inr j) (.inl i) * A e j i * (1 - E (.inl none) (.inl none) * e) = E (.inr j) (.inl i) * A 0 j i := by
    rw [mul_sub, Commute.mul_mul_mul_comm (b := A e j i) (c _ _ (true, j, i)), mul]
    cases i <;> cases j <;> simp [A, idem]
  simp only [Finset.sum_mul, this]
  rw [mul_sub]
  refine .trans ?_ (congrArg₂ (· - ·) (key true) (key false))
  have z := cons 0
  rw [map_zero, zero_comp, RamanujanBound.rank_zero] at z
  dsimp only [cond]; linarith [cons e]

theorem rank_quotient_row (e p q r : B) : rank (act ρ e ≫ cokernel.π (solved ρ ![1, 0, 0] !![p, -q, -r])) =
    rank (act ρ e ≫ act ρ p ≫ cokernel.π (biprod.desc (act ρ q) (act ρ r))) := by
  have w : solved ρ ![1, 0, 0] !![p, -q, -r] ≫ act ρ p ≫ cokernel.π (biprod.desc (act ρ q) (act ρ r)) = 0 := by
    obtain ⟨v, h, e⟩ := exists_solved_eq ρ ![1, 0, 0] !![p, -q, -r]
    have : v 0 ≫ act ρ p = biprod.lift (v 1) (v 2) ≫ biprod.desc (act ρ q) (act ρ r) := by
      simpa [Fin.sum_univ_three, ← sub_eq_add_neg, sub_sub, sub_eq_zero] using h 0
    rw [show solved ρ _ _ = v 0 from e.trans (by simp [Fin.sum_univ_three]), reassoc_of% this, cokernel.condition, comp_zero]
  have ex : (ShortComplex.mk _ _ w).Exact := (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A x z => by
    obtain ⟨A', π, o, y, h⟩ := (ShortComplex.exact_cokernel (biprod.desc (act ρ q) (act ρ r))).exact_up_to_refinements (x ≫ act ρ p) (by simpa using z)
    obtain ⟨t, k⟩ := exists_comp_solved ρ ![1, 0, 0] !![p, -q, -r] ![π ≫ x, y ≫ biprod.fst, y ≫ biprod.snd] fun j => by
      dsimp only at h; simp [Fin.sum_univ_three, h, biprod.desc_eq]
    exact ⟨A', π, o, t, .symm (k.trans (by simp [Fin.sum_univ_three]))⟩
  have := ex.mono_cokernelDesc
  rw [← RamanujanBound.rank_comp_mono (act ρ e ≫ cokernel.π _) (cokernel.desc _ _ w), Category.assoc, cokernel.π_desc]

end ring

variable [SemiLength C] [SemiLength C']

theorem meet_le (x y s t : End X) : size (x * s) + size (y * t) + row x y ≤ size x + size y + row (x * s) (y * t) := by
  have key (x y t : End X) : size (y * t) + row x y ≤ size y + row x (y * t) := by
    have := RamanujanBound.rank_frobenius t.asHom y.asHom (cokernel.π x.asHom)
    rw [← Category.assoc] at this
    simp only [row, rank_desc]
    change size (y * t) + _ ≤ size y + rank ((y * t).asHom ≫ _) at this
    linarith
  linarith [key x y t, key (y * t) x s, row_comm x (y * t), row_comm (x * s) (y * t)]

theorem rank_mod_row (w e k a : End X) : rank (e.asHom ≫ (w * k).asHom ≫ cokernel.π (biprod.desc (w * (1 - k * e)).asHom (w * a).asHom)) =
    size w - row (w * (1 - k * e)) (w * a) := by
  obtain ⟨d, h, z⟩ : ∃ d, biprod.desc (w * (1 - k * e)).asHom (w * a).asHom = d ≫ w.asHom ∧ biprod.inl ≫ d = 𝟙 X - e.asHom ≫ k.asHom :=
    ⟨biprod.desc (1 - k * e).asHom a.asHom, by apply biprod.hom_ext' <;> simp only [biprod.inl_desc, biprod.inr_desc, ← Category.assoc] <;> rfl,
      biprod.inl_desc ..⟩
  have zero := biprod.inl ≫= cokernel.condition (d ≫ w.asHom)
  rw [Category.assoc, reassoc_of% z, comp_zero, Preadditive.sub_comp, sub_eq_zero, Category.id_comp, Category.assoc, ← Category.assoc k.asHom] at zero
  have : Epi (biprod.desc d (𝟙 X)) := epi_of_epi_fac (biprod.inr_desc ..)
  have x := rank_desc (d ≫ w.asHom) w.asHom
  rw [show biprod.desc (d ≫ w.asHom) w.asHom = biprod.desc d (𝟙 X) ≫ w.asHom by apply biprod.hom_ext' <;> simp, RamanujanBound.rank_epi_comp, zero] at x
  rw [row, h]; exact eq_sub_of_add_eq' x.symm

variable {ρ : 𝔄 →+* End X} {ρ' : 𝔄 →+* End X'}

theorem IsMixture.row_eq (h : IsMixture ρ) {x a u f : 𝔄} (ox : Lies Sᶜ x) (oa : Lies Sᶜ a) (ou : Lies S u) (of : Lies S f) :
    size (ρ x * ρ u) - row (ρ x * ρ u * ρ f) (ρ x * ρ u * ρ a) = part ρ x a (ρ u) - part ρ x a (ρ u * ρ f) := by
  have e := rightExact_iff.1 (h.exactOff (lies_mul ou of) (lies_mul ox oa)).2
  have c := (h.exactOff (lies_mul ou of) ox).1
  have ua := (h.exactOff ou oa).1
  simp only [map_mul] at e c
  have p := meet_le (ρ x * ρ a) (ρ u * ρ f) (ρ u) (ρ x)
  have q := meet_le (ρ x * ρ u * ρ f) (ρ x * ρ u * ρ a) (ρ a) (ρ f)
  have self (z : End X) : row z z = size z := by rw [row, rank_desc, cokernel.condition, RamanujanBound.rank_zero, add_zero]; rfl
  rw [c.eq, row_comm (ρ x * ρ a * ρ u)] at p
  rw [(h.exactOff of oa).1.right_comm, self] at q
  simp only [part, ← mul_assoc, ua.right_comm] at *
  linarith

theorem IsMixture.sum_nonneg (h : IsMixture ρ) (h' : IsMixture ρ') (W : Words K 𝔄) (D0 : 0 < D) (dom : ∀ x a, part ρ x a 1 ≤ D * part ρ' x a 1)
    (w : κ → 𝔄) (c : κ → ℝ) (s : S.Countable) (ow : ∀ k, Lies S (w k))
    (pos : ∀ x a, Lies Sᶜ x → Lies Sᶜ a → 0 ≤ ∑ k, c k * part ρ' x a (ρ' (w k))) : 0 ≤ ∑ k, c k * size (ρ (w k)) := by
  let P := {x : 𝔄 // Lies Sᶜ x} × {x : 𝔄 // Lies Sᶜ x}
  let o : P := (⟨1, lies_one⟩, ⟨0, lies_zero⟩)
  have le {w} (k : ExactOff ρ S w) (p : P) : |part ρ p.1 p.2 w / D| ≤ part ρ' p.1 p.2 1 := by
    rw [abs_div, abs_of_pos D0, div_le_iff₀' D0]; refine le_trans ?_ (dom ..)
    rw [← k.rank_piece p.1.2 p.2.2, ← h.rank_piece p.1.2 p.2.2, abs_of_nonneg (RamanujanBound.rank_nonneg _)]; exact RamanujanBound.rank_comp_le_right ..
  have sum {f : κ → ℝ} {m} (l : ∀ k, |f k| ≤ m) : -∑ k, c k * f k ≤ (∑ k, |c k|) * m := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun k _ => (neg_le_abs _).trans (by grw [abs_mul, l])
  have top (w) : size w = part ρ o.1 o.2 w := by
    simp only [o, part, map_one, map_zero, one_mul, zero_mul]; exact (sub_eq_self.2 RamanujanBound.rank_zero).symm
  suffices -∑ k, c k * (part ρ o.1 o.2 (ρ (w k)) / D) ≤ 0 by
    simpa only [top, neg_nonpos, ← mul_div_assoc, ← Finset.sum_div, le_div_iff₀ D0, zero_mul] using this
  have m0 (p) := (abs_nonneg _).trans (le h.exactOff_one p)
  have bdd (p) := sum fun k => le (h.exactOff (ow k)) p
  obtain z | big := (m0 o).eq_or_lt
  · simpa only [← z, mul_zero] using bdd o
  rw [← zero_mul (part ρ' o.1 o.2 1), ← div_le_iff₀ big]
  refine le_of_forall_pos_le_add fun δ δ0 => ?_
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt δ0 (∑ k, |c k| + 1)
  obtain ⟨⟨⟨x, ox⟩, a, oa⟩, p0, bad, even⟩ := exists_even (ι := Unit) m0 bdd (fun _ => le h.exactOff_one) big ε0
  dsimp only at p0 bad even
  have key (k) : |part ρ x a (ρ (w k)) / D / part ρ' x a 1 - part ρ' x a (ρ' (w k)) / part ρ' x a 1 * (part ρ x a 1 / D / part ρ' x a 1)| ≤ ε := by
    have d := (lies_prod (x := x) (y := a) |>.2 ⟨ox, oa⟩).apart (ow k) disjoint_compl_left
    obtain ⟨U, u, i, j⟩ := d.symm.exists_countable
    obtain ⟨g, fix, oz⟩ : ∃ g : GaussianFoundations.Laurent.Sym, g • (x, a) = (x, a) ∧ Lies Sᶜ (g • w k) := by
      obtain ⟨A, dA, oA⟩ := (i.apart j disjoint_compl_left).exists_frame
      obtain ⟨g', l⟩ := exists_smul_off A (s.union u)
      obtain ⟨g, fix, e⟩ := Frame.exists_perm₁ dA (l.apart j (disjoint_compl_left.mono_right Set.subset_union_right))
      refine ⟨g, fix, ((oA.image g).mono ?_).mono (Set.compl_subset_compl.2 (Set.subset_union_left (t := U)))⟩
      rw [← Set.range_comp]; exact Frame.lies_iff.1 (e ▸ l)
    have dz := prod_apart.1 (fix ▸ d.smul g : (x, a) ⫫ g • w k)
    obtain ⟨E, u, oE, dE⟩ := W.exists_units Bool s (x, a, g • w k)
    have cut {w} := h.part_cut (w := w) u oE dE ox oa oz dz.1 dz.2
    have := even (⟨_, lies_mul ox oz⟩, ⟨a, oa⟩) (⟨_, lies_mul (oE true true) ox⟩, ⟨_, lies_add (lies_mul (oE true true) oa) (lies_mul (oE true false) oz)⟩)
      (h'.part_cut u oE dE ox oa oz dz.1 dz.2 h'.exactOff_one)
      (by rw [mul_neg, ← neg_add, neg_inj, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by rw [cut (h.exactOff (ow k))]; ring) (fun _ => by rw [cut h.exactOff_one]; ring) ()
    rw [← h.part_smul (y := w k) fix, ← h'.part_smul (y := w k) fix]
    simpa only [part, map_mul, mul_one, (commute_map ρ dz.2).right_comm, (commute_map ρ' dz.2).right_comm] using this
  have up := sum key
  have : 0 ≤ part ρ x a 1 := h.rank_piece ox oa ▸ RamanujanBound.rank_nonneg _
  have low := mul_nonneg (div_nonneg (pos x a ox oa) p0.le) (by positivity : 0 ≤ part ρ x a 1 / D / part ρ' x a 1)
  simp only [mul_sub, Finset.sum_sub_distrib] at up
  simp only [Finset.sum_div, Finset.sum_mul, mul_div_assoc, mul_assoc] at low
  conv_rhs at bad => simp only [neg_div, Finset.sum_div, mul_div_assoc]
  linarith

variable {E V : Type} [AddCommGroup E] [Module ℚ E] {Y : Pads K E} {W : Words K 𝔄} {deg : V → Val E → ℝ} {M M' : Letter Y W S deg} {v : V}

theorem Letter.Dominates.of_le (h : M.Dominates ρ' M' v) (mix : IsMixture ρ) (mix' : IsMixture ρ')
    (le : ∀ x y, rank (Hall.act ρ x) - rank (Hall.act ρ (x * y)) ≤ D * (rank (Hall.act ρ' x) - rank (Hall.act ρ' (x * y)))) : M.Dominates ρ M' v := by
  intro ι κ _ _ a b
  have one : 1 ∈ Y.𝒜 (deg v - deg v) := fun _ _ m => by simpa using m
  let e : M.natural M' := ⟨(M.one v, M'.one v), Subring.subset_closure (.inr ⟨1, v, v, 1, one, fun _ _ => rfl, by simp [Letter.one]⟩)⟩
  have idem (M : Letter Y W S deg) : M.one v * M.one v = M.one v := by simpa [Letter.one] using M.act_mul one one
  have sp : HasSpectators (M.natural M') := fun μ _ _ _ ι _ z => by
    obtain ⟨E, u, o, d⟩ := W.exists_units μ M.countable fun i => (z i).1
    refine ⟨fun k l => ⟨(E k l, E k l), Subring.subset_closure (.inl ⟨rfl, o k l⟩)⟩, fun i j k l => ?_, ?_, fun k l i => ?_⟩
    · split_ifs <;> ext <;> simp [u.mul, *]
    · ext <;> simp [Prod.fst_sum, Prod.snd_sum, u.sum]
    · obtain ⟨U, _, x, y⟩ := (d k l).exists_countable
      have := prod_apart.1 ((x.apply i).apart y disjoint_compl_left)
      exact Subtype.ext (Prod.ext (NRing.commute this.1) (NRing.commute this.2))
  obtain ⟨u, k, n, eq⟩ := exists_quotient_eq (X := X) a b sp (e := e) (Subtype.ext (Prod.ext (idem M) (idem M')))
  refine (eq (ρ.comp ((RingHom.snd 𝔄 𝔄).comp (M.natural M').subtype))).trans_le
    (le_trans (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg) (eq (ρ.comp ((RingHom.fst 𝔄 𝔄).comp (M.natural M').subtype))).ge)
  obtain ⟨T, t, o⟩ := exists_lies (u.1, (1 - k * e).1)
  obtain ⟨⟨u₁, u₂⟩, f₁, f₂⟩ := (lies_prod.1 (o.mono (Set.subset_union_left (t := S)))).imp lies_prod.1 lies_prod.1
  have := mix.sum_nonneg mix' W (D := max D 1) (by positivity) (fun x a => ?_) ![u.1.1, u.1.1 * (1 - k * e).1.1, u.1.2, u.1.2 * (1 - k * e).1.2]
    ![1, -1, -1, 1] (t.union M.countable) (by intro i; fin_cases i; exacts [u₁, lies_mul u₁ f₁, u₂, lies_mul u₂ f₂]) fun x a ox oa => ?_
  · simp only [Fin.sum_univ_four, Matrix.cons_val] at this
    change size (ρ u.1.2) - size (ρ (u.1.2 * (1 - k * e).1.2)) ≤ size (ρ u.1.1) - size (ρ (u.1.1 * (1 - k * e).1.1))
    linarith
  · simp only [part, mul_one, ← map_mul]
    exact (le x a).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.2 (by rw [← act_comp]; exact RamanujanBound.rank_comp_le_right ..)))
  have sub := Set.compl_subset_compl.2 (Set.subset_union_right (s := T) (t := S))
  let x' : M.natural M' := ⟨(x, x), Subring.subset_closure (.inl ⟨rfl, ox.mono sub⟩)⟩
  let a' : M.natural M' := ⟨(a, a), Subring.subset_closure (.inl ⟨rfl, oa.mono sub⟩)⟩
  have key (φ : M.natural M' →+* 𝔄) (hx : φ x' = x) (ha : φ a' = a) (ou : Lies (T ∪ S) (φ u)) (of : Lies (T ∪ S) (φ (1 - k * e))) :
      rank (Hall.act (ρ'.comp φ) e ≫ cokernel.π (solved (ρ'.comp φ) ![1, 0, 0] !![x' * u * k, -(x' * u * (1 - k * e)), -(x' * u * a')])) =
        part ρ' x a (ρ' (φ u)) - part ρ' x a (ρ' (φ u * φ (1 - k * e))) := by
    have := rank_mod_row (ρ'.comp φ (x' * u)) (ρ'.comp φ e) (ρ'.comp φ k) (ρ'.comp φ a')
    rw [← map_mul, ← map_mul, ← (ρ'.comp φ).map_one, ← map_sub, ← map_mul, ← map_mul] at this
    rw [rank_quotient_row, ρ'.map_mul, ← mix'.row_eq ox oa ou of]
    exact this.trans (by simp only [RingHom.comp_apply, map_mul, hx, ha])
  have := (key ((RingHom.snd 𝔄 𝔄).comp (M.natural M').subtype) rfl rfl u₂ f₂).ge.trans
    ((h _ _).trans (key ((RingHom.fst 𝔄 𝔄).comp (M.natural M').subtype) rfl rfl u₁ f₁).le)
  change part ρ' x a (ρ' u.1.2) - part ρ' x a (ρ' (u.1.2 * (1 - k * e).1.2)) ≤ part ρ' x a (ρ' u.1.1) - part ρ' x a (ρ' (u.1.1 * (1 - k * e).1.1)) at this
  simp only [Fin.sum_univ_four, Matrix.cons_val]; linarith

end FormsAsCovers.Bound.Field
