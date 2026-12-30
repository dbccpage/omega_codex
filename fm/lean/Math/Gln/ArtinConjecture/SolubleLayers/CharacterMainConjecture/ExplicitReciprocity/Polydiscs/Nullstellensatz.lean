import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Nullstellensatz.PerfectoidPolydisc
noncomputable section
namespace ArtinSoluble.C.Rec.Disc
open Null IsLocalRing Filter Topology IsUltrametricDist
variable {p : ℕ} [Fact p.Prime] {ι σ X : Type} [Fintype ι] [Fintype σ] {D : Disc p ι X}

theorem _root_.ArtinSoluble.C.Rec.Null.exists_gens {A : Type} [CommRing A] (P : Subring A) {S : Set A} {I : Ideal A} {N : ℕ}
    (hN : .span S ^ N ≤ I) (fg : I.FG) (hS : S ⊆ P) (h : ∀ a, ∃ b ∈ P, a - b ∈ Ideal.span S ^ N) :
    ∃ s : Finset A, (∀ a ∈ s, a ∈ P) ∧ I = .span s := by
  let j := P.subtype
  have e1 : ((Ideal.span S).comap j).map j = .span S := Ideal.map_comap_le.antisymm <| Ideal.span_le.2 fun a ha =>
    Ideal.mem_map_of_mem j (x := ⟨a, hS ha⟩) (Ideal.mem_comap.2 (Ideal.subset_span ha))
  have e2 : .span S ^ N ≤ (I.comap j).map j := by
    rw [← e1, ← Ideal.map_pow] at hN ⊢; exact Ideal.map_mono (Ideal.le_comap_of_map_le hN)
  have e3 : (I.comap j).map j = I := Ideal.map_comap_le.antisymm fun a ha => by
    obtain ⟨b, h1, h2⟩ := h a
    exact (Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem j (I := I.comap j) (x := ⟨b, h1⟩)
      ((Submodule.sub_mem_iff_right I ha).1 (hN h2)))).1 (e2 h2)
  obtain ⟨s, hs, e4⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (show ((I.comap j).map j).FG from e3.symm ▸ fg)
  exact ⟨s, fun a ha => by obtain ⟨a, -, rfl⟩ := hs ha; exact a.2, e3.symm.trans e4⟩

theorem exists_dvd_of_norm_le {R : Subring ℂ_[p]} [IsRingOfIntegersOfClosed R] (f : D.holIn R) (g : σ → D.holIn R)
    (hg : D.defIdeal R ≤ (Ideal.span (Set.range g)).radical) (h : ∀ x, ∃ i, ‖f.1 x‖ ≤ ‖(g i).1 x‖)
    {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] (φ : D.holIn R →+* V) : ∃ i, φ (g i) ∣ φ f := by
  set I := Ideal.span (Set.range g)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hg (Submodule.fg_span (Set.toFinite _))
  obtain ⟨s, hs, e4⟩ := exists_gens ((D.poly R).comap (D.holIn R).subtype) (by rwa [defIdeal] at hN)
    (S := insert (p : D.holIn R) (Set.range (D.var R · 1))) (N := N) (I := I) (Submodule.fg_span (Set.finite_range g))
    (by rintro _ (rfl | ⟨i, rfl⟩) <;> simp [var, T_poly]) fun a => by
      simpa only [Subring.mem_comap, Subring.subtype_apply, defIdeal] using exists_poly a N
  simp only [Subring.mem_comap, Subring.subtype_apply] at hs
  obtain ⟨f', hf', df⟩ := exists_poly f N
  obtain ⟨n, F, F1, hF⟩ := rel (τ := s) Subtype.val (fun _ => f') (fun k => hs _ k.2)
    (fun _ => hf') fun x z hz e => by
      have H (a) (ha : a ∈ I) : ∃ z, ‖z‖ < 1 ∧ a.1 x = f'.1 x * z := by
        rw [e4] at ha
        refine Submodule.span_induction (fun a ha => ⟨_, hz ⟨a, ha⟩, e ⟨a, ha⟩⟩) ⟨0, by simp⟩ ?_ ?_ ha
        · rintro a b - - ⟨y, h1, h2⟩ ⟨z, h3, h4⟩
          exact ⟨y + z, (norm_add_le_max _ _).trans_lt (max_lt h1 h3), by simp [h2, h4, mul_add]⟩
        · rintro a b - ⟨y, h1, h2⟩
          exact ⟨a.1 x * y, (norm_mul_le_of_le ((mem_int.1 (holIn_mono IsRingOfIntegersOfClosed.le a.2)).2 x) le_rfl).trans_lt (by simpa),
            by simp [h2, mul_left_comm]⟩
      have ne : f'.1 x ≠ 0 := fun e => by
        simpa [e, (Fact.out : p.Prime).ne_zero] using H _ (hN (Ideal.pow_mem_pow (Ideal.subset_span (.inl rfl)) N))
      have lt (a) (ha : a ∈ I) : ‖a.1 x‖ < ‖f'.1 x‖ := by obtain ⟨z, h1, h2⟩ := H a ha; simpa [h2, ne]
      obtain ⟨i, hi⟩ := h x
      simpa using (norm_add_le_max _ _).trans_lt (max_lt (hi.trans_lt (lt _ (Ideal.subset_span ⟨i, rfl⟩))) (lt _ (I.neg_mem (hN df))))
  by_contra! H
  obtain ⟨x⟩ := D.nonempty
  have f0 : φ f ≠ 0 := fun e => H (h x).choose (e ▸ dvd_zero _)
  have le : I ≤ (Ideal.span {φ f} * maximalIdeal V).comap φ := Ideal.span_le.2 <| Set.range_subset_iff.2 fun i => by
    obtain ⟨z, hz⟩ := (ValuationRing.dvd_total _ _).resolve_left (H i)
    exact Ideal.mem_span_singleton_mul.2 ⟨z, fun u => H i (hz ▸ u.mul_right_dvd.2 dvd_rfl), hz.symm⟩
  obtain ⟨y, y1, y2⟩ := Ideal.mem_span_singleton_mul.1 (le (hN df))
  have ass : Associated (φ f) (φ f') := ⟨(isUnit_one_sub_self_of_mem_nonunits y y1).unit, by simp [mul_sub, y2]⟩
  rw [Ideal.span_singleton_eq_span_singleton.2 ass] at le
  choose z z1 z2 using fun k : s => Ideal.mem_span_singleton_mul.1 (le (e4.ge (Ideal.subset_span k.2)))
  have := congrArg (residue V) (hF V φ z (fun _ => ass.ne_zero_iff.1 f0) fun k => (z2 k).symm)
  rw [MvPolynomial.eval₂_comp_left, show residue V ∘ Sum.elim _ z = 0 from funext fun k => (residue_eq_zero_iff _).2 ?_] at this
  · simp [F1] at this
  obtain i | k := k
  swap; exact z1 k
  refine (Ideal.comap_isPrime φ (maximalIdeal V)).radical_le_iff.2 (le.trans (Ideal.comap_mono (Ideal.mul_le_inf.trans inf_le_right)))
    (Ideal.radical_le_radical_iff.2 hg ((mem_radical_iff _ x).2 ?_))
  exact (norm_addChar _ _).trans_lt (Real.rpow_lt_one (norm_nonneg _) (D.lt x i) (Null.ppow_pos n))

theorem exists_pow_near {f : σ → X → ℂ_[p]} {g : X → ℂ_[p]} (hf : ∀ i, f i ∈ D.hol) (hg : g ∈ D.hol) {ρ ρ' δ B ε : ℝ}
    (hρ : ρ < ρ') (h1 : ρ' < 1) (hδ : 0 < δ) (hB : B < 1) (hε : 0 < ε)
    (h : ∀ x, D.rad x ≤ ρ' → (∀ i, ‖f i x‖ ≤ δ) → ‖g x‖ ≤ B) :
    ∃ n : ℕ, ∃ u ∈ D.ideal f, ∀ x, D.rad x ≤ ρ → ‖g x ^ n - u x‖ ≤ ε := by
  obtain ρ0 | ρ0 := lt_or_ge ρ 0
  · exact ⟨0, 0, zero_mem _, fun x hx => absurd ((norm_nonneg _).trans hx) ρ0.not_ge⟩
  obtain ⟨c, c0, c1, c2⟩ := Null.exists_norm (p := p) ρ0 hρ h1.le
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℂ_[p] hδ
  obtain ⟨b, b0, b1, b2⟩ := Null.exists_norm (p := p) (le_max_right B 0) (max_lt hB one_pos) le_rfl
  obtain ⟨a, a0, a1, a2⟩ := Null.exists_norm (p := p) (norm_nonneg b) b2 le_rfl
  rw [← norm_pos_iff] at b0
  choose f' hf' df using fun i => mem_holIn.1 (hf i) ρ' h1 _ (half_pos d0)
  obtain ⟨g', hg', dg⟩ := mem_holIn.1 hg ρ' h1 _ (half_pos b0)
  have um (y z : ℂ_[p]) : ‖z‖ ≤ max ‖y‖ ‖y - z‖ := by simpa [norm_sub_rev] using norm_add_le_max y (z - y)
  obtain ⟨n, F, F1, hF⟩ := rel_top (D := D) (τ := ι ⊕ σ ⊕ Unit) (Sum.elim (fun i x => D.T x i 1) (Sum.elim f' fun _ _ => b))
    (Sum.elim (fun _ _ => c) (Sum.elim (fun _ _ => d) fun _ => g'))
    (by rintro (i | i | _); exacts [T_poly i 1, hf' i, const_poly trivial])
    (by rintro (i | i | _); exacts [const_poly trivial, const_poly trivial, hg']) fun x H => by
      have hx : D.rad x ≤ ρ' := ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun i => H (.inl i)).trans c2.le
      have := h x hx fun i => (um (f' i x) _).trans (max_le ((H (.inr (.inl i))).trans d1.le)
        (by rw [norm_sub_rev]; linarith [df i x hx]))
      exact (H (.inr (.inr ()))).not_gt (show ‖g' x‖ < ‖b‖ from
        (um (g x) _).trans_lt (max_lt (by linarith [le_max_left B 0]) (by linarith [dg x hx])))
  have gt {r : ℝ} (h : r < 1) : ∀ᶠ θ in 𝓝[<] 1, r < θ := nhdsWithin_le_nhds (lt_mem_nhds h)
  have gt' {r s : ℝ} (h : r < s) (h0 : 0 < s) := gt ((div_lt_one h0).2 h)
  obtain ⟨θ, θ0, t1, t2, t3, t4, θ1⟩ := ((gt one_pos).and <| (gt (Real.rpow_lt_one ρ0 (hρ.trans h1) (Null.ppow_pos (p := p) n))).and <|
    (gt' c1 (norm_pos_iff.2 c0)).and <| (gt' (half_lt_self d0) d0).and <| (gt' a1 (b0.trans a1)).and eventually_mem_nhdsWithin).exists
  have hT (i x) (hx : D.rad x ≤ ρ) : ‖D.T x i 1‖ ≤ ρ := (norm_le_pi_norm (fun i => D.T x i 1) i).trans hx
  obtain ⟨A, hA⟩ := QuotientSeminormLe.bounded (I := D.ideal f) (w := g' * fun _ => a⁻¹) (hρ.trans h1) θ0 θ1
    (mul_mem (poly_le hg') (const_mem trivial)) _ (by
      rintro (i | i | i | _)
      · exact .inl (.of (T_mem _ _) fun x hx => (norm_addChar _ _).trans_le
          ((Real.rpow_le_rpow (norm_nonneg _) (hT i x hx) (Null.ppow_pos n).le).trans t1.le))
      · exact .inl (((QuotientSeminormLe.of (T_mem i 1) (hT i)).div c).mono t2.le)
      · refine .inl ((QuotientSeminormLe.div ⟨poly_le (hf' i), _, sub_mem (poly_le (hf' i)) (hf i), ?_, fun x hx => ?_⟩ d).mono t3.le)
        exacts [Submodule.subset_span ⟨i, by simp⟩, (norm_sub_rev _ _).trans_le (df i x (hx.trans hρ.le))]
      · exact .inr ⟨b / a, by simpa using t4.le, fun x => by simp [← div_eq_mul_inv, div_div_div_cancel_right₀ a0]⟩)
    F1 fun x hx => hF x (by rintro (i | i | _); exacts [c0, norm_pos_iff.1 d0, left_ne_zero_of_mul hx])
  obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) a2).const_mul A).eventually_le_const
    (show A * 0 < ε by simpa)).exists
  obtain ⟨-, u, -, u1, u2⟩ : QuotientSeminormLe (D.ideal f) ρ (g ^ m) ε := by
    refine (((QuotientSeminormLe.add_pow hA (((QuotientSeminormLe.of (sub_mem hg (poly_le hg')) fun x hx => dg x (hx.trans hρ.le)).div a).mono
      (div_le_one_of_le₀ (by linarith) (norm_nonneg _))) m 0).mul (.const (a ^ m))).mono (by simpa)).congr fun x => ?_
    simp [← mul_pow, add_mul, a0]
  exact ⟨m, _, u1, by simpa using u2⟩

end ArtinSoluble.C.Rec.Disc
