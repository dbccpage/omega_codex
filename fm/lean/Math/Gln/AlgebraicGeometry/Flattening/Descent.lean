import Gln.AlgebraicGeometry.Flattening.Saturation

open MvPolynomial

universe u

namespace FlatteningTheory

namespace Desc

variable {n r s : ℕ} {A O E : Type u} [CommRing A] [CommRing O] [CommRing E]

lemma fmap_lc (φ : A →+* O) (l : Fin s → Fr n r A) (z : Fr n s A) :
    fmap φ (Fintype.linearCombination (MvPolynomial (Fin n) A) l z) =
      Fintype.linearCombination (MvPolynomial (Fin n) O) (fun j => fmap φ (l j)) (fmap φ z) := by
  simp only [Fintype.linearCombination_apply, fmap_sum, fmap_smul, fmap_apply]

lemma baseChange_span_range (φ : A →+* O) (l : Fin s → Fr n r A) :
    bc φ (Submodule.span _ (Set.range l)) =
      Submodule.span _ (Set.range fun j => fmap φ (l j)) := by
  rw [baseChange_span₂, ← Set.range_comp]; rfl

lemma smul_baseChange_le (φ : A →+* O) (p : Ideal A) (L : Sub n r A) :
    ((p.map φ).map (C : O →+* MvPolynomial (Fin n) O)) • bc φ L ≤
      bc φ ((p.map (C : A →+* MvPolynomial (Fin n) A)) • L) := by
  refine Submodule.smul_le.2 fun a ha v hv => ?_
  rw [Ideal.map_map] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have : bc φ L ≤ (bc φ ((p.map (C : A →+* MvPolynomial (Fin n) A)) • L)).comap
        (LinearMap.lsmul _ _ (C (φ a))) := baseChange_le_iff₂.2 fun w hw => by
      have := freeMap_mem_baseChange φ (Submodule.smul_mem_smul
        (Ideal.mem_map_of_mem (C : A →+* MvPolynomial (Fin n) A) ha) hw)
      rwa [fmap_smul, map_C] at this
    exact this hv
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ _ hx

lemma baseChange_smul_le (φ : A →+* O) {p : Ideal A} {q : Ideal O} (h : p ≤ q.comap φ) (L : Sub n r A) :
    bc φ ((p.map (C : A →+* MvPolynomial (Fin n) A)) • L) ≤
      (q.map (C : O →+* MvPolynomial (Fin n) O)) • bc φ L := by
  refine baseChange_le_iff₂.2 fun w hw => ?_
  refine Submodule.smul_induction_on hw (fun c hc v hv => ?_) (fun x y hx hy => ?_)
  · rw [fmap_smul]
    refine Submodule.smul_mem_smul (mem_map_C_iff.2 fun m => ?_) (freeMap_mem_baseChange φ hv)
    rw [coeff_map]; exact h (mem_map_C_iff.1 hc m)
  · rw [fmap_add]; exact add_mem hx hy

lemma desc_mem [Algebra A O] (N : Sub n r A) (v : Fr n r O) (hv : v ∈ bc (algebraMap A O) N) :
    ∃ T : Finset O, ∀ O' : Subalgebra A O, (T : Set O) ⊆ O' →
      ∃ v' ∈ bc (algebraMap A O') N, fmap (algebraMap O' O) v' = v := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨∅, fun O' _ => ⟨_, freeMap_mem_baseChange _ hw, by rw [fmap_fmap]; rfl⟩⟩
  | zero => exact ⟨∅, fun O' _ => ⟨0, zero_mem _, by funext i; simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨T2, h2⟩ := hy
    refine ⟨T1 ∪ T2, fun O' h => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at h
    obtain ⟨v1, m1, e1⟩ := h1 O' h.1
    obtain ⟨v2, m2, e2⟩ := h2 O' h.2
    exact ⟨v1 + v2, add_mem m1 m2, by rw [fmap_add, e1, e2]⟩
  | smul c x _ hx =>
    obtain ⟨T, h1⟩ := hx
    refine ⟨T ∪ c.coeffs, fun O' h => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at h
    obtain ⟨v1, m1, e1⟩ := h1 O' h.1
    obtain ⟨c', e⟩ : c ∈ Set.range (MvPolynomial.map (algebraMap O' O)) :=
      mem_range_map_iff_coeffs_subset.2 fun a ha => ⟨⟨a, h.2 ha⟩, rfl⟩
    exact ⟨c' • v1, Submodule.smul_mem _ _ m1, by rw [fmap_smul, e, e1]⟩

lemma desc_le [Algebra A O] {W N : Sub n r A} (hW : W.FG)
    (h : bc (algebraMap A O) W ≤ bc (algebraMap A O) N) :
    ∃ T : Finset O, ∀ O' : Subalgebra A O, (T : Set O) ⊆ O' →
      bc (algebraMap A O') W ≤ bc (algebraMap A O') N := by
  classical
  obtain ⟨S, rfl⟩ := hW
  choose T hT using fun w : S => desc_mem N _ (h (freeMap_mem_baseChange _ (Submodule.subset_span w.2)))
  refine ⟨Finset.univ.biUnion T, fun O' hO => ?_⟩
  rw [baseChange_span₂, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, hv, e⟩ := hT ⟨w, hw⟩ O' fun a ha =>
    hO (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_univ _, ha⟩)
  have : v = fmap (algebraMap A O') w :=
    fmap_injective (φ := algebraMap O' O) Subtype.val_injective (by rw [e, fmap_fmap]; rfl)
  rw [← this]; exact hv

lemma clear_poly (ψ : O →+* E) (M : Submonoid O) (h : ∀ c : E, ∃ x ∈ M, ∃ a, ψ x * c = ψ a)
    (c : MvPolynomial (Fin n) E) : ∃ x ∈ M, ∃ a, C (ψ x) * c = MvPolynomial.map ψ a := by
  induction c using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨x, hx, a, e⟩ := h c
    exact ⟨x, hx, C a, by rw [← C_mul, e, map_C]⟩
  | add p q hp hq =>
    obtain ⟨x, hx, a, e⟩ := hp
    obtain ⟨y, hy, b, f⟩ := hq
    exact ⟨x * y, mul_mem hx hy, C y * a + C x * b, by
      simp only [map_add, map_mul, map_C, ← e, ← f]; ring⟩
  | mul_X p i hp =>
    obtain ⟨x, hx, a, e⟩ := hp
    exact ⟨x, hx, a * X i, by rw [map_mul, map_X, ← e, mul_assoc]⟩

lemma clear (ψ : O →+* E) (M : Submonoid O) (h : ∀ c : E, ∃ x ∈ M, ∃ a, ψ x * c = ψ a)
    (N : Sub n r O) (v : Fr n r E) (hv : v ∈ bc ψ N) :
    ∃ x ∈ M, ∃ y ∈ N, ψ x • v = fmap ψ y := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨1, one_mem _, w, hw, by simp⟩
  | zero => exact ⟨1, one_mem _, 0, zero_mem _, by funext i; simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨x, hx, a, ha, e⟩ := hv
    obtain ⟨y, hy, b, hb, f⟩ := hw
    refine ⟨x * y, mul_mem hx hy, y • a + x • b, add_mem (const_smul_mem₂ _ ha) (const_smul_mem₂ _ hb), ?_⟩
    rw [fmap_add, fmap_const_smul, fmap_const_smul, ← e, ← f, map_mul, smul_add, smul_smul, smul_smul,
      mul_comm (ψ y)]
  | smul c v _ hv =>
    obtain ⟨x, hx, a, ha, e⟩ := hv
    obtain ⟨y, hy, b, f⟩ := clear_poly ψ M h c
    refine ⟨y * x, mul_mem hy hx, b • a, N.smul_mem _ ha, ?_⟩
    rw [fmap_smul, ← e, ← f, ← C_smul, ← C_smul, map_mul, C_mul]
    simp only [smul_smul]
    congr 1
    ring

lemma resid (q : Ideal O) [q.IsPrime] : ∃ (κ : Type u) (_ : Field κ) (ψ : O →+* κ),
    RingHom.ker ψ = q ∧ ∀ c : κ, ∃ x ∈ q.primeCompl, ∃ a, ψ x * c = ψ a := by
  refine ⟨FractionRing (O ⧸ q), inferInstance,
    (algebraMap (O ⧸ q) _).comp (Ideal.Quotient.mk q), ?_, fun c => ?_⟩
  · rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _), Ideal.mk_ker]
  · obtain ⟨⟨a, b, hb⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (O ⧸ q)) c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b, fun h => nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h), a,
      (mul_comm _ _).trans e⟩

lemma gen1 (hGen : RowGen.{u}) (hLoc : RowLoc.{u}) (L : Sub n r A) (s : ℕ) (p : Ideal A)
    [p.IsPrime] : ∃ g ∉ p, ∃ (E : Type u) (_ : CommRing E) (θ : A →+* E), FlatQ (bc θ L) ∧
      RingHom.ker θ = p ∧ (∀ v : Fr n s E, ∃ (t : E) (z : Fr n s A), IsUnit t ∧ t • v = fmap θ z) ∧
      ∀ (κ : Type u) [Field κ] (ρ : A →+* κ), p ≤ RingHom.ker ρ → ρ g ≠ 0 →
        ∃ χ : E →+* κ, χ.comp θ = ρ := by
  obtain ⟨g0, hg0, hflat⟩ := hGen n r (A ⧸ p) (bc (Ideal.Quotient.mk p) L)
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective g0
  rw [baseChange_baseChange₃] at hflat
  refine ⟨g, fun h => hg0 (hg ▸ Ideal.Quotient.eq_zero_iff_mem.2 h), Localization.Away g0,
    inferInstance, _, hflat, ?_, fun v => ?_, fun κ _ ρ h1 h2 => ?_⟩
  · rw [RingHom.ker_comp_of_injective _
      (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hg0)), Ideal.mk_ker]
  · obtain ⟨k, v0, e⟩ := (hLoc n s (A ⧸ p) ⊤).2.1 _ v
    obtain ⟨z, rfl⟩ := fmap_surjective Ideal.Quotient.mk_surjective v0
    rw [fmap_fmap] at e
    exact ⟨_, z, (IsLocalization.Away.algebraMap_isUnit g0).pow k, e⟩
  · have hf : IsUnit (Ideal.Quotient.lift p ρ (fun a ha => RingHom.mem_ker.1 (h1 ha)) g0) := by
      rw [← hg, Ideal.Quotient.lift_mk]; exact isUnit_iff_ne_zero.2 h2
    refine ⟨IsLocalization.Away.lift g0 hf, ?_⟩
    rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp]
    ext a
    rw [RingHom.comp_apply, Ideal.Quotient.lift_mk]

lemma generic (hGen : RowGen.{u}) (hSyz : SyzygiesBaseChange.{u}) (hLoc : RowLoc.{u})
    (l : Fin s → Fr n r A) (p : Ideal A) [p.IsPrime] :
    ∃ g ∉ p, ∀ (O : Type u) [CommRing O] (φ : A →+* O) (q : Ideal O), q.IsPrime →
      p ≤ q.comap φ → φ g ∉ q → ∀ w ∈ bc φ (Submodule.span _ (Set.range l)), CoefIn q w →
      ∃ x ∉ q, x • w ∈ bc φ (Submodule.span _ (Set.range l) ⊓
        (p.map (C : A →+* MvPolynomial (Fin n) A)) • ⊤) ⊔
        (q.map (C : O →+* MvPolynomial (Fin n) O)) • bc φ (Submodule.span _ (Set.range l)) := by
  obtain ⟨g, hgp, E, _, θ, hflat, hθ, hsurj, hlift⟩ :=
    gen1 hGen hLoc (Submodule.span _ (Set.range l)) s p
  refine ⟨g, hgp, ?_⟩
  intro O _ φ q hq hpq hg w hw hwq
  generalize hW : (Submodule.span _ (Set.range l) ⊓
    (p.map (C : A →+* MvPolynomial (Fin n) A)) • ⊤ : Sub n r A) = W
  rw [baseChange_span_range] at hflat
  have hker : LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin n) E)
      fun j => fmap θ (l j)) ≤
      bc θ (W.comap (Fintype.linearCombination (MvPolynomial (Fin n) A) l)) := by
    intro v hv
    obtain ⟨t, z, ht, e⟩ := hsurj v
    have h1 := const_smul_mem₂ t hv
    rw [e, LinearMap.mem_ker, ← fmap_lc, fmap_eq_zero_iff, hθ, coefIn_iff] at h1
    have h2 : z ∈ W.comap (Fintype.linearCombination (MvPolynomial (Fin n) A) l) := by
      rw [← hW]
      exact ⟨by rw [← Fintype.range_linearCombination]; exact ⟨z, rfl⟩, h1⟩
    obtain ⟨t', ht'⟩ := ht.exists_left_inv
    have h3 := const_smul_mem₂ t' (freeMap_mem_baseChange θ h2)
    rwa [← e, smul_smul, ht', one_smul] at h3
  obtain ⟨κ, _, ψ, hψ, hc⟩ := resid q
  obtain ⟨χ, hχ⟩ := hlift κ (ψ.comp φ) (by rw [← RingHom.comap_ker, hψ]; exact hpq)
    (fun h => hg (by rw [← hψ]; exact h))
  rw [baseChange_span_range, ← Fintype.range_linearCombination] at hw
  obtain ⟨z, rfl⟩ := hw
  have h1 := hSyz n r s _ _ χ _ hflat (fmap ψ z) (by
    rw [← hψ, ← fmap_eq_zero_iff, fmap_lc, Fintype.linearCombination_apply] at hwq
    simpa only [fmap_fmap, hχ] using hwq)
  have h2 := baseChange_mono₂ χ hker h1
  rw [baseChange_baseChange₃, hχ, ← baseChange_baseChange₃] at h2
  obtain ⟨x, hx, y, hy, e⟩ := clear ψ q.primeCompl hc _ _ h2
  refine ⟨x, hx, ?_⟩
  rw [← fmap_const_smul, ← sub_eq_zero, ← fmap_sub, fmap_eq_zero_iff, hψ] at e
  rw [← C_smul, ← map_smul, C_smul, ← add_sub_cancel y (x • z), map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · have : bc φ (W.comap (Fintype.linearCombination (MvPolynomial (Fin n) A) l)) ≤
        (bc φ W).comap (Fintype.linearCombination _ fun j => fmap φ (l j)) :=
      baseChange_le_iff₂.2 fun a ha => by rw [Submodule.mem_comap, ← fmap_lc]; exact freeMap_mem_baseChange φ ha
    exact this hy
  · rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (mem_map_C_iff.2 (e j))
      (freeMap_mem_baseChange φ (Submodule.subset_span ⟨j, rfl⟩))

end Desc

open Desc in
theorem rowDesc (hPure : RowPure.{u}) (_hBC : RowBC.{u}) (hGen : RowGen.{u}) (hCrit : RowCrit.{u})
    (hSyz : SyzygiesBaseChange.{u}) (hLoc : RowLoc.{u}) : RowDesc.{u} := by
  classical
  intro n r A O _ _ _ _ L hL
  obtain ⟨s, l, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian L)
  set L : Sub n r A := Submodule.span _ (Set.range l) with hl
  have key : ∀ b : Ideal A, ∃ T : Finset O, ∀ O' : Subalgebra A O, (T : Set O) ⊆ O' →
      ∀ q : Ideal O', q.IsPrime → b ≤ q.comap (algebraMap A O') →
      ∀ w ∈ bc (algebraMap A O') L, CoefIn q w → ∃ x ∉ q,
        x • w ∈ (q.map (C : O' →+* MvPolynomial (Fin n) O')) • bc (algebraMap A O') L := by
    intro b
    induction b using IsNoetherian.induction with
    | hgt b ih =>
    have lt : ∀ x ∉ b, b < b ⊔ Ideal.span {x} := fun x hx =>
      left_lt_sup.2 fun h => hx (h (Ideal.mem_span_singleton_self x))
    by_cases hb : Ideal.IsPrime b
    · obtain ⟨g, hg, H⟩ := generic hGen hSyz hLoc l b
      obtain ⟨T1, h1⟩ := ih _ (lt g hg)
      obtain ⟨T2, h2⟩ := desc_le (O := O) (N := (Ideal.map (C : A →+* MvPolynomial (Fin n) A) b) • L)
        (IsNoetherian.noetherian (L ⊓ (Ideal.map (C : A →+* MvPolynomial (Fin n) A) b) • ⊤))
        (baseChange_le_iff₂.2 fun w hw => smul_baseChange_le _ b L ((hPure n r O _).1 hL _ _ (freeMap_mem_baseChange _ hw.1)
          fun i α => by
            rw [fmap_apply, coeff_map]
            exact Ideal.mem_map_of_mem _ ((coefIn_iff b w).2 hw.2 i α)))
      refine ⟨T1 ∪ T2, fun O' h q hq hbq w hw hwq => ?_⟩
      rw [Finset.coe_union, Set.union_subset_iff] at h
      by_cases hgq : algebraMap A O' g ∈ q
      · exact h1 O' h.1 q hq (sup_le hbq ((Ideal.span_singleton_le_iff_mem _).2 hgq)) w hw hwq
      · obtain ⟨x, hx, hxw⟩ := H O' (algebraMap A O') q hq hbq hgq w hw hwq
        exact ⟨x, hx, sup_le ((h2 O' h.2).trans (baseChange_smul_le _ hbq L)) le_rfl hxw⟩
    · rcases Ideal.not_isPrime_iff.1 hb with rfl | ⟨x, hx, y, hy, hxy⟩
      · exact ⟨∅, fun O' _ q hq hbq =>
          (hq.ne_top (Ideal.comap_eq_top_iff.1 (top_le_iff.1 hbq))).elim⟩
      · obtain ⟨T1, h1⟩ := ih _ (lt x hx)
        obtain ⟨T2, h2⟩ := ih _ (lt y hy)
        refine ⟨T1 ∪ T2, fun O' h q hq hbq => ?_⟩
        rw [Finset.coe_union, Set.union_subset_iff] at h
        rcases (Ideal.comap_isPrime (algebraMap A O') q).mem_or_mem (hbq hxy) with h' | h'
        · exact h1 O' h.1 q hq (sup_le hbq ((Ideal.span_singleton_le_iff_mem _).2 h'))
        · exact h2 O' h.2 q hq (sup_le hbq ((Ideal.span_singleton_le_iff_mem _).2 h'))
  obtain ⟨T, hT⟩ := key ⊥
  have hfg : (Algebra.adjoin A (T : Set O)).FG := ⟨T, rfl⟩
  have := isNoetherianRing_of_fg hfg
  exact ⟨_, hfg, (hPure n r _ _).2 (hCrit n r _ _ fun q hq =>
    hT _ Algebra.subset_adjoin q hq bot_le)⟩

end FlatteningTheory
