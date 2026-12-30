import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.ReducedPolynomials
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs.NormalForm
noncomputable section
namespace ArtinSoluble.G.Base
open R Charts Matrix MatRep

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {P : Pt C} {b : Bool} {ι σ B : Type} {w : ι → Place p} {c : ι → ι}
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem Pt.thr_sum_elim {z : σ → Place p} (t : ∀ i, P.PassesThroughLine b (w i)) (t' : ∀ i, P.PassesThroughLine b (z i)) : ∀ i, P.PassesThroughLine b (Sum.elim w z i) := Sum.rec t t'

theorem Pt.level_le (P : Pt C) (w : ι → Place p) (i : ι) : P.S ∪ (w i).prime D.K ⊆ P.S ∪ ArtinSoluble.Lines.primes D.K (marks C w) :=
  fun _ h => h.imp_right fun h => Set.mem_iUnion.mpr ⟨i, h⟩

theorem Pt.IsCyclotomicTwist.exists_class [CommRing B] [Algebra C.κ B] [Algebra P.A B] {ν : D.GK →* Bˣ} {ρ} (h : P.IsCyclotomicTwist b ν ρ) {e}
    (hΞ : IsUnit (ρ.selmerDetGenerator P.A P.S (P.Z e))) {v} (t : P.PassesThroughLine b v) :
    ∃ k ∈ ρ.cocycles P.A (P.S ∪ v.prime D.K), k (ArtinSoluble.Lines.inK D.K (C.τ v)) (idx C v) = 1 ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p}, Distinct D.K w → (∀ i, P.PassesThroughLine b (w i)) →
        ∀ i, w i = v → ∀ a, P.green ρ w e a i = fz C (w a) k := by
  obtain ⟨k, hk, h1⟩ := (h.lined (w := fun _ : Unit => v) (fun _ _ _ => rfl) (fun _ => t) e).exists_greenClass hΞ ()
  refine ⟨k, hk.1, by simpa using h1, ?_⟩
  rintro ι _ _ w d t' i rfl a
  exact ((h.lined d t' e).green_apply hΞ (w := i) hk h1 a).trans (by simp [fz_apply])

theorem slopes_map {A : Type} [CommRing A] [CommRing B] (j : A →+* B) (t : σ → A) :
    (fun i => j (Sum.elim (0 : ι → A) (Sum.elim t (-t)) i)) = Sum.elim (0 : ι → B) (Sum.elim (j ∘ t) (-(j ∘ t))) := by
  ext (i | i | i) <;> simp

variable {W : Bool → Type} [∀ b, Fintype (W b)] [∀ b, DecidableEq (W b)] {f : ∀ b, W b → ι} {c' : ∀ b, W b → W b}

theorem exists_span (r : P.Regular) (n : ∀ b, Norm D (w ∘ f b) (c' b)) (t : ∀ b i, P.PassesThroughLine b ((w ∘ f b) i)) :
    ∃ (m : ℕ) (z : Fin m → Place p), P.Tests (Set.range w) z ∧ ∀ x y : ∀ b, Bool → W b → C.κ,
      (∀ b, ∃ u v, x b false - x b true = diff (P.green (P.U b) (w ∘ f b)) *ᵥ u ∧ y b false - y b true = diff (P.green (P.U b) (w ∘ f b)) *ᵥ v) →
      ∃ t : Fin m ⊕ Fin m → C.κ, (∀ a, t (Sum.swap a) = -t a) ∧ ∀ b e, (P.green (P.U b) (Sum.elim (w ∘ f b) (pairs D z)) e).toBlocks₁₂ * diagonal t *
        (P.green (P.U b) (Sum.elim (w ∘ f b) (pairs D z)) e).toBlocks₂₁ = wedge (c' b) (x b e) (y b e) := by
  choose k hk k1 kG using fun b e i => (P.tw b).exists_class (r.isUnit_selmerDet_of_regular b e) (v := w (f b i)) (t b i)
  let I := Σ b, Bool × W b
  have hT : ∀ i : I, k i.1 i.2.1 i.2.2 ∈ (P.U i.1).cocycles P.A (P.S ∪ ArtinSoluble.Lines.primes D.K (marks C w)) := fun i =>
    cocycles_mono (P.level_le w (f i.1 i.2.2)) (hk i.1 i.2.1 i.2.2)
  have mem : ∀ x : ∀ b, Bool → W b → C.κ, (∀ b, ∃ u, x b false - x b true = diff (P.green (P.U b) (w ∘ f b)) *ᵥ u) →
      ∀ j, (fun i : I => x i.1 i.2.1 (c' _ i.2.2)) ∈ values C (fun i : I => k i.1 i.2.1 i.2.2) j := fun x hx j => by
    have one : ∀ b, (fun i : Bool × W b => x b i.1 (c' b i.2)) ∈
        (values C (fun i : I => k i.1 i.2.1 i.2.2) j).map (LinearMap.funLeft C.κ C.κ (Sigma.mk b)) := fun b => by
      rw [values, Submodule.map_span, ← Set.range_comp]
      refine Pt.mem_values (k := fun i : Bool × W b => k b i.1 i.2) (fun i => hT ⟨b, i⟩) (fun a ha => ?_) j
      obtain ⟨u, hu⟩ := hx b
      obtain ⟨y, hy⟩ := Bundle.mem_range_iff.mp ha
      have L := (P.tw b).lined (n b).distinct (t b) false
      have hs : ∀ i, a (true, i) = -a (false, i) := fun i => by
        have h : ∀ e i', k b e i' (ArtinSoluble.Lines.inK D.K (C.τ (w (f b i)))) (idx C (w (f b i))) = if i' = i then 1 else 0 := fun e i' => by
          split_ifs with h
          · exact h ▸ k1 b e i'
          · exact congrFun ((hk b e i').unr _ (Bundle.τ_mem (L.new.deep i) fun m => m.elim (t b i).notMem fun m => h ((n b).distinct _ _ m))) _
        have := congrFun (hy (ArtinSoluble.Lines.inK D.K (marks C (w ∘ f b) i).τ)) (idx C (w (f b i)))
        rw [L.τ_eq] at this
        simpa [Fintype.sum_prod_type, h, eq_neg_iff_add_eq_zero] using this
      have hf : ∀ v, ∑ i, a (false, i) * diff (P.green (P.U b) (w ∘ f b)) (c' b i) v = 0 := fun v => by
        obtain ⟨v, rfl⟩ := (n b).invol.surjective v
        have := congrArg (rows C C.κ (w ∘ f b) v ⬝ᵥ ·) (hy (ArtinSoluble.Lines.inK D.K (marks C (w ∘ f b) v).φ))
        simp only [dotProduct_sub, dotProduct_mulVec, Bundle.ℓ_φ L, sub_self] at this
        simp only [diff, Matrix.sub_apply, (P.skewPair (n b) (t b) (r.isUnit_selmerDet_of_regular b)).skew _ _ _]
        simp only [fun e i => kG b e i (w := w ∘ f b) (n b).distinct (t b) i rfl, fz_apply]
        simp [Fintype.sum_prod_type, hs] at this
        simp [mul_add, Finset.sum_add_distrib]
        linear_combination -this
      trans ∑ i, a (false, i) * (x b false - x b true) (c' b i)
      · simp [Fintype.sum_prod_type, hs, mul_sub]; ring
      simp only [hu, mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hf, zero_mul, Finset.sum_const_zero]
    choose y hy e using one
    have hσ := fun b => Pt.mul_mem_values (fun i : I => P.tw i.1) hT D.σK (hy b)
    rw [← Submodule.smul_mem_iff _ (two_ne C)]
    convert add_mem (add_mem (hy false) (hσ false)) (sub_mem (hy true) (hσ true)) using 1
    ext ⟨b, i⟩
    have : y b ⟨b, i⟩ = _ := congrFun (e b) i
    cases b <;> simp [this, two_mul]
  obtain ⟨m, z, hz, sp⟩ := Pt.exists_bilinear (fun i : I => P.tw i.1) hT (M := ∀ b, Bool → W b → W b → C.κ)
    (LinearMap.mk₂ C.κ (fun x y b e i j => x ⟨b, e, c' b i⟩ * y ⟨b, e, j⟩ - y ⟨b, e, c' b i⟩ * x ⟨b, e, j⟩)
      (by intros; ext; simp; ring) (by intros; ext; simp; ring) (by intros; ext; simp; ring) (by intros; ext; simp; ring))
    (Bundle.level P.level _).toIsPrimeSet (bdd_range w)
  refine ⟨m, z, hz, fun x y h => ?_⟩
  have hx := mem x fun b => let ⟨u, _, e⟩ := h b; ⟨u, e.1⟩
  have hy := mem y fun b => let ⟨_, v, e⟩ := h b; ⟨v, e.2⟩
  have hs := sp _ _ hx hy
  rw [Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨s, hs⟩ := hs
  refine ⟨Sum.elim s (-s), by simp, fun b e => ?_⟩
  have n' := (n b).sum hz.norm fun a v ⟨i, e⟩ => hz.new a v ⟨_, e⟩
  have t' := Pt.thr_sum_elim (t b) (hz.thr b)
  have col := fun i a => kG b e i n'.distinct t' (.inl i) rfl (.inr a)
  have row := fun i (a : Fin m ⊕ Fin m) => (P.skewPair n' t' (r.isUnit_selmerDet_of_regular b)).skew e (.inr a.swap) (.inl (c' b i))
  simp only [Sum.map_inl, Sum.map_inr, (n b).invol _, Sum.swap_swap] at row
  ext i j
  replace hs := congrArg (· b e i j) hs
  simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.mk₂_apply, (n b).invol i, smul_eq_mul] at hs
  rw [wedge, of_apply, ← hs, mul_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_diagonal, toBlocks₁₂, toBlocks₂₁, of_apply, row, col]
  simp only [pairs, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]; ring

variable (C w f c') in
def AmpleOn : Prop := ∃ ψ, C.Nice D.K ψ w ∧ C.Reg D.K (ψ * C.om) ∧ ∀ H : ∀ b, Pair (W b) C.κ, (∀ b, SkewPair (c' b) (rk D D.K) (H b)) →
  Spec (fun x : Σ b, Bool × Finset (W b) => C.P D.K C.red (ψ * ob C x.1) (w ∘ f x.1) x.2.1 x.2.2) fun x => pminor (H x.1 x.2.1) x.2.2

variable (r : P.Regular) (n : Norm D w c) (t₀ : ∀ i, P.PassesThroughLine false (w i)) (hf : ∀ b, Function.Injective (f b))
  (hc : ∀ b i, f b (c' b i) = c (f b i)) (t : ∀ b i, P.PassesThroughLine b ((w ∘ f b) i))
include r n t₀ hf hc t

theorem ampleOn_of_rank (hr : ∀ b, rk D D.K ≤ (diff (P.green (P.U b) (w ∘ f b))).rank) : AmpleOn C w f c' := by
  have nb := fun b => n.comp (hf b) (hc b)
  obtain ⟨m, z, hz, sp⟩ := exists_span r nb t
  obtain ⟨χ', ψ, a, th, nice, reg, dom⟩ := r.unfold n t₀ hz
  have n' := fun b => (nb b).sum hz.norm fun a v ⟨i, e⟩ => hz.new a v ⟨_, e⟩
  have t' := fun b => Pt.thr_sum_elim (t b) (hz.thr b)
  have th' : ∀ b i, C.Through D.K χ' (Sum.elim (w ∘ f b) (pairs D z) i) := by rintro b (i | i); exacts [th (.inl _), th (.inr i)]
  have hP := fun b => a.P_eq r (n' b).distinct (t' b) (th' b)
  have blk : ∀ b, (diff (P.green (P.U b) (Sum.elim (w ∘ f b) (pairs D z)))).toBlocks₁₁ = diff (P.green (P.U b) (w ∘ f b)) := fun b =>
    have h := fun e => ((P.tw b).lined (n' b).distinct (t' b) e).green_comp (r.isUnit_selmerDet_of_regular b e) .inl
    (congrArg₂ (· - ·) (h false) (h true)).symm
  refine ⟨ψ, nice, reg, fun H hH g hg => ?_⟩
  have := dominant (two_ne C) hz.norm.invol (fun b => (nb b).invol) (fun b => P.skewPair (n' b) (t' b) (r.isUnit_selmerDet_of_regular b))
    (by simpa only [blk] using hr) (by simpa only [blk] using sp)
    (MvPolynomial.aeval (fun x : Σ b, Bool × Finset (W b) => pminor (.of fun i j => .X ⟨x.1, x.2.1, i, j⟩) x.2.2) g) (fun s hs hu => ?_) H hH
  · simp only [map_aeval', map_pminor'] at this
    simp only [Matrix.map, of_apply, MvPolynomial.eval_X] at this; exact this
  obtain ⟨s, rfl⟩ : ∃ s' : Fin m → C.O, s = Sum.elim (C.red ∘ s') (-(C.red ∘ s')) := by
    obtain ⟨s', e⟩ := C.red_surjective.comp_left (s ∘ .inl)
    exact ⟨s', by simp only [e]; ext (i | i); exacts [rfl, hs (.inl i)]⟩
  have un : ∀ b e, IsUnit (ev (C.A D.K (χ' * ob C b) (Sum.elim (w ∘ f b) (pairs D z)) e) (Sum.elim 0 (Sum.elim s (-s)))) := fun b e => by
    rw [C.isUnit_iff, map_ev, slopes_map]; simpa only [hP] using hu b e
  have := ((dom s (Σ b, Bool × Finset (W b)) (ob C ·.1) (·.2.1) (W ·.1) (f ·.1) (·.2.2) (fun x => ⟨hf _, isFin_boolCharacter _, a.reg _⟩)
    (fun x i => through_mul_boolCharacter (th' _ i) (t' _ i).split) fun x => un _ _).spec C.red).comp some g hg
  simp only [Option.elim_some, map_slope _ (un _ _), slopes_map, hP] at this
  rw [map_aeval', ← this]
  refine congrArg (MvPolynomial.aeval · g) (funext fun x => ?_)
  rw [map_pminor', slope_pminor (hu _ _).isUnit]
  simp only [Matrix.map, of_apply, MvPolynomial.eval_X]
  symm; exact (congrFun (part_pminor_eq_pminor_submatrix (Sum.inl_injective (α := W x.1) (β := Fin m ⊕ Fin m)) _) x.2.2).trans rfl

theorem ampleOn : AmpleOn C w f c' := by
  classical
  obtain ⟨σ, _, z, hz, det⟩ := P.exists_detect (bdd_range w)
  have n' := n.sum hz.norm hz.new
  have hf' := fun b => (hf b).sumMap (Function.injective_id (α := σ ⊕ σ))
  have hc' : ∀ b (i : W b ⊕ σ ⊕ σ), Sum.map (f b) id (Sum.map (c' b) Sum.swap i) = Sum.map c Sum.swap (Sum.map (f b) id i) := by
    rintro b (i | i) <;> simp [hc]
  have t' : ∀ b i, P.PassesThroughLine b ((Sum.elim w (pairs D z) ∘ Sum.map (f b) id) i) := by rintro b (i | i); exacts [t b i, hz.thr b i]
  obtain ⟨ψ, nice, reg, h⟩ := ampleOn_of_rank r n' (Pt.thr_sum_elim t₀ (hz.thr false)) hf' hc' t' fun b =>
    ((((P.tw b).lined (n'.comp (hf' b) (hc' b)).distinct (t' b) false).rank_eq (P.bal true) (r.isUnit_selmerDet_of_regular b _).ne_zero (r.isUnit_selmerDet_of_regular b _).ne_zero
      ⟨fun _ h => (P.regular b h).1, fun _ h => (P.regular b h).2, fun k hk e => det b false k hk fun s => e (.inr (.inl s)),
        _, ((P.tw b).dualLines (t' b)).fixed, fun k hk e => det b true k hk fun s => e (.inr (.inl s))⟩).trans (by rw [ZMod.card, mul_comm]; rfl)).ge
  refine ⟨ψ, ⟨⟨nice.twist, nice.reg, fun i => nice.through (.inl i)⟩, nice.good, nice.anti⟩, reg, fun H hH => ?_⟩
  choose G hG e using fun b => Sk.exists_extension (n'.comp (hf' b) (hc' b)).invol Sum.inl_injective (fun _ => rfl) (hH b)
  convert (h G hG).comp fun x : Σ b, Bool × Finset (W b) => ⟨x.1, x.2.1, x.2.2.image .inl⟩ using 2 with x x
  · exact congrFun (Ctx.P_comp (w := Sum.elim w (pairs D z) ∘ Sum.map (f x.1) id) C.red .inl _) _
  · rw [← e]; exact (congrFun (part_pminor_eq_pminor_submatrix Sum.inl_injective _) _).symm

end ArtinSoluble.G.Base
