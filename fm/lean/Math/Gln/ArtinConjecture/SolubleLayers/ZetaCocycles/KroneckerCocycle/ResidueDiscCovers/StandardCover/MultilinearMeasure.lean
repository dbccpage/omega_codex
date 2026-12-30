import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.LocalSchwartzFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.MultilinearMeasureLemmas
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]

open Classical in
theorem exists_measure (X : CMTypeData k p) {F : J → Fld k X.ι} (h : Lists F X.conn) {w} (hw : w ∈ X.mult)
    (Θ : ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] MultilinearMap ℂ_[p] (fun a : n × J => (F a.2).K → ℂ_[p]) ℂ_[p])
    (bound : ∀ (f : (n → Af k) → ℂ_[p]) (g : ∀ a : n × J, (F a.2).K → ℂ_[p]), Continuous f → (∀ a, Continuous (g a) ∧ HasCompactSupport (g a)) → ∀ (r : ℝ) (s : n × J → ℝ),
      (∀ y ∈ zeroAt X.conn, ‖f y‖ ≤ r) → (∀ a y, ‖g a y‖ ≤ s a) → ‖Θ f g‖ ≤ r * ∏ a, s a)
    (witt : ∀ (f : (n → Af k) → ℂ_[p]) (g : ∀ a : n × J, (F a.2).K → ℂ_[p]), Continuous f → (∀ a, Continuous (g a) ∧ HasCompactSupport (g a)) → (∀ y, f y ∈ Witt p) → (∀ a y, g a y ∈ Witt p) → Θ f g ∈ Witt p) :
    ∃ ν : AdelicDistribution k p n, IsDist ν ∧ ∀ x m e, m ≠ 0 → ν (X.test x m e) = Θ (etale X.ι X.conn {w} x m e)
      fun a => if (F a.2).w ∈ X.mixed then (F a.2).ball 0 1 else (F a.2).test (x a.1) m (e a.1) := by
  have tame := Katz.tamely X hw
  have bx (j : ℕ) (x y : n → Af k) := AdeleSplitting.box_iff h (S := .univ) (x := x) (y := y) (m := j.factorial)
  simp only [← Set.compl_eq_univ_diff, Set.mem_univ, true_imp_iff] at bx
  obtain ⟨ν₀, h₀⟩ := AdeleSplitting.exists_additive (insert w X.conn) h bound (f := 1) (g := fun _ => 1) continuous_const fun _ => continuous_const
  have h₀ (j : ℕ) (x) := h₀ _ x _ _ _ j.factorial_ne_zero (fun _ => j.factorial_ne_zero) (bx j x)
  simp only [mul_one] at h₀
  obtain ⟨ν, hν, int⟩ := Katz.exists_dist ν₀ fun j x => by
    have m0 := j.factorial_ne_zero
    rw [h₀]
    exact witt _ _ (AdeleSplitting.continuous_schwartz _ m0) (fun _ => AdeleSplitting.continuous_and_hasCompactSupport_ball _ _ m0) (AdeleSplitting.schwartz_witt tame m0 _) fun a y => by
      rw [Fld.ball, Set.indicator]; split_ifs <;> simp
  refine ⟨ν, hν, fun x m e m0 => ?_⟩
  choose pl hpl uniq using existsUnique_induces (k := k) X.ι
  have off (S : Set (Pl k)) (σ) : (∀ w ∈ S, ¬ Induces X.ι σ w) ↔ pl σ ∉ S := ⟨fun h m => h _ m (hpl σ), fun h w m i => h (uniq σ w i ▸ m)⟩
  have plσ (j τ) : pl ((F j).σ τ) = (F j).w := (uniq _ _ (AdeleSplitting.induces _ τ)).symm
  let f (y : n → Af k) := ∏ i, ∏ σ with pl σ ∉ X.conn, padicEmb X.ι σ (y i) ^ e i σ
  let g (a : n × J) (y : (F a.2).K) := ∏ τ : Emb p (F a.2).K with (F a.2).w ∉ X.mixed, τ y ^ e a.1 ((F a.2).σ τ)
  have hf : Continuous f := by simp only [f, Katz.padicEmb_eq_padicEmbHom]; fun_prop
  have hg (a) : Continuous (g a) := continuous_finset_prod _ fun τ _ => (C.Zeta.Flip.LubinTateCoverComparison.Fld.closedEmb τ).continuous.pow _
  obtain ⟨ν₁, h₁⟩ := AdeleSplitting.exists_additive (insert w X.conn) h bound hf hg
  have cl := (isClopen_box X.mixedᶜ x (Nat.cast_ne_zero.2 m0)).inter (isClopen_box X.mixed 0 one_ne_zero)
  have cp := Ad.isCompact_inter X.mixed x m (isCompact_box 0 1) cl.1 fun z h => ⟨h.1, by simpa using Ad.glue_mem.2 ⟨h.2, Ad.mem_box_self _ _⟩⟩
  rw [CMTypeData.test]
  refine Eq.trans (congrArg ν (congrArg _ (funext fun y => ?_))) ((int _ (fun x => f x * ∏ a, g a ((F a.2).j (x a.1))) ν₁ cp cl.2 fun ε pos => ?_).trans ?_)
  · simp only [f, g, off, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter_not_mul_prod_filter _ (pl · ∈ X.conn), Finset.filter_filter, Finset.filter_filter, Finset.prod_sigma']
    refine congrArg₂ _ (Finset.prod_congr (Finset.filter_congr fun _ _ => and_iff_right_of_imp (mt And.left)) fun _ _ => rfl)
      (Finset.prod_nbij (fun a => (F a.1).σ a.2) (by simp [-Finset.filter_const, plσ, AdeleSplitting.w_mem h]) ?_ (fun σ hσ => ?_) fun a _ => by rw [Fld.eq]).symm
    · rintro ⟨j, τ⟩ - ⟨j', τ'⟩ - q
      obtain rfl := h.inj (((plσ j τ).symm.trans (congrArg pl q)).trans (plσ j' τ')); rw [AdeleSplitting.σ_inj (F j) (a₁ := τ) q]
    · have hσ := (Finset.mem_filter.1 hσ).2
      obtain ⟨j, q : (F j).w = _⟩ := h.range.ge hσ.2
      obtain ⟨τ, e⟩ := ((F j).induces σ).1 (q ▸ hpl σ)
      exact ⟨⟨j, τ⟩, by simp [q, hσ.1], e⟩
  · filter_upwards [AdeleSplitting.small_box h tame bound hf hg (fun y y' q => Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun σ hσ => by
      have hσ := (Finset.mem_filter.1 hσ).2
      obtain ⟨E, -, -, -, eq⟩ := padicEmb_spec (hpl σ)
      rw [eq, eq]; exact congrArg (E · ^ _) (q i _ (not_or.2 ⟨fun e => hw σ (fun m => hσ ⟨σ, m, hpl σ⟩) (e ▸ hpl σ), hσ⟩))) cp pos] with j l a ha
    rw [h₀, h₁ _ a _ _ _ j.factorial_ne_zero (fun _ => j.factorial_ne_zero) (bx j a)]; exact l a ha
  rw [h₁ _ x m (fun a => if (F a.2).w ∈ X.mixed then 0 else x a.1) (fun a => if (F a.2).w ∈ X.mixed then 1 else m) m0 (fun a => by split_ifs <;> omega) fun y => ?_]
  · refine congrArg₂ (Θ · ·) (funext fun y => ?_) (funext₂ fun a y => by split_ifs with q <;> simp [g, q, Fld.test])
    simp only [etale, off, Pi.mul_apply, f, Set.insert_eq, Set.union_diff_right]
  have le : X.mixed ⊆ X.conn := fun _ => And.left
  rw [Set.mem_inter_iff, AdeleSplitting.box_iff h, ← Nat.cast_one, AdeleSplitting.box_iff h (m := 1), Set.diff_eq_empty.2 le,
    and_iff_right (a := y ∈ box ∅ _ _) (fun _ _ => False.elim), and_assoc, ← forall_and, Set.diff_eq, ← Set.compl_union, Set.union_eq_right.2 le]
  exact and_congr_right' (forall_congr' fun a => by split_ifs with q <;> simp [q])

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
