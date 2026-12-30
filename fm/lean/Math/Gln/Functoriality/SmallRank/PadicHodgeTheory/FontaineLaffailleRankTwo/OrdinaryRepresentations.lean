import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
variable (p : ℕ) [Fact p.Prime]
def cy (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) : A :=
  algebraMap ℤ_[p] A (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ)
def H1 : Prop := ∀ (k : Type) [Field k] [Finite k] [Algebra ℤ_[p] k] (χ : Γ p →* kˣ) (c₁ c₂ : Γ p → k)
  (U : Subgroup (Γ p)), p ≠ 2 → IsOpen (U : Set (Γ p)) → (∀ g ∈ U, χ g = 1 ∧ c₁ g = 0 ∧ c₂ g = 0) →
  (∀ g, Deg g 0 0 → χ g = 1) → χ ≠ 1 → (∀ g h, c₁ (g * h) = c₁ g + cy p k g * χ g * c₁ h) →
  (∀ g h, c₂ (g * h) = c₂ g + cy p k g * χ g * c₂ h) →
  ∃ a₁ a₂ b : k, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ ∀ g, a₁ * c₁ g + a₂ * c₂ g = (cy p k g * χ g - 1) * b
def NonsplitCrystallineExtension : Prop := ∀ (E : PadicCoeffField p) (α β : Γ p →* (OE E)ˣ), FiniteDimensional ℚ_[p] E → 11 ≤ p →
  Continuous (fun g => ((α g : OE E) : Qp p)) → Continuous (fun g => ((β g : OE E) : Qp p)) →
  (∀ g, Deg g 0 0 → α g = 1 ∧ cy p (OE E) g * β g = 1) →
  ∃ (ρ : Γ p → GL (Fin 2) (OE E)) (X : GL (Fin 2) (OE E)) (Y : _), IsFontaineLaffaille 1 X ![0, 1] ρ Y ∧
    (∀ g, (ρ g).val 0 0 = α g ∧ (ρ g).val 1 0 = 0 ∧ (ρ g).val 1 1 = β g) ∧
    ¬ ∃ b : OE E, ∀ g, (ρ g).val 0 1 - ((α g : OE E) - β g) * b ∈ maximalIdeal (OE E)
omit [Fact p.Prime] in
def OrdOf : Prop := (∀ (p : ℕ) [Fact p.Prime], H1 p ∧ NonsplitCrystallineExtension p) → OrdBox ∧ KhareWintenbergerLifts.T.LocalCrystallineLift
end TotallyRealModularity.FontaineLaffaille
end
end
section
open PadicHodge IsLocalRing AutomorphyLiftingStatement Polynomial IntermediateField
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.h
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_add_lt_of_lt₃ {x y : Qp p} {c : ℝ} (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x + y‖ < c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
theorem norm_add_le_of_le₅ {x y : Qp p} {c : ℝ} (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem norm_sub_lt_of_lt₃ {x y : Qp p} {c : ℝ} (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x - y‖ < c := by
  rw [sub_eq_add_neg]; exact norm_add_lt_of_lt₃ a (by rwa [norm_neg])
theorem norm_pow_sub_one_le₇ {x : Qp p} (a : ‖x‖ ≤ 1) (i : ℕ) : ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show x ^ (i + 1) - 1 = x * (x ^ i - 1) + (x - 1) by ring]
    refine norm_add_le_of_le₅ ?_ le_rfl
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) a).trans ih
theorem norm_natCast_eq_one_of_coprime₄ {n : ℕ} (h : n.Coprime p) : ‖(n : Qp p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p))]
  exact (PadicAlgCl.norm_extends p _).trans (Padic.norm_natCast_eq_one_iff.2 h.symm)
theorem n0 {n : ℕ} (h : n.Coprime p) : n ≠ 0 := by rintro rfl; exact hp.out.ne_one (by simpa using h)
theorem norm_eq_one_of_pow_eq_one_padic {x : Qp p} {n : ℕ} (h0 : n ≠ 0) (h : x ^ n = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])
theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt₈ {x : Qp p} {n : ℕ} (hn : n.Coprime p) (h : x ^ n = 1) (c : ‖x - 1‖ < 1) : x = 1 := by
  by_contra e
  have s : ∑ i ∈ Finset.range n, x ^ i = 0 := by
    have := mul_geom_sum x n
    rw [h, sub_self] at this; exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 e)
  have t : ∑ i ∈ Finset.range n, (x ^ i - 1) = -(n : Qp p) := by simp [Finset.sum_sub_distrib, s]
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range n) (f := fun i => x ^ i - 1)
    (norm_nonneg (x - 1)) fun i _ => norm_pow_sub_one_le₇ (norm_eq_one_of_pow_eq_one_padic (n0 hn) h).le i
  rw [t, norm_neg, norm_natCast_eq_one_of_coprime₄ hn] at this; linarith
def Tm (x : Qp p) : Prop := ∃ n : ℕ, n.Coprime p ∧ x ^ n = 1
theorem Tm.n {x : Qp p} (h : Tm x) : ‖x‖ = 1 := let ⟨_, a, b⟩ := h; norm_eq_one_of_pow_eq_one_padic (n0 a) b
theorem Tm.g {x : Qp p} (h : Tm x) (g : Γ p) : Tm (g x) := let ⟨n, a, b⟩ := h; ⟨n, a, by rw [← map_pow, b, map_one]⟩
theorem sep {x y : Qp p} (hx : Tm x) (hy : Tm y) (c : ‖x - y‖ < 1) : x = y := by
  have y0 : y ≠ 0 := by rintro rfl; simpa using hy.n
  have yn := hy.n
  obtain ⟨n, a, b⟩ := hx
  obtain ⟨m, a', b'⟩ := hy
  refine (div_eq_one_iff_eq y0).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt₈ (n := n * m) (Nat.Coprime.mul_left a a') ?_ ?_)
  · rw [div_pow, pow_mul, b, mul_comm, pow_mul, b']; simp
  · rwa [div_sub_one y0, norm_div, yn, div_one]
theorem near {x : Qp p} (h : ‖x‖ = 1) : ∃ n : ℕ, n.Coprime p ∧ ‖x ^ n - 1‖ < 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : Ol p, (y : Qp p) = x := ⟨⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 h.le⟩, rfl⟩
  have y0 : residue (Ol p) y ≠ 0 := fun e => (LocalLiftingRing.res_eq_zero.1 e).ne h
  obtain ⟨n, a, b⟩ := GaloisComparison.fin_order_kl (Units.mk0 _ y0)
  have b' : residue (Ol p) (y ^ n - 1) = 0 := by
    rw [map_sub, map_pow, map_one, sub_eq_zero]; simpa using congrArg Units.val b
  exact ⟨n, a, by simpa using LocalLiftingRing.res_eq_zero.1 b'⟩
theorem prim {n : ℕ} (h : n ≠ 0) : ∃ ζ : Qp p, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨h⟩
  have : NeZero (n : Qp p) := ⟨by exact_mod_cast h⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _
theorem close {x : Qp p} {n : ℕ} {r : ℝ} (h0 : n ≠ 0) (hr : 0 ≤ r) (h : ‖x ^ n - 1‖ < r ^ n) :
    ∃ w : Qp p, w ^ n = 1 ∧ ‖x - w‖ < r := by
  obtain ⟨ζ, hζ⟩ := prim (p := p) h0
  by_contra hc
  push Not at hc
  have e := hζ.pow_sub_pow_eq_prod_sub_mul x 1 (Nat.pos_of_ne_zero h0)
  rw [one_pow] at e
  rw [e, norm_prod, show r ^ n = ∏ _w ∈ nthRootsFinset n (1 : Qp p), r by
    rw [Finset.prod_const, hζ.card_nthRootsFinset]] at h
  refine h.not_ge (Finset.prod_le_prod₀ (fun _ _ => hr) fun w hw => ?_)
  rw [mul_one]; exact hc w ((mem_nthRootsFinset (Nat.pos_of_ne_zero h0) 1).1 hw)
theorem teich {x : Qp p} (h : ‖x‖ = 1) : ∃ w, Tm w ∧ ‖x - w‖ < 1 := by
  obtain ⟨n, a, b⟩ := near h
  obtain ⟨w, c, d⟩ := close (r := 1) (n0 a) zero_le_one (b.trans_eq (one_pow n).symm)
  exact ⟨w, ⟨n, a, c⟩, d⟩
theorem deg_of' {g : Γ p} (h : ∀ w, Tm w → g w = w) : Deg g 0 0 := fun x hx => by
  simp only [pow_zero, pow_one]
  rcases hx.lt_or_eq with a | a
  · exact norm_sub_lt_of_lt₃ (by rwa [norm_gal]) a
  · obtain ⟨w, b, c⟩ := teich a
    rw [show g x - x = g (x - w) - (x - w) by rw [map_sub, h w b]; ring]
    exact norm_sub_lt_of_lt₃ (by rwa [norm_gal]) c
theorem lag (s : Finset (Qp p)) (hs : ∀ r ∈ s, Tm r) (f : (Qp p)[X]) (hd : f.degree < s.card)
    (h : ∀ r ∈ s, ‖f.eval r‖ < 1) (i : ℕ) : ‖f.coeff i‖ < 1 := by
  classical
  induction s using Finset.induction_on generalizing f i with
  | empty => 
    have : f = 0 := by simpa using hd
    simp [this]
  | insert r s hr ih =>
    have e : (X - C r) * (f /ₘ (X - C r)) + C (f.eval r) = f := by
      rw [← modByMonic_X_sub_C_eq_C_eval, add_comm]; exact modByMonic_add_div _ _
    have r1 := hs r (Finset.mem_insert_self _ _)
    have fr := h r (Finset.mem_insert_self _ _)
    have k := ih (fun a b => hs a (Finset.mem_insert_of_mem b)) (f /ₘ (X - C r)) (by
      by_cases z : f /ₘ (X - C r) = 0
      · rw [z]; exact WithBot.bot_lt_coe _
      have f0 : f ≠ 0 := by rintro rfl; simp at z
      have := natDegree_divByMonic f (monic_X_sub_C r)
      have d1 : 1 ≤ f.natDegree := by
        by_contra hc
        exact z ((divByMonic_eq_zero_iff (monic_X_sub_C r)).2 (by
          rw [degree_X_sub_C, degree_eq_natDegree f0]; exact_mod_cast not_le.1 hc))
      rw [degree_eq_natDegree f0, Finset.card_insert_of_notMem hr] at hd
      rw [degree_eq_natDegree z, this, natDegree_X_sub_C]
      norm_cast at hd ⊢; omega) fun a b => by
        have a1 := hs a (Finset.mem_insert_of_mem b)
        have c : 1 ≤ ‖a - r‖ := not_lt.1 fun c => hr (sep a1 r1 c ▸ b)
        have := congrArg (eval a) e
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at this
        have t := norm_sub_lt_of_lt₃ (h a (Finset.mem_insert_of_mem b)) fr
        rw [← this, add_sub_cancel_right, norm_mul] at t
        exact (le_mul_of_one_le_left (norm_nonneg _) c).trans_lt t
    rw [← e, sub_mul, coeff_add, coeff_sub, coeff_C_mul]
    refine norm_add_lt_of_lt₃ (norm_sub_lt_of_lt₃ ?_ (by rw [norm_mul, r1.n, one_mul]; exact k i)) ?_
    · cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul]; exact k i
    · rw [coeff_C]; split_ifs <;> simp [fr]
theorem disc1 {w x : Qp p} (hw : Tm w) (hx : x ∈ ℚ_[p]⟮w⟯) (h : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : Qp p)‖ := by
  classical
  have hi : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  obtain ⟨f, rfl⟩ : ∃ f : ℚ_[p][X], aeval w f = x := by
    have : x ∈ ℚ_[p]⟮w⟯.toSubalgebra := hx
    rwa [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at this
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval ℚ_[p] w)] at h ⊢
  have hd := degree_modByMonic_lt f (minpoly.monic hi)
  generalize f %ₘ minpoly ℚ_[p] w = f at h hd
  have cj : ∀ r ∈ ((minpoly ℚ_[p] w).aroots (Qp p)).toFinset, ∃ g : Γ p, g w = r := fun r hr =>
    minpoly.exists_algEquiv_of_root' hi.isAlgebraic (mem_aroots.1 (Multiset.mem_toFinset.1 hr)).2
  have k := lag _ (fun r hr => let ⟨g, e⟩ := cj r hr; e ▸ hw.g g) (f.map (algebraMap _ (Qp p))) (by
    rw [degree_map, Multiset.toFinset_card_of_nodup (nodup_roots ((minpoly.irreducible hi).separable.map)),
      IsAlgClosed.card_aroots_eq_natDegree, ← degree_eq_natDegree (minpoly.ne_zero hi)]; exact hd) fun r hr => by
      obtain ⟨g, rfl⟩ := cj r hr
      rwa [eval_map_algebraMap, aeval_algHom_apply, norm_gal]
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have := k i
  rw [coeff_map] at this
  rw [Algebra.smul_def, norm_mul, norm_pow, hw.n, one_pow, mul_one, ← map_natCast (algebraMap ℚ_[p] (Qp p))]
  replace this := (PadicAlgCl.norm_extends p _).symm.trans_lt this
  refine ((PadicAlgCl.norm_extends p _).trans_le ?_).trans (PadicAlgCl.norm_extends p _).ge
  rw [Padic.norm_p, ← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one]; simpa using this
theorem disc {x : Qp p} (hx : ∀ g : Γ p, Deg g 0 0 → g x = x) (h : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : Qp p)‖ := by
  choose w hw using fun n : {n : ℕ // n.Coprime p} => prim (p := p) (n0 n.2)
  have m : ∀ n (y : Qp p), y ^ n.1 = 1 → y ∈ ℚ_[p]⟮w n⟯ := fun n y hy => by
    have : NeZero n.1 := ⟨n0 n.2⟩
    obtain ⟨i, -, rfl⟩ := (hw n).eq_pow_of_pow_eq_one hy
    exact pow_mem (mem_adjoin_simple_self _ _) _
  have : Nonempty {n : ℕ // n.Coprime p} := ⟨⟨1, by simp⟩⟩
  have d : Directed (· ≤ ·) fun n => ℚ_[p]⟮w n⟯ := fun a b => ⟨⟨a * b, Nat.Coprime.mul_left a.2 b.2⟩,
    adjoin_simple_le_iff.2 (m _ _ (by rw [pow_mul, (hw a).pow_eq_one, one_pow])),
    adjoin_simple_le_iff.2 (m _ _ (by rw [pow_mul', (hw b).pow_eq_one, one_pow]))⟩
  have e : x ∈ ⨆ n, ℚ_[p]⟮w n⟯ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ n, ℚ_[p]⟮w n⟯)]
    exact fun g => hx g (deg_of' fun y ⟨n, a, b⟩ => g.2 ⟨y, le_iSup (fun n => ℚ_[p]⟮w n⟯) ⟨n, a⟩ (m ⟨n, a⟩ y b)⟩)
  rw [← SetLike.mem_coe, coe_iSup_of_directed d] at e
  obtain ⟨n, e⟩ := Set.mem_iUnion.1 e
  exact disc1 ⟨n, n.2, (hw n).pow_eq_one⟩ e h
theorem exists_nat_norm_sub_lt_one_of_fixed₂ {x : Qp p} (hx : ‖x‖ ≤ 1) (h : ∀ g : Γ p, ‖g x - x‖ < 1) : ∃ n : ℕ, ‖x - n‖ < 1 := by
  rcases hx.lt_or_eq with a | a
  · exact ⟨0, by simpa using a⟩
  obtain ⟨w, b, c⟩ := teich a
  have e : ∀ g : Γ p, g w = w := fun g => sep (b.g g) b (by
    rw [show g w - w = (g x - x) - g (x - w) + (x - w) by rw [map_sub]; ring]
    exact norm_add_lt_of_lt₃ (norm_sub_lt_of_lt₃ (h g) (by rwa [norm_gal])) c)
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) w).2 e
  have y1 : ‖y‖ ≤ 1 := ((PadicAlgCl.norm_extends p _).symm.trans b.n).le
  obtain ⟨y, rfl⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = y := ⟨⟨y, y1⟩, rfl⟩
  have := PadicInt.toZMod_spec y
  rw [mem_maximalIdeal, PadicInt.mem_nonunits, ZMod.cast_eq_val] at this
  refine ⟨(PadicInt.toZMod y).val, ?_⟩
  rw [← sub_add_sub_cancel _ (algebraMap ℚ_[p] (Qp p) y), ← map_natCast (algebraMap ℚ_[p] (Qp p)), ← map_sub]
  exact norm_add_lt_of_lt₃ c ((PadicAlgCl.norm_extends p _).trans_lt (by rwa [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at this))
end TotallyRealModularity.FontaineLaffaille.h
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.o
variable {p : ℕ} [Fact p.Prime]

def r1 {A : Type} [CommRing A] (χ : Γ p → Aˣ) : Γ p → GL (Fin 1) A :=
  fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (χ g)

theorem r1_val {A : Type} [CommRing A] (χ : Γ p → Aˣ) (g : Γ p) (i j : Fin 1) : (r1 χ g).val i j = χ g := by
  fin_cases i; fin_cases j; simp [r1]

theorem cj1 {A : Type} [CommRing A] (X Z : GL (Fin 1) A) : (X * Z * X⁻¹).val 0 0 = Z.val 0 0 := by
  have e : (X * X⁻¹).val 0 0 = 1 := by rw [mul_inv_cancel]; simp
  simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero] at e ⊢
  linear_combination (Z.val 0 0) * e

open PadicHodge.Z G W TriangularMinors Polynomial in
theorem unr_of {ρ : LRep p 1} (hc : Crys ⊤ ρ) (hT : ∀ γ, HasHT ⊤ ρ γ {0}) {g : Γ p} (hg : Deg g 0 0) :
    (ρ g).val 0 0 = 1 := by
  obtain ⟨W, h6⟩ := IsAdmissibleOver.map (σ := fun g => algClosureTensorMap (σB g)) (σ' := fun g => algClosureTensorMap (σT _ g)) (coeffTensorMap _ (βT ℤ_[p]))
    (fun g => cmap_tmap_eq_tmap_cmap (βT_σ g)) hc.2
  have h1 : ∀ g ∈ (⊤ : Subgroup (Γ p)), acT σX ρ g (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val =
      (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val := fun g hg => by
    have := congrArg (·.map C) (h6 g hg)
    simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, ← σX_C] at this
    exact this
  obtain ⟨χ, X, a, b⟩ := ord_core (n := 0) hc.1 isOpen_univ le_rfl (by simpa using hT)
    (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W) h1 (fun g hg _ => h1 g hg)
    (Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      simp [NilpotentJordanBlock, Matrix.mul_apply])
  have e := (b g trivial).2 0
  rw [a g trivial hg] at e
  rw [← cj1 X, e]; simp

variable {E : PadicCoeffField p}
def cyclotomicCharacterUnits (A : Type) [CommRing A] [Algebra ℤ_[p] A] : Γ p →* Aˣ where
  toFun g := Units.map (algebraMap ℤ_[p] A).toMonoidHom (cyclotomicCharacter (Qp p) p g.toRingEquiv)
  map_one' := Units.ext (by
    have : ((1 : Γ p).toRingEquiv) = 1 := rfl
    simp [this])
  map_mul' a b := Units.ext (by
    have : ((a * b : Γ p).toRingEquiv) = a.toRingEquiv * b.toRingEquiv := rfl
    simp [this])

theorem coe_cyclotomicCharacterUnits₂ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) : (cyclotomicCharacterUnits A g : A) = cy p A g := rfl
theorem coe_cyclotomicCharacterUnits_eq_algebraMap (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) : (cyclotomicCharacterUnits A g : A) = algebraMap ℤ_[p] A (chi g) := rfl

theorem coe_cyclotomicCharacterUnits_eq_epsL (g : Γ p) : (((cyclotomicCharacterUnits (OE E) g : (OE E)ˣ) : OE E) : Qp p) = epsL g := rfl

theorem continuous_cyclotomicCharacterUnits : Continuous fun g : Γ p => (((cyclotomicCharacterUnits (OE E) g : (OE E)ˣ) : OE E) : Qp p) :=
  (by simpa using PadicHodge.W.cont_eps (p := p) 1 : Continuous fun g : Γ p => (epsL g : Qp p))

theorem rankOneRep_val_apply (χ : Γ p → (OE E)ˣ) (g : Γ p) (i j : Fin 1) : (toL (r1 χ) g).val i j = ((χ g : OE E) : Qp p) :=
  by
  change (((r1 χ g).val i j : OE E) : Qp p) = _
  rw [r1_val]

theorem isRep_r1 (χ : Γ p →* (OE E)ˣ) (hc : Continuous fun g => ((χ g : OE E) : Qp p)) : IsRepL ⊤ (toL (r1 χ)) := by
  refine ⟨isOpen_univ, fun a _ b _ => Units.ext (Matrix.ext fun i j => ?_), ?_⟩
  · fin_cases i; fin_cases j
    rw [Units.val_mul, Matrix.mul_apply]
    simp [rankOneRep_val_apply, map_mul]
  · refine Continuous.continuousOn (continuous_matrix fun i j => ?_)
    simpa only [rankOneRep_val_apply] using hc

theorem flU (hp : 11 ≤ p) (fd : FiniteDimensional ℚ_[p] E) (χ : Γ p →* (OE E)ˣ)
    (hc : Continuous fun g => ((χ g : OE E) : Qp p)) (m : ℕ) (hm : m ≤ 1)
    (hu : ∀ g, Deg g 0 0 → (cyclotomicCharacterUnits (OE E) g) ^ m * χ g = 1) :
    ∃ (X : GL (Fin 1) (OE E)) (Y : _), IsFontaineLaffaille (p := p) 1 X (fun _ => m) (r1 χ) Y := by
  set u : Γ p →* (OE E)ˣ := (cyclotomicCharacterUnits (OE E)) ^ m * χ with hu'
  have hcu : Continuous fun g => ((u g : OE E) : Qp p) := by
    have : (fun g => ((u g : OE E) : Qp p)) = fun g => (((cyclotomicCharacterUnits (OE E) g : (OE E)ˣ) : OE E) : Qp p) ^ m * ((χ g : OE E) : Qp p) := by
      funext g; simp [hu']
    rw [this]; exact (continuous_cyclotomicCharacterUnits.pow m).mul hc
  have R := isRep_r1 u hcu
  obtain ⟨C0, H0⟩ := (local_admissibility_laws p).unr 1 ⊤ (toL (r1 u)) R fun g _ hg => Units.ext (Matrix.ext fun i j => by
    fin_cases i; fin_cases j
    simp [rankOneRep_val_apply, u, hu g hg])
  obtain ⟨c1, -, -, sh⟩ := (local_admissibility_laws p).twist 1 ⊤ (toL (r1 u)) (toL (r1 χ)) (-(m : ℤ)) fun g _ => Matrix.ext fun i j => by
    fin_cases i; fin_cases j
    have e1 : ((u g : OE E) : Qp p) = (epsL g : Qp p) ^ m * ((χ g : OE E) : Qp p) := by simp [hu', coe_cyclotomicCharacterUnits_eq_epsL]
    have e2 := (epsL g).ne_zero
    simp only [Fin.zero_eta, Matrix.smul_apply, rankOneRep_val_apply, e1, _root_.zpow_neg, zpow_natCast, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
  have C1 := c1 C0
  have HT : ∀ γ i, Module.finrank (Qp p) (HodgeTateSpace ⊤ (toL (r1 χ)) γ i) = if i = m then 1 else 0 := fun γ i => by
    rw [sh, ← H0 γ (i + -(m : ℤ)), Multiset.count_replicate]
    simp only [eq_comm (a := (0 : ℤ)), add_neg_eq_zero]
  have ad : BreuilKisin.IsCrystallineWithBasis ⊤ (r1 χ) 1 := (BreuilKisin.int' p E 1 1 ⊤ (r1 χ) fd (isRep_r1 χ hc)).2 ⟨C1, fun γ i hi => by
    rw [HT] at hi
    have : i = m := by by_contra h; simp [h] at hi
    subst this; omega⟩
  obtain ⟨X, μ, Y, F⟩ := fLess' p 1 1 E (r1 χ) fd (by omega) (isRep_r1 χ hc) ad
  obtain ⟨-, -, w⟩ := fontaineLaffailleCrystalline_holds p 1 1 E X μ (r1 χ) Y fd (by omega) F
  have e : μ = fun _ => m := by
    have e1 := w (m : ℤ)
    rw [HT] at e1
    simp only [Fin.univ_val_map, if_true] at e1
    funext i
    fin_cases i
    simp at e1
    rw [Multiset.count_singleton] at e1
    split_ifs at e1 with h
    exact_mod_cast h.symm
  exact ⟨X, Y, e ▸ F⟩

section det
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n h : ℕ}

theorem periodMatrix_rank_one_unit (u : Aˣ) (m : ℕ) : (WachFrobeniusMatrix (p := p) (Matrix.GeneralLinearGroup.scalar (Fin 1) u) (fun _ => m)) 0 0 =
    aR p A u * iR p A (qt p) ^ m := by
  simp [WachFrobeniusMatrix, Matrix.mul_apply, Matrix.diagonal_apply]

theorem isFontaineLaffaille_det {X : GL (Fin n) A} {μ : Fin n → ℕ} {ρ : Γ p → GL (Fin n) A}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (H : IsFontaineLaffaille (p := p) h X μ ρ Y) :
    IsFontaineLaffaille (p := p) (n * h) (Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det X))
      (fun _ => ∑ i, μ i) (r1 fun g => Matrix.GeneralLinearGroup.det (ρ g)) (Matrix.of fun _ _ => Y.det) := by
  obtain ⟨Y', hY'⟩ := H.inv
  refine ⟨fun _ => ?_, ?_, ⟨Matrix.of fun _ _ => Y'.det, ?_⟩, fun g => ?_⟩
  · simpa using Finset.sum_le_card_nsmul Finset.univ μ h fun i _ => H.le i
  · have e := congrArg Matrix.det H.phi
    have e2 : (Y.map (mφ p A).R).det = (mφ p A).R Y.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have e3 : (X.val.map (aR p A)).det = aR p A X.val.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rw [e2, WachFrobeniusMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, e3] at e
    ext i j; fin_cases i; fin_cases j
    have e4 := periodMatrix_rank_one_unit (p := p) (Matrix.GeneralLinearGroup.det X) (∑ i, μ i)
    simp only [Fin.zero_eta, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, Fin.default_eq_zero]
    rw [e4, e]
    simp
  · have e := congrArg Matrix.det hY'
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul] at e
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, e, mul_comm h n]
  · obtain ⟨W, hW⟩ := H.gal g
    obtain ⟨w, hw⟩ := Fr.det_one_add (iR p A (mu p) ^ (p - 1)) W
    refine ⟨Matrix.of fun _ _ => w, ?_⟩
    have e := congrArg Matrix.det hW
    have e2 : (Y.map (mσ A g).R).det = (mσ A g).R Y.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have e3 : ((ρ g).val.map (aR p A)).det = aR p A (ρ g).val.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rw [Matrix.det_mul, Matrix.det_mul, e2, e3, hw] at e
    ext i j; fin_cases i; fin_cases j
    simp only [Fin.zero_eta, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, Fin.default_eq_zero, r1_val, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    exact e
end det

def tz : ZMod p →* ℤ_[p] := ((WittVector.equiv p).toRingHom.toMonoidHom).comp (WittVector.teichmuller p)

theorem ringHom_padicInt_apply_eq_toZMod (f : ℤ_[p] →+* ZMod p) (a : ℤ_[p]) : f a = PadicInt.toZMod a := by
  have h := PadicInt.toZMod_spec a
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  have e : a = c * p + ((PadicInt.toZMod a).val : ℤ_[p]) := by
    rw [hc, ZMod.natCast_val]; ring
  conv_lhs => rw [e]
  rw [map_add, map_mul, map_natCast, map_natCast]
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, ZMod.natCast_val, ZMod.cast_id', id]

theorem toZMod_lift_eq_self (x : ZMod p) : PadicInt.toZMod (tz x) = x := by
  rw [← ringHom_padicInt_apply_eq_toZMod ((WittVector.constantCoeff (p := p) (R := ZMod p)).comp (WittVector.equiv p).symm.toRingHom)]
  simp [tz]

theorem isUnit_of_toZMod {a : ℤ_[p]} (h : PadicInt.toZMod a ≠ 0) : IsUnit a := by
  by_contra hu
  exact h (RingHom.mem_ker.1 ((PadicInt.ker_toZMod (p := p)) ▸ (IsLocalRing.mem_maximalIdeal a).2 hu))

theorem norm_of_toZMod {E : PadicCoeffField p} {a b : ℤ_[p]} (h : PadicInt.toZMod a = PadicInt.toZMod b) :
    ‖((algebraMap ℤ_[p] (OE E) a : OE E) : Qp p) - (algebraMap ℤ_[p] (OE E) b : OE E)‖ < 1 := by
  have h1 : a - b ∈ maximalIdeal ℤ_[p] := (PadicInt.ker_toZMod (p := p)) ▸ RingHom.mem_ker.2 (by rw [map_sub, h, sub_self])
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : algebraMap ℤ_[p] (OE E) a - algebraMap ℤ_[p] (OE E) b = algebraMap ℤ_[p] (OE E) c * (p : OE E) := by
    rw [← map_sub, ← hc]; simp
  have h3 : (p : OE E) ∈ maximalIdeal (OE E) := (IsLocalRing.mem_maximalIdeal _).2 (FB.p1O E)
  have := FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.1 (h2 ▸ Ideal.mul_mem_left _ (algebraMap ℤ_[p] (OE E) c) h3)
  simpa using this

theorem cont_of_open {Z : Type} [TopologicalSpace Z] {f : Γ p → Z} (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p)))
    (h : ∀ g, ∀ u ∈ U, f (g * u) = f g) : Continuous f := by
  refine ((IsLocallyConstant.iff_exists_open f).2 fun g => ⟨(fun x => g⁻¹ * x) ⁻¹' U,
    hU.preimage (continuous_const.mul continuous_id), by simp [U.one_mem], fun x hx => ?_⟩).continuous
  simpa using h g _ hx

theorem coe_inv {E : PadicCoeffField p} (u : (OE E)ˣ) : (((u⁻¹ : (OE E)ˣ) : OE E) : Qp p) = (((u : (OE E)ˣ) : OE E) : Qp p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have e : ((((u⁻¹ * u : (OE E)ˣ) : OE E)) : Qp p) = 1 := by rw [inv_mul_cancel]; rfl
  rw [Units.val_mul] at e
  exact e

theorem ne_zero_u {E : PadicCoeffField p} (u : (OE E)ˣ) : (((u : (OE E)ˣ) : OE E) : Qp p) ≠ 0 := fun h => by
  have e : ((((u⁻¹ * u : (OE E)ˣ) : OE E)) : Qp p) = 1 := by rw [inv_mul_cancel]; rfl
  rw [Units.val_mul] at e
  have e' : (((u⁻¹ : (OE E)ˣ) : OE E) : Qp p) * (((u : (OE E)ˣ) : OE E) : Qp p) = 1 := e
  rw [h, mul_zero] at e'
  exact zero_ne_one e'

theorem cont_inv {E : PadicCoeffField p} (χ : Γ p →* (OE E)ˣ) (h : Continuous fun g => ((χ g : OE E) : Qp p)) :
    Continuous fun g => ((χ⁻¹ g : OE E) : Qp p) := by
  have : (fun g => ((χ⁻¹ g : OE E) : Qp p)) = fun g => (((χ g : OE E) : Qp p))⁻¹ := by
    funext g; rw [MonoidHom.inv_apply, coe_inv]
  rw [this]
  exact h.inv₀ fun g => ne_zero_u _

theorem exists_inertia_isUnit_cyclotomic_sub_one (hp : 11 ≤ p) : ∃ g : Γ p, Deg g 0 0 ∧ IsUnit (chi g - 1) := by
  by_contra! hne
  let E : PadicCoeffField p := ⊥
  have fd : FiniteDimensional ℚ_[p] E := inferInstance
  let e : Γ p →* (ZMod p)ˣ := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp (cyclotomicCharacterUnits ℤ_[p])
  have he : ∀ g, ((e g : (ZMod p)ˣ) : ZMod p) = PadicInt.toZMod (chi g) := fun g => rfl
  let t : Γ p →* (OE E)ˣ := (Units.map (algebraMap ℤ_[p] (OE E)).toMonoidHom).comp ((Units.map tz).comp e)
  have ht : ∀ g, ((t g : (OE E)ˣ) : OE E) = algebraMap ℤ_[p] (OE E) (tz (e g)) := fun g => rfl
  have ker1 : ∀ g, ‖(epsL g : Qp p) - 1‖ < 1 → e g = 1 := fun g hg => by
    refine Units.ext ?_
    by_contra h
    have u : IsUnit (chi g - 1) := isUnit_of_toZMod (by
      rw [map_sub, map_one, ← he, sub_ne_zero]; exact h)
    have := FontaineLaffailleLifts.isUnit_iff_not_norm_lt_one.1 (u.map (algebraMap ℤ_[p] (OE E)))
    apply this
    simpa [map_sub, cyclotomicCharacter_val_eq_algebraMap] using hg
  have hopen : IsOpen (e.ker : Set (Γ p)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset ?_ fun g hg => (MonoidHom.mem_ker).2 (ker1 g hg))
    have c : Continuous fun g : Γ p => ‖(epsL g : Qp p) - 1‖ := ((continuous_cyclotomicCharacterUnits (E := E)).sub continuous_const).norm
    exact (isOpen_lt c continuous_const).mem_nhds (by simp [cyclotomicCharacter_map_one])
  have t1 : ∀ g, e g = 1 → t g = 1 := fun g h => by
    change Units.map _ (Units.map tz (e g)) = 1
    rw [h, map_one, map_one]
  have hct : Continuous fun g => (((t⁻¹ g : (OE E)ˣ) : OE E) : Qp p) := cont_of_open e.ker hopen fun g u hu => by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, map_mul, t1 u ((MonoidHom.mem_ker).1 hu), mul_one]
  have hcc : Continuous fun g => ((((cyclotomicCharacterUnits (p := p) (OE E))⁻¹ g : (OE E)ˣ) : OE E) : Qp p) := by
    exact cont_inv _ continuous_cyclotomicCharacterUnits
  obtain ⟨X₀, Y₀, F₀⟩ := flU hp fd t⁻¹ hct 0 (by omega) fun g hg => by
    have : e g = 1 := Units.ext (by
      by_contra h
      refine hne g hg (isUnit_of_toZMod ?_)
      rw [map_sub, map_one, ← he, sub_ne_zero]; exact h)
    rw [pow_zero, one_mul, MonoidHom.inv_apply, t1 g this, inv_one]
  obtain ⟨X₁, Y₁, F₁⟩ := flU hp fd (cyclotomicCharacterUnits (p := p) (OE E))⁻¹ hcc 1 le_rfl fun g _ => by simp
  have := FontaineLaffailleLifts.weights_eq_of_congruent_lattices (by omega) F₀ F₁ fun γ i j => by
    rw [r1_val, r1_val]
    have h1 := norm_of_toZMod (E := E) (a := tz (e γ)) (b := chi γ) (by rw [toZMod_lift_eq_self, he])
    have h2 : ((t γ : (OE E)ˣ) : OE E) - (cyclotomicCharacterUnits (p := p) (OE E) γ : (OE E)ˣ) ∈ maximalIdeal (OE E) :=
      FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.2 h1
    have h3 : (((t⁻¹ γ : (OE E)ˣ) : OE E) - (((cyclotomicCharacterUnits (p := p) (OE E))⁻¹ γ : (OE E)ˣ) : OE E)) ∈ maximalIdeal (OE E) := by
      rw [MonoidHom.inv_apply, MonoidHom.inv_apply]
      have ha := (t γ).mul_inv
      have hb := (cyclotomicCharacterUnits (p := p) (OE E) γ).mul_inv
      have : (((t γ)⁻¹ : (OE E)ˣ) : OE E) - (((cyclotomicCharacterUnits (p := p) (OE E) γ)⁻¹ : (OE E)ˣ) : OE E) =
          -(((t γ : (OE E)ˣ) : OE E) - (cyclotomicCharacterUnits (p := p) (OE E) γ : (OE E)ˣ)) * ((((t γ)⁻¹ : (OE E)ˣ) : OE E) * (((cyclotomicCharacterUnits (p := p) (OE E) γ)⁻¹ : (OE E)ˣ) : OE E)) := by
        linear_combination (((cyclotomicCharacterUnits (p := p) (OE E) γ)⁻¹ : (OE E)ˣ) : OE E) * ha - (((t γ)⁻¹ : (OE E)ˣ) : OE E) * hb
      rw [this]
      exact Ideal.mul_mem_right _ _ (neg_mem h2)
    simpa using FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.1 h3
  simp at this
end TotallyRealModularity.FontaineLaffaille.o
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
set_option linter.unusedSimpArgs false
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.o
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

open TameTaylorWilesSystems.AinfFrobeniusEquations in
theorem mor_red {n n' : ℕ} {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (f : A →ₐ[ℤ_[p]] A') {c U : Matrix (Fin n) (Fin n') A} {W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} {Y' : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)}
    (e : c.map (aR p A) * Y' = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W)) :
    (c.map f).map (aR p A') * Y'.map (mx f).R =
      Y.map (mx f).R * ((U.map f).map (aR p A') + iR p A' (mu p) ^ (p - 1) • W.map (mx f).R) := by
  have a1 : ∀ c : Matrix (Fin n) (Fin n') A, (c.map (aR p A)).map (mx f).R = (c.map f).map (aR p A') :=
    fun c => Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _
  have a2 : ∀ b, (mx f).R (iR p A b) = iR p A' b := fun b => Mor.morphism_map_ainf _ _
  have := congrArg (·.map (mx f).R) e
  simp only [Matrix.map_mul, a1, Matrix.map_add _ (map_add _), smul_matrix_map, map_pow, a2] at this
  exact this

theorem nz_of [FiniteDimensional ℚ_[p] E] {n n' h : ℕ} {X : GL (Fin n) (OE E)} {μ : Fin n → ℕ} {ρ : Γ p → GL (Fin n) (OE E)}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E))} (F : IsFontaineLaffaille (p := p) h X μ ρ Y)
    {c U : Matrix (Fin n) (Fin n') (OE E)} {W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p (OE E))}
    {Y' : Matrix (Fin n') (Fin n') (AinfWithCoefficients p (OE E))} (hp : 2 ≤ p)
    (e : c.map (aR p (OE E)) * Y' = Y * (U.map (aR p (OE E)) + iR p (OE E) (mu p) ^ (p - 1) • W))
    (hc : ∀ i j, c i j ∈ maximalIdeal (OE E)) (i : Fin n) (j : Fin n') : U i j ∈ maximalIdeal (OE E) := by
  have := FontaineLaffailleLifts.finRes (p := p) E
  let f := AinfFrobeniusEquations.res p (OE E)
  have hk : ∀ x, f x = 0 ↔ x ∈ maximalIdeal (OE E) := fun x => by
    change residue (OE E) x = 0 ↔ _
    exact residue_eq_zero_iff x
  have K := FontaineLaffailleLifts.pkF (A := ResidueField (OE E)) (p := p) AinfFrobeniusEquations.res_p
  have e2 := mor_red f e
  obtain ⟨Q, hQ⟩ := (AinfFrobeniusEquations.IsFontaineLaffaille.map f F).inv
  have c0 : c.map f = 0 := Matrix.ext fun a b => (hk _).2 (hc a b)
  rw [c0] at e2
  have e3 : (0 : Matrix (Fin n) (Fin n') (ResidueField (OE E))).map (aR p (ResidueField (OE E))) = 0 := Matrix.ext fun _ _ => by simp
  rw [e3, Matrix.zero_mul] at e2
  set M := (U.map f).map (aR p (ResidueField (OE E))) + iR p (ResidueField (OE E)) (mu p) ^ (p - 1) • W.map (mx f).R with hM
  have s := BreuilKisin.GaloisInvariantsOfPeriods.swap (pow_mem K.nzd h) hQ
  have e4 : (iR p (ResidueField (OE E)) (mu p) ^ h) • M = (iR p (ResidueField (OE E)) (mu p) ^ h) • 0 := by
    rw [smul_zero, ← Matrix.one_mul M, ← Matrix.smul_mul, ← s, Matrix.mul_assoc, ← e2, Matrix.mul_zero]
  have e5 := BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel (pow_mem K.nzd h) e4
  have e6 := congrFun (congrFun e5 i) j
  refine (hk _).1 (K.am _ ⟨-(iR p (ResidueField (OE E)) (mu p) ^ (p - 2) * (W.map (mx f).R) i j), ?_⟩)
  have e7 : aR p (ResidueField (OE E)) (f (U i j)) + iR p (ResidueField (OE E)) (mu p) ^ (p - 1) * (W.map (mx f).R) i j = 0 := e6
  rw [show p - 1 = (p - 2) + 1 by omega, pow_succ] at e7
  linear_combination e7

def mkX {A : Type} [CommRing A] (x y : Aˣ) : GL (Fin 2) A :=
  ⟨!![(x : A), 1; 0, y], !![((x⁻¹ : Aˣ) : A), -(((x⁻¹ : Aˣ) : A) * ((y⁻¹ : Aˣ) : A)); 0, ((y⁻¹ : Aˣ) : A)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]⟩

def U1 (A : Type) [CommRing A] : Matrix (Fin 2) (Fin 1) A := fun i _ => if i = 0 then 1 else 0
def U2 (A : Type) [CommRing A] : Matrix (Fin 1) (Fin 2) A := fun _ i => if i = 1 then 1 else 0

theorem coe_det_generalLinearGroup_fin_one {A : Type} [CommRing A] (X : GL (Fin 1) A) : ((Matrix.GeneralLinearGroup.det X : Aˣ) : A) = X.val 0 0 := by
  simp [Matrix.det_fin_one]

theorem ex_tri [fd : FiniteDimensional ℚ_[p] E] (hp : 11 ≤ p) (α β : Γ p →* (OE E)ˣ)
    (cα : Continuous fun g => ((α g : OE E) : Qp p)) (cβ : Continuous fun g => ((β g : OE E) : Qp p))
    (hu : ∀ g, Deg g 0 0 → α g = 1 ∧ cyclotomicCharacterUnits (OE E) g * β g = 1) :
    ∃ (x y : (OE E)ˣ) (ρ : Γ p → GL (Fin 2) (OE E)) (Y : _), IsFontaineLaffaille (p := p) 1 (mkX x y) ![0, 1] ρ Y ∧
      ∀ g, (ρ g).val 0 0 = α g ∧ (ρ g).val 1 0 = 0 ∧ (ρ g).val 1 1 = β g := by
  obtain ⟨X₁, Y₁, F₁⟩ := flU hp fd α cα 0 (by omega) fun g hg => by simp [(hu g hg).1]
  obtain ⟨X₂, Y₂, F₂⟩ := flU hp fd β cβ 1 le_rfl fun g hg => by simpa using (hu g hg).2
  set x := Matrix.GeneralLinearGroup.det X₁ with hx
  set y := Matrix.GeneralLinearGroup.det X₂ with hy
  have hA : IsFiniteLocalPadicAlgebra p (OE E) := ⟨inferInstance, inferInstance⟩
  obtain ⟨⟨ρ₀, Y₀, F₀⟩, -, -⟩ := fLex p 2 1 (OE E) (mkX x y) ![0, 1] hA (by omega) (by intro j; fin_cases j <;> simp)
  obtain ⟨c₁, W₁, e₁, i₁⟩ := fLmor p 2 1 1 (OE E) (mkX x y) X₁ ![0, 1] (fun _ => 0) ρ₀ (r1 α) Y₀ Y₁ (U1 _) hA (by omega) F₀ F₁
    (fun i j h => absurd h (Nat.not_lt_zero _)) (by
      ext i j; fin_cases i <;> fin_cases j <;>
      simp [U1, mkX, weightScaledMatrix, Matrix.mul_apply, Fin.sum_univ_two, hx, coe_det_generalLinearGroup_fin_one])
  obtain ⟨c₂, W₂, e₂, i₂⟩ := fLmor p 1 2 1 (OE E) X₂ (mkX x y) (fun _ => 1) ![0, 1] (r1 β) ρ₀ Y₂ Y₀ (U2 _) hA (by omega) F₂ F₀
    (fun i j h => by fin_cases j <;> simp at h) (by
      ext i j; fin_cases i <;> fin_cases j <;>
      simp [U2, mkX, weightScaledMatrix, Matrix.mul_apply, Fin.sum_univ_two, hy, coe_det_generalLinearGroup_fin_one])
  have norm_one_apply_le_one₂ : (1 : OE E) ∉ maximalIdeal (OE E) := fun h => (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal _).ne_top h
  have nz₁ : ¬ ∀ i j, c₁ i j ∈ maximalIdeal (OE E) := fun h => norm_one_apply_le_one₂ (by
    simpa [U1] using nz_of F₀ (by omega) e₁ h 0 0)
  have nz₂ : ¬ ∀ i j, c₂ i j ∈ maximalIdeal (OE E) := fun h => norm_one_apply_le_one₂ (by
    simpa [U2] using nz_of F₂ (by omega) e₂ h 0 1)
  have t0 : c₂ 0 0 * c₁ 0 0 + c₂ 0 1 * c₁ 1 0 = 0 := by
    obtain ⟨g, hg, hg'⟩ := exists_inertia_isUnit_cyclotomic_sub_one (p := p) hp
    have m1 : (r1 β g).val * (c₂ * c₁) = (c₂ * c₁) * (r1 α g).val := by
      rw [← Matrix.mul_assoc, i₂ g, Matrix.mul_assoc, i₁ g, Matrix.mul_assoc]
    have m2 := congrFun (congrFun m1 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, r1_val,
      Fin.sum_univ_two] at m2
    have a1 : ((α g : (OE E)ˣ) : OE E) = 1 := by rw [(hu g hg).1]; rfl
    have a2 : (cyclotomicCharacterUnits (OE E) g : OE E) * (β g : (OE E)ˣ) = 1 := by rw [← Units.val_mul, (hu g hg).2]; rfl
    have a3 : IsUnit ((cyclotomicCharacterUnits (OE E) g : OE E) - 1) := by
      have := hg'.map (algebraMap ℤ_[p] (OE E))
      simpa [map_sub, coe_cyclotomicCharacterUnits_eq_algebraMap] using this
    rw [a1, mul_one] at m2
    refine a3.mul_left_cancel ?_
    rw [mul_zero]
    linear_combination ((cyclotomicCharacterUnits (OE E) g : OE E)) * (-m2) + (c₂ 0 0 * c₁ 0 0 + c₂ 0 1 * c₁ 1 0) * a2
  obtain ⟨v₁, v₂, hv⟩ : ∃ v₁ v₂, c₂ 0 0 * v₁ + c₂ 0 1 * v₂ = 1 := by
    by_cases hc : c₂ 0 0 ∈ maximalIdeal (OE E)
    · have h1 : c₂ 0 1 ∉ maximalIdeal (OE E) := fun hd => nz₂ fun i j => by
        fin_cases i; fin_cases j; exacts [hc, hd]
      obtain ⟨u, hu⟩ : IsUnit (c₂ 0 1) := by_contra fun h => h1 ((mem_maximalIdeal _).2 h)
      exact ⟨0, (u⁻¹ : (OE E)ˣ), by rw [← hu]; simp⟩
    · obtain ⟨u, hu⟩ : IsUnit (c₂ 0 0) := by_contra fun h => hc ((mem_maximalIdeal _).2 h)
      exact ⟨(u⁻¹ : (OE E)ˣ), 0, by rw [← hu]; simp⟩
  have ha : c₁ 0 0 = c₂ 0 1 * (c₁ 0 0 * v₂ - c₁ 1 0 * v₁) := by linear_combination v₁ * t0 - c₁ 0 0 * hv
  have hb : c₁ 1 0 = -c₂ 0 0 * (c₁ 0 0 * v₂ - c₁ 1 0 * v₁) := by linear_combination v₂ * t0 - c₁ 1 0 * hv
  have hδ : IsUnit (c₁ 0 0 * v₂ - c₁ 1 0 * v₁) := by_contra fun h => nz₁ fun i j => by
    have h' := (mem_maximalIdeal _).2 h
    fin_cases i <;> fin_cases j
    · exact ha ▸ Ideal.mul_mem_left _ _ h'
    · exact hb ▸ Ideal.mul_mem_left _ _ h'
  let T : GL (Fin 2) (OE E) := Matrix.GeneralLinearGroup.mk'' !![c₁ 0 0, v₁; c₁ 1 0, v₂] (by
    rw [Matrix.det_fin_two_of]
    convert hδ using 1
    ring)
  have hTv : T.val = !![c₁ 0 0, v₁; c₁ 1 0, v₂] := rfl
  have hT1 : T.val * U1 (OE E) = c₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hTv, U1, Matrix.mul_apply, Fin.sum_univ_two]
  have hT2 : c₂ * T.val = U2 (OE E) := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · simpa [hTv, U2, Matrix.mul_apply, Fin.sum_univ_two] using t0
    · simpa [hTv, U2, Matrix.mul_apply, Fin.sum_univ_two] using hv
  have inv1 : T⁻¹.val * T.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have inv2 : T.val * T⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  refine ⟨x, y, fun g => T⁻¹ * ρ₀ g * T⁻¹⁻¹, _, AinfFrobeniusEquations.IsFontaineLaffaille.conj F₀ T⁻¹, fun g => ?_⟩
  have S : (T⁻¹ * ρ₀ g * T⁻¹⁻¹).val = T⁻¹.val * (ρ₀ g).val * T.val := by rw [inv_inv]; rfl
  have m1 : (T⁻¹.val * (ρ₀ g).val * T.val) * U1 (OE E) = U1 (OE E) * (r1 α g).val := by
    rw [Matrix.mul_assoc, hT1, Matrix.mul_assoc, i₁, ← Matrix.mul_assoc, ← hT1, ← Matrix.mul_assoc, inv1, Matrix.one_mul]
  have m2 : U2 (OE E) * (T⁻¹.val * (ρ₀ g).val * T.val) = (r1 β g).val * U2 (OE E) := by
    calc U2 (OE E) * (T⁻¹.val * (ρ₀ g).val * T.val) = c₂ * (T.val * T⁻¹.val) * (ρ₀ g).val * T.val := by
          rw [← hT2]; simp only [Matrix.mul_assoc]
      _ = c₂ * (ρ₀ g).val * T.val := by rw [inv2, Matrix.mul_one]
      _ = _ := by rw [← i₂, Matrix.mul_assoc, hT2]
  have q1 := congrFun (congrFun m1 0) 0
  have q2 := congrFun (congrFun m1 1) 0
  have q3 := congrFun (congrFun m2 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, r1_val,
    U1, U2] at q1 q2 q3
  simp at q1 q2 q3
  change (T⁻¹ * ρ₀ g * T⁻¹⁻¹).val 0 0 = _ ∧ (T⁻¹ * ρ₀ g * T⁻¹⁻¹).val 1 0 = _ ∧ (T⁻¹ * ρ₀ g * T⁻¹⁻¹).val 1 1 = _
  rw [S]
  exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two] using q1, by simpa [Matrix.mul_apply, Fin.sum_univ_two] using q2,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using q3⟩
end TotallyRealModularity.FontaineLaffaille.o
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.o
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem nonsplit [fd : FiniteDimensional ℚ_[p] E] (hp : 11 ≤ p) {x y : (OE E)ˣ} {ρ : Γ p → GL (Fin 2) (OE E)}
    {Y : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p (OE E))} (F : IsFontaineLaffaille (p := p) 1 (mkX x y) ![0, 1] ρ Y) (α β : Γ p →* (OE E)ˣ)
    (ht : ∀ g, (ρ g).val 0 0 = α g ∧ (ρ g).val 1 0 = 0 ∧ (ρ g).val 1 1 = β g)
    (hu : ∀ g, Deg g 0 0 → cyclotomicCharacterUnits (OE E) g * β g = 1) :
    ¬ ∃ b : OE E, ∀ g, (ρ g).val 0 1 - ((α g : OE E) - β g) * b ∈ maximalIdeal (OE E) := by
  rintro ⟨b, hb⟩
  have := FontaineLaffailleLifts.finRes (p := p) E
  have := Fr.fin_res (l := p) E
  set f := AinfFrobeniusEquations.res p (OE E) with hf
  have hk : ∀ x, x ∈ maximalIdeal (OE E) → f x = 0 := fun x h => by
    change residue (OE E) x = 0
    exact (residue_eq_zero_iff x).2 h
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map f F
  set ρb := BreuilKisin.psh f.toRingHom ρ with hρb
  have e00 : ∀ g, (ρb g).val 0 0 = f (α g) := fun g => by
    change f ((ρ g).val 0 0) = _; rw [(ht g).1]
  have e10 : ∀ g, (ρb g).val 1 0 = 0 := fun g => by
    change f ((ρ g).val 1 0) = _; rw [(ht g).2.1, map_zero]
  have e11 : ∀ g, (ρb g).val 1 1 = f (β g) := fun g => by
    change f ((ρ g).val 1 1) = _; rw [(ht g).2.2]
  have e01 : ∀ g, (ρb g).val 0 1 = (f (α g) - f (β g)) * f b := fun g => by
    have := hk _ (hb g)
    rw [map_sub, map_mul, map_sub, sub_eq_zero] at this
    exact this
  set w : Fin 2 → ResidueField (OE E) := ![-(f b), 1] with hw
  have key : ∀ g, (ρb g).val *ᵥ w = f (β g) • w := fun g => by
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw, e00, e01]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw, e10, e11]
  have w0 : w ≠ 0 := fun h => by simpa [hw] using congrFun h 1
  obtain ⟨n', X', μ', U, c, ρ', Y', W, F', fil, hX, hc, hr, hinj, hst⟩ := fLsub' p 2 1 (ResidueField (OE E)) _ ![0, 1] ρb _
    (Submodule.span _ {w}) inferInstance (by omega) F1 (fun g v hv => by
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [Matrix.mulVec_smul, key, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  have hn : n' = 1 := by
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [hr, finrank_span_singleton w0, Module.finrank_fin_fun] at h1
    exact h1.symm
  subst hn
  have hv : c.mulVecLin (fun _ => 1) ∈ Submodule.span (ResidueField (OE E)) {w} := hr ▸ LinearMap.mem_range_self _ _
  obtain ⟨t, htw⟩ := Submodule.mem_span_singleton.1 hv
  have c0 : ∀ i, c i 0 = t * w i := fun i => by
    have := congrFun htw i
    simpa [Matrix.mulVec, dotProduct] using this.symm
  have t0 : t ≠ 0 := fun h => by
    rw [h, zero_smul] at htw
    have := hinj (a₁ := fun _ => 1) (a₂ := 0) (by rw [map_zero, ← htw])
    simpa using congrFun this 0
  have eq := Fr.equiv_of (fLmor p) (by omega) F1 F' fil hX hc
  have vb : ∀ g, (ρ' g).val 0 0 = f (β g) := fun g => by
    have := congrFun (congrFun (eq g) 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, c0,
      e10, e11] at this
    simp only [hw, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    refine mul_left_cancel₀ t0 ?_
    linear_combination -this
  obtain ⟨g, hg, hg'⟩ := exists_inertia_isUnit_cyclotomic_sub_one (p := p) hp
  have d := Fr.det_of_isFontaineLaffaille F' hg
  rw [Matrix.det_fin_one, vb, Fin.sum_univ_one] at d
  have hc1 : algebraMap ℤ_[p] (ResidueField (OE E)) (chi g) * f (β g) = 1 := by
    have h1 := congrArg f (congrArg Units.val (hu g hg))
    rw [Units.val_mul, map_mul, coe_cyclotomicCharacterUnits_eq_algebraMap, AlgHom.commutes] at h1
    simpa using h1
  have hu1 : algebraMap ℤ_[p] (ResidueField (OE E)) (chi g) ≠ 1 := fun h => by
    have := hg'.map (algebraMap ℤ_[p] (ResidueField (OE E)))
    rw [map_sub, h, map_one, sub_self] at this
    exact not_isUnit_zero this
  have m1 : μ' 0 = 1 := by
    have le := F'.le 0
    interval_cases h : μ' 0
    · exfalso
      rw [pow_zero, mul_one] at d
      rw [d, mul_one] at hc1
      exact hu1 hc1
    · rfl
  have u00 : U 0 0 = 0 := fil 0 0 (by simp [m1])
  have u10 : U 1 0 ≠ 0 := fun h => by
    have := hst 2 (fun _ => 1) (fun a _ => by
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, u00, h]) 0 (by omega)
    simp at this
  have e := congrFun (congrFun hX 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, weightScaledMatrix,
    Matrix.of_apply, u00, zero_mul, mul_zero, m1] at e
  simp [mkX] at e
  exact u10 e.symm

theorem nonsplitCrystallineExtension_holds (p : ℕ) [Fact p.Prime] : TotallyRealModularity.FontaineLaffaille.NonsplitCrystallineExtension p := by
  intro E α β fd hp cα cβ hu
  have hu' : ∀ g, Deg g 0 0 → α g = 1 ∧ cyclotomicCharacterUnits (OE E) g * β g = 1 := fun g hg =>
    ⟨(hu g hg).1, Units.ext (hu g hg).2⟩
  obtain ⟨x, y, ρ, Y, F, ht⟩ := ex_tri hp α β cα cβ hu'
  exact ⟨ρ, mkX x y, Y, F, ht, nonsplit hp F α β ht fun g hg => (hu' g hg).2⟩
end TotallyRealModularity.FontaineLaffaille.o
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.o
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem ex_open {P : Γ p → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, P g := by
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  exact ⟨_, E.fixingSubgroup_isOpen, h⟩

def psi (α : Γ p →* (OE E)ˣ) : Γ p →* (OE E)ˣ := cyclotomicCharacterUnits (OE E) * α ^ 2

theorem res_zero [FiniteDimensional ℚ_[p] E] (x : OE E) : AinfFrobeniusEquations.res p (OE E) x = 0 ↔ x ∈ maximalIdeal (OE E) := by
  change residue (OE E) x = 0 ↔ _
  exact residue_eq_zero_iff x

theorem step (hH : H1 p) (p2 : p ≠ 2) [fd : FiniteDimensional ℚ_[p] E] (α : Γ p →* (OE E)ˣ)
    (hu : ∀ g, Deg g 0 0 → α g = 1) (hne : ∃ g, (((α g : (OE E)ˣ) : OE E) ^ 2 - 1) ∉ maximalIdeal (OE E))
    {c c₁ : Γ p → OE E} (h1 : ∀ g h, c (g * h) = c g + psi α g * c h) (h2 : ∀ g h, c₁ (g * h) = c₁ g + psi α g * c₁ h)
    (cc : Continuous fun g => (c g : Qp p)) (cc₁ : Continuous fun g => (c₁ g : Qp p))
    (cα : Continuous fun g => ((α g : OE E) : Qp p))
    (hns : ¬ ∃ b : OE E, ∀ g, c₁ g - ((psi α g : OE E) - 1) * b ∈ maximalIdeal (OE E))
    {π : OE E} (hπ : maximalIdeal (OE E) = Ideal.span {π}) (π0 : π ≠ 0) {N : ℕ} {a b : OE E}
    (hab : ∀ g, π ^ N ∣ c g - a * c₁ g - ((psi α g : OE E) - 1) * b) :
    ∃ a' b' : OE E, ∀ g, π ^ (N + 1) ∣ c g - a' * c₁ g - ((psi α g : OE E) - 1) * b' := by
  choose d hd using hab
  have := FontaineLaffailleLifts.finRes (p := p) E
  have := Fr.fin_res (l := p) E
  set f := AinfFrobeniusEquations.res p (OE E) with hf
  have hψ : ∀ g h, (psi α (g * h) : OE E) = psi α g * psi α h := fun g h => by rw [map_mul]; rfl
  have dco : ∀ g h, d (g * h) = d g + psi α g * d h := fun g h => mul_left_cancel₀ (pow_ne_zero N π0) (by
    linear_combination -(hd (g * h)) + hd g + (psi α g : OE E) * hd h + h1 g h - a * h2 g h - b * hψ g h)
  let χ : Γ p →* (ResidueField (OE E))ˣ := (Units.map (f : OE E →* ResidueField (OE E))).comp (α ^ 2)
  have hχ : ∀ g, (χ g : ResidueField (OE E)) = f ((α g : OE E) ^ 2) := fun g => by
    simp [χ]
  have hfψ : ∀ g, f (psi α g) = cy p (ResidueField (OE E)) g * χ g := fun g => by
    rw [hχ]
    change f ((cyclotomicCharacterUnits (OE E) g : OE E) * (α g : OE E) ^ 2) = _
    rw [map_mul, coe_cyclotomicCharacterUnits₂]
    congr 1
  have c1 : c 1 = 0 := by
    have := h1 1 1
    simpa [psi] using this
  have c2 : c₁ 1 = 0 := by
    have := h2 1 1
    simpa [psi] using this
  have hπm : π ∈ maximalIdeal (OE E) := hπ ▸ Ideal.mem_span_singleton_self π
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ‖((π ^ (N + 1) : OE E) : Qp p)‖ := ⟨_, rfl⟩
  have hεp : 0 < ε := hε ▸ norm_pos_iff.2 (fun h => pow_ne_zero (N + 1) π0 (Subtype.ext h))
  have ev0 : ∀ {F : Γ p → ℝ} {u : ℝ}, Continuous F → F 1 < u → ∀ᶠ g in 𝓝 1, F g < u := fun hF h =>
    (hF.tendsto 1).eventually_lt_const h
  have cψ : Continuous fun g => ((psi α g : OE E) : Qp p) := by
    have : (fun g => ((psi α g : OE E) : Qp p)) = fun g => (epsL g : Qp p) * ((α g : OE E) : Qp p) ^ 2 := by
      funext g
      change (((cyclotomicCharacterUnits (OE E) g : OE E) * (α g : OE E) ^ 2 : OE E) : Qp p) = _
      simp [coe_cyclotomicCharacterUnits_eq_epsL]
    rw [this]
    exact (continuous_cyclotomicCharacterUnits (E := E)).mul (cα.pow 2)
  obtain ⟨U, hUo, hU⟩ := ex_open (((ev0 cc.norm (by simpa [c1] using hεp)).and (ev0 cc₁.norm (by simpa [c2] using hεp))).and
    ((ev0 (cψ.sub (continuous_const (y := (1 : Qp p)))).norm (u := ε) (by simpa using hεp)).and
      (ev0 (cα.sub (continuous_const (y := (1 : Qp p)))).norm (u := 1) (by simp))))
  have dv : ∀ {x : OE E}, ‖(x : Qp p)‖ < ε → π ^ (N + 1) ∣ x := fun h => FB.dvd_of_norm_le_integers E (hε ▸ h.le)
  have hαU : ∀ g ∈ U, f (α g) = 1 := fun g hg => by
    have : ((α g : OE E) - 1) ∈ maximalIdeal (OE E) := FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.2 (by simpa using (hU g hg).2.2)
    have := (res_zero _).2 this
    rwa [map_sub, map_one, sub_eq_zero] at this
  have hdU : ∀ g ∈ U, f (d g) = 0 := fun g hg => by
    obtain ⟨⟨q1, q2⟩, q3, -⟩ := hU g hg
    have q3' : π ^ (N + 1) ∣ (psi α g : OE E) - 1 := dv (by simpa using q3)
    have : π ^ (N + 1) ∣ π ^ N * d g := by
      rw [← hd g]
      exact dvd_sub (dvd_sub (dv q1) (Dvd.dvd.mul_left (dv q2) _)) (Dvd.dvd.mul_right q3' _)
    rw [pow_succ] at this
    obtain ⟨y, hy⟩ := (mul_dvd_mul_iff_left (pow_ne_zero N π0)).1 this
    exact (res_zero _).2 (hy ▸ Ideal.mul_mem_right _ _ hπm)
  have hcU : ∀ g ∈ U, f (c₁ g) = 0 := fun g hg => by
    obtain ⟨y, hy⟩ := dvd_trans (dvd_pow_self π (by omega)) (dv (hU g hg).1.2)
    exact (res_zero _).2 (hy ▸ Ideal.mul_mem_right _ _ hπm)
  obtain ⟨a₁, a₂, b₀, h0, hab'⟩ := hH (ResidueField (OE E)) χ (fun g => f (d g)) (fun g => f (c₁ g)) U p2 hUo
    (fun g hg => ⟨Units.ext (by rw [hχ, map_pow, hαU g hg]; simp), hdU g hg, hcU g hg⟩)
    (fun g hg => Units.ext (by rw [hχ, hu g hg]; simp))
    (fun h => by
      obtain ⟨g, hg⟩ := hne
      have e := hχ g
      rw [h] at e
      refine hg ((res_zero _).1 ?_)
      rw [map_sub, ← e]; simp)
    (fun g h => by simp only [dco, map_add, map_mul, hfψ])
    (fun g h => by simp only [h2, map_add, map_mul, hfψ])
  by_cases ha : a₁ = 0
  · have ha₂ : a₂ ≠ 0 := fun h => by simp [ha, h] at h0
    obtain ⟨B, hB⟩ := AinfFrobeniusEquations.res_surj (p := p) (A := OE E) (b₀ / a₂)
    refine absurd ⟨B, fun g => (res_zero _).1 ?_⟩ hns
    have e := hab' g
    rw [ha, zero_mul, zero_add] at e
    rw [map_sub, map_mul, map_sub, map_one, hfψ]
    change f (c₁ g) - (_ - 1) * f B = 0
    rw [hf, hB, ← hf]
    field_simp
    linear_combination e
  · obtain ⟨A₀, hA⟩ := AinfFrobeniusEquations.res_surj (p := p) (A := OE E) (-a₂ / a₁)
    obtain ⟨B₀, hB⟩ := AinfFrobeniusEquations.res_surj (p := p) (A := OE E) (b₀ / a₁)
    have key : ∀ g, π ∣ d g - A₀ * c₁ g - ((psi α g : OE E) - 1) * B₀ := fun g => by
      refine Ideal.mem_span_singleton.1 (hπ ▸ (res_zero _).1 ?_)
      have e := hab' g
      rw [map_sub, map_sub, map_mul, map_mul, map_sub, map_one, hfψ]
      change f (d g) - f A₀ * f (c₁ g) - (_ - 1) * f B₀ = 0
      rw [hf, hA, hB, ← hf]
      field_simp
      linear_combination e
    refine ⟨a + π ^ N * A₀, b + π ^ N * B₀, fun g => ?_⟩
    obtain ⟨y, hy⟩ := key g
    exact ⟨y, by rw [pow_succ]; linear_combination hd g + π ^ N * hy⟩

theorem cocycle_eq_mul_add_coboundary (hH : H1 p) (p2 : p ≠ 2) [fd : FiniteDimensional ℚ_[p] E] (α : Γ p →* (OE E)ˣ)
    (hu : ∀ g, Deg g 0 0 → α g = 1) (hne : ∃ g, (((α g : (OE E)ˣ) : OE E) ^ 2 - 1) ∉ maximalIdeal (OE E))
    {c c₁ : Γ p → OE E} (h1 : ∀ g h, c (g * h) = c g + psi α g * c h) (h2 : ∀ g h, c₁ (g * h) = c₁ g + psi α g * c₁ h)
    (cc : Continuous fun g => (c g : Qp p)) (cc₁ : Continuous fun g => (c₁ g : Qp p))
    (cα : Continuous fun g => ((α g : OE E) : Qp p))
    (hns : ¬ ∃ b : OE E, ∀ g, c₁ g - ((psi α g : OE E) - 1) * b ∈ maximalIdeal (OE E)) :
    ∃ a b : OE E, ∀ g, c g = a * c₁ g + ((psi α g : OE E) - 1) * b := by
  have dvr := FB.isDiscreteValuationRing_integers₄ E
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (OE E)
  have hm := hπ.maximalIdeal_eq
  have π0 := hπ.ne_zero
  have hπm : π ∈ maximalIdeal (OE E) := hm ▸ Ideal.mem_span_singleton_self π
  have Z : ∀ N, ∃ a b : OE E, ∀ g, π ^ N ∣ c g - a * c₁ g - ((psi α g : OE E) - 1) * b := fun N => by
    induction N with
    | zero => exact ⟨0, 0, fun g => by simp⟩
    | succ N ih =>
      obtain ⟨a, b, hab⟩ := ih
      exact step hH p2 α hu hne h1 h2 cc cc₁ cα hns hm π0 hab
  choose A B hAB using Z
  obtain ⟨r, hr⟩ : ∃ r, r = ‖(π : Qp p)‖ := ⟨_, rfl⟩
  have r1 : r < 1 := hr ▸ FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.1 hπm
  have r0 : 0 ≤ r := hr ▸ norm_nonneg _
  let K : Set (Qp p) := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  have Kc : IsCompact K := by
    have := LocalLiftingRing.isCompact_coefficientRing (E := E) inferInstance
    convert this using 1
    ext x; simp [LocalLiftingRing.mem_coefficientRing_iff, K]
  let G : Γ p → Qp p × Qp p → ℝ := fun g z => ‖(c g : Qp p) - z.1 * (c₁ g : Qp p) - (((psi α g : OE E) : Qp p) - 1) * z.2‖
  have Gc : ∀ g, Continuous (G g) := fun g => by
    simp only [G]
    fun_prop
  let t : ℕ → Set (Qp p × Qp p) := fun N => (K ×ˢ K) ∩ ⋂ g, {z | G g z ≤ r ^ N}
  have tcl : ∀ N, IsClosed (t N) := fun N =>
    (Kc.prod Kc).isClosed.inter (isClosed_iInter fun g => isClosed_le (Gc g) continuous_const)
  have tne : ∀ N, (t N).Nonempty := fun N => ⟨((A N : Qp p), (B N : Qp p)), ⟨⟨(A N).2, (B N).2⟩, Set.mem_iInter.2 fun g => by
    obtain ⟨y, hy⟩ := hAB N g
    have e : G g ((A N : Qp p), (B N : Qp p)) = ‖((c g - A N * c₁ g - ((psi α g : OE E) - 1) * B N : OE E) : Qp p)‖ := by
      simp [G]
    change G g _ ≤ _
    rw [e, hy]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, norm_mul, norm_pow, ← hr]
    exact mul_le_of_le_one_right (pow_nonneg r0 N) y.2.2⟩⟩
  have tde : ∀ N, t (N + 1) ⊆ t N := fun N z hz => ⟨hz.1, Set.mem_iInter.2 fun g =>
    (Set.mem_iInter.1 hz.2 g).trans (pow_le_pow_of_le_one r0 r1.le (Nat.le_succ N))⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t tde tne
    ((Kc.prod Kc).of_isClosed_subset (tcl 0) Set.inter_subset_left) tcl
  have hz' := Set.mem_iInter.1 hz
  obtain ⟨hz1, hz2⟩ := (hz' 0).1
  refine ⟨⟨z.1, hz1.1, hz1.2⟩, ⟨z.2, hz2.1, hz2.2⟩, fun g => Subtype.ext ?_⟩
  have e0 : G g z = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε r1
    have := Set.mem_iInter.1 (hz' N).2 g
    have h2 : G g z ≤ r ^ N := this
    linarith) (norm_nonneg _)
  have e1 := sub_eq_zero.1 (norm_eq_zero.1 e0)
  have e2 : (c g : Qp p) = z.1 * (c₁ g : Qp p) + (((psi α g : OE E) : Qp p) - 1) * z.2 := by linear_combination e1
  simpa using e2
end TotallyRealModularity.FontaineLaffaille.o
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.o
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def IsCrystallineWeightsZeroOne₂ (ρ : LRep p 2) : Prop := Crys ⊤ ρ ∧ DeR ⊤ ρ ∧ ∀ γ, HasHT ⊤ ρ γ (Finset.univ.val.map fun i : Fin 2 => (i.val : ℤ))

theorem ordinary_rank_two_lemma_of_isFontaineLaffaille [fd : FiniteDimensional ℚ_[p] E] (hp : 11 ≤ p) {X : GL (Fin 2) (OE E)} {ρ : Γ p → GL (Fin 2) (OE E)} {Y}
    (F : IsFontaineLaffaille (p := p) 1 X ![0, 1] ρ Y) : IsCrystallineWeightsZeroOne₂ (toL ρ) := by
  obtain ⟨c, d, w⟩ := fontaineLaffailleCrystalline_holds p 2 1 E X ![0, 1] ρ Y fd (by omega) F
  refine ⟨c, d, fun γ => ?_⟩
  have e : (fun i : Fin 2 => ((![0, 1] i : ℕ) : ℤ)) = fun i : Fin 2 => (i.val : ℤ) := by
    funext i; fin_cases i <;> rfl
  rw [e] at w
  exact Fr.ht_all w γ

theorem crystallineHodgeTate_of_conj {ρ ρ' : LRep p 2} (M : GL (Fin 2) (Qp p)) (h : IsCrystallineWeightsZeroOne₂ ρ) (e : ∀ g, ρ' g = M * ρ g * M⁻¹) : IsCrystallineWeightsZeroOne₂ ρ' := by
  obtain ⟨a, -, b, d, -⟩ := (local_admissibility_laws p).res 2 ⊤ ⊤ ρ ρ' M 1 isOpen_univ (fun _ _ => trivial) (fun g _ => by simpa using e g)
  exact ⟨a h.1, b h.2.1, fun γ => ((d ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ h.2.1)).2 γ _).1 (by simpa using h.2.2 γ)⟩

def lu (χ : Γ p → (OE E)ˣ) : Γ p → (Qp p)ˣ := fun g => Units.map ((OE E).val : OE E →* Qp p) (χ g)

theorem dg1 (χ : Γ p → (OE E)ˣ) : dgL (fun _ : Fin 1 => lu χ) = toL (r1 χ) := by
  funext g
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [rankOneRep_val_apply]
  fin_cases i; fin_cases j
  simp [dgL, lu]

theorem crystallineHodgeTate_diagonal [fd : FiniteDimensional ℚ_[p] E] (hp : 11 ≤ p) (α β : Γ p →* (OE E)ˣ)
    (cα : Continuous fun g => ((α g : OE E) : Qp p)) (cβ : Continuous fun g => ((β g : OE E) : Qp p))
    (hu : ∀ g, Deg g 0 0 → α g = 1 ∧ cyclotomicCharacterUnits (OE E) g * β g = 1) : IsCrystallineWeightsZeroOne₂ (dgL ![lu α, lu β]) := by
  obtain ⟨X₁, Y₁, F₁⟩ := flU hp fd α cα 0 (by omega) fun g hg => by simp [(hu g hg).1]
  obtain ⟨X₂, Y₂, F₂⟩ := flU hp fd β cβ 1 le_rfl fun g hg => by simpa using (hu g hg).2
  obtain ⟨c₁, d₁, w₁⟩ := fontaineLaffailleCrystalline_holds p 1 1 E X₁ _ _ Y₁ fd (by omega) F₁
  obtain ⟨c₂, d₂, w₂⟩ := fontaineLaffailleCrystalline_holds p 1 1 E X₂ _ _ Y₂ fd (by omega) F₂
  have D := (local_admissibility_laws p).diag 2 ⊤ ![lu α, lu β] isOpen_univ
  have e : ∀ l : Fin 2, Crys ⊤ (dgL fun _ : Fin 1 => (![lu α, lu β] l)) ∧ DeR ⊤ (dgL fun _ : Fin 1 => (![lu α, lu β] l)) ∧
      ∀ γ, HasHT ⊤ (dgL fun _ : Fin 1 => (![lu α, lu β] l)) γ {(l.val : ℤ)} := fun l => by
    fin_cases l
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [dg1]
      refine ⟨c₁, d₁, fun γ => ?_⟩
      simpa using Fr.ht_all w₁ γ
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [dg1]
      refine ⟨c₂, d₂, fun γ => ?_⟩
      simpa using Fr.ht_all w₂ γ
  exact ⟨D.1.2 fun l => (e l).1, D.2.1.2 fun l => (e l).2.1, fun γ => D.2.2 γ (fun i => (i.val : ℤ)) fun l =>
    ⟨(local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (e l).2.1, (e l).2.2 γ⟩⟩

theorem ex_conj {ρ ρ' : LRep p 2} {α β : Γ p → Qp p} {a b : Qp p} (a0 : a ≠ 0)
    (h : ∀ g, (ρ g).val 0 0 = α g ∧ (ρ g).val 1 0 = 0 ∧ (ρ g).val 1 1 = β g)
    (h' : ∀ g, (ρ' g).val 0 0 = α g ∧ (ρ' g).val 1 0 = 0 ∧ (ρ' g).val 1 1 = β g)
    (e : ∀ g, (ρ' g).val 0 1 = a * (ρ g).val 0 1 + (α g - β g) * b) :
    ∃ M : GL (Fin 2) (Qp p), ∀ g, ρ' g = M * ρ g * M⁻¹ := by
  let M : GL (Fin 2) (Qp p) := Matrix.GeneralLinearGroup.mk'' !![a, -b; 0, 1] (by
    rw [Matrix.det_fin_two_of]; simpa using a0)
  have hM : M.val = !![a, -b; 0, 1] := rfl
  refine ⟨M, fun g => eq_mul_inv_iff_mul_eq.2 (Units.ext (Matrix.ext fun i j => ?_))⟩
  obtain ⟨q1, q2, q3⟩ := h g
  obtain ⟨q1', q2', q3'⟩ := h' g
  simp only [Units.val_mul, hM, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [q1, q2, q3, q1', q2', q3', e g]
  · ring
  · ring

theorem continuous_matrix_entry_of_isRep {S : Γ p → GL (Fin 2) (OE E)} (h : IsRepL ⊤ (toL S)) (i j : Fin 2) :
    Continuous fun g => (((S g).val i j : OE E) : Qp p) := by
  have := continuousOn_univ.1 h.2.2
  exact this.matrix_elem i j

theorem hom_of {S : Γ p → GL (Fin 2) (OE E)} (h : IsRepL ⊤ (toL S)) (a b : Γ p) : S (a * b) = S a * S b :=
  Units.ext (Matrix.ext fun i j => Subtype.ext (by
    have := congrArg (fun M : GL (Fin 2) (Qp p) => M.val i j) (h.2.1 a trivial b trivial)
    simpa [toL, Matrix.mul_apply, Fin.sum_univ_two] using this))

theorem psi_eq {α β : Γ p →* (OE E)ˣ} (hab : ∀ g, cyclotomicCharacterUnits (OE E) g * α g * β g = 1) (g : Γ p) :
    (psi α g : OE E) = α g * ((β g)⁻¹ : (OE E)ˣ) := by
  have H := congrArg Units.val (hab g)
  simp only [Units.val_mul, Units.val_one] at H
  have hb := (β g).mul_inv
  change (cyclotomicCharacterUnits (OE E) g : OE E) * (α g : OE E) ^ 2 = _
  linear_combination (α g : OE E) * (((β g)⁻¹ : (OE E)ˣ) : OE E) * H - (α g : OE E) * (cyclotomicCharacterUnits (OE E) g : OE E) * (α g : OE E) * hb

theorem upperTriangular_cocycle_mul {α β : Γ p →* (OE E)ˣ} (hab : ∀ g, cyclotomicCharacterUnits (OE E) g * α g * β g = 1) {S : Γ p → GL (Fin 2) (OE E)}
    (hS : ∀ a b, S (a * b) = S a * S b)
    (ht : ∀ g, (S g).val 0 0 = α g ∧ (S g).val 1 0 = 0 ∧ (S g).val 1 1 = β g) (g h : Γ p) :
    (S (g * h)).val 0 1 * (((β (g * h))⁻¹ : (OE E)ˣ) : OE E) = (S g).val 0 1 * (((β g)⁻¹ : (OE E)ˣ) : OE E) +
      psi α g * ((S h).val 0 1 * (((β h)⁻¹ : (OE E)ˣ) : OE E)) := by
  have e := congrArg (fun M : GL (Fin 2) (OE E) => M.val 0 1) (hS g h)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, (ht g).1, (ht h).2.2] at e
  have hb := (β h).mul_inv
  rw [e, map_mul, mul_inv, Units.val_mul, psi_eq hab]
  linear_combination ((S g).val 0 1 * (((β g)⁻¹ : (OE E)ˣ) : OE E)) * hb

theorem crystallineHodgeTate_of_upperTriangular (hH : H1 p) (hR : NonsplitCrystallineExtension p) (hp : 11 ≤ p) [fd : FiniteDimensional ℚ_[p] E] (α β : Γ p →* (OE E)ˣ)
    (cα : Continuous fun g => ((α g : OE E) : Qp p)) (cβ : Continuous fun g => ((β g : OE E) : Qp p))
    (hab : ∀ g, cyclotomicCharacterUnits (OE E) g * α g * β g = 1) (hua : ∀ g, Deg g 0 0 → α g = 1)
    (hne : ∃ g, (((α g : (OE E)ˣ) : OE E) ^ 2 - 1) ∉ maximalIdeal (OE E))
    {τ : Γ p → GL (Fin 2) (OE E)} (hτ : IsRepL ⊤ (toL τ))
    (ht : ∀ g, (τ g).val 0 0 = α g ∧ (τ g).val 1 0 = 0 ∧ (τ g).val 1 1 = β g) : IsCrystallineWeightsZeroOne₂ (toL τ) := by
  have hu : ∀ g, Deg g 0 0 → α g = 1 ∧ cyclotomicCharacterUnits (OE E) g * β g = 1 := fun g hg => ⟨hua g hg, by
    have := hab g
    rwa [hua g hg, mul_one] at this⟩
  obtain ⟨ρ, X, Y, F, ht₂, hns⟩ := hR E α β fd hp cα cβ fun g hg => ⟨(hu g hg).1, congrArg Units.val (hu g hg).2⟩
  have hρ := (ordinary_rank_two_lemma_of_isFontaineLaffaille hp F).1.1
  have cb := cont_inv β cβ
  obtain ⟨a, b, e⟩ := cocycle_eq_mul_add_coboundary hH (by omega) α hua hne (c := fun g => (τ g).val 0 1 * (((β g)⁻¹ : (OE E)ˣ) : OE E))
    (c₁ := fun g => (ρ g).val 0 1 * (((β g)⁻¹ : (OE E)ˣ) : OE E)) (upperTriangular_cocycle_mul hab (hom_of hτ) ht) (upperTriangular_cocycle_mul hab (hom_of hρ) ht₂)
    ((continuous_matrix_entry_of_isRep hτ 0 1).mul cb) ((continuous_matrix_entry_of_isRep hρ 0 1).mul cb) cα (fun ⟨b, hb⟩ => hns ⟨b, fun g => by
      have := Ideal.mul_mem_right (β g : OE E) _ (hb g)
      convert this using 1
      rw [psi_eq hab]
      have hb' := (β g).mul_inv
      linear_combination (-(ρ g).val 0 1 + (α g : OE E) * b) * hb'⟩)
  have key : ∀ g, (τ g).val 0 1 = a * (ρ g).val 0 1 + ((α g : OE E) - β g) * b := fun g => by
    have hb' := (β g).mul_inv
    have e1 := e g
    rw [psi_eq hab] at e1
    linear_combination (β g : OE E) * e1 - ((τ g).val 0 1 - a * (ρ g).val 0 1 - (α g : OE E) * b) * hb'
  have hτe : ∀ g, (toL τ g).val 0 0 = ((α g : OE E) : Qp p) ∧ (toL τ g).val 1 0 = 0 ∧ (toL τ g).val 1 1 = ((β g : OE E) : Qp p) :=
    fun g => ⟨congrArg (fun x : OE E => (x : Qp p)) (ht g).1, congrArg (fun x : OE E => (x : Qp p)) (ht g).2.1, congrArg (fun x : OE E => (x : Qp p)) (ht g).2.2⟩
  have hκ : ∀ g, (toL τ g).val 0 1 = (a : Qp p) * (toL ρ g).val 0 1 + (((α g : OE E) : Qp p) - ((β g : OE E) : Qp p)) * b :=
    fun g => congrArg (fun x : OE E => (x : Qp p)) (key g)
  by_cases a0 : a = 0
  · obtain ⟨M, hM⟩ := ex_conj (ρ := dgL ![lu α, lu β]) (ρ' := toL τ) (α := fun g => ((α g : OE E) : Qp p))
      (β := fun g => ((β g : OE E) : Qp p)) (a := 1) (b := (b : Qp p)) one_ne_zero
      (fun g => by simp [dgL, lu]) hτe (fun g => by
        rw [hκ g, a0]
        simp [dgL])
    exact crystallineHodgeTate_of_conj M (crystallineHodgeTate_diagonal hp α β cα cβ hu) hM
  · obtain ⟨M, hM⟩ := ex_conj (ρ := toL ρ) (ρ' := toL τ) (α := fun g => ((α g : OE E) : Qp p))
      (β := fun g => ((β g : OE E) : Qp p)) (a := (a : Qp p)) (b := (b : Qp p)) (fun h => a0 (Subtype.ext h))
      (fun g => ⟨congrArg (fun x : OE E => (x : Qp p)) (ht₂ g).1, congrArg (fun x : OE E => (x : Qp p)) (ht₂ g).2.1, congrArg (fun x : OE E => (x : Qp p)) (ht₂ g).2.2⟩) hτe hκ
    exact crystallineHodgeTate_of_conj M (ordinary_rank_two_lemma_of_isFontaineLaffaille hp F) hM
end TotallyRealModularity.FontaineLaffaille.o
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.o
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem tri_chars {A : Type} [CommRing A] {S : Γ p → GL (Fin 2) A} (hS : ∀ a b, S (a * b) = S a * S b) (h1 : S 1 = 1)
    (h10 : ∀ g, (S g).val 1 0 = 0) : ∃ α β : Γ p →* Aˣ, ∀ g, (S g).val 0 0 = α g ∧ (S g).val 1 1 = β g := by
  have m0 : ∀ a b, (S (a * b)).val 0 0 = (S a).val 0 0 * (S b).val 0 0 := fun a b => by
    rw [hS]; simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
  have m1 : ∀ a b, (S (a * b)).val 1 1 = (S a).val 1 1 * (S b).val 1 1 := fun a b => by
    rw [hS]; simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
  let f0 : Γ p →* A := ⟨⟨fun g => (S g).val 0 0, by simp [h1]⟩, m0⟩
  let f1 : Γ p →* A := ⟨⟨fun g => (S g).val 1 1, by simp [h1]⟩, m1⟩
  exact ⟨f0.toHomUnits, f1.toHomUnits, fun g => ⟨rfl, rfl⟩⟩

theorem conj_rep {ρ : Γ p → GL (Fin 2) (OE E)} (hρ : IsRepL ⊤ (toL ρ)) (T : GL (Fin 2) (OE E)) :
    IsRepL ⊤ (toL fun g => T⁻¹ * ρ g * T) := by
  refine ⟨isOpen_univ, fun a _ b _ => ?_, ?_⟩
  · have := hom_of hρ a b
    simp only [toL, this, ← map_mul]
    congr 1
    group
  · have e : (fun g => (toL (fun g => T⁻¹ * ρ g * T) g).val) = fun g =>
        (Matrix.GeneralLinearGroup.map (OE E).val.toRingHom T⁻¹).val * (toL ρ g).val *
          (Matrix.GeneralLinearGroup.map (OE E).val.toRingHom T).val := by
      funext g
      simp [toL]
    rw [e]
    exact ((continuous_const.matrix_mul (continuousOn_univ.1 hρ.2.2)).matrix_mul continuous_const).continuousOn

theorem col_tri {ρ : Γ p → GL (Fin 2) (OE E)} (T : GL (Fin 2) (OE E)) (t : Γ p → Qp p)
    (h : ∀ g i, (((ρ g).val * T.val) i 0 : Qp p) = t g * (T.val i 0 : OE E)) (g : Γ p) :
    (((T⁻¹ * ρ g * T).val 0 0 : OE E) : Qp p) = t g ∧ (T⁻¹ * ρ g * T).val 1 0 = 0 := by
  have inv1 : T⁻¹.val * T.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have e : ∀ i, (((T⁻¹ * ρ g * T).val i 0 : OE E) : Qp p) = t g * (((1 : Matrix (Fin 2) (Fin 2) (OE E)) i 0 : OE E) : Qp p) := fun i => by
    rw [← inv1]
    simp only [Units.val_mul, Matrix.mul_assoc]
    rw [Matrix.mul_apply, Matrix.mul_apply (M := T⁻¹.val) (N := T.val)]
    simp only [Fin.sum_univ_two, Subalgebra.coe_add, Subalgebra.coe_mul, h]
    ring
  refine ⟨by simpa using e 0, Subtype.ext (by simpa using e 1)⟩

theorem ord_gamma (hH : H1 p) (hR : NonsplitCrystallineExtension p) (hp : 11 ≤ p) {ρL : LRep p 2} (hρ : IsRepL ⊤ ρL) (hint : IsIntegralRepOn ⊤ ρL)
    (X : GL (Fin 2) (Qp p)) (h10 : ∀ g, (X * ρL g * X⁻¹).val 1 0 = 0) (h00 : ∀ g, Deg g 0 0 → (X * ρL g * X⁻¹).val 0 0 = 1)
    (hdet : ∀ g, (epsL g : Qp p) * (ρL g).val.det = 1) (hne : ∃ g, ¬ ‖(X * ρL g * X⁻¹).val 0 0 ^ 2 - 1‖ < 1) : IsCrystallineWeightsZeroOne₂ ρL := by
  set t : Γ p → Qp p := fun g => (X * ρL g * X⁻¹).val 0 0 with ht
  set u : Fin 2 → Qp p := fun i => X⁻¹.val i 0 with hu
  have eig : ∀ g i, ((ρL g).val *ᵥ u) i = t g * u i := fun g i => by
    have e : (ρL g).val * X⁻¹.val = X⁻¹.val * (X * ρL g * X⁻¹).val := by
      rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
    have := congrFun (congrFun e i) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10] at this
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu, ht]
    rw [this]; ring
  have u0 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! h
    have e : (X * X⁻¹).val 0 0 = 1 := by rw [mul_inv_cancel]; simp
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at e
    have h0 : X⁻¹.val 0 0 = 0 := h.1
    have h1 : X⁻¹.val 1 0 = 0 := h.2
    rw [h0, h1] at e
    simp at e
  obtain ⟨w, hw, v, hv, c, c0, huv⟩ : ∃ (w : Qp p), ‖w‖ ≤ 1 ∧ ∃ v : Fin 2 → Qp p, (v = ![1, w] ∨ v = ![w, 1]) ∧
      ∃ c : Qp p, c ≠ 0 ∧ u = c • v := by
    by_cases hn : ‖u 1‖ ≤ ‖u 0‖
    · have h0 : u 0 ≠ 0 := fun h => by
        rcases u0 with h' | h'
        · exact h' h
        · rw [h, norm_zero] at hn
          exact h' (norm_le_zero_iff.1 hn)
      refine ⟨u 1 / u 0, ?_, _, Or.inl rfl, u 0, h0, ?_⟩
      · rw [norm_div]; exact div_le_one_of_le₀ hn (norm_nonneg _)
      · funext i; fin_cases i <;> simp [h0, mul_div_cancel₀]
    · have hn' := (not_le.1 hn).le
      have h0 : u 1 ≠ 0 := fun h => by
        rw [h, norm_zero] at hn
        exact hn (norm_nonneg _)
      refine ⟨u 0 / u 1, ?_, _, Or.inr rfl, u 1, h0, ?_⟩
      · rw [norm_div]; exact div_le_one_of_le₀ hn' (norm_nonneg _)
      · funext i; fin_cases i <;> simp [h0]
        field_simp
  have eigv : ∀ g i, ((ρL g).val *ᵥ v) i = t g * v i := fun g i => by
    have := eig g i
    rw [huv, Matrix.mulVec_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ c0 (by linear_combination this)
  have fd₀ : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {w} : PadicCoeffField p) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral w)
  obtain ⟨E, ρ, le, fd, e⟩ := (trans p).fld 2 ⊤ ρL hρ hint _ fd₀
  have e' : toL ρ = ρL := funext fun g => e g trivial
  let w' : OE E := ⟨w, le (IntermediateField.mem_adjoin_simple_self _ _), hw⟩
  obtain ⟨T, hT⟩ : ∃ T : GL (Fin 2) (OE E), ∀ i, ((T.val i 0 : OE E) : Qp p) = v i := by
    rcases hv with rfl | rfl
    · refine ⟨Matrix.GeneralLinearGroup.mk'' !![1, 0; w', 1] (by simp [Matrix.det_fin_two_of]), fun i => ?_⟩
      fin_cases i
      · rfl
      · rfl
    · refine ⟨Matrix.GeneralLinearGroup.mk'' !![w', 1; 1, 0] (by simp [Matrix.det_fin_two_of]), fun i => ?_⟩
      fin_cases i
      · rfl
      · rfl
  have col : ∀ g i, (((ρ g).val * T.val) i 0 : Qp p) = t g * (T.val i 0 : OE E) := fun g i => by
    rw [hT, ← eigv g i, ← e']
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hT]
    rfl
  have tri := col_tri T t col
  have hτ := conj_rep (e'.symm ▸ hρ) T
  obtain ⟨α, β, hαβ⟩ := tri_chars (hom_of hτ) (by simpa using hom_of hτ 1 1) fun g => (tri g).2
  have hαt : ∀ g, (((α g : (OE E)ˣ) : OE E) : Qp p) = t g := fun g => by
    rw [← (hαβ g).1]; exact (tri g).1
  have ht' : ∀ g, (T⁻¹ * ρ g * T).val 0 0 = α g ∧ (T⁻¹ * ρ g * T).val 1 0 = 0 ∧ (T⁻¹ * ρ g * T).val 1 1 = β g :=
    fun g => ⟨(hαβ g).1, (tri g).2, (hαβ g).2⟩
  have cα : Continuous fun g => ((α g : OE E) : Qp p) := (continuous_matrix_entry_of_isRep hτ 0 0).congr fun g => by rw [(hαβ g).1]
  have cβ : Continuous fun g => ((β g : OE E) : Qp p) := (continuous_matrix_entry_of_isRep hτ 1 1).congr fun g => by rw [(hαβ g).2]
  have hua : ∀ g, Deg g 0 0 → α g = 1 := fun g hg => Units.ext (Subtype.ext (by
    rw [hαt]; exact h00 g hg))
  have hab : ∀ g, cyclotomicCharacterUnits (OE E) g * α g * β g = 1 := fun g => Units.ext (Subtype.ext (by
    have d1 : (T⁻¹ * ρ g * T).val.det = (α g : OE E) * β g := by
      rw [Matrix.det_fin_two, (ht' g).1, (ht' g).2.1, (ht' g).2.2]; ring
    have d2 : (T⁻¹ * ρ g * T).val.det = (ρ g).val.det := by
      have i1 : T⁻¹.val.det * T.val.det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp
      simp only [Units.val_mul, Matrix.det_mul]
      linear_combination (ρ g).val.det * i1
    have d3 : ((ρ g).val.det : Qp p) = (ρL g).val.det := by
      rw [← e']
      exact RingHom.map_det (OE E).val.toRingHom (ρ g).val
    have := hdet g
    rw [← d3, ← d2, d1] at this
    simpa [mul_assoc, coe_cyclotomicCharacterUnits_eq_epsL] using this))
  have hne' : ∃ g, (((α g : (OE E)ˣ) : OE E) ^ 2 - 1) ∉ maximalIdeal (OE E) := by
    obtain ⟨g, hg⟩ := hne
    refine ⟨g, fun h => hg ?_⟩
    have := FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.1 h
    have h2 : ‖t g ^ 2 - 1‖ < 1 := by simpa [hαt] using this
    exact h2
  have C := crystallineHodgeTate_of_upperTriangular hH hR hp α β cα cβ hab hua hne' hτ ht'
  rw [← e']
  refine crystallineHodgeTate_of_conj (Matrix.GeneralLinearGroup.map (OE E).val.toRingHom T) C fun g => ?_
  simp only [toL, ← map_mul, ← map_inv]
  congr 1
  group

section
variable {l : ℕ} [Fact l.Prime]

theorem box_of {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} {σ : Rep 2 (Ol l)} (a : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k)
    (hj : Ind j P) (h : IsCrystallineWeightsZeroOne₂ (localPullbackRep j σ)) : TameTaylorWilesSystems.Box 2 1 k P σ ∧ D.dR 2 l k P σ (PolarisedDeformation.eta l 2) := by
  have top := Fr.localSubgroup_eq_top hd hj
  have hdr : D.dR 2 l k P σ (PolarisedDeformation.eta l 2) :=
    deRham_of_one_embedding (local_admissibility_laws l) hj a.1 (by rw [top]; exact h.2.1) fun γ => by rw [top]; exact h.2.2 γ
  refine ⟨⟨cris_one (local_admissibility_laws l) hj a.1 (by rw [top]; exact h.1), _, hdr, fun _ _ x hx => ?_⟩, hdr⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  fin_cases i <;> simp

theorem ordBox (hyp : ∀ (p : ℕ) [Fact p.Prime], H1 p ∧ NonsplitCrystallineExtension p) : TotallyRealModularity.OrdBox := by
  refine ⟨10, fun l _ F P R hl fdF hPm hlP hd hRep hdet ⟨X, h10, h00, g₀, hg₀, hne⟩ => ?_⟩
  have a : LocalLiftingRing.At l F P := ⟨fdF, hPm, hlP⟩
  obtain ⟨j, hj⟩ := FontaineLaffailleLifts.ex_j a
  have top := Fr.localSubgroup_eq_top hd hj
  have c := ((trans l).rep 2 P j F R hj fdF).1 hRep
  rw [top] at c
  obtain ⟨γ₀, rfl⟩ : g₀ ∈ (res j).range := by rw [(trans l).range P j hj]; exact hg₀.1
  refine (box_of a hd hj (ord_gamma (hyp l).1 (hyp l).2 (by omega) c (Fr.integral_pullback₄ R ⊤) X (fun γ => h10 _ (FontaineLaffailleLifts.mem_loc hd hj γ))
    (fun γ hγ => h00 _ ⟨((trans l).ine P j γ hj).2 hγ, (FontaineLaffailleLifts.mem_loc hd hj γ).2⟩) (fun γ => ?_) ⟨γ₀, hne⟩)).1
  have := hdet _ (FontaineLaffailleLifts.mem_loc hd hj γ)
  rwa [(trans l).eps j γ] at this
end
end TotallyRealModularity.FontaineLaffaille.o
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.o
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem alg_eq {k : Type} [CommRing k] [Algebra ℤ_[p] k] (h0 : (p : k) = 0) (θ : ZMod p →+* k) (z : ℤ_[p]) :
    algebraMap ℤ_[p] k z = θ (PadicInt.toZMod z) := by
  have h := PadicInt.toZMod_spec z
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  have e : z = c * p + ((PadicInt.toZMod z).val : ℤ_[p]) := by
    rw [hc, ZMod.natCast_val]; ring
  conv_lhs => rw [e]
  rw [map_add, map_mul, map_natCast, map_natCast, h0, mul_zero, zero_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZMod z), map_natCast]

theorem upperTriangular_cocycle_mul_commRing {A : Type} [CommRing A] {a b : Γ p →* Aˣ} {S : Γ p → GL (Fin 2) A}
    (hS : ∀ x y, S (x * y) = S x * S y)
    (h0 : ∀ g, (S g).val 0 0 = a g) (h1 : ∀ g, (S g).val 1 1 = b g) (g h : Γ p) :
    (S (g * h)).val 0 1 * (((b (g * h))⁻¹ : Aˣ) : A) = (S g).val 0 1 * (((b g)⁻¹ : Aˣ) : A) +
      (a g * ((b g)⁻¹ : Aˣ) : A) * ((S h).val 0 1 * (((b h)⁻¹ : Aˣ) : A)) := by
  have e := congrArg (fun M : GL (Fin 2) A => M.val 0 1) (hS g h)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h0 g, h1 h] at e
  have hb := (b h).mul_inv
  rw [e, map_mul, mul_inv, Units.val_mul]
  linear_combination ((S g).val 0 1 * (((b g)⁻¹ : Aˣ) : A)) * hb

theorem chars [fd : FiniteDimensional ℚ_[p] E] (θ : ZMod p →+* ResidueField (OE E))
    (a b : Γ p →* (ZMod p)ˣ) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (haU : ∀ g ∈ U, a g = 1)
    (hab : ∀ g, PadicInt.toZMod (chi g) * a g * b g = 1) :
    ∃ α β : Γ p →* (OE E)ˣ, (Continuous fun g => ((α g : OE E) : Qp p)) ∧ (Continuous fun g => ((β g : OE E) : Qp p)) ∧
      (∀ g, cyclotomicCharacterUnits (OE E) g * α g * β g = 1) ∧ (∀ g, a g = 1 → α g = 1) ∧
      (∀ g, AinfFrobeniusEquations.res p (OE E) (α g) = θ (a g)) ∧ (∀ g, AinfFrobeniusEquations.res p (OE E) (β g) = θ (b g)) := by
  let α : Γ p →* (OE E)ˣ := (Units.map (algebraMap ℤ_[p] (OE E)).toMonoidHom).comp ((Units.map tz).comp a)
  have h1 : ∀ g, a g = 1 → α g = 1 := fun g h => by
    change Units.map _ (Units.map tz (a g)) = 1
    rw [h, map_one, map_one]
  have cα : Continuous fun g => ((α g : OE E) : Qp p) := cont_of_open U hU fun g u hu => by
    rw [map_mul, h1 u (haU u hu), mul_one]
  have fα : ∀ g, AinfFrobeniusEquations.res p (OE E) (α g) = θ (a g) := fun g => by
    change AinfFrobeniusEquations.res p (OE E) (algebraMap ℤ_[p] (OE E) (tz (a g))) = _
    rw [AlgHom.commutes, alg_eq AinfFrobeniusEquations.res_p θ, toZMod_lift_eq_self]
  let γc : Γ p →* (OE E)ˣ := α * cyclotomicCharacterUnits (OE E)
  refine ⟨α, γc⁻¹, cα, ?_⟩
  have cαc : Continuous fun g => ((γc g : OE E) : Qp p) := by
    have : (fun g => ((γc g : OE E) : Qp p)) = fun g => ((α g : OE E) : Qp p) * (epsL g : Qp p) := by
      funext g; simp [γc, coe_cyclotomicCharacterUnits_eq_epsL]
    rw [this]; exact cα.mul (continuous_cyclotomicCharacterUnits (E := E))
  refine ⟨cont_inv _ cαc, fun g => ?_, h1, fα, fun g => ?_⟩
  · rw [MonoidHom.inv_apply, mul_comm (cyclotomicCharacterUnits (OE E) g)]
    exact mul_inv_cancel (γc g)
  · have e1 : AinfFrobeniusEquations.res p (OE E) ((γc g : (OE E)ˣ) : OE E) * AinfFrobeniusEquations.res p (OE E) (((γc⁻¹ g : (OE E)ˣ)) : OE E) = 1 := by
      rw [← map_mul, MonoidHom.inv_apply, Units.mul_inv, map_one]
    have e2 : AinfFrobeniusEquations.res p (OE E) ((γc g : (OE E)ˣ) : OE E) = θ (a g) * θ (PadicInt.toZMod (chi g)) := by
      change AinfFrobeniusEquations.res p (OE E) (((α g : (OE E)ˣ) : OE E) * (cyclotomicCharacterUnits (OE E) g : OE E)) = _
      rw [map_mul, fα, coe_cyclotomicCharacterUnits_eq_algebraMap, AlgHom.commutes, alg_eq AinfFrobeniusEquations.res_p θ]
    have e3 : θ (PadicInt.toZMod (chi g)) * θ (a g) * θ (b g) = 1 := by
      rw [← map_mul, ← map_mul]
      have := congrArg (fun x : ZMod p => θ x) (hab g)
      simpa using this
    rw [e2] at e1
    linear_combination (θ (b g)) * e1 - (AinfFrobeniusEquations.res p (OE E) (((γc⁻¹ g : (OE E)ˣ)) : OE E)) * e3

theorem loc_gamma (hH : H1 p) (hR : NonsplitCrystallineExtension p) (hp : 11 ≤ p) [fd : FiniteDimensional ℚ_[p] E]
    (θ : ZMod p →+* ResidueField (OE E)) (Dd : Γ p → GL (Fin 2) (ZMod p)) (B : GL (Fin 2) (ZMod p))
    (hom : ∀ a b, Dd (a * b) = Dd a * Dd b) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (hDU : ∀ g ∈ U, Dd g = 1)
    (h10 : ∀ g, (B * Dd g * B⁻¹).val 1 0 = 0) (h00 : ∀ g, Deg g 0 0 → (B * Dd g * B⁻¹).val 0 0 = 1)
    (hdet : ∀ g, PadicInt.toZMod (chi g) * (Dd g).val.det = 1) (hne : ∃ g, (B * Dd g * B⁻¹).val 0 0 ^ 2 ≠ 1) :
    ∃ ρ : Γ p → GL (Fin 2) (OE E), IsCrystallineWeightsZeroOne₂ (toL ρ) ∧
      ∀ g, Matrix.GeneralLinearGroup.map (AinfFrobeniusEquations.res p (OE E)).toRingHom (ρ g) = Matrix.GeneralLinearGroup.map θ (Dd g) := by
  have := FontaineLaffailleLifts.finRes (p := p) E
  have := Fr.fin_res (l := p) E
  set f := AinfFrobeniusEquations.res p (OE E) with hf
  set m : Γ p → GL (Fin 2) (ZMod p) := fun g => B * Dd g * B⁻¹ with hm
  have mh : ∀ a b, m (a * b) = m a * m b := fun a b => by simp only [hm, hom]; group
  have mU : ∀ g ∈ U, m g = 1 := fun g hg => by simp [hm, hDU g hg]
  obtain ⟨a, b, hab⟩ := tri_chars mh (mU 1 U.one_mem) h10
  have haU : ∀ g ∈ U, a g = 1 := fun g hg => Units.ext (by rw [← (hab g).1, mU g hg]; simp)
  have ed : ∀ g, PadicInt.toZMod (chi g) * a g * b g = 1 := fun g => by
    have d1 : (m g).val.det = (a g : ZMod p) * b g := by
      rw [Matrix.det_fin_two, (hab g).1, (hab g).2, h10 g]; ring
    have d2 : (m g).val.det = (Dd g).val.det := by
      have i1 : B⁻¹.val.det * B.val.det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp
      simp only [hm, Units.val_mul, Matrix.det_mul]
      linear_combination (Dd g).val.det * i1
    rw [mul_assoc, ← d1, d2]; exact hdet g
  obtain ⟨α, β, cα, cβ, hc, h1, fα, fβ⟩ := chars (E := E) θ a b U hU haU ed
  have hua : ∀ g, Deg g 0 0 → α g = 1 := fun g hg => h1 g (Units.ext (by rw [← (hab g).1]; exact h00 g hg))
  have hu : ∀ g, Deg g 0 0 → α g = 1 ∧ cyclotomicCharacterUnits (OE E) g * β g = 1 := fun g hg => ⟨hua g hg, by
    have := hc g
    rwa [hua g hg, mul_one] at this⟩
  obtain ⟨ρ₂, X, Y, F, ht₂, hns⟩ := hR E α β fd hp cα cβ fun g hg => ⟨(hu g hg).1, congrArg Units.val (hu g hg).2⟩
  have hρ := (ordinary_rank_two_lemma_of_isFontaineLaffaille hp F).1.1
  have iβ : ∀ g, f (((β g)⁻¹ : (OE E)ˣ) : OE E) = θ (((b g)⁻¹ : (ZMod p)ˣ) : ZMod p) := fun g => by
    have e1 : f (β g : OE E) * f (((β g)⁻¹ : (OE E)ˣ) : OE E) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have e2 : θ (b g : ZMod p) * θ (((b g)⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [fβ] at e1
    linear_combination (θ (((b g)⁻¹ : (ZMod p)ˣ) : ZMod p)) * e1 - (f (((β g)⁻¹ : (OE E)ˣ) : OE E)) * e2
  let χ : Γ p →* (ResidueField (OE E))ˣ := (Units.map (f : OE E →* ResidueField (OE E))).comp (α ^ 2)
  have hχ : ∀ g, (χ g : ResidueField (OE E)) = f ((α g : OE E) ^ 2) := fun g => by simp [χ]
  have hfψ : ∀ g, f (psi α g) = cy p (ResidueField (OE E)) g * χ g := fun g => by
    rw [hχ]
    change f ((cyclotomicCharacterUnits (OE E) g : OE E) * (α g : OE E) ^ 2) = _
    rw [map_mul, coe_cyclotomicCharacterUnits₂]
    congr 1
  have hψ : ∀ g, cy p (ResidueField (OE E)) g * χ g = θ (a g) * θ (((b g)⁻¹ : (ZMod p)ˣ) : ZMod p) := fun g => by
    rw [← hfψ, psi_eq hc, map_mul, fα, iβ]
  let C₁ : Γ p → ResidueField (OE E) := fun g => θ ((m g).val 0 1) * θ (((b g)⁻¹ : (ZMod p)ˣ) : ZMod p)
  let C₂ : Γ p → ResidueField (OE E) := fun g => f ((ρ₂ g).val 0 1) * f (((β g)⁻¹ : (OE E)ˣ) : OE E)
  have co1 : ∀ g h, C₁ (g * h) = C₁ g + cy p (ResidueField (OE E)) g * χ g * C₁ h := fun g h => by
    have e := congrArg θ (upperTriangular_cocycle_mul_commRing mh (a := a) (b := b) (fun g => (hab g).1) (fun g => (hab g).2) g h)
    simp only [map_add, map_mul] at e
    simp only [C₁, hψ, map_mul]
    exact e
  have co2 : ∀ g h, C₂ (g * h) = C₂ g + cy p (ResidueField (OE E)) g * χ g * C₂ h := fun g h => by
    have e := congrArg f (upperTriangular_cocycle_mul hc (hom_of hρ) ht₂ g h)
    simp only [map_add, map_mul, hfψ] at e
    simp only [C₂, map_mul]
    exact e
  obtain ⟨U₂, hU₂, hρU⟩ := ex_open (P := fun g => ‖(((ρ₂ g).val 0 1 : OE E) : Qp p)‖ < 1)
    (((continuous_matrix_entry_of_isRep hρ 0 1).norm.tendsto 1).eventually_lt_const (by
      have : ρ₂ 1 = 1 := by simpa using hom_of hρ 1 1
      simp [this]))
  obtain ⟨a₁, a₂, b₀, h0, hab'⟩ := hH (ResidueField (OE E)) χ C₁ C₂ (U ⊓ U₂) (by omega) (hU.inter hU₂)
    (fun g hg => ⟨Units.ext (by rw [hχ, map_pow, fα, haU g hg.1]; simp), by
        have e0 : (1 : GL (Fin 2) (ZMod p)).val 0 1 = 0 := by simp
        simp only [C₁]; rw [mU g hg.1, e0, map_zero, zero_mul],
      by simp only [C₂]; rw [(res_zero _).2 (FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.2 (hρU g hg.2)), zero_mul]⟩)
    (fun g hg => Units.ext (by rw [hχ, hua g hg]; simp))
    (fun h => by
      obtain ⟨g, hg⟩ := hne
      refine hg ?_
      have e := hχ g
      rw [h, map_pow, fα] at e
      have : θ ((a g : ZMod p) ^ 2) = θ 1 := by rw [map_pow, ← e, map_one]; rfl
      have := θ.injective this
      rw [← (hab g).1] at this
      exact this)
    co1 co2
  have hbB : ∀ g, θ (b g : ZMod p) * θ (((b g)⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := fun g => by
    rw [← map_mul, Units.mul_inv, map_one]
  have base : ∀ g, a₁ * θ ((m g).val 0 1) + a₂ * f ((ρ₂ g).val 0 1) = (θ (a g : ZMod p) - θ (b g : ZMod p)) * b₀ := fun g => by
    have e := hab' g
    simp only [C₁, C₂, hψ, iβ] at e
    linear_combination (θ (b g : ZMod p)) * e + (-(a₁ * θ ((m g).val 0 1) + a₂ * f ((ρ₂ g).val 0 1)) + θ (a g : ZMod p) * b₀) * hbB g
  have ha₁ : a₁ ≠ 0 := fun ha => by
    have ha₂ : a₂ ≠ 0 := by
      rintro rfl
      simp [ha] at h0
    obtain ⟨Bc, hB⟩ := AinfFrobeniusEquations.res_surj (p := p) (A := OE E) (b₀ / a₂)
    refine hns ⟨Bc, fun g => (res_zero _).1 ?_⟩
    have e := base g
    rw [ha, zero_mul, zero_add] at e
    rw [map_sub, map_mul, map_sub, fα, fβ]
    change f ((ρ₂ g).val 0 1) - _ * f Bc = 0
    rw [hf, hB, ← hf]
    field_simp
    linear_combination e
  obtain ⟨bb, hbb⟩ := AinfFrobeniusEquations.res_surj (p := p) (A := OE E) (b₀ / a₁)
  obtain ⟨aa, haa, aa0⟩ : ∃ aa : OE E, f aa = -a₂ / a₁ ∧ aa ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := AinfFrobeniusEquations.res_surj (p := p) (A := OE E) (-a₂ / a₁)
    by_cases h : a₀ = 0
    · refine ⟨(p : OE E), ?_, fun e => ?_⟩
      · rw [← hf] at ha₀
        rw [← ha₀, h, map_zero, map_natCast, AinfFrobeniusEquations.res_p]
      · have := congrArg (fun x : OE E => (x : Qp p)) e
        simp [npQ, (Fact.out : p.Prime).ne_zero] at this
    · exact ⟨a₀, ha₀, h⟩
  have rel : ∀ g, θ ((m g).val 0 1) = f aa * f ((ρ₂ g).val 0 1) + (θ (a g : ZMod p) - θ (b g : ZMod p)) * f bb := fun g => by
    have e := base g
    rw [haa, hf, hbb, ← hf]
    field_simp
    linear_combination e
  let ee : Γ p → OE E := fun g => aa * (ρ₂ g).val 0 1 + ((α g : OE E) - β g) * bb
  let τ : Γ p → GL (Fin 2) (OE E) := fun g => Matrix.GeneralLinearGroup.mk'' !![(α g : OE E), ee g; 0, (β g : OE E)] (by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact (α g * β g).isUnit)
  have hτv : ∀ g, (τ g).val = !![(α g : OE E), ee g; 0, (β g : OE E)] := fun g => rfl
  have C0 : ∀ x y : OE E, x = y → (x : Qp p) = y := fun _ _ h => congrArg _ h
  obtain ⟨M, hM⟩ := ex_conj (ρ := toL ρ₂) (ρ' := toL τ) (α := fun g => ((α g : OE E) : Qp p))
    (β := fun g => ((β g : OE E) : Qp p)) (a := (aa : Qp p)) (b := (bb : Qp p)) (fun h => aa0 (Subtype.ext h))
    (fun g => ⟨C0 _ _ (ht₂ g).1, C0 _ _ (ht₂ g).2.1, C0 _ _ (ht₂ g).2.2⟩)
    (fun g => ⟨C0 ((τ g).val 0 0) _ (by rw [hτv]; rfl), C0 ((τ g).val 1 0) 0 (by rw [hτv]; rfl),
      C0 ((τ g).val 1 1) _ (by rw [hτv]; rfl)⟩)
    (fun g => C0 ((τ g).val 0 1) (aa * (ρ₂ g).val 0 1 + ((α g : OE E) - β g) * bb) (by rw [hτv]; rfl))
  have Cτ := crystallineHodgeTate_of_conj M (ordinary_rank_two_lemma_of_isFontaineLaffaille hp F) hM
  have fα' : ∀ g, f (α g : OE E) = θ (a g) := fα
  have fβ' : ∀ g, f (β g : OE E) = θ (b g) := fβ
  have fτ : ∀ g, Matrix.GeneralLinearGroup.map f.toRingHom (τ g) = Matrix.GeneralLinearGroup.map θ (m g) := fun g =>
    Units.ext (Matrix.ext fun i j => by
      change f ((τ g).val i j) = θ ((m g).val i j)
      rw [hτv]
      fin_cases i <;> fin_cases j
      · change f (α g : OE E) = θ ((m g).val 0 0)
        rw [(hab g).1, fα']
      · change f (ee g) = θ ((m g).val 0 1)
        simp only [ee, map_add, map_mul, map_sub, fα', fβ']
        exact (rel g).symm
      · change f 0 = θ ((m g).val 1 0)
        rw [h10 g, map_zero, map_zero]
      · change f (β g : OE E) = θ ((m g).val 1 1)
        rw [(hab g).2, fβ'])
  obtain ⟨Bt, hBt⟩ := AinfFrobeniusEquations.lift_GL f.toRingHom AinfFrobeniusEquations.res_surj (Matrix.GeneralLinearGroup.map θ B)
  refine ⟨fun g => Bt⁻¹ * τ g * Bt, crystallineHodgeTate_of_conj (Matrix.GeneralLinearGroup.map (OE E).val.toRingHom Bt⁻¹) Cτ fun g => ?_, fun g => ?_⟩
  · simp only [toL, map_mul, map_inv, inv_inv]
  · simp only [map_mul, map_inv, hBt, fτ, hm]
    group
end TotallyRealModularity.FontaineLaffaille.o
end
end
