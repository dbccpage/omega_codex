import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {D D' : Type} [Group D] [Group D'] {g n : ℕ}
def wa (a b : Fin g → D) (i : ℕ) : D := ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).take i).prod
def wc (a b : Fin g → D) (c : Fin n → D) (k : ℕ) : D := wa a b g * ((List.ofFn c).take k).prod
def dA (a b : Fin g → D) (i : Fin g) : D := wa a b i * (a i * b i) * (b i)⁻¹ * (a i * b i)⁻¹ * (wa a b i)⁻¹
def dB (a b : Fin g → D) (i : Fin g) : D := wa a b i * (a i * b i) * (a i)⁻¹ * (a i * b i)⁻¹ * (wa a b i)⁻¹
def dC (a b : Fin g → D) (c : Fin n → D) (k : Fin n) : D := wc a b c k * (c k)⁻¹ * (wc a b c k)⁻¹

theorem prod_take_succ_ofFn (f : Fin n → D) (i : Fin n) : ((List.ofFn f).take (i + 1)).prod = ((List.ofFn f).take i).prod * f i := by
  rw [List.prod_take_succ _ _ (by simp)]; simp
theorem inv_mul_prod_take_eq_inv (w : D) (f h : Fin n → D) (H : ∀ i : Fin n, h i = (w * ((List.ofFn f).take i).prod) * (f i)⁻¹ * (w * ((List.ofFn f).take i).prod)⁻¹) (m : ℕ) :
    w⁻¹ * ((List.ofFn h).take m).prod = (w * ((List.ofFn f).take m).prod)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < n
    · have h1 := prod_take_succ_ofFn h ⟨m, hm⟩
      have h2 := prod_take_succ_ofFn f ⟨m, hm⟩
      simp only at h1 h2
      rw [h1, h2, ← mul_assoc, ih, H]; group
    · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at ih ⊢
      exact ih
variable (a b : Fin g → D) (c : Fin n → D)
theorem handlePrefix_zero : wa a b 0 = 1 := by simp [wa]
theorem wa_succ_eq_mul_commutator (i : Fin g) : wa a b (i + 1) = wa a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹) := prod_take_succ_ofFn _ i
theorem cuspPrefix_zero : wc a b c 0 = wa a b g := by simp [wc]
theorem cuspPrefix_succ (k : Fin n) : wc a b c (k + 1) = wc a b c k * c k := by rw [wc, prod_take_succ_ofFn, wc, mul_assoc]
theorem wc_top_eq_rel : wc a b c n = rel a b c := by
  rw [wc, wa, rel, List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
theorem wa_dual_eq_inv (i : ℕ) : wa (dA a b) (dB a b) i = (wa a b i)⁻¹ := by
  have := inv_mul_prod_take_eq_inv 1 (fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) (fun i => dA a b i * dB a b i * (dA a b i)⁻¹ * (dB a b i)⁻¹)
    (fun i => by simp only [dA, dB, wa]; group) i
  simpa [wa] using this
theorem wc_dual_eq_inv (k : ℕ) : wc (dA a b) (dB a b) (dC a b c) k = (wc a b c k)⁻¹ := by
  rw [wc, wa_dual_eq_inv]; exact inv_mul_prod_take_eq_inv _ c _ (fun _ => rfl) k
theorem rel_dual : rel (dA a b) (dB a b) (dC a b c) = (rel a b c)⁻¹ := by rw [← wc_top_eq_rel, wc_dual_eq_inv, wc_top_eq_rel]
theorem dA_involutive : dA (dA a b) (dB a b) = a := by funext i; rw [dA, wa_dual_eq_inv, dA, dB]; group
theorem dB_involutive : dB (dA a b) (dB a b) = b := by funext i; rw [dB, wa_dual_eq_inv, dA, dB]; group
theorem dC_involutive : dC (dA a b) (dB a b) (dC a b c) = c := by funext i; rw [dC, wc_dual_eq_inv, dC]; group
variable (t : D →* D')
theorem map_handlePrefix (i : ℕ) : t (wa a b i) = wa (fun i => t (a i)) (fun i => t (b i)) i := by
  simp [wa, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def]
theorem map_cuspPrefix (i : ℕ) : t (wc a b c i) = wc (fun i => t (a i)) (fun i => t (b i)) (fun i => t (c i)) i := by
  simp [wc, map_handlePrefix, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def]
theorem map_rel : t (rel a b c) = rel (fun i => t (a i)) (fun i => t (b i)) (fun i => t (c i)) := by rw [← wc_top_eq_rel, map_cuspPrefix, wc_top_eq_rel]
theorem map_firstGeneratorFamily (i) : t (dA a b i) = dA (fun i => t (a i)) (fun i => t (b i)) i := by simp [dA, map_handlePrefix]
theorem map_secondGeneratorFamily (i) : t (dB a b i) = dB (fun i => t (a i)) (fun i => t (b i)) i := by simp [dB, map_handlePrefix]
theorem map_thirdGeneratorFamily (i) : t (dC a b c i) = dC (fun i => t (a i)) (fun i => t (b i)) (fun i => t (c i)) i := by simp [dC, map_cuspPrefix]
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F)
def ProPSurfaceGroup.dual : ProPSurfaceGroup p g n F where
  a := dA S.a S.b
  b := dB S.a S.b
  c k := ⟨⟨⟨fun t => wc S.a S.b (fun i => S.c i (ofAdd 1)) k * S.c k t⁻¹ * (wc S.a S.b (fun i => S.c i (ofAdd 1)) k)⁻¹, by simp⟩,
    fun x y => by dsimp only; rw [mul_inv, map_mul]; group⟩, by
      change Continuous fun t : Multiplicative ℤ_[p] => _ * S.c k t⁻¹ * _
      fun_prop⟩
  pro := S.pro
  one := by
    have := rel_dual S.a S.b (fun i => S.c i (ofAdd 1))
    rw [S.one, inv_one] at this
    refine Eq.trans ?_ this; congr 1; funext k
    change _ * S.c k _ * _ = _
    rw [map_inv]; rfl
  univ D _ _ hD u v w h := by
    refine (existsUnique_congr fun t => and_congr_right' ?_).1 (S.univ D hD (dA u v) (dB u v) (dC u v w) (by rw [rel_dual, h, inv_one]))
    have e : ∀ k : Fin n, wc S.a S.b (fun i => S.c i (ofAdd 1)) k * S.c k (ofAdd 1)⁻¹ * (wc S.a S.b (fun i => S.c i (ofAdd 1)) k)⁻¹ =
      dC S.a S.b (fun i => S.c i (ofAdd 1)) k := fun k => by rw [map_inv]; rfl
    change _ ↔ _ ∧ _ ∧ ∀ k : Fin n, t (_ * S.c k _ * _) = _
    simp only [e, map_firstGeneratorFamily, map_secondGeneratorFamily, map_thirdGeneratorFamily]
    constructor
    · rintro ⟨h1, h2, h3⟩
      simp only [h1, h2, h3]
      exact ⟨congrFun (dA_involutive u v), congrFun (dB_involutive u v), congrFun (dC_involutive u v w)⟩
    · rintro ⟨h1, h2, h3⟩
      obtain rfl := funext h1
      obtain rfl := funext h2
      obtain rfl := funext h3
      exact ⟨fun i => (congrFun (dA_involutive (fun i => t (S.a i)) fun i => t (S.b i)) i).symm, fun i => (congrFun (dB_involutive (fun i => t (S.a i)) fun i => t (S.b i)) i).symm,
        fun i => (congrFun (dC_involutive (fun i => t (S.a i)) (fun i => t (S.b i)) fun i => t (S.c i (ofAdd 1))) i).symm⟩
theorem ProPSurfaceGroup.dual_a : S.dual.a = dA S.a S.b := rfl
theorem ProPSurfaceGroup.dual_b : S.dual.b = dB S.a S.b := rfl
theorem ProPSurfaceGroup.dual_c (k t) : S.dual.c k t = wc S.a S.b (fun i => S.c i (ofAdd 1)) k * (S.c k t)⁻¹ * (wc S.a S.b (fun i => S.c i (ofAdd 1)) k)⁻¹ := by
  rw [← map_inv]; rfl
theorem ProPSurfaceGroup.dual_c1 (k) : S.dual.c k (ofAdd 1) = dC S.a S.b (fun i => S.c i (ofAdd 1)) k := S.dual_c k _

theorem ProPSurfaceGroup.dense : Dense (Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1)) : Set F) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hg⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hO.preimage (continuous_const_mul x)) (by simpa using hg)
  have hfin : Finite (F ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨e, he⟩ := S.pro U.toOpenSubgroup
  have hD : IsPGroup p (F ⧸ U.toSubgroup) := IsPGroup.of_card (n := e) he
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : IsLocallyConstant q := by
    have : DiscreteTopology (F ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  let H := (Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1))).map q
  have hr : rel (fun i => q (S.a i)) (fun i => q (S.b i)) (fun i => q (S.c i (ofAdd 1))) = 1 := by
    rw [← map_rel S.a S.b (fun i => S.c i (ofAdd 1)) q, S.one, map_one]
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, -⟩ := S.univ H (hD.to_subgroup H) (fun i => ⟨q (S.a i), Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp))⟩)
    (fun i => ⟨q (S.b i), Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp))⟩)
    (fun i => ⟨q (S.c i (ofAdd 1)), Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))⟩)
    (H.subtype_injective (by rw [map_rel]; exact hr))
  have := (S.univ _ hD _ _ _ hr).unique (y₁ := H.subtype.comp t) (y₂ := q)
    ⟨h1.comp H.subtype, by simp [h2], by simp [h3], by simp [h4]⟩ ⟨hq, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hm : q x ∈ H := by rw [← this]; exact (t x).2
  obtain ⟨k, hk, hkg⟩ := hm
  refine ⟨k, ?_, hk⟩
  have : x⁻¹ * k ∈ U.toSubgroup := QuotientGroup.eq.1 hkg.symm
  simpa using hU this
end
def DualGeneratorsPresentation : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F),
  ∃ T : ProPSurfaceGroup p g n F, T.a = dA S.a S.b ∧ T.b = dB S.a S.b ∧
    ∀ k t, T.c k t = wc S.a S.b (fun i => S.c i (ofAdd 1)) k * (S.c k t)⁻¹ * (wc S.a S.b (fun i => S.c i (ofAdd 1)) k)⁻¹
theorem DG_of : DualGeneratorsPresentation := fun _ _ _ _ _ _ _ _ S => ⟨S.dual, rfl, rfl, S.dual_c⟩
end ProPGrothendieck.CuspidalExtension
