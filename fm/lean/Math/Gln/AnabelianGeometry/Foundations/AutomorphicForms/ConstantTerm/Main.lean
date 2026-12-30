import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.Transitivity
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.Part03
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {a b : ℕ}

theorem blockUpperTriangularGL_mem_pj (c : GL (Fin a) K) (u) (d : GL (Fin b) K) : BlockUpperTriangularGL c u d ∈ MaximalParabolicSubgroup₂ (a + b) a K := Subgroup.subset_closure (by
  simp only [Set.mem_ofPred_eq, blockUpperTriangularGL_val, Fin.forall_fin_add]
  simp)

theorem eq_uj_of_blockUpperTriangularGL_one {n : Fam ka K (a + b)} (h : ∀ V, ∃ u, n V = BlockUpperTriangularGL 1 u 1) : n = uj a fun p V => (n V).val p.1 p.2 := by
  funext V
  obtain ⟨u, e⟩ := h V
  ext i j
  rw [uj_val_eq_one_add_upperRightAdelicMatrix, Matrix.add_apply, UpperRightAdelicMatrix, Matrix.of_apply, e, blockUpperTriangularGL_val]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.ext_iff] <;> omega

theorem uj_eq_uj_upperRightTruncation_mul_bd {j : ℕ} (hj : j ≤ a) (v : PlaceIndexedVector ka K (Fin (a + b) × Fin (a + b))) :
    uj j v = uj a (UpperRightTruncation a j v) * bd (uj j fun p => v (Prod.map (Fin.castAdd b) (Fin.castAdd b) p)) (1 : Fam ka K b) := by
  rw [← blockUnipotent_upperRightTruncation_eq hj]
  nth_rw 1 [← add_sub_cancel (UpperRightTruncation a j v) v]
  rw [uj_add₂]
  congr 1
  funext V
  ext s t
  refine Eq.trans ?_ (congrFun₂ blockUpperTriangularGL_val s t).symm
  refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;> refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;>
    simp [uj_val_eq_one_add_upperRightAdelicMatrix, UpperRightAdelicMatrix, UpperRightTruncation, Matrix.one_apply, Fin.ext_iff]
  all_goals split_ifs <;> first | omega | simp

theorem ne_zero_of_isUniformizer {V : P ka K} {t : K} (ht : B.IsUnif V t) : t ≠ 0 := by
  rintro rfl
  refine V.2.2 (eq_top_iff.2 fun x _ => by_contra fun hx => ?_)
  have h0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  have := ht.2 x⁻¹ (by
    rw [← V.1.valuation_le_one_iff, not_le] at hx
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx)
  simp [h0] at this

theorem zn_eq_zn_one_of_mem_kg {O : ValuationSubring K} {π : Kˣ} {W : GL (Fin a) K → Om} (rk : Lo.IsRightIntegralInvariant₄ O W) (n : ℕ) {u} (hu : u ∈ Lo.IntegralGeneralLinearSubgroup O a) : Lo.Zn O π n W u = Lo.Zn O π n W 1 := by
  unfold Lo.Zn
  refine Eq.trans ?_ (quot_reindex (Lo.IntegralGeneralLinearSubgroup O a) (Equiv.mulLeft u) (fun a b => by simp [mul_assoc]) (fun c => ∑ᶠ (_ : Lo.Len O π c n), W (1 * c)) fun c h hh => ?_)
  · refine finsum_congr fun c => ?_
    have := len_K (π := π) (h := c.out) (n := n) hu (one_mem _)
    rw [mul_one] at this
    simp only [Equiv.coe_mulLeft, this, one_mul]
  · have := len_K (π := π) (h := c) (n := n) (one_mem _) hh
    rw [one_mul] at this
    simp only [this, one_mul, rk _ _ hh]

theorem hecke_constant_term_of_parts : G0 → G1 → Lo.ZMu → B0 → C0 → F1 → F1b → Lo.IwasawaCartanDecomposition → ConstantTermHeckeFormula := by
  intro g0 g1 zm b0 c0 f1 fb iw ka K Om _ _ _ _ gen K0 om ψ a fr b N φ V t n x y h au hV ht hx hy hh
  have B := b0 ka K Om gen K0 om ψ a fr b
  have c := (c0 ka K Om gen K0 om ψ _ fr N φ).2 a
  have aP := c.1 (au_mono_subgroup au le_top)
  have c2 := fun g u => c.2 g u (au_mono_subgroup au le_top)
  have hK := kn_zero_iff_forall_mem_kx.1 hh
  have aB : ∀ {x : Fam ka K a} {y : Fam ka K b}, IsAdelicFamily x → IsAdelicFamily y → IsAdelicFamily (bd x y) := fun p q => (B _ 1 _ 1).2.1.2 ⟨p, q⟩
  have aH : ∀ {g : Fam ka K (a + b)}, IsAdelicFamily g → IsAdelicFamily (g * h) := fun p => adelic_mul p (ad_of_forall_mem_Kx hK)
  have R : ∀ g κ γ, γ ∈ MaximalParabolicSubgroup₂ (a + b) a K → IsAdelicFamily g → IsInPrincipalCongruenceLevel N κ → ct a φ (cst γ * g * κ * h) = ct a φ (g * h) := fun g κ γ hγ p q => by
    rw [← aP.2 _ (aH p) γ hγ (h⁻¹ * κ * h⁻¹⁻¹) fun W => cong_conj_of_mem_Kx (inv_mem (hK W)) (q W)]
    congr 1; group
  have A : ∀ x γ κ y δ κ', IsAdelicFamily x → IsAdelicFamily y → IsInPrincipalCongruenceLevel N κ → IsInPrincipalCongruenceLevel N κ' → ct a φ (bd (cst γ * x * κ) (cst δ * y * κ') * h) = ct a φ (bd x y * h) := fun x γ κ y δ κ' p q r s => by
    rw [(B _ _ _ _).1, (B _ _ _ _).1, show bd (cst γ : Fam ka K a) (cst δ) = cst (BlockUpperTriangularGL γ 0 δ) from funext fun _ => rfl]
    exact R _ _ _ (blockUpperTriangularGL_mem_pj γ 0 δ) (aB p q) (((B _ 1 _ 1).2.2.1 N).2 ⟨r, s⟩)
  have c1 : ∀ k, (cst 1 : Fam ka K k) = 1 := fun _ => rfl
  have A1 : IsLeftRightInvariantOfLevel ⊤ N fun x' => ct a φ (bd x' y * h) := ⟨au.1, fun g p γ _ κ q => by
    simpa [c1] using A g γ κ y 1 1 p hy q fun _ => cong_one₂ _ _⟩
  refine ⟨A1, ⟨au.1, fun g p γ _ κ q => by simpa [c1] using A x 1 1 g γ κ hx p (fun _ => cong_one₂ _ _) q⟩, fun h0 => ?_, ?_⟩
  · have c' := c0 ka K Om gen K0 om ψ a fr N fun x' => ct a φ (bd x' y * h)
    refine c'.1.2 ⟨A1, fun j j0 ja g hg => ?_⟩
    have c3 := fun u => (c'.2 j).2 g u (au_mono_subgroup A1 le_top) hg
    rw [← constantTerm_constantTerm_eq_zero g0 c0 f1 fb fr au ja.le (h0 j j0 ja) (aH (aB hg hy))]
    refine (average_comp_injective f1 fr (c3 _ (isAdelicVector_const 0)).1 ((Fin.castAdd_injective a b).prodMap (Fin.castAdd_injective a b))).symm.trans (average_congr_adelic fun v hv => ?_)
    rw [uj_eq_uj_upperRightTruncation_mul_bd ja.le v, mul_assoc, ← mul_assoc (bd _ _), ← (B _ _ _ _).1, one_mul]
    exact (c2 _ _ (aH (aB (adelic_mul (c3 _ fun _ => hv _).2.1 hg) hy)) (adV_upperRightTruncation hv)).2.2.symm
  obtain ⟨π, rfl⟩ : ∃ π : Kˣ, (π : K) = t := ⟨Units.mk0 t (ne_zero_of_isUniformizer ht), rfl⟩
  obtain ⟨hq, ψ', lf, -⟩ := (g1 ka K Om gen K0 om ψ 0 fr).1 V π ht
  have un : Cv.WhittakerUnfolding.IsUniformizerOfValuationSubring V.1 π := fun x => by
    rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (by simp [zero_lt_iff])]
    exact ⟨fun e => e.trans_lt ht.1, ht.2 x⟩
  let W : GL (Fin (a + b)) K → Om := fun z => ct a φ (bd x y * Pi.mulSingle V z * h)
  have aS := fun z : GL (Fin (a + b)) K => adelic_mul (aB hx hy) (adelic_mulSingle V z)
  have rk : Lo.IsRightIntegralInvariant₄ V.1 W := fun z κ hκ => by
    have := R _ (Pi.mulSingle V κ) 1 (one_mem _) (aS z) fun V' => by
      by_cases e : V' = V
      · subst e; rw [hV, Pi.mulSingle_eq_same]; exact cong_zero_of_mem_Kx hκ
      · rw [Pi.mulSingle_eq_of_ne e]; exact cong_one₂ _ _
    simpa [W, c1, Pi.mulSingle_mul, mul_assoc] using this
  have bV : ∀ (x : Fam ka K a) (y : Fam ka K b) V, bd x y V = BlockUpperTriangularGL (x V) 0 (y V) := fun _ _ _ => rfl
  have hW : ∀ c u d, W (BlockUpperTriangularGL c u d) = W (BlockUpperTriangularGL c 0 d) := fun c u d => by
    set ν : Fam ka K (a + b) := Pi.mulSingle V (BlockUpperTriangularGL 1 ((x V).val * u * (y V * d)⁻¹.val) 1) with hν
    have e := eq_uj_of_blockUpperTriangularGL_one (n := ν) fun V' => by
      by_cases e : V' = V
      · subst e; exact ⟨_, Pi.mulSingle_eq_same _ _⟩
      · exact ⟨0, (Pi.mulSingle_eq_of_ne e _).trans blockUpperTriangularGL_one.symm⟩
    have := (c2 _ (fun p V => (ν V).val p.1 p.2) (aH (aS (BlockUpperTriangularGL c 0 d))) fun p => entry_mem_adeles_of_isAdelicFamily (adelic_mulSingle _ _) _ _).2.2
    rw [← e] at this
    refine Eq.trans ?_ this
    rw [← mul_assoc]
    simp only [W]
    congr 2
    funext V'
    by_cases e : V' = V
    · subst e
      simp only [hν, Pi.mul_apply, Pi.mulSingle_eq_same, bV, blockUpperTriangularGL_mul, Matrix.mul_assoc, Units.inv_mul]
      simp
    · simp [hν, Pi.mulSingle_eq_of_ne e]
  have fi := (finite_cosets_length_and_inv_length (k := a + b) zm lf n).1
  have e1 : ct a (IntegralCosetSum V π n φ) (bd x y * h) = Lo.Zn V.1 π n W (h V) := by
    have := (average_finset_sum f1 fr (fun (c : GL (Fin (a + b)) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 (a + b)) u => φ (uj a u * (bd x y * h * Pi.mulSingle V c.out)))
      (fun c => (c2 _ _ (adelic_mul (aH (aB hx hy)) (adelic_mulSingle _ _)) (isAdelicVector_const 0)).1) (ToFinsetOfFinite {c | Lo.Len V.1 π c.out n})).2
    simp only [← finsum_mem_eq_sum_toFinsetOfFinite fi, ← mul_assoc _ (bd x y * h)] at this
    refine this.trans (finsum_congr fun c => finsum_congr fun _ => ?_)
    rw [← rk _ _ (inv_mem (hK V))]
    simp only [W, ct, mul_assoc]
    have : h * Pi.mulSingle V c.out = Pi.mulSingle V (h V * (c.out * (h V)⁻¹)) * h := by
      funext V'
      by_cases e : V' = V
      · subst e; simp [mul_assoc]
      · simp [Pi.mulSingle_eq_of_ne e]
    rw [this]
  rw [e1, zn_eq_zn_one_of_mem_kg rk n (hK V), local_coset_sum_block_formula iw zm lf un rk hW, hq]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  · rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
  refine finsum_congr fun c => finsum_congr fun _ => finsum_congr fun d => finsum_congr fun _ => ?_
  simp only [W, one_mul, (B _ _ _ _).1]
  congr 3
  funext V'
  by_cases e : V' = V
  · subst e; simp only [bV, Pi.mulSingle_eq_same]; rfl
  · simp [bV, Pi.mulSingle_eq_of_ne e, blockUpperTriangularGL_one]
end PadicSections.G.FunctionFieldLanglands.B2
