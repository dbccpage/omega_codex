import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

def ScalarMatrixHomGL (k : ℕ) (K : Type) [Field K] : Kˣ →* GL (Fin k) K :=
  Units.map (Matrix.scalar (Fin k) : K →+* Matrix (Fin k) (Fin k) K).toMonoidHom

theorem scalarMatrixHom_mul_comm (u : Kˣ) (M : GL (Fin k) K) : ScalarMatrixHomGL k K u * M = M * ScalarMatrixHomGL k K u := by
  apply Units.ext
  show Matrix.scalar (Fin k) (u : K) * M.val = M.val * Matrix.scalar (Fin k) (u : K)
  exact (Matrix.scalar_commute (u : K) (fun r => Commute.all _ r) M.val).eq

def CentralElementAtPlace (V₀ : P ka K) (t : Kˣ) (m : ℤ) : Fam ka K k := Pi.mulSingle V₀ (ScalarMatrixHomGL k K (t ^ m))

theorem centralElementAtPlace_mul_comm (V₀ : P ka K) (t : Kˣ) (m : ℤ) (x : Fam ka K k) :
    CentralElementAtPlace V₀ t m * x = x * CentralElementAtPlace V₀ t m := by
  funext V
  simp only [Pi.mul_apply, CentralElementAtPlace, Pi.mulSingle_apply]
  split_ifs with h
  · exact scalarMatrixHom_mul_comm _ _
  · simp

theorem centralElementAtPlace_add (V₀ : P ka K) (t : Kˣ) (m m' : ℤ) :
    (CentralElementAtPlace V₀ t m : Fam ka K k) * CentralElementAtPlace V₀ t m' = CentralElementAtPlace V₀ t (m + m') := by
  simp only [CentralElementAtPlace, ← Pi.mulSingle_mul, zpow_add, map_mul]

theorem centralElementAtPlace_zero (V₀ : P ka K) (t : Kˣ) : (CentralElementAtPlace V₀ t 0 : Fam ka K k) = 1 := by
  simp [CentralElementAtPlace]

theorem isAdelicFamily_centralElementAtPlace (V₀ : P ka K) (t : Kˣ) (m : ℤ) : IsAdelicFamily (CentralElementAtPlace V₀ t m : Fam ka K k) := by
  refine Set.Finite.subset (Set.finite_singleton V₀) fun V hV => ?_
  by_contra h
  rw [Set.mem_singleton_iff] at h
  apply hV
  have : (CentralElementAtPlace V₀ t m : Fam ka K k) V = 1 := by simp [CentralElementAtPlace, h]
  rw [this]
  exact one_mem _

theorem valuation_eq_of_isUniformizer₃ {V : P ka K} {t t' : K} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem isDeg_mul_add₂ {g h : Fam ka K k} {d e : ℤ} (hg : IsDeg g d) (hh : IsDeg h e) : IsDeg (g * h) (d + e) := by
  obtain ⟨D, hD, hDv⟩ := hg
  obtain ⟨E, hE, hEv⟩ := hh
  refine ⟨D + E, ?_, fun V t ht => ?_⟩
  · rw [← hD, ← hE]; exact (B.degHom ka K).map_add D E
  · have h0 := B.Voc_unif_ne_zero V ht
    simp only [Pi.mul_apply, Units.val_mul, Matrix.det_mul, map_mul, hDv V t ht, hEv V t ht, Finsupp.add_apply]
    rw [zpow_add₀ h0]

theorem isDeg_centralElementAtPlace (V₀ : P ka K) (t : Kˣ) (ht : B.IsUnif V₀ (t : K)) (m : ℤ) :
    IsDeg (CentralElementAtPlace V₀ t m : Fam ka K k) (m * k * V₀.deg) := by
  refine ⟨Finsupp.single V₀ (m * k), ?_, fun V t' ht' => ?_⟩
  · unfold B.HDiv.deg; rw [Finsupp.sum_single_index (by simp)]
  · by_cases hV : V = V₀
    · subst hV
      simp only [CentralElementAtPlace, Pi.mulSingle_eq_same, Finsupp.single_eq_same]
      show V.1.valuation (Matrix.scalar (Fin k) ((t ^ m : Kˣ) : K)).det = _
      rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul, map_zpow₀, valuation_eq_of_isUniformizer₃ ht ht']
    · simp [CentralElementAtPlace, hV]
end PadicSections.G.FunctionFieldLanglands.B2
