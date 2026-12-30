import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part04
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Part04
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k j : ℕ}

theorem pi_single_mem_RrAA (v : P ka K) (x : K) : (Pi.single v x : P ka K → K) ∈ PadicSections.K.RepartitionSpace ka K := by
  have h1 : (Pi.single v 1 : P ka K → K) ∈ PadicSections.K.RrA (0 : B.HDiv ka K) := by
    intro V t _
    by_cases h : V = v
    · subst h; simp
    · simp [h]
  have := (PadicSections.K.RepartitionSpace ka K).smul_mem x (Submodule.subset_span (Set.mem_iUnion.2 ⟨0, h1⟩))
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this

theorem uj_single_mul_eq_mul_mulSingle_conj (v : P ka K) {u : GL (Fin k) K} (hu : Lo.Up u)
    (hs : ∀ a b : Fin k, a ≠ b → u.val a b ≠ 0 → (a : ℕ) < j ∧ j ≤ b) (g : Fam ka K k) :
    uj j (fun p => Pi.single v (u.val p.1 p.2)) * g = g * Pi.mulSingle v ((g v)⁻¹ * u * g v) := by
  have e : (uj j fun p => Pi.single v (u.val p.1 p.2) : Fam ka K k) = Pi.mulSingle v u := by
    funext V; ext a b
    rw [un_uj_self _ V a b]
    by_cases h : V = v
    · subst h
      simp only [Pi.single_eq_same, Pi.mulSingle_eq_same]
      split_ifs with p q
      · rw [hu a b p.ge, if_pos p]
      · rfl
      · exact (by_contra fun H => q (hs a b p H) : u.val a b = 0).symm
    · simp [h, Matrix.one_apply]
  rw [e]
  funext V
  by_cases h : V = v
  · subst h; simp [mul_assoc]
  · simp [h]

theorem howeVector_implication_holds : ScCOf := by
  intro g1 c0 il ka K Om _ _ _ _ gen K0 om ψ k fr N v φ hN h1 h2 ⟨t, χ, ht, x0, ⟨x, hx, nx⟩, T⟩
  have := fr.1
  have hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  have t0 : t ≠ 0 := fun h => B.Voc_unif_ne_zero v ht (by rw [h, map_zero])
  lift t to Kˣ using t0.isUnit
  obtain ⟨-, ψv, fv, -⟩ := (g1 ka K Om gen K0 om ψ k fr).1 v t ht
  have fc : Lo.Fr v.1 t (χ.mulShift t) := ⟨fv.1, fv.2.1, fv.2.2.1, fv.2.2.2.1, fun y hy => x0 _ (by
    show v.1.valuation (t * y) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((v.1.valuation_le_one_iff y).2 hy)).trans_lt ht.1), x, hx, by
    rwa [AddChar.mulShift_apply, mul_div_cancel₀ _ t0]⟩
  have au : IsLeftRightInvariantOfLevel ⊤ N φ := ⟨hN, fun g hg γ _ h hh => (h2 _ h (adelic_mul (isAdelicFamily_const_and_isDeg_zero hB γ).1 hg) hh).trans (h1 g hg γ)⟩
  obtain ⟨c1, c2⟩ := c0 ka K Om gen K0 om ψ (k + 1) fr N φ
  refine c1.2 ⟨au, fun j p q g hg => ?_⟩
  obtain ⟨u, hu, hs, iw, ne⟩ := (il K v.1 t Om _ k fc).2 (g v) j p (by omega)
  obtain ⟨sm, -, e⟩ := (c2 j).2 g (fun p => Pi.single v (u.val p.1 p.2)) (au_Nk_of_le le_top au) hg fun p => pi_single_mem_RrAA v _
  rw [uj_single_mul_eq_mul_mulSingle_conj v hu hs] at e
  obtain ⟨a, b⟩ := mem_Kx_and_valuation_lt_one_of_iw ht iw
  generalize (g v)⁻¹ * u * g v = h at *
  have l := ((adelicFourier_mean_holds ka K Om gen K0 om ψ k fr _ _ sm).2.2.2.1 _ (Lo.psI t (χ.mulShift t) h - 1) sm).2.2
  have r : ct j φ (g * Pi.mulSingle v h) = _ := (average_congr_adelic fun w hw => ?_).trans l
  · rw [e] at r
    exact (mul_eq_zero.1 (add_eq_right.1 r.symm)).resolve_left (sub_ne_zero.2 ne)
  · have s : Lo.psI t (χ.mulShift t) h = χ ((∑ i : Fin k, h.val i.castSucc i.succ) + (h.val - 1) (Fin.last k) 0 / t) := by
      rw [Lo.psI, AddChar.mulShift_apply, Lo.sd]
      congr 1
      field_simp
    rw [← mul_assoc, T _ (adelic_mul (isAdelicFamily_unipotent_of_adelic hB hw) hg) h a b, s]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
end PadicSections.G.FunctionFieldLanglands.B2
