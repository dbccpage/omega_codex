import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Eigenvalues
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {sq : Om} {A : Sat ka K Om}
  {l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ} {φ : Fam ka K (k + 1) → Om}

theorem eigenformTypeRealization_of_howe : HoweIwahoriTypeLine → EigenformTypeRealization := by
  intro hw ka K Om _ _ _ _ gen K0 om ψ k fr pi T un hK sq A hsq ⟨φ, v, hv, h2, cop, hφ, t, χ, ht, c1, ⟨x₀, hx₀, c2⟩, c3⟩
  have hv : v ∈ T := mem_valuationSubring_set_iff.1 hv
  obtain ⟨m₀, H⟩ := (hw ka K Om gen K0 om ψ k fr pi T un hK sq A v hv hsq).2 φ hφ
  obtain ⟨N₀, ⟨-, -, -, ⟨M, hM, hz⟩, -⟩, -⟩ := hφ
  refine ⟨M, m₀, v, hM, hv, h2, cop, fun m hm D ω ok hT hMM ty => ?_⟩
  subst hT hMM
  obtain ⟨Ψ, E⟩ := exists_affineGenericHypotheses fr un hK ok ty
  obtain ⟨f, ⟨N, f1, ⟨g₀, ad, h0⟩, f2⟩, f3, f4⟩ := H m hm
  have := finite_residueField_place₂ (local_hyp_one_of_isUnif fr ht).ok v
  have := fr.2.2.1
  obtain ⟨Ψ', p⟩ := exists_addChar_residueClass χ c1
  obtain ⟨c, hc⟩ := exists_addChar_eq_mulShift E.ne Ψ'
  have c0 : c ≠ 0 := by rintro rfl; exact c2 (by simp [p _ hx₀, hc])
  have u1 : v.1.valuation (pi v / t) = 1 := by rw [map_div₀, unif_eq ht (un v), div_self (valuation_units_pos _ _).ne']
  have u2 := (v.1.valuation_le_one_iff _).1 u1.le
  have u0 : ResidueClassAtPlace v (pi v / t) ≠ 0 := fun e => ((residueClass_eq_zero_iff u2).1 e).ne u1
  let l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ := fun i => Units.mk0 c c0 * LastCoordUnit k (Units.mk0 _ u0) i
  have f5 : ∀ g, IsAdelicFamily g → f (CentralElementAtPlace D.z D.t D.M * g) = f g ∧ ∀ h : GL (Fin (k + 1)) K, h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i v) → f (g * Pi.mulSingle v h) = LocalTypeCharacter om ψ pi m Ψ l v h * f g := by
    clear f1 h0 f2 f3
    intro g hg
    induction f4 using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨d, hd, rfl⟩ := hf
      have ad := ad_mul hg (ad_off _ hd)
      refine ⟨?_, fun h hh => ?_⟩
      · beta_reduce
        rw [← hz _ (CentralElementAtPlace D.z D.t 1) ad (isAdelicFamily_centralElementAtPlace _ _ _) (Subgroup.mem_center_iff.2 fun y => (centralElementAtPlace_mul_comm _ _ _ y).symm)]
        simp [CentralElementAtPlace, mul_assoc, Pi.mulSingle_pow]
      · have e : g * Pi.mulSingle v h * d = g * d * Pi.mulSingle v h := funext fun V => by
          by_cases e : V = v
          · subst e; simp [hd V (by simp)]
          · simp [e]
        have i := affineSimpleCoord_mem (E.iv.1 hh)
        have i1 := sum_mem fun (j : Fin k) (_ : j ∈ Finset.univ) => i j.castSucc
        have i2 := mul_mem u2 (i (Fin.last k))
        have e2 : (h.val - 1) (Fin.last k) 0 / t = pi v / t * AffineSimpleCoord (pi v) h (Fin.last k) := by rw [affineSimpleCoord_last]; field_simp
        simp only [e, c3 _ ad h (E.iv'.1 hh).1 (E.iv'.1 hh).2, e2, ← affineSimpleCoord_castSucc (π := pi v)]
        rw [p _ (add_mem i1 i2), hc, residueClass_add i1 i2, (residueClass_sum_and_prod fun j : Fin k => i j.castSucc).1, residueClass_mul u2 (i _)]
        simp [l, LocalTypeCharacter, LastCoordUnit, Fin.sum_univ_castSucc, (Fin.castSucc_lt_last _).ne, mul_add, Finset.mul_sum, mul_assoc]
    | zero => simp
    | add a b _ _ h h' => exact ⟨by simp [h.1, h'.1], fun u hu => by simp [h.2 u hu, h'.2 u hu, mul_add]⟩
    | smul c a _ h => exact ⟨by simp [h.1], fun u hu => by simp [h.2 u hu, mul_left_comm]⟩
  have f6 : TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l) f := E.transformsByCharacter_iff_howeAt.2 ⟨f3, fun g hg => (f5 g hg).2⟩
  have f7 : IsCuspFormWithoutCentralCharacter D.N f := by
    simpa using E.lev (l := l) (d := 1) (isC0_of_isFiniteOrderCuspForm₂ f1) (fun V hV => (f2 V fun e => hV (mem_valuationSubring_set_iff.1 e)).1) (fun _ _ => rfl) (by simpa using f6)
  obtain ⟨d, -, hd⟩ := E.tor (sq := sq) (A := A) (prod_lastCoordUnit (k := k) (∏ i, l i)).symm
  have := hd (fun g => if IsAdelicFamily g then f g else 0) ⟨affineSimpleCoord_congr E.hB f7 fun g hg => if_pos hg, fun g hg => if_neg hg, fun g => ?_, fun V hV => ?_⟩ fun x hx g hg h hh => by
    simp only [ad_iff (ad_single _ _), hg, if_true, f6 x hx g hg h hh]
  · refine ⟨∏ i, l i, fun e => h0 ?_⟩
    rw [E.ys] at e
    simpa [ad] using congrFun (Submodule.span_eq_bot.1 e _ this) (g₀ * d⁻¹)
  · have : IsAdelicFamily (CentralElementAtPlace D.z D.t D.M * g) ↔ IsAdelicFamily g := by rw [centralElementAtPlace_mul_comm]; exact ad_iff (isAdelicFamily_centralElementAtPlace _ _ _)
    simp only [az_one_eq_centralElementAtPlace, this]
    split_ifs with hg
    exacts [(f5 g hg).1, rfl]
  · have := (f2 V fun e => E.n0.1 hV (mem_valuationSubring_set_iff.1 e)).2
    refine ⟨this.1, fun n s hs g hg => ?_⟩
    simp only [ad_iff (ad_single _ _), hg, if_true]
    exact this.2 n s hs g hg
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
