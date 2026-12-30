import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterMultiplicities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.EL
open LocalCorrespondence (lf WD)
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem tr_one (V : WD x n) : V.tr 1 = n := by simp [WD.tr]

theorem eq_n {V : WD x n} {U : WD x m} (h : V.tr = U.tr) : n = m := by
  have := congrFun h 1
  rw [tr_one, tr_one] at this
  exact_mod_cast this

theorem irr_one (c : WD x 1) : c.Irr := by
  refine ⟨Nat.one_pos, fun S _ => ?_⟩
  have := Submodule.finrank_le S
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h
  · exact Or.inl (Submodule.finrank_eq_zero.1 h)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (by simp [h]))

def chr (c : WD x 1) : x.W →* ℂˣ :=
  MonoidHom.toHomUnits ((Matrix.detMonoidHom : LocalCorrespondence.Mat 1 →* ℂ).comp c.ρ)

theorem chr_apply (c : WD x 1) (w : x.W) : (chr c w : ℂ) = c.ρ w 0 0 := Matrix.det_fin_one _

theorem chr_open (c : WD x 1) : IsOpen {w | chr c w = 1} := by
  have e : {w | chr c w = 1} = {w | c.ρ w = 1} := by
    ext w
    simp only [Set.mem_setOf_eq, Units.ext_iff, chr_apply, Units.val_one]
    constructor
    · intro h; ext i j; fin_cases i; fin_cases j; simpa using h
    · intro h; simp [h]
  rw [e]; exact c.smooth

theorem mult_hom (V : WD x n) (c : WD x 1) : mult V (chr c) = hom V c := by
  have key : ∀ (M : Matrix (Fin n) (Fin 1) ℂ) (w : x.W) (i : Fin n),
      (M * c.ρ w) i 0 = (chr c w : ℂ) * M i 0 := fun M w i => by
    simp [Matrix.mul_apply, chr_apply, mul_comm]
  have mem : ∀ (a : Fin n → ℂ), (a ∈ (⨅ w, LinearMap.ker (V.ρ w - (chr c w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin :
      Submodule ℂ (Fin n → ℂ))) ↔ ∀ w, V.ρ w *ᵥ a = (chr c w : ℂ) • a := fun a => by
    simp [Submodule.mem_iInf, sub_eq_zero, Matrix.sub_mulVec, Matrix.smul_mulVec]
  refine LinearEquiv.finrank_eq
    { toFun := fun a => ⟨Matrix.of fun i _ => a.1 i, fun w => ?_⟩
      invFun := fun M => ⟨fun i => M.1 i 0, (mem _).2 fun w => funext fun i => ?_⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun M => Subtype.ext (funext fun i => funext fun j => by fin_cases j; rfl) }
  · ext i j
    obtain rfl := Subsingleton.elim j 0
    rw [key]
    exact congrFun ((mem a.1).1 a.2 w) i
  · have := congrFun (congrFun (M.2 w) i) 0
    rw [key] at this
    exact this

theorem irr_comm {d : ℕ} (U : WD x d) (hU : U.Irr) (hc : ∀ w w', U.ρ w * U.ρ w' = U.ρ w' * U.ρ w) : d = 1 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hU.1⟩⟩
  have sc : ∀ w a, ∃ z : ℂ, U.ρ w *ᵥ a = z • a := fun w a => by
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (U.ρ w).mulVecLin
    have st : ∀ w', ∀ b ∈ Module.End.eigenspace (U.ρ w).mulVecLin z, U.ρ w' *ᵥ b ∈ Module.End.eigenspace (U.ρ w).mulVecLin z := by
      intro w' b hb
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hb ⊢
      rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul]
    rcases hU.2 _ st with h | h
    · exact absurd h hz
    · exact ⟨z, Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top (x := a))⟩
  let e : Fin d → ℂ := fun _ => 1
  have he : e ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hU.1⟩)
  rcases hU.2 (ℂ ∙ e) (fun w a _ => by
    obtain ⟨z, hz⟩ := sc w a
    rw [hz]; exact Submodule.smul_mem _ _ ‹_›) with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.1 h) he
  · have := finrank_span_singleton (K := ℂ) he
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    exact this

theorem hom_irr (hW : WDa) {k : ℕ} {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (hU : ∀ i, (U i).Irr) (V : WD x n)
    (hV : V.tr = ∑ i, (U i).tr) (T : WD x m) (hT : T.Irr) :
    hom V T = (Finset.univ.filter fun i => (U i).tr = T.tr).card := by
  obtain ⟨-, -, h3, h4, -⟩ := hW x
  have := h4 1 k m (fun _ => n) d (fun _ => V) U T (by simp [hV])
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  rw [this, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => (h3 _ _ (U i) T).2 (hU i) hT

theorem abel_dec (hW : WDa) (V : WD x n) (hA : Abel V) : ∃ c : Fin n → WD x 1, V.tr = ∑ i, (c i).tr := by
  obtain ⟨k, d, U, hU, hV⟩ := (hW x).2.1 n V
  have hd : ∀ i, d i = 1 := fun i => by
    refine irr_comm (U i) (hU i).1 fun w w' => ?_
    have pos : 0 < hom V (U i) := by
      rw [hom_irr hW U (fun j => (hU j).1) V hV (U i) (hU i).1]
      exact Finset.card_pos.2 ⟨i, by simp⟩
    haveI := Module.finrank_pos_iff.1 pos
    obtain ⟨⟨M, hM⟩, hM0⟩ := exists_ne (0 : Hom V (U i))
    have st : ∀ w, ∀ a ∈ LinearMap.ker M.mulVecLin, (U i).ρ w *ᵥ a ∈ LinearMap.ker M.mulVecLin := fun w a ha => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
      rw [Matrix.mulVec_mulVec, ← hM w, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
    rcases (hU i).1.2 _ st with h | h
    · refine Matrix.toLin'.injective (LinearMap.ext fun a => LinearMap.ker_eq_bot.1 h ?_)
      simp only [Matrix.mulVecLin_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← mul_assoc]
      rw [← Matrix.mul_assoc, ← hM w, Matrix.mul_assoc, ← hM w', ← Matrix.mul_assoc, hA w w',
        Matrix.mul_assoc, hM w, ← Matrix.mul_assoc, hM w', Matrix.mul_assoc]
    · refine absurd (Subtype.ext ?_) hM0
      exact Matrix.toLin'.injective (LinearMap.ker_eq_top.1 h |>.trans (map_zero _).symm)
  obtain rfl : d = fun _ => 1 := funext hd
  have hk : n = k := by
    have := congrFun hV 1
    rw [tr_one, Finset.sum_apply, Finset.sum_congr rfl fun i _ => tr_one (U i)] at this
    simpa using this
  subst hk
  exact ⟨U, hV⟩

theorem tr_of_mult (hW : WDa) (V U : WD x n) (hU : Abel U)
    (h : ∀ μ, IsOpen {w | μ w = 1} → mult V μ = mult U μ) : V.tr = U.tr := by
  obtain ⟨c, hc⟩ := abel_dec hW U hU
  obtain ⟨k, d, T, hT, hV⟩ := (hW x).2.1 n V
  have cnt : ∀ j, (Finset.univ.filter fun i => (T i).tr = (c j).tr).card =
      (Finset.univ.filter fun i => (c i).tr = (c j).tr).card := fun j => by
    rw [← hom_irr hW T (fun i => (hT i).1) V hV (c j) (irr_one _),
      ← hom_irr hW c (fun i => irr_one _) U hc (c j) (irr_one _), ← mult_hom, ← mult_hom]
    exact h _ (chr_open _)
  set I := Finset.univ.image fun j => (c j).tr
  set S := Finset.univ.filter fun i => (T i).tr ∈ I
  have hS : ∑ i ∈ S, (T i).tr = ∑ j, (c j).tr := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => (T i).tr) (t := I) (fun i hi => (Finset.mem_filter.1 hi).2),
      ← Finset.sum_fiberwise_of_maps_to (g := fun j => (c j).tr) (t := I)
        (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hτ
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2),
      Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2), Finset.sum_const, Finset.sum_const]
    congr 1
    rw [Finset.filter_filter]
    refine Eq.trans (congrArg _ (Finset.filter_congr fun i _ => ?_)) (cnt j)
    exact ⟨fun a => a.2, fun a => ⟨a ▸ hτ, a⟩⟩
  have hd : ∑ i ∈ S, d i = n := by
    have := congrFun hS 1
    simp only [Finset.sum_apply, tr_one] at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
    norm_num at this
    exact_mod_cast this
  have hd' : ∑ i, d i = n := by
    have := congrFun hV 1
    simp only [Finset.sum_apply, tr_one] at this
    exact_mod_cast this.symm
  have all : ∀ i, i ∈ S := fun i => by
    by_contra hi
    have := Finset.sum_lt_sum_of_subset (Finset.subset_univ S) (Finset.mem_univ i) hi (hT i).1.1 fun _ _ _ => Nat.zero_le _
    omega
  rw [hV, hc, ← hS, Finset.eq_univ_iff_forall.2 all]

theorem abel_ext {ι : Type} (V : WD x n) (P : ι → Fin n → ℂ) (hP : Submodule.span ℂ (Set.range P) = ⊤)
    (h : ∀ i w w', (V.ρ w * V.ρ w') *ᵥ P i = (V.ρ w' * V.ρ w) *ᵥ P i) : Abel V := fun w w' =>
  Matrix.toLin'.injective (LinearMap.ext_on_range hP fun i => by simpa [Matrix.mulVec_mulVec] using h i w w')

theorem abel_unr (V : WD x n) (h : V.Unr) : Abel V := fun w w' => by
  have one : ∀ u, LocalCorrespondence.LF.deg u = 0 → V.ρ u = 1 := fun u hu => by
    refine Matrix.toLin'.injective (LinearMap.ext fun a => ?_)
    have ha : a ∈ V.inv := h.2 ▸ Submodule.mem_top
    simp only [WD.inv, Submodule.mem_iInf] at ha
    simpa [Matrix.sub_mulVec, sub_eq_zero] using ha u hu
  have e := one ((w' * w)⁻¹ * (w * w')) (by
    show -(LocalCorrespondence.LF.deg w' + LocalCorrespondence.LF.deg w) + (LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w') = 0
    ring)
  rw [← map_mul, ← map_mul]
  calc V.ρ (w * w') = V.ρ ((w' * w) * ((w' * w)⁻¹ * (w * w'))) := by rw [mul_inv_cancel_left]
    _ = V.ρ (w' * w) := by rw [map_mul, e, mul_one]

theorem abel_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {c : ∀ i, WD x (d i)} {s : ι → ℂ} {V : WD x n}
    (h : WD.IsSum c s V) (hc : ∀ i, Abel (c i)) : Abel V := by
  obtain ⟨-, j, hj, hr⟩ := h
  refine abel_ext V (fun p : Σ i, (Fin (d i) → ℂ) => j p.1 *ᵥ p.2) ?_ fun p w w' => ?_
  · rw [eq_top_iff, ← hj]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨⟨i, a⟩, rfl⟩
  · have e : ∀ u u', V.ρ u * V.ρ u' * j p.1 = (LocalCorrespondence.LF.nrm (s p.1) u' * LocalCorrespondence.LF.nrm (s p.1) u) • (j p.1 * ((c p.1).ρ u * (c p.1).ρ u')) :=
      fun u u' => by
        rw [Matrix.mul_assoc, (hr p.1).2 u', Matrix.mul_smul, ← Matrix.mul_assoc, (hr p.1).2 u, Matrix.smul_mul, smul_smul,
          Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, e, hc p.1 w w', mul_comm (LocalCorrespondence.LF.nrm _ w')]

theorem abel_one (c : WD x 1) : Abel c := fun w w' => by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]

theorem abelian_of_isTen {l : ℕ} {U : WD x n} {V : WD x m} {T : WD x l} (h : U.IsTensorProductWD V T) (hU : Abel U) (hV : Abel V) : Abel T := by
  obtain ⟨-, t, ht, hr⟩ := h
  refine abel_ext T (fun p : (Fin n → ℂ) × (Fin m → ℂ) => t p.1 p.2) ?_ fun p w w' => ?_
  · rw [eq_top_iff, ← ht]
    exact Submodule.span_mono fun _ ⟨a, b, e⟩ => ⟨(a, b), e.symm⟩
  · have r : ∀ u a b, T.ρ u *ᵥ t a b = t (U.ρ u *ᵥ a) (V.ρ u *ᵥ b) := fun u a b => (hr a b).2 u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, r, r, r, r, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU w w', hV w w']

theorem ind_congr {ι : Type} [Fintype ι] {y : ι → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (y i)} {U U' : ∀ i, WD (y i) m}
    {V : WD x n} (hi : ∀ i, (U i).Iso (U' i)) (h : WD.IsInd e U V) : WD.IsInd e U' V := by
  obtain ⟨hn, j, hj, hr⟩ := h
  choose X hN hρ using hi
  refine ⟨hn, fun i => j i * ((X i)⁻¹).val, ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
  · rw [eq_top_iff, ← hj]
    refine iSup_mono fun i => iSup_mono fun w => ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨(X i).val *ᵥ a, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  · have : (U i).N * ((X i)⁻¹).val = ((X i)⁻¹).val * (U' i).N := by
      rw [Units.eq_inv_mul_iff_mul_eq, ← Matrix.mul_assoc, ← hN i, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, (hr i).1, Matrix.mul_assoc, Matrix.mul_assoc, this]
  · have : (U i).ρ w' * ((X i)⁻¹).val = ((X i)⁻¹).val * (U' i).ρ w' := by
      rw [Units.eq_inv_mul_iff_mul_eq, ← Matrix.mul_assoc, ← hρ i, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, (hr i).2 w' w hw, Matrix.mul_assoc, Matrix.mul_assoc, this]

end ArtinGaloisProofs.AbelianParameterMultiplicities
