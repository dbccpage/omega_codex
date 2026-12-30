import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularCrystalline.DiagonalAtPoint

open PadicHodge Polynomial ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble.L
open ArtinAllFieldsProofs.CrystallinePath (pt psiRoots)
noncomputable section
namespace ArtinAllFieldsProofs.TriangularFamilyCrystalline
variable {p : ℕ} [Fact p.Prime]

theorem h_sub (C : Const p) {i j : Fin C.N} (hij : i < j) :
    2 ≤ C.h i - C.h j := by
  have d : 2 ∣ C.κ := (dvd_mul_right 2 _).trans C.dvd_κ
  have k : (2 : ℤ) ≤ C.κ := by exact_mod_cast Nat.le_of_dvd C.κ_pos d
  have l : (1 : ℤ) ≤ (j.val : ℤ) - i.val := by have := Fin.lt_def.1 hij; omega
  calc (2 : ℤ) ≤ C.κ * ((j.val : ℤ) - i.val) := by nlinarith
    _ = C.h i - C.h j := by simp only [Const.h]; ring

theorem l8crys : ArtinAllFieldsProofs.CrystallinePath.ST.l8crys (p := p) := by
  classical
  intro C 𝒦 _ h𝒦 E A ρ δ e z he hρ dia tri unr frob a
  let H := 𝒦.fixingSubgroup
  have ho : IsOpen (H : Set (Γ p)) := IntermediateField.fixingSubgroup_isOpen 𝒦
  obtain ⟨g₁, hg₁, f₁, f₁0, hd₁⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open ho
  have hmem : resDeg 𝒦 ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} :=
    Nat.sInf_mem ⟨f₁, f₁0, g₁, hg₁, hasDeg_of_deg hd₁⟩
  obtain ⟨f0, g₀, hg₀, hd₀⟩ := hmem
  have hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H (resDeg 𝒦) := SemistableCompatibility.DegreeUniquenessResidue.residueDegree_of_mem_of_deg hg₀ f0 (deg_of_hasDeg hd₀)
  let f := resDeg 𝒦
  have hq := hρ.pt a
  let V : H → Matrix (Fin (2 * C.b + 1)) (Fin (2 * C.b + 1)) (Qp p) := fun s => (ρ s).map a.f
  have triV : ∀ s i j, j < i → V s i j = 0 := fun s i j h => by simp [V, tri s i j h]
  have diaV : ∀ s i, V s i i = a.f (δ i s : A.R) := fun s i => by simp [V, dia s i]
  have uV : ∀ s, IsUnit (V s).det := fun s => by
    rw [Matrix.det_of_isUpperTriangular (show (V s).BlockTriangular id from fun i j h => triV s i j h)]
    exact IsUnit.prod_iff.2 fun i _ => by rw [diaV]; exact ((δ i s).isUnit.map a.f)
  have valV : ∀ g, ∀ hg : g ∈ H, (ArtinAllFieldsProofs.CrystallinePath.toL (pt ρ a) g).val = V ⟨g, hg⟩ := fun g hg => by
    have u : IsUnit (pt ρ a ⟨g, hg⟩).det := uV ⟨g, hg⟩
    simp only [ArtinAllFieldsProofs.CrystallinePath.toL]
    rw [dif_pos (show g ∈ 𝒦.fixingSubgroup from hg), dif_pos u]
    rfl
  have contV : Continuous V := hq.cont
  have rep : IsRepL H (ArtinAllFieldsProofs.CrystallinePath.toL (pt ρ a)) := ⟨ho, fun x hx y hy => Units.ext <| by
      rw [Units.val_mul, valV _ (H.mul_mem hx hy), valV x hx, valV y hy]
      exact hq.mul ⟨x, hx⟩ ⟨y, hy⟩,
    continuousOn_iff_continuous_domRestrict.2 (contV.congr fun s => (valV s.1 s.2).symm)⟩
  have eu : ∀ (s : H) (i : Fin C.N), a.f (algebraMap (IntegerSubring₂ E) A.R ((e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) =
      ((PadicHodge.epsL s.1 ^ C.h i : (Qp p)ˣ) : Qp p) := fun s i => by
    rw [a.lin]
    let ι : IntegerSubring₂ E →* Qp p :=
      { toFun := fun x => ((x : IntegerSubring₂ E) : PadicAlgCl p), map_one' := rfl, map_mul' := fun _ _ => rfl }
    have h1 : Units.map ι (e s) = PadicHodge.epsL s.1 := Units.ext (he s)
    rw [← h1, ← map_zpow (Units.map ι)]
    rfl
  let χA : Fin C.N → Γ p → Matrix (Fin 1) (Fin 1) (Qp p) := fun i g =>
    if hg : g ∈ H then Matrix.diagonal fun _ => V ⟨g, hg⟩ i i else 1
  have exχ : ∀ i, ∃ χ : LRep p 1, IsRepL H χ ∧ ∀ g ∈ H, (χ g).val = χA i g := fun i => by
    refine ArtinAllFields.SL.Loc.Ch.exists_rep ho (χA i) ?_ (fun x hx y hy => ?_) ?_
    · simp only [χA, dif_pos H.one_mem, diaV]
      rw [show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one, Units.val_one, map_one, Matrix.diagonal_one]
    · simp only [χA, dif_pos hx, dif_pos hy, dif_pos (H.mul_mem hx hy), diaV, Matrix.diagonal_mul_diagonal]
      rw [show (⟨x * y, H.mul_mem hx hy⟩ : H) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, Units.val_mul, map_mul]
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      refine (Continuous.matrix_diagonal (continuous_pi fun _ => contV.matrix_elem i i)).congr fun s => ?_
      simp [χA, s.2]
  choose χ rχ eχ using exχ
  have eχ' : ∀ (s : H) i, (χ i s.1).val 0 0 = a.f (δ i s : A.R) := fun s i => by
    simp [eχ i s.1 s.2, χA, s.2, diaV]
  let w : Fin C.N → ℤ := fun i => -C.h i
  let al : Fin C.N → Qp p := fun i => (p : Qp p) ^ (-((f : ℤ) * C.h i)) * a.f (z i)
  have good : ∀ i, Good H f (χ i) (w i) (al i) := fun i => by
    refine good_of (rχ i) hf hg₀ (deg_of_hasDeg hd₀) (fun g hg hd => ?_) ?_
    · rw [eχ' ⟨g, hg⟩ i, unr ⟨g, hg⟩ i (hasDeg_of_deg hd), eu]
    · rw [eχ' ⟨g₀, hg₀⟩ i, frob ⟨g₀, hg₀⟩ i hd₀, map_mul, eu]
  have hz : ∀ i, ‖a.f (z i)‖ = 1 := fun i => by
    have u : IsUnit (z i) := isUnit_of_mul_isUnit_right
      (x := algebraMap (IntegerSubring₂ E) A.R ((e ⟨g₀, hg₀⟩ ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E))
      (by rw [← frob ⟨g₀, hg₀⟩ i hd₀]; exact Units.isUnit _)
    obtain ⟨v, hv⟩ := u
    rw [← hv]
    refine le_antisymm (a.le _) ?_
    by_contra hlt
    have h1 : ‖a.f (v : A.R)‖ * ‖a.f ((v⁻¹ : A.Rˣ) : A.R)‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
    nlinarith [a.le ((v⁻¹ : A.Rˣ) : A.R), norm_nonneg (a.f (v : A.R)), norm_nonneg (a.f ((v⁻¹ : A.Rˣ) : A.R)), not_le.1 hlt]
  have p0 : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (NeZero.ne _)
  have p1 : ‖(p : Qp p)‖ ≠ 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap']; exact Padic.norm_p_lt_one.ne
  have hw : StrictMono w := fun i j hij => by
    have := h_sub C hij; simp only [w]; omega
  obtain ⟨cr, ht, cp⟩ := main (2 * C.b + 1) (ArtinAllFieldsProofs.CrystallinePath.toL (pt ρ a)) χ w al hf rep
    (fun g hg i j h => by rw [valV g hg]; exact triV _ i j h)
    (fun g hg i => by rw [valV g hg, eχ' ⟨g, hg⟩ i, diaV]) good hw
    (fun i j hij h => by
      simp only [al, norm_mul, hz, norm_zpow, mul_one] at h
      rw [← zpow_natCast, ← zpow_add₀ p0.ne'] at h
      have h' := zpow_right_injective₀ p0 p1 h
      have := h_sub C hij
      have f1 : (1 : ℤ) ≤ f := by exact_mod_cast f0
      nlinarith)
  obtain ⟨Am, hA⟩ := (EichlerShimuraIwahori.laws_holds p).ex _ _ _ _ hf cr
  refine ⟨⟨cr, fun γ => ?_⟩, Am, hA, ?_⟩
  · convert ht γ using 2
    simp [hodge, w]
  · rw [cp Am hA]
    refine (Fintype.prod_equiv (Equiv.subRight (1 : Fin (2 * C.b + 1))) _ _ fun i => ?_).symm
    congr 2
    simp only [psiRoots, al, Equiv.subRight_apply, f]
    by_cases h0 : i.val = 0
    · have e : i - 1 = Fin.last (2 * C.b) := by
        refine Fin.ext ?_; rw [Fin.coe_sub_one, if_pos (Fin.ext h0)]; rfl
      simp [h0, e]
    · have e : i - 1 = (⟨i.val - 1, by omega⟩ : Fin (2 * C.b + 1)) := by
        refine Fin.ext ?_; rw [Fin.coe_sub_one, if_neg (fun q => h0 (by simp [q]))]
      rw [if_neg h0, e]

end ArtinAllFieldsProofs.TriangularFamilyCrystalline
