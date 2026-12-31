import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.AbelianCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.PlacesAbovePrime
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_l2c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

section loc
variable {x : LocalCorrespondence.LF}

theorem hom_tr_left (hWa : ArtinGalois.EL.WDa) {n n' m : ℕ} (V : WD x n) (V' : WD x n') (U : WD x m)
    (h : V.tr = V'.tr) : ArtinGalois.EL.hom V U = ArtinGalois.EL.hom V' U := by
  have := (hWa x).2.2.2.1 1 1 m (fun _ => n) (fun _ => n') (fun _ => V) (fun _ => V') U (by simpa using h)
  simpa using this

theorem hom_tr_right (hWa : ArtinGalois.EL.WDa) {n m m' : ℕ} (V : WD x n) (U : WD x m) (U' : WD x m')
    (h : U.tr = U'.tr) : ArtinGalois.EL.hom V U = ArtinGalois.EL.hom V U' := by
  rw [((hWa x).2.2.1 n m V U).1, ((hWa x).2.2.1 n m' V U').1]
  exact hom_tr_left hWa U U' V h

theorem hom_sum_left (hWa : ArtinGalois.EL.WDa) {n k m : ℕ} {d : Fin k → ℕ} (V : WD x n) (c : ∀ i, WD x (d i))
    (U : WD x m) (h : V.tr = ∑ j, (c j).tr) : ArtinGalois.EL.hom V U = ∑ j, ArtinGalois.EL.hom (c j) U := by
  have := (hWa x).2.2.2.1 1 k m (fun _ => n) d (fun _ => V) c U (by simpa using h)
  simpa using this

theorem irr_one (c : WD x 1) : c.Irr := by
  refine ⟨Nat.one_pos, fun S _ => ?_⟩
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    have h0 : a 0 ≠ 0 := by
      intro h; apply ha0; funext i; fin_cases i; simpa using h
    rw [eq_top_iff]
    intro b _
    have : b = (b 0 / a 0) • a := by
      funext i; fin_cases i; simp [h0]
    rw [this]; exact S.smul_mem _ ha

theorem tr_one {n : ℕ} (V : WD x n) : V.tr 1 = n := by
  simp [WD.tr, map_one, Matrix.trace_one]

theorem hom_count (hWa : ArtinGalois.EL.WDa) {n k m : ℕ} {d : Fin k → ℕ} (V : WD x n) (c : ∀ i, WD x (d i))
    (hc : ∀ i, (c i).Irr) (U : WD x m) (hU : U.Irr) (h : V.tr = ∑ j, (c j).tr) :
    ArtinGalois.EL.hom V U = ∑ j, if (c j).tr = U.tr then 1 else 0 := by
  rw [hom_sum_left hWa V c U h]
  exact Finset.sum_congr rfl fun j _ => ((hWa x).2.2.1 _ _ (c j) U).2 (hc j) hU

theorem count (hWa : ArtinGalois.EL.WDa) {n kc : ℕ} (X T : WD x n) (c : Fin kc → WD x 1) (hT : T.tr = ∑ j, (c j).tr)
    (hX : ∀ j, ArtinGalois.EL.hom X (c j) = ArtinGalois.EL.hom T (c j)) : X.tr = T.tr := by
  have hkn : kc = n := by
    have e := congrFun hT 1
    rw [tr_one, Finset.sum_apply] at e
    simp only [tr_one] at e
    have : ((n : ℕ) : ℂ) = ((kc : ℕ) : ℂ) := by simpa using e
    exact_mod_cast this.symm
  apply (hWa x).2.2.2.2 n n X T
  intro l U hU
  have hTU := hom_count hWa T c (fun j => irr_one _) U hU hT
  by_cases hj : ∃ j0, (c j0).tr = U.tr
  · obtain ⟨j0, hj0⟩ := hj
    rw [hom_tr_right hWa X U (c j0) hj0.symm, hX j0, ← hom_tr_right hWa T U (c j0) hj0.symm]
  · push Not at hj
    rw [hTU, Finset.sum_eq_zero (fun j _ => if_neg (hj j))]
    obtain ⟨k, d, Uk, hUk, hXk⟩ := (hWa x).2.1 n X
    have hXA : ∀ {m'} (A : WD x m'), A.Irr → ArtinGalois.EL.hom X A = ∑ i, if (Uk i).tr = A.tr then 1 else 0 :=
      fun A hA => hom_count hWa X Uk (fun i => (hUk i).1) A hA hXk
    set S : Finset (x.W → ℂ) := Finset.univ.image fun j => (c j).tr with hS
    have claim : ∀ s ∈ S, (∑ i, if (Uk i).tr = s then 1 else 0) = ∑ j, if (c j).tr = s then 1 else 0 := by
      intro s hs
      obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 hs
      rw [← hXA (c j0) (irr_one _), hX j0, hom_count hWa T c (fun j => irr_one _) (c j0) (irr_one _) hT]
    have h2 : (∑ i, if (Uk i).tr ∈ S then 1 else 0) = kc := by
      have e1 : (∑ i, if (Uk i).tr ∈ S then 1 else 0) = ∑ s ∈ S, ∑ i, if (Uk i).tr = s then 1 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_ite_eq S ((Uk i).tr) fun _ => 1).symm
      have e2 : (∑ s ∈ S, ∑ j, if (c j).tr = s then 1 else 0) = ∑ j, if (c j).tr ∈ S then 1 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_ite_eq S ((c j).tr) fun _ => 1
      rw [e1, Finset.sum_congr rfl claim, e2]
      have : ∀ j, (c j).tr ∈ S := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
      simp [this]
    have hdim : (∑ i, d i) = n := by
      have e := congrFun hXk 1
      rw [tr_one, Finset.sum_apply] at e
      simp only [tr_one] at e
      exact_mod_cast e.symm
    have hd1 : ∀ i, (Uk i).tr ∈ S → d i = 1 := by
      intro i hi
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi
      have e := congrFun hj 1
      rw [tr_one, tr_one] at e
      exact_mod_cast e.symm
    have key : ∀ i, (Uk i).tr ∈ S := by
      by_contra hne
      push Not at hne
      obtain ⟨i0, hi0⟩ := hne
      have h1 : (∑ i, d i) = ∑ i, (if (Uk i).tr ∈ S then 1 else 0) + ∑ i, (if (Uk i).tr ∈ S then 0 else d i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : (Uk i).tr ∈ S
        · simp [h, hd1 i h]
        · simp [h]
      have h4 : 0 < ∑ i, (if (Uk i).tr ∈ S then 0 else d i) :=
        Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨i0, Finset.mem_univ _, by simp [hi0]; exact (hUk i0).1.1⟩
      omega
    rw [hXA U hU]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
    obtain ⟨j, -, hj'⟩ := Finset.mem_image.1 (key i)
    exact hj j (hj'.trans h)

end loc

section chars
variable {x y : LocalCorrespondence.LF}

theorem matrix_fin_one_eq_of_trace_eq (A B : Matrix (Fin 1) (Fin 1) ℂ) (h : A.trace = B.trace) : A = B := by
  ext i j; fin_cases i; fin_cases j; simpa [Matrix.trace] using h

theorem pow_apply_fin_one₅ (N : Matrix (Fin 1) (Fin 1) ℂ) (k : ℕ) : (N ^ k) 0 0 = N 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]

theorem eq_zero_of_isNilpotent_fin_one₅ (N : Matrix (Fin 1) (Fin 1) ℂ) (h : IsNilpotent N) : N = 0 := by
  obtain ⟨k, hk⟩ := h
  have := pow_apply_fin_one₅ N k
  rw [hk] at this
  ext i j; fin_cases i; fin_cases j
  simpa using (pow_eq_zero_iff'.1 this.symm).1

theorem conj_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (X : GL (Fin n) ℂ) (h : A * X.val = X.val * B) :
    A = X.val * B * (X⁻¹).val := by
  rw [← h, mul_assoc, Units.mul_inv, mul_one]

theorem tr_of_res {n : ℕ} (e : LocalCorrespondence.Ext x y) {V : WD x n} {U : WD y n} (h : WD.IsRes e V U) {w' : y.W} {w : x.W}
    (hw : e.Im w' w) : U.tr w' = V.tr w := by
  obtain ⟨X, -, hX⟩ := h
  unfold WD.tr
  rw [conj_eq _ _ X (hX w' w hw), Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

theorem im_mul (e : LocalCorrespondence.Ext x y) {a' b' : y.W} {a b : x.W} (ha : e.Im a' a) (hb : e.Im b' b) :
    e.Im (a' * b') (a * b) := by
  intro z
  show e.b ((a.1.1 * b.1.1) z) = (a'.1.1 * b'.1.1) (e.b z)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha, hb]

theorem im_one (e : LocalCorrespondence.Ext x y) : e.Im 1 1 := by
  intro z; rfl

def weilGroupExtensionHom (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃! w, e.Im w' w) : y.W →* x.W where
  toFun w' := (hs w').exists.choose
  map_one' := ((hs 1).unique (hs 1).exists.choose_spec (im_one e))
  map_mul' a b := (hs (a * b)).unique (hs (a * b)).exists.choose_spec
    (im_mul e (hs a).exists.choose_spec (hs b).exists.choose_spec)

theorem weilGroupExtensionHom_spec (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃! w, e.Im w' w) (w' : y.W) : e.Im w' (weilGroupExtensionHom e hs w') :=
  (hs w').exists.choose_spec

theorem weilGroupExtensionHom_eq_of_im (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃! w, e.Im w' w) {w' : y.W} {w : x.W} (h : e.Im w' w) :
    weilGroupExtensionHom e hs w' = w :=
  (hs w').unique (weilGroupExtensionHom_spec e hs w') h

theorem abel_res {n : ℕ} (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃! w, e.Im w' w) {V : WD x n} {U : WD y n}
    (h : WD.IsRes e V U) (hA : Abel V) : Abel U := by
  obtain ⟨X, -, hX⟩ := h
  intro a b
  rw [conj_eq _ _ X (hX a _ (weilGroupExtensionHom_spec e hs a)), conj_eq _ _ X (hX b _ (weilGroupExtensionHom_spec e hs b))]
  have hc : (X⁻¹).val * X.val = 1 := Units.inv_mul X
  calc X.val * V.ρ (weilGroupExtensionHom e hs a) * (X⁻¹).val * (X.val * V.ρ (weilGroupExtensionHom e hs b) * (X⁻¹).val)
      = X.val * (V.ρ (weilGroupExtensionHom e hs a) * V.ρ (weilGroupExtensionHom e hs b)) * (X⁻¹).val := by
        simp only [mul_assoc]; rw [← mul_assoc ((X⁻¹).val), hc, one_mul]
    _ = X.val * (V.ρ (weilGroupExtensionHom e hs b) * V.ρ (weilGroupExtensionHom e hs a)) * (X⁻¹).val := by rw [hA]
    _ = X.val * V.ρ (weilGroupExtensionHom e hs b) * (X⁻¹).val * (X.val * V.ρ (weilGroupExtensionHom e hs a) * (X⁻¹).val) := by
        simp only [mul_assoc]; rw [← mul_assoc ((X⁻¹).val), hc, one_mul]

def chr (c : WD x 1) : x.W →* ℂ where
  toFun w := c.tr w
  map_one' := by simp [WD.tr]
  map_mul' a b := by simp [WD.tr, Matrix.trace, map_mul, Matrix.mul_apply]

theorem isRes_one (e : LocalCorrespondence.Ext x y) (Z : WD x 1) (Y : WD y 1) (h : ∀ w' w, e.Im w' w → Y.tr w' = Z.tr w) :
    WD.IsRes e Z Y := by
  refine ⟨1, ?_, fun w' w hw => ?_⟩
  · rw [eq_zero_of_isNilpotent_fin_one₅ _ Y.nil, eq_zero_of_isNilpotent_fin_one₅ _ Z.nil]; simp
  · simp only [Units.val_one, mul_one, one_mul]
    exact matrix_fin_one_eq_of_trace_eq _ _ (h w' w hw)

theorem hom_sum_eq {G : Type} [Monoid G] {k l : ℕ} (f : Fin k → G →* ℂ) (g : Fin l → G →* ℂ)
    (h : ∀ z, ∑ j, f j z = ∑ i, g i z) (j0 : Fin k) : ∃ i, g i = f j0 := by
  by_contra hne
  push Not at hne
  have li := linearIndependent_monoidHom G ℂ
  set s : Finset (G →* ℂ) := Finset.univ.image f ∪ Finset.univ.image g
  let c : (G →* ℂ) → ℂ := fun t => (∑ j, if f j = t then (1 : ℂ) else 0) - ∑ i, if g i = t then (1 : ℂ) else 0
  have hsum : ∑ t ∈ s, c t • (t : G → ℂ) = 0 := by
    have hf : ∀ j, f j ∈ s := fun j => Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
    have hg : ∀ i, g i ∈ s := fun i => Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    have e1 : ∀ {m : ℕ} (q : Fin m → G →* ℂ), (∀ i, q i ∈ s) →
        ∑ t ∈ s, (∑ i, if q i = t then (1 : ℂ) else 0) • (t : G → ℂ) = ∑ i, (q i : G → ℂ) := by
      intro m q hq
      simp only [Finset.sum_smul, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq s (q i) fun t => (t : G → ℂ)]
      simp [hq i]
    simp only [c, sub_smul, Finset.sum_sub_distrib]
    rw [e1 f hf, e1 g hg, sub_eq_zero]
    funext z
    simp only [Finset.sum_apply]
    exact h z
  have := (linearIndependent_iff'.1 li) s c hsum (f j0)
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j0, Finset.mem_univ _, rfl⟩))
  simp only [c, Finset.sum_eq_zero (fun i _ => if_neg (hne i)), sub_zero] at this
  have hpos : (0 : ℕ) < ∑ j, if f j = f j0 then 1 else 0 :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j0, Finset.mem_univ _, by simp⟩
  have hc : (∑ j, if f j = f j0 then (1 : ℂ) else 0) = ((∑ j, if f j = f j0 then 1 else 0 : ℕ) : ℂ) := by
    push_cast; rfl
  rw [hc] at this
  exact absurd (by exact_mod_cast this) (Nat.pos_iff_ne_zero.1 hpos)

theorem res_char (hWb : ArtinGalois.EL.WDb) (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃! w, e.Im w' w) {n k : ℕ}
    (V : WD x n) (U : WD y n) (hVU : WD.IsRes e V U) (hA : Abel V) (Z : Fin k → WD x 1)
    (hZ : V.tr = ∑ j, (Z j).tr) (j : Fin k) : ∃ Y : WD y 1, WD.IsRes e (Z j) Y := by
  have hAU := abel_res e hs hVU hA
  obtain ⟨ν, hνo, hUν⟩ := ((hWb y).2.2.2.1 n U).1 hAU
  let f : Fin k → y.W →* ℂ := fun j => (chr (Z j)).comp (weilGroupExtensionHom e hs)
  let g : Fin n → y.W →* ℂ := fun i => (Units.coeHom ℂ).comp (ν i)
  have hfg : ∀ z, ∑ j, f j z = ∑ i, g i z := by
    intro z
    have e1 := tr_of_res e hVU (weilGroupExtensionHom_spec e hs z)
    have e2 := congrFun hUν z
    have e3 := congrFun hZ (weilGroupExtensionHom e hs z)
    simp only [Finset.sum_apply] at e3
    simp only [f, g, MonoidHom.comp_apply, Units.coeHom_apply, chr, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← e3, ← e1, e2]
  obtain ⟨i, hi⟩ := hom_sum_eq f g hfg j
  obtain ⟨Y, -, hYtr⟩ := (hWb y).1 (ν i) (hνo i)
  refine ⟨Y, isRes_one e (Z j) Y fun w' w hw => ?_⟩
  have := DFunLike.congr_fun hi w'
  simp only [f, g, MonoidHom.comp_apply, Units.coeHom_apply, chr, MonoidHom.coe_mk, OneHom.coe_mk] at this
  rw [congrFun hYtr w', this, weilGroupExtensionHom_eq_of_im e hs hw]

end chars

section cast
variable {x : LocalCorrespondence.LF}
theorem cast_tr {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by
  subst h; rfl
theorem cast_abel {n m : ℕ} (h : n = m) (V : WD x n) (hA : Abel V) : Abel (h ▸ V : WD x m) := by
  subst h; exact hA
end cast

end ArtinGaloisProofs.e_l2c
