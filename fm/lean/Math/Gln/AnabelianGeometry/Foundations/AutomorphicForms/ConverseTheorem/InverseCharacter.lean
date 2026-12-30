import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.Part09
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.LocalVanishing
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.CentralTranslate
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
open WhittakerUnfolding (psA ell rm IsMulVecEquivariant IsVecMulEquivariant ne_and_notMem_of_notMem_places vT unV mem_Kg_iff_integral_and_inv_integral ad_K)

abbrev EnF (F : AdditiveCharacterFrame ka K Om) : Prop := WhittakerTranslateFrame F.gen (WhittakerUnfolding.K0 F) F.om F.ψ⁻¹ F.pi F.sq

theorem simpleSupercuspidalType_of_iwahori_equivariant {v : P ka K} {π : Kˣ} (hπ : B.IsUnif v (π : K)) {χ : AddChar K Om} (fr : Lo.Fr v.1 π χ) {f : Fam ka K (k + 1) → Om}
    (h : ∀ g u, IsAdelicFamily g → Lo.InProUnipotentIwahori v.1 π u → f (g * Pi.mulSingle v u) = χ (ell π u) * f g) : ScT False v π (χ.mulShift (π : K)⁻¹) f := by
  refine ⟨hπ, fun y hy => ?_, ?_, fun g hg u hu a _ => ?_⟩
  · rw [AddChar.mulShift_apply, ← div_eq_inv_mul]; exact fr.2.2.2.2.1 _ ((WhittakerUnfolding.un_of_isUnif hπ y).2 hy)
  · obtain ⟨y, a, b⟩ := fr.2.2.2.2.2
    exact ⟨y, a, by rwa [AddChar.mulShift_apply, ← div_eq_inv_mul]⟩
  · rw [h g u hg fun i j => ?_, AddChar.mulShift_apply, ell, Lo.sd]
    · congr 2; field_simp
    · unfold Lo.IsDivisibleByUniformizerPow
      split_ifs with e
      · rw [zpow_zero, div_one, Matrix.sub_apply]; exact sub_mem ((mem_Kg_iff_integral_and_inv_integral.1 hu).1 i j) ((mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1 i j)
      · rw [zpow_one]; exact (WhittakerUnfolding.un_of_isUnif hπ _).2 (a i j (not_lt.mp e))

theorem iwahori_and_char_ell_eq_one_of_congruence {v : P ka K} {π : Kˣ} (hπ : B.IsUnif v (π : K)) {χ : AddChar K Om} (fr : Lo.Fr v.1 π χ) {u : GL (Fin (k + 1)) K} {N : ℤ} (hN : 2 ≤ N)
    (hu : Cong v N u) : Lo.InProUnipotentIwahori v.1 π u ∧ χ (ell π u) = 1 := by
  refine ⟨fun i j => WhittakerUnfolding.dv_sub_one_of_cong hπ (by split_ifs <;> omega) hu i j, fr.2.2.2.2.1 _ (add_mem ?_ ?_)⟩
  · rw [WhittakerUnfolding.sd_eq, Finset.sum_div]
    exact sum_mem fun i _ => by simpa [Lo.IsDivisibleByUniformizerPow] using WhittakerUnfolding.dv_sub_one_of_cong hπ (m := 1) (by omega) hu i.castSucc i.succ
  · have := WhittakerUnfolding.dv_sub_one_of_cong hπ hN hu (Fin.last k) 0
    rwa [Lo.IsDivisibleByUniformizerPow, zpow_ofNat] at this

theorem up_K {V : P ka K} {u : GL (Fin (k + 1)) K} (hu : u ∈ Kx _ V) : up u ∈ Kx _ V := by
  rw [up_eq]; exact bG_one_mem_Kg hu fun _ => zero_mem _
theorem up_cong {V : P ka K} {u : GL (Fin (k + 1)) K} {N : ℤ} (hu : Cong V N u) : Cong V N (up u) := ⟨up_K hu.1, fun t ht a b => by
  rw [up_eq, ← blockTriangular_one₄, Matrix.sub_apply]
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases <;> simp [bG]
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [bG]
    | cast b => simpa [bG] using hu.2 t ht a b⟩
theorem ad_up {h : Fam ka K (k + 1)} (hh : IsAdelicFamily h) : IsAdelicFamily fun V => up (h V) := hh.subset fun _ hV e => hV (up_K e)
theorem off_mul (g h : Fam ka K k) : off F (g * h) = off F g * off F h := funext fun V => by simp only [off, Pi.mul_apply]; split_ifs <;> simp
theorem up_of_mem_Nk {n : GL (Fin k) K} (h : n ∈ UpperUnitriangularSubgroup₂ k K) : Lo.Up n := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact WhittakerUnfolding.up_one
  | mul x y _ _ hx hy => exact WhittakerUnfolding.up_mul hx hy
  | inv x _ hx => exact WhittakerUnfolding.up_inv hx

variable (F) in
structure TwoSumInvariances (w : Sat ka K Om) (U : Fam ka K (k + 2) → Fam ka K (k + 1) → Om) : Prop where
  l : ∀ g h γ, IsAdelicFamily g → IsAdelicFamily h → U g (cst γ * h) = U g h
  r : ∀ g g' h u, IsAdelicFamily g' → IsAdelicFamily h → (∀ z ∈ F.S, u z ∈ Kx _ z) → Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) (u F.v) → (∀ V ∉ F.T, (g' V)⁻¹ * up (u V) * g V ∈ Kx _ V) →
    U g (h * u) = F.ps F.v (ell (F.pi F.v) (u F.v)) * U g' h
  e : ∀ V ∉ F.T, ∀ h, IsAdelicFamily h → EigAt F.sq (fun g => U g h) V (w V)

theorem TwoSumInvariances.lin (E : EnF F) {w} {U U' : Fam ka K (k + 2) → Fam ka K (k + 1) → Om} (a : TwoSumInvariances F w U) (b : TwoSumInvariances F w U') (c : Om) : TwoSumInvariances F w (c • U + U') :=
  ⟨fun g h γ p q => by simp [a.l g h γ p q, b.l g h γ p q], fun g g' h u p q r s t => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a.r g g' h u p q r s t, b.r g g' h u p q r s t]; ring,
    fun V hV h hh => E.eig_lin (a.e V hV h hh) (b.e V hV h hh) c⟩

theorem PE_Pc_of_eigAt (E : EnF F) {w} {Wh : Fam ka K (k + 2) → Om} {t κ} (hW : Sph F w Wh) (hκ : Kap F t κ) {s} (hs : s = 1 ∨ s = cy (k + 2) K)
    (he : ∀ V ∉ F.T, ∀ h, IsAdelicFamily h → EigAt F.sq (fun g => WhittakerCosetSum s Wh κ g h) V (w V)) : TwoSumInvariances F w (WhittakerCosetSum s Wh κ) := by
  have ad : ∀ (g : Fam ka K (k + 2)) (h : Fam ka K (k + 1)) γ, IsAdelicFamily g → IsAdelicFamily h → IsAdelicFamily fun V => s * up (γ * h V) * g V := fun g h γ hg hh =>
    ad_mul (ad_mul (E.cst s) (ad_up (ad_mul (E.cst γ) hh))) hg
  refine ⟨fun g h γ hg hh => ?_, fun g g' h u hg hh h1 h2 h3 => ?_, he⟩
  · refine Eq.trans ?_ (WhittakerUnfolding.quot_reindex (UpperUnitriangularSubgroup₂ (k + 1) K) (Equiv.mulLeft γ⁻¹) (fun a b => by simp [mul_assoc])
      (fun c => Wh (fun V => s * up (c⁻¹ * h V) * g V) * κ (cst c⁻¹ * h)) fun c n hn => ?_)
    · refine finsum_congr fun c => ?_
      simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, inv_inv, Pi.mul_apply, cst, mul_assoc]
      congr 2; funext V; simp [cst, mul_assoc]
    · have u1 := up_of_mem_Nk (inv_mem hn)
      obtain ⟨u2, u3⟩ := up_conj_s hs u1
      have e1 : (fun V => s * up ((c * n)⁻¹ * h V) * g V) = cst (s * up n⁻¹ * s⁻¹) * fun V => s * up (c⁻¹ * h V) * g V := by
        funext V; simp only [Pi.mul_apply, cst, _root_.mul_inv_rev, mul_assoc, up_hom, inv_mul_cancel_left]
      have e2 : cst (c * n)⁻¹ * h = cst n⁻¹ * (cst c⁻¹ * h) := by funext V; simp [cst, mul_assoc]
      have e3 : psN F.om F.ψ (off F (cst (s * up n⁻¹ * s⁻¹))) * psN F.om F.ψ (on F (cst n⁻¹)) = 1 := by
        rw [psN, psN, ← AddChar.map_add_eq_mul, ← map_add, ← F.ψ.map_zero_eq_one, ← E.fr.2.2.2.2.1.2.2.2.2.1 (Lo.sd n⁻¹)]
        congr 2; funext V
        change Lo.sd (off F _ V) + Lo.sd (on F _ V) = Lo.sd n⁻¹
        simp only [off, on, cst]
        split_ifs <;> simp [WhittakerUnfolding.sd_one, u3]
      beta_reduce
      rw [e1, e2, hW.2.1 _ _ ⟨E.cst _, fun _ => u2⟩ (ad g h _ hg hh), hκ.2.1 _ _ ⟨E.cst _, fun _ => u1⟩]
      linear_combination (Wh (fun V => s * up (c⁻¹ * h V) * g V) * κ (cst c⁻¹ * h)) * e3
  · unfold WhittakerCosetSum
    rw [mul_finsum]
    refine finsum_congr fun c => ?_
    have e1 : (fun V => s * up ((Quotient.out c)⁻¹ * (h * u) V) * g V) = (fun V => s * up ((Quotient.out c)⁻¹ * h V) * g' V) * fun V => (g' V)⁻¹ * up (u V) * g V := by
      funext V; simp only [Pi.mul_apply, mul_assoc, up_hom, mul_inv_cancel_left]
    rw [e1, hW.1, off_mul, hW.2.2.1 _ _ ((ad g' h _ hg hh).subset fun V hV e => hV (by unfold off; split_ifs; exacts [one_mem _, e]))
      (WhittakerUnfolding.KN_zero_iff_forall_mem_Kx.2 fun V => by unfold off; split_ifs with e; exacts [one_mem _, h3 V e]), ← hW.1, ← mul_assoc, hκ.2.2.2.1 _ _ h1 h2, ell]
    ring

variable {w : Sat ka K Om} {U : Fam ka K (k + 2) → Fam ka K (k + 1) → Om}
theorem TwoSumInvariances.r1 (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (p : TwoSumInvariances F w U) {g g' h u} (hg : IsAdelicFamily g') (hh : IsAdelicFamily h) (h1 : ∀ z ∈ F.S, u z ∈ Kx _ z) (h2 : Cong F.v 2 (u F.v))
    (h3 : ∀ V ∉ F.T, (g' V)⁻¹ * up (u V) * g V ∈ Kx _ V) : U g (h * u) = U g' h := by
  obtain ⟨a, b⟩ := iwahori_and_char_ell_eq_one_of_congruence (E.un _) (WhittakerUnfolding.frame_v hF E.p.g1) le_rfl h2
  rw [p.r g g' h u hg hh h1 a h3, show F.ps F.v _ = 1 from b, one_mul]

theorem TwoSumInvariances.rx (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (p : TwoSumInvariances F w U) (hx : x ∉ F.T) {c c' h m} (hh : IsAdelicFamily h) (h3 : c'⁻¹ * up m * c ∈ Kx _ x) :
    U (Pi.mulSingle x c) (h * Pi.mulSingle x m) = U (Pi.mulSingle x c') h := by
  refine p.r1 hF E (ad_single _ _) hh (fun z hz => ?_) ?_ fun V _ => ?_
  · rw [Pi.mulSingle_eq_of_ne fun e : z = x => (ne_and_notMem_of_notMem_places hx).2 (e ▸ hz)]; exact one_mem _
  · rw [Pi.mulSingle_eq_of_ne (ne_and_notMem_of_notMem_places hx).1.symm]; exact cong_one _ _
  · by_cases e : V = x
    · subst e; simpa using h3
    · simp [Pi.mulSingle_eq_of_ne e, up_id]

theorem TwoSumInvariances.au (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (p : TwoSumInvariances F w U) {g} (hg : IsAdelicFamily g) : ∃ N, IsLeftRightInvariantOfLevel ⊤ N (U g) := by
  obtain ⟨N, n1, -, n3⟩ := (((E.p.g0 ka K Om _ _ _ _ (k + 2) E.fr).2.2 0 le_rfl).2.2.1 g hg).2
  have h2 : (0 : B.HDiv ka K) ≤ Finsupp.single F.v 2 := by simp
  refine ⟨N + Finsupp.single F.v 2, add_nonneg n1 h2, fun h hh γ _ u hu => ?_⟩
  rw [p.r1 hF E hg (ad_mul (E.cst γ) hh) (fun z _ => (hu z).1) (cong_mono (E.un _) (by simpa using n1 F.v) (hu _))
    fun V _ => (n3 (fun V => up (u V)) (fun V => up_cong (cong_mono (E.un V) (le_add_of_nonneg_right h2 V) (hu V))) V).1, p.l g h γ hg hh]

variable (F x) in
def cx (ξ : Fin (k + 1) → Lo.κ x.1) : GL (Fin (k + 2)) K := Cv.col fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x
variable (F x) in
def DD (U : Fam ka K (k + 2) → Fam ka K (k + 1) → Om) : ResidueVectorForm Om x k := fun h ξ => tr (U (Pi.mulSingle x (cx F x ξ))) h

theorem col_K (hF : F.IsAdmissibleAdditiveCharacterFrame) {u : GL (Fin (k + 1)) K} (hu : u ∈ Kx _ x) {a b : Fin (k + 1) → K} (ha : ∀ i, a i ∈ x.1) (hb : ∀ i, b i ∈ x.1)
    (h : rm x u *ᵥ (fun i => red x (a i)) = fun i => red x (b i)) :
    (Cv.col fun i => b i / F.pi x)⁻¹ * up u * (Cv.col fun i => a i / F.pi x) ∈ Kx _ x := by
  rw [col_eq, col_eq, up_eq, bG_inv_eq, bG_mul_bG, bG_mul_bG]
  simp only [inv_one, one_mul, mul_one]
  refine bG_one_mem_Kg hu fun i => ?_
  have := (WhittakerUnfolding.red_eq (unV hF x) (int_mulVec (mem_Kg_iff_integral_and_inv_integral.1 hu).1 ha i) (hb i)).1
    ((WhittakerUnfolding.red_dot ((mem_Kg_iff_integral_and_inv_integral.1 hu).1 i) ha).trans (congrFun h i))
  convert this using 1
  simp [mulVec, dotProduct, sub_div, Finset.sum_div, mul_div_assoc, sub_eq_add_neg, add_div, neg_div, one_apply]

theorem cx_inv_mul_up_mul_cx_mem_Kx (hF : F.IsAdmissibleAdditiveCharacterFrame) {u : GL (Fin (k + 1)) K} (hu : u ∈ Kx _ x) (ξ) : (cx F x (rm x u *ᵥ ξ))⁻¹ * up u * cx F x ξ ∈ Kx _ x :=
  col_K hF hu (fun _ => WhittakerUnfolding.lift_mem _) (fun _ => WhittakerUnfolding.lift_mem _) (by simp only [WhittakerUnfolding.red_lift])

theorem eqM_DD (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (p : TwoSumInvariances F w U) (hx : x ∉ F.T) : IsMulVecEquivariant (DD F x U) := fun g u hu ξ => by
  unfold DD
  by_cases hg : IsAdelicFamily g
  · rw [tr_ad hg, tr_ad (ad_mul hg (ad_single _ _)), p.rx hF E hx hg (cx_inv_mul_up_mul_cx_mem_Kx hF hu ξ)]
  · rw [truncation_eq_zero_of_not_isAdelicFamily hg, truncation_eq_zero_of_not_isAdelicFamily (by rwa [ad_iff (ad_single _ _)])]

theorem DD_mul_mulSingle_of_Iw (hF : F.IsAdmissibleAdditiveCharacterFrame) (p : TwoSumInvariances F w U) (g h ξ) (hh : Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) h) :
    DD F x U (g * Pi.mulSingle F.v h) ξ = F.ps F.v (ell (F.pi F.v) h) * DD F x U g ξ := by
  unfold DD
  by_cases hg : IsAdelicFamily g
  · rw [tr_ad hg, tr_ad (ad_mul hg (ad_single _ _)), p.r _ _ g _ (ad_single _ _) hg (fun z hz => ?_) (by simpa using hh) fun V hV => ?_, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne fun e : z = F.v => hF.2.2.2.2.1 (e ▸ hz)]; exact one_mem _
    · simp [Pi.mulSingle_eq_of_ne (ne_and_notMem_of_notMem_places hV).1, up_id]
  · rw [truncation_eq_zero_of_not_isAdelicFamily hg, truncation_eq_zero_of_not_isAdelicFamily (by rwa [ad_iff (ad_single _ _)]), mul_zero]

theorem scT_DD (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (p : TwoSumInvariances F w U) (ξ) :
    ScT False F.v (F.pi F.v) ((psA F F.v).mulShift (F.pi F.v : K)⁻¹) fun g => DD F x U g ξ :=
  simpleSupercuspidalType_of_iwahori_equivariant (E.un _) (WhittakerUnfolding.frame_v hF E.p.g1) fun g u _ hu => DD_mul_mulSingle_of_Iw hF p g u ξ hu

theorem rm_eq_one_of_cong (hF : F.IsAdmissibleAdditiveCharacterFrame) {u : GL (Fin k) K} (hu : Cong x 1 u) : rm x u = 1 := by
  rw [← WhittakerUnfolding.residueMatrix_one₂]
  ext i j
  refine (WhittakerUnfolding.red_eq (unV hF x) ((mem_Kg_iff_integral_and_inv_integral.1 hu.1).1 i j) ((mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1 i j)).2 ?_
  simpa [Lo.IsDivisibleByUniformizerPow] using WhittakerUnfolding.dv_sub_one_of_cong (hF.2.1 x) le_rfl hu i j

theorem lvl_nn : 0 ≤ lvl F x := add_nonneg (by simp) (by simp)
theorem isC0_lvl_DD (hF : F.IsAdmissibleAdditiveCharacterFrame) (E : EnF F) (kt : EigenformDecompositionPremises) (p : TwoSumInvariances F w U) (hx : x ∉ F.T) (ξ) : IsCuspFormWithoutCentralCharacter (lvl F x) fun g => DD F x U g ξ := by
  have s := scT_DD (x := x) hF E p ξ
  refine kt.sc ka K Om _ _ _ _ k E.fr _ F.v _ lvl_nn (fun g hg γ => ?_) (fun g u hg hu => ?_)
    ⟨_, _, s.1, s.2.1, s.2.2.1, fun g hg h hh a => s.2.2.2 g hg h hh a False.elim⟩
  · simp only [DD]; rw [tr_ad hg, tr_ad (ad_mul (E.cst γ) hg), p.l _ _ _ (ad_single _ _) hg]
  · simp only [DD]
    rw [tr_ad hg, tr_ad (ad_mul hg (isAdelicFamily_of_KN hu))]
    refine p.r1 hF E (ad_single _ _) hg (fun z _ => (hu z).1) (by simpa [lvl, (ne_and_notMem_of_notMem_places hx).1] using hu F.v) fun V _ => ?_
    by_cases e : V = x
    · subst e
      have := cx_inv_mul_up_mul_cx_mem_Kx hF (hu V).1 ξ
      rw [rm_eq_one_of_cong hF (by simpa [lvl, (ne_and_notMem_of_notMem_places hx).1.symm] using hu V), one_mulVec] at this
      simpa using this
    · simpa [Pi.mulSingle_eq_of_ne e] using up_K (hu V).1
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
