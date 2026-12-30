import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.InverseApproximation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.SourceFactor
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.RegularSingularParts
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma mems_pt_length_and_re_bounds (hx : W.Ax c) (h2 : 2 ≤ W.𝓛 i) {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (t : ℝ) :
    (kindPointMembers (pt W i M κ t)).length ≤ 2 ∧
      ∀ a ∈ kindPointMembers (pt W i M κ t), W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ W.ι i + W.ι i / 8 := by
  have h4 : W.𝓛 i ^ (-4 : ℝ) ≤ W.ι i / 8 := by
    rw [TowerWithFamilies.ι, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast,
      div_div, one_div]
    refine inv_anti₀ (by linarith) ?_
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 3]
  have h5 : W.𝓛 i ^ (-5 : ℝ) ≤ W.𝓛 i ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have p4 : 0 ≤ W.𝓛 i ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) _
  rcases κ with π | ⟨π, π', z⟩
  · refine ⟨by simp [kindPointMembers, pt], fun a ha => ?_⟩
    simp [kindPointMembers, pt] at ha
    subst ha
    refine ⟨hκ, ?_⟩
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have q4 : (W.𝓛 i ^ 4)⁻¹ ≤ W.ι i / 8 := by simpa using h4
    have q0 : 0 ≤ (W.𝓛 i ^ 4)⁻¹ := by positivity
    split_ifs <;> constructor <;> linarith
  · obtain ⟨hcp, -⟩ := hκ
    have hz := ArtinGaloisProofs.DenominatorFactorBound.couple_re hx hcp
    obtain ⟨-, p1, p2, -, hz5, -⟩ := hcp
    refine ⟨by simp [kindPointMembers, pt], fun a ha => ?_⟩
    simp [kindPointMembers, pt] at ha
    rcases ha with rfl | rfl
    · exact ⟨p1, by simp, by simp; linarith⟩
    · exact ⟨p2, by simp; linarith, by simp; linarith⟩

lemma exists_eq_point_of_onContour {M : Set B.Form} {ξ : KindPoint B} (h : OnC W c i M ξ) : ∃ κ t, IsAdmissibleKind W c i M κ ∧ ξ = pt W i M κ t := by
  obtain ⟨hk, t, -, he⟩ := h
  exact ⟨ξ.1, t, hk, he⟩

lemma listPairProduct_eq_prod_prod_members (h h₁ : KindPoint B → List (Ptc B)) (f g : Ptc B → Ptc B) (hh : ∀ ξ, h ξ = (kindPointMembers ξ).map f)
    (hh₁ : ∀ ξ, h₁ ξ = (kindPointMembers ξ).map g) (z : ℂ) (ξ ξ₁ : KindPoint B) :
    ContinuedListDirichletProduct W (h ξ) (h₁ ξ₁) z = ((kindPointMembers ξ).map fun a => ((kindPointMembers ξ₁).map fun b =>
      W.DL (f a).1 (B.star (g b).1) (z + (f a).2 + (g b).2)).prod).prod := by
  simp [ContinuedListDirichletProduct, hh, hh₁, List.map_map, Function.comp_def]

lemma prod_inv' {α : Type} (f : α → ℂ) : ∀ l : List α, (l.map fun a => (f a)⁻¹).prod = ((l.map f).prod)⁻¹
  | [] => by simp
  | a :: l => by simp [prod_inv' f l, mul_inv, mul_comm]

lemma star_eq_iff (hx : W.Ax c) {a b : B.Form} : B.star a = B.star b ↔ a = b :=
  ⟨fun e => by have := congrArg B.star e; rwa [(hx.a4.star _).1, (hx.a4.star _).1] at this, fun e => by rw [e]⟩

lemma DL_star_star (hs : A6.Symm) (hx : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {z : ℂ}
    (hz : -c.ϑ ≤ z.re) : W.DL (B.star π) (B.star π') z = W.DL π' π z := by
  have := (hs B c W hx.a4 π π' h h' z hz).2
  rw [TowerWithFamilies.DL, TowerWithFamilies.DL, this]
  exact if_congr ((star_eq_iff hx).trans eq_comm) rfl rfl

lemma rank_and_re_bounds_of_mem_mems_pt (hx : W.Ax c) (h2 : 2 ≤ W.𝓛 i) {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (t : ℝ)
    {a : Ptc B} (ha : a ∈ kindPointMembers (pt W i M κ t)) :
    B.rank a.1 ≤ c.R ∧ B.rank (B.star a.1) ≤ c.R ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ W.ι i + W.ι i / 8 := by
  obtain ⟨hp, h1, h2'⟩ := (mems_pt_length_and_re_bounds hx h2 hκ t).2 a ha
  exact ⟨hp.1, by rw [(hx.a4.star a.1).2.1]; exact hp.1, h1, h2'⟩

lemma generalPairFactor_eq_four_products (hs : A6.Symm) (hx : W.Ax c) (h2 : 2 ≤ W.𝓛 i) (hι : 4 * W.ι i ≤ c.ϑ) {M : Set B.Form}
    {ξ ξ₁ : KindPoint B} (h : OnC W c i M ξ) (h' : OnC W c i M ξ₁) {α : ℂ} (hα : 0 ≤ α.re) :
    pfG W α ξ ξ₁ = ContinuedListDirichletProduct W (hmL ξ) (hmL ξ₁) α * ContinuedListDirichletProduct W (kindPointMembers ξ) (kindPointMembers ξ₁) α * (ContinuedListDirichletProduct W (kindPointMembers ξ) (hmL ξ₁) α)⁻¹ *
      (ContinuedListDirichletProduct W (hmL ξ) (kindPointMembers ξ₁) α)⁻¹ := by
  obtain ⟨κ, t, hκ, rfl⟩ := exists_eq_point_of_onContour h
  obtain ⟨κ₁, t₁, hκ₁, rfl⟩ := exists_eq_point_of_onContour h'
  have hmh : ∀ η : KindPoint B, hmL η = (kindPointMembers η).map fun a => (B.star a.1, -a.2) := fun η => rfl
  have hid : ∀ η : KindPoint B, kindPointMembers η = (kindPointMembers η).map id := fun η => by simp
  rw [listPairProduct_eq_prod_prod_members hmL hmL _ _ hmh hmh, listPairProduct_eq_prod_prod_members kindPointMembers kindPointMembers _ _ hid hid, listPairProduct_eq_prod_prod_members kindPointMembers hmL _ _ hid hmh,
    listPairProduct_eq_prod_prod_members hmL kindPointMembers _ _ hmh hid]
  simp only [← prod_inv', ← List.prod_map_mul]
  unfold pfG
  refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
  refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
  obtain ⟨ra, -, la, ua⟩ := rank_and_re_bounds_of_mem_mems_pt hx h2 hκ t ha
  obtain ⟨rb, -, lb, ub⟩ := rank_and_re_bounds_of_mem_mems_pt hx h2 hκ₁ t₁ hb
  have h0 : 0 ≤ W.ι i := by unfold TowerWithFamilies.ι; positivity
  simp only [id, (hx.a4.star b.1).1]
  rw [DL_star_star hs hx ra rb (by simp; linarith)]
  simp only [TowerWithFamilies.pf, sub_eq_add_neg]
  rw [show α + b.2 + -a.2 = α + -a.2 + b.2 by ring]

lemma generalPairFactor_comm_of_onContour (hs : A6.Symm) (hx : W.Ax c) (h2 : 2 ≤ W.𝓛 i) (hι : 5 * W.ι i ≤ c.ϑ) {M : Set B.Form}
    {ξ ξ₁ : KindPoint B} (h : OnC W c i M ξ) (h' : OnC W c i M ξ₁) {α : ℂ} (hα : 0 ≤ α.re) :
    pfG W α ξ₁ ξ = pfG W α ξ ξ₁ := by
  obtain ⟨κ, t, hκ, rfl⟩ := exists_eq_point_of_onContour h
  obtain ⟨κ₁, t₁, hκ₁, rfl⟩ := exists_eq_point_of_onContour h'
  unfold pfG
  simp only [← Multiset.prod_coe, ← Multiset.map_coe]
  rw [Multiset.prod_map_prod_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => congrArg _ (Multiset.map_congr rfl fun b hb => ?_))
  obtain ⟨ra, ra', la, ua⟩ := rank_and_re_bounds_of_mem_mems_pt hx h2 hκ t ha
  obtain ⟨rb, rb', lb, ub⟩ := rank_and_re_bounds_of_mem_mems_pt hx h2 hκ₁ t₁ hb
  have h0 : 0 ≤ W.ι i := by unfold TowerWithFamilies.ι; positivity
  have e1 : W.DL (B.star b.1) a.1 (α - a.2 - b.2) = W.DL (B.star a.1) b.1 (α - a.2 - b.2) := by
    have := DL_star_star hs hx ra rb' (z := α - a.2 - b.2) (by simp; linarith)
    rw [(hx.a4.star b.1).1] at this
    exact this.symm
  have e2 : W.DL b.1 (B.star a.1) (α + a.2 + b.2) = W.DL a.1 (B.star b.1) (α + a.2 + b.2) := by
    have := DL_star_star hs hx ra' rb (z := α + a.2 + b.2) (by simp; linarith)
    rw [(hx.a4.star a.1).1] at this
    exact this.symm
  simp only [TowerWithFamilies.pf]
  rw [show α - b.2 - a.2 = α - a.2 - b.2 by ring, show α + b.2 + a.2 = α + a.2 + b.2 by ring, e1, e2]
  ring

lemma norm_DL_le_exp (hm : MeanValueSeriesProperties.Mono) (hx : W.Ax c) (π π' : B.Form) (hr : B.rank π ≤ c.R) (hr' : B.rank π' ≤ c.R) (z : ℂ)
    (hz : 0 < z.re) (δ : ℝ) (hd : nsq (sh (W.dat π) (z.re / 2 : ℝ)) ≤ δ)
    (hd' : nsq (sh (W.dat π') (z.re / 2 : ℝ)) ≤ δ) : ‖W.DL π π' z‖ ≤ Real.exp δ := by
  obtain ⟨hp0, -, -, -, -, -, hcs, -⟩ := hm B.toPlaces hx.pl
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hp0 p).2.2.2
  let e : B.P ≃ B.P := ⟨bar, bar, fun p => (hp0 p).1, fun p => (hp0 p).1⟩
  have hr2 : (z / 2).re = z.re / 2 := by simp
  have na : ∀ p, ‖sh (W.dat π) (z / 2) p‖ ^ 2 = ‖sh (W.dat π) (z.re / 2 : ℝ) p‖ ^ 2 := fun p => by
    rw [ArtinGaloisProofs.DenominatorFactorBound.sh_norm hn, ArtinGaloisProofs.DenominatorFactorBound.sh_norm hn, hr2, Complex.ofReal_re]
  have nb : ∀ p, ‖sh (st (W.dat π')) (z / 2) p‖ ^ 2 = ‖sh (W.dat π') (z.re / 2 : ℝ) (e p)‖ ^ 2 := fun p => by
    rw [ArtinGaloisProofs.DenominatorFactorBound.sh_norm hn, ArtinGaloisProofs.DenominatorFactorBound.sh_norm hn, hr2, Complex.ofReal_re]; simp [e, st, (hp0 p).2.1]
  have sa : Summable fun p => ‖sh (W.dat π) (z / 2) p‖ ^ 2 := by
    simp only [na]; exact hx.a4.summ π hr _ (by linarith)
  have sb : Summable fun p => ‖sh (st (W.dat π')) (z / 2) p‖ ^ 2 := by
    simp only [nb]; exact (e.summable_iff (f := fun p => ‖sh (W.dat π') (z.re / 2 : ℝ) p‖ ^ 2)).2 (hx.a4.summ π' hr' _ (by linarith))
  have hb := (hcs _ _ sa sb).2
  have ea : nsq (sh (W.dat π) (z / 2)) ≤ δ := by simp only [nsq, na]; exact hd
  have eb : nsq (sh (st (W.dat π')) (z / 2)) ≤ δ := by
    simp only [nsq, nb]; rw [e.tsum_eq (fun p => ‖sh (W.dat π') (z.re / 2 : ℝ) p‖ ^ 2)]; exact hd'
  have hpr : pr (sh (W.dat π) z) (st (W.dat π')) = pr (sh (W.dat π) (z / 2)) (sh (st (W.dat π')) (z / 2)) := by
    refine tsum_congr fun p => ?_
    have : (nm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hn p; omega)
    simp only [sh, (hp0 p).2.1]
    conv_lhs => rw [show -z = -(z / 2) + -(z / 2) by ring, Complex.cpow_add _ _ this]
    ring
  have hδ : 0 ≤ δ := le_trans (tsum_nonneg fun p => by positivity) ea
  rw [hx.a4.eq π π' hr hr' z hz, D, hpr, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  refine le_of_pow_le_pow_left₀ two_ne_zero hδ (hb.trans ?_)
  rw [pow_two δ]
  exact mul_le_mul ea eb (tsum_nonneg fun p => by positivity) hδ

lemma prod_le {α : Type} (f : α → ℂ) {b : ℝ} (hb : 1 ≤ b) {n : ℕ} : ∀ l : List α, l.length ≤ n →
    (∀ a ∈ l, ‖f a‖ ≤ b) → ‖(l.map f).prod‖ ≤ b ^ n := by
  intro l hn h
  refine le_trans ?_ (pow_le_pow_right₀ hb hn)
  clear hn
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h a (by simp)) (ih fun a' ha' => h a' (by simp [ha'])) (norm_nonneg _) (by linarith)

end ArtinGaloisProofs.RegularSingularParts
