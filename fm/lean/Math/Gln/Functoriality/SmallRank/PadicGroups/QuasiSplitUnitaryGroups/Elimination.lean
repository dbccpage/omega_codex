import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FlagCoordinates
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EvenMatrixIdentities
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Wh
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
def Cl (x : FlagIndex n → A) (b0 : FlagIndex n) (T : GG n A) : Prop := (∀ b, x b = x b0 * M T⁻¹ b0 b) ∧
  ∀ a b, M T a b ≠ (1 : MM n A) a b → (a = b0 ∧ b ≠ b0 ∧ x b ≠ 0) ∨ (b = b0.rev ∧ a.rev ≠ b0 ∧ x a.rev ≠ 0)
theorem half {g T : GG n A} {a0 b0} (hb : b0 ≠ mid n) (h : Cl (M g a0) b0 T) : (∀ a, M (g * T) a b0 = M g a b0) ∧
    Sg (g * T) a0 b0 ∧ ∀ b ≠ b0, (M g a0 b.rev ≠ 0 → b.rev = b0) → Sg T b b := by
  refine ⟨fun a => ?_, fun b e => ?_, fun b e k y e' => not_not.1 fun hb => ?_⟩
  · rw [M_mul, mul_apply, Finset.sum_congr rfl (g := fun c => M g a c * (1 : MM n A) c b0), ← mul_apply, Matrix.mul_one]
    intro c _
    refine congrArg _ (not_not.1 fun k => ?_)
    rcases h.2 c b0 k with ⟨-, x, -⟩ | ⟨x, -⟩
    exacts [x rfl, hb (rev_eq.1 x.symm)]
  · have := congrFun (congrFun (congrArg M (inv_mul_cancel T)) b0) b
    rw [M_mul, M_one, one_apply_ne e.symm, mul_apply] at this
    rw [M_mul, mul_apply, Finset.sum_congr rfl fun c _ => by rw [h.1 c, mul_assoc], ← Finset.mul_sum, this, mul_zero]
  · rcases h.2 b y (by rwa [one_apply_ne e'.symm]) with ⟨x, -⟩ | ⟨-, x, y⟩
    exacts [e x, x (k y)]
theorem iso_mid [NoZeroDivisors A] {x : FlagIndex n → A} (h : Iso x) (z : ∀ b ≠ mid n, x b = 0 ∨ x b.rev = 0) : x (mid n) = 0 := by
  rw [Iso, Finset.sum_eq_single (mid n) (fun b _ e => by rcases z b e with k | k <;> simp [k]) (by simp), rev_mid] at h
  simpa using h
variable [IsDomain A] {P : Subgroup (GG n A)} {good : (FlagIndex n → A) → FlagIndex n → Prop}
theorem elim (cl : ∀ x b0, Iso x → b0 ≠ mid n → x b0 ≠ 0 → good x b0 → ∃ T ∈ P, Cl x b0 T)
    (piv : ∀ (g : GG n A) (R : Finset (FlagIndex n)), (∀ a ∈ R, a.rev ∈ R) → (∃ a ∉ R, a ≠ mid n) → (∀ a ∉ R, ∀ b, M g a b ≠ 0 → ∀ c ∈ R, M g c b = 0) →
      ∃ a0 ∉ R, a0 ≠ mid n ∧ ∃ b0 ≠ mid n, M g a0 b0 ≠ 0 ∧ good (M g a0) b0 ∧ good (M g⁻¹ b0.rev) a0.rev)
    (k : ℕ) : ∀ (R : Finset (FlagIndex n)) (g : GG n A), Rᶜ.card ≤ k → (∀ a ∈ R, a.rev ∈ R) → (∀ a ∈ R, ∃ b, Sg g a b) →
    ∃ p ∈ P, ∃ q ∈ P, ∀ a ≠ mid n, ∃ b, Sg (p * g * q) a b := by
  induction k with
  | zero =>
    intro R g hk _ h
    have : R = Finset.univ := by simpa using hk
    exact ⟨1, one_mem _, 1, one_mem _, fun a _ => by simpa using h a (by simp [this])⟩
  | succ k ih =>
    intro R g hk hs h
    classical
    by_cases ex : ∃ a ∉ R, a ≠ mid n
    swap
    · exact ⟨1, one_mem _, 1, one_mem _, fun a e => by simpa using h a (not_not.1 fun x => ex ⟨a, x, e⟩)⟩
    have col : ∀ {g : GG n A}, (∀ a ∈ R, ∃ b, Sg g a b) → ∀ a ∈ R, ∀ b c, M g a b ≠ 0 →
        M g c b ≠ 0 → c = a := fun {g} h a ha b c h1 h2 => by
      obtain ⟨b', hb'⟩ := h _ (hs a ha)
      obtain ⟨b1, hb1⟩ := h a ha
      have e1 : b = b1 := not_not.1 fun e => h1 (hb1 b e)
      obtain rfl := hb1.sw hb'
      simpa using hb'.col (c := c) (by simpa [← e1] using h2)
    obtain ⟨a0, m0, n0, b0, n1, h0, g1, g2⟩ := piv g R hs ex fun a ha b x c hc =>
      not_not.1 fun y => ha (col h c hc b a y x ▸ hc)
    obtain ⟨T, t1, t⟩ := cl _ b0 (row_iso g n0) n1 h0 g1
    obtain ⟨t2, t3, t4⟩ := half n1 t
    have h1 : ∀ a ∈ R, ∃ b, Sg (g * T) a b := fun a ha => by
      obtain ⟨b, hb⟩ := h a ha
      refine ⟨b, hb.mul (t4 b (fun e => m0 (col h a ha b a0 hb.ne (e ▸ h0) ▸ ha)) fun x => ?_)⟩
      exact (m0 (hb.col x ▸ hs a ha)).elim
    have nR : ∀ a, M (g * T) a b0 ≠ 0 → a ∉ R := fun a x ha => m0 (col h1 a ha b0 a0 x t3.ne ▸ ha)
    have nm : ∀ {a : FlagIndex n}, a ≠ mid n → a.rev ≠ mid n := fun h e => h (by rw [← rev_mid, ← e, Fin.rev_rev])
    have e : M (g * T)⁻¹ b0.rev = M g⁻¹ b0.rev := funext fun c => by simp only [M_inv_apply, Fin.rev_rev, t2]
    obtain ⟨S, s1, s⟩ := cl _ a0.rev (row_iso (g * T)⁻¹ (nm n1)) (nm n0) (inv_ne.2 (by simpa using t3.ne)) (e ▸ g2)
    obtain ⟨-, s3, s4⟩ := half (nm n0) s
    obtain ⟨p, p1, q, q1, H⟩ := ih (insert a0 (insert a0.rev R)) (S⁻¹ * (g * T)) (by
        have : (insert a0 (insert a0.rev R))ᶜ ⊂ Rᶜ := Finset.compl_ssubset_compl.2
          ((Finset.ssubset_iff_of_subset (fun x hx => by simp [hx])).2 ⟨a0, by simp, m0⟩)
        have := Finset.card_lt_card this
        omega) (by
        intro a ha
        simp only [Finset.mem_insert] at ha ⊢
        rcases ha with rfl | rfl | ha
        exacts [.inr (.inl rfl), .inl (by simp), .inr (.inr (hs a ha))]) (by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact ⟨_, (s4 a (Ne.symm (mt rev_eq.1 n0)) fun _ => rfl).inv.mul t3⟩
        · exact ⟨_, by simpa using s3.inv⟩
        · obtain ⟨b, hb⟩ := h1 a ha
          refine ⟨b, (s4 a (fun e => m0 (by simpa [e] using hs a ha)) fun x => ?_).inv.mul hb⟩
          exact (nR a (by simpa using inv_ne.1 x) ha).elim)
    exact ⟨p * S⁻¹, mul_mem p1 (inv_mem s1), T * q, mul_mem t1 q1, by simpa only [mul_assoc] using H⟩
theorem mono_of {g : GG n A} (h : ∀ a ≠ mid n, ∃ b, Sg g a b) :
    ∃ π : Equiv.Perm (FlagIndex n), (∀ a, π a.rev = (π a).rev) ∧ ∀ a, Sg g a (π a) := by
  classical
  choose! p hp using h
  have nm : ∀ a ≠ mid n, p a ≠ mid n := fun a e k => (hp a e).ne (k ▸ iso_mid (row_iso g e) fun b x =>
    .inl (hp a e b (k ▸ x)))
  let π := Function.update p (mid n) (mid n)
  have e1 : ∀ a ≠ mid n, π a = p a := fun a e => Function.update_of_ne e _ _
  have e2 : π (mid n) = mid n := Function.update_self _ _ _
  have pi : Function.Injective π := fun a b e => by
    by_cases x : a = mid n <;> by_cases y : b = mid n
    · rw [x, y]
    · rw [x, e2, e1 b y] at e; exact (nm b y e.symm).elim
    · rw [y, e2, e1 a x] at e; exact (nm a x e).elim
    · rw [e1 a x, e1 b y] at e
      exact not_not.1 fun k => (hp a x).inv.ne (e ▸ (hp b y).inv a k)
  have H : ∀ a, Sg g a (π a) := fun a => by
    by_cases x : a = mid n
    · rw [x, e2]
      intro b e
      obtain ⟨c, hc⟩ := pi.bijective_of_finite.2 b.rev
      have y : c ≠ mid n := fun z => e (by rw [z, e2] at hc; rw [← rev_mid, hc, Fin.rev_rev])
      by_contra z
      have := (hp c y).col (c := mid n) (by rwa [← e1 c y, hc, Fin.rev_rev])
      exact y (by rw [← rev_mid, this, Fin.rev_rev])
    · rw [e1 a x]; exact hp a x
  exact ⟨Equiv.ofBijective π pi.bijective_of_finite, fun a => (H a).sw (H _), H⟩
theorem elim' (cl : ∀ x b0, Iso x → b0 ≠ mid n → x b0 ≠ 0 → good x b0 → ∃ T ∈ P, Cl x b0 T)
    (piv : ∀ (g : GG n A) (R : Finset (FlagIndex n)), (∀ a ∈ R, a.rev ∈ R) → (∃ a ∉ R, a ≠ mid n) → (∀ a ∉ R, ∀ b, M g a b ≠ 0 → ∀ c ∈ R, M g c b = 0) →
      ∃ a0 ∉ R, a0 ≠ mid n ∧ ∃ b0 ≠ mid n, M g a0 b0 ≠ 0 ∧ good (M g a0) b0 ∧ good (M g⁻¹ b0.rev) a0.rev)
    (g : GG n A) : ∃ p ∈ P, ∃ q ∈ P, ∃ π : Equiv.Perm (FlagIndex n), (∀ a, π a.rev = (π a).rev) ∧ ∀ a, Sg (p * g * q) a (π a) :=
  let ⟨p, a, q, b, h⟩ := elim cl piv _ ∅ g le_rfl (by simp) (by simp)
  ⟨p, a, q, b, mono_of h⟩
omit [IsDomain A] in
theorem cl_of {x : FlagIndex n → A} {b0 c} {T : GG n A} (h : (∀ b, x b = x b0 * M T⁻¹ b0 b) ∧ ∀ a b, M T a b = (1 : MM n A) a b ∨
      (a = b0 ∧ b ≠ b0 ∧ (M T a b = -(c * x b) ∨ M T a b = star (c * x b))) ∨
      (b = b0.rev ∧ a.rev ≠ b0 ∧ M T a b = star (c * x a.rev))) : Cl x b0 T := ⟨h.1, fun a b e => by
  rcases h.2 a b with k | ⟨k1, k2, k⟩ | ⟨k1, k2, k⟩
  · exact (e k).elim
  · exact .inl ⟨k1, k2, fun z => e (by rw [one_apply_ne (k1 ▸ k2.symm)]; simpa [z] using k)⟩
  · exact .inr ⟨k1, k2, fun z => e (by rw [one_apply_ne (by rintro rfl; simp [k1] at k2)]; simpa [z] using k)⟩⟩
omit [IsDomain A] in
theorem row_ne [Nontrivial A] (g : GG n A) (a) : ∃ b, M g a b ≠ 0 := by
  by_contra k; push Not at k
  exact Sg.ne (g := g) (a := a) (b := a) (fun b _ => k b) (k a)
def IsUnitriangular₃ (X : MM n A) : Prop := ∀ a b, b ≤ a → X a b = (1 : MM n A) a b
omit [IsDomain A] in
theorem mem_N {g : GG n A} : g ∈ OddUnitaryBorelRadical n A ↔ IsUnitriangular₃ (M g) := by
  have o : ∀ i j : OddUnitaryIndex n, wG (wtB n) i ≤ wG (wtB n) j ↔ ixE n j ≤ ixE n i := by
    rintro ((a | a) | a) ((b | b) | b) <;> simp only [wG, wtB, ixE, Sum.elim_inl, Sum.elim_inr, Equiv.coe_fn_mk, Fin.mk_le_mk,
      Pi.zero_apply] <;>
      (try have := a.2) <;> (try have := b.2) <;> omega
  refine mem_unitaryRadical_iff.trans ⟨fun h a b l => ?_, fun h i j l => ?_⟩
  · obtain ⟨a, rfl⟩ := (ixE n).surjective a
    obtain ⟨b, rfl⟩ := (ixE n).surjective b
    rw [flagMatrix_apply_index]; exact (h a b ((o a b).2 l)).trans (by simp [one_apply])
  · exact (flagMatrix_apply_index g i j).symm.trans ((h _ _ ((o i j).1 l)).trans (by simp [one_apply]))
theorem bruhat_decomposition_of_isField (hF : IsField A) (g : GG n A) : ∃ p ∈ OddUnitaryBorelRadical n A, ∃ q ∈ OddUnitaryBorelRadical n A, ∃ π : Equiv.Perm (FlagIndex n),
    (∀ a, π a.rev = (π a).rev) ∧ ∀ a, Sg (p * g * q) a (π a) := by
  classical
  refine elim' (good := fun x b0 => ∀ b < b0, x b = 0) (fun x b0 a b c d => ?_) (fun g R hs ⟨a1, m1, n1⟩ h => ?_) g
  · obtain ⟨c, hc⟩ := hF.mul_inv_cancel c
    obtain ⟨T, t⟩ := clear x a b0 b c hc
    refine ⟨T, mem_N.2 fun i j l => not_not.1 fun e => ?_, cl_of t⟩
    rcases (cl_of t).2 i j e with ⟨rfl, k, z⟩ | ⟨rfl, k, z⟩
    · exact z (d j (lt_of_le_of_ne l k))
    · exact z (d _ (lt_of_le_of_ne (Fin.rev_le_iff.1 l) k))
  obtain ⟨a0, m0, mx⟩ := Rᶜ.exists_max_image id ⟨a1, by simpa⟩
  simp only [Finset.mem_compl, id] at m0 mx
  have n0 : a0 ≠ mid n := fun e => by
    have a := mx a1 m1
    have b := mx a1.rev fun k => m1 (by simpa using hs _ k)
    have := a1.2
    simp only [e, Fin.le_def, Fin.val_rev, mid, ne_eq, Fin.ext_iff] at a b n1; omega
  obtain ⟨b0, h0, mn⟩ := (Finset.univ.filter fun b => M g a0 b ≠ 0).exists_min_image id
    (let ⟨b, k⟩ := row_ne g a0; ⟨b, by simpa⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at h0 mn
  have z : ∀ b < b0, M g a0 b = 0 := fun b l => not_not.1 fun k => l.not_ge (mn b k)
  refine ⟨a0, m0, n0, b0, fun e => h0 (e ▸ iso_mid (row_iso g n0) fun b x => ?_), h0, z, fun c l => ?_⟩
  · rcases lt_or_gt_of_ne x with l | l
    · exact .inl (z b (e ▸ l))
    · exact .inr (z _ (by rw [e, ← rev_mid]; exact Fin.rev_lt_rev.2 l))
  · rw [M_inv_apply, Fin.rev_rev, h a0 m0 b0 h0 _ (not_not.1 fun k => (Fin.lt_rev_iff.1 l).not_ge (mx _ k)), star_zero]
end UnitaryLift.Wh
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Wh
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
def ell (X : MM n A) : A := ∑ a : FlagIndex n, ∑ b : FlagIndex n, if (b : ℕ) = a + 1 ∧ (a : ℕ) < n then X a b else 0
theorem whittakerArg_eq_flagMatrix (g : GG n A) : whittakerArgument g = ell (M g) := by
  have z : ∀ i : Fin n, ¬ 2 * n - i < n := fun i => by omega
  have z' : ∀ i j : Fin n, ¬ 2 * n - j = i + 1 := fun i j => by omega
  rw [ell, ← (ixE n).sum_comp]
  simp only [← (ixE n).sum_comp (fun b => if _ then _ else _), flagMatrix_apply_index]
  simp [Fintype.sum_sum_type, ixE, whittakerArgument, superdiagonalSum_fin, eA, z, z', Finset.sum_add_distrib, toBlocks₁₁, eq_comm (a := n)]
theorem isUnitriangular_iff_radical₂ {X : MM n A} : IsUnitriangular₃ X ↔ Rad (fun a : FlagIndex n => -(a : ℤ)) X := by simp [IsUnitriangular₃, Rad]
theorem IsUnitriangular₃.mul {X Y : MM n A} (h : IsUnitriangular₃ X) (h' : IsUnitriangular₃ Y) : IsUnitriangular₃ (X * Y) := isUnitriangular_iff_radical₂.2 ((isUnitriangular_iff_radical₂.1 h).mul (isUnitriangular_iff_radical₂.1 h'))
theorem IsUnitriangular₃.inv {X Y : MM n A} (h : IsUnitriangular₃ X) (e : Y * X = 1) : IsUnitriangular₃ Y := isUnitriangular_iff_radical₂.2 ((isUnitriangular_iff_radical₂.1 h).inv e)
theorem IsUnitriangular₃.det {X : MM n A} (h : IsUnitriangular₃ X) : X.det = 1 := (isUnitriangular_iff_radical₂.1 h).det
theorem IsUnitriangular₃.adj {X Y : MM n A} (h : IsUnitriangular₃ X) (h' : IsUnitriangular₃ Y) {a b : FlagIndex n} (e : (b : ℕ) = a + 1) :
    (X * Y) a b = X a b + Y a b := by
  rw [mul_apply, Finset.sum_eq_add a b (by rintro rfl; omega) (fun c _ hc => ?_) (by simp) (by simp),
    h a a le_rfl, h' b b le_rfl]
  · simp [add_comm]
  · by_cases k : c ≤ a
    · rw [h a c k, one_apply_ne hc.1.symm, zero_mul]
    · rw [h' c b (by have := mt Fin.ext hc.2; simp only [Fin.le_def] at *; omega), one_apply_ne hc.2, mul_zero]
theorem ell_congr {X Y : MM n A} (h : ∀ a b : FlagIndex n, (b : ℕ) = a + 1 → X a b = Y a b) : ell X = ell Y :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    split_ifs with e
    exacts [h a b e.1, rfl]
theorem ell_add (X Y : MM n A) : ell (X + Y) = ell X + ell Y := by
  simp only [ell, Matrix.add_apply, LocalHarmonicAnalysis.GelfandKazhdan.ite_add_zero_aux, Finset.sum_add_distrib]
theorem one_adj {a b : FlagIndex n} (e : (b : ℕ) = a + 1) : (1 : MM n A) a b = 0 := one_apply_ne (by rintro rfl; omega)
theorem ell_one : ell (1 : MM n A) = 0 := (ell_congr (Y := 0) fun a b e => one_adj e).trans (by simp [ell])
theorem whittakerArg_mul_of_mem_borelRadical {x y : GG n A} (hx : x ∈ OddUnitaryBorelRadical n A) (hy : y ∈ OddUnitaryBorelRadical n A) : whittakerArgument (x * y) = whittakerArgument x + whittakerArgument y := by
  rw [whittakerArg_eq_flagMatrix, whittakerArg_eq_flagMatrix, whittakerArg_eq_flagMatrix, ← ell_add, M_mul]
  exact ell_congr fun a b e => (mem_N.1 hx).adj (mem_N.1 hy) e
theorem ell_single (p q : FlagIndex n) (x : A) : ell (single p q x) = if (q : ℕ) = p + 1 ∧ (p : ℕ) < n then x else 0 := by
  rw [ell, Finset.sum_eq_single p (fun a _ e => by simp [e.symm]) (by simp),
    Finset.sum_eq_single q (fun a _ e => by simp [e.symm]) (by simp), single_apply_same]
theorem sig_single (p q : FlagIndex n) (x : A) : sig (single p q x) = single q.rev p.rev (star x) := by
  ext a b
  simp only [sig_apply, single_apply, apply_ite star, star_zero, Fin.rev_eq_iff, and_comm]
def eta (a : FlagIndex n) : A := (-1) ^ (a : ℕ)
theorem eta_sq (a : FlagIndex n) : (eta a : A) * eta a = 1 := by simp [eta, ← mul_pow]
theorem eta_rev (a : FlagIndex n) : (eta a.rev : A) = eta a := by
  have := a.2
  rw [← mul_one (eta a.rev), ← eta_sq a, ← mul_assoc, eta, eta, ← pow_add, Even.neg_one_pow ⟨n, by rw [Fin.val_rev]; omega⟩, one_mul]
theorem star_eta (a : FlagIndex n) : star (eta a : A) = eta a := by simp [eta]
def signedAntitranspose (Y : MM n A) : MM n A := of fun a b => eta a * Y b.rev a.rev * eta b
theorem signedAntitranspose_apply (Y : MM n A) (a b) : signedAntitranspose Y a b = eta a * Y b.rev a.rev * eta b := rfl
theorem signedAntitranspose_mul (X Y : MM n A) : signedAntitranspose (X * Y) = signedAntitranspose Y * signedAntitranspose X := by
  ext a b
  simp only [signedAntitranspose_apply, mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun c => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  linear_combination (-(eta a * eta b * X b.rev c * Y c a.rev)) * eta_sq (A := A) c.rev
theorem signedAntitranspose_one : signedAntitranspose (1 : MM n A) = 1 := by
  ext a b
  by_cases e : a = b
  · subst e; simp [signedAntitranspose_apply, eta_sq]
  · rw [signedAntitranspose_apply, one_apply_ne e, one_apply_ne (by simpa [eq_comm] using e)]; simp
def tau (g : GG n A) : GG n A := mkM (signedAntitranspose (M g)) (by
  have : sig (signedAntitranspose (M g)) = signedAntitranspose (sig (M g)) := by
    ext a b; simp only [sig_apply, signedAntitranspose_apply, star_mul', star_eta, eta_rev]; ring
  rw [this, ← signedAntitranspose_mul, sig_M, signedAntitranspose_one])
theorem M_tau (g : GG n A) (a b) : M (tau g) a b = eta a * M g b.rev a.rev * eta b := by rw [tau, M_mk]; rfl
theorem tau_mul (g h : GG n A) : tau (g * h) = tau h * tau g := M_inj (by simp only [tau, M_mul, M_mk, signedAntitranspose_mul])
theorem tau_tau (g : GG n A) : tau (tau g) = g := M_inj (by
  ext a b
  simp only [M_tau, eta_rev, Fin.rev_rev]
  linear_combination (M g a b * eta b * eta b) * eta_sq (A := A) a + M g a b * eta_sq (A := A) b)
theorem tau_N {x : GG n A} (h : x ∈ OddUnitaryBorelRadical n A) : tau x ∈ OddUnitaryBorelRadical n A ∧ whittakerArgument (tau x) = star (whittakerArgument x) := by
  refine ⟨mem_N.2 fun a b l => ?_, ?_⟩
  · rw [M_tau, mem_N.1 h _ _ (Fin.rev_le_rev.2 l), ← signedAntitranspose_apply, signedAntitranspose_one]
  · rw [whittakerArg_eq_flagMatrix, whittakerArg_eq_flagMatrix, ell_congr (Y := of fun a b => star (M x a b)) fun a b e => ?_]
    · simp [ell, apply_ite star]
    · have := (mem_N.1 (inv_mem h)).adj (mem_N.1 h) e
      rw [← M_mul, inv_mul_cancel, M_one, one_adj e, M_inv_apply] at this
      have := congrArg star this
      rw [star_add, star_star, star_zero] at this
      rw [M_tau, of_apply, show (eta b : A) = -eta a by simp [eta, e, pow_succ]]
      linear_combination (-M x b.rev a.rev) * eta_sq (A := A) a + this
def SU (X : MM n A) : Prop := ∀ a b, b ≤ a → X a b = 0
def IsCayleyTransform (X : MM n A) (y : GG n A) : Prop := M y * (1 - (X - sig X)) = 1 + (X - sig X)
theorem SU.d {X : MM n A} (h : SU X) : SU (X - sig X) := fun a b l => by
  simp [sig_apply, h a b l, h _ _ (Fin.rev_le_rev.2 l)]
theorem SU.p {X : MM n A} (h : SU X) : IsUnitriangular₃ (1 + X) := fun a b l => by simp [h a b l]
theorem SU.q {X : MM n A} (h : SU X) : IsUnitriangular₃ (1 - X) := fun a b l => by simp [h a b l]
theorem SU.single {p q : FlagIndex n} (l : p < q) (x : A) : SU (single p q x) := fun a b k =>
  single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact l.not_ge k)
theorem adj_mul {X : MM n A} (h : IsUnitriangular₃ X) : X.adjugate * X = 1 := by rw [adjugate_mul, h.det, one_smul]
theorem exists_isCayleyTransform {X : MM n A} (h : SU X) : ∃ y, IsCayleyTransform X y := by
  have s : sig (X - sig X) = -(X - sig X) := by rw [sig_sub, sig_sig, neg_sub]
  have e := adj_mul h.d.q
  unfold IsCayleyTransform
  generalize X - sig X = D at *
  generalize (1 - D).adjugate = Q at e
  have e' := mul_eq_one_comm.1 e
  have f := congrArg sig e
  rw [sig_mul, sig_sub, sig_one, s, sub_neg_eq_add] at f
  have c : (1 + D) * Q = Q * (1 + D) := by
    calc _ = Q * ((1 - D) * (1 + D)) * Q := by rw [← mul_assoc, e, one_mul]
      _ = Q * (1 + D) * ((1 - D) * Q) := by noncomm_ring
      _ = _ := by rw [e', mul_one]
  refine ⟨mkM ((1 + D) * Q) ?_, by rw [M_mk, mul_assoc, e, mul_one]⟩
  rw [sig_mul, sig_add, sig_one, s, c, ← mul_assoc, mul_assoc Q, f, mul_one, ← sub_eq_add_neg, e]
theorem IsCayleyTransform.eq {X : MM n A} {y} (h : SU X) (c : IsCayleyTransform X y) : M y = (1 + (X - sig X)) * (1 - (X - sig X)).adjugate := by
  rw [← c, mul_assoc, mul_eq_one_comm.1 (adj_mul h.d.q), mul_one]
theorem IsCayleyTransform.N {X : MM n A} {y} (h : SU X) (c : IsCayleyTransform X y) :
    y ∈ OddUnitaryBorelRadical n A ∧ whittakerArgument y + 2 * ell (sig X) = 2 * ell X := by
  have u : IsUnitriangular₃ (M y) := c.eq h ▸ h.d.p.mul (h.d.q.inv (adj_mul h.d.q))
  refine ⟨mem_N.2 u, ?_⟩
  rw [whittakerArg_eq_flagMatrix, two_mul, two_mul, ← ell_add, ← ell_add, ← ell_add]
  refine ell_congr fun a b e => ?_
  have := u.adj h.d.q e
  rw [c] at this
  simp only [Matrix.add_apply, Matrix.sub_apply] at this ⊢
  linear_combination -this
theorem IsCayleyTransform.conj {X : MM n A} {y} (c : IsCayleyTransform X y) (r : GG n A) : IsCayleyTransform (M r * X * M r⁻¹) (r * y * r⁻¹) := by
  have e : M r⁻¹ * M r = 1 := by rw [← M_mul, inv_mul_cancel, M_one]
  have e' := mul_eq_one_comm.1 e
  have s : sig (M r * X * M r⁻¹) = M r * sig X * M r⁻¹ := by
    rw [sig_mul, sig_mul, M_inv, sig_sig, mul_assoc]
  unfold IsCayleyTransform at *
  rw [s, M_mul, M_mul]
  calc _ = M r * M y * M r⁻¹ - M r * M y * (M r⁻¹ * M r) * (X - sig X) * M r⁻¹ := by noncomm_ring
    _ = M r * (M y * (1 - (X - sig X))) * M r⁻¹ := by rw [e]; noncomm_ring
    _ = M r * M r⁻¹ + M r * (X - sig X) * M r⁻¹ := by rw [c]; noncomm_ring
    _ = _ := by rw [e']; noncomm_ring
theorem tri_diag {X Y : MM n A} (h : ∀ a b, b < a → X a b = 0) (h' : ∀ a b, b < a → Y a b = 0) (a) :
    (X * Y) a a = X a a * Y a a := by
  rw [mul_apply, Finset.sum_eq_single a (fun c _ e => ?_) (by simp)]
  rcases lt_or_gt_of_ne e with l | l
  · rw [h a c l, zero_mul]
  · rw [h' c a l, mul_zero]
theorem exists_diagonal_part_of_upperTriangular {g : GG n A} (h : ∀ a b, b < a → M g a b = 0) : ∃ d : GG n A, M d = diagonal fun a => M g a a := by
  refine ⟨mkM _ ?_, M_mk _ _⟩
  have : sig (diagonal fun a => M g a a) = diagonal fun a => M g⁻¹ a a := by
    ext a b; simp [sig_apply, diagonal_apply, M_inv_apply, apply_ite star, eq_comm (a := a)]
    split_ifs with e
    exacts [by rw [e], rfl]
  rw [this, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext a
  rw [← tri_diag h fun a b l => by rw [M_inv_apply, h _ _ (Fin.rev_lt_rev.2 l), star_zero], ← M_mul, mul_inv_cancel,
    M_one, one_apply_eq]
end UnitaryLift.Wh
end
end
