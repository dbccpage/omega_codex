import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodExistence.TiltSolution
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.AdmissibilityOpen
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Polynomial Matrix
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusPeriodSolution
open PadicHodge ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem p_norm : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem root_near (a : PadicAlgCl p) (ha : ‖a‖ = 1) (h : ‖a ^ p ^ 2 - a‖ < 1) :
    ∃ z : PadicAlgCl p, z ^ (p ^ 2 - 1) = 1 ∧ ‖a - z‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have hq : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
  set f : (PadicAlgCl p)[X] := X ^ p ^ 2 - X with hf
  have hm : f.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hev : ‖f.eval a‖ < 1 := by simpa [hf] using h
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm] at hev
  have : ∃ z ∈ f.roots, ‖a - z‖ < 1 := by
    by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    have key : ∀ s : Multiset (PadicAlgCl p), (∀ z ∈ s, 1 ≤ ‖a - z‖) → 1 ≤ ‖(s.map (a - ·)).prod‖ := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons z s ih =>
        intro hs
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
        exact one_le_mul_of_one_le_of_one_le (hs z (Multiset.mem_cons_self _ _))
          (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    exact absurd (key _ hc) (not_le.2 hev)
  obtain ⟨z, hz, hz1⟩ := this
  refine ⟨z, ?_, hz1⟩
  have e : z ^ p ^ 2 = z := by simpa [hf, sub_eq_zero] using ((mem_roots hm.ne_zero).1 hz)
  have z0 : z ≠ 0 := by rintro rfl; simp [ha] at hz1
  refine mul_right_cancel₀ z0 ?_
  rw [← pow_succ, Nat.sub_add_cancel hq.le, e, one_mul]

set_option maxHeartbeats 800000 in
theorem root_lift (ω : PadicAlgCl p) (hω : ω ^ (p ^ 2 - 1) = 1) :
    ∃ ζ : Fl p, ζ ^ (p ^ 2 - 1) = 1 ∧ ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = (ω : ℂ_[p]) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
  obtain ⟨f, hf⟩ : ∃ f : (Fl p)[X], f = X ^ p ^ 2 - X := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ_[p][X], g = X ^ p ^ 2 - X := ⟨_, rfl⟩
  have hm : f.Monic := by rw [hf]; exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hgm : g.Monic := by rw [hg]; exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hd : f.natDegree = p ^ 2 := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    rw [natDegree_X]; exact hq
  have hgd : g.natDegree = p ^ 2 := by
    rw [hg, natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    rw [natDegree_X]; exact hq
  have hnd : f.roots.Nodup := by
    refine nodup_roots ?_
    rw [separable_def]
    have : derivative f = -1 := by
      simp only [hf, derivative_sub, derivative_X_pow, derivative_X]
      rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega), map_zero, zero_mul, zero_sub]
    rw [this]
    exact isCoprime_one_right.neg_right
  let S := f.roots.toFinset
  let u : Fl p → ℂ_[p] := fun x => ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p])
  have hS : ∀ x ∈ S, x ^ p ^ 2 = x := fun x hx => by
    have := (mem_roots hm.ne_zero).1 (Multiset.mem_toFinset.1 hx)
    simpa [hf, sub_eq_zero] using this
  have inj : Set.InjOn u S := fun x hx y hy e => by
    refine sub_eq_zero.1 (eq_zero_of_pow_eq_self_of_tiltNorm_lt_one fl1 two_pos ?_ ?_)
    · rw [sub_pow_char_pow, hS x hx, hS y hy]
    · have : (x - y).untilt - (x.untilt - y.untilt) ∈ Ideal.span {(p : PadicComplexIntegers₃ p)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, RingHom.map_sub]
        simp only [PreTilt.mk_untilt_eq_coeff_zero, map_sub, sub_self]
      rw [show x.untilt = y.untilt from Subtype.ext e, sub_self, sub_zero, Ideal.mem_span_singleton] at this
      obtain ⟨c, hc⟩ := this
      rw [nF, hc]
      push_cast
      rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_p_lt ((mem_padicComplexInt_iff_norm_le_one₃ _).1 c.2)
  have hcard : S.card = p ^ 2 := by
    rw [Multiset.toFinset_card_of_nodup hnd, card_roots_monic_tilt _ _ hm hd]
  have sub : S.image u ⊆ g.roots.toFinset := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    refine Multiset.mem_toFinset.2 ((mem_roots hgm.ne_zero).2 ?_)
    have : u x ^ p ^ 2 = u x := by
      have := congrArg u (hS x hx)
      simpa [u, map_pow] using this
    simp [hg, this]
  have heq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injOn inj, hcard]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' g).trans hgd.le))
  have hωq : ω ^ p ^ 2 = ω := by
    rw [← Nat.sub_add_cancel hq.le, pow_succ, hω, one_mul]
  have hωm : (ω : ℂ_[p]) ∈ g.roots.toFinset := by
    refine Multiset.mem_toFinset.2 ((mem_roots hgm.ne_zero).2 ?_)
    have : (ω : ℂ_[p]) ^ p ^ 2 = (ω : ℂ_[p]) := by
      have h2 := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) hωq
      rw [map_pow] at h2
      exact h2
    simp [hg, this]
  obtain ⟨x, hx, hxu⟩ := Finset.mem_image.1 (heq ▸ hωm)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hu0 : u 0 = 0 := by
      show (((0 : Fl p).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = 0
      rw [show (0 : Fl p).untilt = 0 from Perfection.teichmuller_zero]; simp
    have hω0 : ω ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hω; exact zero_ne_one hω
    have : ‖(ω : ℂ_[p])‖ = 0 := by rw [← hxu, hu0, norm_zero]
    rw [PadicComplex.norm_extends, norm_eq_zero] at this
    exact hω0 this
  refine ⟨x, mul_right_cancel₀ hx0 ?_, hxu⟩
  rw [← pow_succ, Nat.sub_add_cancel hq.le, hS x hx, one_mul]

theorem ringOfIntegers_dvd_of_norm_le {E : PField p} {x y : PadicHodge.OE E} (hy : (y : PadicAlgCl p) ≠ 0)
    (h : ‖(x : PadicAlgCl p)‖ ≤ ‖(y : PadicAlgCl p)‖) : y ∣ x := by
  refine ⟨⟨(x : PadicAlgCl p) / y, div_mem x.2.1 y.2.1, ?_⟩, Subtype.ext (mul_div_cancel₀ _ hy).symm⟩
  rw [norm_div, div_le_one (norm_pos_iff.2 hy)]
  exact h

theorem exists_cofactor {N : ℕ} (G : Matrix (Fin N) (Fin N) (Fl p)) (d : Fl p) (h : G.det ∣ d) :
    ∃ H : Matrix (Fin N) (Fin N) (Fl p), G * H = d • (1 : Matrix (Fin N) (Fin N) (Fl p)) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c • G.adjugate, by rw [Matrix.mul_smul, mul_adjugate, smul_smul, mul_comm]⟩

theorem cm_inv {T : Type} [CommRing T] {n : ℕ} (a : Fin (n + 1) → T) (u : T) (hu : a (Fin.last n) * u = 1) :
    ∃ C' : Matrix (Fin (n + 1)) (Fin (n + 1)) T, cm a * C' = 1 := by
  classical
  let C' : Matrix (Fin (n + 1)) (Fin (n + 1)) T := Matrix.of fun i k =>
    if i.val < n then (if k.val = i.val + 1 then 1 else 0)
    else Fin.cases u (fun j : Fin n => -(u * a j.castSucc)) k
  refine ⟨C', mul_eq_one_comm.1 ?_⟩
  ext i l
  rw [Matrix.mul_apply]
  by_cases hi : i.val < n
  · rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (n + 1))]
    · have hC : C' i ⟨i.val + 1, by omega⟩ = 1 := by simp [C', hi]
      rw [hC, one_mul, Matrix.one_apply]
      simp only [of_apply, Fin.ext_iff, Nat.succ_ne_zero, if_false, add_left_inj]
    · intro b _ hb
      have : b.val ≠ i.val + 1 := fun e => hb (Fin.ext e)
      simp [C', hi, this]
    · simp
  · have hi' : i = Fin.last n := Fin.ext (by simp; omega)
    subst hi'
    rw [Fin.sum_univ_succ]
    simp only [C', of_apply, Fin.val_last, lt_irrefl, if_false, Fin.cases_zero, Fin.cases_succ, cm,
      Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, add_left_inj]
    induction l using Fin.lastCases with
    | last =>
      rw [Finset.sum_eq_zero, add_zero, mul_comm, hu, Matrix.one_apply_eq]
      intro b _
      simp [b.isLt.ne]
    | cast l =>
      rw [Finset.sum_eq_single l]
      · simp [Fin.ext_iff, l.isLt.ne']
      · intro b _ hb
        have : b.val ≠ l.val := fun e => hb (Fin.ext e)
        simp [this]
      · simp

theorem map_smul_hom {T S : Type} [CommRing T] [CommRing S] {N : ℕ} (f : T →+* S) (c : T)
    (M : Matrix (Fin N) (Fin N) T) : (c • M).map f = f c • M.map f := by
  ext i j; simp

set_option maxHeartbeats 800000 in
theorem periods (E : PField p) (hfd : FiniteDimensional ℚ_[p] E) (hK : ∀ z : PadicAlgCl p, z ^ (p ^ 2 - 1) = 1 → z ∈ E)
    (hres : ∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1) (n m : ℕ) (a : Fin (n + 1) → PadicHodge.OE E)
    (ha : ∀ i : Fin (n + 1), i.val < n → ‖(a i : PadicAlgCl p)‖ < 1)
    (hlast : ‖(a (Fin.last n) : PadicAlgCl p)‖ = 1) (e₀ e₁ : AinfWithCoefficients p (PadicHodge.OE E)) (idem : e₀ * e₀ = e₀)
    (sum : e₀ + e₁ = 1) (phi : (mφ p (PadicHodge.OE E)).R e₀ = e₁)
    (s0 : ∀ (z : PadicHodge.OE E) (ζ : Fl p), (z : PadicAlgCl p) ^ (p ^ 2 - 1) = 1 → ζ ^ (p ^ 2 - 1) = 1 →
      ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = ((z : PadicAlgCl p) : ℂ_[p]) →
      aR p (PadicHodge.OE E) z * e₀ = iR p (PadicHodge.OE E) (tm ζ) * e₀)
    (l₀ l₁ : Fin (n + 1) → ℕ) (h₀ : ∀ i, l₀ i ≤ m) (h₁ : ∀ i, l₁ i ≤ m)
    (D : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) (AinfWithCoefficients p (PadicHodge.OE E)))
    (hD : ∀ k k', D k k' = e₀ • diagonal (fun i => iR p (PadicHodge.OE E) (xi p) ^ k i) +
      e₁ • diagonal (fun i => iR p (PadicHodge.OE E) (xi p) ^ k' i)) :
    ∃ Z Y : Matrix (Fin (n + 1)) (Fin (n + 1)) (AinfWithCoefficients p (PadicHodge.OE E)),
      Z.map (mφ p (PadicHodge.OE E)).R =
        Z * ((e₀ • cm (fun i => aR p (PadicHodge.OE E) (a i)) + e₁ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _)) * D l₀ l₁) ∧
      Z * Y = iR p (PadicHodge.OE E) (mu1 p) ^ m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (AinfWithCoefficients p (PadicHodge.OE E))) := by
  classical
  have i11 : e₁ * e₁ = e₁ := by linear_combination idem + (e₁ - e₀) * sum
  have i01 : e₀ * e₁ = 0 := by linear_combination e₀ * sum - idem
  have i10 : e₁ * e₀ = 0 := by rw [mul_comm]; exact i01
  have phi1 : (mφ p (PadicHodge.OE E)).R e₁ = e₀ := by
    have := congrArg (mφ p (PadicHodge.OE E)).R sum
    rw [map_add, phi, map_one] at this
    linear_combination this - sum
  obtain ⟨ω, hω, hω'⟩ := root_near _ hlast (hres _ (a (Fin.last n)).2.1 hlast.le)
  have hωn : ‖ω‖ = 1 := by
    have hne : p ^ 2 - 1 ≠ 0 := by
      have := Nat.one_lt_pow (two_ne_zero) (Fact.out : p.Prime).one_lt; omega
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hne).1 (by rw [← norm_pow, hω, norm_one])
  let ωO : PadicHodge.OE E := ⟨ω, hK ω hω, hωn.le⟩
  obtain ⟨ζ, hζ1, hζC⟩ := root_lift ω hω
  have ζ0 : ζ ≠ 0 := by
    rintro rfl
    have hne : p ^ 2 - 1 ≠ 0 := by
      have := Nat.one_lt_pow (two_ne_zero) (Fact.out : p.Prime).one_lt; omega
    rw [zero_pow hne] at hζ1
    exact zero_ne_one hζ1
  let w : Fin (n + 1) → PadicHodge.OE E := fun i => if i.val < n then a i else a i - ωO
  have hw : ∀ i, ‖(w i : PadicAlgCl p)‖ < 1 := fun i => by
    simp only [w]; split_ifs with h
    · exact ha i h
    · rw [show i = Fin.last n from Fin.ext (by simp; omega)]
      exact hω'
  let cand : Option (Fin (n + 1)) → PadicHodge.OE E := fun o => o.elim (p : PadicHodge.OE E) w
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖(cand o : PadicAlgCl p)‖) Finset.univ_nonempty
  set ϖ := cand o with hϖ
  have hpn : ‖((p : PadicHodge.OE E) : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p)‖ := by simp
  have hppos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have ϖ0 : (ϖ : PadicAlgCl p) ≠ 0 := fun h => by
    have := ho none (Finset.mem_univ _)
    rw [h, norm_zero] at this
    exact absurd (hpn ▸ this : ‖(p : PadicAlgCl p)‖ ≤ 0) (not_le.2 hppos)
  have ϖlt : ‖(ϖ : PadicAlgCl p)‖ < 1 := by
    rw [hϖ]
    cases o with
    | none => exact hpn ▸ p_norm
    | some i => exact hw i
  have dp : ϖ ∣ (p : PadicHodge.OE E) := ringOfIntegers_dvd_of_norm_le ϖ0 (ho none (Finset.mem_univ _))
  have dw : ∀ i, ϖ ∣ w i := fun i => ringOfIntegers_dvd_of_norm_le ϖ0 (ho (some i) (Finset.mem_univ _))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hppos ϖlt
  have dk : (p : PadicHodge.OE E) ∣ ϖ ^ k := ringOfIntegers_dvd_of_norm_le (by simpa using (norm_pos_iff.1 hppos)) (by simpa using hk.le)
  let g : AinfWithCoefficients p (PadicHodge.OE E) →+* AinfWithCoefficients p (PadicHodge.OE E) ⧸ Ideal.span {aR p (PadicHodge.OE E) ϖ} := Ideal.Quotient.mk _
  have g0 : ∀ r, g r = 0 ↔ aR p (PadicHodge.OE E) ϖ ∣ r := fun r => by
    simp only [g, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have gp : g (iR p (PadicHodge.OE E) (p : Ainf p)) = 0 := by
    rw [g0, map_natCast, ← map_natCast (aR p (PadicHodge.OE E))]; exact map_dvd _ dp
  have gc : ∀ b : Ainf p, g (iR p (PadicHodge.OE E) b) = g (iR p (PadicHodge.OE E) (tm (c0 b))) := fun b => by
    obtain ⟨b', hb⟩ := split_p b
    conv_lhs => rw [hb]
    rw [map_add, map_add, map_mul, map_mul, gp, zero_mul, add_zero]
  let τ : Fl p →+* AinfWithCoefficients p (PadicHodge.OE E) ⧸ Ideal.span {aR p (PadicHodge.OE E) ϖ} :=
    { toFun := fun x => g (iR p (PadicHodge.OE E) (tm x))
      map_one' := by rw [tiltTeichmuller_one, map_one, map_one]
      map_mul' := fun x y => by rw [tiltTeichmuller_mul, map_mul, map_mul]
      map_zero' := by
        show g (iR p (PadicHodge.OE E) (tm 0)) = 0
        rw [← c0_p (p := p), ← gc, gp]
      map_add' := fun x y => by
        show g (iR p (PadicHodge.OE E) (tm (x + y))) = g (iR p (PadicHodge.OE E) (tm x)) + g (iR p (PadicHodge.OE E) (tm y))
        rw [← map_add, ← map_add, gc (tm x + tm y), map_add c0, coeffZero_teichmuller, coeffZero_teichmuller] }
  have gξ : g (iR p (PadicHodge.OE E) (xi p)) = τ (-pb p) := by
    rw [gc, c0_xi]; rfl
  have ga : g e₀ • (cm (fun i => aR p (PadicHodge.OE E) (a i))).map g =
      g e₀ • (cm (fun j : Fin (n + 1) => if j.val = n then ζ else 0)).map τ := by
    ext i j
    have hz : g (aR p (PadicHodge.OE E) (w j)) = 0 := (g0 _).2 (map_dvd _ (dw j))
    simp only [Matrix.smul_apply, Matrix.map_apply, of_apply, smul_eq_mul]
    split_ifs with h1 h2 h3
    · simp only [w, if_neg (show ¬ j.val < n by omega), map_sub] at hz
      rw [sub_eq_zero.1 hz, ← map_mul, mul_comm e₀, s0 ωO ζ hω hζ1 hζC, map_mul, mul_comm]
      rfl
    · simp only [w, if_pos (show j.val < n by omega)] at hz
      rw [hz, map_zero]
    · simp
    · simp
  obtain ⟨G₀, G₁, d0, d1, eq0, eq1⟩ := exists_solution_mod_uniformizer n l₀ l₁ (-pb p) ζ (neg_ne_zero.2 pFlat_ne_zero₇) ζ0
  obtain ⟨N, hN⟩ := exists_dvd_pFlat_pow_of_ne_zero (mul_ne_zero d0 d1)
  obtain ⟨H₀, hH0⟩ := exists_cofactor G₀ (pb p ^ N) ((dvd_mul_right _ _).trans hN)
  obtain ⟨H₁, hH1⟩ := exists_cofactor G₁ (pb p ^ N) ((dvd_mul_left _ _).trans hN)
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) (Fl p) → Matrix (Fin (n + 1)) (Fin (n + 1)) (AinfWithCoefficients p (PadicHodge.OE E)) :=
    fun G => G.map fun x => iR p (PadicHodge.OE E) (tm x)
  let Z₀ := e₀ • L G₀ + e₁ • L G₁
  let Y₀ := e₀ • L H₀ + e₁ • L H₁
  have gL : ∀ G, (L G).map g = G.map τ := fun G => rfl
  have gm : ∀ x y : AinfWithCoefficients p (PadicHodge.OE E), g x * g y = g (x * y) := fun x y => (map_mul g x y).symm
  have φL : ∀ G, (L G).map (mφ p (PadicHodge.OE E)).R = L (G.map (· ^ p)) := fun G => by
    ext i j
    simp only [L, Matrix.map_apply]
    rw [← frobenius_teichmuller_ainf]
    exact Mor.morphism_map_ainf _ _
  have gd : ∀ l : Fin (n + 1) → ℕ, (diagonal fun i => iR p (PadicHodge.OE E) (xi p) ^ l i).map g =
      (diagonal fun i => (-pb p) ^ l i).map τ := fun l => by
    rw [diagonal_map (map_zero g), diagonal_map (map_zero τ)]
    congr 1; funext i
    simp [map_pow, gξ]
  have hm0 : (Z₀.map (mφ p (PadicHodge.OE E)).R).map g =
      (Z₀ * ((e₀ • cm (fun i => aR p (PadicHodge.OE E) (a i)) + e₁ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _)) * D l₀ l₁)).map g := by
    have ga' : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (AinfWithCoefficients p (PadicHodge.OE E) ⧸ Ideal.span {aR p (PadicHodge.OE E) ϖ}),
        g e₀ • (A * ((cm (fun i => aR p (PadicHodge.OE E) (a i))).map g * B)) =
          g e₀ • (A * ((cm (fun j : Fin (n + 1) => if j.val = n then ζ else 0)).map τ * B)) := fun A B => by
      rw [← Matrix.mul_smul, ← Matrix.smul_mul, ga, Matrix.smul_mul, Matrix.mul_smul]
    rw [hD]
    simp only [Z₀, Matrix.map_add _ (map_add (mφ p (PadicHodge.OE E)).R), Matrix.map_add _ (map_add g), map_smul_hom,
      Matrix.map_mul, φL, gL, phi, phi1, ga', gd, Matrix.map_one g (map_zero g) (map_one g), Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, gm, idem, i11, i01, i10,
      mul_one, Matrix.mul_one, Matrix.one_mul, map_zero, zero_smul, add_zero, zero_add, eq0, eq1, Matrix.mul_assoc]
    abel
  have hy0 : (Z₀ * Y₀).map g =
      (iR p (PadicHodge.OE E) (tm (pb p)) ^ N • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (AinfWithCoefficients p (PadicHodge.OE E)))).map g := by
    have e : τ (pb p) ^ N = g (iR p (PadicHodge.OE E) (tm (pb p)) ^ N) := by rw [map_pow]; rfl
    simp only [Z₀, Y₀, Matrix.map_add _ (map_add g), map_smul_hom, Matrix.map_mul, gL, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, gm, idem, i11, i01, i10,
      map_zero, zero_smul, add_zero, zero_add]
    rw [← Matrix.map_mul, ← Matrix.map_mul, hH0, hH1, map_smul_hom, Matrix.map_one τ (map_zero τ) (map_one τ), Matrix.map_one g (map_zero g) (map_one g),
      smul_smul, smul_smul, ← add_smul, ← add_mul, ← map_add, sum, map_one, one_mul, map_pow, e]
  obtain ⟨u, hu⟩ : ∃ u : PadicHodge.OE E, a (Fin.last n) * u = 1 :=
    (ringOfIntegers_dvd_of_norm_le (x := 1) (y := a (Fin.last n)) (by intro h; simp [h] at hlast) (by simp [hlast])).imp fun u h => h.symm
  obtain ⟨C', hC'⟩ := cm_inv (fun i => aR p (PadicHodge.OE E) (a i)) (aR p (PadicHodge.OE E) u) (by rw [← map_mul, hu, map_one])
  have hDD : D l₀ l₁ * D (fun i => m - l₀ i) (fun i => m - l₁ i) =
      iR p (PadicHodge.OE E) (xi p) ^ m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (AinfWithCoefficients p (PadicHodge.OE E))) := by
    simp only [hD, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add,
      idem, i11, i01, i10, zero_smul, add_zero, zero_add, diagonal_mul_diagonal, ← pow_add,
      Nat.add_sub_cancel' (h₀ _), Nat.add_sub_cancel' (h₁ _)]
    rw [← add_smul, sum, one_smul, smul_one_eq_diagonal]
  have hAB : (e₀ • cm (fun i => aR p (PadicHodge.OE E) (a i)) + e₁ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _)) * D l₀ l₁ *
      (D (fun i => m - l₀ i) (fun i => m - l₁ i) * (e₀ • C' + e₁ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _))) =
      iR p (PadicHodge.OE E) (xi p) ^ m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (AinfWithCoefficients p (PadicHodge.OE E))) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D l₀ l₁), hDD, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add,
      idem, i11, i01, i10, hC', zero_smul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul, ← add_smul, sum, one_smul]
  obtain ⟨Z, Y, z1, z2, -⟩ := (zlift : T.FrobeniusMatrixLifting p) (PadicHodge.OE E) (integers_isCoefficientRing E) (n + 1) m N ϖ _ _ Z₀ Y₀ dp ⟨k, dk⟩ hAB
    (fun i j => (g0 _).1 (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; exact congrFun (congrFun hm0 i) j))
    (fun i j => (g0 _).1 (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; exact congrFun (congrFun hy0 i) j))
  exact ⟨Z, Y, z1, z2⟩

end ArtinAllFieldsProofs.FrobeniusPeriodSolution
