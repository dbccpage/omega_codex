import Gln.GaussianModel.AllRanks.AmbientModel.FrameIndependence
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

noncomputable section
namespace Grand.Pencil.Roots
open GaussianFoundations Maass RankTwoForms.Planes Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)

variable {β : Type} (B : Finset β) (r : β → Qbar) (c : Qbar)

def poly : Qbar[X] := ∏ a ∈ B, (X - C (r a))

theorem monic_poly : (poly B r).Monic := monic_prod_X_sub_C ..

@[simp] theorem natDegree_poly : (poly B r).natDegree = #B := natDegree_finsetProd_X_sub_C_eq_card ..

def numer (k : ℕ) : Qbar[X] := X ^ (k % #B) * poly B r ^ (k / #B)

@[simp] theorem natDegree_numer (k) : (numer B r k).natDegree = k := by
  simp [numer, (monic_X_pow _).natDegree_mul ((monic_poly B r).pow _), Nat.mod_add_div']

def digit (k : ℕ) (p : Qbar[X]) : Qbar := (p /ₘ poly B r ^ (k / #B) %ₘ poly B r).coeff (k % #B)

theorem digit_numer (pos : 0 < #B) (k l) : digit B r k (numer B r l) = if k = l then 1 else 0 := by
  have m := monic_poly B r
  obtain h | h := lt_or_ge (l / #B) (k / #B)
  · rw [digit, (divByMonic_eq_zero_iff (m.pow _)).2 (degree_lt_degree (by simpa using (Nat.div_lt_iff_lt_mul pos).1 h))]
    simp [show k ≠ l by grind]
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le h
  rw [digit, numer, e, pow_add, mul_left_comm, mul_divByMonic_cancel_left _ (m.pow _)]
  cases j with
  | zero =>
    rw [pow_zero, mul_one, (modByMonic_eq_self_iff m).2 (degree_lt_degree (by simpa using l.mod_lt pos)), coeff_X_pow]
    simp [Nat.ext_div_mod_iff #B k l, e]
  | succ j => rw [(modByMonic_eq_zero_iff_dvd m).2 ((dvd_pow_self _ j.succ_ne_zero).mul_left _)]; simp [show k ≠ l by grind]

variable {τ : Scale} {R : (τ → Qbar) → Prop} [PolyClosed R] {Q : Width τ} [Q.Linear]

def rebase : Qbar[X] →ₗ[Qbar] Qbar[X] := (basisMonomials Qbar).constr Qbar fun k => C (c ^ (k / #B)) * numer B r k

variable (Q) in
def digits (i : τ) : Matrix (Fin (Q i)) (Fin (Q i)) Qbar := .of fun u v => c⁻¹ ^ (u / #B : ℕ) * digit B r u (X ^ v.1)

variable {B r c}

theorem rebase_pow (k) : rebase B r c (X ^ k) = C (c ^ (k / #B)) * numer B r k := by
  rw [← monomial_one_right_eq_X_pow, ← congrFun (coe_basisMonomials Qbar) k, rebase, Module.Basis.constr_basis]

theorem degree_rebase_le (p) : (rebase B r c p).degree ≤ p.degree := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine (degree_sum_le ..).trans (Finset.sup_le fun k m => le_trans ?_ (le_degree_of_mem_supp k m))
  grw [← smul_eq_C_mul, map_smul, rebase_pow, ← smul_eq_C_mul, degree_smul_le, degree_smul_le, degree_le_natDegree, natDegree_numer]

theorem isOper_rebase (o : ∀ a, Powers R (r a)) (p : Powers R c) : IsOper R fun _ => rebase B r c := .of_monomials (fun _ => (rebase B r c).isLinear) fun n s => by
  have d : Short fun i => n i / #B := s.mono (.of_forall fun _ => Nat.div_le_self ..)
  simp only [rebase_pow, numer]
  exact .mul (.const (p d)) (.mul (.X_pow (s.mono (.of_forall fun _ => Nat.mod_le ..))) (.pow (prod_mem fun _ _ => sub_mem (by simp) (o _).mem) d))

theorem entries_digits (o : ∀ a, Powers R (r a)) (p : Powers R c⁻¹) : Entries R (digits B r c Q) := fun x h => by
  have ne (i) : Nonempty (Fin (Q i)) := ⟨⟨0, Q.pos i⟩⟩
  obtain ⟨u, h⟩ := skolem.1 h
  obtain ⟨v, h⟩ := skolem.1 h
  have l (i) : u i / #B ≤ Q i := (Nat.div_le_self ..).trans (u i).2.le
  obtain ⟨t, -, ratio⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (τ.𝒰.map fun i => (u i / #B : ℕ) / Q i)
    (Ultrafilter.mem_map.2 (univ_mem' fun i => ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 (l i)) (by positivity)⟩))
  have m {n t} (q : Q.Ratio n t) : IsMonic R Q (fun i => poly B r ^ n i) (∑ _ ∈ B, t) := by
    simp only [poly, ← prod_pow]; exact .prod fun _ _ => .pow (o _) q
  have := ((m (n := fun _ => 1) (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Q.tendsto))).rem.comp (m ratio).quo).poly
    (.X_pow (Width.Linear.short.mono (.of_forall fun i => (v i).2.le)))
  exact SumClosed.congr (RingClosed.mul (p (Width.Linear.short.mono (.of_forall l))) (this.coeffs (u · % #B))) (by simpa [digits, digit] using h)

omit [Q.Linear] in
theorem digits_mul (pos : 0 < #B) (n : c ≠ 0) (i) : digits B r c Q i * operMatrix Q Q (fun _ => rebase B r c) i = 1 := by
  ext u v
  let f := lcoeff Qbar (u % #B) ∘ₗ modByMonicHom (poly B r) ∘ₗ (divByMonic_linear ((monic_poly B r).pow (u / #B))).mk'
  have e (p) : digit B r u p = f p := rfl
  have := congrArg f ((rebase B r c (X ^ v.1)).as_sum_range' (Q i) ((natDegree_le_natDegree (degree_rebase_le _)).trans_lt (by simp)))
  simp only [← smul_X_eq_monomial, map_sum, map_smul, sum_range, smul_eq_mul, mul_comm _ (f _)] at this
  simp only [Matrix.mul_apply, digits, operMatrix, Matrix.of_apply, mul_assoc, ← mul_sum, e]
  rw [← this, rebase_pow, ← smul_eq_C_mul, map_smul, ← e, digit_numer B r pos]
  by_cases h : u = v <;> simp [h, Fin.val_inj, n, Matrix.one_apply]

variable {L : Lin} [World L] {W : AllFields τ L} (F : RankTwoForms.Planes.Frame W Q)

theorem adm_rebase : IsOper (Adm (τ := τ)) fun _ => rebase B r c := isOper_rebase (fun _ => .adm _) (.adm _)

theorem preimage_polys (i : Function.Injective (F.oper Unit Unit fun _ => rebase B r c)) (w) :
    (F.oper Unit Unit fun _ => rebase B r c).preimage (F.polys Unit w) = F.polys Unit w := by
  rw [show F.polys Unit w = F.polys Unit (max w 0) by simp [Acts.polys, Acts.jet]]
  conv_lhs => rw [← eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2
    (F.oper_mem_of_le (adm_rebase (B := B) (r := r) (c := c)) (fun _ => degree_rebase_le) (le_max_right w 0) m)) (Lin.Map.rk_image_eq _ _ i).ge]
  ext; simp [i.eq_iff]

theorem ht_preimage_kernel {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (s : Qbar) {Λ : ℕ} (lp : 0 < Λ) {D E ε : ℝ} (D0 : 0 < D) (E1 : 1 ≤ E) (z : 0 ≤ ε)
    (jets : ∀ k l, ∃ y : K, (taylor s (rebase B r c (X ^ k))).coeff l * Λ ^ l = e y ∧ IsIntegral ℤ y ∧ NumberField.house y ≤ D * E ^ k * Λ ^ l) :
    ht ((F.oper Unit Unit fun _ => rebase B r c).preimage (F.kernel Unit 1 s ε)) ≤ Q.scale * (ε * (Real.log Λ * ε + Real.log E)) := by
  let T (i p) := (taylor s (rebase B r c p) %ₘ X ^ Q.len ε i).comp (C (Λ : Qbar) * X + C 0)
  have U := adm_rebase (τ := τ) (B := B) (r := r) (c := c)
  have A := IsOper.affine (τ := τ) (.adm Λ) (.adm 0)
  have J := IsOper.jet (.adm s) (Q.len ε)
  have eq (x) : F.oper Unit Unit T x = F.affine Unit Λ 0 (F.jet Unit s ε (F.oper Unit Unit (fun _ => rebase B r c) x)) := by
    rw [Acts.affine, Acts.jet, F.oper_oper A J fun _ _ => degree_modByMonic_le_left.trans (by simp), F.oper_oper (A.comp J) U fun _ => degree_rebase_le]
  have mor : (F.oper Unit Unit T).Mor 0 fun _ => (0 + Real.log E * Q.scale + Real.log Λ * (ε * Q.scale)) • W.infty := by
    rw [F.oper_eq_act]
    refine F.mor_act (entries_operMatrix fun j l n => ?_)
    choose y eq int le using fun i => jets (j i) (n i)
    refine .congr (.of_house e (y := fun i => if n i < Q.len ε i then y i else 0) fun c h => ?_) (.of_forall fun i => ?_)
    · filter_upwards [l, ((((tendsto_natCast_atTop_atTop.comp τ.tendsto_N).const_div_atTop (Real.log D)).add (Q.ratio_scale.const_mul _)).add
        ((Q.ratio_N (Q.ratio_len z)).const_mul _)).eventually_le_const h] with i l h
      split_ifs with k
      · have := τ.N_pos i
        refine ⟨int i, ?_⟩
        calc _ ≤ D * E ^ Q i * Λ ^ Q.len ε i := (le i).trans (by gcongr; exact Nat.one_le_cast.2 lp)
          _ ≤ _ := Real.le_exp_of_log_le (by
                grw [← h, Real.log_mul, Real.log_mul]
                · exact le_of_eq (by simp; field_simp)
                all_goals positivity)
      · exact ⟨isIntegral_zero, by simp [NumberField.house]; positivity⟩
    · simp only [T, map_zero, add_zero, comp_C_mul_X_coeff, coeff_modByMonic_X_pow, ite_mul, eq, apply_ite e, zero_mul]
  have k : (F.oper Unit Unit fun _ => rebase B r c).preimage (F.kernel Unit 1 s ε) = ⊤ ⊓ (F.oper Unit Unit T).ker := by
    ext; simp [eq, Acts.kernel, F.polys_eq_top (κ := Unit) (v := 1),
      map_eq_zero_iff _ (F.bijective_affine (κ := Unit) (a := Λ) (c := 0) (by simp [lp.ne']) (by simp) (by simp) (by simp)).1]
  have rank : rk ((F.oper Unit Unit T).image ⊤) ≤ ε := le_trans (rk_mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2
    (eq x ▸ F.affine_mem_polys (by simp) (by simp) z (by rw [F.jet_eq (.adm s)]; simp [Acts.polys])))) ((F.rk_polys_eq_min z).trans_le inf_le_left)
  have b := mor.ht_ker_add_image (X := ⊤) Bdl.top
  have n := Degrees.ht_nonneg (X := (F.oper Unit Unit T).image ⊤) (Bdl.relImage (F.bdl_hasMap_oper ((A.comp J).comp U)) Bdl.top)
  have := Q.scale_nonneg
  have := Real.log_nonneg E1
  rw [map_smul, W.degree_infty, smul_eq_mul, Degrees.ht_top, ← k] at b
  grw [rank] at b; linarith

theorem bundle_preimage₂ {Y} (h : Bdl Y) : Bdl ((F.oper Unit Unit fun _ => rebase B r c).preimage Y) := Bdl.relPreimage (F.bdl_hasMap_oper adm_rebase) h

theorem ht_preimage_model (l : Function.Injective (F.oper Unit Unit fun _ => rebase B r c)) {α : Type} (w) (S : Finset α) {s : α → Qbar} (ψ) (inj : Set.InjOn s S) :
    ht ((F.oper Unit Unit fun _ => rebase B r c).preimage (F.model w S s ψ)) ≤
      ∑ t ∈ S, ht ((F.oper Unit Unit fun _ => rebase B r c).preimage (F.kernel Unit 1 (s t) (ψ t))) := by
  classical
  induction S using Finset.induction with
  | empty => simp [F.model_of_nonpos, preimage_polys F l, F.neutral_polys.2]
  | insert t S n ih =>
    have m {S : Finset α} (i : Set.InjOn s S) := F.model_eq_finsetInf (w := w) (S := S) (s := s) (ψ := ψ) (by simp) fun _ a _ b n => by simpa using i.ne a b n
    have i : Set.InjOn s S := inj.mono (by simp)
    rw [m inj, inf_insert, inf_left_comm, ← m i, Lin.Map.preimage_inf, sum_insert n]
    exact (ht_inf_le (bundle_preimage₂ F F.bdl_frame_kernel) (bundle_preimage₂ F F.bdl_monomialModel)).trans (add_le_add le_rfl (ih i))

theorem distAt_image_le {V : L.Div} (p : PosDiv V) {u v : L.Map Unit Unit} {u' v' : (Red V).Map Unit Unit} (r : Reduction.Reduces (red V) u u')
    (s : Reduction.Reduces (red V) v v') (inv : Function.LeftInverse v u) (Z Z') : distAt V (u.image Z) (u.image Z') ≤ distAt V Z Z' := by
  have inv' : Function.LeftInverse v' u' := congrFun ((s.comp r).unique (by simpa only [inv _] using Reduction.Reduces.id))
  have e (Z) : u'.image (red V Z) = red V (u.image Z) := eq_of_le_of_rk_le
    (fun _ m => by obtain ⟨x, k, rfl⟩ := Lin.Map.mem_image.1 m; exact r.mapsTo (fun x m => Lin.Map.mem_image.2 ⟨x, m, rfl⟩) x k)
    (by simp [Lin.Map.rk_image_eq, inv.injective, inv'.injective])
  rw [distAt_eq p, distAt_eq p, ← e, ← e]; apply Lin.Map.dist_image_le

theorem exists_inverse (pos : 0 < #B) (n : c ≠ 0) (int : ∀ a, IsIntegral ℤ (r a)) {N : ℕ} (z : N ≠ 0) (unit : IsIntegral ℤ (N * c) ∧ IsIntegral ℤ (N * c⁻¹)) :
    Function.Injective (F.oper Unit Unit fun _ => rebase B r c) ∧ ∃ u : L.Map Unit Unit, Function.Bijective u ∧
      (∀ Y, u.image Y = (F.oper Unit Unit fun _ => rebase B r c).preimage Y) ∧ ∀ (p : Nat.Primes) (θ : ℝ), 0 < θ → ¬(p : ℕ) ∣ N →
        ∀ Z Z', distAt (θ • W.splitting.div p) (u.image Z) (u.image Z') ≤ distAt (θ • W.splitting.div p) Z Z' := by
  have ab := digits_mul (Q := Q) (r := r) pos n
  have ba (i) := mul_eq_one_comm.1 (ab i)
  have inv {a b} (p : Entries Adm a) (q : Entries Adm b) (e : ∀ i, a i * b i = 1) (x) : F.act a (F.act b x) = x := by
    simpa [e, F.act_one] using (DFunLike.congr_fun (F.act_mul p q) x).symm
  have a : Entries Adm (digits B r c Q) := entries_digits (fun _ => .adm _) (.adm _)
  have b := (adm_rebase (B := B) (r := r) (c := c)).entries (k := Q) (n := Q) Width.Linear.short
  have l : Function.LeftInverse _ _ := inv a b ab
  have k : Function.LeftInverse _ _ := inv b a ba
  rw [F.oper_eq_act]
  refine ⟨l.injective, _, ⟨k.injective, l.surjective⟩, fun Y => ?_, fun p θ θ0 big => ?_⟩
  · ext x; rw [Lin.Map.mem_image, Lin.Map.mem_preimage]
    exact ⟨fun ⟨y, m, e⟩ => by rwa [← e, k], fun m => ⟨_, m, l x⟩⟩
  have v := Reduction.posDiv_prime (primeDivisorsOfAllFields W) p θ0
  have := fact_infty (W := W) v.nonneg le_rfl
  have P {x : Qbar} (i : IsIntegral ℤ (N * x)) : Powers (W.Integral (θ • W.splitting.div p)) x := by
    simpa [z] using (Powers.of_den (W := W) v.nonneg le_rfl (y := (N : ℚ)⁻¹) (by simpa [z])).mul (.of_isIntegral i)
  exact distAt_image_le v (F.reduces_act (entries_digits (fun a => .of_isIntegral (int a)) (P unit.2)))
    (F.reduces_act ((isOper_rebase (fun a => .of_isIntegral (int a)) (P unit.1)).entries Width.Linear.short)) k

end Grand.Pencil.Roots
