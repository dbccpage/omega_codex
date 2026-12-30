import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory EulerProductAnalysis AutomorphicComparison Lc
namespace Lt
variable {K : TotallyRealSubfield} {n : ℕ}
theorem tr_le {M : Multiset ℂ} {B : ℝ} (h : ∀ α ∈ M, ‖α‖ ≤ B) (k : ℕ) : ‖DirichletSeriesPositivity.trPow M k‖ ≤ M.card * B ^ k := by
  induction M using Multiset.induction_on with
  | empty => simp [DirichletSeriesPositivity.trPow]
  | cons a M ih =>
    have := ih fun α hα => h α (Multiset.mem_cons_of_mem hα)
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self _ _)) k
    simp only [DirichletSeriesPositivity.trPow, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at *
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]; push_cast; linarith
theorem symAt {S : Finset (SymmetricPowerDeduction.Pl K)} {α : TotallyRealFieldFinitePlace K → Fin n → ℂ}
    (hb : ∀ v, Sum.inl v ∉ S → ∀ a, ‖α v a‖ ≤ (qv v : ℝ) ^ (1 / 2 : ℝ)) {s : ℂ} (hs : 2 < s.re) :
    Summable (term (fun v => symSquareTraceCoeff (ms (α v))) S s) ∧ SymAt S α s (EulerProductFunction (fun v => symSquareTraceCoeff (ms (α v))) S s) := by
  have q2 : ∀ v : TotallyRealFieldFinitePlace K, (2 : ℝ) ≤ qv v := fun v => by exact_mod_cast two_le_qv₂ v
  have b : ∀ v, Sum.inl v ∉ S → ∀ x ∈ projectionDatum (α v), ‖x‖ ≤ qv v := fun v hv x hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx
    rw [norm_mul]
    refine (mul_le_mul (hb v hv _) (hb v hv _) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by linarith [q2 v])]; norm_num
  have sm := (eul_diff (c := fun v => symSquareTraceCoeff (ms (α v))) (S := S) (b := 1) (s := s)
    (n := (Finset.univ.sigma fun i : Fin n => Finset.Ici i).card) (fun v hv k => by
      rw [← trPow_prs_eq_csym, mul_one, Real.rpow_natCast]
      simpa [projectionDatum] using tr_le (b v hv) k) (by linarith)).1
  refine ⟨sm, ?_⟩
  have key : ∀ v : Out S, ∃ g, HasSum (fun k : ℕ => term (fun v => symSquareTraceCoeff (ms (α v))) S s (v, k)) g ∧
      Complex.exp g = (SymplecticTransfer.iSym (α v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := fun v => by
    obtain ⟨g, h1, h2⟩ := log_exists_hasSum_tracePow_exp_eq_inv_prod (projectionDatum (α v.1)) ((qv v.1 : ℂ) ^ (-s)) fun x hx => norm_lt ((b _ v.2 x hx).trans_lt (by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (x := qv v.1) (y := 1) (z := s.re) (by linarith [q2 v.1]) (by linarith)))
    refine ⟨g, ?_, h2.trans (by rw [prod_one_sub_prs_eq_iSym]; simp [SymplecticTransfer.qv, qv])⟩
    convert h1 using 2 with k
    simp only [term, trPow_prs_eq_csym]
    rw [← Complex.cpow_nat_mul]; push_cast; congr 3; ring
  choose g h1 h2 using key
  have := (sm.hasSum.prod_fiberwise h1).cexp
  unfold SymAt EulerProductFunction
  convert this using 1
  ext v; exact (h2 v).symm
theorem ex_u {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin n)} (h : Cen π.1 0) {ω} (c : π.IsCC ω) (w) :
    ∃ u : ℝ, ∀ y : ℝˣ, (ω.re w y : ℂ) ^ 2 = ((|(y : ℝ)| : ℝ) : ℂ) ^ (u * Complex.I) := by
  obtain ⟨e, t, x, H⟩ := real_char _ (ω.re_cont w)
  obtain ⟨⟨r, hr⟩, -⟩ := (heckeAbs F).2 ω
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((c φ p _ g).symm.trans (h φ p 1 g))
  have r0 : r = 0 := by
    have := hr (aI 1)
    rw [a, ideleNorm_archimedeanScalar, ← Real.exp_mul] at this
    simpa [dK_pos.ne'] using this.symm
  have x0 : x = 0 := by
    have b : ‖(ω.re w (Units.mk0 2 two_ne_zero) : ℂ)‖ = 1 := (hr _).trans (by rw [r0, Real.rpow_zero])
    rw [H, chR, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by simp)] at b
    have b : (2 : ℝ) ^ x = 2 ^ (0 : ℝ) := by simpa using b
    exact (Real.rpow_right_inj two_pos (by norm_num)).1 b
  refine ⟨2 * t, fun y => ?_⟩
  have : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne y.ne_zero with h | h <;> simp [h]
  rw [H, chR, mul_pow, ← pow_mul, mul_comm, pow_mul', this, one_pow, mul_one, ← Complex.cpow_mul_nat, x0]
  congr 1; push_cast; ring
theorem csym_map_mul_const (M : Multiset ℂ) (c : ℂ) (k) : symSquareTraceCoeff (M.map (· * c)) k = symSquareTraceCoeff M k * c ^ (2 * k) := by
  simp only [symSquareTraceCoeff, DirichletSeriesPositivity.trPow, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right]
  ring
end Lt
open Lt
theorem sym2 (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (E : Exp) (T : SymmetricSquareHolomorphy) (N : SymExtSquareNonvanishing) : Sym2 := by
  intro K π hr
  obtain ⟨s0, s00, hs0⟩ := π.2.2
  have Eπ := fun v => (E K π (.inl v)).1
  have tS : ∀ v, trSym π v = symSquareTraceCoeff (sat (rec' (pt K v) _ (π.1.2.loc v))) := fun _ => rfl
  simp only [funext tS]
  replace Eπ : ∀ v, Loc.Small (rec' (pt K v) _ (π.1.2.loc v)) := Eπ
  clear tS
  obtain ⟨⟨r, π⟩, hn, u⟩ := π
  dsimp only at *
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Cen (π.twAbs (t * Complex.I)).1 0 := ⟨-s0.im / (r * dK K.K), by
    convert π.cen_twAbs _ hs0
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (dK K.K : ℂ) ≠ 0 := by exact_mod_cast dK_pos.ne'
    conv_rhs => rw [← Complex.re_add_im s0]
    simp [s00]; field_simp; ring⟩
  obtain ⟨ω, hω⟩ := (π.twAbs (t * Complex.I)).exists_cc
  choose μ hμ using fun w : TotallyRealFieldInfinitePlace K => ex_u ht hω (rp w)
  have U := ((F _ _ π).unr.and (F _ _ (π.twAbs (t * Complex.I))).unr)
  filter_upwards [T K r _ ω μ hr ht hω hμ, eventually_ge_atTop ((Set.Finite.toFinset U).image Sum.inl)] with S hS h0
  have l := B _ _ π
  have l' := B _ _ (π.twAbs (t * Complex.I))
  have key : ∀ v, ∃ α α' : Fin r → ℂ, Sum.inl v ∉ S → HeckeM (π.loc v) α ∧
      HeckeM ((π.twAbs (t * Complex.I)).loc v) α' ∧ sat (rec' (pt K v) _ (π.loc v)) = ms α ∧
      ms α' = (ms α).map (· * (qv v : ℂ) ^ (-(t * Complex.I))) ∧ (∀ a, ‖α a‖ ≤ (qv v : ℝ) ^ (1 / 2 : ℝ)) ∧
      ∀ a, ‖α' a‖ ≤ (qv v : ℝ) ^ (1 / 2 : ℝ) := fun v => by
    by_cases hv : Sum.inl v ∈ S
    · exact ⟨0, 0, fun h => absurd hv h⟩
    obtain ⟨a, b⟩ := not_not.1 fun c => hv (h0 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset U).2 c)))
    obtain ⟨z, z1, z2, z3⟩ := hecke_ex W P (x := pt K v) (l v).1.1 (a _ (l v).1)
    obtain ⟨z', y1, -, y3⟩ := hecke_ex W P (x := pt K v) (l' v).1.1 (b _ (l' v).1)
    have q2 : (2 : ℝ) ≤ qv v := by exact_mod_cast two_le_qv₂ v
    have q0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (qv v : ℝ) ≠ 0)
    have qe : (SymplecticTransfer.qv (pt K v).v : ℂ) = qv v := by simp [SymplecticTransfer.qv, qv, pt, ptV]
    have e : (ms fun a => (SymplecticTransfer.qv (pt K v).v : ℂ) ^ (-z' a)) = (ms fun a => (SymplecticTransfer.qv (pt K v).v : ℂ) ^ (-z a)).map
        (· * (qv v : ℂ) ^ (-(t * Complex.I))) := by
      rw [← y3, ← rec_iso (x := pt K v) P ((l v).2.2.2.2.1 _).1 ((l' v).2.2.1 _ ((l v).2.2.2.2.1 _)),
        rec_tw W P (l v).1.1, z2, twistParameter_sum_unramified, sat_sum, Multiset.map_map]
      refine Multiset.map_congr rfl fun a _ => ?_
      have : ((pt K v).q : ℂ) = qv v := by rw [← qe]; exact_mod_cast (q_eq _).symm
      simp only [Function.comp, qe, this, neg_add, Complex.cpow_add _ _ q0]
    have nq : ∀ w : ℂ, ‖(qv v : ℂ) ^ w‖ = (qv v : ℝ) ^ w.re := fun w =>
      Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (by linarith : (0 : ℝ) < qv v)) w
    have n1 : ∀ a, ‖(SymplecticTransfer.qv (pt K v).v : ℂ) ^ (-z a)‖ ≤ (qv v : ℝ) ^ (1 / 2 : ℝ) := fun a => by
      have := Eπ v (un _ (z a)) (by rw [z2, sum_sing]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ a))
      rw [qe, nq]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      simp only [un, tw1, zero_add] at this
      simpa using (neg_le_abs _).trans this.le
    refine ⟨_, _, fun _ => ⟨z1, y1, z3, e, n1, fun a => ?_⟩⟩
    obtain ⟨w, c, d⟩ := Multiset.mem_map.1 (e.le |> Multiset.mem_of_le <| Multiset.mem_map_of_mem _ (Finset.mem_univ a))
    obtain ⟨c', -, rfl⟩ := Multiset.mem_map.1 c
    rw [← d, norm_mul, nq]; simpa using n1 c'
  choose α α' k using key
  obtain ⟨M, f, x, mf, df, hf⟩ := hS α' fun v hv => (k v hv).2.1
  let c : ℂ := 2 * (t * Complex.I)
  let G : ℂ → ℂ := fun s => ∏ w, (Complex.Gammaℝ (r * s - r + 1 + μ w * Complex.I))⁻¹ ^ M w
  have dG : Differentiable ℂ G := .fun_finsetProd fun w _ =>
    (Complex.differentiable_Gammaℝ_inv.comp (by fun_prop)).fun_pow _
  have G0 : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) r])))
  have cr : ∀ s : ℂ, (s - c).re = s.re := by simp [c]
  have me : MeromorphicOn (fun s => f (s - c) / G (s - c)) Set.univ := fun s _ =>
    (((mf _ trivial).div (dG.analyticAt _).meromorphicAt).comp_analyticAt (g := fun s => s - c) (by fun_prop))
  have e : ∀ s : ℂ, max x 2 < s.re → f (s - c) / G (s - c) = EulerProductFunction (fun v => symSquareTraceCoeff (ms (α v))) S s := fun s hs => by
    have h2 := (le_max_right _ _).trans_lt hs
    obtain ⟨a, a1, a2⟩ := hf (s - c) (by rw [cr]; exact (le_max_left _ _).trans_lt hs)
    rw [a2, mul_div_cancel_right₀ _ (G0 _ (by rw [cr]; linarith)),
      a1.unique (symAt (fun v hv => (k v hv).2.2.2.2.2) (by rwa [cr])).2, EulerProductFunction, EulerProductFunction]
    congr 1
    refine tsum_congr fun y => ?_
    have q0 : (qv y.1.1 : ℂ) ≠ 0 := by have := two_le_qv₂ y.1.1; exact_mod_cast (by omega)
    rw [term, term, (k _ y.1.2).2.2.2.1, csym_map_mul_const, mul_assoc, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ q0]
    congr 3; simp only [c]; push_cast; ring
  have sy := fun (s : ℂ) (hs : max x 2 < s.re) => symAt (fun v hv => (k v hv).2.2.2.2.1) ((le_max_right _ _).trans_lt hs)
  refine ⟨_, max x 2, me, fun s hs => ?_, fun s hs => ?_,
    N K r π S α _ _ hn u (fun v hv => (k v hv).1) me fun s hs => (e s hs).symm ▸ (sy s hs).2⟩
  · have hs' : 1 < (s - c).re := by rwa [cr]
    refine (((df.differentiableAt ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds ?_)).div (dG _)
      (G0 _ hs')).comp s (f := fun s => s - c) (by fun_prop)).differentiableWithinAt
    rintro (h | h) <;> rw [h] at hs' <;> norm_num at hs'
  · rw [e s hs]
    have : term (fun v => symSquareTraceCoeff (ms (α v))) S s = term (fun v => symSquareTraceCoeff (sat (rec' (pt K v) _ (π.loc v)))) S s :=
      funext fun y => by rw [term, term, (k _ y.1.2).2.2.1]
    exact ⟨_, this ▸ (sy s hs).1.hasSum, rfl⟩
end AutomorphicRepresentationsGL
