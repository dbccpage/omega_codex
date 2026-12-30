import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ReadingsOnGrid

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc Indep finsetBoxSum variableMap₂ FunOf pair FixX IndepF)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
open JetTheory.FiniteVariables MvPolynomial
variable {σ : Type} [Fintype σ] {d : σ → ℕ}
omit [Fintype σ] in
theorem dp_f : dp (k := k) (V := V) false d = fun y => d y.1 - ∑ u, (y.2 u : ℕ) := funext fun _ => if_neg (by simp)
def e₀ (V σ : Type) (h : 0 < k) : σ ↪ TaylorIndex₂ k V σ := ⟨fun p => (p, fun _ => ⟨0, by omega⟩), Prod.mk_left_injective _⟩
omit [Fintype σ] in
theorem mem_e₀ (h : 0 < k) {y : TaylorIndex₂ k V σ} : y ∈ Set.range (e₀ V σ h) ↔ ∑ u, (y.2 u : ℕ) = 0 := ⟨by rintro ⟨p, rfl⟩; simp [e₀], fun z =>
  ⟨y.1, Prod.ext rfl (funext fun u => Fin.ext (Finset.sum_eq_zero_iff.1 z u (Finset.mem_univ _)).symm)⟩⟩
theorem dp_t (h : 0 < k) : dp true d = fun y => if y ∈ Set.range (e₀ V σ h) then 0 else dp false d y := funext fun y => by simp only [dp, mem_e₀]; simp
omit [Fintype σ] in
theorem ext_e₀ (h : 0 < k) {R : Type} [Zero R] (x : σ → R) (y : TaylorIndex₂ k V σ) : Function.extend (e₀ V σ h) x 0 y = if ∑ u, (y.2 u : ℕ) = 0 then x y.1 else 0 := by
  split_ifs with z
  · obtain ⟨p, rfl⟩ := (mem_e₀ h).2 z; exact (e₀ V σ h).injective.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ (mt (mem_e₀ h).1 z)
omit [Fintype σ] in
theorem taylorCoeff_add_extend_sub_eq_zero (h : 0 < k) {R : Type} [CommRing R] (G : NameSampleSpace → σ → PolynomialsIn V) (x : NameSampleSpace → σ → ℤ) (s) (y : TaylorIndex₂ k V σ) (ω) {f : σ → R} (e : ∀ p, f p = x ω p) :
    (taylorCoeffAt₂ G s y ω : R) + Function.extend (e₀ V σ h) f 0 y - taylorCoeffAt₂ (G + fun ω p => C (x ω p)) s y ω = 0 := by
  rw [taylorCoeff_add, taylorCoeff_C, ext_e₀, e]; split_ifs <;> simp
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {G : Nam V σ}
variable (v) in
def Cv1 (δ : TaylorIndex₂ k V σ → ℕ) (G : Nam V σ) : Prop := ∀ ι κ (r : U.IndexedModules (c.pl v).K (fun _ => V) (c.D₁ ^ 2) ι) (r' : U.IndexedModules _ _ _ κ) θ, IsQuasiIsomorphism₂ θ → U.TwI r r' θ (c.sc 3 * c.D₁) →
  (c.pl v).S.op θ ((c.pl v).S.par fun j y => nameJetAtPlace v δ G j (r.w j y)) = (c.pl v).S.par fun j y => nameJetAtPlace v δ G j (r'.w j y)
theorem jetFamily_condition_false_case {C₀} (hC : ∀ {A : Arith} (𝒮 : U.PrimeJetSystems A (2 * k)) (b : Base) (q : ℕ → Nat.Primes) (k : ℕ → Type) [∀ j, Field (k j)]
    (rp : ∀ j, PeriodBoundConeSystems.FieldMatrixRepresentation (Kbar (q j)) (k j)) (L : StableSubobjectLattices (fun j => A.res (q j)) rp b) (h : L.Laws), U.CvSys 𝒮 C₀ (L.sys h)) (l : 2 * C₀ ≤ c.C) (hv : c.WindowInRange v) (hd : HullContext.DepthCondition k d)
    (u : NameConditionAtPlace v G) : Cv1 v (dp false d) G := by
  obtain ⟨K, u⟩ := u
  simp only [← exists_and_left] at u
  obtain ⟨E, u⟩ := Filter.skolem.1 u
  let z p j s := U.zs c.𝒮 (v j).p (c.lg j) (c.a₀ j) (c.sc 4 j) (fun α : mb V (K j) => d p - ∑ u, α.1 u) fun α ω => U.tay (fun y => E j (p, monomialBoxEquiv y) ω) s α
  have cv := fun p ι κ r r' θ (a : IsQuasiIsomorphism₂ θ) b => hC c.𝒮 c.b _ _ _ _ (c.g.r.hZ v) c.lg (c.a₀ ·) (c.sc 4 ·) _ _ K (c.sc 3 * c.D₁) (c.D₁ ^ 2) (d p) _
    (fun j ω y => E j (p, monomialBoxEquiv y) ω) ι κ r r' θ (z p) hv.sc (hd p) (by
    filter_upwards [u, c.tendsto_logScale_atTop₃.eventually_ge_atTop (card V), c.eventually_log_pow_le₂ C₀, c.τ_pos, hv.bd, (c.sc_Q c.C (r := 0) (i := 3) (by omega) (by have := c.E_pos; omega)).lt]
      with j u a g τ q s
    have g : c.lg j ^ C₀ ≤ c.D₁ j := g.1.trans (by exact_mod_cast Nat.pow_le_pow_right τ l)
    refine ⟨a, le_rfl, g.trans (Nat.cast_le.2 (Nat.pow_le_pow_right τ (by omega))), isLowerSet_exponentBox, fun y h u => Nat.lt_succ_iff.1 (mem_exponentBox_iff.1 h u),
      (mul_le_mul_of_nonneg_left g (by positivity)).trans ?_, lt_of_lt_of_le (by simpa [Rc.D₁] using s) q.1.1, (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq ?_,
      unif_emb u.2.2.2.2.1 ((Prod.mk_right_injective p).comp monomialBoxEquiv.injective)⟩
    · have : K j * c.sc (3 + 1) j ≤ c.sc 3 j := (Nat.mul_le_mul_right _ u.2.1).trans (by
        rw [Rc.sc, add_mul, one_mul, pow_add, ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le _ _)
      exact_mod_cast Nat.mul_le_mul_right _ this
    · simp only [Rc.a₀, Rc.D₁, Pi.pow_apply]; push_cast; ring) a b fun _ _ => rfl
  have eq : ∀ ι (r : U.IndexedModules (c.pl v).K (fun _ => V) (c.D₁ ^ 2) ι), (c.pl v).S.par (fun j y => nameJetAtPlace v (dp false d) G j (r.w j y)) =
      finsetBoxSum Finset.univ fun p => (c.pl v).S.par fun j y => z p j (r.w j y) := fun ι r => by
    have := tight_and_limit_finsetBoxSum (c.pl v).S Finset.univ fun p => (cv p ι ι r r _ .one fun η h => .of_forall fun j =>
      ⟨⊤, (mul_le_of_le_one_left (ι.pos j).le (sub_le_self _ h.le)).trans_eq (by rw [finrank_top, Module.finrank_fintype_fun_eq_card]),
        fun _ _ _ _ => (one_mulVec _).trans (congrArg _ (one_mulVec _).symm)⟩).1
    refine (par_nr _ this.1 fun ε p => ?_).symm.trans this.2
    filter_upwards [u, dist_jointHat_le c.𝒮 hv.sc (fun y : TaylorIndex₂ k V σ => d y.1 - ∑ u, (y.2 u : ℕ)) ε p, hv.sc.2.choose_spec] with j ⟨a, _, l, g, u, p⟩ n q y
    obtain ⟨E', h, e⟩ := tay_hat c.𝒮 q.1 (c.a₀ j) (c.sc 4 j) hd a l g u p (r.w j y)
    rw [nameJetAtPlace, dp_f]; exact e ▸ (n _ _ _ _ h).1
  intro ι κ r r' θ a b
  rw [eq, eq, iso_map_finsetBoxSum ((c.pl v).S.op_iso θ a)]
  exact JetTheory.finsetBoxSum_congr₃ fun p _ => (cv p ι κ r r' θ a b).2
theorem new_X {m : ℕ} [NeZero m] (two : 2 ≤ m) {Γ : Type} {Y : NameSampleSpace → Γ} (l : Loc Y) : ∃ X : ℕ → σ → NameSampleSpace → ZMod m, ∀ M, U.JointlyUniform (fun p : Fin M × σ => X p.1 p.2) ∧
    Indep Y fun ω (p : Fin M × σ) => X p.1 p.2 ω := by
  obtain ⟨I, l⟩ := l
  let e (i : ℕ) (p : σ) := I.sup (·.2) + 1 + Nat.pair i (equivFin σ p)
  refine ⟨fun i p => coord m (e i p), fun M => ⟨U.unif_inst (U.unif_coords (β := fun _ => m) (fun _ => two) fun p p' z => ?_),
    JetTheory.indep_of_disjoint (I' := Finset.univ.image fun p : Fin M × σ => nm m (e p.1 p.2)) l (fun _ _ z => funext fun p => by
      simp only [coord, z _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ p)))]) (Finset.disjoint_left.2 fun a h h' => ?_)⟩⟩
  · have := Nat.pair_eq_pair.1 (Nat.add_left_cancel (congrArg Prod.snd z))
    exact Prod.ext (Fin.ext this.1) ((equivFin σ).injective (Fin.ext this.2))
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h'
    have : e p.1 p.2 ≤ _ := Finset.le_sup (f := (·.2)) h
    simp only [e] at this; omega
theorem convergence_true_of_false (h : HullContext c V) (hv : c.WindowInRange v) (hd : HullContext.DepthCondition k d) (f : ∀ G : Nam V σ, NameConditionAtPlace v G → Cv1 v (dp false d) G) (u : NameConditionAtPlace v G) : Cv1 v (dp true d) G := by
  obtain ⟨K, w⟩ := id u
  simp only [← exists_and_left] at w
  obtain ⟨E, w⟩ := Filter.skolem.1 w
  obtain ⟨X, hX⟩ := Filter.skolem.1 (w.mono fun j w => new_X (σ := σ) (m := pw v (2 * k) j) (Nat.one_lt_pow (by have := c.pos; omega) (v j).p.2.one_lt) (w.2.2.1.pair w.2.2.2.2.1.1))
  let G' (i : ℕ) : Nam V σ := G + fun j ω p => (.C (iv (X j i p) ω) : PolynomialsIn V)
  have u' : ∀ i, NameConditionAtPlace v (G' i) := fun i => ⟨K, (w.and hX).mono fun j ⟨⟨a, b, l, g, u, p⟩, x⟩ => ⟨a, b, JetTheory.Vars.loc₂ l (x (i + 1)).1.1 fun G x => G + fun p => (.C ((x (.last i, p)).val : ℤ) : PolynomialsIn V),
    fun ω p u => (degreeOf_add_le _ _ _).trans (max_le (g _ _ _) ((degreeOf_C _ _).trans_le (Nat.zero_le _))), fun y ω => E j y ω + if 0 = mon y.2 then X j i y.1 ω else 0,
    U.unif_inst (JetTheory.ShiftOrder.shift (U.unif_inst u) ((x (i + 1)).2.mono (fun _ _ z => congrArg Prod.snd z) (funOf_refl _)) fun x y => if 0 = mon y.2 then x (.last i, y.1) else 0).1,
    (JetTheory.Vars.prob_mono₄ fun ω => .imp fun y => mt fun z => by
      simp only [G', Pi.add_apply, MvPolynomial.coeff_add, coeff_C, Int.cast_add, z]; split_ifs <;> simp [iv]).trans p⟩⟩
  have m := fun ι (s : IntegerPointFamily V ι) => inner_eq_and_norm_sq_boxSum_shift_le hv (D := dp false d) (X := fun i j => X j i) (e₀ V σ c.pos) (u.hq hv s) (fun i => (u' i).hq hv s)
    (fun M => U.ae_all (hX.mono fun j x r => ⟨(x M).1, (x M).2.mono (fun _ _ z => by simp only [taylorCoeffAt₂, (Prod.mk.inj z).1]) (funOf_refl _)⟩))
    (fun i α => (U.Sml.const c.tendsto_logScale_atTop₃ fun _ _ => ()).mono (.of_forall fun a ω ω' _ => (taylorCoeff_add_extend_sub_eq_zero _ _ _ _ _ _ fun _ => by simp [iv]).trans (taylorCoeff_add_extend_sub_eq_zero _ _ _ _ _ _ fun _ => by simp [iv]).symm))
    (congrArg (zp v · _) (dp_t c.pos))
  intro ι κ r r' θ q t
  have i := (c.pl v).S.op_iso θ q
  have n : nrm (zp v (dp true d) (Vsn G r.w)) ^ 2 = nrm (zp v (dp true d) (Vsn G r'.w)) ^ 2 := by
    simp only [← coneInner_self, gram_limit_eq_sum_min hv (u.hq hv _) h.s2_eq fun α => ⟨dp_le hd α, dp_le hd α⟩]
  exact eq_of_mean ((i.nrm_eq _).trans ((pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 n)) (m _ r'.w).choose_spec fun a =>
    (congrArg _ (f _ (u' a) ι κ r r' θ q t).symm).trans ((i.cone_inner_map_map _ _).trans ((((m _ r.w).choose_spec (a + 1)).1 a (by omega)).trans n))
end Rc
theorem hull_jets_as_families : AllH fun h => h.CvG := fun k A dg 𝒮 𝒮₁ => by
  obtain ⟨C₀, hC⟩ := U.curveLimit_holds (2 * k)
  filter_upwards [eventually_ge_atTop (2 * C₀)] with C l 𝕂 ℛ 𝒞 _ _ _ _ c _ _ _ e V _ h v σ _ o d G hv hd u
  have f := fun G : Nam V σ => Rc.jetFamily_condition_false_case (G := G) hC (e ▸ l) hv hd
  exact ⟨fun _ _ => Rc.tight_jetPoint_family hv, by cases o; exacts [f G u, Rc.convergence_true_of_false h hv hd f u]⟩

end TranscendenceDegreeOne.E
