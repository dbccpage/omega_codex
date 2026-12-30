import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Series

noncomputable section
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
open Filter Topology Z.K
open MvPowerSeries (coeff rescale X coeff_rescale monomial)
open scoped Nat List
variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

instance : IsDomain (PS p d) := NoZeroDivisors.to_isDomain _

variable (p d) in
def SeriesFractionField : Type := FractionRing (PS p d)
deriving Field

def up : PS p d →+* SeriesFractionField p d := algebraMap _ (FractionRing (PS p d))

theorem up_inj : Function.Injective (up (p := p) (d := d)) := IsFractionRing.injective _ (FractionRing (PS p d))

def cst : ℂ_[p] →+* SeriesFractionField p d := up.comp MvPowerSeries.C

instance : CharZero (SeriesFractionField p d) := (RingHom.charZero_iff cst.injective).1 inferInstance

variable {f : PS p d} {k m : Fin d →₀ ℕ} {x : Fin d → ℂ_[p]} {s : List (Fin d)} {κ : SeriesFractionField p d} {τ : SeriesFractionField p d →+* SeriesFractionField p d}

theorem up_smul (c : ℂ_[p]) : up (c • f) = cst c * up f := by rw [MvPowerSeries.smul_eq_C_mul, map_mul]; rfl

@[simp] theorem mon_ne : up (monomial k 1 : PS p d) ≠ 0 := (map_ne_zero_iff _ up_inj).2 fun e => by simpa using congrArg (coeff k) e

@[simp] theorem X_ne (σ) : up (X σ : PS p d) ≠ 0 := mon_ne

def frac (f : PS p d) (k : Fin d →₀ ℕ) : SeriesFractionField p d := up f / up (monomial k 1)

theorem frac_zero : frac f 0 = up f := by simp [frac]

theorem frac_mul (g : PS p d) : frac f k * frac g m = frac (f * g) (k + m) := by
  simp only [frac, div_mul_div_comm, ← map_mul, MvPowerSeries.monomial_mul_monomial, one_mul]

theorem frac_add (g : PS p d) : frac f k + frac g m = frac (f * monomial m 1 + monomial k 1 * g) (k + m) := by
  simp only [frac, div_add_div _ _ mon_ne mon_ne, ← map_mul, ← map_add, MvPowerSeries.monomial_mul_monomial, one_mul]

theorem frac_neg : -frac f k = frac (-f) k := by simp [frac, neg_div]

variable (p) in
theorem exists_co (m : Fin d →₀ ℕ) : ∃ c : SeriesFractionField p d →+ ℂ_[p], ∀ f k, c (frac f k) = coeff (m + k) f := by
  refine (exists_hom (fun (κ : SeriesFractionField p d) z => ∃ f k, frac f k = κ ∧ z = coeff (m + k) f) (fun z => ?_) ?_).imp
    fun _ h f k => h _ _ ⟨f, k, rfl, rfl⟩
  · simp only [frac, div_eq_zero_iff, mon_ne, or_false]; simp [map_eq_zero_iff _ up_inj]
  rintro _ _ _ _ ⟨f, k, rfl, rfl⟩ ⟨g, l, rfl, rfl⟩
  rw [sub_eq_add_neg, frac_neg, frac_add]
  refine ⟨_, _, rfl, ?_⟩
  rw [map_add, ← add_assoc, MvPowerSeries.coeff_add_mul_monomial, add_assoc, add_left_comm m, MvPowerSeries.coeff_add_monomial_mul]
  simp [sub_eq_add_neg]

def ones : Fin d →₀ ℕ := ∑ σ, .single σ 1

@[simp] theorem ones_apply (σ : Fin d) : ones σ = 1 := by simp [ones, Finsupp.single_apply]

def res : SeriesFractionField p d →+ ℂ_[p] := (exists_co p 0).choose.comp (.mulRight (frac (monomial ones 1) 0))

def lam : SeriesFractionField p d →+ (Fin d →₀ ℕ) → ℂ_[p] :=
  .mk' (fun κ m => (∏ σ, ((m σ)! : ℂ_[p])) * (exists_co p m).choose κ) fun _ _ => by ext; simp [mul_add]

theorem res_frac : res (frac f k) = if ones ≤ k then coeff (k - ones) f else 0 := by
  refine (congrArg (exists_co p 0).choose (frac_mul _)).trans ?_
  rw [(exists_co p 0).choose_spec]; simp [MvPowerSeries.coeff_mul_monomial]

theorem lam_frac : lam (frac f k) m = (∏ σ, ((m σ)! : ℂ_[p])) * coeff (m + k) f := congrArg (_ * ·) ((exists_co p m).choose_spec f k)

variable (p s) in
def LaurentSubring : Subring (SeriesFractionField p d) where
  carrier := {κ | ∃ f k, κ = frac f k ∧ ∀ σ ∉ s, k σ = 0}
  zero_mem' := ⟨0, 0, by simp [frac]⟩
  one_mem' := ⟨1, 0, by simp [frac]⟩
  neg_mem' := by rintro _ ⟨f, k, rfl, h⟩; exact ⟨_, k, frac_neg, h⟩
  add_mem' := by rintro _ _ ⟨f, k, rfl, h⟩ ⟨g, l, rfl, i⟩; exact ⟨_, _, frac_add g, by simp +contextual [h, i]⟩
  mul_mem' := by rintro _ _ ⟨f, k, rfl, h⟩ ⟨g, l, rfl, i⟩; exact ⟨_, _, frac_mul g, by simp +contextual [h, i]⟩

theorem res_cob {b : List (Fin d) → SeriesFractionField p d} (h : ∀ s, s.length ≤ d → b s ∈ LaurentSubring p s) : res (cob b (.finRange d)) = 0 :=
  cob_mem (S := res.ker) fun s _ l => by
    obtain ⟨f, k, e, z⟩ := h s (by simp at l; omega)
    rw [AddMonoidHom.mem_ker, e, res_frac, if_neg]
    intro le
    have := ((List.nodup_finRange d).subperm (l₂ := s) fun σ _ => by_contra fun n => by simpa [z σ n] using le σ).length_le
    omega

theorem res_lam (h : f ∈ ExponentialSeriesSpace x) (u : ∀ σ, ‖x σ‖ = 1) (z : ∀ σ ∉ s, k σ = 0) :
    ∃ P, Res s.toFinset (lam (frac f k)) P ∧ ((∀ σ, σ ∈ s) → P = res (frac f k)) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨P, t⟩ := h.exists_lim u k
  have ne (n : ℕ) : (n ! : ℂ_[p]) ≠ 0 := by simp [n.factorial_ne_zero]
  have one (σ) : Lim (fun m => (if σ ∈ s.toFinset then ((m σ + 1 : ℕ) : ℂ_[p]) else 1) * ((m σ)! : ℂ_[p]) / ((m σ + k σ)! : ℂ_[p]))
      (if σ ∈ s.toFinset then k σ / (k σ)! else 1) := fun a => by
    split_ifs with c
    swap; simp [z σ (by simpa using c), ne]
    obtain _ | r := k σ
    · simpa [ne] using lim_coord σ a
    induction r with
    | zero => simp [Nat.factorial_succ, ne, Nat.cast_add_one_ne_zero]
    | succ r ih =>
      convert ih.div ((lim_coord σ a).add_const (r + 1 : ℂ_[p])) (by simp [Nat.cast_add_one_ne_zero]) using 2
      · simp only [Pi.div_apply, div_div]; rw [← add_assoc _ (r + 1), Nat.factorial_succ]; congr 1; push_cast; ring
      · rw [Nat.factorial_succ, Nat.cast_mul, zero_add, ← Nat.cast_add_one]
        have a := Nat.cast_ne_zero (R := ℂ_[p]) |>.2 r.add_one_ne_zero
        have b := Nat.cast_ne_zero (R := ℂ_[p]) |>.2 (r + 1).add_one_ne_zero
        field_simp
  refine ⟨_, fun a => ((tendsto_finset_prod .univ fun σ _ => one σ a).mul (t a)).congr fun j => ?_, fun all => ?_⟩
  · simp only [lam_frac, tc, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib, Finsupp.add_apply,
      div_mul_cancel₀ _ (ne _)]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  simp only [res_frac, List.mem_toFinset, all, if_true]
  split_ifs with le
  · obtain ⟨r, rfl⟩ := exists_add_of_le le
    rw [tendsto_nhds_unique (t 0) (h.lim_eq u (r := r) (by simp) 0), tc, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    simp [add_comm 1, Nat.factorial_succ, ← div_div, Nat.cast_add_one_ne_zero, ne]
  · obtain ⟨σ, e⟩ : ∃ σ, k σ = 0 := by simpa [Finsupp.le_def] using le
    rw [Finset.prod_eq_zero (Finset.mem_univ σ) (by simp [e]), zero_mul]

def IsSc (τ : SeriesFractionField p d →+* SeriesFractionField p d) (x : Fin d → ℂ_[p]) : Prop := ∀ f, τ (up f) = up (rescale x f)

theorem ne_of_one {a : ℂ_[p]} (h : ‖a‖ = 1) : a ≠ 0 := by rintro rfl; simp at h

theorem exists_sc (h : ∀ σ, x σ ≠ 0) : ∃ τ, IsSc τ x :=
  ⟨_, IsFractionRing.lift_algebraMap (K := FractionRing (PS p d)) (g := up.comp (rescale x)) <| up_inj.comp fun f g e =>
    MvPowerSeries.ext fun m => by simpa [Finset.prod_eq_zero_iff, h] using congrArg (coeff m) e⟩

theorem IsSc.frac (h : IsSc τ x) : τ (frac f k) = frac ((∏ σ, x σ ^ k σ)⁻¹ • rescale x f) k := by
  have : rescale x (monomial k 1) = (∏ σ, x σ ^ k σ) • (monomial k 1 : PS p d) := by
    ext m; by_cases e : m = k <;> simp [MvPowerSeries.coeff_monomial, e]
  simp only [Evaluation₆.frac, map_div₀, h _, this, up_smul, map_inv₀]; ring

theorem IsSc.lam (h : IsSc τ x) (ne : ∀ σ, x σ ≠ 0) (l : κ ∈ LaurentSubring p s) : lam (cst (∏ σ, x σ) * τ κ) = chi x * lam κ := by
  obtain ⟨f, k, rfl, -⟩ := l
  rw [h.frac, Evaluation₆.frac, ← mul_div_assoc, ← up_smul, ← Evaluation₆.frac]
  ext m
  have : ∏ σ, x σ ^ k σ ≠ 0 := by simp [Finset.prod_eq_zero_iff, ne]
  simp [lam_frac, chi, pow_add, Finset.prod_mul_distrib]; field_simp

def Pol {I : Type} (M : Set (PS p d)) (F : I → PS p d) (s : List I) (κ : SeriesFractionField p d) (n : ℕ) : Prop := ∃ h ∈ M, up (s.map F).prod ^ n * κ = up h

theorem bary_frac {V I : Type} {ρ : V → Fin d → SeriesFractionField p d} {u : V → Fin d → I} (col : V → Fin d) {F : I → PS p d} {n : ℕ}
    (hρ : ∀ y j, ∃ r, ∃ a ∈ ExponentialSeriesSpace 0, ρ y j = frac a (.single (col y) r) * up (F (u y j)) ^ n) {M : Set (PS p d)}
    (hM : ∀ {a f}, a ∈ ExponentialSeriesSpace 0 → f ∈ M → a * f ∈ M) {c : List I → SeriesFractionField p d} {s : List V}
    (hc : ∀ t : List I, t.length = s.length → (∀ y ∈ t, ∃ x ∈ s, ∃ j, u x j = y) → Pol M F t (c t) n) (S : AddSubgroup (SeriesFractionField p d))
    (hS : ∀ f ∈ M, ∀ k : Fin d →₀ ℕ, (∀ σ ∉ s.map col, k σ = 0) → frac f k ∈ S) : bary ρ u c s ∈ S := by
  refine bary_mem ?_
  rintro l rfl
  replace hc := hc (l.map fun x => u x.1 x.2) (by simp) (List.forall_mem_map.2 fun x m => ⟨_, List.mem_map_of_mem m, _, rfl⟩)
  generalize c _ = κ at hc ⊢
  obtain ⟨h, m, e⟩ := hc
  induction l generalizing κ S with
  | nil => simpa [frac_zero, ← e] using hS h m 0
  | cons y l ih =>
    obtain ⟨r, a, ma, q⟩ := hρ y.1 y.2
    rw [List.map_cons, List.prod_cons, q, mul_right_comm (frac _ _), mul_assoc, mul_assoc]
    refine ih (S.comap (.mulLeft (frac a _))) (fun f mf k z => ?_) _ (by simp only [← e, List.map_cons, List.prod_cons, map_mul]; ring)
    show frac a _ * frac f k ∈ S
    rw [frac_mul]
    exact hS _ (hM ma mf) _ fun σ n => by simp [z σ (List.not_mem_of_not_mem_cons n), List.ne_of_not_mem_cons n]

def Pole (F : Fin d → PS p d) (c : List (Fin d) → SeriesFractionField p d) (r : ℂ_[p]) (A : Matrix (Fin d) (Fin d) ℂ_[p]) : Prop :=
  ∃ (t : Fin d → Fin d → SeriesFractionField p d) (b : List (Fin d) → SeriesFractionField p d) (z : Fin d → SeriesFractionField p d),
    (∀ U j, ∀ᶠ n in atTop, Pol .univ F [U] (t U j) n) ∧ (∀ s, ∀ᶠ n in atTop, Pol .univ F s (b s) n) ∧
    (r ≠ 0 → ∀ U, ∑ j, t U j * z j = 1) ∧ (∀ σ, ∑ j, cst (A σ j) * z j = up (X σ)) ∧ ∀ s, s.length = d → c s = cst r * cf t s + cob b s

theorem Pole.res {F : Fin d → PS p d} {c r A} (h : Pole F c r A) : ∀ᶠ n : ℕ in atTop, ∀ ρ : Fin d → Fin d → SeriesFractionField p d, (∀ σ, ∑ j, ρ σ j = 1) →
    (∀ σ j, ∃ r, ∃ a ∈ ExponentialSeriesSpace 0, ρ σ j = frac a (.single σ r) * up (F j) ^ n) → res (bary ρ (fun _ j => j) c (.finRange d)) = r * A.det := by
  obtain ⟨t, b, z, ht, hb, one, hA, e⟩ := h
  filter_upwards [eventually_all.2 fun U => eventually_all.2 (ht U), (List.finite_length_le (Fin d) d).eventually_all.2 fun s _ => hb s]
    with n ht hb ρ sum hρ
  have := res_cob (b := bary ρ (fun _ j => j) b) fun s l => bary_frac id hρ (M := .univ) (fun _ _ => trivial)
    (fun t e _ => hb t (e.trans_le l)) (LaurentSubring p s).toAddSubgroup fun f _ k z => ⟨f, k, rfl, by simpa using z⟩
  rw [cob_bary sum, bary_congr (c' := fun s => c s - cst r * cf t s) fun s l _ => by rw [e s (by simpa using l)]; ring,
    bary_sub, map_sub, sub_eq_zero] at this
  let t₁ (σ) := ∑ j, ρ σ j • t j
  let t₂ (σ j) : SeriesFractionField p d := (up (X σ))⁻¹ * cst (A σ j)
  have e1 : bary ρ (fun _ j => j) (fun s => cst r * cf t s) (.finRange d) = cst r * cf t₁ (.finRange d) := by
    rw [← List.ofFn_id, cauchyFantappie_ofFn_eq_det]
    exact bary_multi (ρ := ρ) (u := fun _ j => j) (c := fun s => cst r * cf t s)
      ((cst r : SeriesFractionField p d) • (Matrix.detRowAlternating (n := Fin d) (R := SeriesFractionField p d)).toMultilinearMap) t (fun U => by rw [cauchyFantappie_ofFn_eq_det]; rfl) id
  have e2 : cst r * cf t₂ (.finRange d) = frac (.C (r * A.det)) ones := by
    have : (monomial ones 1 : PS p d) = ∏ σ, X σ := by simp [X, MvPowerSeries.prod_monomial, ones]
    rw [← List.ofFn_id, cauchyFantappie_ofFn_eq_det, frac, this, map_prod]
    refine (congrArg _ (Matrix.det_mul_column (fun σ => (up (X σ))⁻¹) (cst.mapMatrix A))).trans ?_
    rw [← RingHom.map_det]; simp [cst]; ring
  rw [this, e1]
  by_cases r0 : r = 0
  · simp [r0]
  have := res_cob (b := fun s => cst r * prism .inl .inr (cf (Sum.elim t₁ t₂)) s) fun s _ =>
    mul_mem ⟨_, 0, frac_zero.symm, by simp⟩ <| prism_mem fun l h _ => cauchyFantappie_mem fun i mi j => by
      have fr (a : PS p d) (r) {σ} (m : σ ∈ s) : frac a (.single σ r) ∈ LaurentSubring p s := ⟨a, _, rfl, fun _ n => Finsupp.single_eq_of_ne (by grind)⟩
      obtain ⟨σ, m, rfl | rfl⟩ := h i mi
      · simp only [Sum.elim_inl, t₁, Finset.sum_apply]
        refine sum_mem fun U _ => ?_
        obtain ⟨r, a, -, q⟩ := hρ σ U
        obtain ⟨h, -, q'⟩ := ht U j
        rw [Pi.smul_apply, smul_eq_mul, q, mul_assoc]
        exact mul_mem (fr a r m) ⟨h, 0, by simpa [frac_zero] using q'⟩
      · simp only [Sum.elim_inr, t₂, inv_mul_eq_div]; exact fr _ 1 m
  rw [cob_mul, coboundary_prism_cauchyFantappie (a := z) (by simp), mul_sub, map_sub, sub_eq_zero] at this
  · rw [← this, e2, res_frac]; simp
  · intro σ _
    simp only [t₁, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; simp [mul_assoc, ← Finset.mul_sum, one r0, sum]
  · simp [t₂, mul_assoc, ← Finset.mul_sum, hA]

theorem formal {Γ : Type} (γ : Fin d → Γ → Γ) (o : Γ) (hγ : ∀ i j a, γ i (γ j a) = γ j (γ i a)) (ux : ∀ σ, ‖x σ‖ = 1)
    {g L : Fin d → Fin d → ℂ_[p]} (g0 : ∀ i σ, g i σ ≠ 0) (log : ∀ i σ, HasLog (g i σ) (L i σ)) {τ : Fin d → SeriesFractionField p d →+* SeriesFractionField p d}
    (hτ : ∀ i, IsSc (τ i) (g i)) (μ : Γ → Fin d → ℂ_[p]) (uμ : ∀ a σ, ‖μ a σ‖ = 1) (μ1 : μ o = 1) (hμ : ∀ i a, μ (γ i a) * g i = μ a)
    {F : Fin d → PS p d} (rad : ∀ (n : ℕ) σ, ∃ (r : ℕ) (a : Fin d → PS p d), (∀ j, a j ∈ ExponentialSeriesSpace 0) ∧ ∑ j, a j * F j ^ n = X σ ^ r)
    (e : List (Fin d) → List (Γ × Fin d) → SeriesFractionField p d) (zero : ∀ J, J <+ .finRange d → ∀ s, d < s.length → e J s = 0)
    (mem : ∀ J, J <+ .finRange d → ∀ s, ∀ᶠ n in atTop, Pol (ExponentialSeriesSpace x) (fun y => rescale (μ y.1) (F y.2)) s (e J s) n)
    (st : ∀ J, J <+ .finRange d → ∀ s : List (Γ × Fin d), (∀ y ∈ s, y.1 ∈ words γ o d) →
      cob (e J) s = alt (fun i t => cst (∏ σ, g i σ) * τ i (e t (s.map (Prod.map (γ i) id))) - e t s) J)
    {r A} (pole : Pole F (fun s => e [] (s.map (o, ·))) r A) :
    Lim (lam (e (.finRange d) [])) (((Fin.revPerm (n := d)).sign : ℤ) * (r * A.det) * (Matrix.of L).det) := by
  have : Finite {y : Γ × Fin d // y.1 ∈ words γ o (d + 1)} := (((words_finite γ o (d + 1)).prod Set.finite_univ).subset fun _ h => ⟨h, trivial⟩).to_subtype
  obtain ⟨n, pole, big⟩ := (pole.res.and <| (List.finRange d).sublists.finite_toSet.eventually_all.2 fun J m =>
    (List.finite_length_le {y : Γ × Fin d // y.1 ∈ words γ o (d + 1)} d).eventually_all.2 fun s _ =>
      mem J (List.mem_sublists.1 m) (s.map Subtype.val)).exists
  choose k a ma ea using rad n
  choose sc hs using fun b => exists_sc fun σ => ne_of_one (uμ b σ)
  let ρ (y : Γ × Fin d) (j) := sc y.1 (frac (a y.2 j) (.single y.2 (k y.2)) * up (F j) ^ n)
  let u (y : Γ × Fin d) (j : Fin d) := (y.1, j)
  have sum (y) : ∑ j, ρ y j = 1 := by
    simp only [ρ, ← map_sum, frac, div_mul_eq_mul_div, ← Finset.sum_div, ← map_pow, ← map_mul, ea, MvPowerSeries.X_pow_eq,
      div_self mon_ne, map_one]
  have hρ (y j) : ∃ r, ∃ a ∈ ExponentialSeriesSpace 0, ρ y j = frac a (.single y.2 r) * up (rescale (μ y.1) (F j)) ^ n := by
    simp only [ρ, map_mul, map_pow, (hs _).frac, hs _ _]
    exact ⟨_, _, (ExponentialSeriesSpace 0).smul_mem _ (rescale_mem_exponentialSeriesSpace (uμ _) (ma _ _)), rfl⟩
  have ind (J) (hJ : J <+ .finRange d) (s : List (Γ × Fin d)) (h : ∀ y ∈ s, y.1 ∈ words γ o (d + 1)) :=
    bary_frac (u := u) (F := fun y => rescale (μ y.1) (F y.2)) Prod.snd hρ (M := ExponentialSeriesSpace x) mul_mem_exponentialSeriesSpace (c := e J) (s := s) fun t _ q => by
      obtain l | l := lt_or_ge d t.length
      · exact ⟨0, zero_mem _, by simp [zero J hJ t l]⟩
      lift t to List {y : Γ × Fin d // y.1 ∈ words γ o (d + 1)} using fun y k => by obtain ⟨z, m, _, rfl⟩ := q y k; exact h z m
      exact big J (List.mem_sublists.2 hJ) t (by simpa using l)
  obtain ⟨f, e1, e2, H⟩ := exists_fixed γ o hγ (fun i => .mulLeft (chi (g i))) (fun _ _ _ => mul_left_comm ..) (fun s => Cv p s.toFinset)
    (fun s t le => cv_mono fun _ => by simpa using @le _) (fun i _ _ => chi_mem (log i)) (.finRange d) (fun J s => lam (bary ρ u (e J) s))
    fun J hJ s h => by
      rw [List.length_finRange] at h
      refine ⟨ind J hJ s (fun y m => .inl (h y m)) ((Cv p _).comap lam) fun f m k z => (res_lam m ux z).imp fun _ => And.left, ?_⟩
      rw [← map_cob, cob_bary sum, bary_congr fun t _ q => st J hJ t fun y k => by obtain ⟨z, m, _, rfl⟩ := q y k; exact h z m,
        bary_alt, map_alt]
      refine alt_congr fun i t le _ => ?_
      rw [bary_sub, map_sub, bary_map (γ := Prod.map (γ i) id) _ _ (fun y j => by simp [ρ, frac, hs _ _, hτ _ _, MvPowerSeries.rescale_rescale, hμ])
        fun _ _ => by rfl, (hτ i).lam (g0 i) (ind t (le.trans hJ) _
          (List.forall_mem_map.2 fun y m => by exact .inr (Set.mem_iUnion.2 ⟨i, _, h y m, rfl⟩)) (LaurentSubring p _).toAddSubgroup fun f _ k z => ⟨f, k, rfl, z⟩)]
      rfl
  have base (c : List (Γ × Fin d) → SeriesFractionField p d) (s : List (Fin d)) :
      bary ρ u c (s.map (o, ·)) = bary (fun σ => ρ (o, σ)) (fun _ j => j) (fun t => c (t.map (o, ·))) s := by
    induction s generalizing c with
    | nil => rfl
    | cons σ s ih => simp only [List.map_cons, bary, ih]; rfl
  rw [← show f _ [] = lam (e (.finRange d) []) from e1]
  refine stair_lim log H ?_
  rw [e2, ← pole (fun σ => ρ (o, σ)) (fun _ => sum _) fun σ j => by simpa [μ1] using hρ (o, σ) j, ← base]
  refine ind [] (by simp) ((List.finRange d).map (o, ·)) (List.forall_mem_map.2 fun _ _ => words_mono γ o (Nat.zero_le _) rfl)
    (.ofSub {κ | Res .univ (lam κ) (res κ)} ⟨0, fun _ => by simp⟩ fun _ h _ k a => by
      simpa only [← sub_eq_add_neg, map_sub, Pi.sub_apply, mul_sub] using (h a).sub (k a)) fun f m k _ => ?_
  obtain ⟨P, h, q⟩ := res_lam (s := .finRange d) (k := k) m ux (by simp)
  rwa [q (by simp), List.toFinset_finRange] at h

end ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
