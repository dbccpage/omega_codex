import Gln.GaussianModel.AllRanks.AmbientModel.Clusters.Interpolation
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section
namespace Grand.Clusters
open GaussianFoundations Maass RankTwoForms.Planes Filter Polynomial Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {R : (τ → Qbar) → Prop} [PolyClosed R] {L : Lin} {Q : Width τ} {k : ℕ+} {w θ t : ℝ} {ω Ω : τ → Qbar[X]} {T : τ → Qbar[X] → Qbar[X]}

def takeBlock (Q : Width τ) (a : ℕ) (i : τ) (p : Qbar[X]) : Qbar[X] := p /ₘ X ^ (a * Q i) %ₘ X ^ Q i
@[inherit_doc takeBlock] def insertBlock (Q : Width τ) (a : ℕ) (i : τ) (p : Qbar[X]) : Qbar[X] := X ^ (a * Q i) * (p %ₘ X ^ Q i)

theorem coeff_quotient (p : Qbar[X]) (n m : ℕ) : (p /ₘ X ^ n).coeff m = p.coeff (m + n) := by
  simpa [coeff_modByMonic_X_pow] using congrArg (coeff · (m + n)) (modByMonic_add_div p (X ^ n))

theorem sum_blocks (k i p) : ∑ a ∈ range k, insertBlock Q a i (takeBlock Q a i p) = p %ₘ X ^ (k * Q i) := by
  induction k with
  | zero => simp
  | succ k e =>
    rw [sum_range_succ, e]; ext m
    simp only [insertBlock, takeBlock, coeff_add, coeff_X_pow_mul', coeff_modByMonic_X_pow, coeff_quotient, add_one_mul]
    split_ifs <;> first | omega | simp [Nat.sub_add_cancel, *]

variable [q : Q.Linear]

theorem isOper_take (a) : IsOper R (takeBlock Q a) := (IsOper.cut _).comp (IsMonic.X_pow (Q.ratio_mul a Q.ratio_self)).quo
theorem isOper_insertBlock (a) : IsOper R (insertBlock Q a) := (IsOper.mul (.X_pow (q.short.mul a))).comp (.cut _)

theorem sum_insertBlock_takeBlock [Ranked L] (𝒜 : Acts (Q.times k) R L) (x) : ∑ a : Fin k, 𝒜.oper Unit Unit (insertBlock Q a) (𝒜.oper Unit Unit (takeBlock Q a) x) = x := by
  simp only [fun a => 𝒜.oper_oper (κ' := Unit) (isOper_insertBlock (Q := Q) a) (isOper_take (Q := Q) a) (fun _ _ => degree_modByMonic_le_left.trans (degree_divByMonic_le ..)) x]
  rw [← Lin.Map.sum_apply, ← 𝒜.oper_sum fun _ _ => (isOper_insertBlock _).comp (isOper_take _), ← 𝒜.oper_congr_cut (S := fun i p => ∑ a : Fin k, insertBlock Q a i (takeBlock Q a i p)) .id (.of_forall fun i p _ => ?_)]
  · rw [𝒜.oper_id]; rfl
  rw [← sum_range fun a => insertBlock Q a i (takeBlock Q a i p), sum_blocks]; simp [cut_cut_eq]

theorem takeBlock_insertBlock (𝒜 : Acts (Q.times k) R L) (a b : Fin k) (x) :
    𝒜.oper Unit Unit (takeBlock Q a) (𝒜.oper Unit Unit (insertBlock Q b) x) = if a = b then 𝒜.oper Unit Unit (fun i p => p %ₘ X ^ Q i) x else 0 := by
  rw [𝒜.oper_oper_cut (isOper_take _) (isOper_insertBlock _), 𝒜.oper_ext (S := fun i p => if a = b then p %ₘ X ^ Q i else 0)]
  · split_ifs <;> simp
  intro i p; ext m
  have l {a b : ℕ} (h : a < b) : a * Q i + Q i ≤ b * Q i := add_one_mul a _ ▸ Nat.mul_le_mul_right _ h
  have := l a.2
  simp only [insertBlock, takeBlock, coeff_X_pow_mul', coeff_modByMonic_X_pow, coeff_quotient, Nat.card_unique, one_mul, show Q.times k i = k * Q i from rfl]
  rcases lt_trichotomy a b with h | rfl | h
  · have := l h; rw [ite_eq_right h.ne]; split_ifs <;> first | omega | rfl
  · rw [ite_eq_left rfl, coeff_modByMonic_X_pow]; split_ifs <;> first | omega | simp
  · have := l h; rw [ite_eq_right h.ne']; split_ifs <;> first | omega | rfl

theorem exists_blocks [World L] {W : AllFields τ L} (F : Frame W (Q.times k)) : ∃ P : Partition L (Fin k), P.In Neutral ∧ P.In (On F.sites) ∧
    (∀ a, rk (P a) = (k : ℝ)⁻¹) ∧ ∀ (a : Fin k) x, F.oper Unit Unit (insertBlock Q a) x ∈ P a := by
  have one : (Q.times k).Ratio Q (k : ℝ)⁻¹ := tendsto_const_nhds.congr fun i => by have := Q.cast_pos i; simp [field]
  have r (a : ℕ) := (Q.times k).ratio_mul a one
  have m (a) := IsMonic.X_pow (R := Adm) (r a)
  have le (a : Fin k) : a * (k : ℝ)⁻¹ + (k : ℝ)⁻¹ ≤ Nat.card Unit := by
    rw [← add_one_mul, Nat.card_unique, Nat.cast_one]; exact mul_inv_le_one_of_le₀ (mod_cast a.2) (by positivity)
  let P (a : Fin k) := F.multiples Unit (a * (k : ℝ)⁻¹ + (k : ℝ)⁻¹) fun i => X ^ (a * Q i : ℕ)
  have rank (a) : rk (P a) = (k : ℝ)⁻¹ := (F.rk_multiples (m a) (by simp) (le a)).trans (by simp)
  have into (a : Fin k) (x) : F.oper Unit Unit (insertBlock Q a) x ∈ P a := (F.multiples_eq (m a) (by simp) (le a)).ge
    (Lin.Map.mem_image.2 ⟨_, by simpa using F.rem_mem_polys (.X_pow one) x, F.oper_rem_X_pow (.mul (m a).poly) Q x⟩)
  refine ⟨⟨P, top_unique fun x _ => sum_insertBlock_takeBlock F.toActs x ▸ sum_mem fun a m => le_sup (f := P) m (into ..), by simp [rank]⟩,
    fun a => Neutral.inf F.neutral_polys ?_, fun a => (On _).inf F.on_polys ((On _).relPreimage (F.on_oper (m a).rem) (On _).bot), rank, into⟩
  rw [F.rem_X_pow (r a)]; exact Neutral.relPreimage F.neutral_cut Neutral.bot

variable [Ranked L] (𝒜 : Acts Q R L)

theorem oper_congr_multiples {S x n} (h : IsOper R T) (h' : IsOper R S) (o : IsMonic R Q ω t) (m : x ∈ 𝒜.multiples Unit w ω) (r : Q.Ratio n w)
    (e : ∀ i (p : Qbar[X]), p.degree < n i → ω i ∣ p → T i p = S i p) : 𝒜.oper Unit Unit T x = 𝒜.oper Unit Unit S x := by
  rw [𝒜.mem_multiples_iff] at m
  have a := IsOper.id.sub o.rem
  have d (i) (p : Qbar[X]) : (p - p %ₘ ω i).degree ≤ p.degree := (degree_sub_le ..).trans (max_le le_rfl degree_modByMonic_le_left)
  have : 𝒜.oper Unit Unit (fun i p => p - p %ₘ ω i) x = x := by simpa [𝒜.oper_sub .id o.rem, Acts.rem] using m.2
  rw [← this, 𝒜.oper_oper h a d, 𝒜.oper_oper h' a d]
  exact 𝒜.oper_congr_on (h.comp a) (h'.comp a) m.1 r (.of_forall fun i p l => e i _ ((d i p).trans_lt l) (by simp [modByMonic_eq_sub_mul_div]))

variable {J : Type} [Fintype J] [DecidableEq J] {c : J → Qbar} {δ ε : Qbar} {y : J → Unit → L.M} {a : J}

def LikeJets (η : Qbar) (c : J → Qbar) (w : ℝ) (Ω : τ → Qbar[X]) (y : J → Unit → L.M) : Prop :=
  ∀ (a T) (S : J → τ → Qbar[X] → Qbar[X]), IsOper R T → (∀ l, IsOper R (S l)) → (∀ i (f : Qbar[X]), f.degree < (Fintype.card J * Q.len w i : ℕ) → Ω i ∣ f →
    T i (near η (c a) f %ₘ X ^ Q i) = ∑ l, S l i (near η (c l) f %ₘ X ^ Q i)) → 𝒜.oper Unit Unit T (y a) = ∑ l, 𝒜.oper Unit Unit (S l) (y l)

theorem LikeJets.mem (H : LikeJets 𝒜 (δ * ε) c w Ω y) (h : Centres R c δ) (p : Powers R ε) (n : ε ≠ 0) (kills : 𝒜.Kills fun i => ε ^ Q.len θ i)
    (z : 0 ≤ w) (z' : 0 ≤ θ) (l : w + θ ≤ 1) (o : IsMonic R Q ω t) (dvd : ∀ i, ω i ∣ near (δ * ε) (c a) (Ω i)) : y a ∈ 𝒜.multiples Unit (w + θ) ω := by
  obtain ⟨U, u, e⟩ := h.exists_tail p n (Q.short_len w) (Q.short_len θ) a
  let N (i) := Q.len w i + Q.len θ i
  have le (i) : N i ≤ Q i := ((Q.len_add_le z z' i).trans (Q.len_mono l i)).trans (by simp [Width.len])
  have key {T S} (t : IsOper R T) (s : IsOper R S) (k : ∀ i g, ω i ∣ g → T i (g %ₘ X ^ Q i) = S i (g - g %ₘ X ^ N i)) : 𝒜.oper Unit Unit T (y a) = 0 := by
    have v (l) := s.comp ((u l).comp (.cut (Q.len w)))
    refine (H a _ _ t (fun l => (IsOper.mul (.const kills.1)).comp (v l)) fun i f d m => ?_).trans (sum_eq_zero fun l _ => ?_)
    · rw [k i _ ((dvd i).trans (_root_.map_dvd _ m)), ← eq_sub_of_add_eq' (e i f d), ← (s.linear i).mk'_apply, map_sum]
      simp only [map_smul, C_mul', cut_cut_eq, min_eq_left (le_self_add.trans (le i)), IsLinearMap.mk'_apply]
    · rw [𝒜.oper_eq_of_kills kills .zero (v l) (by simp)]; simp
  have cut : 𝒜.rem Unit (fun i => X ^ N i) (y a) = y a := .symm <| by
    simpa [𝒜.oper_sub .id (.cut N), sub_eq_zero, Acts.rem] using key (.sub .id (.cut N)) (.cut Q) (by simp [sub_modByMonic, cut_cut_eq, min_comm])
  rw [𝒜.mem_multiples_iff, ← cut]
  refine ⟨𝒜.rem_mem_polys (.X_pow (Q.ratio_add (Q.ratio_len z) (Q.ratio_len z'))) _,
    (𝒜.oper_rem_X_pow o.rem ..).trans (key (o.rem.comp (.cut N)) (.sub .zero o.rem) fun i g d => ?_)⟩
  simp [sub_modByMonic, cut_cut_eq, le, (modByMonic_eq_zero_iff_dvd (o.monic i)).2 d]

end Grand.Clusters
