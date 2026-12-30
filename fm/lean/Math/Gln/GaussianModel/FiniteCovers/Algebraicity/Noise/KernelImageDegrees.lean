import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.ReductionRules
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.MarkingsLocalTerms

noncomputable section

namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre Carrier Model Index
variable {I : Index} {A A' : Carrier I} {B C : FinAb I}

theorem Carrier.exists_point_red (N : I.Z) (z : ∀ i, (A.mod N) i) : ∃ α : Point A, ∀ᶠ i in I.𝒰, A.red N i (α.out i) = z i := by
  have : A.Short fun i => (A.coord i).symm fun j => (z i j).val := by
    refine ⟨_, (N ^ 2 + 1).short, ?_⟩
    filter_upwards [Z.out_add (N ^ 2) 1, N.out_pow 2, Z.out_one I] with i a b c j
    rw [a, b, c, AddEquiv.apply_symm_apply, Nat.abs_cast]
    have : (z i j).val < max (N.out i).natAbs 1 := (z i j).val_lt
    have := Int.natAbs_le_self_sq (N.out i)
    omega
  exact ⟨.of _ this, (Point.out_of this).mono fun i e => by rw [e]; ext; simp [red]⟩

namespace Fibre.State
variable {φ : Fibre I} {π : A.To B} {π' : A'.To C} {S : Point A → Prop} {S' : Point A' → Prop} {g : B.Hom C}

def Covers (Y : φ.State B) (π : A.To B) (S : Point A → Prop) : Prop := ∃ H, Y = φ.subgroup H ∧
  ∀ z : ∀ i, B i, (∀ᶠ i in I.𝒰, z i ∈ H i) ↔ ∃ α, S α ∧ ∀ᶠ i in I.𝒰, π i (α.out i) = z i

theorem Covers.map_le {Y : φ.State B} {Z : φ.State C} {f : A.Hom A'} (h : Y.Covers π S) (k : Z.Covers π' S')
    (comm : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i (f.out i a)) (imp : ∀ α, S α → S' (f α)) : Y.map g ≤ Z := by
  obtain ⟨H, rfl, h⟩ := h
  obtain ⟨K, rfl, k⟩ := k
  have : ∀ᶠ i in I.𝒰, ∀ z : H i, g i z ∈ K i := Index.eventually_forall.2 fun z => by
    obtain ⟨α, s, e⟩ := (h fun i => z i).1 (.of_forall fun i => (z i).2)
    refine (k _).2 ⟨_, imp α s, ?_⟩
    filter_upwards [comm, e, Point.out_app f α] with i a b c
    rw [c, ← a, b]
  exact map_le_iff.2 fun x m => (Local.mem_subgroup_comap g ((isSelfPairedNoise_subgroup H).le_one m)).1 <|
    subgroup_mono (this.mono fun i k z m => k ⟨z, m⟩) m

theorem covers_ker {N : I.Z} {g : (A.mod N).Hom C} (h : ∀ α, S α → ∀ᶠ i in I.𝒰, g i (A.red N i (α.out i)) = 0)
    (k : ∀ α : Point A, (∀ᶠ i in I.𝒰, g i (A.red N i (α.out i)) = 0) →
      ∃ α', S α' ∧ ∀ᶠ i in I.𝒰, A.red N i (α'.out i) = A.red N i (α.out i)) :
    (pull 1 g ⊥ : φ.State (A.mod N)).Covers (A.red N) S := by
  refine ⟨_, (subgroup_ker g).symm, fun z => ⟨fun m => ?_, fun ⟨α, s, e⟩ => (e.and (h α s)).mono fun i e => e.1 ▸ e.2⟩⟩
  obtain ⟨α, e⟩ := A.exists_point_red N z
  obtain ⟨α', s, e'⟩ := k α ((e.and m).mono fun i e => e.1 ▸ e.2)
  exact ⟨α', s, (e'.and e).mono fun i e => e.1.trans e.2⟩

variable {G : Type} {W : Ground G}

theorem term_le_split {Y n : (W.generic I).State B} {Z n' : (W.generic I).State C} {D : I.K} (p γ δ) (hY : Y.IsSelfPairedStateNoise)
    (hZ : Z.IsSelfPairedStateNoise) (na : n.Neutral) (nb : n'.Neutral) (pos : 0 < D) (la : n ≤ D • 1) (lb : n' ≤ D • 1) (le : n.map g ≤ n') :
    Y.term (p, γ) δ n + Z.term (p, γ) δ n' ≤ (Y.pull g Z).term (p, γ) δ n + (Y.map g ⊔ Z).term (p, γ) δ n' +
      D * ((W.reduced I).dim ⟨p, γ, δ + D.log⟩ (Y.hat.pull g Z.hat) - (Y.pull g Z).dim) := by
  have e {B} {n : (W.generic I).State B} (a : n.Neutral) (l : n ≤ D • 1) : ∃ m, IsMark m ∧ D • m = n :=
    have : D • D⁻¹ • n = n := by rw [State.smul_smul pos.le, mul_inv_cancel₀ pos.ne', State.one_smul]
    ⟨_, ⟨a.smul _, (smul_le_smul_iff pos).1 (this.trans_le l)⟩, this⟩
  obtain ⟨n, a, rfl⟩ := e na la
  obtain ⟨n', b, rfl⟩ := e nb lb
  rw [map_smul, smul_le_smul_iff pos] at le
  let k : Spot I G := ⟨p, γ, δ + D.log⟩
  simp only [term_smul pos.le, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ pos.le
  have mono {B} {V V' : (W.reduced I).Noise B} (l : V ≤ V') := (W.reduced I).dim_mono k l
  have ker : (Y.pull g Z).hat ≤ Y.hat.pull g Z.hat := fun x m =>
    FinModel.Noise.mem_pull.2 ⟨hat_mono pull_le m, map_hat_le (le_pull_iff.1 le_rfl).2 (FinModel.Noise.app_mem_map g m)⟩
  let V := (Y.hat ⊓ n.mark).pull g (Z.hat ⊓ n'.mark)
  have h₁ := Local.dim_add k (Y.hat ⊓ n.mark) g (Z.hat ⊓ n'.mark)
  have h₂ := mono (V := (Y.hat ⊓ n.mark).map g ⊔ Z.hat ⊓ n'.mark) (V' := (Y.map g ⊔ Z).hat ⊓ n'.mark) <|
    sup_le (le_inf ((FinModel.Noise.map_mono inf_le_left).trans (map_hat_le le_sup_left))
      ((FinModel.Noise.map_mono inf_le_right).trans (a.map_mark_le b le))) (inf_le_inf_right _ (hat_mono le_sup_right))
  have h₃ := Local.dim_add k V (.id B) (Y.pull g Z).hat
  have h₄ := mono (V := V.pull (.id B) (Y.pull g Z).hat) (V' := (Y.pull g Z).hat ⊓ n.mark) fun x => by simp +contextual [V]
  have h₅ := mono (V := V ⊔ (Y.pull g Z).hat) (sup_le (fun x => by simp +contextual [V]) ker)
  rw [FinModel.Noise.map_id, dim_hat] at h₃
  rw [dim_hat_inf k hY.le_one a, dim_hat_inf k hZ.le_one b] at h₁
  rw [dim_hat_inf k ((hY.map g).sup hZ).le_one b] at h₂
  rw [dim_hat_inf k (hY.pull g hZ).le_one a] at h₄
  linarith

end Fibre.State

namespace Ground
variable {X : Primes} (W : Ground X.G)

def localTerm (m : Mark A) (p : I.P) (γ : X.G) (δ : I.K) (Y : (W.gen I).Noise A) : I.K :=
  (m.up + m.down) * W.reductionLocalTerm m p γ (δ + (m.up + m.down).log) Y - m.down * (W.generic I).rank.dim Y

theorem exists_raised_mark_localTerm_eq (m : Mark A) (p : I.P) (V : (W.gen I).Noise A) {d : I.K} (hd : m.down ≤ d) : ∃ N₀ : I.Z, N₀ ≠ 0 ∧ ∀ N ≠ 0,
    N₀ ∣ N → V.Embeds (A.red N) ∧ ∃ (n : (W.generic I).State (A.mod N)) (L : I.K → (W.generic I).State (A.mod N)),
      n.Neutral ∧ n ≤ (d + m.up) • 1 ∧ (∀ u, (L u).Covers (A.red N) (m.Layer p u)) ∧ (∀ Z, n ≤ Z ↔ ∀ u, (d + u) • L u ≤ Z) ∧
      ∀ Y ≤ V, ∀ γ δ, (Y.state (A.red N)).term (p, γ) δ n = W.localTerm m p γ δ Y + d * (W.generic I).rank.dim Y := by
  obtain ⟨t, le⟩ := (W.gen I).le_box V
  obtain ⟨N₀, z, faithful⟩ := ((W.gen I).box (0 : A.Widths) t ⊔ ((W.gen I).box 0 t).map (.id A - m.pole p)).exists_faithful
  refine ⟨_, mul_ne_zero z (m.modulus_ne_zero p), fun N z dvd => ?_⟩
  replace faithful := faithful N z (dvd_of_mul_right_dvd dvd)
  have u0 := m.up_nonneg
  have d0 := m.down_nonneg
  have c0 := sub_nonneg.2 hd
  have factor (f : A.Hom A) {N'} (z' : N' ≠ 0) (dvd : N' ∣ N) :
      ∃ g : (A.mod N).Hom (A.mod N'), ∀ᶠ i in I.𝒰, ∀ a, g i (A.red N i a) = (A.red N' i).comp (f.out i) a := by
    refine exists_factor (.of_forall (A.red_surjective N)) ?_
    filter_upwards [A.red_eq_zero z, A.red_eq_zero z', Z.dvd_iff_out.1 dvd] with i h k ⟨c, e⟩ a zero
    obtain ⟨b, rfl⟩ := (h a).1 zero
    exact (k _).2 ⟨c • f.out i b, by rw [map_zsmul, e, mul_smul]⟩
  obtain ⟨e, he⟩ := factor (.id A - m.pole p) z dvd_rfl
  obtain ⟨h, hh⟩ := factor (m.form p) (m.modulus_ne_zero p) (dvd_of_mul_left_dvd dvd)
  let P : (W.generic I).State (A.mod N) := .pull 1 e ⊥
  let C : (W.generic I).State (A.mod N) := .pull 1 h ⊥
  have cong {α : Point A} (k : m.pole p α = α) : ∃ y, m.form p α = m.modulus p • y := ⟨0, by rw [← k, m.form_pole, smul_zero]⟩
  have cP : P.Covers (A.red N) fun α => m.pole p α = α := by
    have k (α : Point A) : ∀ᶠ i in I.𝒰, e i (A.red N i (α.out i)) = 0 ↔ A.red N i ((m.pole p α).out i) = A.red N i (α.out i) := by
      have := Point.out_add ((Hom.id A - m.pole p) α) (m.pole p α)
      rw [show (Hom.id A - m.pole p) α + m.pole p α = α by simp] at this
      filter_upwards [he, this, Point.out_app (Hom.id A - m.pole p) α] with i a b c
      rw [a, AddMonoidHom.comp_apply, ← c, b, map_add, right_eq_add]
    exact State.covers_ker (fun α s => (k α).mono fun i k => k.2 (by rw [s])) fun α s =>
      ⟨_, m.pole_pole p α, (k α).mp (s.mono fun i s k => k.1 s)⟩
  have cC : C.Covers (A.red N) fun α => ∃ y, m.form p α = m.modulus p • y := by
    have k (α : Point A) : ∀ᶠ i in I.𝒰, h i (A.red N i (α.out i)) = 0 ↔ ∃ b, (m.form p α).out i = (m.modulus p).out i • b := by
      filter_upwards [hh, Point.out_app (m.form p) α, A.red_eq_zero (m.modulus_ne_zero p)] with i a b c
      rw [a, b, ← c, AddMonoidHom.comp_apply]
    refine State.covers_ker (fun α ⟨y, s⟩ => (k α).mp ((s ▸ Point.out_smul _ y).mono fun i s k => k.2 ⟨_, s⟩)) fun α s =>
      ⟨α, ?_, .of_forall fun _ => rfl⟩
    obtain ⟨b, e⟩ := Index.eventually_exists.1 ((k α).mp (s.mono fun i s k => k.1 s))
    have : A.Short b := (Point.short (m.form p α)).imp fun _ => .imp_right fun k => by
      filter_upwards [k, e, Z.ne_zero_iff.1 (m.modulus_ne_zero p)] with i k e z j
      refine le_trans ?_ (k j)
      rw [e, map_zsmul, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs z)
    refine ⟨Point.of b this, Point.eq_iff_out.2 ?_⟩
    filter_upwards [e, Point.out_smul (m.modulus p) (.of b this), Point.out_of this] with i a b c
    rw [a, b, c]
  have sub : P ≤ C := by simpa using cP.map_le (f := .id A) (g := .id _) cC (.of_forall fun _ _ => rfl) fun _ k => by simpa using cong k
  have iP : P.IsSelfPairedStateNoise := State.isSelfPairedNoise_one.pull e State.isSelfPairedNoise_bot
  have iC : C.IsSelfPairedStateNoise := State.isSelfPairedNoise_one.pull h State.isSelfPairedNoise_bot
  have nP : P.Neutral := State.neutral_one.pull e State.neutral_bot
  have nC : C.Neutral := State.neutral_one.pull h State.neutral_bot
  have neutral := (nP.smul m.up).add (nC.smul m.down)
  have lub (Z) : m.up • P + m.down • C + (d - m.down) • 1 ≤ Z ↔ (d + m.up) • P ≤ Z ∧ d • C ≤ Z ∧ (d - m.down) • 1 ≤ Z := by
    rw [iP.smul_add_smul iC sub u0 d0, State.shift_sup, iP.smul_add_smul State.isSelfPairedNoise_one iP.le_one (add_nonneg u0 d0) c0,
      iC.smul_add_smul State.isSelfPairedNoise_one iC.le_one d0 c0, add_add_sub_cancel, add_sub_cancel, add_comm]
    simp only [sup_le_iff]
    exact ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, k.2.2⟩, k.2⟩⟩
  refine ⟨(faithful.mono le_sup_left).embeds le, _, fun u => if m.up < u then ⊥ else if 0 < u then P else if -m.down < u then C else 1,
    neutral.add (State.neutral_one.smul (d - m.down)), (lub _).2 ⟨State.smul_le_smul le_rfl iP.le_one,
      State.smul_le_smul (by linarith) iC.le_one, State.smul_le_smul (by linarith) le_rfl⟩, fun u => ?_,
    fun Z => (lub Z).trans ⟨fun k u => ?_, fun k => ⟨le_trans ?_ (k m.up), le_trans ?_ (k 0), le_trans ?_ (k (-m.down))⟩⟩, fun Y sub' γ δ => ?_⟩
  · unfold Mark.Layer
    beta_reduce
    split_ifs with a b c
    · have := State.covers_ker (φ := W.generic I) (N := N) (g := .id _) (S := fun α : Point A => α = 0)
        (fun α e => (e ▸ Point.out_zero A).mono fun i e => by simp [e])
        fun α e => ⟨0, rfl, (e.and (Point.out_zero A)).mono fun i e => by rw [e.2, map_zero]; exact e.1.symm⟩
      rw [State.pull_id, inf_bot_eq] at this
      convert this using 2 with α
      exact ⟨(·.1 a), fun e => ⟨fun _ => e, by simp [e], fun _ => cong (by simp [e])⟩⟩
    · convert cP using 2 with α
      exact ⟨(·.2.1 b), fun e => ⟨(absurd · a), fun _ => e, fun _ => cong e⟩⟩
    · simpa only [a, b, c, false_imp_iff, true_and, true_imp_iff] using cC
    · convert State.covers_ker (φ := W.generic I) (N := N) (g := (0 : (A.mod N).Hom (A.mod N))) (S := fun _ : Point A => True)
        (by simp) fun α _ => ⟨α, by simp⟩ using 1
      · exact State.ext_mem (by simp)
      · simp only [a, b, c, false_imp_iff, true_and]
  · beta_reduce
    split_ifs
    exacts [by simp, le_trans (State.smul_le_smul (by linarith) le_rfl) k.1, le_trans (State.smul_le_smul (by linarith) le_rfl) k.2.1,
      le_trans (State.smul_le_smul (by linarith) le_rfl) k.2.2]
  · refine State.smul_le_smul le_rfl ?_
    simp only [lt_irrefl, ↓reduceIte]
    split_ifs
    exacts [le_rfl, sub, iP.le_one]
  · refine State.smul_le_smul (add_zero d).ge ?_
    simp only [lt_irrefl, u0.not_gt, ↓reduceIte]
    split_ifs
    exacts [le_rfl, iC.le_one]
  · simp only [lt_irrefl, (neg_nonpos.2 d0).not_gt, ((neg_nonpos.2 d0).trans u0).not_gt, ↓reduceIte, sub_eq_add_neg, le_rfl]
  have inside : Y ≤ (W.gen I).box 0 t := fun _ k => le _ (sub' k)
  have mem {C} {g : (A.mod N).Hom C} {ρ : A.To C} {f : A.Hom A} (e : ∀ᶠ i in I.𝒰, ∀ a, g i (A.red N i a) = (ρ i).comp (f.out i) a) {x}
      (k : x ∈ (W.gen I).box 0 t) : (W.generic I).ev (A.red N) x ∈ (.pull 1 g ⊥ : (W.generic I).State _) ↔
      (W.generic I).ev ρ (f x) = 0 := by
    rw [State.mem_pull, State.mem_bot, ev_app, show g.app ((W.generic I).ev _ x) = (W.generic I).ev _ x from BoxModel.app_ev e x]
    exact and_iff_right ((Noise.isSelfPairedNoise_state ..).le_one (Noise.mem_state.2 ⟨x, k, rfl⟩))
  rw [State.term_shift neutral c0, (faithful.mono (inside.trans le_sup_left)).dim_state, localTerm,
    localTerm_mark_eq_mul_fit (Noise.neutral_box 0 t) (faithful.mono le_sup_left) inside nP nC iP iC sub (fun x k => (mem he k).trans ?_)
      fun x k => (mem hh k).trans (BoxModel.ev_red_eq_zero (m.modulus_ne_zero p))]
  · ring
  · exact ⟨fun e => (sub_eq_zero.1 (by simpa using faithful _ (Noise.mem_sup_right (Noise.app_mem_map _ k)) e)).symm, fun e => by simp [e]⟩

theorem localTerm_split {m : Mark A} {m' : Mark A'} {f : A.Hom A'} {p} {a D : I.K} (γ δ) (Y : (W.gen I).Noise A) (Z) (pos : 0 < a)
    (layer : ∀ u x, m.Layer p (a * u) x → m'.Layer p u (f x)) (lt : m.up + m.down + a * (m'.up + m'.down) < D) :
    W.localTerm m p γ δ Y + a * W.localTerm m' p γ (δ + a.log) Z ≤
      W.localTerm m p γ δ (Y.pull f Z) + a * W.localTerm m' p γ (δ + a.log) (Y.map f ⊔ Z) +
      D * (((W.boxes I).rank ⟨p, γ, δ + D.log⟩).dim (Y.hat.pull f Z.hat) - (W.generic I).rank.dim (Y.pull f Z)) := by
  have := m.up_nonneg
  have := m.down_nonneg
  have := mul_nonneg pos.le m'.up_nonneg
  have := mul_nonneg pos.le m'.down_nonneg
  obtain ⟨d, hd⟩ : ∃ d, a * d = m.down + a * m'.down := ⟨_, mul_div_cancel₀ _ pos.ne'⟩
  obtain ⟨N, z, h⟩ := W.exists_raised_mark_localTerm_eq m p Y (d := a * d) (by linarith)
  obtain ⟨N', z', h'⟩ := W.exists_raised_mark_localTerm_eq m' p (Y.map f ⊔ Z) (d := d) (le_of_mul_le_mul_left (by linarith) pos)
  have zz := mul_ne_zero z z'
  obtain ⟨source, n, L, neutral, le, covers, lub, term⟩ := h _ zz (dvd_mul_right ..)
  obtain ⟨target, n', L', neutral', le', covers', lub', term'⟩ := h' _ zz (dvd_mul_left ..)
  obtain ⟨g, comm⟩ := exists_factor (π' := fun i => (A'.red (N * N') i).comp (f.out i)) (.of_forall (A.red_surjective (N * N'))) (by
    filter_upwards [A.red_eq_zero zz, A'.red_eq_zero zz] with i h k x zero
    obtain ⟨b, rfl⟩ := (h x).1 zero
    exact (k _).2 ⟨_, map_zsmul ..⟩)
  have sq : Noise.Square f Y Z _ _ g := ⟨source, target, comm⟩
  have maps : n.map g ≤ a • n' := (State.le_pull_iff.1 <| (lub _).2 fun u => State.le_pull_iff.2 ⟨(lub n).1 le_rfl u, by
    obtain ⟨u, rfl⟩ : ∃ v, a * v = u := ⟨_, mul_div_cancel₀ _ pos.ne'⟩
    rw [State.map_smul, ← mul_add, ← State.smul_smul pos.le]
    exact State.smul_le_smul le_rfl <| (State.smul_le_smul le_rfl ((covers _).map_le (covers' u) comm (layer u))).trans
      ((lub' n').1 le_rfl u)⟩).2
  have key := State.term_le_split (D := D) p γ δ (Y.isSelfPairedNoise_state (A.red (N * N'))) (Z.isSelfPairedNoise_state (A'.red (N * N'))) neutral (neutral'.smul a) (by linarith)
    (le.trans (State.smul_le_smul (by linarith) le_rfl))
    (((State.smul_le_smul le_rfl le').trans_eq (State.smul_smul pos.le)).trans (State.smul_le_smul (by linarith) le_rfl)) maps
  rw [← sq.state_pull, ← sq.state_push, ← sq.dim_pull, (source.mono Noise.pull_le).faithful.dim_state, State.term_smul pos.le,
    State.term_smul pos.le, term _ le_rfl, term _ Noise.pull_le, term' _ le_rfl, term' _ le_sup_right] at key
  linear_combination key + a * d * (W.generic I).rank.dim_pull Y Z f

theorem gain_eq_mean {ι : Type} [Fintype ι] (M : Marking X ι A) (ξ) (Y : (W.gen I).Noise A) : (W.pretheory I).gain M ξ Y =
    ∑ b, (M.primes b).family.mean fun p => (∑ γ, W.localTerm (M.mark b γ) p γ (ξ - (M.primes b).logCard) Y) / Fintype.card X.G := by
  have h (m γ δ) : Internal fun p => W.reductionLocalTerm m p γ δ Y := Internal.internal_localTerm₂ (T := W.reductions I) internal_id (internal_const _) (internal_const _)
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [localTerm]
  rw [Family.mean_div _ _, Family.mean_finset_sum _ _]
  refine congrArg (· / _) (Finset.sum_congr rfl fun γ _ => ?_)
  rw [Family.mean_sub _, Family.mean_const, Family.mean_const_mul _ _, sub_add_eq_add_sub]

@[fun_prop] theorem internal_localTerm (m : Mark A) (γ δ) (Y : (W.gen I).Noise A) : Internal fun p => W.localTerm m p γ δ Y :=
  ((internal_const _).mul (Internal.internal_localTerm₂ (T := W.reductions I) internal_id (internal_const _) (internal_const _))).sub (internal_const _)

theorem gain_split {ι : Type} [Fintype ι] {M : Marking X ι A} {M' : Marking X ι A'} {f a} {Y : (W.gen I).Noise A}
    {Z : (W.gen I).Noise A'} {ξ H H' δ} {c : I.K} {s : PrimeSet I} (maps : M.Maps M' f a) (hY : Y.FreeCarrierHeightLE ξ H) (hZ : Z.FreeCarrierHeightLE ξ H')
    (extra : 0 < c → ξ + c.log ≤ δ + s.logCard ∧ ∀ p ∈ s, ∀ b, p ∉ M.primes b) :
    ∃ H₁ H₂, (Y.pull f Z).FreeCarrierHeightLE ξ H₁ ∧ (Y.map f ⊔ Z).FreeCarrierHeightLE ξ H₂ ∧
      (W.pretheory I).gain M ξ Y + a * (W.pretheory I).gain M' (ξ + a.log) Z + H₁ + H₂ + c * (W.pretheory I).defect s δ f Y Z ≤
        (W.pretheory I).gain M ξ (Y.pull f Z) + a * (W.pretheory I).gain M' (ξ + a.log) (Y.map f ⊔ Z) + H + H' := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun v : ι × X.G =>
    (M.mark v.1 v.2).up + (M.mark v.1 v.2).down + a * ((M'.mark v.1 v.2).up + (M'.mark v.1 v.2).down) + 1
  obtain ⟨H₁, H₂, h₁, h₂, le⟩ := liouville (ι := Option ι) (·.elim s M.primes) (·.elim c fun _ => D)
    (·.elim δ fun b => ξ - (M.primes b).logCard + D.log) f hY hZ
    (fun | none, none, _, _, _, _, _ => rfl
         | none, some b, p, pos, _, k, k' | some b, none, p, _, pos, k', k => ((extra pos).2 p k b k').elim
         | some _, some _, _, _, _, k, k' => congrArg _ (M.disjoint k k'))
    fun | none, pos => (extra pos).1 | some b, _ => by simp only [Option.elim]; linarith
  refine ⟨H₁, H₂, h₁, h₂, ?_⟩
  suffices (W.pretheory I).gain M ξ Y + a * (W.pretheory I).gain M' (ξ + a.log) Z ≤
      (W.pretheory I).gain M ξ (Y.pull f Z) + a * (W.pretheory I).gain M' (ξ + a.log) (Y.map f ⊔ Z) +
      ∑ b, D * (W.pretheory I).defect (M.primes b) (ξ - (M.primes b).logCard + D.log) f Y Z by
    simp only [Fintype.sum_option, Option.elim] at le
    linarith
  simp only [gain_eq_mean, ← maps.primes, Finset.mul_sum, ← Finset.sum_add_distrib, defect_eq, add_sub_right_comm ξ]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← (M.primes b).family.mean_const ((W.generic I).rank.dim _), ← Family.mean_sub _, ← Family.mean_const_mul _ a,
    ← Family.mean_const_mul _ a, ← Family.mean_const_mul _ D, ← Family.mean_add _, ← Family.mean_add _, ← Family.mean_add _]
  refine Family.mean_mono _ fun p mem => ?_
  have := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := .univ) fun γ _ => W.localTerm_split γ (ξ - (M.primes b).logCard) Y Z maps.pos
    (fun _ _ => maps.layer (γ := γ) ((M.primes b).mem_family.1 mem)) ((lt_add_one _).trans_le (hD (b, γ)))) (Nat.cast_nonneg (Fintype.card X.G))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, add_div, mul_div_assoc, sub_div] at this
  simpa [marking₂] using this

end Ground
end FiniteCoverTheory.DivisibilityMarkings
