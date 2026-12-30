import Gln.GaussianModel.AllRanks.Values.Frames
import Gln.GaussianModel.AllRanks.Values.Determinant
import Gln.GaussianModel.AllRanks.ModeratePlaces.UnitOrders

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Place
open QuaternionForms (rks mean HasMean IsPow)

variable {Ω : Lin}

variable (Ω) in
structure Cross where
  (e x x' : Ω.Map Unit Unit)
  (a b : Fin 2 → Ω.Map Unit Unit)
  sum : ∑ j, a j * b j = 1
  mul (i j) : b i * a j = if i = j then e else 0
  left : e * x' = e
  right : x' * e = x'
  x_e : x * e = x

structure Cross.Gives (c : Cross Ω) (B : Ω.Sub Unit) (m : Ω.Map Unit Unit) : Prop where
  le : (c.x - c.x' * c.e * (c.b 0 * m * c.a 0)).range ≤ B
  sum : ∑ j, c.a j * (c.b 0 * m * c.a 0) * c.b j = m

variable [Tensor Ω]

structure Cross.IsFor (c : Cross Ω) (k : SubField Ω) (K K' : Ω.Sub Unit) : Prop where
  e : k c.e.graph
  a (j) : k (c.a j).graph
  b (j) : k (c.b j).graph
  x : c.x.range = K
  x' : c.x'.range = K'

variable {k F : SubField Ω} {β J : Type} [Countable J] {𝒰 : Ultrafilter J} {h : β → Height k F} (S : ModeratePlaces h 𝒰) {m m' : J → Auto Ω}

variable (𝒰) in
def ultralimitHom : (J → Ω.Map Unit Unit) →+* (FieldUltrapower 𝒰 Ω).Map Unit Unit :=
  .mk' ⟨⟨fun f => ultralimitMap 𝒰 f, ultralimitAuto_one⟩, fun f g => ultralimitMap_comp g f⟩ fun f g => Lin.Map.graph_injective <| by
    change (ultralimitMap 𝒰 (f + g)).graph = (ultralimitMap 𝒰 f + ultralimitMap 𝒰 g).graph
    simp only [← ultralimit_graph, Pi.add_apply, Lin.Map.add_eq, Lin.Map.pair, Lin.Map.graph_comp, Lin.Map.graph_prod,
      Lin.Map.graph_ofMat, ultralimit_relComp, ultralimit_relProd, ultralimit_relOfMat]

theorem graph_ultralimitHom (f : J → Ω.Map Unit Unit) : (ultralimitHom 𝒰 f).graph = ulim 𝒰 fun j => (f j).graph := (ultralimit_graph f).symm

theorem range_ultralimitHom (f : J → Ω.Map Unit Unit) : (ultralimitHom 𝒰 f).range = ulim 𝒰 fun j => (f j).range := by rw [ultralimit_image, ultralimit_top₂]; rfl

theorem exists_pow (b : bounded h 𝒰 (ultralimitAuto 𝒰 m).graph) (n : ℕ) : ∃ c : J → Auto Ω, (∀ j, matrixClass (c j) = matrixClass (m j) ^ n) ∧
    bounded h 𝒰 (ultralimitAuto 𝒰 c).graph ∧ ∀ (x : ValuedPoint (bounded h 𝒰)) a, x.Takes (ultralimitAuto 𝒰 m) a → ∃ d, x.Takes (ultralimitAuto 𝒰 c) d ∧ IsPow a n d := by
  induction n with
  | zero => exact ⟨1, by simp, by rw [ultralimitAuto_one]; exact Class.HasMap.one, fun x _ _ => ⟨1, by simpa using .one, .zero⟩⟩
  | succ n i =>
    obtain ⟨c, e, bc, t⟩ := i
    obtain ⟨R, r, o⟩ := HasLim.exists_on fun j => (c j).1.graph
    obtain ⟨R', r', o'⟩ := HasLim.exists_on fun j => (m j).1.graph
    obtain ⟨g, d⟩ := Site.exists_disjoint r' r
    have i := perm_graph_ultralimitAuto (𝒰 := 𝒰) g m
    have o'' (j) : On (g '' R') (Auto.copy g (m j)).1.graph := by rw [Auto.graph_copy]; sites [o' j]
    refine ⟨c * fun j => Auto.copy g (m j), fun j => by simp [matrixClass_mul_of_indep (On.indep (o j) (o'' j) d), e, pow_succ], ?_, fun x a k => ?_⟩ <;> rw [ultralimitAuto_mul]
    · exact Class.HasMap.comp bc (by rw [Class.HasMap, ← i]; exact (bounded h 𝒰).perm_mem g b)
    obtain ⟨z, t, p⟩ := t x a k
    refine ⟨_, t.mul (k.copy i), p.succ g ?_⟩
    rw [← t.val_eq, ← (k.copy i).val_eq]
    exact x.val_apart (by simpa only [graph_ultralimitAuto] using On.indep (on_ultralimit (.of_forall o)) (on_ultralimit (.of_forall o'')) d)

variable [Complete Ω] [IsRich Ω]

theorem ae_hasMean (s : sized 𝒰 h (ultralimitAuto 𝒰 m).graph) : ∀ᵐ x ∂S.μ, HasMean ((S.place x).val (ultralimitAuto 𝒰 m)) := by
  filter_upwards [ae_pole S s, ae_pole S (graph_ultralimitAuto_inv m ▸ (sized 𝒰 h).relSymm s), S.ae_inverse (sized_le s)] with x a b c
  exact ⟨by rw [QuaternionForms.len_eq_pole (Ring.mul_inverse_cancel _ c.1), ← c.2.val_eq]; exact b.2, a.2⟩

variable (h) in
def Near (m m' : Auto Ω) (X : InvertibleMatrixClass Ω) (a n : ℕ) (ε : ℝ) : Prop := ∀ b, (h b).matrixSizes (matrixClass (m ^ a * m'⁻¹ ^ a) ^ n / X ^ (a * n)) (ε * (a * n)) ε

theorem ae_order_le {X : J → InvertibleMatrixClass Ω} (x : IsBoundedSelfAgreeing h 𝒰 X) (f : ∀ j, F (m j).1.graph) (f' : ∀ j, F (m' j).1.graph) (s : sized 𝒰 h (ultralimitAuto 𝒰 m).graph)
    (s' : sized 𝒰 h (ultralimitAuto 𝒰 m').graph) (near : ∀ N : ℕ, ∃ n ≥ N, ∃ a > 0, ∀ᶠ j in 𝒰, Near h (m j) (m' j) (X j) a n (2⁻¹ ^ N)) :
    ∀ᵐ x ∂S.μ, S.order X x ≤ mean ((S.place x).val (ultralimitAuto 𝒰 m)) - mean ((S.place x).val (ultralimitAuto 𝒰 m')) := by
  suffices ∀ η > 0, ∀ᵐ x ∂S.μ, S.order X x - η ≤ mean ((S.place x).val (ultralimitAuto 𝒰 m)) - mean ((S.place x).val (ultralimitAuto 𝒰 m')) from
    (ae_all_iff.2 fun N : ℕ => this (1 / (N + 1)) (by positivity)).mono fun x =>
      le_of_tendsto' (by simpa only [sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (S.order X x))
  intro η q
  obtain ⟨δ, p, C, C0, M⟩ := S.markov_order one_half_pos
  obtain ⟨N₀, l⟩ := exists_pow_lt_of_lt_one p two_inv_lt_one
  choose n big a pos near using fun N => near (N + N₀ + 1)
  have pow (m : J → Auto Ω) (a : ℕ) : ultralimitAuto 𝒰 (m ^ a) = ultralimitAuto 𝒰 m ^ a := by induction a <;> simp [pow_succ, ultralimitAuto_mul, *]
  have inv {m : J → Auto Ω} (b : bounded h 𝒰 (ultralimitAuto 𝒰 m).graph) : bounded h 𝒰 (ultralimitAuto 𝒰 m⁻¹).graph := graph_ultralimitAuto_inv m ▸ (bounded h 𝒰).relSymm b
  choose c e b t using fun N => exists_pow (h := h) (𝒰 := 𝒰) (m := m' ^ a N * m⁻¹ ^ a N) (by
    rw [ultralimitAuto_mul, pow, pow]; exact ((bounded h 𝒰).subring Unit).mul_mem (pow_mem (sized_le s') _) (pow_mem (inv (sized_le s)) _)) (n N)
  have bound (N) := (M _ (c N)⁻¹ (2⁻¹ ^ N * (a N * n N)) (η * (a N * n N)) (x.pow (a N * n N))
    (fun j => Auto.inv_mem (InvertibleMatrixClass.over_matrixClass_iff.1 (e N j ▸ (InvertibleMatrixClass.over_matrixClass_iff.2 (Auto.mul_mem (Auto.pow_mem (f' j) _) (Auto.pow_mem (Auto.inv_mem (f j)) _))).pow _)))
    (inv (b N)) (fun b => (near N).mono fun j z => by
      rw [Pi.inv_apply, matrixClass_inv, e, ← inv_pow, ← matrixClass_inv]
      refine Sizes.mono _ (by simpa [-matrixClass_inv] using z b) ?_ (le_trans ?_ l.le) <;> simp only [inv_pow] <;> gcongr <;> first | omega | simp)
    (by have := pos N; have : 0 < n N := Nat.zero_lt_of_lt (big N); positivity)).trans_eq (c := .ofReal (C / η * 2⁻¹ ^ N))
      (by have := pos N; have : 0 < n N := Nat.zero_lt_of_lt (big N); congr 1; field_simp)
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top ((summable_geometric_of_lt_one (by simp) two_inv_lt_one).mul_left _).tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum bound)), ae_all_iff.2 (S.order_pow x), ae_all_iff.2 fun N => S.ae_finite (inv (b N)), ae_hasMean S s, ae_hasMean S s',
    S.ae_inverse (sized_le s), S.ae_finite (sized_le s')] with x out ord fin u u' i i'
  by_contra! lt
  obtain ⟨N, out, r⟩ := (out.and ((tendsto_atTop_mono (fun N => by have := big N; omega : ∀ N, N ≤ n N) tendsto_id).eventually
    (eventually_rks_lt u' u.inverse (s := η - S.order X x) (by rw [QuaternionForms.mean_inverse i.1]; linarith) one_half_pos))).exists
  have tp {f b} (t : (S.place x).Takes f b) (a : ℕ) : (S.place x).Takes (f ^ a) (b ^ a) := by
    induction a with | zero => simpa using .one | succ a i => simpa only [pow_succ] using i.mul t
  obtain ⟨d, t, p⟩ := t N _ _ (by rw [ultralimitAuto_mul, pow, pow]; exact (tp i'.takes _).mul (tp i.2 _))
  have := QuaternionForms.rks_mul_le (a N * n N * S.order X x - η * (a N * n N)) (a N * n N * (η - S.order X x)) ((S.place x).val (ultralimitAuto 𝒰 (c N)⁻¹)) d
  rw [← ((fin N).takes.mul t).val_eq, ← ultralimitAuto_mul, inv_mul_cancel, ultralimitAuto_one, ValuedPoint.val_one, QuaternionForms.rks_one, ite_eq_left (by linarith)] at this
  exact out (by rw [ord, Nat.cast_mul]; linarith [r _ (pos N) d p])

theorem ae_cross {c : J → Cross Ω} {K K' : J → Ω.Sub Unit} (i : ∀ j, (c j).IsFor k (K j) (K' j)) (r : rk (ulim 𝒰 K) = 2⁻¹) (r' : rk (ulim 𝒰 K') = 2⁻¹)
    (s : bounded h 𝒰 (ulim 𝒰 fun j => (c j).x.graph)) (s' : sized 𝒰 h (ulim 𝒰 fun j => (c j).x'.graph)) :
    ∀ᵐ x ∂S.μ, ∃ κ, ∀ (B : J → Ω.Sub Unit) (m : J → Auto Ω) μ, bounded h 𝒰 (ulim 𝒰 B) → rk (ulim 𝒰 B) = 2⁻¹ → (∀ j, (c j).Gives (B j) (m j)) →
      (S.place x).Takes (ultralimitAuto 𝒰 m) μ → HasMean μ → ∀ w w', excess 0 ((S.place x).point (ulim 𝒰 B)) ((S.place x).point (ulim 𝒰 K)) = w →
      excess 0 ((S.place x).point (ulim 𝒰 B)) ((S.place x).point (ulim 𝒰 K')) = w' → w ≠ ⊤ → w' ≠ ⊤ → 2 * (w.toReal - w'.toReal) = mean μ + κ := by
  rw [← graph_ultralimitHom] at s s'
  have range {f : J → Ω.Map Unit Unit} {K : J → Ω.Sub Unit} (b : bounded h 𝒰 (ultralimitHom 𝒰 f).graph) (e : ∀ j, (f j).range = K j) :
      ∀ᵐ x ∂S.μ, ‖(S.place x).val (ultralimitHom 𝒰 f)‖ = rk (ulim 𝒰 K) ∧ (S.place x).point (ulim 𝒰 K) = ran ((S.place x).val (ultralimitHom 𝒰 f)) := by
    filter_upwards [S.ae_finite b, S.ae_rank b] with x t r
    have m := Class.HasMap.image b (bounded h 𝒰).top
    rw [← funext e, ← range_ultralimitHom]
    rw [← relImage_top] at r
    exact ⟨r, (S.place x).point.eq_of_ge m (t.takes.ran_le_of_range m le_rfl) (by rw [rk_ran, r]; rfl)⟩
  filter_upwards [S.ae_finite s, ae_pole S s', range s fun j => (i j).x, range (sized_le s') fun j => (i j).x'] with x tx ⟨tx', pole⟩ ⟨n, R⟩ ⟨n', R'⟩
  have const {f : J → Ω.Map Unit Unit} (m : ∀ j, k (f j).graph) := (S.const x (f := ultralimitHom 𝒰 f) (graph_ultralimitHom f ▸ SubField.uprod_ultralimit (.of_forall m))).imp_left (·.takes)
  obtain ⟨te, e0⟩ := const fun j => (i j).e
  choose ta a0 using fun t => const fun j => (i j).a t
  choose tb b0 using fun t => const fun j => (i j).b t
  have eq {f g a b} (t : (S.place x).Takes f a) (u : (S.place x).Takes g b) (e : f = g) : a = b := t.val_eq.symm.trans (e ▸ u.val_eq)
  have left := eq (te.mul tx') te (by rw [← map_mul]; exact congrArg _ (funext fun j => (c j).left))
  have right := eq (tx'.mul te) tx' (by rw [← map_mul]; exact congrArg _ (funext fun j => (c j).right))
  have half := ((left ▸ Laurent.rank_mul_le_right ..).antisymm (right ▸ Laurent.rank_mul_le_right ..)).trans (n'.trans r')
  obtain ⟨κ, H⟩ := exists_mean_eq (n := 2) ⟨a0, b0, by
      rw [Fin.sum_univ_two]
      refine eq (((ta 0).mul (tb 0)).add ((ta 1).mul (tb 1))) .one ?_
      simp only [← map_mul, ← map_add, ← (ultralimitHom 𝒰).map_one]; exact congrArg _ (funext fun j => by simpa using (c j).sum), fun p q => by
      have t := (tb p).mul (ta q)
      rw [← map_mul, show (fun j => (c j).b p) * (fun j => (c j).a q) = _ from funext fun j => (c j).mul p q] at t
      split_ifs at t ⊢; exacts [eq t te rfl, eq t .zero (map_zero _)], by simp [half]⟩ e0 (by nth_rw 1 [← left]; rw [mul_assoc, right, left])
    (n.trans (r.trans half.symm)) (n'.trans (r'.trans half.symm)) pole left
  refine ⟨κ, ?_⟩
  rintro B m μ bB rB g (t : (S.place x).Takes (ultralimitHom 𝒰 fun j => (m j).1) μ) hm _ _ rfl rfl f f'
  have u := ((tb 0).mul t).mul (ta 0)
  have sum := eq ((((ta 0).mul u).mul (tb 0)).add (((ta 1).mul u).mul (tb 1))) t
    (by simp only [← map_mul, ← map_add]; exact congrArg _ (funext fun j => by simpa using (g j).sum))
  have := H _ _ (by rw [(S.place x).point.rk_eq bB, rB, half]; norm_num) (R ▸ f) (R' ▸ f') ((tx.takes.sub ((tx'.mul te).mul u)).ran_le_of_range bB
    (by simp only [← map_mul, ← map_sub, range_ultralimitHom]; exact ultralimit_mono₄ (.of_forall fun j => (g j).le)))
  rw [Fin.sum_univ_two, sum, ← R, ← R'] at this
  exact this hm

end Grand.Value
