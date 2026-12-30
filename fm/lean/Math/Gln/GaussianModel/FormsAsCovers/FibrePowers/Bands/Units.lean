import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.CurveToSquare
import Gln.GaussianModel.AllRanks.Twisted.Basic
import Gln.GaussianModel.AllRanks.Volume.Units
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Square
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Grand
variable {L L' Ω Ω' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Tensor Ω'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z}
  {R : Realisation N L'} {ι : Type} [Finite ι] {θ θ' : Z → ℝ} {s t δ ε : ℝ}

local notation "𝔽" => CoverField.of N

variable (N) in
theorem exists_central (t : ℝ) : ∃ z, Z.pos z = t ∧ (∀ u, Commute z u) ∧ ∀ {κ : Type} [Finite κ] {X : L.Sub κ}, N.field X → N.act z X = frob L t X := by
  obtain ⟨le, z, pos, act⟩ := exists_act_frob N t
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := (closedFlow L).isClosure.1
  obtain ⟨f, -, onto, e⟩ := N.galExt.exists_onto E ((SitedFieldEmbedding.id L).toPartialFieldEmb N.field) (fun _ _ _ _ => .rfl) (by rintro _ _ _ ⟨X, m, rfl⟩; exact le m)
  refine ⟨z, pos, fun u => Z.real_mul_phase u ▸ Commute.mul_right (Z.real_comm _ _).symm ?_, act⟩
  obtain ⟨g, k⟩ := onto ⟨_, Z.pos_phase u⟩
  replace e {κ : Type} [Finite κ] {X : L.Sub κ} (m : N.field X) : E g X = N.act (Z.phase u) X := (e g m).trans (by rw [k]; rfl)
  refine mul_inv_eq_one.1 (N.faithful _ (by simp) fun κ _ X m => ?_)
  have c := (closedFlow L).central (E g) (fun _ _ _ n => (E.fixed_iff.1 ((thetaCode L).constants_le n)).2 g) (by rintro _ _ _ ⟨X, m, rfl⟩; exact E.mem g m) t (le m)
  rw [e m, ← act m, ← act (N.act.mem _ m), e (N.act.mem _ m), ← N.act.mul_apply _ _ m, ← N.act.mul_apply _ _ m] at c
  rw [N.act.mul_apply _ _ m, ← c, ← N.act.mul_apply _ _ m, mul_inv_cancel, N.act.one_apply m]

theorem exists_perm_off {S : Set Site} {X : Ω.Sub ι} (c : S.Countable) (o : On Sᶜ X) (Y : Ω.Sub ι) : ∃ g, perm g X = X ∧ On Sᶜ (perm g Y) := by
  obtain ⟨T, sub, t, fix⟩ := o
  obtain ⟨U, u, o⟩ := GaussianFoundations.exists_on Y
  obtain ⟨g, e, d⟩ := GaussianFoundations.exists_copy t (u.mono Set.sdiff_subset) c Set.disjoint_sdiff_right
  refine ⟨g, fix g e, On.mono (On.image o g) ?_⟩
  rintro _ ⟨x, m, rfl⟩
  by_cases h : x ∈ T
  exacts [(e x h).symm ▸ sub h, d.subset_compl_left ⟨x, ⟨m, h⟩, rfl⟩]

theorem emb_div (σ : SitedFieldEmbedding Ω Ω') (X Y : InvertibleMatrixClass Ω) : InvertibleMatrixClass.emb σ (X / Y) = InvertibleMatrixClass.emb σ X / InvertibleMatrixClass.emb σ Y := by
  obtain ⟨a, rfl⟩ := Y.exists_rep
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, ← matrixClass_inv, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, map_inv, matrixClass_inv]

theorem map_ratio (σ : SitedFieldEmbedding Ω Ω') (K : Ω.Sub ι) (Φ Ψ) : σ (ratio K Φ Ψ) = ratio (σ K) (σ Φ) (σ Ψ) := by simp [ratio]

def Completes (X : InvertibleMatrixClass Ω) (B : Ω.Sub (Unit ⊕ Unit)) : Prop := ∃ a, matrixClass a = X ∧ exc B a.1.graph ≤ rk (B.comap .inl) + rk (B.comap .inr)

theorem Completes.emb {X : InvertibleMatrixClass Ω} {B} (h : Completes X B) (σ : SitedFieldEmbedding Ω Ω') : Completes (InvertibleMatrixClass.emb σ X) (σ B) := by
  obtain ⟨a, rfl, l⟩ := h
  exact ⟨_, (InvertibleMatrixClass.emb_matrixClass σ a).symm, by rwa [Auto.graph_hom, ← Hom.map_comap, ← Hom.map_comap, Emb.rk_eq, Emb.rk_eq, Emb.excess_hom_eq]⟩

theorem Completes.near {X : InvertibleMatrixClass Ω} {B} (h : Completes X B) (n : NearIso B ε) : ∃ a, matrixClass a = X ∧ dist B a.1.graph ≤ 5 * ε :=
  h.imp fun a h => ⟨h.1, by rw [dist_eq_two_mul_excess, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one]; linarith [h.2, n.1, n.2.1, n.2.2]⟩

namespace Eqn
variable (e : Eqn R.curve) (p : Copy L' L)

def copy (z z' : Z) (p : Copy L' L) : (𝔽).Sq.Sub (Unit ⊕ Unit) :=
  ratio ((𝔽).leg₁ (back N p (R.curve.tr z (e.K₁.pow _))) ⊔ (𝔽).leg₂ (back N p (R.curve.tr z' (e.K₂.pow _)))) ((𝔽).leg₁ (back N p e.Φ)) ((𝔽).leg₁ (back N p e.Ψ))

theorem exists_matrix : ∃ X, Completes X (e.copy 1 1 p) :=
  let ⟨a, _, _, l⟩ := Twisted.exists_extends (R := e.copy 1 1 p) (k := ⊤) (Volume.Exact.hasProducts (𝔽).sqConsts le_top).rich trivial Set.countable_empty (by simp); ⟨_, a, rfl, l⟩

def matrix : InvertibleMatrixClass (𝔽).Sq := (e.exists_matrix p).choose

theorem completes : Completes (e.matrix p) (e.copy 1 1 p) := (e.exists_matrix p).choose_spec

theorem tied (z z') : ∃ s, Tied R (e.slice z z') (e.copy z z') s :=
  have a : R.curve.Alg (e.K₁.pow (Fin e.n)) := Class.pow _ e.mem₁.1
  ⟨_, (Tied.const e.const.2).relComp ((((Tied.left (R.curve.alg_tr z a) (Tied.bundle_translate_and_height a (Class.pow _ e.mem₁.2) z).1).sup
    (.right (R.curve.alg_tr z' (Class.pow _ e.mem₂.1)))).comap _).relComp (Tied.const e.const.1).relSymm)⟩

theorem swap_copy : ∀ᶠ p in R.ext.copies, (𝔽).swap (e.copy 1 1 p) = e.swap.copy 1 1 p := by
  filter_upwards [back_const R e.const.1, back_const R e.const.2] with p ⟨_, a⟩ ⟨_, b⟩
  have k {X : (𝔽).lin.Sub (Fin e.n ⊕ Unit)} {Y} (a : (𝔽).const Y = X) : (𝔽).leg₂ X = (𝔽).leg₁ X := by simp [← a]
  simp only [copy, map_ratio, Hom.map_sup, CoverField.swap_leg₁, CoverField.swap_leg₂, k a, k b]
  rw [sup_comm]; rfl

theorem flows_copy {z} (h : ∀ {κ : Type} [Finite κ] {X : L.Sub κ}, N.field X → N.act z X = frob L t X) :
    ∀ᶠ p in R.ext.copies, (𝔽).flows t t (e.copy 1 1 p) = e.copy z z p := by
  have k {X : L'.Sub (Fin e.n)} (x : R.curve.Alg X) : ∀ᶠ p in R.ext.copies, (𝔽).flow t (back N p X) = back N p (R.curve.tr z X) := by
    filter_upwards [incl_back R x, incl_back R (R.curve.alg_tr z x), R.eventually_tr x z] with p a b c
    exact (𝔽).incl.eq_iff.1 (by rw [CoverField.incl_flow, ← h (X := (𝔽).incl (back N p X)) (N.field.incl_mem _), a.2, b.2, c])
  filter_upwards [back_const R e.const.1, back_const R e.const.2, k (Class.pow _ e.mem₁.1), k (Class.pow _ e.mem₂.1)] with p ⟨_, a⟩ ⟨_, b⟩ c d
  simp only [copy, map_ratio, ← a, ← b, Hom.map_sup, CoverField.flows_leg₁, CoverField.flows_leg₂, CoverField.leg₁_const, CoverField.flows_const, R.curve.tr_one, c, d]

theorem size_copy : ∀ᶠ p in R.ext.copies, HasSize ((𝔽).sight (e.copy 1 1 p)) e.degree 0 := by
  obtain ⟨S, o, o'⟩ := e.indep
  have k {X : L'.Sub Unit} (x : R.curve.Alg X) : ∀ᶠ p in R.ext.copies, back N p (X.pow (Fin e.n)) = (back N p X).pow _ := by
    filter_upwards [incl_back R x, incl_back R (X := X.pow (Fin e.n)) (Class.pow _ x)] with p a b
    exact (𝔽).incl.eq_iff.1 (by rw [Lax.map_pow, a.2, b.2]; exact p.emb.map_pow a.1)
  filter_upwards [(Tied.const (R := R) e.const.1).size, (Tied.const (R := R) e.const.2).size, (Tied.left (R := R) e.mem₁.1 e.mem₁.2).size, k e.mem₁.1, k e.mem₂.1,
    on_back R e.mem₁.1 o, on_back R e.mem₂.1 o', incl_back R e.mem₂.1] with p a b c e₁ e₂ o o' d
  rw [hasSize_zero] at c
  have n : Neutral ((𝔽).sight ((𝔽).leg₂ (back N p e.K₂))) := (𝔽).sight_leg₂ (back N p e.K₂) ▸ (𝔽).neutral_frozen _
  have h : HasSize (((𝔽).sight ((𝔽).leg₁ (back N p e.K₁)) ⊔ (𝔽).sight ((𝔽).leg₂ (back N p e.K₂))).pow (Fin e.n)) e.degree 0 := by
    refine .of_height_le₂ (Class.pow _ (Bdl.sup c.1 n.1)) ?_
    rw [ht_pow (Bdl.sup c.1 n.1), Indep.ht_sup ⟨S, (𝔽).sight.on ((𝔽).leg₁.on o), (𝔽).sight.on ((𝔽).leg₂.on o')⟩ c.1 n.1, n.2, mul_zero, add_zero, Emb.rk_eq, Emb.rk_eq,
      ← (𝔽).incl.rk_eq, d.2, p.emb.rk_eq d.1, Nat.card_fin]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c.2 (sub_nonneg.2 (rk_le_one _))) (Nat.cast_nonneg _)
  simp only [copy, map_ratio, R.curve.tr_one, e₁, e₂, Lax.map_pow, Hom.map_sup]
  rw [← pow_sup]
  exact (b.relComp ((h.comap _).relComp a.relSymm)).mono (by simp) (by simp)
end Eqn

variable (R) in
def Stands (X : Copy L' L → InvertibleMatrixClass (𝔽).Sq) (θ : Z → ℝ) (ε : ℝ) : Prop := ∃ A B s, Tied R A B s ∧
  (∀ᶠ y : R.curve.Point in R.curve.generic, HasDiv (y.graph θ) (A y) ε) ∧ ∀ᶠ p in R.ext.copies, ∃ a, matrixClass a = X p ∧ dist (B p) a.1.graph ≤ ε

variable {X Y : Copy L' L → InvertibleMatrixClass (CoverField.of N).Sq}

theorem Eqn.Cuts.nearIso {e : Eqn R.curve} (c : e.Cuts θ ε) (z z') : 0 ≤ ε ∧ ∀ᶠ p in R.ext.copies, NearIso (e.copy z z' p) ε :=
  ⟨(rk_nonneg _).trans (c z z').exists.choose_spec.1.2.1, (e.tied z z').choose_spec.nearIso ((c z z').mono fun _ h => h.1)⟩

theorem Eqn.Cuts.stands {e : Eqn R.curve} (c : e.Cuts θ ε) (x : ∀ᶠ p in R.ext.copies, Completes (X p) (e.copy 1 1 p)) (q : 0 < t) :
    Stands R (fun p => InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) (X p)) (t • θ) ((5 + t) * ε) := by
  obtain ⟨z, pos, comm, act⟩ := exists_central N t.log
  obtain ⟨ε0, n⟩ := c.nearIso z z
  have exp : Z.exp z = t := by rw [Flow.exp, pos, Real.exp_log q]
  have same : carry z z θ = t • θ := funext fun u => by rw [carry_apply, exp, ← mul_assoc, (comm u).mul_inv_cancel]; rfl
  refine ⟨_, _, _, (e.tied z z).choose_spec, (c z z).mono fun y h => same ▸ h.2.mono (by rw [exp]; linarith), ?_⟩
  filter_upwards [x, n, e.flows_copy act] with p x n f
  exact ((x.emb ((𝔽).flows t.log t.log)).near (f ▸ n)).imp fun _ h => ⟨h.1, f ▸ h.2.trans (by linarith [mul_nonneg q.le ε0])⟩

namespace Stands
theorem mono (h : Stands R X θ δ) (l : δ ≤ ε) : Stands R X θ ε :=
  let ⟨A, B, s, t, a, b⟩ := h; ⟨A, B, s, t, a.mono fun _ h => h.mono l, b.mono fun _ h => h.imp fun _ h => ⟨h.1, h.2.trans l⟩⟩

theorem inv (h : Stands R X θ δ) : Stands R (fun p => (X p)⁻¹) (-θ) δ := by
  obtain ⟨A, B, s, t, a, b⟩ := h
  refine ⟨_, _, s, t.relSymm, a.mono fun y h => ?_, b.mono fun p ⟨a, e, l⟩ => ⟨a⁻¹, by simp [e], Auto.graph_inv a ▸ (dist_comap_le ..).trans l⟩⟩
  rw [← neg_one_smul ℝ, y.graph_smul, neg_one_smul]; exact h.relSymm

theorem mul (h : Stands R X θ δ) (k : Stands R Y θ' ε) : Stands R (fun p => X p * Y p) (θ + θ') (δ + ε) := by
  obtain ⟨A, B, s, t, a, b⟩ := h
  obtain ⟨A', B', s', t', a', b'⟩ := k
  obtain ⟨S, c, -, o⟩ := t.exists_on
  obtain ⟨T, c', -, o'⟩ := t'.exists_on
  obtain ⟨g, -, d⟩ := GaussianFoundations.exists_copy Set.countable_empty c' c (by simp)
  refine ⟨_, _, _, t.relComp (t'.perm g), ?_, ?_⟩
  · filter_upwards [a, a'] with y u v using y.graph_add ▸ u.relComp (v.perm g)
  filter_upwards [b, b', o, o'] with p ⟨u, e, l⟩ ⟨v, e', l'⟩ o o'
  obtain ⟨i, fix, off⟩ := exists_perm_off (c'.image g) (On.mono o d.subset_compl_right) u.1.graph
  obtain ⟨U, sub, cU, oU⟩ := On.exists_countable off
  obtain ⟨j, fix', off'⟩ := exists_perm_off cU (On.mono (On.image o' g) (Set.subset_compl_comm.1 sub)) (perm g v.1.graph)
  refine ⟨Auto.copy i u * Auto.copy j (Auto.copy g v), ?_, ?_⟩
  · rw [matrixClass_mul_of_indep (by simp only [Auto.graph_copy]; exact ⟨U, oU, off'⟩)]; simp [e, e']
  · rw [Auto.graph_mul, ← fix, ← fix']
    exact (dist_relComp ..).trans (add_le_add (by rwa [Auto.graph_copy, Emb.dist_eq]) (by rwa [Auto.graph_copy, Auto.graph_copy, Emb.dist_eq, Emb.dist_eq]))

theorem div (h : Stands R X θ δ) (k : Stands R Y θ ε) : Stands R (fun p => X p / Y p) 0 (δ + ε) := by simpa [div_eq_mul_inv] using h.mul k.inv

theorem small (rich : (consts R.curve).Rich) {J : Type*} [Countable J] (X : J → Copy L' L → InvertibleMatrixClass (𝔽).Sq) :
    ∀ᶠ p in R.ext.copies, ∀ ε > 0, ∃ δ > 0, ∀ j, Stands R (X j) 0 δ → (𝔽).height₁.matrixSizes (X j p) ε ε := by
  have key (j) {η : ℝ} (q : 0 < η) (l : η ≤ 1) : ∀ᶠ p in R.ext.copies, Stands R (X j) 0 (η * η) → (𝔽).height₁.matrixSizes (X j p) (21 * η) (21 * η) := by
    refine eventually_imp_distrib_left.2 fun ⟨A, B, s, t, a, b⟩ => ?_
    filter_upwards [t.tilt rich q l (a.mono fun y h => HasDiv.ht_le (y.graph_zero ▸ h)), b] with p h ⟨u, e, d⟩
    exact e ▸ (Maass.Height.matrixSizes_matrixClass_iff _).2 ⟨trivial, ((hasSize_tiltHt one_pos h).move (((𝔽).sight.dist_eq ..).trans_le d)).mono (by linarith)
      (by linarith [mul_le_of_le_one_left q.le l])⟩
  filter_upwards [eventually_countable_forall.2 fun j => eventually_countable_forall.2 fun n : ℕ => key j (Nat.one_div_pos_of_nat (n := n))
    (div_le_one_of_le₀ (by simp) (by positivity))] with p h ε e
  obtain ⟨n, l⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 21)
  exact ⟨_, by positivity, fun j k => Sizes.mono _ (h j n k) (by linarith) (by linarith)⟩
end Stands

structure Obeys {J : Type*} (h : Maass.Height (𝔽).sqConsts ⊤) (C : J → (Z → ℝ) → ℝ → Prop) (d : J → ℝ) (X : J → InvertibleMatrixClass (𝔽).Sq) : Prop where
  size : ∀ ε > 0, ∃ δ > 0, ∀ i θ, C i θ δ → h.matrixSizes (X i) (d i) ε
  mul : ∀ ε > 0, ∃ δ > 0, ∀ i j k θ θ', C i (θ + θ') δ → C j θ δ → C k θ' δ → h.matrixSizes (X i / (X j * X k)) ε ε
  flow (t : ℚ) : 0 < t → ∀ ε > 0, ∃ δ > 0, ∀ i j θ, C i ((t : ℝ) • θ) δ → C j θ δ → h.matrixSizes (X i / InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) (X j)) ε ε

theorem emb_one (X : InvertibleMatrixClass (𝔽).Sq) : InvertibleMatrixClass.emb ((𝔽).sqScaling.emb 1) X = X := by
  obtain ⟨a, rfl⟩ := X.exists_rep; exact InvertibleMatrixClass.emb_eq _ ((𝔽).sqScaling.emb_one _)

theorem obeys_first (rich : (consts R.curve).Rich) {J : Type*} [Countable J] (e : J → Eqn R.curve) {X : J → Copy L' L → InvertibleMatrixClass (𝔽).Sq}
    (x : ∀ j, ∀ᶠ p in R.ext.copies, Completes (X j p) ((e j).copy 1 1 p)) : ∀ᶠ p in R.ext.copies, Obeys (𝔽).height₁ (fun j => (e j).Cuts) (fun j => (e j).degree) (X · p) := by
  have one {j θ δ} (c : (e j).Cuts θ δ) : Stands R (X j) θ ((5 + 1) * δ) := by simpa only [emb_one, one_smul] using c.stands (x j) one_pos
  have size (j) (n : ℕ) : ∀ᶠ p in R.ext.copies, (∃ θ, (e j).Cuts θ (1 / (n + 1))) → (𝔽).height₁.matrixSizes (X j p) (e j).degree (0 + 5 * (1 / (n + 1))) := by
    refine eventually_imp_distrib_left.2 fun ⟨θ, c⟩ => ?_
    filter_upwards [x j, (c.nearIso 1 1).2, (e j).size_copy] with p x n s
    obtain ⟨a, e, d⟩ := x.near n
    exact e ▸ (Maass.Height.matrixSizes_matrixClass_iff _).2 ⟨trivial, s.move (((𝔽).sight.dist_eq ..).trans_le d)⟩
  filter_upwards [eventually_countable_forall.2 fun j => eventually_countable_forall.2 (size j), Stands.small rich fun (j : J × J × J) p => X j.1 p / (X j.2.1 p * X j.2.2 p),
    Stands.small rich fun (j : ℚ × J × J) p => X j.2.1 p / InvertibleMatrixClass.emb ((𝔽).sqScaling.emb j.1) (X j.2.2 p)] with p a b c
  refine ⟨fun ε q => ?_, fun ε q => ?_, fun t z ε q => ?_⟩
  · obtain ⟨n, l⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 5)
    exact ⟨_, by positivity, fun j θ k => Sizes.mono _ (a j n ⟨θ, k⟩) le_rfl (by linarith)⟩
  · obtain ⟨δ, q, h⟩ := b ε q
    exact ⟨δ / 18, by positivity, fun i j k θ θ' u v w => h (i, j, k) (((one u).div ((one v).mul (one w))).mono (by linarith))⟩
  · obtain ⟨δ, q, h⟩ := c ε q
    obtain ⟨η, q, l⟩ := exists_pos_mul_lt q (11 + t)
    exact ⟨η, q, fun i j θ u v => h (t, i, j) (((one u).div (v.stands (x j) (Rat.cast_pos.2 z))).mono (by linarith))⟩

def Eqn.IsFor (e : Eqn R.curve) (θ : Z → ℝ) (ε : ℝ) : Prop := e.Cuts θ ε ∧ e.swap.Cuts (Z.adj θ) ε

theorem obeys (rich : (consts R.curve).Rich) {J : Type*} [Countable J] (e : J → Eqn R.curve) : ∀ᶠ p in R.ext.copies, ∀ h ∈ (𝔽).sqSizes,
    Obeys h (fun j => (e j).IsFor) (fun j => max (e j).degree (e j).swap.degree) fun j => (e j).matrix p := by
  have two {X : InvertibleMatrixClass (𝔽).Sq} {s δ} (h : (𝔽).height₁.matrixSizes (InvertibleMatrixClass.emb (𝔽).swap X) s δ) : (𝔽).height₂.matrixSizes X s δ := by
    obtain ⟨a, rfl⟩ := X.exists_rep
    rw [InvertibleMatrixClass.emb_matrixClass, Maass.Height.matrixSizes_matrixClass_iff, Auto.graph_hom] at h
    exact (Maass.Height.matrixSizes_matrixClass_iff _).2 h
  have comm (t) (X : InvertibleMatrixClass (𝔽).Sq) : InvertibleMatrixClass.emb (𝔽).swap (InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) X) = InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) (InvertibleMatrixClass.emb (𝔽).swap X) := by
    obtain ⟨a, rfl⟩ := X.exists_rep
    simp only [InvertibleMatrixClass.emb_matrixClass]; congr 1; rw [← Auto.graph_inj]; simp only [Auto.graph_hom]; exact (𝔽).swap_flows ..
  filter_upwards [obeys_first rich e fun j => .of_forall (e j).completes, obeys_first rich (fun j => (e j).swap) (X := fun j p => InvertibleMatrixClass.emb (𝔽).swap ((e j).matrix p))
    fun j => (e j).swap_copy.mono fun p k => k ▸ ((e j).completes p).emb _] with p a b
  refine (𝔽).forall_sqSizes.2 ⟨⟨fun ε q => ?_, fun ε q => ?_, fun t z ε q => ?_⟩, fun ε q => ?_, fun ε q => ?_, fun t z ε q => ?_⟩
  · exact (a.size ε q).imp fun _ h => ⟨h.1, fun i θ c => Sizes.mono _ (h.2 i θ c.1) (le_max_left ..) le_rfl⟩
  · exact (a.mul ε q).imp fun _ h => ⟨h.1, fun i j k θ θ' u v w => h.2 i j k θ θ' u.1 v.1 w.1⟩
  · exact (a.flow t z ε q).imp fun _ h => ⟨h.1, fun i j θ u v => h.2 i j θ u.1 v.1⟩
  · exact (b.size ε q).imp fun _ h => ⟨h.1, fun i θ c => Sizes.mono _ (two (h.2 i _ c.2)) (le_max_right ..) le_rfl⟩
  · exact (b.mul ε q).imp fun _ h => ⟨h.1, fun i j k θ θ' u v w => two (by rw [emb_div, map_mul]; exact h.2 i j k _ _ (Rules.adj_add ▸ u.2) v.2 w.2)⟩
  · exact (b.flow t z ε q).imp fun _ h => ⟨h.1, fun i j θ u v => two (by rw [emb_div, comm]; exact h.2 i j _ (Rules.adj_smul ▸ u.2) v.2)⟩

theorem Obeys.isUnits {J : Type*} {C d} {X : J → InvertibleMatrixClass (𝔽).Sq} (o : ∀ h ∈ (𝔽).sqSizes, Obeys h C d X) {I E : Type} [AddCommGroup E] [Module ℚ E] {𝒰 : Ultrafilter I}
    (θ : E →+ Z → ℝ) {j : E → I → J} (near : ∀ ψ, ∀ δ > 0, ∀ᶠ n in 𝒰, C (j ψ n) (θ ψ) δ) (bounded : ∀ ψ, ∃ s, ∀ᶠ n in 𝒰, d (j ψ n) ≤ s) :
    Volume.IsUnits (𝔽).sqScaling (𝔽).sqSizes 𝒰 (fun ψ n => X (j ψ n)) ∧
      ∀ h ∈ (𝔽).sqSizes, ∀ ψ, h.matrixSizes.Agree (𝒰.toFilter ×ˢ 𝒰.toFilter) (X <| j ψ ·.1) (X <| j ψ ·.2) := by
  refine ⟨⟨fun {h} m ψ => (bounded ψ).imp fun s b ε q => ?_, fun {h} m ψ χ ε q => ?_, fun {h} m ψ t z ε q => ?_⟩, fun h m ψ ε q => ?_⟩
  · obtain ⟨δ, p, k⟩ := (o h m).size ε q
    filter_upwards [near ψ δ p, b] with n c l using Sizes.mono _ (k _ _ c) (by linarith) le_rfl
  · obtain ⟨δ, p, k⟩ := (o h m).mul ε q
    filter_upwards [near (ψ + χ) δ p, near ψ δ p, near χ δ p] with n u v w using k _ _ _ _ _ (θ.map_add .. ▸ u) v w
  · obtain ⟨δ, p, k⟩ := (o h m).flow t z ε q
    filter_upwards [near (t • ψ) δ p, near ψ δ p] with n u v using k _ _ _ (by rwa [Rat.cast_smul_eq_qsmul, ← map_rat_smul]) v
  · obtain ⟨δ, p, k⟩ := (o h m).flow 1 one_pos ε q
    simp only [Rat.cast_one, one_smul, emb_one] at k
    exact ((near ψ δ p).prod_mk (near ψ δ p)).mono fun n c => k _ _ _ c.1 c.2
end FormsAsCovers.Powers.Bands
