import Gln.GaussianModel.AllRanks.AmbientModel.MonomialModel

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker
variable {σ : Scale} {R : (σ → Qbar) → Prop} {k k' : Lin} [Sited k] [Sited k'] {Q Q' : Width σ} {ι : σ → Type}

structure Ordinary (R : (σ → Qbar) → Prop) (k : Lin) [Sited k] extends Matrices σ Qbar (fun a => Entries R a) k

theorem kernel_equiv {κ : σ → Type} (C : Chart ι) (e : ∀ i, κ i ≃ ι i) (a : ∀ i, Matrix (κ i) (κ i) Qbar) :
    (C.comap fun i => (e i).toEmbedding).kernel a = C.kernel fun i => (a i).submatrix (e i).symm (e i).symm :=
  Chart.kernel_eq (fun i => e i) (fun _ _ _ _ _ => .rfl) (by simp) (by simp)

namespace Ordinary

def map (𝓜 : Ordinary R k) (φ : SitedFieldEmbedding k k') : Ordinary R k' := ⟨𝓜.toMatrices.map φ⟩

structure Frame (𝓜 : Ordinary R k) (Q : Width σ) extends Acts Q R k where
  chart : Chart fun i => Fin (Q i)
  act_eq {a} : Entries R a → act a = 𝓜.act (chart.kernel a)

@[simps] def pairs (Q Q' : Width σ) : Space (Q.mul Q') (fun i => Fin (Q i) × Fin (Q' i)) Unit :=
  ⟨fun _ u => ((), finProdFinEquiv u), .of_forall fun _ => (Prod.mk_right_injective _).comp finProdFinEquiv.injective⟩

namespace Frame
variable {𝓜 : Ordinary R k} (F : 𝓜.Frame Q) (F' : 𝓜.Frame Q')

def sites : Set Site := F.chart.sites

theorem finite : F.sites.Finite := F.chart.sites.finite_toSet

theorem on_act {a} (h : Entries R a) : (On F.sites).HasMap (F.act a) := F.act_eq h ▸ 𝓜.on_act _ h

def map (φ : SitedFieldEmbedding k k') : (𝓜.map φ).Frame Q := ⟨F.toActs.map φ.toHom, F.chart, fun h => congrArg φ.onMap (F.act_eq h)⟩

def move (g : Equiv.Perm Site) : 𝓜.Frame Q := ⟨F.toActs.map (perm g).toHom, F.chart.move g, fun h =>
  Lin.Map.graph_injective (by rw [Acts.map_act, F.act_eq h, ← 𝓜.perm_act _ g h, Hom.map_graph])⟩

@[simp] theorem sites_map (φ : SitedFieldEmbedding k k') : (F.map φ).sites = F.sites := rfl
@[simp] theorem sites_move (g) : (F.move g).sites = g '' F.sites := by simp [sites, move]

variable [RingClosed R]

variable (𝓜) in
def ofChart (C : Chart fun i => Fin (Q i)) (full : 𝓜.act (C.kernel fun _ => 1) = 1) : 𝓜.Frame Q :=
  ⟨⟨fun a => 𝓜.act (C.kernel a), full, fun h e => 𝓜.act_congr C h (h.congr e) e, 𝓜.act_add C, 𝓜.act_mul C⟩, C, fun _ => rfl⟩

theorem op_eq_act [∀ i, Fintype (ι i)] (A : Space Q ι Unit) (e : ∀ i, ι i ↪ Fin (Q i)) (k : ∀ i u, A.emb i u = ((), e i u)) {a} (h : Entries R a) :
    F.op A A a = 𝓜.act ((F.chart.comap e).kernel a) := by
  classical
  rw [Chart.kernel_eq (R := F.chart) (R' := F.chart.comap e) (a := A.part A a () ()) (fun i => e i) fun _ _ _ _ _ => .rfl, ← F.act_eq (h.part A A () ())]
  · ext; simp [Acts.op_apply]
  · simp [Space.part, k, ite_and]
  · intro i u v n
    obtain ⟨x, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨y, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    simp_all

theorem exists_tens (d : Disjoint F.sites F'.sites) : ∃ G : 𝓜.Frame (Q.mul Q'), G.sites = F.sites ∪ F'.sites ∧
    ∀ a b, Entries R a → Entries R b → G.op (pairs Q Q') (pairs Q Q') (fun i => a i ⊗ₖ b i) = F.act a * F'.act b := by
  let C := F.chart.tens F'.chart (Finset.disjoint_coe.1 d)
  let e (i) : Fin (Q i) × Fin (Q' i) ≃ Fin (Q.mul Q' i) := finProdFinEquiv
  have t {a b} (h : Entries R a) (h' : Entries R b) : 𝓜.act (C.kernel fun i => a i ⊗ₖ b i) = F.act a * F'.act b := by
    rw [F.act_eq h, F'.act_eq h']; exact 𝓜.act_tens _ _ _ h h'
  refine ⟨ofChart 𝓜 (C.comap fun i => (e i).symm.toEmbedding) ?_, Finset.coe_union .., fun a b h h' => ?_⟩
  · simpa [kernel_equiv, F.act_one, F'.act_one] using t .one .one
  rw [op_eq_act _ _ (fun i => (e i).toEmbedding) (fun _ _ => rfl) (h.kronecker h' fun _ _ => RingClosed.mul), kernel_equiv, ← t h h']
  simp [ofChart, kernel_equiv]

theorem exists_factor (h : Q.Ratio Q' 0) : ∃ G : 𝓜.Frame Q', G.sites = F.sites := by
  let e (i) : Fin (Q' i) × Fin (Q i / Q' i) ↪ Fin (Q i) := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.mul_div_le ..))
  let A := (Space.block Q).comap (fun i => e i) (.of_forall fun i => (e i).2)
  refine ⟨ofChart 𝓜 (F.chart.comap e).fst ?_, rfl⟩
  have : F.sub A = ⊤ := eq_of_le_of_rk_le le_top (by
    simpa using Q.ratio_le Q.ratio_self (Q.ratio_add (F.ratio_sub A) h) (.of_forall fun i => by simpa [mul_add] using (Nat.lt_mul_div_succ _ (Q'.pos i)).le))
  rw [Chart.kernel_fst_one, ← F.op_eq_act A e (fun _ _ => rfl) .one]
  exact Lin.Map.ext fun x => (F.mem_sub A).1 (this ▸ trivial)

variable (𝓜 Q) in
theorem exists_fresh {S : Set Site} (c : S.Countable) : ∃ F : 𝓜.Frame Q, Disjoint S F.sites := by
  obtain ⟨j, l⟩ := Q.poly.mul .N
  obtain ⟨m, l'⟩ := σ.le_base
  obtain ⟨T, d, card⟩ := Set.Infinite.exists_subset_card_eq (s := Sᶜ) (fun h => Set.not_countable_univ (by simpa using c.union h.countable)) (m * j)
  have le : ∀ᶠ i in σ.𝒰, Q i * σ.N i ≤ σ.base i ^ (m * j) := by filter_upwards [l, l'] with i a b; grw [a, b, pow_mul]
  let Q₀ : Width σ := ⟨fun i => σ.base i ^ (m * j), fun i => pow_pos (σ.base_pos i) _, (Scale.Poly.N.mono (.of_forall σ.base_le)).pow _,
    tendsto_atTop_mono' _ le (Q.mul (.N σ)).tendsto⟩
  have e (i) : Fin (Q₀ i) ≃ (T → Fin (σ.base i)) := Fintype.equivOfCardEq (by simp [card, Q₀])
  obtain ⟨G, h⟩ := (ofChart 𝓜 ((Chart.full σ T).comap fun i => (e i).toEmbedding) (by simpa [kernel_equiv, Chart.kernel_full_one] using 𝓜.act_unit)).exists_factor
    (Q' := Q) (squeeze_zero' (.of_forall fun _ => by positivity) (le.mono fun i h => by
      rw [Pi.inv_apply, div_le_iff₀ (Q₀.cast_pos i), le_inv_mul_iff₀' (mod_cast σ.N_pos i)]; exact mod_cast h) σ.tendsto_cast.inv_tendsto_atTop)
  exact ⟨G, h ▸ Set.subset_compl_iff_disjoint_left.1 d⟩

end Frame
end Ordinary

variable {L : Lin} [World L] (W : AllFields σ L)

open GaussianFoundations.Motives.Fields (layer) in
theorem exists_ordinary : ∃ 𝓜 : Ordinary (Adm (τ := σ)) L, ∀ {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {ι : σ → Type} (C : Chart ι) {a},
    Adic.Admissible a → 𝓜.act (C.kernel fun i => (a i).map e) = (W.wide e).act (C.kernel a) := by
  let up (n) := algebraMap (layer n) Qbar
  choose down inv using fun n => (up n).injective.hasLeftInverse
  obtain ⟨act, lim⟩ : ∃ act : _ → L.Map Unit Unit, ∀ {ι : σ → Type} (C : Chart ι) {a f},
      (∀ᶠ n in atTop, (W.wide (up n)).act (C.kernel fun i => (a i : Matrix _ _ Qbar).map (down n)) = f) → act (C.kernel a) = f := by
    let P (k : ∀ i, σ.BasisConfiguration i → σ.BasisConfiguration i → Qbar) f := ∀ᶠ n in atTop, (W.wide (up n)).act (fun i x y => down n (k i x y)) = f
    refine ⟨fun k => Classical.epsilon (P k), fun C a f h => ?_⟩
    have h : P (C.kernel a) f := h.mono fun n h => by rwa [C.kernel_map a (fun _ => down n) fun _ => by simpa using inv n 0] at h
    obtain ⟨n, a, b⟩ := (Eventually.and (Classical.epsilon_spec ⟨f, h⟩) h).exists
    exact a.symm.trans b
  have eq {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {ι : σ → Type} (C : Chart ι) {a b} (m : Adic.Admissible b)
      (h : ∀ᶠ i in σ.𝒰, (a : ∀ i, Matrix (ι i) (ι i) Qbar) i = (b i).map e) : act (C.kernel a) = (W.wide e).act (C.kernel b) := by
    refine lim C ((Adm.eventually_layer e).mono ?_)
    rintro n ⟨f, rfl⟩
    have : ∀ᶠ i in σ.𝒰, (b i).map f = (a i).map (down n) := h.mono fun i h => by rw [h]; exact Matrix.ext fun _ _ => (inv n _).symm
    exact (Matrices.act_congr _ C (m.map f) ((m.map f).congr this) this).symm.trans (W.extends_wide _ f C m)
  have rep {ι : σ → Type} {a : ∀ i, Matrix (ι i) (ι i) Qbar} (h : Entries Adm a) :
      ∀ᶠ n in atTop, ∃ b, Adic.Admissible b ∧ ∀ᶠ i in σ.𝒰, a i = (b i).map (up n) := by
    obtain ⟨K, _, _, e, b, m, k⟩ := h.exists_admissible
    exact (Adm.eventually_layer e).mono fun n ⟨f, h⟩ => by subst h; exact ⟨_, m.map f, k⟩
  refine ⟨⟨act, (eq (Rat.castHom _) _ .one (by simp)).trans W.rat.act_unit, fun C a b h _ e => ?_, fun C a b h h' => ?_, fun C a b h h' => ?_,
    fun C C' d a b h h' => ?_, fun C g a h => ?_⟩, fun e _ C _ m => eq e C m (by simp)⟩
  · obtain ⟨n, c, p, q⟩ := (rep h).exists
    exact (eq _ C p q).trans (eq _ C p ((e.and q).mono fun _ h => h.1 ▸ h.2)).symm
  · obtain ⟨n, ⟨c, p, q⟩, d, s, t⟩ := ((rep h).and (rep h')).exists
    rw [eq _ C p q, eq _ C s t, ← Matrices.act_add _ C p s]
    exact eq _ C (p.add s) ((q.and t).mono fun _ h => by rw [h.1, h.2, Matrix.map_add _ (map_add _)])
  · obtain ⟨n, ⟨c, p, q⟩, d, s, t⟩ := ((rep h).and (rep h')).exists
    rw [eq _ C p q, eq _ C s t, ← Matrices.act_mul _ C p s]
    by_cases z : ∀ᶠ i in σ.𝒰, Nonempty (C.Copy i)
    · exact eq _ C (p.mul s (C.poly z)) ((q.and t).mono fun _ h => by rw [h.1, h.2, Matrix.map_mul])
    · exact lim C (.of_forall fun _ => by simp only [Matrices.act_of_isEmpty _ C z])
  · obtain ⟨n, ⟨c, p, q⟩, e, s, t⟩ := ((rep h).and (rep h')).exists
    rw [eq _ C p q, eq _ C' s t, ← Matrices.act_tens _ C C' d p s]
    exact eq _ _ (p.kronecker s) ((q.and t).mono fun _ h => by rw [h.1, h.2]; ext : 2; simp)
  · obtain ⟨n, c, p, q⟩ := (rep h).exists
    rw [eq _ C p q, eq _ (C.move g) p q]; exact Matrices.perm_act _ C g p

def _root_.Maass.AllFields.ordinary : Ordinary (Adm (τ := σ)) L := (exists_ordinary W).choose

theorem _root_.Maass.AllFields.ordinary_act {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (C : Chart ι) {a} (h : Adic.Admissible a) :
    W.ordinary.act (C.kernel fun i => (a i).map e) = (W.wide e).act (C.kernel a) := (exists_ordinary W).choose_spec e C h

variable {W} in
@[simps toActs] def _root_.RankTwoForms.Planes.Frame.ordinary (F : Frame W Q) : W.ordinary.Frame Q := ⟨F.toActs, F.chart, fun h => by
  obtain ⟨K, _, _, e, b, m, k⟩ := h.exists_admissible
  rw [F.act_congr h k, F.act_eq e m, ← W.ordinary_act e _ m, W.ordinary.act_congr _ h (.of_admissible e m) k]⟩

variable {W} in
@[simp] theorem _root_.RankTwoForms.Planes.Frame.sites_ordinary (F : Frame W Q) : F.ordinary.sites = F.sites := rfl

end Grand
