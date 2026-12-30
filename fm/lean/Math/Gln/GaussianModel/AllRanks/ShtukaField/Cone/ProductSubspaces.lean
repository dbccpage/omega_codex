import Gln.GaussianModel.AllRanks.ShtukaField.Cone.HomogeneousParts
import Gln.GaussianModel.AllRanks.Line.Diagonal
import Gln.GaussianModel.RankTwo.Planes.Matrices.Main

noncomputable section
namespace Grand.Tangent
open GaussianFoundations Maass Filter Polynomial Line Ordinary
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)
open scoped TensorProduct Matrix

variable {σ : Scale} {L : Lin} [World L] {W : AllFields σ L} {Q : Width σ} {F F' : W.ordinary.Frame Q} (P : Pair F F') {α : Type}
  {p p' : σ → Poly₂ Qbar → Prop} {Y Y' : L.Sub Unit} {φ : σ → ℕ → ℕ → Poly₂ Qbar →ₗ[Qbar] Qbar} {m n : σ → ℕ} {s t v μ : ℝ} {H : σ → Qbar[X]} {c c' : Qbar}

instance instFaithfulAdm (G : W.ordinary.Frame Q) : G.Faithful :=
  RankTwoForms.Planes.Frame.faithful (W := W) ⟨G.toActs, G.chart, fun e _ h => (G.act_eq (.of_admissible e h)).trans (W.ordinary_act e _ h)⟩

def product : W.ordinary.Frame (Q.mul Q) := (F.exists_tens F' P.disjoint).choose

def coords (n : ℕ) : Poly₂ Qbar →ₗ[Qbar] Fin n × Fin n → Qbar := .pi fun u => coeff₂ u.1 u.2

theorem exists_coords {n : ℕ} (y : Fin n × Fin n → Qbar) : ∃ f ∈ rect 1 1 n n, coords n f = y :=
  ⟨∑ u, y u • (X ^ u.1.1) ⊗ₜ (X ^ u.2.1), sum_mem fun u _ => Submodule.smul_mem _ _ (tmul_mem_rect (one_dvd _) (one_dvd _) (by simp) (by simp)),
    by ext; simp [coords, Fintype.sum_prod_type, Fin.val_inj]⟩

def Stands (p : σ → Poly₂ Qbar → Prop) (Y : L.Sub Unit) : Prop :=
  ∃ M, (product P).Rep (pairs Q Q) M Y ∧ ∀ᶠ i in σ.𝒰, ∀ f ∈ rect 1 1 (Q i) (Q i), coords (Q i) f ∈ M i ↔ p i f

variable (Q) in
def table (φ : σ → ℕ → ℕ → Poly₂ Qbar →ₗ[Qbar] Qbar) (i : σ) : Matrix (Fin (Q i) × Fin (Q i)) (Fin (Q i) × Fin (Q i)) Qbar :=
  .of fun u v => φ i u.1 u.2 ((X ^ v.1.1) ⊗ₜ (X ^ v.2.1))

def reading (φ : σ → ℕ → ℕ → Poly₂ Qbar →ₗ[Qbar] Qbar) : L.Map Unit Unit := (product P).op (pairs Q Q) (pairs Q Q) (table Q φ)

theorem table_coords {i f} (h : f ∈ rect 1 1 (Q i) (Q i)) : (table Q φ i).mulVecLin (coords _ f) = fun u => φ i u.1 u.2 f := by
  ext u; conv_rhs => rw [← rem₂_of_mem h, ← sum_coeff₂]
  simp [Matrix.mulVec, dotProduct, table, coords, mul_comm]

theorem sub_pairs : (product P).sub (pairs Q Q) = ⊤ := eq_of_le_of_rk_le le_top <| by
  rw [tendsto_nhds_unique ((product P).ratio_sub (pairs Q Q)) ((Q.mul Q).ratio_self.congr (by simp))]; simp

namespace Stands

theorem top : Stands P (fun _ _ => True) ⊤ := ⟨fun _ => ⊤, by rw [← sub_pairs P]; exact Acts.Rep.top .., by simp⟩

theorem ker (a : Entries Adm (table Q φ)) : Stands P (fun i f => ∀ u < Q i, ∀ v < Q i, φ i u v f = 0) (reading P φ).ker :=
  ⟨_, by simpa only [sub_pairs, top_inf_eq, reading] using Acts.Rep.ker (product P).toActs (pairs Q Q) (pairs Q Q) a,
    .of_forall fun i f m => by rw [LinearMap.mem_ker, table_coords m]; simp [funext_iff, Fin.forall_iff]⟩

variable {P} (h : Stands P p Y)
include h

theorem congr (e : ∀ᶠ i in σ.𝒰, ∀ f ∈ rect 1 1 (Q i) (Q i), p i f ↔ p' i f) : Stands P p' Y :=
  h.imp fun _ h => ⟨h.1, (h.2.and e).mono fun _ h f m => (h.1 f m).trans (h.2 f m)⟩

theorem inf (h' : Stands P p' Y') : Stands P (fun i f => p i f ∧ p' i f) (Y ⊓ Y') :=
  let ⟨_, r, e⟩ := h; let ⟨_, r', e'⟩ := h'; ⟨_, r.inf r', (e.and e').mono fun _ h f m => (h.1 f m).and (h.2 f m)⟩

theorem image (a : Entries Adm (table Q φ)) :
    Stands P (fun i g => ∃ f ∈ rect 1 1 (Q i) (Q i), p i f ∧ ∀ u < Q i, ∀ v < Q i, φ i u v f = coeff₂ u v g) ((reading P φ).image Y) := by
  obtain ⟨M, r, e⟩ := h
  refine ⟨_, r.image _ a, e.mono fun i e g _ => ⟨fun ⟨y, m, k⟩ => ?_, fun ⟨f, m, x, k⟩ => ⟨_, (e f m).2 x, (table_coords m).trans (funext fun u => k _ u.1.2 _ u.2.2)⟩⟩⟩
  obtain ⟨f, x, rfl⟩ := exists_coords y
  exact ⟨f, x, (e f x).1 m, fun u a v b => congrFun ((table_coords x).symm.trans k) (⟨u, a⟩, ⟨v, b⟩)⟩

theorem le_sup {S : Finset α} {q : α → σ → Poly₂ Qbar → Prop} {Z : α → L.Sub Unit} (h' : ∀ k ∈ S, Stands P (q k) (Z k))
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ rect 1 1 (Q i) (Q i), p i f → f ∈ Submodule.span Qbar {g | g ∈ rect 1 1 (Q i) (Q i) ∧ ∃ k ∈ S, q k i g}) : Y ≤ S.sup Z := by
  obtain ⟨M, r, e⟩ := h
  choose! M' r' e' using h'
  refine r.le (.finsetSup r') ?_
  filter_upwards [e, S.eventually_all.2 e', l] with i e e' l y m
  obtain ⟨f, x, rfl⟩ := exists_coords y
  refine (Submodule.span_le (p := .comap (coords _) _)).2 ?_ (l f x ((e f x).1 m))
  exact fun g ⟨x, k, m, a⟩ => Finset.le_sup (f := (M' · i)) m ((e' k m g x).2 a)

theorem le_of_span (h' : Stands P p' Y')
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ rect 1 1 (Q i) (Q i), p i f → f ∈ Submodule.span Qbar {g | g ∈ rect 1 1 (Q i) (Q i) ∧ p' i g}) : Y ≤ Y' := by
  simpa using h.le_sup (S := {()}) (fun _ _ => h') (by simpa using l)

theorem le (h' : Stands P p' Y') (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ rect 1 1 (Q i) (Q i), p i f → p' i f) : Y ≤ Y' :=
  h.le_of_span h' (l.mono fun _ l f m a => Submodule.subset_span ⟨m, l f m a⟩)

omit h in
theorem finsetInf {S : Finset α} {q : α → σ → Poly₂ Qbar → Prop} {Z : α → L.Sub Unit} (h : ∀ k, Stands P (q k) (Z k)) :
    Stands P (fun i f => ∀ k ∈ S, q k i f) (S.inf Z) := by
  induction S using Finset.cons_induction with
  | empty => simpa using top P
  | cons k S _ ih => simpa using (h k).inf ih

end Stands

theorem len_le (l : t ≤ 1) (i) : Q.len t i ≤ Q i := (Q.len_mono l i).trans (by simpa using (Q.len_nat 1 i).le)

theorem equation_singleton (Q : Width σ) (c t) : (Q.equation {()} (fun _ => c) fun _ => t) = Q.root c t := funext fun _ => Finset.prod_singleton ..

variable [Q.Linear]

theorem stands_cut {T : σ → Poly₂ Qbar →ₗ[Qbar] Poly₂ Qbar} (o : IsOper₂ Adm T) (Z : σ → ℕ → ℕ → Prop) [∀ i u v, Decidable (Z i u v)]
    (e : ∀ i u v f, coeff₂ u v (T i f) = if Z i u v then coeff₂ u v f else 0) : Stands P (fun i f => ∀ u v, coeff₂ u v f ≠ 0 → Z i u v) (P.oper T).range :=
  ((Stands.top P).image (φ := fun i u v => coeff₂ u v ∘ₗ T i) o.entries).congr <| .of_forall fun i g m => by
    simp only [LinearMap.comp_apply, e]
    exact ⟨fun ⟨f, _, _, h⟩ u v z => by have := mem_rect.1 m u v z; grind, fun h => ⟨g, m, trivial, by grind⟩⟩

theorem stands_left (r : Q.Ratio n v) : Stands P (fun i f => ∀ u v, coeff₂ u v f ≠ 0 → u < n i) (F.polys Unit v) := by
  have o : IsOper Adm fun i => modByMonicHom (X ^ n i : Qbar[X]) := .cut n
  convert stands_cut P (.map (e' := fun _ => .id) o .id) (fun i u _ => u < n i) fun i u v => coeff₂_map _ (by simp [coeff_mod])
  rw [Acts.polys, ← F.rem_X_pow r]; exact congrArg _ (DFunLike.ext _ _ (P.oper_left o)).symm

theorem stands_right (r : Q.Ratio n v) : Stands P (fun i f => ∀ u v, coeff₂ u v f ≠ 0 → v < n i) (F'.polys Unit v) := by
  have o : IsOper Adm fun i => modByMonicHom (X ^ n i : Qbar[X]) := .cut n
  convert stands_cut P (.map (e := fun _ => .id) .id o) (fun i _ v => v < n i) fun i u v => coeff₂_map _ (by simp [coeff_mod])
  rw [Acts.polys, ← F'.rem_X_pow r]; exact congrArg _ (DFunLike.ext _ _ (P.oper_right o)).symm

theorem degree_row {f : Poly₂ Qbar} {n : ℕ} (h : ∀ u v, coeff₂ u v f ≠ 0 → u < n) (d) : (row d f).degree < n :=
  (degree_lt_iff_coeff_zero ..).2 fun u l => by rw [coeff_row]; grind

theorem stands_rem (q : IsMonic Adm Q H μ) : Stands P (fun i f => ∀ d < Q i, H i ∣ row d f) (F.rem Unit H).ker := by
  have o : IsOper Adm fun i => modByMonicHom (H i) := q.rem
  rw [show F.rem Unit H = _ from (DFunLike.ext _ _ (P.oper_left o)).symm]
  refine (Stands.ker P (φ := fun i u v => coeff₂ u v ∘ₗ TensorProduct.map (modByMonicHom (H i)) .id) (IsOper₂.map (e' := fun _ => .id) o .id).entries).congr
    (.of_forall fun i f m => ?_)
  simp only [LinearMap.comp_apply, ← coeff_row, row_map, modByMonicHom_apply, ← modByMonic_eq_zero_iff_dvd (q.monic i)]
  exact ⟨fun h d l => Polynomial.ext fun u => (lt_or_ge u (Q i)).elim (h u · d l)
    ((degree_lt_iff_coeff_zero ..).1 (degree_modByMonic_le_left.trans_lt (degree_row (mem_rect.1 m · · · |>.1) d)) u), fun h _ _ d l => by simp [h d l]⟩

theorem entries_jet (c c' : Qbar) (h : ∀ i u v, φ i u v = 0 ∨ ∃ w ≤ v, φ i u v = jet c c' u w) : Entries Adm (table Q φ) := fun x e => by
  obtain z | z := σ.𝒰.em (x · = 0)
  · exact Entries.zero (ι := fun _ => Unit) (ι' := fun _ => Unit) (z.mono fun _ z => ⟨(), (), z.symm⟩)
  refine (IsOper₂.map (R := Adm) (e := fun _ => taylor c) (e' := fun _ => taylor c') (.taylor (by simp)) (.taylor (by simp))).entries (Q := Q) (Q' := Q) ?_
  filter_upwards [e, z] with i ⟨u, v, e⟩ z
  obtain k | ⟨w, l, k⟩ := h i u.1 u.2 <;> simp only [table, Matrix.of_apply, k] at e
  exacts [(z e.symm).elim, ⟨(u.1, ⟨w, l.trans_lt u.2.2⟩), v, e⟩]

open Classical in
def vanish (c c' : Qbar) (Z : σ → ℕ → ℕ → Prop) : L.Sub Unit := (reading P fun i u v => if Z i u v then jet c c' u v else 0).ker

theorem stands_vanish (c c' Z) : Stands P (fun i f => ∀ u < Q i, ∀ v < Q i, Z i u v → jet c c' u v f = 0) (vanish P c c' Z) :=
  (Stands.ker P (entries_jet c c' (by grind))).congr (.of_forall fun i f _ => forall₄_congr fun u _ v _ => by split <;> simp [*])

theorem stands_box (pos : 0 < Q.scale) (c c') (r : Q.Ratio m s) (r' : Q.Ratio n t) (l : ∀ i, m i ≤ Q i) (l' : ∀ i, n i ≤ Q i) :
    Stands P (fun i f => ∀ u < m i, ∀ v < n i, jet c c' u v f = 0) (F.kernel Unit 1 c s ⊔ F'.kernel Unit 1 c' t) := by
  have q (c : Qbar) {n t} (r : Q.Ratio n t) := IsMonic.pow (R := Adm) (c := c) (by simp) r
  have e (G : W.ordinary.Frame Q) (c) {n t} (r : Q.Ratio n t) : G.kernel Unit 1 c t = (G.rem Unit fun i => (X - C c) ^ n i).ker := by
    have z := Q.ratio_nonneg r
    have := G.multiples_eq_model (w := 1) (S := {()}) (s := fun _ => c) (ψ := fun _ => t) (by simp) (n := fun _ => n) (by simpa [z] using r)
    simpa [G.kernel_eq (c := c) (by simp) z, Acts.model, Acts.multiples, G.polys_eq_top, equation_singleton] using this.symm
  have : F.kernel Unit 1 c s ⊔ F'.kernel Unit 1 c' t = (P.oper fun i => rem₂ ((X - C c) ^ m i) ((X - C c') ^ n i)).ker := by
    rw [e F c r, e F' c' r']
    refine Lin.Sub.ext fun x => (P.rem_rem_eq_zero (.pow (c := c) (by simp) (Q.ratio_N r)) (q c' r')).symm.trans ?_
    rw [Line.mem_ker, P.oper_rem (q c r) (q c' r')]
  rw [this]
  refine (Stands.ker P (φ := fun i u v => coeff₂ u v ∘ₗ rem₂ _ _) (IsOper₂.rem (q c r) (q c' r')).entries).congr (.of_forall fun i f _ => ?_)
  have j (u v : ℕ) : jet c c' u v (rem₂ ((X - C c) ^ m i) ((X - C c') ^ n i) f) = if u < m i ∧ v < n i then jet c c' u v f else 0 := by
    rw [jet, LinearMap.comp_apply, TensorProduct.map_map]
    exact coeff₂_map _ (by simp [← (taylor_div_mod _ _ _).2, coeff_mod]; grind) f
  have b := mem_rect.1 (rect_mono (m := Q i) (m' := Q i) (by simp [l]) (by simp [l']) (rem₂_mem_rect ((q c r).monic i) ((q c' r').monic i) f))
  simp only [LinearMap.comp_apply]
  generalize rem₂ _ _ f = g at j b
  refine ⟨fun h u x v y => ?_, fun h => ?_⟩
  · obtain rfl : g = 0 := eq_zero_of_coeff₂ (by grind)
    simpa [x, y] using (j u v).symm
  · simp [show g = 0 from eq_zero_of_jet c c' (by grind)]

def homogeneousPartsMap (c c' : Qbar) (s t : ℝ) : L.Map Unit Unit := reading P fun i u d => if d ∈ Set.Ico (Q.len s i) (Q.len t i) ∧ u ≤ d then jet c c' u (d - u) else 0

theorem entries_slab_jet_table : Entries Adm (table Q fun i u d => if d ∈ Set.Ico (Q.len s i) (Q.len t i) ∧ u ≤ d then jet c c' u (d - u) else 0) :=
  entries_jet c c' fun i u d => by split; exacts [.inr ⟨_, d.sub_le u, rfl⟩, .inl rfl]

theorem ite_jet_apply (Z : Prop) [Decidable Z] (u d : ℕ) (f) :
    (if Z ∧ u ≤ d then jet c c' u (d - u) else 0) f = (if Z then (cone c c' f).coeff d else 0).coeff u := by split_ifs <;> simp_all [coeff_cone]

theorem stands_slab_ker (l : t ≤ 1) : Stands P (fun i f => ∀ d ∈ Set.Ico (Q.len s i) (Q.len t i), (cone c c' f).coeff d = 0) (homogeneousPartsMap P c c' s t).ker :=
  (Stands.ker P entries_slab_jet_table).congr <| .of_forall fun i f _ => by
    have := len_le (Q := Q) l i
    exact ⟨fun h d m => coeff_cone_eq_zero.2 fun u v e => by subst e; simpa [m] using h u (by grind) (u + v) (by grind),
      fun h u _ d _ => by rw [ite_jet_apply]; split <;> simp [h d, *]⟩

theorem Stands.homogeneousPartsMap_image {P : Pair F F'} (h : Stands P p Y) : Stands P (fun i g => ∃ f ∈ rect 1 1 (Q i) (Q i), p i f ∧
    ∀ d < Q i, (if d ∈ Set.Ico (Q.len s i) (Q.len t i) then (cone c c' f).coeff d else 0) = row d g) ((homogeneousPartsMap P c c' s t).image Y) :=
  (h.image entries_slab_jet_table).congr <| .of_forall fun i g m => exists_congr fun f => and_congr_right' <| and_congr_right' <| by
    simp only [ite_jet_apply, ← coeff_row]
    refine ⟨fun h d l => Polynomial.ext fun u => (lt_or_ge u (Q i)).elim (h u · d l) fun k => ?_, fun h u _ d l => by rw [h d l]⟩
    have := mem_rect.1 m u d
    rw [← ite_jet_apply, ite_eq_right (by omega), coeff_row, LinearMap.zero_apply]; grind

variable {P} (h : Stands P p Y) (pos : 0 < Q.scale) (z : 0 ≤ s) (o : s ≤ t) (l : t ≤ 1) (q : IsMonic Adm Q H μ) (r : Q.Ratio n v)
include pos z o l q r

variable (P) in
theorem stands_target : Stands P (fun i g => ∀ d < Q i, H i ∣ row d g ∧ (row d g).degree < n i ∧ (d ∉ Set.Ico (Q.len s i) (Q.len t i) → row d g = 0))
    (F.multiples Unit v H ⊓ F'.kernel Unit t 0 s) := by
  have e : F'.kernel Unit t 0 s = F'.polys Unit t ⊓ (F.kernel Unit 1 0 1 ⊔ F'.kernel Unit 1 0 s) := by
    rw [rk_eq_zero.1 ((F.rk_kernel (κ := Unit) (c := 0) (by simp) zero_le_one le_rfl (by simp)).trans (sub_self 1))]; simp [Acts.kernel, F'.polys_eq_top]
  rw [e]
  refine (((stands_left P r).inf (stands_rem P q)).inf ((stands_right P (Q.ratio_len (z.trans o))).inf
    (stands_box P pos 0 0 Q.ratio_self (Q.ratio_len z) (fun _ => le_rfl) (len_le (o.trans l))))).congr (.of_forall fun i g m => ?_)
  rw [mem_rect] at m
  simp only [degree_lt_iff_coeff_zero, Polynomial.ext_iff, coeff_row, jet_zero, coeff_zero, Set.mem_Ico]
  exact ⟨fun h => by grind, fun h => ⟨⟨fun u v => by grind, by grind⟩, fun u v => by grind, fun u _ v => by have := len_le (Q := Q) (o.trans l) i; grind⟩⟩

include h

theorem Stands.image_homogeneousParts_le (b : ∀ᶠ i in σ.𝒰, ∀ f ∈ rect 1 1 (Q i) (Q i), p i f → ∀ d ∈ Set.Ico (Q.len s i) (Q.len t i),
    H i ∣ (cone c c' f).coeff d ∧ ((cone c c' f).coeff d).degree < n i) : (Tangent.homogeneousPartsMap P c c' s t).image Y ≤ F.multiples Unit v H ⊓ F'.kernel Unit t 0 s :=
  h.homogeneousPartsMap_image.le (stands_target P pos z o l q r) <| b.mono fun i b g _ ⟨f, m, a, e⟩ d k => by
    rw [← e d k]; split; exacts [⟨(b f m a d ‹_›).1, (b f m a d ‹_›).2, absurd ‹_›⟩, by simp [WithBot.bot_lt_iff_ne_bot]]

theorem Stands.le_image_homogeneousParts (b : ∀ᶠ i in σ.𝒰, ∀ d ∈ Set.Ico (Q.len s i) (Q.len t i), ∀ g, H i ∣ g → g.degree < n i → ∃ f ∈ rect 1 1 (Q i) (Q i), p i f ∧
    ∀ k ∈ Set.Ico (Q.len s i) (Q.len t i), (cone c c' f).coeff k = if k = d then g else 0) :
    F.multiples Unit v H ⊓ F'.kernel Unit t 0 s ≤ (Tangent.homogeneousPartsMap P c c' s t).image Y := (stands_target P pos z o l q r).le_of_span h.homogeneousPartsMap_image <| b.mono fun i b g m a => by
  have : g = ∑ d ∈ .range (Q i), row d g ⊗ₜ (X ^ d) := sub_eq_zero.1 (eq_zero_of_coeff₂ fun u v => by have := mem_rect.1 m u v; simp; grind)
  refine this ▸ sum_mem fun d k => ?_
  rw [Finset.mem_range] at k
  by_cases w : d ∈ Set.Ico (Q.len s i) (Q.len t i); swap; · simp [(a d k).2.2 w]
  obtain ⟨f, x, y, e⟩ := b d w _ (a d k).1 (a d k).2.1
  exact Submodule.subset_span ⟨tmul_mem_rect (one_dvd _) (one_dvd _) (degree_row (mem_rect.1 m · · · |>.1) d) (by simpa), f, x, y,
    fun j _ => by simp only [row_tmul, coeff_X_pow, ite_smul, one_smul, zero_smul]; grind⟩

end Grand.Tangent
