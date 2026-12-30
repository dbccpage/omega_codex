import Gln.GaussianModel.Arakelov.MatrixModules.MatrixEntries
import Gln.GaussianModel.Arakelov.GradedModules.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Topology Function Legs
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped Kronecker ENNReal

namespace Graded.Mod
variable {G A K ι κ ι' κ' : Type} [AddCommGroup G] [Ring A] [Ring K] {𝒜 : Graded G A} (T : 𝒜.Mod K) (μ : Gauge K) [Fintype ι] [Fintype ι'] [Fintype κ]
  {a b a' b' : G} {f : Matrix ι κ A}

def matrixRangeENNRank (a b : G) (f : Matrix ι κ A) : ℝ≥0∞ := μ (T.mat a b f).range ⊥

theorem matrixRangeENNRank_mul_le {u : Matrix ι' ι A} {v : Matrix κ κ' A} (p : 𝒜.Maps a' a u) (h : 𝒜.Maps a b f) (q : 𝒜.Maps b b' v) : T.matrixRangeENNRank μ a' b' (u * f * v) ≤ T.matrixRangeENNRank μ a b f :=
  μ.le_of_onto (T.mat b b' v) (by rintro _ ⟨m, rfl⟩; exact ⟨_, ⟨T.mat a' a u m, rfl⟩, by rw [T.mat_mat p h, T.mat_mat (p.mul h) q]⟩) (by simp)

theorem length_rows : μ (⊤ : Submodule K (ι → T a)) ⊥ = card ι * T.length μ a := by simpa [-QuaternionForms.Gauge.pi] using μ.pi (M := fun _ : ι => T a) (fun _ => ⊤) fun _ => ⊥

theorem matrixRangeENNRank_add_ker : T.matrixRangeENNRank μ a b f + μ (T.mat a b f).ker ⊥ = card ι * T.length μ a := (μ.range_add_ker _).trans (T.length_rows μ)

theorem matrixRangeENNRank_submatrix (e : ι' ≃ ι) (e' : κ' ≃ κ) : T.matrixRangeENNRank μ a b (f.submatrix e e') = T.matrixRangeENNRank μ a b f := by
  have : T.mat a b (f.submatrix e e') = (LinearEquiv.funCongrLeft K _ e').toLinearMap ∘ₗ T.mat a b f ∘ₗ (LinearEquiv.funCongrLeft K _ e.symm).toLinearMap :=
    LinearMap.ext fun _ => funext (by simp [mat_apply, ← e.sum_comp])
  rw [matrixRangeENNRank, this, LinearMap.range_comp, LinearEquiv.range_comp, μ.map_bot, LinearEquiv.ker, matrixRangeENNRank]

theorem matrixRangeENNRank_copies [DecidableEq ι'] : T.matrixRangeENNRank μ a b ((1 : Matrix ι' ι' A) ⊗ₖ f) = card ι' * T.matrixRangeENNRank μ a b f := by
  have e (m j k) : T.mat a b ((1 : Matrix ι' ι' A) ⊗ₖ f) m (j, k) = T.mat a b f (curry m j) k := by
    rw [mat_apply, Fintype.sum_prod_type, Fintype.sum_eq_single j] <;> simp +contextual [mat_apply]
  have : (T.mat a b ((1 : Matrix ι' ι' A) ⊗ₖ f)).range.map (LinearEquiv.curry K ..).toLinearMap = .pi .univ fun _ => (T.mat a b f).range := by
    refine le_antisymm (by rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩ j -; exact ⟨_, (funext (e m j)).symm⟩) fun m h => ?_
    choose n h using fun j => h j trivial
    exact ⟨_, ⟨uncurry n, rfl⟩, funext₂ fun j k => (e ..).trans (congrFun (h j) k)⟩
  simpa [← this, μ.map_bot, matrixRangeENNRank, -QuaternionForms.Gauge.pi] using μ.pi (fun _ : ι' => (T.mat a b f).range) fun _ => ⊥

end Graded.Mod

variable {τ : Scale} {A G K Λ Λ' : Type} [CommRing A] [AddCommGroup G] [Ring K] [Fintype Λ] [Fintype Λ'] {U V W V' W' : τ → Type}
  [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V' i)] [∀ i, Fintype (W' i)] {n s : ℕ} {t : ℝ}
  {C : Forms τ A G} {a b a' b' : G} {f : ∀ i, Matrix (V i) (W i) A} {f' : ∀ i, Matrix (V' i) (W' i) A}

theorem Place.maps {l} (P : Place Λ V) (Q : Place Λ W) (h : Entries (C.deg (b - a)) f) : C.graded.Maps a b (mat l P Q f) := (mat_mem P Q h · ·)

def Fits.place (h : Fits V n) : Place (Fin n) V := (Fits.nonempty (by simpa)).some
theorem Fits.prod (h : Fits V n) (k : Fits W s) : Fits (fun i => V i × W i) (n + s) := by simpa using (h.place.prod k.place).fits
theorem Fits.sum (h : Fits V n) (k : Fits W n) : Fits (fun i => V i ⊕ W i) n := by simpa using (h.place.sum k.place).fits
theorem Fits.copies (h : Fits V n) (p) : Fits (fun i => Fin p × V i) n := by simpa using (h.place.copies (Fin p)).fits
theorem Fits.full : Fits (fun i : τ => Fin s → Fin (τ.N i)) s := ⟨1, by simp⟩
theorem Fits.of_tendsto (h : Tendsto (fun i => (card (V i) / τ.N i ^ s : ℝ)) τ.𝒰 (𝓝 t)) : Fits V s := (exists_nat_gt t).imp fun _ l =>
  (h.eventually_le_const l).mono fun i h => mod_cast (div_le_iff₀ (by have := τ.N_pos i; positivity)).1 h

theorem exists_fresh_legs (Λ : Type) [Countable Λ] {S : Set Site} (h : S.Countable) : ∃ l : Λ ↪ Site, ∀ j, l j ∉ S :=
  have ⟨u, i, k⟩ := Site.exists_new Λ h; ⟨⟨u, i⟩, k⟩

instance instNonemptyEmbeddingSiteOfCountable [Countable Λ] : Nonempty (Λ ↪ Site) := (exists_fresh_legs Λ Set.countable_empty).nonempty

namespace Graded.Mod
variable (T : C.graded.Mod K) (μ : Gauge K)

section
variable (P : Place Λ V) (Q : Place Λ W)

theorem matrixRangeENNRank_factor (l) (P' : Place Λ V') (Q' : Place Λ W') {u : ∀ i, Matrix (V' i) (V i) A} {v : ∀ i, Matrix (W i) (W' i) A} (p : Entries (C.deg (a - a')) u)
    (h : Entries (C.deg (b - a)) f) (q : Entries (C.deg (b' - b)) v) (e : ∀ᶠ i in τ.𝒰, u i * f i * v i = f' i) :
    T.matrixRangeENNRank μ a' b' (P'.mat l Q' f') ≤ T.matrixRangeENNRank μ a b (P.mat l Q f) := by
  rw [← Place.mat_congr P' Q' e, ← Place.mat_mul P' Q Q', ← Place.mat_mul P' P Q]
  exact T.matrixRangeENNRank_mul_le μ (P'.maps P p) (P.maps Q h) (Q.maps Q' q)

theorem matrixRangeENNRank_mono (l) (P' : Place Λ V') (Q' : Place Λ W') (h : Entries (C.deg (b - a)) f) (e : ∀ᶠ i in τ.𝒰, ∃ u v, (f i).submatrix u v = f' i) :
    T.matrixRangeENNRank μ a b (P'.mat l Q' f') ≤ T.matrixRangeENNRank μ a b (P.mat l Q f) := by
  classical
  let m {α β : Type} (r : α → β → Prop) : Matrix α β A := .of fun x y => if r x y then 1 else 0
  obtain ⟨z, e⟩ := (skolem (P := fun i (z : (V' i → V i → Prop) × (W i → W' i → Prop)) => m z.1 * f i * m z.2 = f' i)).1 <|
    e.mono fun i ⟨u, v, e⟩ => ⟨((u · = ·), (· = v ·)), by ext; simp [← e, m, Matrix.mul_apply]⟩
  refine T.matrixRangeENNRank_factor μ P Q l P' Q' ?_ h ?_ e <;> exact (Entries.const C.one fun _ _ _ => (ite_eq_or_eq ..).symm).cast

theorem matrixRangeENNRank_full [DecidableEq Λ'] (l : Λ ⊕ Λ' ↪ Site) :
    T.matrixRangeENNRank μ a b ((P.prod (.full τ Λ')).mat l (Q.prod (.full τ Λ')) fun i => f i ⊗ₖ 1) = T.matrixRangeENNRank μ a b (P.mat (.trans .inl l) Q f) := by
  rw [Place.mat_kronecker, ← T.matrixRangeENNRank_submatrix μ (f := P.mat _ Q f) (.prodUnique _ Unit) (.prodUnique _ Unit)]
  congr 1; ext; simp [mat_full, ← Pi.one_def]

theorem matrixRangeENNRank_legs (l l') (P' : Place Λ' V) (Q' : Place Λ' W) (h : Entries (C.deg (b - a)) f) (e : card Λ = card Λ') :
    T.matrixRangeENNRank μ a b (P'.mat l' Q' f) ≤ T.matrixRangeENNRank μ a b (P.mat l Q f) := by
  classical
  wlog d : ∀ j k, l j ≠ l' k generalizing Λ Λ'
  · obtain ⟨m, d⟩ := exists_fresh_legs Λ ((Set.countable_range l).union (Set.countable_range l'))
    exact (this P Q m l' P' Q' e fun j k e => d j (.inr ⟨k, e.symm⟩)).trans (this P Q l m P Q rfl fun j k e => d k (.inl ⟨j, e⟩))
  let L : Λ ⊕ Λ' ↪ Site := ⟨_, l.injective.sumElim l'.injective d⟩
  let s (i : τ) := (Fintype.equivOfCardEq e).arrowCongr (.refl (Fin (τ.N i)))
  refine .trans (le_of_eq ?_) ((T.matrixRangeENNRank_mono μ _ _ L (.prod (.full τ Λ) P') (.prod (.full τ Λ) Q') (f' := fun i => 1 ⊗ₖ f i) (h.kronecker (.one C.one) (C.mul_mem · ·))
    (.of_forall fun i => ⟨fun v => (v.2, s i v.1), fun v => (v.2, s i v.1), by ext; simp [Matrix.one_apply]⟩)).trans (T.matrixRangeENNRank_full μ P Q L).le)
  rw [Place.mat_kronecker, ← T.matrixRangeENNRank_submatrix μ (f := P'.mat l' Q' f) (.uniqueProd _ Unit) (.uniqueProd _ Unit)]
  congr 1; ext; simp [mat_full, ← Pi.one_def]; rfl
end

def rank (n : ℕ) (a b : G) (f : ∀ i, Matrix (V i) (W i) A) : ℝ≥0∞ := ⨆ (P : Place (Fin n) V) (Q) (l), T.matrixRangeENNRank μ a b (P.mat l Q f)

theorem rank_eq (l) (P : Place Λ V) (Q : Place Λ W) (h : Entries (C.deg (b - a)) f) (e : card Λ = n := by simp) : T.rank μ n a b f = T.matrixRangeENNRank μ a b (P.mat l Q f) := by
  subst e
  exact le_antisymm (iSup₂_le fun _ _ => iSup_le fun _ => T.matrixRangeENNRank_legs μ _ _ _ _ _ _ h (by simp))
    (le_iSup₂_of_le P.fits.place Q.fits.place (le_iSup_of_le (Classical.arbitrary _) (T.matrixRangeENNRank_legs μ _ _ _ _ _ _ h (by simp))))

theorem rank_zero : T.rank μ n a b (fun i => (0 : Matrix (V i) (W i) A)) = 0 :=
  le_bot_iff.1 (iSup₂_le fun _ _ => iSup_le fun _ => (μ.eq_zero (by rintro _ ⟨m, rfl⟩; exact funext (by simp [mat_apply, act_zero]))).le)

variable (p : Fits V n) (q : Fits W n) (h : Entries (C.deg (b - a)) f)
include p q h

theorem rank_ne_top (fin : T.length μ a ≠ ⊤) : T.rank μ n a b f ≠ ⊤ := by
  rw [T.rank_eq μ (Classical.arbitrary _) p.place q.place h]
  exact ne_top_of_le_ne_top (by finiteness) (le_self_add.trans (T.matrixRangeENNRank_add_ker μ).le)

theorem rank_mono (e : ∀ᶠ i in τ.𝒰, ∃ u v, (f i).submatrix u v = f' i) : T.rank μ n a b f' ≤ T.rank μ n a b f :=
  iSup₂_le fun _ _ => iSup_le fun l => (T.matrixRangeENNRank_mono μ _ _ l _ _ h e).trans (T.rank_eq μ l p.place q.place h).ge

theorem rank_factor {u : ∀ i, Matrix (V' i) (V i) A} {v : ∀ i, Matrix (W i) (W' i) A} (k : Entries (C.deg (a - a')) u) (m : Entries (C.deg (b' - b)) v)
    (e : ∀ᶠ i in τ.𝒰, u i * f i * v i = f' i) : T.rank μ n a' b' f' ≤ T.rank μ n a b f :=
  iSup₂_le fun _ _ => iSup_le fun l => (T.matrixRangeENNRank_factor μ _ _ l _ _ k h m e).trans (T.rank_eq μ l p.place q.place h).ge

theorem rank_full : T.rank μ (n + s) a b (fun i => f i ⊗ₖ (1 : Matrix (Fin s → Fin (τ.N i)) (Fin s → Fin (τ.N i)) A)) = T.rank μ n a b f :=
  ((T.rank_eq μ (Classical.arbitrary _) _ _ (h.kronecker (.one C.one) (C.mul_mem · ·))).trans (T.matrixRangeENNRank_full μ p.place q.place _)).trans (T.rank_eq μ _ _ _ h).symm

theorem rank_copies (k : ℕ) : T.rank μ n a b (fun i => (1 : Matrix (Fin k) (Fin k) A) ⊗ₖ f i) = k * T.rank μ n a b f := by
  have l : Fin n ↪ Site := Classical.arbitrary _
  rw [T.rank_eq μ l p.place q.place h, T.rank_eq μ l (p.place.copies _) (q.place.copies _) (.kronecker (.one C.one) h (C.mul_mem · ·))]
  refine .trans ?_ ((T.matrixRangeENNRank_copies μ (ι' := Fin k)).trans (by rw [Fintype.card_fin]))
  congr 1; ext ⟨j, _⟩ ⟨j', _⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, boole_mul, ← map_zero Legs.mk]
  refine .trans (mk_congr fun i => ?_) (apply_ite Legs.mk ..)
  simp only [Place.stage_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single j (by simp +contextual), Finset.sum_comm, Fintype.sum_eq_single j' (by simp +contextual)]
  by_cases j = j' <;> simp [*]

theorem rank_times [∀ i, DecidableEq (U i)] (fin : T.length μ a ≠ ⊤) (lim : Tendsto (fun i => (card (U i) / τ.N i ^ s : ℝ)) τ.𝒰 (𝓝 t)) :
    (T.rank μ (n + s) a b fun i => f i ⊗ₖ (1 : Matrix (U i) (U i) A)).toReal = t * (T.rank μ n a b f).toReal := by
  let r (U : τ → Type) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] := (T.rank μ (n + s) a b fun i => f i ⊗ₖ (1 : Matrix (U i) (U i) A)).toReal
  have key {U U' : τ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [∀ i, Fintype (U' i)] [∀ i, DecidableEq (U' i)] {t t'}
      (u : Tendsto (fun i => (card (U i) / τ.N i ^ s : ℝ)) τ.𝒰 (𝓝 t)) (v : Tendsto (fun i => (card (U' i) / τ.N i ^ s : ℝ)) τ.𝒰 (𝓝 t')) {j k : ℕ}
      (l : j * t < k * t') : j * r U ≤ k * r U' := by
    have e {U : τ → Type} [∀ i, DecidableEq (U i)] : Entries (C.deg (b - a)) fun i => f i ⊗ₖ (1 : Matrix (U i) (U i) A) := h.kronecker (.one C.one) (C.mul_mem · ·)
    have x := Fits.of_tendsto u; have y := Fits.of_tendsto v
    have := T.rank_mono μ ((p.prod y).copies k) ((q.prod y).copies k) (a := a) (b := b) (f' := fun i => (1 : Matrix (Fin j) (Fin j) A) ⊗ₖ (f i ⊗ₖ (1 : Matrix (U i) (U i) A)))
      (.kronecker (.one C.one) e (C.mul_mem · ·)) <| ((u.const_mul _).eventually_lt (v.const_mul _) l).mono fun i l => by
        obtain ⟨g⟩ := Embedding.nonempty_of_card_le (α := Fin j × U i) (β := Fin k × U' i) (by
          rw [mul_div, mul_div, div_lt_div_iff_of_pos_right (by have := τ.N_pos i; positivity)] at l; simp; exact_mod_cast l.le)
        refine ⟨fun v => ((g (v.1, v.2.2)).1, v.2.1, (g (v.1, v.2.2)).2), fun v => ((g (v.1, v.2.2)).1, v.2.1, (g (v.1, v.2.2)).2), Matrix.ext fun v w => ?_⟩
        have := g.injective.eq_iff (a := (v.1, v.2.2)) (b := (w.1, w.2.2))
        simp only [Prod.ext_iff] at this; simp [Matrix.one_apply]; grind
    rw [T.rank_copies μ (p.prod x) (q.prod x) e, T.rank_copies μ (p.prod y) (q.prod y) e] at this
    simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (T.rank_ne_top μ (p.prod y) (q.prod y) e fin)) this
  have one : Tendsto (fun i : τ => (card (Fin s → Fin (τ.N i)) / τ.N i ^ s : ℝ)) τ.𝒰 (𝓝 1) := by simp [NeZero.ne]
  rw [← T.rank_full μ p q h (s := s)]
  have t0 : 0 ≤ t := ge_of_tendsto' lim fun _ => by positivity
  have cut {x y : ℝ} (p : 0 ≤ x) (l : x < y) : ∃ j k : ℕ, j * x < k ∧ k < j * y := by
    obtain ⟨j, m⟩ := exists_nat_gt (1 / (y - x))
    rw [div_lt_iff₀ (sub_pos.2 l)] at m
    exact ⟨j, ⌊j * x⌋₊ + 1, Nat.lt_succ_floor _, by have := Nat.floor_le (a := j * x) (by positivity); push_cast; linarith⟩
  change r U = t * r fun i => Fin s → Fin (τ.N i)
  have c := (continuous_mul_const (r fun i => Fin s → Fin (τ.N i))).continuousWithinAt (x := t) (s := .univ)
  have r0 : 0 ≤ r fun i => Fin s → Fin (τ.N i) := ENNReal.toReal_nonneg
  refine le_antisymm (ge_of_tendsto (c.mono (Set.subset_univ (.Ioi t))) (eventually_nhdsWithin_of_forall fun y l => ?_))
    (le_of_tendsto (c.mono (Set.subset_univ (.Iio t))) (eventually_nhdsWithin_of_forall fun y l => ?_))
  · obtain ⟨j, k, u, v⟩ := cut t0 l
    have := key lim one (j := j) (k := k) (by simpa)
    exact le_of_mul_le_mul_left (a := (j : ℝ)) (by nlinarith) (by rcases j with _ | j; exacts [by simp at u v; linarith, by positivity])
  obtain y0 | y0 := le_total y 0
  · exact (mul_nonpos_of_nonpos_of_nonneg y0 r0).trans ENNReal.toReal_nonneg
  obtain ⟨j, k, u, v⟩ := cut y0 l
  have := key one lim (j := k) (k := j) (by simpa)
  exact le_of_mul_le_mul_left (a := (j : ℝ)) (by nlinarith) (by rcases j with _ | j; exacts [by simp at u v; linarith, by positivity])

end Graded.Mod
end Arakelov
