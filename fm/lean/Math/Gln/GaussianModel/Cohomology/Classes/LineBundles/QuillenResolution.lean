import Gln.GaussianModel.Cohomology.Classes.Basic
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution

namespace GaussianCohomology.ClassSpace.Line
open RamanujanBound Variety Rep Function Finset

variable {k : Type} [Field k] {Z : Variety k} {σ : Type} [Fintype σ] [LinearOrder σ] {s : σ → Z.Form} {D : ℕ → ℤ → Z.G} {M : Z.Mod} {t : ℤ} {r : ℕ}

variable (s D) in
structure Straight (M : Z.Mod) (t : ℤ) (r : ℕ) : Prop where
  good (m) {a} : t ≤ a → M.Good (D m a)
  exact (m) {a} {p : ℕ} : t < a + p → M.KoszulExact s p (D m a)
  zero {m a c} {p : ℕ} : a + p = t → p < r → M.Cochain s p (D m a) c → Koszul.d (fun i => (s i).val) c = 0 → c = 0

variable (hD : ∀ m a (T : Finset σ), D m a + ∑ i ∈ T, (s i).deg = D m (a + #T))
include hD

theorem top_cochain {m a} {x : M} (h : x ∈ M.deg (D m a)) : M.Cochain s (Fintype.card σ) (D m (a - Fintype.card σ)) (Pi.single univ x) ∧
    Koszul.d (fun i => (s i).val) (Pi.single univ x) = 0 := by
  refine ⟨⟨fun T => ?_, fun T n => Pi.single_eq_of_ne (by rintro rfl; exact n rfl) _⟩, funext fun T => sum_eq_zero fun i _ => ?_⟩
  · obtain rfl | n := eq_or_ne T univ <;> simp [*]
  · simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)]

theorem Straight.mem (h : Straight s D M t r) {m} {A : Submodule Z.A M} (b : ∀ x ∈ M.deg (D m t), x ∈ A) : ∀ a, t ≤ a → ∀ x ∈ M.deg (D m a), x ∈ A := by
  refine Int.leInduction b fun a l ih x hx => ?_
  obtain ⟨c, z⟩ := top_cochain hD hx
  obtain e | ⟨q, b, -, hb, e⟩ := (h.exact m (by omega)).cases c z <;> replace e := congrFun e univ <;> rw [Pi.single_eq_same] at e
  · simp [e]
  refine e ▸ sum_mem fun i hi => zsmul_mem (A.smul_mem _ (ih _ (M.mem_of_eq (hb.mem _) ?_))) _
  have := card_erase_add_one hi
  rw [card_univ] at this
  rw [hD]; congr 1; omega

theorem Straight.ker (h : Straight s D M t r) (hs : Z.NoZero s) [Nonempty σ] (null : ∀ (N : Z.Mod), (∀ m, ∀ a ≥ t, N.deg (D m a) = ⊥) → Z.Null N)
    {L : Z.Mod} (u : L ⟶ M) (b : ∀ m, Set.BijOn u.hom (L.deg (D m t)) (M.deg (D m t))) (good : ∀ m a, t < a + Fintype.card σ → L.Good (D m a)) :
    Z.Null (M ⧸ u.hom.range) ∧ Straight s D (Mod.ker u) (t + 1) (r + 1) := by
  have onto (m) := h.mem hD (m := m) (A := u.hom.range) fun x hx => ((b m).surjOn hx).imp fun _ => And.right
  have n := null (Mod.coker u) fun m a l => Mod.quot_deg_eq_bot (onto m a l)
  have pos := Fintype.card_pos (α := σ)
  have key {m a c} {p : ℕ} (l : t < a + p) (hc : (Mod.ker u).Cochain s p (D m a) c) (z : Koszul.d (fun i => (s i).val) c = 0) :
      c = 0 ∨ ∃ q b, q + 1 = p ∧ L.Cochain s q (D m a) b ∧ Koszul.d (fun i => (s i).val) b = u.hom.ker.subtype ∘ c ∧
        Koszul.d (fun i => (s i).val) (u.hom ∘ b) = 0 := by
    obtain big | le := lt_or_ge (Fintype.card σ) p
    · exact .inl (hc.eq_zero fun T e => by have := T.card_le_univ; omega)
    obtain e | ⟨q, b, e, hb, d⟩ := (Mod.koszulExact_of_good hs fun T _ => hD m a T ▸ good m _ (by omega)).cases (hc.map (L.incl u.hom.ker))
      (by rw [Koszul.d_comp, z]; rfl)
    · exact .inl (funext fun T => Subtype.ext (congrFun e T))
    · exact .inr ⟨q, b, e, hb, d, by rw [Koszul.d_comp, d]; exact funext fun T => (c T).2⟩
  refine ⟨n, fun m a l => Mod.good_ker u n (good m a (by omega)) (h.good m (by omega)) (onto m a (by omega)), fun m a p l c hc z => ?_, fun {m a c p} e l hc z => ?_⟩
  · obtain rfl | ⟨q, b, rfl, hb, d, z⟩ := key (by omega) hc z
    · exact ⟨0, map_zero _⟩
    obtain ⟨w, e⟩ : ∃ w, Koszul.d (fun i => (s i).val) (u.hom ∘ w) = u.hom ∘ b := by
      obtain e | ⟨o, w, rfl, hw, e⟩ := (h.exact m (by omega)).cases (hb.map u) z
      · exact ⟨0, by rw [e, Koszul.d_comp]; ext; simp⟩
      obtain ⟨w, -, rfl⟩ := hw.lift u fun T e => onto m (a + #T) (by omega) _ (hD m a T ▸ hw.mem T)
      exact ⟨w, e⟩
    rw [Koszul.d_comp] at e
    refine ⟨fun T => ⟨(b - Koszul.d (fun i => (s i).val) w) T, by simpa [sub_eq_zero] using congrFun e.symm T⟩, u.hom.ker.subtype_injective.comp_left ?_⟩
    exact (Koszul.d_comp ..).symm.trans (show Koszul.d (fun i => (s i).val) (b - Koszul.d (fun i => (s i).val) w) = _ by rw [map_sub, Koszul.d_d, sub_zero, d])
  · obtain rfl | ⟨q, w, rfl, hw, d, z⟩ := key (by omega) hc z
    · rfl
    obtain rfl := hw.eq_zero fun T e => (b m).injOn (L.mem_of_eq (hw.mem T) (by rw [hD]; congr 1; omega)) (zero_mem _)
      ((congrFun (h.zero (by omega) (by omega) (hw.map u) z) T).trans u.hom.map_zero.symm)
    rw [map_zero] at d
    exact funext fun T => Subtype.ext (congrFun d.symm T)

theorem Straight.cl_mem [Z.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] (A : Submodule ℝ (ClassSpace Z R)) (hs : Z.NoZero s) [Nonempty σ]
    (null : ∀ t (N : Z.Mod), (∀ m, ∀ a ≥ t, N.deg (D m a) = ⊥) → Z.Null N)
    (cover : ∀ (E : Z.Rep R) t, E.IsSheaf → (∀ m, E.Good (D m t)) → ∃ (L : Z.Rep R) (u : L ⟶ E), L.IsSheaf ∧ L.cl ∈ A ∧
      (∀ m, Set.BijOn u.hom (L.deg (D m t)) (E.deg (D m t))) ∧ ∀ m a, t < a + Fintype.card σ → L.Good (D m a))
    (q : ℕ) {E : Z.Rep R} (e : E.IsSheaf) (h : Straight s D E.toMod t r) (l : Fintype.card σ < r + q) : E.cl ∈ A := by
  induction q generalizing E t r with
  | zero =>
    rw [cl_of_null (null t E.toMod fun m a l => eq_bot_iff.2 (h.mem hD (A := ⊥) (fun x hx => ?_) a l))]
    · exact A.zero_mem
    obtain ⟨c, z⟩ := top_cochain hD hx
    simpa using congrFun (h.zero (by omega) (by omega) c z) univ
  | succ q ih =>
    obtain ⟨L, u, f, m, b, g⟩ := cover E t e fun m => h.good m le_rfl
    obtain ⟨n, h'⟩ := h.ker hD hs (null t) u.mod b g
    have sh := Rep.Short.of_shortExact (fromKer u) u (.ker n)
    rw [sh.cl (sh.isSheaf₁ f e) e] at m
    exact (A.add_mem_iff_right (ih (sh.isSheaf₁ f e) h' (by omega))).1 m

end GaussianCohomology.ClassSpace.Line
