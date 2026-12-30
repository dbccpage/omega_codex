import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.LocalDataOverBlocks
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

structure IsFlaggedData (P : Loc F n R) : Prop where
  loc : IsLoc P
  tri : ∀ v g, (P.c v g).y ∈ Gal.tri n R (up v.1)
  diag : ∀ v g i, (P.c v g).y i i = P.δ v g i
  tors : ∀ (v : WildPrime F) (g : Dec v.1) (j : Fin n), ↑g ∈ Tors v.1 → (P.c v g).e j = (0 : R)

structure Good (V : Set (WildPrime F)) (δ' : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → R) (y' : ∀ v : WildPrime F, Dec v.1 → Mat n R) : Prop where
  chr : ∀ v ∈ V, ∀ i, IsChar fun g => δ' v g i
  tri : ∀ v ∈ V, ∀ g, y' v g ∈ Gal.tri n R (up v.1)
  diag : ∀ v ∈ V, ∀ g i, y' v g i i = δ' v g i
  one : ∀ v ∈ V, y' v 1 = 1
  mul : ∀ v ∈ V, ∀ g h, y' v (g * h) = y' v g * y' v h
  cont : ∀ v ∈ V, ∀ i k, IsCont R fun g => y' v g i k

def ratio (P : Loc F n R) (δ' : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → R) (v : WildPrime F) (g : Dec v.1) (j : Fin n) : R :=
  ∏ i : Fin (n + 1) with j.1 < i.1, δ' v g i * P.δ v g⁻¹ i

def repl (P : Loc F n R) (V : Set (WildPrime F)) (δ' : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → R) (y' : ∀ v : WildPrime F, Dec v.1 → Mat n R) : Loc F n R :=
  ⟨⟨P.w, fun v g i => if v ∈ V then δ' v g i else P.δ v g i⟩, P.t,
    fun v g => if v ∈ V then ⟨y' v g, fun j => (P.c v g).e j * ratio P δ' v g j⟩ else P.c v g⟩

variable {P : Loc F n R} {V : Set (WildPrime F)} {δ' : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → R} {y' : ∀ v : WildPrime F, Dec v.1 → Mat n R}

theorem replace_t_eq : (repl P V δ' y').t = P.t := rfl
theorem replace_delta_of_mem {v} (m : v ∈ V) (g i) : (repl P V δ' y').δ v g i = δ' v g i := if_pos m
theorem δ_not {v} (m : v ∉ V) (g i) : (repl P V δ' y').δ v g i = P.δ v g i := if_neg m
theorem replace_c_of_mem {v} (m : v ∈ V) (g) : (repl P V δ' y').c v g = ⟨y' v g, fun j => (P.c v g).e j * ratio P δ' v g j⟩ := if_pos m
theorem replace_c_of_notMem {v} (m : v ∉ V) (g) : (repl P V δ' y').c v g = P.c v g := if_neg m

theorem IsFlaggedData.char_one (H : IsFlaggedData P) (v : WildPrime F) (i) : P.δ v 1 i = 1 := by
  rw [← H.diag, (H.loc.comp v).one, El.one_y, Matrix.one_apply_eq]

theorem IsFlaggedData.char_inv (H : IsFlaggedData P) (v : WildPrime F) (g i) : P.δ v g i * P.δ v g⁻¹ i = 1 :=
  ((H.loc.chr v i).mul g g⁻¹).symm.trans (by rw [mul_inv_cancel, H.char_one])

theorem IsFlaggedData.inv_char (H : IsFlaggedData P) (v : WildPrime F) (g i) : P.δ v g⁻¹ i * P.δ v g i = 1 := by rw [mul_comm, H.char_inv]

theorem IsFlaggedData.repl (H : IsFlaggedData P) (G : Good V δ' y') : IsFlaggedData (repl P V δ' y') := by
  have inv_tors (v : WildPrime F) (g : Dec v.1) (i) (m : ↑g ∈ Tors v.1) : P.δ v g⁻¹ i = 1 := by
    have := H.inv_char v g i
    rwa [(H.loc.chr v i).tors g m, mul_one] at this
  refine ⟨⟨fun v i => ?_, fun v => ?_, fun v g m => ?_⟩, fun v g => ?_, fun v g i => ?_, fun v g j m => ?_⟩ <;> by_cases a : v ∈ V
  · simpa only [replace_delta_of_mem a] using G.chr v a i
  · simpa only [δ_not a] using H.loc.chr v i
  · refine ⟨?_, fun g h => ?_, ?_⟩
    · rw [replace_c_of_mem a]
      exact El.ext (G.one v a) (funext fun j => mul_eq_zero_of_left (congrArg (·.e j) (H.loc.comp v).one) _)
    · have q (j) := congrArg (·.e j) ((H.loc.comp v).mul g h)
      simp only [replace_c_of_mem a]
      refine El.ext ((G.mul v a g h).trans (triangularAlgebraMul_eq_mul_of_triangular _ (G.tri v a g) (G.tri v a h)).symm) (funext fun j => ?_)
      have r : ratio P δ' v (g * h) j = ratio P δ' v g j * ratio P δ' v h j := by
        rw [ratio, ratio, ratio, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [(G.chr v a i).mul, mul_inv_rev, (H.loc.chr v i).mul]; ring
      have one (g) : ratio P δ' v g j * (∏ i : Fin (n + 1) with j.1 < i.1, P.δ v g i) = ∏ i : Fin (n + 1) with j.1 < i.1, δ' v g i := by
        rw [ratio, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [mul_assoc, H.inv_char, mul_one]
      replace q := q j
      simp only [groupLaw₂, defect_tri _ (H.tri v g) (H.tri v h), minor_tri _ (H.tri v _), H.diag] at q
      simp only [replace_t_eq, groupLaw₂, defect_tri _ (G.tri v a g) (G.tri v a h), minor_tri _ (G.tri v a _), G.diag v a, q, r, ← one]
      ring
    · rintro (⟨i, k⟩ | j) <;> simp only [replace_c_of_mem a, ElementCoordinate.val]
      · exact (G.cont v a i k).sub (.const _)
      · exact ((H.loc.comp v).cont (.e j)).mul (.prod _ fun i _ => (G.chr v a i).cont.mul ((H.loc.chr v i).cont.comp continuous_inv))
  · rw [replace_t_eq, show (LocalDataOverBlocks.repl P V δ' y').c v = P.c v from funext (replace_c_of_notMem a)]; exact H.loc.comp v
  · have d (i) : y' v g i i = 1 := (G.diag v a g i).trans ((G.chr v a i).tors g m)
    have e (j) : (P.c v g).e j = 0 := H.tors v g j m
    simp only [replace_c_of_mem a]
    refine ⟨?_, fun j => ?_⟩
    · rw [FlaggedLoci.det_tri _ (G.tri v a g)]; simp [d]
    · simp [El.a, minor_tri _ (G.tri v a g), d, e]
  · simpa only [replace_c_of_notMem a, replace_t_eq] using H.loc.tors v g m
  · simpa only [replace_c_of_mem a] using G.tri v a g
  · simpa only [replace_c_of_notMem a] using H.tri v g
  · simpa only [replace_c_of_mem a, replace_delta_of_mem a] using G.diag v a g i
  · simpa only [replace_c_of_notMem a, δ_not a] using H.diag v g i
  · simp [replace_c_of_mem a, H.tors v g j m]
  · simpa only [replace_c_of_notMem a] using H.tors v g j m

theorem map_replace (f : R →+* R') : (repl P V δ' y').map f = repl (P.map f) V (fun v g i => f (δ' v g i)) (fun v g => (y' v g).map f) := by
  ext <;> simp [repl, ratio, apply_ite f] <;> split_ifs <;> simp [map_prod]

theorem replace_replace_self (H : IsFlaggedData P) (G : Good V δ' y') : repl (repl P V δ' y') V (fun v g i => P.δ v g i) (fun v g => (P.c v g).y) = P := by
  refine Loc.ext rfl (funext₃ fun v g i => ?_) rfl (funext₂ fun v g => ?_) <;> by_cases a : v ∈ V <;> simp [repl, a]
  refine El.ext rfl (funext fun j => ?_)
  dsimp only
  rw [mul_assoc, ratio, ratio, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
  intro i _
  simp only [a, if_true]
  calc δ' v g i * P.δ v g⁻¹ i * (P.δ v g i * δ' v g⁻¹ i) = (δ' v g i * δ' v g⁻¹ i) * (P.δ v g⁻¹ i * P.δ v g i) := by ring
    _ = 1 := by rw [H.inv_char, ← (G.chr v a i).mul, mul_inv_cancel, ← G.diag v a, G.one v a, Matrix.one_apply_eq, one_mul]

variable {O : Type} [CommRing O] [IsScal p O] [Algebra O R] [IsCNL R]

theorem IsFlaggedData.le_ker {Q : Loc F n R} (H : IsFlaggedData Q) (f : 𝕃 O F n →ₐ[O] R) [IsLocalHom f] (e : (uL O F n).map f = Q)
    {𝔠 : Cond F} (z : ∀ j : Fin n, j.1 ∈ 𝔠.zero → Q.t j = 0) (c : ∀ v g (i k : Fin (n + 1)), Across (𝔠.cut v) i k → (Q.c v g).y i k = 0) (t : 𝔠.tie = ∅)
    (m : 𝔠.modp → ∀ a ∈ maximalIdeal O, algebraMap O R a = 0) (w : Q.w = 0)
    (wt : ∀ (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)) (h : ℤ), 𝔠.wt v i = some h → g.1.1 ∈ v.1.place.I → Q.δ v g i = epow O g.1 h) :
    𝔠.loc O n ≤ RingHom.ker f := by
  refine sup_le ((locs_le_ker_iff_isLoc f).2 (e ▸ H.loc)) ?_
  rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, e, Cond.ideal, Ideal.span_eq_bot]
  intro r h
  cases h with
  | w => exact w
  | tri v g i k a => exact H.tri v g i k a
  | chr v g i => exact sub_eq_zero.2 (H.diag v g i)
  | tors v g j a => exact H.tors v g j a
  | wt v g i h a b => exact sub_eq_zero.2 (wt v g i h a b)
  | zero j a => exact z j a
  | cut v g i k a => exact c v g i k a
  | half v g i k a => simp [t] at a
  | tie v g i k a => simp [t] at a
  | modp a b c => exact m b a c

theorem flag_of {𝔠 : Cond F} (f : 𝕃 O F n →ₐ[O] R) [IsLocalHom f] (l : 𝔠.loc O n ≤ RingHom.ker f) : IsFlaggedData ((uL O F n).map f) :=
  ⟨FlaggedLoci.isLoc l, FlaggedLoci.y_tri l, FlaggedLoci.y_diag l, fun v g j m => FlaggedLoci.eqn l (.tors v g j m)⟩

end ArtinAllFieldsProofs.LocalDataOverBlocks
