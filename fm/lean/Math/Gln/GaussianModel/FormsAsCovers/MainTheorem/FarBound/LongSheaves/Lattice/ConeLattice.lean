import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.SubquotientPieces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ClosedFamily
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ContractedLetters
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ContractedRing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words
open Far.Cone hiding Chain coarse twists contracted
open Boxes (Surface Cross Sheet)
open Ser (C)
open scoped NNReal

variable {K F F' P : Type} [OpField K] [OpField F] [OpField F'] [Consts K F] {S : Surface K F P} {r k n a w : ℕ} {D₁ : S.Excess} {f R : P → ℝ} {X : Cross S f} {B : Sheet S r D₁}

def HasAxes (B : Sheet S r D₁) (T : Set (Module.End B.V.R B.N)) : Prop := ∀ ⦃L⦄, L ∈ S.cone → ∃ x : Fin (r + 1) → Module.End B.V.R B.N, (∀ i j, Commute (x i) (x j)) ∧ (∀ i, x i ∈ T) ∧
  (∀ i D, (B.rows.row D).map (x i) ≤ B.rows.row (D + L)) ∧ ∀ E ∈ S.cone, 0 ≤ E + (r + 1) • L → ∀ D ∈ S.cone, B.rows.row D ≤ ⨆ i, (B.rows.row (D + (E + r • L))).map (x i)

theorem exists_copy (B : Sheet S r D₁) [Variable B.φ] {T} (own : HasAxes B T) (ext : ∃ L : Module.End B.V.R B.N →+* Module.End B.V.R (Amb B.φ), ∀ x ∈ T,
    (∀ z, Commute (L x) (induced B.φ z)) ∧ ∀ n, L x ∘ₗ into B.φ n = into B.φ n ∘ₗ x) : ∃ B' : Graded S r D₁ (induced B.φ), B'.rows.u = B.rows.u ∧
    ∀ n a, B'.rel n a X = graded B.φ fun i => if i < n then X.bot B a a 0 else X.top B 0 := by
  obtain ⟨L, ext⟩ := ext
  have len (Z) : length B.V (Submodule.map (into B.φ 0) Z) ⊥ = length B.V Z ⊥ := by
    rw [Gauge.map_bot, LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective (g := out B.φ 0) fun v => by simp)]
  have takes {x y Z Z'} (c : y ∘ₗ into B.φ 0 = into B.φ 0 ∘ₗ x) (l : Submodule.map x Z ≤ Z') : (Submodule.map (into B.φ 0) Z).map y ≤ Submodule.map (into B.φ 0) Z' := by
    rw [← Submodule.map_comp, c, Submodule.map_comp]; exact Submodule.map_mono l
  refine ⟨⟨⟨fun D => (B.rows.row D).map (into B.φ 0), B.rows.u, B.rows.pos, fun _ _ l => Submodule.map_mono (B.rows.mono l), fun D m s => takes (LinearMap.ext (C_into _)) (B.rows.keeps D m s),
    fun m => (B.rows.large m).trans (len _).ge, fun m => (len _).trans_le (B.rows.small m), fun a b c => (Submodule.map_mono (B.rows.skoda a b c)).trans (Submodule.map_sup ..).le, fun m => ?_⟩,
    (into B.φ 0 ∘ₗ out B.φ ·), ?_⟩, rfl, fun n a => iSup_congr fun i => ?_⟩
  · obtain ⟨x, comm, central, keeps, onto⟩ := own m
    have eq (i) : L (x i) ∘ₗ into B.φ 0 = into B.φ 0 ∘ₗ x i := (ext _ (central i)).2 0
    exact ⟨(L <| x ·), fun i j => (comm i j).map L, fun i _ => (ext _ (central i)).1 _, fun i D => takes (eq i) (keeps i D), fun E a b D c =>
      (Submodule.map_mono (onto E a b D c)).trans_eq (by simp only [Submodule.map_iSup, ← Submodule.map_comp, eq])⟩
  · rintro m n x D _ ⟨v, -, rfl⟩; by_cases e : m = n <;> simp [var_into, e, -map_pow]
  have top (D) : (⨆ k : ℕ, (B.rows.row (D + k • X.A)).map (into B.φ 0)).map (induced B.φ (var F ^ i)) = (X.top B D).map (into B.φ i) := by
    rw [← Submodule.map_iSup, ← Submodule.map_comp]; exact congrArg (Submodule.map · _) (LinearMap.ext fun v => (var_into v).trans (by rw [zero_add]))
  dsimp only; split_ifs
  exacts [(Submodule.map_sup ..).trans ((congrArg₂ (· ⊔ ·) (top _) (top _)).trans (Submodule.map_sup ..).symm), top 0]

variable (B) in
def wilds [Variable B.φ] (Q : Set Site) : Subring (Module.End B.V.R B.N) where
  carrier := {x | ∃ x' : Module.End B.V.R (Amb B.φ), (∀ n v, x' (into B.φ n v) = into B.φ n (x v)) ∧ ∀ y : Ser F, GaussianFoundations.Laurent.Lies Qᶜ y → Commute x' (induced B.φ y)}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨x, a, b⟩ => ⟨-x, by simp [a], fun y m => (b y m).neg_left⟩
  add_mem' := fun ⟨x, a, b⟩ ⟨z, c, d⟩ => ⟨x + z, by simp [a, c], fun y m => (b y m).add_left (d y m)⟩
  mul_mem' := fun ⟨x, a, b⟩ ⟨z, c, d⟩ => ⟨x * z, by simp [a, c], fun y m => (b y m).mul_left (d y m)⟩

theorem exists_wilds (ι : F →ₒ F') {ψ : F' →+* Module.End B.V.R B.N} (eq : ∀ x, ψ (ι x) = B.φ x) (own : HasAxes B {x | ∀ a, Commute x (ψ a)}) :
    ∃ (_ : Variable B.φ) (G : Graded S r D₁ (induced B.φ)), G.rows.u = B.rows.u ∧ (∀ n a, G.rel n a X = graded B.φ fun i => if i < n then X.bot B a a 0 else X.top B 0) ∧
      ∀ Q, (∀ x, (∀ a, Commute x (ψ a)) → x ∈ wilds B Q) ∧ ∀ s, GaussianFoundations.Laurent.Lies Q s → ψ s ∈ wilds B Q := by
  obtain ⟨h, L, ext⟩ := exists_variable ψ
  let k : Variable B.φ := { h with
    induced := h.induced.comp (Ser.map ι).toRingHom
    C_into x v := eq x ▸ (congrArg (h.induced · _) (Ser.map_C ι)).trans (h.C_into _ v)
    var_into v := Eq.trans (congrArg (h.induced · _) ((map_pow ..).trans (congrArg (· ^ _) (show Ser.map ι (var F) = var F' by simp [var, Ser.map_t])))) (h.var_into v) }
  obtain ⟨G, size, rel⟩ := exists_copy (X := X) B own ⟨L, fun x m => ⟨fun _ => (ext x m).1 _, (ext x m).2⟩⟩
  exact ⟨k, G, size, rel, fun Q => ⟨fun x m => ⟨L x, fun n => LinearMap.congr_fun ((ext x m).2 n), fun _ _ => (ext x m).1 _⟩,
    fun s m => ⟨h.induced (C s), fun _ => h.C_into s, fun y l => ((lies_C.2 m).apart (l.of (y := Ser.map ι y) fun g e => by rw [← map_smul, e]) disjoint_compl_right).commute.map h.induced⟩⟩⟩

namespace TwistedSubquotient
variable {A v : P → ℝ} {Λ c : ℕ}

variable (X A R v Λ c) in
structure Fits : Prop where
  mem : A ∈ S.cone ∧ R ∈ S.cone ∧ v ∈ S.cone
  le : A ≤ X.A ∧ R⁺ ≤ X.A ∧ v⁺ ≤ X.A
  pos : 0 < Λ
  ge : X.A ≤ Λ • v⁺ + c • R⁺

variable (β : TwistedSubquotient B.rows.bundle A R k) (fits : Fits R X A v Λ c) (n w) (T : ℕ →o ℕ)

include fits in
theorem Fits.cone (a b : ℕ) : a • v⁺ + b • R⁺ ∈ S.cone := add_mem (nsmul_mem (S.sup_mem fits.mem.2.2 (zero_mem _)) a) (nsmul_mem (S.sup_mem fits.mem.2.1 (zero_mem _)) b)

include fits in
theorem exhaust (D) (m a : ℕ) : β.Y.row (D + m • R⁺) ≤ β.Y.piece R D ⊓ β.Y.row (D + a • R⁺ + (m * (w + 1)) • X.A) :=
  le_inf (β.Y.le_piece m) <| β.Y.mono <| add_le_add (le_add_of_nonneg_right (nsmul_nonneg (posPart_nonneg R) a))
    ((nsmul_le_nsmul_right fits.le.2.1 m).trans (nsmul_le_nsmul_left X.nonneg (Nat.le_mul_of_pos_right m w.succ_pos)))

def chain : Far.Cone.Chain (Far.Cone.coarse X.degrees (w + 1)) (Far.Cone.twists R X (w + 1)) n :=
  have next (Z : Twisted B.rows.bundle) {e i x} (m : x ∈ (Far.Cone.twists R X (w + 1)).sec e) :
      (Z.piece R ((i * (w + 1) * Λ) • v⁺)).map (B.φ x) ≤ Z.piece R (((i + e) * (w + 1) * Λ) • v⁺) := m.elim fun _ m =>
    (Z.map_piece fits.mem.2.1 (nsmul_mem X.mem _) m).trans <| iSup_le fun a => Z.le_piece (a + e * (w + 1) * c) (by grw [fits.ge]; exact le_of_eq (by module))
  { V := B.V, N := B.N, φ := B.φ
    row i m := β.Y.piece R ((i * (w + 1) * Λ) • v⁺) ⊓ β.Y.row ((i * (w + 1) * Λ) • v⁺ + (k + r + T i) • R⁺ + (m * (w + 1)) • X.A)
    finite i m := have mem := add_mem (fits.cone (i * (w + 1) * Λ) (k + r + T i)) (nsmul_mem X.mem (m * (w + 1)))
      B.rows.bundle.ne_top (add_mem mem (nsmul_mem fits.mem.1 _)) (inf_le_right.trans (β.top mem)) _
    keeps := fun ⟨x, y⟩ _ ⟨a, b⟩ => ⟨next _ y ⟨_, a, rfl⟩, β.Y.mono ((add_assoc ..).trans_le (add_le_add (add_le_add (nsmul_le_nsmul_left (posPart_nonneg v) (by gcongr; omega))
      (nsmul_le_nsmul_left (posPart_nonneg R) (add_le_add le_rfl (T.mono le_self_add)))) (le_of_eq (by module)))) (β.Y.keeps _ (nsmul_mem X.mem _) x ⟨_, b, rfl⟩)⟩
    lo i := β.N.piece R ((i * (w + 1) * Λ) • v⁺)
    stable m a := next _ m.2 ⟨_, a, rfl⟩
    le _ := iSup_mono fun m => (β.le _).trans (β.exhaust w fits _ m _)
    onto _ _ := Gauge.eq_zero _ <| inf_le_left.trans <| (β.spans fits.mem.2.1 (nsmul_mem (S.sup_mem fits.mem.2.2 (zero_mem _)) _)).trans <| sup_le_sup_right
      (le_inf (β.Y.le_piece (k + r) le_rfl) <| β.Y.mono <| le_add_of_le_of_nonneg (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg R) le_self_add)) (nsmul_nonneg X.nonneg _)) _ }

theorem chain_hi (i) : (β.chain n w fits T).hi i = β.Y.piece R ((i * (w + 1) * Λ) • v⁺) := (iSup_le fun _ => inf_le_left).antisymm (iSup_mono fun m => β.exhaust w fits _ m _)

variable [h : Variable B.φ]

instance : Variable (β.chain n w fits T).φ := h

theorem inside {G : Graded S r D₁ (induced B.φ)} (rel : ∀ n a, G.rel n a X = graded B.φ fun i => if i < n then X.bot B a a 0 else X.top B 0) {e : ℕ → ℝ≥0}
    (each : ∀ i < n, length B.V (β.Y.piece R ((i * (w + 1) * Λ) • v⁺) ⊓ X.bot B a a 0) (β.N.piece R ((i * (w + 1) * Λ) • v⁺)) ≤ e i) :
    Inside n a X (∑ i ∈ .range n, e i : ℝ≥0) (β.chain n w fits T).lat G := by
  have top (i) : (β.chain n w fits T).hi i ≤ X.top B 0 :=
    (β.chain_hi ..).trans_le <| iSup_le fun m => (β.top (fits.cone ..)).trans <|
      B.rows.bundle.row_le_loc X.toChart (i * (w + 1) * Λ + m + k) (by grw [fits.le.2.2, fits.le.2.1, fits.le.1]; exact le_of_eq (by module))
  have eq : (β.chain n w fits T).lat.hi = graded B.φ (β.chain n w fits T).hi := Far.Cone.Chain.hi_eq _
  refine ⟨Gauge.eq_zero _ (eq.trans_le ((graded_mono top).trans (rel 0 a).ge)), ?_⟩
  replace eq : @Eq (Submodule B.V.R (Amb B.φ)) _ _ := (congrArg₂ (α := Submodule B.V.R (Amb B.φ)) (· ⊓ ·) eq (rel n a)).trans graded_inf.symm
  refine (congrArg (length B.V · (graded B.φ (β.chain n w fits T).cut)) eq).trans_le <|
    (gauge_graded (φ := B.φ) (Y := (β.chain n w fits T).cut) (n := n) fun i l => ?_).trans_le <|
    (Finset.sum_le_sum (g := fun i => (e i : ENNReal)) fun i m => ?_).trans (by rw [ENNReal.ofReal_coe_nnreal]; simp)
  · exact Gauge.eq_zero _ (inf_le_left.trans (ite_eq_right l.not_gt).ge)
  have l := Finset.mem_range.1 m
  exact (Gauge.mono _ (inf_le_inf (β.chain_hi ..).le (ite_eq_left l).le) (ite_eq_left l).ge).trans (each i l)

theorem keeps {x : Module.End B.V.R B.N} {x' : Module.End B.V.R (Amb B.φ)} (same : ∀ n v, x' (into B.φ n v) = into B.φ n (x v))
    (each : ∀ D, (β.Y.row D).map x ≤ β.Y.row D ∧ (β.N.row D).map x ≤ β.N.row D) : x' ∈ (β.chain n w fits T).lat.base.ring := by
  have one {Z : Twisted B.rows.bundle} (k : ∀ D, (Z.row D).map x ≤ Z.row D) (D) : Z.piece R D ≤ (Z.piece R D).comap x :=
    iSup_le fun n _ m => Z.le_piece n le_rfl (k _ ⟨_, m, rfl⟩)
  have two {Z} (k : ∀ i, Z i ≤ (Z i).comap x) : graded B.φ Z ≤ (graded B.φ Z).comap x' := graded_le.2 fun i v m => Set.mem_of_eq_of_mem (s := graded B.φ Z) (same i v) (into_mem (k i m))
  have top (i) : (β.chain n w fits T).hi i ≤ ((β.chain n w fits T).hi i).comap x := β.chain_hi n w fits T i ▸ one (each · |>.1) _
  refine ⟨fun _ m => (Far.Cone.Chain.hi_eq _).ge (two top ((Far.Cone.Chain.hi_eq _).le m)), two fun i => ?_⟩
  unfold Far.Cone.Chain.cut; split_ifs; exacts [one (each · |>.2) _, top i]

end FormsAsCovers.Summit.Far.Long.TwistedSubquotient
