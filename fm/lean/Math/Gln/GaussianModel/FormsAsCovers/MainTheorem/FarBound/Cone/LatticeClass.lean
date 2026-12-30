import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ImageLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BoundedAreaLattices

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles
open Boxes (Surface Cross Sheet Rows)
open Ser (C)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {K F P N : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r n a : ℕ} {D₁ : S.Excess} {f : P → ℝ} {X : Cross S f} {V : Values} [AddCommGroup N] [Module V.R N]
  {φ : Ser F →+* Module.End V.R N} {Λ : Degrees K (Ser F)} {η : ℝ}

theorem move_C (J : Site ↪ Site) (x : F) : move J (C x) = C (move J x) := (map_move J (C (F := F)) (map_smul _) x).symm

theorem move_var (J : Site ↪ Site) : moveHom J (var F ^ n : Ser F) = var F ^ n := by rw [map_pow]; exact congrArg (· ^ n) (smul_var _)

variable (S r D₁ φ) in
structure Graded where
  rows : Rows S r D₁ (Boxes.space V (φ.comp C.toRingHom))
  out : ℕ → Module.End V.R N
  eq (m n : ℕ) (x : F) (D : P → ℝ) : rows.row D ≤ (out m * φ (var F ^ n) * φ (C x) - if m = n then φ (C x) else 0).ker

namespace Graded

variable (B : Graded S r D₁ φ) (E : Ext N V)

abbrev sheet : Sheet S r D₁ := ⟨V, N, _, B.rows⟩

variable (X n a) in
def rel : Submodule V.R N := ⨆ i, (if i < n then X.bot B.sheet a a 0 else X.top B.sheet 0).map (φ (var F ^ i))

def move (J : Site ↪ Site) : Graded S r D₁ (φ.comp (moveHom J)) :=
  have eq (x : F) : φ.comp (moveHom J) (C x) = φ (C (moveHom J x)) := congrArg φ (move_C J x)
  ⟨⟨B.rows.row, B.rows.u, B.rows.pos, B.rows.mono, fun D m s => (congrArg (Submodule.map · _) (eq _)).trans_le ((B.rows.move J).keeps D m s), B.rows.large, B.rows.small, B.rows.skoda,
    fun m => (B.rows.axes m).imp fun _ h => ⟨h.1, fun i x => (congrArg (Commute _) (eq x)).mpr (h.2.1 i _), h.2.2⟩⟩, B.out, fun m n x D => by
      rw [eq, show φ.comp (moveHom J) (var F ^ n) = φ (var F ^ n) from congrArg φ (move_var J)]; exact B.eq ..⟩

def ext : Graded S r D₁ (E.hom.comp φ) := ⟨B.rows.ext E, (E.hom <| B.out ·), fun m n x D => iSup₂_le fun _ h v k => by
  have := E.bot.le (E.mem h.1 .bot (fun _ k => B.eq m n x D (h.2 k)) k)
  simpa only [map_sub, map_mul, apply_ite E.hom, map_zero] using! this⟩

theorem exists_map : ∃ (_ : Variable B.sheet.φ) (θ : Amb B.sheet.φ →ₗ[V.R] N), (∀ z v, θ (induced _ z v) = φ z (θ v)) ∧ (∀ n, θ ∘ₗ into B.sheet.φ n = φ (var F ^ n)) ∧
    Disjoint (graded B.sheet.φ fun _ => times B.sheet.φ .univ (⨆ D, B.rows.row D)) θ.ker := by
  obtain ⟨h, θ, comm, eq⟩ : ∃ (_ : Variable B.sheet.φ) (θ : Amb B.sheet.φ →ₗ[V.R] N), (∀ z v, θ (induced _ z v) = φ z (θ v)) ∧ ∀ n, θ ∘ₗ into B.sheet.φ n = φ (var F ^ n) := by
    obtain ⟨h⟩ : Nonempty (Variable B.sheet.φ) := inferInstance
    exact ⟨⟨Amb B.sheet.φ × N, (LinearMap.prodMapRingHom ..).comp ((induced B.sheet.φ).prod φ), fun n => (into B.sheet.φ n).prod (φ (var F ^ n)), (Cone.out B.sheet.φ · ∘ₗ .fst ..), out_into,
      fun x v => Prod.ext (C_into x v) (LinearMap.congr_fun (((var_comm (C x)).pow_left _).symm.map φ) v),
      fun v => Prod.ext (var_into v) (show (φ _ * φ _) v = φ _ v by rw [← map_mul, ← pow_add, add_comm])⟩, .snd .., fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨h, θ, comm, eq, LinearMap.disjoint_ker.2 fun v m zero => ?_⟩
  have key (i) : B.out i (θ v) = Cone.out B.sheet.φ i v := by
    let T := LinearMap.eqLocus (B.out i ∘ₗ θ) (Cone.out B.sheet.φ i)
    refine (graded_le (Z := T)).2 (fun n _ k => (times_le (Z' := T.comap (into B.sheet.φ n))).2 (fun x _ v k => ?_) k) m
    have := sub_eq_zero.1 (iSup_le (B.eq i n x) k)
    exact (congrArg (B.out i) (LinearMap.congr_fun (eq n) _)).trans (this.trans (Eq.trans (by split_ifs <;> rfl) (out_into (φ := B.sheet.φ) (m := i) (n := n) (B.sheet.φ x v)).symm))
  obtain ⟨s, e⟩ := exists_sum_into m
  exact e.symm.trans (Finset.sum_eq_zero fun i _ => by rw [← key, zero, map_zero, map_zero])

end Graded

variable (X n a η) in
structure Inside (W : Lat Λ) (B : Graded S r D₁ W.φ) : Prop where
  hi : length W.V W.hi (B.rel 0 a X) = 0
  lo : length W.V (W.hi ⊓ B.rel n a X) W.lo ≤ .ofReal η

theorem length_inf (W : Lat Λ) (L) : length W.V (W.hi ⊓ L) W.lo = length W.V (W.row 0) W.lo - length W.V (W.row 0) (W.lo ⊔ L) := by
  have eq {Z} (l : W.lo ≤ Z) : length W.V (W.row 0) Z = length W.V W.hi Z :=
    (Gauge.mono_left _ (le_iSup W.row 0)).antisymm ((le_of_null ((Gauge.iSup_eq_zero _).2 W.onto)).trans (gauge_sup_le l))
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (W.finite 0) (Gauge.anti_right _ bot_le)) ?_
  rw [eq le_rfl, eq le_sup_left, Boxes.gauge_split _ (inf_le_left (a := W.hi) (b := L)) W.lo, inf_sup_assoc_of_le L (show W.lo ≤ W.hi from W.le), Gauge.self_inf, sup_comm]

variable {W : Lat Λ} {B : Graded S r D₁ W.φ} (h : Inside n a X η W B)
include h

theorem Inside.move (J) : Inside n a X η (W.move J) (B.move J) := by
  have eq (n) : (B.move J).rel n a X = B.rel n a X := iSup_congr fun i => by rw [RingHom.comp_apply, move_var]; rfl
  exact ⟨(congrArg _ (eq 0)).trans h.hi, (congrArg (fun Z => length W.V (W.hi ⊓ Z) W.lo) (eq n)).trans_le h.lo⟩

theorem Inside.quot {Z} (z : W.Between Z) : Inside n a X η z.quot B := ⟨h.hi, (Gauge.anti_right _ z.lo).trans h.lo⟩

theorem Inside.ext (E : Ext W.N W.V) : Inside n a X η E.lat (B.ext E) := by
  have small (k : ℕ) : Small (V := W.V) (B.rows.row (0 + k • X.A)) := B.rows.isSmall (add_mem (zero_mem _) (nsmul_mem X.mem k))
  refine ⟨(Gauge.iSup_eq_zero _).2 fun m => null_mono ((E.length_iSup (W.finite m) fun p : ℕ × ℕ => (small p.2).map (W.φ (var F ^ p.1))).trans
    (null_mono ((Gauge.iSup_eq_zero _).1 h.hi m) (iSup_le fun i => (Submodule.map_iSup ..).trans_le (iSup_le fun k => le_iSup_of_le (i, k) le_rfl))))
      (iSup_le fun p => (E.map _ (small _)).trans_le (le_iSup_of_le p.1 (Submodule.map_mono (le_iSup_of_le p.2 (B.rows.extRow_eq E (small _)).ge)))), le_trans ?_ h.lo⟩
  let all := ⨆ Y : {Y : Submodule W.V.R W.N // Words.Small Y ∧ Y ≤ W.lo ⊔ B.rel n a X}, E.sub Y
  have top {D i} (l : (X.top B.sheet D).map (W.φ (var F ^ i)) ≤ B.rel n a X) : X.top (B.ext E).sheet D ≤ all.comap (E.hom (W.φ (var F ^ i))) := iSup_le fun k => iSup₂_le fun Y y =>
    Submodule.map_le_iff_le_comap.1 (le_iSup_of_le ⟨_, y.1.map _, le_sup_of_le_right ((Submodule.map_mono (le_iSup_of_le k y.2)).trans l)⟩ (E.map _ y.1).ge)
  rw [length_inf, length_inf]
  refine tsub_le_tsub (E.length_big (W.finite 0) W.between_lo).le ((Gauge.anti_right _ (iSup_le fun Y : {Y : Submodule W.V.R W.N // Words.Small Y ∧ Y ≤ W.lo ⊔ B.rel n a X} => Y.2.2)).trans
    ((E.length_iSup (W.finite 0) (·.2.1)).ge.trans (Gauge.anti_right _ (sup_le (iSup_le fun m => le_iSup_of_le ⟨_, W.small m W.lo, le_sup_of_le_left inf_le_right⟩ le_rfl) (iSup_le fun i => ?_)))))
  have le : (if i < n then X.bot B.sheet a a 0 else X.top B.sheet 0).map (W.φ (var F ^ i)) ≤ B.rel n a X := le_iSup_of_le i le_rfl
  refine Submodule.map_le_iff_le_comap.2 ?_; split_ifs at le ⊢
  exacts [sup_le (top ((Submodule.map_mono le_sup_left).trans le)) (top ((Submodule.map_mono le_sup_right).trans le)), top le]

end FormsAsCovers.Summit.Far.Cone
