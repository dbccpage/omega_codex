import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LocalModel
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalClosedPoint

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}
  {t : Bool}

namespace Reps
variable (r : Reps B t) {i : Fin r.n} {g : D.GK} {w : Place p}

def up (z : ↥((r.v i).D ⊓ B.U.toSubgroup)) : D.GK := ⟨z, B.le_K z.2.2⟩

@[simp] theorem coe_up (z : ↥((r.v i).D ⊓ B.U.toSubgroup)) : (r.up z : 𝔾 p) = z := rfl
@[simp] theorem up_mul (z z' : ↥((r.v i).D ⊓ B.U.toSubgroup)) : r.up (z * z') = r.up z * r.up z' := rfl

theorem compare (hg : g ∈ B.sub) (e : g • r.v i = w) :
    r.idx w = i ∧ ∃ d : ↥((r.v i).D ⊓ B.U.toSubgroup), r.γ w = g * r.up d := by
  have m := B.sub.mul_mem (inv_mem hg) (r.γ_mem w)
  have s : (g⁻¹ * r.γ w) • r.v (r.idx w) = r.v i := by
    rw [mul_smul, r.spec w (e ▸ smul_mem_side g (r.isReps.mem i)), ← e, inv_smul_smul]
  have ei := r.isReps.inj _ _ _ m s
  rw [ei] at s
  exact ⟨ei, ⟨_, Place.mem_D.2 s, m⟩, (mul_inv_cancel_left g _).symm⟩

theorem exists_up (e : g • r.v i = w) {y : D.GK} (hy : y • w = w) (hB : y ∈ B.sub) :
    ∃ z : ↥((r.v i).D ⊓ B.U.toSubgroup), y = g * r.up z * g⁻¹ :=
  have s : (g⁻¹ * y * g) • r.v i = r.v i := by rw [mul_smul, mul_smul, e, hy, ← e, inv_smul_smul]
  ⟨⟨_, Place.mem_D.2 s, Subgroup.Normal.conj_mem' (H := B.sub) inferInstance y hB g⟩,
    show y = g * (g⁻¹ * y * g) * g⁻¹ by group⟩

theorem conj_up_mem (g : D.GK) (z : ↥((r.v i).D ⊓ B.U.toSubgroup)) :
    g * r.up z * g⁻¹ ∈ MulAction.stabilizer D.GK (g • r.v i) ⊓ (B.sub ⊓ D.basisVectorStabilizer) :=
  have s : (g * r.up z * g⁻¹) • g • r.v i = g • r.v i := by
    rw [mul_smul, inv_smul_smul, mul_smul]; exact congrArg _ (Place.mem_D.1 z.2.1)
  ⟨s, Subgroup.Normal.conj_mem (H := B.sub) inferInstance _ z.2.2 g, (D.mem_K1.1 (D.K1_split _
    ((Setting.Strict.subset D t) (smul_mem_side g (r.isReps.mem i))) ⟨Place.mem_D.2 s, D.K_le_F (g * r.up z * g⁻¹).2⟩)).2⟩

theorem exists_rep (hw : w ∈ (D.strictAt t)) : ∃ i, ∃ g ∈ B.sub, g • r.v i = w := ⟨_, _, r.γ_mem w, r.spec w hw⟩

theorem exists_nat {a : D.GK} {v : Place p} (ha : a ∈ B.sub) (hv : v ∈ (D.strictAt t)) (e : a • v = g • w) :
    ∃ b ∈ B.sub, b • r.v (r.idx (g⁻¹ • v)) = w ∧ a * r.δ g v = g * b :=
  ⟨g⁻¹ * a * r.δ g v, by
    rw [δ, ← mul_assoc]
    exact mul_mem (Subgroup.Normal.conj_mem' inferInstance a ha g) (r.γ_mem _),
    by rw [mul_smul, r.δ_spec g hv, mul_smul, e, inv_smul_smul], by group⟩

end Reps

namespace Small

def LocalInvariantCoordinateMatrix (r : Reps B t) : Matrix (Place p) (Fin r.n × ZMod p) V.R :=
  .of fun w => (V.ρ (r.γ w) * pick V.R (ZMod p) (r.idx w)) 0

def LocalCocycleCoordinateMatrix (r : Reps B t) : Matrix (Place p × D.GK) (Fin (V.localModelOverBottom r).P.n) V.R :=
  (V.localModelOverBottom r).rows (fun ω : Place p × D.GK => ⟨r.idx ω.1, inK _ (((r.γ ω.1)⁻¹ * ω.2 * r.γ ω.1 : D.GK) : 𝔾 p)⟩)
    fun ω => V.ρ (r.γ ω.1) 0

variable {k : Type} [AddCommGroup k] [Module V.R k] (hk : ∀ r ∈ maximalIdeal V.R, ∀ x : k, r • x = 0) {n : ℕ}
include hk

section
variable (r : Reps B t) {i : Fin r.n} {g : D.GK} {w : Place p}

theorem mv_ρ_up (z : ↥((r.v i).D ⊓ B.U.toSubgroup)) (x : ZMod p → k) : mvec (V.ρ (r.up z)) x = x := funext fun j => by
  have := V.mv_ρ_act hk (r.up z) x j
  rwa [r.coe_up, D.act_K1 (D.K1_split _ ((Setting.Strict.subset D t) (r.isReps.mem i)) ⟨z.2.1, D.K_le_F (r.up z).2⟩)] at this

theorem mem_localModelOverBottom {b} : b ∈ (V.localModelOverBottom r).F k ↔
    ∀ i, (∀ z z', b ⟨i, z * z'⟩ = b ⟨i, z⟩ + b ⟨i, z'⟩) ∧ IsLocallyConstant fun z => b ⟨i, z⟩ := by
  refine forall_congr' fun i => ⟨fun h => ⟨fun z z' => (h.mul z z').trans (congrArg _ (V.mv_ρ_up hk r z _)),
    h.cont.isLocallyConstant (n := 1) fun a ha x => funext fun j => hk a (Ring.jacobson_le_of_isMaximal _ (by simpa using ha)) _⟩,
    fun h => ?_⟩
  have : CompactSpace ↥((r.v i).D ⊓ B.U.toSubgroup) :=
    isCompact_iff_compactSpace.1 ((r.v i).isClosed_D.inter B.U.isClosed).isCompact
  exact ⟨fun z z' => (h.1 z z').trans (congrArg _ (V.mv_ρ_up hk r z _).symm), .of_isLocallyConstant h.2, fun _ h => h.elim⟩

theorem ev_localModelOverBottom {x : _ → k} (hx : mvec (V.localModelOverBottom r).D1 x = 0) (i) :
    (∀ z z', (V.localModelOverBottom r).P.ev x ⟨i, z * z'⟩ = (V.localModelOverBottom r).P.ev x ⟨i, z⟩ + (V.localModelOverBottom r).P.ev x ⟨i, z'⟩) ∧
      IsLocallyConstant fun z => (V.localModelOverBottom r).P.ev x ⟨i, z⟩ :=
  (V.mem_localModelOverBottom hk r).1 (Pres.ev_mem _ (mv_fromRows_eq_zero.1 hx).1) i

theorem mvec_localInvariantCoordinateMatrix (hg : g ∈ B.sub) (e : g • r.v i = w) (x : _ → k) :
    mvec (V.LocalInvariantCoordinateMatrix r) x w = mvec (V.ρ g) (fun j => x (i, j)) 0 := by
  obtain ⟨ei, d, ed⟩ := r.compare hg e
  change mvec (V.ρ (r.γ w) * pick V.R (ZMod p) (r.idx w)) x 0 = _
  rw [matVec_mul, mv_pick, ed, map_mul, matVec_mul, V.mv_ρ_up hk, ei]

theorem mvec_localCocycleCoordinateMatrix {x : _ → k} (hx : mvec (V.localModelOverBottom r).D1 x = 0) (hg : g ∈ B.sub) (e : g • r.v i = w)
    (z : ↥((r.v i).D ⊓ B.U.toSubgroup)) {y : D.GK} (hy : y = g * r.up z * g⁻¹) :
    mvec (V.LocalCocycleCoordinateMatrix r) x (w, y) = mvec (V.ρ g) ((V.localModelOverBottom r).P.ev x ⟨i, z⟩) 0 := by
  obtain ⟨rfl, d, ed⟩ := r.compare hg e
  have : (((r.γ w)⁻¹ * y * r.γ w : D.GK) : 𝔾 p) = (d⁻¹ * (z * d) : ↥((r.v (r.idx w)).D ⊓ B.U.toSubgroup)) := by
    simp [ed, hy, mul_assoc]
  have m := (V.ev_localModelOverBottom hk r hx (r.idx w)).1
  rw [LocalCocycleCoordinateMatrix, FunctorComplex.mv_rows, dot_row]
  dsimp only
  rw [this, inK_coe, ed, map_mul, matVec_mul, V.mv_ρ_up hk, m, add_comm, ← m, mul_inv_cancel_right]

theorem mv_ρ_stab {m : D.GK} (hm : m ∈ D.basisVectorStabilizer) (x : ZMod p → k) : mvec (V.ρ (m * g)) x 0 = mvec (V.ρ g) x 0 := by
  rw [map_mul, matVec_mul, V.mv_ρ_zero hk hm]

theorem exists_cosets (hB : B.IsAnticyclotomic₂) : ∃ s : ZMod p → D.GK, (∀ j, s j ∈ B.sub) ∧
    (∀ j (x : ZMod p → k), mvec (V.ρ (s j)) x 0 = x j) ∧ ∀ g ∈ B.sub, ∃ j, ∃ m ∈ B.sub ⊓ D.basisVectorStabilizer, g = m * s j := by
  obtain ⟨s, hs, e⟩ : ∃ s : ZMod p → D.GK, (∀ j, s j ∈ B.sub) ∧ ∀ j, D.rot (s j) = -j := by
    choose s hs e _ using hB.abelian.exists_rot
    exact ⟨fun j => ⟨s (-j), B.le_K (hs _)⟩, fun _ => hs _, fun _ => e _⟩
  refine ⟨s, hs, fun j x => ?_, fun g hg => ?_⟩
  · have := V.mv_ρ_act hk (s j) x j
    rwa [D.act_Kω (g := s j) (B.le_Kω (hs j)), e, neg_add_cancel] at this
  · have m := B.sub.mul_mem hg (inv_mem (hs (-D.rot g)))
    refine ⟨-D.rot g, _, ⟨m, mem_basisVectorStabilizer.2 ?_⟩, by simp⟩
    simpa [e] using D.rot_mul_Kω (B.le_Kω m) (D.K_le_F (s (-D.rot g)).2)

end

theorem readsY0 (lam) {B : D.Adm n} (r : Reps B.L t) (hB : B.L.IsAnticyclotomic₂) :
    Reads k (V.localModelOverBottom r).D0 (V.LocalInvariantCoordinateMatrix r) (· = 0) (· ∈ (D.strictAt t)) ((D.frame n lam).IsLoc0 t B) := by
  obtain ⟨s, hs, es, cov⟩ := V.exists_cosets hk hB
  refine ⟨fun x _ w hw m hm => ?_, fun f hf => ⟨fun a => f (s a.2 • r.v a.1), ?_, fun w hw => ?_⟩,
    fun x _ => ⟨by rintro rfl; simp, fun h => funext fun ⟨i, j⟩ => ?_⟩⟩
  · obtain ⟨i, g, hg, rfl⟩ := r.exists_rep hw
    rw [V.mvec_localInvariantCoordinateMatrix hk r hg rfl, V.mvec_localInvariantCoordinateMatrix hk r (mul_mem hm.1 hg) (mul_smul m g (r.v i)), V.mv_ρ_stab hk hm.2]
  · refine (FunctorComplex.D0_eq_zero _).2 fun z => ?_
    rw [localModelOverBottom_d, matVec_mul, sub_mv, matVec_one, sub_eq_zero]; exact V.mv_ρ_up hk r z.2 _
  · obtain ⟨i, g, hg, rfl⟩ := r.exists_rep hw
    obtain ⟨j, m, hm, rfl⟩ := cov g hg
    rw [V.mvec_localInvariantCoordinateMatrix hk r hg rfl, V.mv_ρ_stab hk hm.2, es, mul_smul]
    exact (hf _ (smul_mem_side _ (r.isReps.mem i)) m hm).symm
  · have := h _ (smul_mem_side (s j) (r.isReps.mem i))
    rwa [V.mvec_localInvariantCoordinateMatrix hk r (hs j) rfl, es] at this

theorem readsY1 (lam) {B : D.Adm n} (r : Reps B.L t) (hB : B.L.IsAnticyclotomic₂) :
    Reads k (V.localModelOverBottom r).D1 (V.LocalCocycleCoordinateMatrix r) (fun x => ∃ y, mvec (V.localModelOverBottom r).D0 y = x) ((D.frame n lam).LocDom t B)
      ((D.frame n lam).IsLoc1 t B) := by
  obtain ⟨s, hs, es, cov⟩ := V.exists_cosets hk hB
  have dom : ∀ (g : D.GK) i (z : ↥((r.v i).D ⊓ B.L.U.toSubgroup)), (D.frame n lam).LocDom t B (g • r.v i, g * r.up z * g⁻¹) :=
    fun g i z => ⟨smul_mem_side g (r.isReps.mem i), r.conj_up_mem g z⟩
  refine ⟨fun x hx => ⟨fun w hw => ?_, ?_⟩, fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨i, g, hg, e⟩ := r.exists_rep hw
    obtain ⟨mul, lc⟩ := V.ev_localModelOverBottom hk r hx i
    refine ⟨fun y hy y' hy' => ?_, ?_⟩
    · obtain ⟨z, ez⟩ := r.exists_up e hy.1 hy.2.1
      obtain ⟨z', ez'⟩ := r.exists_up e hy'.1 hy'.2.1
      rw [V.mvec_localCocycleCoordinateMatrix hk r hx hg e z ez, V.mvec_localCocycleCoordinateMatrix hk r hx hg e z' ez', V.mvec_localCocycleCoordinateMatrix hk r hx hg e (z * z') (by simp [ez, ez']),
        mul, mv_add]
      rfl
    · obtain ⟨U, hU, sub⟩ := (mem_nhds_subtype _ _ _).1 (lc.eventually_eq 1)
      have c : Continuous fun y : D.GK => ((g⁻¹ * y * g : D.GK) : 𝔾 p) := by fun_prop
      refine ⟨_, c.tendsto' 1 1 (by simp) hU, fun y hy m => ?_⟩
      obtain ⟨z, ez⟩ := r.exists_up e hy.1 hy.2.1
      have : (V.localModelOverBottom r).P.ev x ⟨i, z⟩ = 0 :=
        Eq.trans (@sub z (by simpa [ez, mul_assoc] using m)) (by simpa using mul 1 1)
      rw [V.mvec_localCocycleCoordinateMatrix hk r hx hg e z ez, this, mv_zero]
      rfl
  · rintro ⟨w, y⟩ ⟨hw, hy⟩ m hm
    obtain ⟨i, g, hg, e⟩ := r.exists_rep (w := w) hw
    obtain ⟨z, ez⟩ := r.exists_up (y := y) e hy.1 hy.2.1
    rw [V.mvec_localCocycleCoordinateMatrix hk r hx hg e z ez, ← V.mv_ρ_stab hk hm.2]
    exact V.mvec_localCocycleCoordinateMatrix hk r hx (mul_mem hm.1 hg) (by rw [mul_smul, e]) z (by simp [ez, mul_assoc])
  · obtain ⟨b, hb⟩ : ∃ b : (Σ i, ↥((r.v i).D ⊓ B.L.U.toSubgroup)) → ZMod p → k,
        ∀ i z j, b ⟨i, z⟩ j = f (s j • r.v i, s j * r.up z * (s j)⁻¹) :=
      ⟨fun a j => f (s j • r.v a.1, s j * r.up a.2 * (s j)⁻¹), fun _ _ _ => rfl⟩
    obtain ⟨x, hx, ex⟩ := (V.localModelOverBottom r).P.ev_surj (b := b) <| (V.mem_localModelOverBottom hk r).2 fun i => by
      have ch := fun j => hf.1 _ (smul_mem_side (s j) (r.isReps.mem i))
      have mul : ∀ z z', b ⟨i, z * z'⟩ = b ⟨i, z⟩ + b ⟨i, z'⟩ := fun z z' => funext fun j => by
        simpa [hb] using (ch j).mul _ (r.conj_up_mem _ z) _ (r.conj_up_mem _ z')
      refine ⟨mul, (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_⟩
      have : ∀ᶠ z' in nhds z, ∀ j, b ⟨i, z⁻¹ * z'⟩ j = 0 := Filter.eventually_all.2 fun j => by
        obtain ⟨U, hU, zero⟩ := (ch j).smooth
        have c : Continuous fun z' => s j * r.up (z⁻¹ * z') * (s j)⁻¹ := by unfold Reps.up; fun_prop
        filter_upwards [c.tendsto' z 1 (by ext; simp) hU] with z' m
        exact (hb _ _ _).trans (zero _ (r.conj_up_mem _ _) m)
      exact this.mono fun z' h => funext fun j => by simpa [h] using congrFun (mul z (z⁻¹ * z')) j
    have hx : mvec (V.localModelOverBottom r).D1 x = 0 := mv_fromRows_eq_zero.2 ⟨hx, Subsingleton.elim _ _⟩
    refine ⟨x, hx, ?_⟩
    rintro ⟨w, y⟩ ⟨hw, hy⟩
    obtain ⟨i, g, hg, e⟩ := r.exists_rep (w := w) hw
    obtain ⟨z, ez⟩ := r.exists_up (y := y) e hy.1 hy.2.1
    obtain ⟨j, m, hm, rfl⟩ := cov g hg
    rw [V.mvec_localCocycleCoordinateMatrix hk r hx hg e z ez, V.mv_ρ_stab hk hm.2, es, ex, hb, ← hf.2 _ (dom _ i z) m hm]
    simp [← e, ez, mul_smul, mul_assoc]
  · have d0 : ∀ z (y : _ → k), mvec ((V.localModelOverBottom r).d z) y = 0 := fun z y => by
      rw [localModelOverBottom_d, matVec_mul, sub_mv, matVec_one, sub_eq_zero]; exact V.mv_ρ_up hk r z.2 _
    simp only [FunctorComplex.D0_eq _ (mv_fromRows_eq_zero.1 hx).1, d0, exists_const]
    refine ⟨?_, fun h ⟨i, z⟩ => funext fun j => ?_⟩
    · rintro h ⟨w, y⟩ ⟨hw, hy⟩
      obtain ⟨i, g, hg, e⟩ := r.exists_rep (w := w) hw
      obtain ⟨z, ez⟩ := r.exists_up (y := y) e hy.1 hy.2.1
      rw [V.mvec_localCocycleCoordinateMatrix hk r hx hg e z ez, h, mv_zero]
      rfl
    · have := h _ (dom (s j) i z)
      rwa [V.mvec_localCocycleCoordinateMatrix hk r hx (hs j) rfl z rfl, es] at this

theorem localInvariantCoordinateMatrix_natural (r : Reps B t) (r' : Reps B' t) (hB : B' ≤ B) {g : D.GK} (hg : g ∈ D.basisVectorStabilizer) (x : _ → k) {w}
    (hw : w ∈ (D.strictAt t)) : mvec (V.LocalInvariantCoordinateMatrix r') (mvec (V.localModelHom r r' hB g).φ0 x) (g • w) = mvec (V.LocalInvariantCoordinateMatrix r) x w := by
  obtain ⟨i, a, ha, ea⟩ := r'.exists_rep (smul_mem_side g hw)
  obtain ⟨b, hb, eb, e⟩ := r.exists_nat (a := a) (hB ha) (r'.isReps.mem i) ea
  rw [V.mvec_localInvariantCoordinateMatrix hk r' ha ea, V.mvec_localInvariantCoordinateMatrix hk r hb eb, ← V.mv_ρ_stab hk (g := b) hg, ← e, map_mul, matVec_mul]
  simp only [localModelHom, mv_stack, matVec_mul, mv_pick]

theorem localCocycleCoordinateMatrix_natural (r : Reps B t) (r' : Reps B' t) (hB : B' ≤ B) {g : D.GK} (hg : g ∈ D.basisVectorStabilizer) {x : _ → k}
    (hx : mvec (V.localModelOverBottom r).D1 x = 0) {w} (hw : w ∈ (D.strictAt t)) {y : D.GK}
    (hy : y ∈ MulAction.stabilizer D.GK w ⊓ (B'.sub ⊓ D.basisVectorStabilizer)) :
    mvec (V.LocalCocycleCoordinateMatrix r') (mvec (V.localModelHom r r' hB g).φ1 x) (g • w, g * y * g⁻¹) = mvec (V.LocalCocycleCoordinateMatrix r) x (w, y) := by
  obtain ⟨i, a, ha, ea⟩ := r'.exists_rep (smul_mem_side g hw)
  obtain ⟨b, hb, eb, e⟩ := r.exists_nat (a := a) (hB ha) (r'.isReps.mem i) ea
  obtain ⟨z, ez⟩ := r'.exists_up ea (y := g * y * g⁻¹) (by rw [mul_smul, inv_smul_smul, mul_smul]; exact congrArg _ hy.1)
    (Subgroup.Normal.conj_mem inferInstance y hy.2.1 g)
  have ey : y = b * r.up (decompositionConj hB _ (r.δ_spec g (r'.isReps.mem i)) z) * b⁻¹ := by
    change y = b * ((r.δ g (r'.v i))⁻¹ * r'.up z * r.δ g (r'.v i)) * b⁻¹
    rw [show y = g⁻¹ * (g * y * g⁻¹) * g by group, ez, eq_inv_mul_of_mul_eq e.symm]; group
  rw [V.mvec_localCocycleCoordinateMatrix hk r' (by rw [FunctorComplex.Hom.D1_φ1, hx, mv_zero]) ha ea z ez, V.mvec_localCocycleCoordinateMatrix hk r hx hb eb _ ey,
    ← V.mv_ρ_stab hk (g := b) hg, ← e, map_mul, matVec_mul, FunctorComplex.Hom.ev_φ1 _ (mv_fromRows_eq_zero.1 hx).1]
  rfl

theorem localInvariantCoordinateMatrix_homLoc (r : Reps B t) (h : B.Splits Q) (x : ZMod p → k) (hx : mvec (V.residualModelX h).T.D0 x = 0) (w) :
    mvec (V.LocalInvariantCoordinateMatrix r) (mvec (V.homLoc r h).φ0 x) w = x 0 := by
  have := (FunctorComplex.D0_eq_zero _).1 hx ⟨_, r.γ_mem w⟩
  rw [mulVec_thyX_d_eq_tensor_sub, sub_eq_zero] at this
  change mvec (V.ρ (r.γ w) * pick V.R (ZMod p) (r.idx w)) (mvec (stack fun _ => 1) x) 0 = _
  rw [← matVec_mul, Matrix.mul_assoc, pick_stack, mul_one]
  exact congrFun this 0

theorem localCocycleCoordinateMatrix_homLoc (r : Reps B t) (h : B.Splits Q) {x : _ → k} (hx : mvec (V.residualModelX h).T.D1 x = 0) {w}
    (hw : w ∈ (D.strictAt t)) {y : D.GK} (hy : y ∈ MulAction.stabilizer D.GK w ⊓ (B.sub ⊓ D.basisVectorStabilizer)) :
    mvec (V.LocalCocycleCoordinateMatrix r) (mvec (V.homLoc r h).φ1 x) (w, y) = (V.residualModelX h).T.P.ev x (inK _ (y : 𝔾 p)) 0 := by
  obtain ⟨i, g, hg, e⟩ := r.exists_rep hw
  obtain ⟨z, ez⟩ := r.exists_up e hy.1 hy.2.1
  have hx' := (mv_fromRows_eq_zero.1 hx).1
  rw [V.mvec_localCocycleCoordinateMatrix hk r (by rw [FunctorComplex.Hom.D1_φ1, hx, mv_zero]) hg e z ez, FunctorComplex.Hom.ev_φ1 _ hx', inK_of_mem (K := B.U.toSubgroup) (g := (y : 𝔾 p)) hy.2.1]
  have mul := ((V.residualModelX h).T.P.ev_mem hx').1.mul
  generalize (V.residualModelX h).T.P.ev x = c at mul ⊢
  have : c ⟨g, hg⟩ + mvec (V.ρ g) (c ⟨z, z.2.2⟩) = c ⟨y, hy.2.1⟩ + mvec (V.ρ y) (c ⟨g, hg⟩) :=
    (mul ⟨g, hg⟩ ⟨z, z.2.2⟩).symm.trans ((congrArg c (Subtype.ext (by simp [ez]))).trans (mul ⟨y, hy.2.1⟩ ⟨g, hg⟩))
  have := congrFun this 0
  rw [Pi.add_apply, Pi.add_apply, V.mv_ρ_zero hk hy.2.2, add_comm] at this
  simpa only [homLoc, matVec_one] using add_right_cancel this

end Small
end ArtinSoluble.R.ModelComparison₂
