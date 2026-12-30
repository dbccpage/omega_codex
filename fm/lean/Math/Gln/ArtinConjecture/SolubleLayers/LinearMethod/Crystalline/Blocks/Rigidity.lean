import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Density
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineBlocks
open Blk Chars

theorem exists_extend {C V : Type} [Field C] [AddCommGroup V] [Module C V] {m n : ℕ} {v : Fin m → V} (h : LinearIndependent C v) (le : m ≤ n)
    (r : n ≤ Module.rank C V) : ∃ w : Fin n → V, LinearIndependent C w ∧ ∀ i, w (.castLE le i) = v i := by
  induction le with
  | refl => exact ⟨v, h, fun _ => rfl⟩
  | step le ih =>
    have lt := (Nat.cast_lt.2 (Nat.lt_succ_self _)).trans_le r
    obtain ⟨w, a, e⟩ := ih lt.le
    obtain ⟨x, a⟩ := exists_linearIndependent_snoc_of_lt_rank a lt
    exact ⟨_, a, fun i => (Fin.snoc_castSucc (α := fun _ => V) x w (.castLE le i)).trans (e i)⟩

theorem le_card {C V J : Type} [Field C] [AddCommGroup V] [Module C V] {n : ℕ} {v : Fin n → V} (i : LinearIndependent C v) (s : Finset J) (f : J → V)
    (h : ∀ k, ∃ a : J → C, ∑ j ∈ s, a j • f j = v k) : n ≤ s.card := by
  classical
  have := linearIndependent_le_span_aux' v i (s.image f) (Set.range_subset_iff.2 fun k => (h k).elim fun a e =>
    e ▸ Submodule.sum_smul_mem _ _ fun j m => Submodule.subset_span (Finset.mem_image_of_mem f m))
  exact (Fintype.card_fin n).ge.trans (this.trans ((Fintype.card_coe _).trans_le Finset.card_image_le))

theorem exists_socle (C A : Type) [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A] :
    ∃ ϑ : A, ∀ a, ϑ * a = 0 ↔ IsJet.r (C := C) a = 0 := by
  have := isLocalRing C A
  have := IsNoetherianRing.of_finite C A
  have n := IsNoetherianRing.isNilpotent_nilradical A
  obtain ⟨ϑ, m, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_pred_nilpotencyClass n)
  refine ⟨ϑ, fun a => ⟨fun e => by_contra fun z => ne (((isUnit_iff C).2 z).mul_left_eq_zero.1 e), fun e => (pow_nilpotencyClass n).le ?_⟩⟩
  exact Ideal.pow_le_pow_right le_tsub_add ((pow_succ (nilradical A) _).ge (Ideal.mul_mem_mul m (IsJet.nil a e)))

variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {χ χ₀ : S.X} {b : S.β} {P : BallNeighbourhood χ₀}
variable (gen : χ₀ ∈ S.gen) {s : Bool} {c : S.β} (x : S.Basis b χ₀) (y : S.Basis c χ₀) {e : S.X → (S.H b.1 → C) →ₗ[C] S.H c.1 → C}
  (mem : ∀ χ ∈ S.gen, ∀ k ∈ S.Z₀ b χ, e χ k ∈ S.Z₀ c χ) (reg : ∀ (P : BallNeighbourhood χ₀) k l, P.RegOn S.gen fun χ => e χ (red C (x.κ k χ)) (y.g l))
  (half : S.Mostly fun χ => ∀ k ∈ bar C (F.blocks.half s b χ), e χ k ∈ bar C (F.blocks.half s c χ))

theorem card_le_half (h : χ ∈ S.clean) {n : ℕ} {v : Fin n → S.H c.1 → C} (i : LinearIndependent C v) (m : ∀ k, v k ∈ bar C (F.blocks.half s c χ)) :
    n ≤ S.a c.1 := by
  refine (le_card i _ (fun σ => red C (rep c χ ((F.B c.1).h (S.gal c χ) σ))) fun k => ?_).trans_eq (card_cmType c.1 s)
  obtain ⟨w, m, e⟩ := Submodule.mem_map.1 (m k)
  rw [Submodule.restrictScalars_mem, half_eq F h s] at m
  obtain ⟨z, m', rfl⟩ := Submodule.mem_map.1 m
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' A).1 m'
  simp only [map_sum, LinearMap.map_smul, red_smul] at e
  exact ⟨_, e⟩

include gen mem reg half

theorem dependent (t : ∀ b : S.β, Fin (S.a b.1) → S.H b.1 → A) (ht : ∀ b k, t b k ∈ S.Z b χ₀) (o) :
    ¬ LinearIndependent C (Matrix.vecCons (e χ₀ (red C (t b o))) fun k => red C (t c k)) := fun ind => by
  obtain ⟨g, ne⟩ := exists_det ind
  obtain ⟨P, den⟩ := dense F gen s half
  obtain ⟨ϑ, soc⟩ := exists_socle C A
  have this i j : ∃ Φ, IsPol P Φ ∧ ∀ᶠ χ in P.ballZariskiNhds, ∀ w : ∀ b : S.β, Fin (S.a b.1) → S.H b.1 → A, w b o ∈ S.Z b χ →
      IsJet.r (C := C) (Φ χ w) = Matrix.vecCons (e χ (red C (w b o))) (fun k => red C (w c k)) i (g j) := by
    refine i.cases ?_ fun k => ⟨_, .coord c k (g j), .of_forall fun _ _ _ => rfl⟩
    have r k l : P.RegOn S.gen fun χ => e χ (red C (x.κ k χ)) (y.g l) • y.κ l χ (g j) :=
      let ⟨_, a, e⟩ := reg P k l; ⟨_, a.smul ((y.sec P l).1 (g j)), e.mono fun _ e m => congrArg (· • _) (e m)⟩
    refine ⟨_, .sum .univ fun k => .mul (.coord b o (x.g k)) (.sum .univ fun l => .const (r k l)), ?_⟩
    filter_upwards [x.span₀ P, y.span₀ P, eventually_gen gen P, eventually_all.2 fun k => (x.sec P k).2] with χ sx sy m z w hw
    rw [Matrix.cons_val_zero, sx _ (Site.red_mem hw), map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [LinearMap.map_smul, sy _ (mem χ m _ (Site.red_mem (z k)))]
    simp
  choose Φ pol eq using this
  replace eq : ∀ᶠ χ in P.ballZariskiNhds, ∀ w : ∀ b : S.β, Fin (S.a b.1) → S.H b.1 → A, w b o ∈ S.Z b χ → (ϑ * (Matrix.of (Φ · · χ w)).det = 0 ↔
      (Matrix.of fun i j => Matrix.vecCons (e χ (red C (w b o))) (fun k => red C (w c k)) i (g j)).det = 0) := by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (eq i)] with χ e w hw
    simp only [← e _ _ w hw, soc, AlgHom.map_det]; rfl
  refine ne ((BallNeighbourhood.self eq t (ht b o)).1 (den _ ((IsPol.cst ϑ).mul (.det pol)) ?_ t ht))
  filter_upwards [eq, eventually_gen gen P] with χ q m h w hw
  refine (q w (F.blocks.half_le _ _ _ (hw b o))).2 (by_contra fun ne => ?_)
  exact Nat.not_succ_le_self _ (card_le_half F (s := s) m.1 (v := Matrix.vecCons (e χ (red C (w b o))) fun k => red C (w c k))
    (.of_comp (.funLeft C C g) (Matrix.linearIndependent_rows_of_det_ne_zero ne)) (Fin.cases (h _ ⟨_, hw b o, rfl⟩) fun k => ⟨_, hw c k, rfl⟩))

theorem rigid : ∃ u : C, ∀ k ∈ S.Z₀ b χ₀, e χ₀ k = u • (Pi.single b k : S.V C) c := by
  have P : BallNeighbourhood χ₀ := Classical.ofNonempty
  have this {b} (x : S.Basis b χ₀) (k : S.Z₀ b χ₀) : ∃ w : S.Z b χ₀, red C w.1 = k :=
    ⟨⟨∑ l, k.1 (x.g l) • x.κ l χ₀, sum_mem fun l _ => Submodule.smul_of_tower_mem _ _ (BallNeighbourhood.self (x.sec P l).2)⟩,
      by simpa using (BallNeighbourhood.self (x.span₀ P) _ k.2).symm⟩
  choose lift hl using @this
  let E := (e χ₀).restrict (mem χ₀ gen)
  have two := S.two_le c.1
  have dep (t : ∀ b : S.β, Fin (S.a b.1) → S.Z b χ₀) o (v : Fin (S.a c.1 + 1) → S.Z₀ c χ₀) (i : LinearIndependent C v) (k : S.Z₀ b χ₀) (a : red C (t b o).1 = k.1) (z : v 0 = E k)
      (q : t c = fun k => lift y (v k.succ)) : False := dependent F gen x y mem reg half (t · ·) (fun _ _ => (t _ _).2) o (by
    convert i.map' _ (Submodule.ker_subtype _) using 1
    exact funext (Fin.cases (by simp [a, z, hl, E]) (by simp [q, hl]))
    all_goals rfl)
  have rk : (S.a c.1 + 1 : ℕ) ≤ Module.rank C (S.Z₀ c χ₀) := by
    have : LinearIndependent C fun k => (⟨_, Site.red_mem (BallNeighbourhood.self (y.sec P k).2)⟩ : S.Z₀ c χ₀) :=
      Fintype.linearIndependent_iff.2 fun a z l => by simpa [BallNeighbourhood.self (y.dual P)] using congrArg (·.1 (y.g l)) z
    exact le_trans (by rw [Cardinal.mk_fin, Nat.cast_le]; omega) this.cardinal_le_rank
  rcases eq_or_ne c b with rfl | ne
  · obtain ⟨u, q⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := E) fun k i => by
      obtain ⟨v, i, q⟩ := exists_extend (LinearIndependent.pair_symm_iff.1 i) (by omega) rk
      exact dep (Pi.single c fun k => lift y (v k.succ)) ⟨0, by omega⟩ v i k (by rw [Pi.single_eq_same, hl]; exact congrArg _ (q 1)) (q 0) (by simp)
    exact ⟨u, fun k m => by rw [Pi.single_eq_same]; exact congrArg Subtype.val (LinearMap.congr_fun q ⟨k, m⟩)⟩
  suffices ∀ k, E k = 0 from ⟨0, fun k m => by rw [zero_smul]; exact congrArg Subtype.val (this ⟨k, m⟩)⟩
  intro k; by_contra z
  obtain ⟨v, i, q⟩ := exists_extend (C := C) (v := fun _ : Fin 1 => E k) (linearIndependent_unique_iff.2 z) (by omega) rk
  exact dep (Function.update (Pi.single c fun k => lift y (v k.succ)) b fun _ => lift x k) ⟨1, S.two_le _⟩ v i k (by simp [hl]) (q 0) (by simp [ne])

end ArtinSoluble.L.Crys.CrystallineBlocks
