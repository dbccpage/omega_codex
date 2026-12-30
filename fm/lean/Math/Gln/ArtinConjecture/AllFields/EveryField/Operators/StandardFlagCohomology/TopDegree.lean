import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.VanishingBelowDimension
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.TwoBlocks
noncomputable section
open scoped Classical
open Matrix Module NumberField Filter
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx EndAndLeviPositions
open Kron (IsTest)
variable {p j N a b a₀ d d' : ℕ} [hp : Fact p.Prime] [Fact j.Prime] [NeZero a] [NeZero b] {k K R E E' : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  {ℬ : Set ℕ} [CommRing R] [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [FiniteDimensional k E] [FiniteDimensional k E'] {χ : Kˣ →* R}

theorem sup_all : sup (k := k) (K := K) (N := N) p j (.Iio (N + 1)) = supp p j (wild p K) := funext fun _ => Set.ext fun _ =>
  and_congr_right' (and_congr_right' (forall_congr' fun F => imp_iff_right (Nat.lt_succ_of_le (by simpa using F.1.finrank_le))))

theorem sup_empty : sup (k := k) (K := K) (N := N) p j ∅ = supp p j ∅ := funext fun _ => Set.ext fun _ =>
  and_congr_right' (and_congr_right' (iff_of_true nofun fun F _ => subset_closure ⟨0, (parabolicSubmodule k F).zero_mem, by
    simp only [← Set.compl_univ, Lc.idem_compl, Lc.idem_univ, sub_self, zero_smul]⟩))

theorem site_eq {D T} (h : sup (k := k) (K := K) (N := N) p j D = supp p j T) : site p j k N χ T = std p j N k χ 0 ∅ D := by
  have q (l) : l ∈ parab (st N K 0) := mem_parab.2 (by simp)
  have g (γ : GG N K) : γ • st N K 0 = st N K 0 := smul_st.2 ⟨q _, q _⟩
  refine (Kron.Site.mk.injEq ..).mpr ⟨funext fun s => (eq_true fun v _ => ⟨g _, btw_iff.2 ⟨fun l h => ?_, fun l _ => mem_upper.2 (by simp [q])⟩,
    fun l _ => ⟨0, zero_mem _, by simp [parab, st, stp_zero_eq_bot]⟩⟩).symm, Set.ext fun _ => (and_iff_left nofun).symm, h.symm,
    Set.ext fun _ => exists_congr fun γ => (and_iff_right (mem_par.2 (by simp [g]))).symm⟩
  rw [show l = 0 from Matrix.ext fun r c => h r c (by simp [Root])]; exact zero_mem _

theorem face_eq : faceSite p j k a b χ = std p j (a + b) k χ a ∅ (.Iio (a + b + 1)) := by
  have g (γ : GG (a + b) K) : γ ∈ parSet K a b ×ˢ parSet K a b ↔ γ • st _ K a = st (a + b) K a := (mem_parSet.and mem_parSet).trans smul_st.symm
  refine (Kron.Site.mk.injEq ..).mpr ⟨funext fun s => propext (forall₂_congr fun v _ => (g _).and (.trans ?_ (faceBlocks a b k K).iff.symm)),
    Set.ext fun _ => (and_iff_left nofun).symm, sup_all.symm, Set.ext fun _ => exists_congr fun γ => and_congr_left' ((g γ).trans (.trans (by simp) mem_par.symm))⟩
  have : upper k (insert a ∅) = parabolicSubmodule k (st (a + b) K a) := Submodule.ext fun _ => mem_upper.trans (by simp; rfl)
  simp only [Prod.exists, above_eq, Submodule.span_eq, Blocks.fl, this, eq_comm (a := v.2)]; rfl

def radicalAddChar : AddChar (Matrix (Fin a) (Fin b) K) (GG (a + b) K) :=
  ⟨fun m => (1, Op.rad m), Prod.ext rfl (Units.ext tri_one), fun _ _ => Prod.ext (by simp) (Units.ext (by simp [Op.rad, tri_mul, add_comm]))⟩

def edge (d : Dir K a b) : Matrix (Fin a) (Fin b) K := single d.1 d.2.1 (integralBasis K d.2.2)

theorem lrad_smul_above (m : Matrix (Fin a) (Fin b) K) (γ : GG (a + b) K) (E) : radicalAddChar m • ((γ, above k E) : MatrixSiteVertex k K (a + b)) = (radicalAddChar m * γ, above k E) := by
  refine Prod.ext rfl (Btw.fix ?_ (tri_nil m) rfl (rad_val m))
  rw [above_eq]
  refine ⟨fun l n => ?_, fun _ h => h.1⟩
  have := (((faceBlocks a b k K).iff.2 ⟨⊥, rfl⟩).1 a (.inl rfl)).1 n
  exact ⟨mem_upper.1 this.1 a (.inl rfl), by simp [show dg k l = 0 from Prod.ext this.2.1 this.2.2]⟩

variable (nil : IsNilpotent (p : R))
include nil

theorem cycle_one {L : Type} [Fintype L] [Nontrivial L] (e : L → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) {n c} (hc : (std p j (a + b) k χ a₀ ℬ ∅).IsCocycle n c)
    (vx : ∀ T, (1, above k (e '' T)) ∈ (area p j (a + b) k K a₀ ℬ).vx)
    (mem : ∀ m, radicalAddChar m ∈ (area p j (a + b) k K a₀ ℬ).H) {Y} (t : IsTest (std p j (a + b) k χ a₀ ℬ ∅).dom Y)
    (good : ∀ T ≠ ∅, T ≠ .univ → GoodOn p j (above k (e '' T)) Y) (inv : ∀ (d : Dir K a b) y, radicalAddChar (edge d) • y ∈ Y ↔ y ∈ Y)
    (z : Fits p j k e Y → ∀ᶠ n in big p, cycle (c · Y) n e = 0) :
    (cube (c · Y) fun T : Set (Dir K a b ⊕ L) => (radicalAddChar (∑ d with .inl d ∈ T, edge d), above k (e '' (Sum.inr ⁻¹' T)))) = 0 := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : AddSubgroup (Matrix (Fin a) (Fin b) K), ∀ {m}, m ∈ Λ ↔ ∀ y, radicalAddChar m • y ∈ Y ↔ y ∈ Y :=
    ⟨.ofSub {m | ∀ y, radicalAddChar m • y ∈ Y ↔ y ∈ Y} ⟨0, by simp⟩ fun m h m' h' y => by rw [← h', smul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel_comm_assoc, h], .rfl⟩
  specialize z ⟨t.mono fun _ h => h.1, by rintro _ ⟨T, a, b, rfl⟩; exact good T a b, fun m h y hy => by
    have co : Continuous fun m : Matrix (Fin a) (Fin b) (Af K) => tri 1 m * y := (continuous_tri.comp (.prodMk_right 1)).matrix_mul continuous_const
    refine ArtinSoluble.Z.K.Ad.of_dense dense_mat ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix (t.1.isClosed.preimage co) (fun m h => ?_) (a := idem (wild p K) • m) fun r c => by simpa using h r c
    have := (hΛ.1 (mem_of_basis Λ (l := m) (fun r c => (ArtinSoluble.Z.K.Ad.of_alg_mem (h r c)).elim fun x e => e ▸ x.2) fun r c _ i => hΛ.2 (inv (r, c, i))) y).2 hy
    rw [smul_left rfl] at this
    simpa [radicalAddChar, Op.rad, tri_map, Prod.mk_one_one] using this⟩
  obtain ⟨n, np, z⟩ : ∃ n, ¬ p ∣ n ∧ cycle (c · Y) n e = 0 :=
    ((hasBasis_biInf_principal' (p := (¬ p ∣ ·)) (s := fun m => {n | m ∣ n ∧ ¬ p ∣ n}) (fun m x n y => ⟨m * n, hp.1.not_dvd_mul x y,
      fun _ => .imp_left dvd_of_mul_right_dvd, fun _ => .imp_left dvd_of_mul_left_dvd⟩) ⟨1, hp.1.not_dvd_one⟩).eventually_iff.1 z).imp fun n h => ⟨h.1, h.2 ⟨dvd_rfl, h.1⟩⟩
  have un : IsUnit (n : R) := nil.elim fun e h => by simpa [h, isCoprime_zero_left] using ((hp.1.coprime_iff_not_dvd.2 np).pow_left e).cast (R := R)
  let f (v : Λ × Set L) : MatrixSiteVertex k K (a + b) := (radicalAddChar v.1.1, above k (e '' v.2))
  have al (s) : (std p j (a + b) k χ a₀ ℬ ∅).allowed (List.map f s) := List.forall_mem_map.2 fun v _ => by
    simpa only [Subgroup.mk_smul, lrad_smul_above, mul_one] using SubMulAction.smul_mem _ ⟨_, mem v.1.1⟩ (vx v.2)
  have eq (t : Dir K a b → Λ) : (cube (fun s => c (s.map f) Y) fun T : Set (Dir K a b ⊕ L) => (∑ d with .inl d ∈ T, t d, Sum.inr ⁻¹' T)) =
      cube (c · Y) fun T : Set (Dir K a b ⊕ L) => (radicalAddChar (∑ d with .inl d ∈ T, (t d).1), above k (e '' (Sum.inr ⁻¹' T))) :=
    Tm.cube_congr fun s _ _ => by simp only [List.map_map, Function.comp_def, f, AddSubmonoidClass.coe_finset_sum]
  refine (eq fun d => ⟨_, hΛ.2 (inv d)⟩).symm.trans (cube_scale _ un _ (fun s => (ArtinSoluble.Z.K.cob_map _ (c · Y) _).symm.trans (hc.closed _ Y (al s) t)) (fun m s => ?_)
    (fun i P s h => hc.supp _ Y (al s) t (Set.disjoint_left.2 fun y m => side (F := fun T => above k (e '' T)) (fun _ _ h => by unfold above; dsimp only; gcongr)
      (fun T a b => good T a b y m) i P (List.forall_mem_map.2 fun v m => ⟨_, h v m, rfl⟩))) ((eq _).trans z))
  rw [← hc.sym _ ⟨_, mem m.1, rfl⟩ _ Y (al s) t]
  have e1 : (radicalAddChar m.1 • ·) '' Y = Y := (Set.eq_preimage_iff_image_eq (MulAction.bijective _)).1 (Set.ext (hΛ.1 m.2)).symm
  have e2 : (radicalAddChar m.1).1 = 1 ∧ (radicalAddChar m.1).2.det = 1 := ⟨rfl, Units.ext (by simp [radicalAddChar, Op.rad, tri, blk])⟩
  simp only [e1, List.map_map, Function.comp_def, f, lrad_smul_above]
  simp [e2, AddChar.map_add_eq_mul]

variable [IsTotallyComplex K] (hk : finrank ℚ k = 2)
include hk

omit nil in
theorem finrank_sq : finrank k (SquareMatrix₁₃ N K) = dimX K N := by simp [finrank_matrix, dimX, ranks K hk]; ring

theorem top (fin : ℬ.Finite) (root : ∀ r c : Fin (a + b), Root (insert a₀ ℬ) r c ↔ r.1 < a ∧ a ≤ c.1) (B : Blocks (a + b) a₀ k K E E' ℬ)
    (φ : (E × E') ≃ₗ[k] SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) (hφ : ∀ l, dg k l = φ (B.θ l)) (hd : finrank k E = d) (hd' : finrank k E' = d') {c}
    (hc : (std p j (a + b) k χ a₀ ℬ ∅).IsCocycle (dimX K (a + b)) c) (z : ∀ (e : Basis (Fin d) k E) (e' : Basis (Fin d') k E'), ∀ Y ⊆ (std p j (a + b) k χ a₀ ℬ ∅).dom,
      Fits p j k ((e.prod e').map φ) Y → ∀ᶠ n in big p, cycle (c · Y) n ((e.prod e').map φ) = 0) : (std p j (a + b) k χ a₀ ℬ ∅).IsExact c := by
  have el : Elem (insert a₀ ℬ) (fun d : Dir K a b => radicalAddChar (edge d)) (·.1.castAdd b) (·.2.1.natAdd a) (·.2.2) := by
    refine ⟨by simp [root], by simp +contextual, fun x y z h => ?_, fun _ => rfl, fun d => (rad_val _).trans (congrArg _ (tri_eq.2 ?_))⟩
    · rw [root] at h; exact ⟨(⟨x, h.1⟩, ⟨y - a, by omega⟩, z), rfl, Fin.ext (by simp [h.2]), rfl⟩
    · have ne (r : Fin a) (c : Fin b) : r.castAdd b ≠ c.natAdd a := Fin.ne_of_val_ne (by simp; omega)
      simp [edge, single_apply, ne, (ne _ _).symm]
  have dd := φ.finrank_eq
  rw [finrank_prod, finrank_prod, hd, hd', finrank_sq hk, finrank_sq hk] at dd
  have up : upper k (insert a₀ ℬ) = parabolicSubmodule k (st (a + b) K a) := Submodule.ext fun l => .trans (forall₂_congr (by simp [root])) mem_parab.symm
  have nt : Nontrivial (Fin d ⊕ Fin d') := Fintype.one_lt_card_iff_nontrivial.1 <| by
    have pos (a) [NeZero a] : 0 < dimX K a := Nat.mul_pos (Nat.mul_pos Fintype.card_pos (NeZero.pos a)) (NeZero.pos a)
    have := pos a; have := pos b; simp; omega
  refine base nil fin B hd hd' el hc (le_of_eq (by simp only [dd, dimX, Fintype.card_prod, ranks K hk, Fintype.card_fin]; ring)) fun _ =>
    ⟨nt, fun _ _ => by rw [← AddChar.map_add_eq_mul, add_comm (edge _), AddChar.map_add_eq_mul], fun l nd all o e e' Y t good inv => ?_⟩
  have eq (T) : B.fl (sp e e' T) = above k ((e.prod e').map φ '' T) := by
    rw [above_eq, Blocks.fl, up]; congr 1; ext l
    simp only [Submodule.mem_comap, Submodule.mem_prod, sp, Basis.mem_span_image]
    simp [Set.subset_def, hφ]
  refine torus_zero (M := R) (radicalAddChar (a := a) (b := b) (K := K)) edge nd all o (fun T => ((1, B.fl (sp e e' T)) : MatrixSiteVertex k K (a + b))) ?_
  simp only [eq, lrad_smul_above, mul_one] at good ⊢
  exact cycle_one nil _ hc (fun T => eq T ▸ (B.vx p j _).2) (fun m => left_mem (up.ge (parab_tri.2 ⟨1, m, rfl⟩))) t good inv (z e e' Y t.3)

theorem of_liftable {c} (hc : (std p j N k χ 0 ∅ ∅).IsCocycle (dimX K N) c) (l : Liftable p j c) (a) (le : a ≤ N) : (std p j N k χ 0 (insert a ∅) ∅).IsExact c := by
  have co := (to_of (ℬ' := insert a ∅) (by simp) subset_rfl).cocycle hc
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le
  by_cases z : a = 0 ∨ b = 0
  · refine exact_zero fun s U al u => ?_
    rw [Set.eq_empty_of_forall_notMem fun y m => (u.3 m).2 a (.inl rfl) (MayerVietoris₅.near_mono (fun _ _ => mem_parab.2 (by omega)) MayerVietoris₅.near_univ)]
    exact (co.dist s al).empty
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : FiniteDimensional k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) := Module.Finite.prod (R := k) (M := SquareMatrix₁₃ a K) (N := SquareMatrix₁₃ b K)
  exact top nil hk (by simp) (by simp [Root]) (openBlocks a b k K) .uniqueProd (fun _ => rfl) rfl rfl co fun e e' Y s f =>
    l a b rfl _ _ Y f fun x w m => (s m).2 a (.inl rfl) (near_tri _ x w)

end ArtinAllFields.EF.Op.StandardFlagCohomology
