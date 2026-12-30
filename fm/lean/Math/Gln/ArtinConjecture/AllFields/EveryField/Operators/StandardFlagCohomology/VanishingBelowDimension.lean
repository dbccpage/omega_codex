import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.LeviSubspaces
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.CentralSeries
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.LowestDegree
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.TorusCubes
noncomputable section
open scoped Classical
open Matrix Module NumberField Filter
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx EndAndLeviPositions
open Kron (IsTest)
variable {p j N a₀ n d d' : ℕ} [Fact p.Prime] [Fact j.Prime] [NeZero N] {k K R D E E' : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  {ℬ : Set ℕ} [CommRing R] [Fintype D] [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [FiniteDimensional k E] [FiniteDimensional k E'] {χ : Kˣ →* R}

variable (p j N k χ) in
abbrev std (a₀ : ℕ) (ℬ D : Set ℕ) := (area p j N k K a₀ ℬ).site (sup p j D)
  (χ.comp (GeneralLinearGroup.det.comp (.fst (GeneralLinearOver K N) (GeneralLinearOver K N)) / GeneralLinearGroup.det.comp (.snd (GeneralLinearOver K N) (GeneralLinearOver K N))))

theorem side {L : Type} [Nontrivial L] {F : Set L → Submodule k (SquareMatrix₁₃ N K)} (mo : Monotone F) {y D}
    (good : ∀ T ≠ ∅, T ≠ .univ → ¬ Has p j (F T) y ∧ ¬ Kills j (F T) y) (i P) {s : List (MatrixSiteVertex k K N)} (h : ∀ v ∈ s, ∃ T, (i ∈ T ↔ P) ∧ F T = v.2) :
    y ∉ sup p j D s := fun z => by
  by_cases x : P
  · exact (good {i} (by simp) (by simp)).2 (MayerVietoris₅.kills_anti (le_iInf₂ fun v m => (h v m).elim fun T e => e.2 ▸ mo (by simp [e.1, x])) z.2.1)
  · exact (good {i}ᶜ (by simp) (by simp)).1 (MayerVietoris₅.near_mono (SetLike.coe_mono (iSup₂_le fun v m => (h v m).elim fun T e => e.2.ge.trans (mo (by simp [e.1, x])))) z.1)

theorem splitSubspace_monotone (e : Basis (Fin d) k E) (e' : Basis (Fin d') k E') : Monotone (sp e e') := fun _ _ h =>
  ⟨Submodule.span_mono (Set.image_mono (Set.preimage_mono h)), Submodule.span_mono (Set.image_mono (Set.preimage_mono h))⟩

theorem torus_nat {G G' V V' : Type} [Group G] [Group G'] [MulAction G V] [MulAction G' V'] (g : V → V') (τ : D → G) (τ' : D → G') (h : ∀ d v, τ' d • g v = g (τ d • v))
    (z : Finset (Fin n) → V) (l : List D) (c : List V' → R) : torus z (l.map τ) (fun s => c (s.map g)) = torus (fun T => g (z T)) (l.map τ') c := by
  induction l generalizing c with
  | nil => exact Kron.kuhn_map ..
  | cons d l ih => simp only [List.map_cons, torus, ← ih, prism_nat (h d)]

variable (nil : IsNilpotent (p : R))
include nil

theorem base (fin : ℬ.Finite) (B : Blocks N a₀ k K E E' ℬ) (hd : finrank k E = d) (hd' : finrank k E' = d') {τ : D → GG N K} {ro co ix}
    (el : Elem (insert a₀ ℬ) τ ro co ix) {c} (hc : (std p j N k χ a₀ ℬ ∅).IsCocycle n c) (le : n ≤ d + d' + Fintype.card D)
    (tp : n = d + d' + Fintype.card D → Nontrivial (Fin d ⊕ Fin d') ∧ (∀ s t, τ s * τ t = τ t * τ s) ∧ ∀ l : List D, l.Nodup → (∀ d, d ∈ l) →
      ∀ (o : Fin d ⊕ Fin d' ≃ Fin (d + d')) e e' Y, IsTest (std p j N k χ a₀ ℬ ∅).dom Y → (∀ T ≠ ∅, T ≠ .univ → GoodOn p j (B.fl (sp e e' T)) Y) →
      (∀ d y, τ d • y ∈ Y ↔ y ∈ Y) → torus (fun T => ((1, B.fl (sp e e' {i | o i ∈ T})) : MatrixSiteVertex k K N)) (l.map τ) (c · Y) = 0) :
    (std p j N k χ a₀ ℬ ∅).IsExact c := by
  obtain ⟨τ, rfl⟩ : ∃ σ : D → (area p j N k K a₀ ℬ).H, τ = fun d => (σ d).1 := ⟨fun d => ⟨τ d, by
    rw [← Prod.mk.eta (p := τ d), el.fst]
    refine left_mem (k := k) fun r c ⟨_, _, _⟩ => ?_
    have := el.lt d
    rw [el.snd, Matrix.add_apply, one_apply_ne (by omega), single_apply, if_neg (by omega), add_zero]⟩, rfl⟩
  obtain ⟨l, nd, all, ser⟩ := el.series fin
  have len : (l.map τ).length = Fintype.card D := by simpa using Fintype.card_congr (nd.getEquivOfForallMemList l all)
  have o := ok p j N a₀ k K ∅ fin
  have : LocallyCompactSpace (area p j N k K a₀ ℬ).O := o.isOpen.locallyCompactSpace
  have : SecondCountableTopology (area p j N k K a₀ ℬ).O := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : ContinuousConstSMul (area p j N k K a₀ ℬ).H (area p j N k K a₀ ℬ).O := ⟨fun γ => ((MayerVietoris₅.continuous_move γ.1).comp continuous_subtype_val).subtype_mk _⟩
  refine o.exact hc fun c' eq hc' => ser.isExact nil (m := d + d') (List.forall_mem_map.2 fun t _ => ?_)
    (fun i lt y => B.spans fin hd hd' lt.le y fun o => (lt.ne' (by simpa using Fintype.card_congr o)).elim) hc' (by rwa [len]) fun top => ?_
  · have : (τ t).1.2.det = 1 := Units.ext ((congrArg det (el.snd t)).trans (det_transvection_of_ne _ _ (el.lt t).ne _))
    simp [this, el.fst]
  obtain ⟨_, comm, z⟩ := tp (len ▸ top)
  refine ⟨(Fin d ⊕ Fin d' ≃ Fin (d + d')) × Basis (Fin d) k E × Basis (Fin d') k E', fun x T => B.vx p j (sp x.2.1 x.2.2 {i | x.1 i ∈ T}),
    fun x => {y | ∀ T : Set (Fin d ⊕ Fin d'), T ≠ ∅ → T ≠ Set.univ → ¬ Has p j (B.fl (sp x.2.1 x.2.2 T)) y.1 ∧ ¬ Kills j (B.fl (sp x.2.1 x.2.2 T)) y.1},
    ⟨List.forall_mem_map.2 fun s _ => List.forall_mem_map.2 fun t _ => Subtype.ext (comm s t), fun x => isOpen_iff_eventually.2 fun y h => ?_,
      List.forall_mem_map.2 fun t _ x y h T a b => ?_, fun x M _ c rel => ?_, fun y => B.spans fin hd hd' le_rfl y fun o e e' h => ⟨(o, e, e'), h, rfl⟩⟩, fun x U u inv => ?_⟩
  · simp only [Set.mem_setOf, eventually_all]
    intro T a b
    filter_upwards [continuous_subtype_val.tendsto y (MayerVietoris₅.isClosed_near.compl_mem_nhds (h T a b).1),
      continuous_subtype_val.tendsto y ((MayerVietoris₅.isOpen_not_kills (p := p)).mem_nhds ⟨y.2.1, (h T a b).2⟩)] with _ a b using ⟨a, b.2⟩
  · have fix := (el.root t).elim fun a m => ((B.iff.2 ⟨sp x.2.1 x.2.2 T, rfl⟩).1 a m.1).fix (single_nilrad m.2 _) (el.fst t) (el.snd t)
    have := h T a b
    rw [← inv_smul_eq_iff.2 fix.symm, ← inv_smul_smul (τ t).1 y.1] at this
    exact this.imp (mt (MayerVietoris₅.has_move _ (Set.subset_univ _))) (mt (MayerVietoris₅.kills_move _ (Set.subset_univ _)))
  · refine (cube_zero x.1 (v := fun T => B.vx p j (sp x.2.1 x.2.2 T))).1 (Tm.cube_cob fun i s n => (rel _ ?_).trans (rel _ ?_).symm) <;>
      refine Set.disjoint_left.2 fun y h => ?_
    · exact side (B.mono.comp (splitSubspace_monotone _ _)) h i True (List.forall_mem_map.2 (List.forall_mem_map.2 fun T _ => ⟨insert i T, by simp, rfl⟩))
    · exact side (B.mono.comp (splitSubspace_monotone _ _)) h i False (List.forall_mem_map.2 (List.forall_mem_map.2 fun T m => ⟨T, by simp [n T m], rfl⟩))
  rw [eq]
  refine (torus_nat Subtype.val τ (fun d => (τ d).1) (fun _ _ => rfl) _ l (c · (Subtype.val '' U))).trans (z l nd all x.1 x.2.1 x.2.2 _
    ⟨u.1.image continuous_subtype_val, o.isOpen.isOpenMap_subtype_val _ u.2, Set.image_subset_iff.2 fun y _ => y.2⟩
    (fun T a b => Set.forall_mem_image.2 fun y m => u.3 m T a b) fun t y => ?_)
  exact (MulAction.surjective (τ t)).exists.trans (exists_congr fun w => (inv _ (List.mem_map_of_mem (all t)) w).and (smul_left_cancel_iff (τ t).1))

variable [IsTotallyComplex K] (hk : finrank ℚ k = 2)
include hk

variable (K) in
omit nil in
theorem ranks : Fintype.card (InfinitePlace K) = finrank k K ∧ Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 * finrank k K := by
  have := IsTotallyComplex.finrank K
  have := IsTotallyComplex.nrRealPlaces_eq_zero K
  have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have := hk ▸ finrank_mul_finrank ℚ k K
  have := finrank_eq_card_basis (integralBasis K)
  omega

theorem low (fin : ℬ.Finite) (lt : n < dimX K N) {c} (hc : (std p j N k χ a₀ ℬ ∅).IsCocycle n c) : (std p j N k χ a₀ ℬ ∅).IsExact c := by
  let I (P : ℕ → Prop) := {x : Fin N × Fin N // ¬ Root (insert a₀ ℬ) x.1 x.2 ∧ ¬ Root (insert a₀ ℬ) x.2 x.1 ∧ P x.1}
  let J := {x : Fin N × Fin N // Root (insert a₀ ℬ) x.1 x.2}
  have B : Blocks N a₀ k K (I (· < a₀) → K) (I (a₀ ≤ ·) → K) ℬ :=
    ⟨⟨⟨fun l => (fun x => l x.1.1 x.1.2, fun x => l x.1.1 x.1.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun z => ⟨fun r c => if h : _ then z.1 ⟨(r, c), h⟩ else if h : _ then z.2 ⟨(r, c), h⟩ else 0, fun r c (h : Root _ _ _) => by simp [h],
        Prod.ext (funext fun x => dif_pos x.2) (funext fun x => by refine Eq.trans (dif_neg ?_) ?_; exacts [fun h => Nat.not_lt.2 x.2.2.2 h.2.2, dif_pos x.2])⟩,
      fun l => by simp [funext_iff, I]; rfl, fun l => by simp [funext_iff, I]; rfl⟩
  have el : Elem (insert a₀ ℬ) (fun d : J × _ => ((1, .mkOfDetNeZero (transvection d.1.1.1 d.1.1.2 (integralBasis K d.2)) (by
      obtain ⟨_, _, _⟩ := d.1.2; rw [det_transvection_of_ne _ _ (by omega)]; simp)) : GG N K)) (·.1.1.1) (·.1.1.2) (·.2) :=
    ⟨(·.1.2), fun _ _ a b => Prod.ext (Subtype.ext (Prod.ext a b)), fun x y z h => ⟨(⟨(x, y), h⟩, z), rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  suffices dimX K N = finrank k (I (· < a₀) → K) + finrank k (I (a₀ ≤ ·) → K) + Fintype.card (J × Free.ChooseBasisIndex ℤ (𝓞 K)) from
    base nil fin B rfl rfl el hc (this ▸ lt.le) fun e => (lt.ne (e.trans this.symm)).elim
  have : Fintype.card (Fin N × Fin N) = Fintype.card (I (· < a₀)) + Fintype.card (I (a₀ ≤ ·)) + Fintype.card J +
      Fintype.card {x : Fin N × Fin N // Root (insert a₀ ℬ) x.2 x.1} := by
    rw [Fintype.card_eq_sum_ones]
    simp only [I, J, Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : Root (insert a₀ ℬ) x.1 x.2 → ¬ Root (insert a₀ ℬ) x.2 x.1 := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by omega
    clear * - this; grind
  rw [show Fintype.card {x : Fin N × Fin N // Root (insert a₀ ℬ) x.2 x.1} = Fintype.card J from Fintype.card_congr (.subtypeEquiv (.prodComm _ _) fun _ => .rfl),
    Fintype.card_prod, Fintype.card_fin] at this
  simp only [dimX, mul_assoc, this, finrank_pi_fintype, Fintype.card_prod, ranks K hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

omit nil hk in
theorem iio_succ (a : ℕ) : Set.Iio (a + 1) = insert a (Set.Iio a) := by ext; simp

theorem unique {a} (ha : a ≤ N + 1) (fin : ℬ.Finite) (le : n ≤ dimX K N) {c} (hc : (std p j N k χ a₀ ℬ (.Iio a)).IsCocycle n c)
    (ex : (std p j N k χ a₀ ℬ ∅).IsExact c) : (std p j N k χ a₀ ℬ (.Iio a)).IsExact c := by
  induction a generalizing ℬ n c with
  | zero => exact (to_of subset_rfl (by simp)).exact ex
  | succ a ih =>
    rw [iio_succ] at hc ⊢
    exact (cut fin (by omega)).unique (fun i lt h co => ih (by omega) (fin.insert a) (by omega) co
      (low nil hk (fin.insert a) (by omega) ((to_of subset_rfl (by simp)).cocycle co))) hc (ih (by omega) fin le ((to_of subset_rfl (Set.subset_insert _ _)).cocycle hc) ex)

theorem lift {a} (ha : a ≤ N + 1) {c} (hc : (std p j N k χ a₀ ∅ ∅).IsCocycle (dimX K N) c) (ex : ∀ a ≤ N, (std p j N k χ a₀ (insert a ∅) ∅).IsExact c) :
    ∃ c', (std p j N k χ a₀ ∅ (.Iio a)).IsCocycle (dimX K N) c' ∧ (std p j N k χ a₀ ∅ ∅).IsExact (c' - c) := by
  induction a with
  | zero => exact ⟨c, (to_of subset_rfl (by simp)).cocycle hc, exact_zero fun _ _ _ _ => sub_self _⟩
  | succ a ih =>
    obtain ⟨b, co, e⟩ := ih (by omega)
    rw [iio_succ]
    refine ((cut Set.finite_empty (by omega)).lift co (unique nil hk (by omega) (by simp) le_rfl ((to_of (by simp) subset_rfl).cocycle co) ?_)).imp fun c' h => ⟨h.1, ?_⟩
    · convert exact_sub ((to_of (by simp) subset_rfl).exact e) (exact_sub (exact_zero (c := 0) fun _ _ _ _ => rfl) (ex a (by omega))); abel
    · convert exact_sub e ((to_of subset_rfl (by simp)).exact h.2) using 1; abel

end ArtinAllFields.EF.Op.StandardFlagCohomology
