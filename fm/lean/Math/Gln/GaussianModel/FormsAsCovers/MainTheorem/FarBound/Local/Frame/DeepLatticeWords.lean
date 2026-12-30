import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.FreeKernelFormula

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds Diagonal.Pairing
open GaussianFoundations.TestsBoundedBy (even odd)
open MulOpposite (op)
open Submodule (span map_le_iff_le_comap)
open scoped ENNReal

variable {P K Ψ V I : Type} [Divisors P] {d : ℕ} {X : Model P d} [OpField K] [OpField Ψ] [Consts K Ψ] {S : Pairing X} {D D' : P → ℝ}
  {P₀ : Type} [Divisors P₀] {d₀ : ℕ} {X₀ : Model P₀ d₀} {ℓ : Link X₀ X} {D₀ : P₀ → ℝ}

local notation "𝔽" => X.self.Fn
local notation "𝔽₀" => X₀.self.Fn

theorem IsFull.rank_off {R N : Type} [Ring R] [AddCommGroup N] [Module R N] {φ : Ψ →+* Module.End R N} {G : Gauge R} {T Z} (h : IsFull K φ T Z) (c : T.Countable)
    (fin : G Z ⊥ ≠ ∞) {a : K} (l : Lies Tᶜ a) : G (Z.map (φ (emb K Ψ a))) ⊥ = .ofReal ‖a‖ * G Z ⊥ := by
  obtain ⟨Q, sub, k, on⟩ := l.exists_countable
  obtain ⟨J, fix, off⟩ := exists_avoiding c (subset_compl_comm.1 sub) fun c => sites_large (by simpa using c.union k)
  have e (a) : moveHom J (emb K Ψ a) = emb K Ψ (move J a) := (map_move J _ (map_smul _) a).symm
  have := IsFull.rank_const (K := K) (φ := φ.comp (moveHom J)) (fun a _ v m => by
    rw [RingHom.comp_apply, e]; exact h _ ((lies_move J (Nominal.lies a)).mono (image_subset_iff.2 fun t _ => off t)) v m) fin a
  rw [RingHom.comp_apply, e, move_eq_self J on fun t m => fix t (not_not.2 m), mul_comm] at this
  rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul (norm_nonneg a), ← Gauge.real, ← this]
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top fin (G.mono_left (map_le_iff_le_comap.2 (h a l))))).symm

variable (ℓ S) in
abbrev cst : X₀.self.C →+* S.E := (S.x.comp ℓ.fn).toRingHom.comp (emb X₀.self.C 𝔽₀).toRingHom

theorem Descent.exists_undo {B : Degrees K Ψ} (δ : Descent (ℓ.under S) B) (J : Site ↪ Site) {A : Set S.E} (c : A.Countable) (h : ∀ f ∈ A, ∃ D, f ∈ S.poly D D) :
    ∃ θ : X₀.self.Cˣ, ∀ f ∈ A, SemiconjBy (cst S ℓ θ) (moveHom J f) f := by
  choose! L _ e using fun f m => exists_terms (h f m).choose_spec
  have k := c.biUnion fun f _ => (L f).finite_toSet.countable
  obtain ⟨x, sub⟩ := countable_iff_exists_subset_range.1 ((k.image Prod.fst).union (k.image Prod.snd))
  obtain ⟨g, eq⟩ := exists_move_on J (countable_range x)
  obtain ⟨θ, unit, -, conj⟩ := Serves.out (K := X.self.C) (F := 𝔽) g⁻¹ ∅ (g • x ·) countable_empty (by simp)
  obtain ⟨θ, rfl⟩ := ℓ.bijective.2 θ
  obtain ⟨θ, rfl⟩ : IsUnit θ := by rwa [isUnit_iff_rank, ← (twice ℓ.j).rank_map, ← isUnit_iff_rank]
  have key (φ : 𝔽 →ₒ S.E) : ∀ s ∈ range x, SemiconjBy (φ (ℓ.fn (emb _ _ θ.1))) (moveHom J (φ s)) (φ s) := forall_mem_range.2 fun n => by
    rw [ℓ.fn_emb, moveHom_apply, ← map_move J _ (map_smul φ), eq _ ⟨n, rfl⟩]; exact .map ((conj n).trans (by rw [inv_smul_smul])) φ
  refine ⟨θ, fun f m => e f m ▸ List.sum_induction (fun f => SemiconjBy (cst S ℓ θ) (moveHom J f) f) (fun _ _ a b => by simpa only [map_add] using a.add_right b)
    (by simp only [map_zero, SemiconjBy.zero_right]) (List.forall_mem_map.2 fun p i => ?_)⟩
  rw [map_mul]
  exact (key S.x _ (sub (.inl ⟨p, mem_biUnion m i, rfl⟩))).mul_right ((show cst S ℓ θ = _ from δ.agree _) ▸ key S.y _ (sub (.inr ⟨p, mem_biUnion m i, rfl⟩)))

variable {E : Base X} {c : (P → ℝ) → ℝ → E.cone}

def Contracts (𝓢 : S.Scene c) : Prop := ∀ π : S.U →ₗ[S.Φᵐᵒᵖ] S.Φ, ∃ g : 𝓢.T.A →+ 𝓢.N, ∀ u ξ, g (𝓢.T.mul u ξ) = π u • ξ

variable (ℓ) in
def IsStable (𝓢 : S.Scene c) (A : Set S.E) (W : Submodule 𝓢.R 𝓢.T.A) : Prop := ∀ a, (∀ f ∈ A, Commute (cst S ℓ a) f) → W ≤ W.comap (𝓢.T.act (cst S ℓ a))

theorem shut_le_comap_act_cst (𝓢 : S.Scene c) (a D Y) : closedRow 𝓢 D Y ≤ (closedRow 𝓢 D Y).comap (𝓢.T.act (cst S ℓ a)) :=
  closure_le_comap (Gauge.eq_zero _ (by simpa only [zero_add] using! 𝓢.T.map_lat (D := 0) (ℓ.mem (emb_mem_sections_zero a)) D Y))

theorem gauge_cst (𝓢 : S.Scene c) (a) {Y} (fin : 𝓢.G (𝓢.row D Y) ⊥ ≠ ∞) : 𝓢.G ((closedRow 𝓢 D Y).map (𝓢.T.act (cst S ℓ a))) ⊥ = .ofReal ‖a‖ * 𝓢.G (𝓢.row D Y) ⊥ := by
  rw [← 𝓢.G.closure_left (𝓢.row D Y)] at fin ⊢
  exact IsFull.rank_off (φ := (Module.toModuleEnd 𝓢.R 𝓢.T.A).comp (S.x.comp ℓ.fn).toRingHom) (fun a _ _ m => shut_le_comap_act_cst 𝓢 a D Y m) countable_empty fin (by simpa using Nominal.lies a)

theorem isStable_kernel (𝓢 : S.Scene c) {A} {p : S.Rule} (m : p.den.1 ∈ A) (sub : p.B ⊆ A) : IsStable ℓ 𝓢 A (kernel 𝓢 p) := fun a h =>
  closure_le_comap <| Gauge.eq_zero _ <| (𝓢.T.map_whole ..).trans_le <| 𝓢.T.prod_mono
    (map_ideal (x_ring convex_zero (ℓ.mem (emb_mem_sections_zero a))) (forall_mem_image.2 fun _ k => (h _ m).units_inv_right.mul_right (h _ (sub k)))) le_rfl

theorem isStable_formula (𝓢 : S.Scene c) {A N f} (m : f ∈ A) (sub : N ⊆ A) (D Y) : IsStable ℓ 𝓢 A ((plain 𝓢 N D Y).comap (𝓢.T.act f)) := fun a h v k => by
  have : plain 𝓢 N D Y ≤ (plain 𝓢 N D Y).comap (𝓢.T.act (cst S ℓ a)) := iSup₂_le fun g m => map_le_iff_le_comap.2 fun v k =>
    Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem m ⟨_, shut_le_comap_act_cst 𝓢 a D Y k, by simpa only [mul_smul] using! congr($((h g (sub m)).eq.symm) • v)⟩)
  show f • cst S ℓ a • v ∈ plain 𝓢 N D Y
  rw [smul_smul, ← (h f m).eq, mul_smul]; exact this k

namespace Lattices.Basis

variable {B : Degrees K Ψ} {δ : ℓ.Lowering S B} [Fintype V] {deg : V → P₀ → ℝ} {cv : ∀ v, IsConvex (deg v + D₀)} (b : (δ.lattices cv).Basis) {u v w : V}

section

variable (𝓢 : S.Scene c) {Y : Submodule 𝓢.R 𝓢.N}

def base : Ψ →+* Module.End 𝓢.R 𝓢.N := (Module.toModuleEnd 𝓢.R (S := S.Φ) 𝓢.N).comp (δ.j.toRingHom.comp (MulSemiringAction.toRingHom 𝔖 Ψ b.g⁻¹))

def wild (t : 𝔽) : Module.End 𝓢.R 𝓢.N := Module.toModuleEnd 𝓢.R 𝓢.N (S.ι (b.g⁻¹ • ev t))

theorem commute_wild {x : Ψ} {t : 𝔽} (h : x ⫫ ev t) : Commute (b.base 𝓢 x) (b.wild 𝓢 t) :=
  (δ.j.apart (S.ι.apart (h.smul b.g⁻¹).symm).symm).commute.map (Module.toModuleEnd 𝓢.R (S := S.Φ) 𝓢.N)

def poly (v w : V) (L : List (𝔽₀ × 𝔽)) : Module.End 𝓢.R 𝓢.N := (L.map fun p => b.base 𝓢 (b.act v w p.1) * b.wild 𝓢 p.2).sum

def coord (p : V × Fin b.n) : 𝓢.N →ₗ[𝓢.R] 𝓢.T.A := 𝓢.T.mul (δ.val (b.β p))

theorem coord_base (p x ξ) : b.coord 𝓢 p (b.base 𝓢 x ξ) = 𝓢.T.mul (δ.val (b.vec x p)) ξ := (𝓢.T.mul_smul ..).symm

theorem coord_act [DecidableEq V] {s} (m : s ∈ secs X₀ (deg w - deg v)) (p ξ) :
    b.coord 𝓢 p (b.base 𝓢 (b.act v w s) ξ) = if p.1 = w then S.x (ℓ.fn (moveHom b.J s)) • b.coord 𝓢 (v, p.2) ξ else 0 := by
  rw [coord_base, ← mul_one (b.act v w s), b.vec_act m, vec_one, entry_apply, δ.val_smul, 𝓢.T.smul_mul]
  split_ifs
  exacts [rfl, by simp]

theorem coord_wild (p t ξ) : b.coord 𝓢 p (b.wild 𝓢 t ξ) = S.y (moveHom b.J t) • b.coord 𝓢 p ξ := by
  rw [coord, ← 𝓢.T.smul_mul, δ.y_all (ξ := δ.val (b.β p)) t (b.avoid p), 𝓢.T.mul_smul, ← b.smul_ev, ← map_ev, ← map_smul S.ι]; rfl

theorem coord_poly [DecidableEq V] {L : List (𝔽₀ × 𝔽)} (m : ∀ p ∈ L, p.1 ∈ secs X₀ (deg w - deg v)) (p ξ) :
    b.coord 𝓢 p (b.poly 𝓢 v w L ξ) = if p.1 = w then moveHom b.J (total S (L.map (Prod.map ℓ.fn id))) • b.coord 𝓢 (v, p.2) ξ else 0 := by
  have e {F G : Type} [OpField F] [OpField G] (φ : F →ₒ G) (s) : φ (moveHom b.J s) = moveHom b.J (φ s) := map_move b.J _ (map_smul φ) s
  unfold poly total
  induction L with
  | nil => simp [-moveHom_apply]
  | cons a L ih =>
    rw [List.forall_mem_cons] at m
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add, ih m.2, Module.End.mul_apply, b.coord_act 𝓢 m.1, coord_wild, e, Prod.map, id, map_mul, add_smul, mul_smul, ite_add_zero]

theorem cut_coord (p ξ) : cst S ℓ b.e • b.coord 𝓢 p ξ = b.coord 𝓢 p ξ := by
  obtain ⟨x, -, e⟩ := b.vec_mem 1 p
  rw [coord, ← 𝓢.T.smul_mul, ← b.vec_one, ← e]
  exact congrArg (𝓢.T.mul · ξ) (show cst S ℓ b.e • cst S ℓ b.e • δ.val x = cst S ℓ b.e • δ.val x by rw [smul_smul, ← map_mul, b.idem])

theorem exists_dual : ∃ π : V × Fin b.n → S.U →ₗ[S.Φᵐᵒᵖ] S.Φ, IsUnit (∑ p, π p (δ.val (b.β p))) := by
  classical
  obtain ⟨π, -, l⟩ := exists_functional (Φ := S.Φ) (fun p => δ.val (b.β p)) ⊥
  refine ⟨fun p => π ∘ₗ .single _ (fun _ => S.U) p, ?_⟩
  simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, Finset.univ_sum_single]
  refine isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (ENNReal.one_le_ofReal.1 (le_trans ?_ l)))
  have rank (v) : Rk ((δ.lattices cv).row b.e v) ⊥ ≤ Rk (Submodule.span S.Φᵐᵒᵖ (S.act (cst S ℓ b.e) '' (ℓ.under S).lat (deg v + D₀))) ⊥ := by
    have := IsFull.rank_off (K := X₀.self.C) (φ := (Module.toModuleEnd S.Φᵐᵒᵖ S.U).comp (S.x.comp ℓ.fn).toRingHom) (G := Rk) (Z := (ℓ.under S).gen (deg v + D₀)) (T := ∅)
      (fun a _ u m => by simpa only [zero_add] using! map_gen (S := ℓ.under S) (emb_mem_sections_zero a) _ ⟨u, m, rfl⟩) countable_empty (δ.finite (cv v)) (a := b.e) (by simpa using Nominal.lies _)
    rw [Rk_row, δ.rank_lattices, mul_comm, ENNReal.ofReal_mul (norm_nonneg _), Gauge.real, ENNReal.ofReal_toReal (δ.finite (cv v)), ← this, ← Submodule.map_span,
      Rk.map_left, Rk.map_left]; exact (Rk_gen (S := ℓ.under S) ..).le
  grw [← b.sum, Finset.sum_le_sum fun (p : V × Fin b.n) _ => rank p.1, ← Rk.pi, Submodule.pi_univ_bot, ← Submodule.iSup_map_single]
  refine Rk.mono_left (iSup_le fun p => (Submodule.map_span_le ..).2 (forall_mem_image.2 fun ξ m => ?_))
  obtain ⟨x, e⟩ := b.exists_vec (ξ := Pi.single p (emb X₀.self.C 𝔽₀ b.e • δ.val.symm ξ)) fun q => by
    rcases eq_or_ne q p with rfl | n
    exacts [⟨ξ, Rk.le_closure _ (Submodule.subset_span (AddSubgroup.subset_closure m)), (Pi.single_eq_same (M := fun _ => δ.U) ..).symm⟩, by simp [n]]
  exact Submodule.mem_span_singleton.2 ⟨op (δ.j (b.g⁻¹ • x)), e⟩

variable {𝓢} in
theorem coord_injective (h : Contracts 𝓢) : Function.Injective (LinearMap.pi (b.coord 𝓢)) := (injective_iff_map_eq_zero _).2 fun ξ e => by
  obtain ⟨π, u⟩ := b.exists_dual
  rw [← u.smul_eq_zero, Finset.sum_smul]
  exact Finset.sum_eq_zero fun p _ => let ⟨g, k⟩ := h (π p); (k ..).symm.trans ((congrArg g (congrFun e p)).trans (map_zero g))

theorem isFull (h : S.IsFull Y) : IsFull K (b.base 𝓢) ∅ Y := fun a _ => h _ (show δ.j (b.g⁻¹ • emb K Ψ a) ∈ _ from map_smul (emb K Ψ) b.g⁻¹ a ▸ δ.consts _)

theorem le_comap_shut_of_isFull (h : S.IsFull Y) (fin : 𝓢.G Y ⊥ ≠ ∞) (p) : Y ≤ (closedRow 𝓢 ((deg p.1 + D₀) ∘ ℓ.fst) Y).comap (b.coord 𝓢 p) := by
  rw [← Gauge.closure_comap, Gauge.le_closure_iff, ← nonpos_iff_eq_zero]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := (.ofReal · * 𝓢.G Y ⊥)) (tendsto_nhdsWithin_of_tendsto_nhds ?_) (eventually_nhdsWithin_of_forall fun ε z => ?_)
  · simpa using ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0) (.inr fin)
  obtain ⟨a, l, m⟩ := b.near ε z
  grw [← l, ← rank_smul b.g, smul_sub, smul_one, ← (b.isFull 𝓢 h).rank_off countable_empty fin (by simpa using Nominal.lies _)]
  refine le_trans (Gauge.mono_left _ fun ξ k => ?_) ((Gauge.self_sup ..).trans_le (Gauge.anti_right _ bot_le))
  refine Submodule.mem_sup.2 ⟨b.base 𝓢 (emb K Ψ (b.g • a)) ξ, ?_, _, ⟨ξ, k, rfl⟩, by simp⟩
  rw [Submodule.mem_comap, coord_base, vec_apply, map_smul, inv_smul_smul]
  exact (AddSubgroup.closure_le (.comap (𝓢.T.mul.toIntLinearMap.flip ξ).toAddMonoidHom (𝓢.row ((deg p.1 + D₀) ∘ ℓ.fst) Y).toAddSubgroup)).2 (image2_subset_iff.2 fun _ m u j => 𝓢.T.mul_mem ⟨_, ℓ.mem m, u, j, rfl⟩ k)
    (show _ ∈ AddSubgroup.closure (image2 ((ℓ.under S).x · • ·) _ S.seed) from m p)

theorem word_le_iInf_comap_shut [Serves K Ψ] (h : S.IsFull Y) (fin : 𝓢.G (word 𝓢.G (b.base 𝓢) b.frame.ring Y) ⊥ ≠ ∞) :
    word 𝓢.G (b.base 𝓢) b.frame.ring Y ≤ ⨅ p, (closedRow 𝓢 ((deg p.1 + D₀) ∘ ℓ.fst) Y).comap (b.coord 𝓢 p) := by
  classical
  refine (word_le (Z' := word 𝓢.G (b.base 𝓢) b.letters Y) (Gauge.closed_closure ..) le_word fun _ m => sup_le (c := subspaceStabilizer₂ _ _) (fun _ m _ => mem_word m) ?_ m).trans
    (word_le (.iInf fun _ => (Gauge.closed_closure ..).comap _) (le_iInf (b.le_comap_shut_of_isFull 𝓢 h (ne_top_of_le_ne_top fin (Gauge.mono_left _ le_word))))
      fun _ m => (Subring.closure_le (t := subspaceStabilizer₂ _ _)).2 ?_ m)
  · rintro _ ⟨a, rfl⟩
    exact b.isRing.natural_off ((lies_ev _).mono (disjoint_halves.mono_right b.subset).subset_compl_right) countable_empty (empty_subset _) (b.isFull 𝓢 h)
      (ne_top_of_le_ne_top fin (Gauge.mono_left _ (word_mono le_sup_left le_rfl))) fun _ m => by simpa using (b.isFull 𝓢 h).mem (ev a) m
  rintro _ ⟨v, w, s, m, rfl⟩ ξ k
  simp only [Submodule.mem_iInf, Submodule.mem_comap, b.coord_act 𝓢 m] at k ⊢
  intro p
  split_ifs with e
  exacts [closure_le_comap (Gauge.eq_zero _ ((𝓢.T.map_lat (ℓ.mem (smul_mem_sections₃ _ m)) ..).trans_eq (by rw [e, ← Pi.add_comp, ← add_assoc, sub_add_cancel]))) (k (v, p.2)), zero_mem _]

def corners (Y : Submodule 𝓢.R 𝓢.N) : Submodule 𝓢.R (V × Fin b.n → 𝓢.T.A) := .pi univ fun p => (closedRow 𝓢 ((deg p.1 + D₀) ∘ ℓ.fst) Y).map (𝓢.T.act (cst S ℓ b.e))

theorem map_le_corners (h : S.IsFull Y) (fin : 𝓢.G Y ⊥ ≠ ∞) : Y.map (.pi (b.coord 𝓢)) ≤ b.corners 𝓢 Y :=
  map_le_iff_le_comap.2 fun ξ m p _ => ⟨b.coord 𝓢 p ξ, b.le_comap_shut_of_isFull 𝓢 h fin p m, b.cut_coord 𝓢 p ξ⟩

theorem gauge_corners {η : V × Fin b.n → ℝ≥0∞} (fin : ∀ v, 𝓢.G (𝓢.row ((deg v + D₀) ∘ ℓ.fst) Y) ⊥ ≠ ∞)
    (len : ∀ p : V × Fin b.n, 𝓢.G (𝓢.row ((deg p.1 + D₀) ∘ ℓ.fst) Y) ⊥ ≤ Rk ((ℓ.under S).gen (deg p.1 + D₀)) ⊥ * 𝓢.G Y ⊥ + η p) : 𝓢.G (b.corners 𝓢 Y) ⊥ ≤ ∑ p, η p + 𝓢.G Y ⊥ := by
  rw [corners, ← Submodule.pi_univ_bot, Gauge.pi, ← one_mul (𝓢.G Y ⊥), ← b.sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  grw [gauge_cst 𝓢 _ (fin _), len, Rk_row, δ.rank_lattices, ENNReal.ofReal_mul' (norm_nonneg _), Gauge.real, ENNReal.ofReal_toReal (δ.finite (cv _)), mul_add,
    mul_le_of_le_one_left' (a := η p) (ENNReal.ofReal_le_one.2 (Laurent.rank_le_one b.e))]
  exact le_of_eq (by ring)

theorem gauge_corners_add (k : Contracts 𝓢) (h : S.IsFull Y) (fin : 𝓢.G Y ⊥ ≠ ∞) :
    𝓢.G (b.corners 𝓢 Y) (Y.map (.pi (b.coord 𝓢))) + 𝓢.G Y ⊥ = 𝓢.G (b.corners 𝓢 Y) ⊥ := by
  rw [← 𝓢.G.map_eq (b.coord_injective k) Y, Submodule.map_bot, 𝓢.G.add_of_le (b.map_le_corners 𝓢 h fin) bot_le]

def pull (θ : X₀.self.Cˣ) (v : V) (W : Submodule 𝓢.R 𝓢.T.A) : Submodule 𝓢.R 𝓢.N := ⨅ i, (W.comap (𝓢.T.act (cst S ℓ θ))).comap (b.coord 𝓢 (v, i))

theorem gauge_pull_le {A : Set S.E} (k : A.Countable) {θ : X₀.self.Cˣ} (undo : ∀ f ∈ A, SemiconjBy (cst S ℓ θ) (moveHom b.J f) f) {W W'} (s : IsStable ℓ 𝓢 A W) (t : IsStable ℓ 𝓢 A W')
    (le : W' ≤ W) (fin : 𝓢.G W ⊥ ≠ ∞) (v) : 𝓢.G (b.pull 𝓢 θ v W) (b.pull 𝓢 θ v W') ≤ .ofReal (∑ v, (δ.lattices cv).rank v)⁻¹ * 𝓢.G W W' := by
  obtain ⟨T, cT, lies⟩ := exists_lies_all k
  have onto : Function.Surjective (𝓢.T.act (cst S ℓ θ)) := MulAction.surjective (θ.map (cst S ℓ).toMonoidHom)
  have same (W) : 𝓢.G (.comap (𝓢.T.act (cst S ℓ θ)) W) ⊥ = 𝓢.G W ⊥ := by
    rw [← 𝓢.G.comap_eq onto W, Submodule.comap_bot, LinearMap.ker_eq_bot.2 (by exact 𝓢.T.injective_act (θ.map (cst S ℓ).toMonoidHom))]
  have full {W} (s : IsStable ℓ 𝓢 A W) : IsFull X₀.self.C ((Module.toModuleEnd 𝓢.R 𝓢.T.A).comp (S.x.comp ℓ.fn).toRingHom) (b.J '' T) (W.comap (𝓢.T.act (cst S ℓ θ))) := fun a l ξ m => by
    have := s (θ * a * ↑θ⁻¹) (fun f i => by
      rw [map_mul, map_mul]
      exact ((undo f i).mul_left (commute_of_lies (lies_move b.J (lies f i)) ((S.x.comp ℓ.fn).lies_iff.2 (lies_emb l))).symm).mul_left
        (SemiconjBy.units_inv_symm_left (a := θ.map (cst S ℓ).toMonoidHom) (undo f i))) m
    replace : cst S ℓ (θ * a * ↑θ⁻¹) • cst S ℓ θ • ξ ∈ W := this
    rwa [smul_smul, ← map_mul, Units.inv_mul_cancel_right, map_mul, mul_smul] at this
  have cut {W} (s : IsStable ℓ 𝓢 A W) (fin : 𝓢.G W ⊥ ≠ ∞) : 𝓢.G ((W.comap (𝓢.T.act (cst S ℓ θ))).map (𝓢.T.act (cst S ℓ b.e))) ⊥ = .ofReal ‖b.e‖ * 𝓢.G W ⊥ :=
    same W ▸ (full s).rank_off (cT.image b.J) ((same W).trans_ne fin) (b.off.mono (by simp))
  have ne := ne_top_of_le_ne_top fin (𝓢.G.mono_left le)
  have e := 𝓢.G.add_of_le (Submodule.map_mono (f := 𝓢.T.act (cst S ℓ b.e)) (Submodule.comap_mono (f := 𝓢.T.act (cst S ℓ θ)) le)) bot_le
  rw [cut s fin, cut t ne, ← 𝓢.G.add_of_le le bot_le, mul_add, ENNReal.add_left_inj (by finiteness)] at e
  rw [← b.rank, ENNReal.ofReal_mul b.n.cast_nonneg, mul_assoc, ← e, ENNReal.ofReal_natCast, ← nsmul_eq_mul, ← Fin.sum_const]
  refine (Gauge.iInf_le_sum ..).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (𝓢.G.comap_le (b.coord 𝓢 (v, i)) ..).trans' (Gauge.mono _ (iInf_le_of_le i fun ξ m => ⟨_, m, b.cut_coord ..⟩) (Submodule.comap_mono ?_))
  exact map_le_iff_le_comap.2 (full t _ (b.off.mono (by simp)))

end

theorem tendsto_corners {l : Filter I} {𝓢 : I → S.Scene c} {Y : ∀ i, Submodule (𝓢 i).R (𝓢 i).N} (free : S.IsFree) (k : ∀ i, Contracts (𝓢 i)) (h : Pairing.IsDeep l Y)
    (full : ∀ v, Rk (S.gen ((deg v + D₀) ∘ ℓ.fst)) ⊥ = Rk ((ℓ.under S).gen (deg v + D₀)) ⊥) :
    Tendsto (fun i => (𝓢 i).G (b.corners (𝓢 i) (Y i)) ((Y i).map (.pi (b.coord (𝓢 i))))) l (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε z => by
  obtain ⟨η, pos, small⟩ := ENNReal.exists_pos_sum_of_countable' z.ne' (V × Fin b.n)
  rw [tsum_fintype] at small
  obtain ⟨m, bound⟩ := h.bounded
  have len (p : V × Fin b.n) := Below.iff.1 (full p.1 ▸ h.below free (ℓ.convex (cv p.1))) _ (pos p)
  have rows (v : V) := h.finite free (ℓ.convex (cv v))
  filter_upwards [bound, eventually_all.2 len, eventually_all.2 rows] with i bound len rows
  have fin := ne_top_of_le_ne_top ENNReal.coe_ne_top bound
  exact (ENNReal.le_of_add_le_add_right fin ((b.gauge_corners_add (𝓢 i) (k i) (h.full i) fin).trans_le (b.gauge_corners (𝓢 i) rows len))).trans small.le

end Lattices.Basis

end FormsAsCovers.Summit.Far
