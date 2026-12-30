import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.FiniteRankHomotopy
noncomputable section
open Filter Topology Set Metric
namespace ArtinAllFields.Ch.PD.Top
open ArtinSoluble.L.Op
open ArtinSoluble.Z.K (map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_map cob_zero cob_neg)
variable {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} [MulAction Γ X] {B K : Set X} {δ : ℝ} {r s t : List X}
  {p q : X} {D L : ℕ} {α η : List X → ℤ} {P H : List X → List X →₀ ℤ}

theorem undo (γ : Γ) (s : List X) : (s.map (γ • ·)).map (γ⁻¹ • ·) = s := by simp [Function.comp_def]
theorem undo' (γ : Γ) (s : List X) : (s.map (γ⁻¹ • ·)).map (γ • ·) = s := by simp [Function.comp_def]

theorem eqv_iff : Eqv Γ P ↔ ∀ (γ : Γ) (s r : List X), P (s.map (γ • ·)) (r.map (γ • ·)) = P s r := by
  classical
  have (γ : Γ) (z : List X →₀ ℤ) (r : List X) : mp (γ • ·) z (r.map (γ • ·)) = z r :=
    FiniteDomination.listChain_linearMap_ext (Finsupp.lapply _ ∘ₗ mp (γ • ·)) (Finsupp.lapply r) (fun s => by
      rw [LinearMap.comp_apply, FiniteDomination.map_delta₂]; exact Finsupp.single_apply_left (List.map_injective_iff.2 (MulAction.injective γ)) _ _ _) z
  exact ⟨fun e γ s r => by rw [e, this], fun e γ s => Finsupp.ext fun r => by rw [← undo' γ r, e, this]⟩

theorem hull_act (h : IsLin Γ X) (γ : Γ) (m : p ∈ hull s) : γ • p ∈ hull (s.map (γ • ·)) :=
  hull_in (isConvex_preimage_smul h γ (K := hull (s.map (γ • ·))) (isConvex_of_mem_iff h.convex (convex_convexHull _ _) fun _ => Iff.rfl))
    (fun _ m => vertex (List.mem_map_of_mem m)) m

theorem cpt_hull (h : Convex ℝ X) (s : List X) : IsCompact (hull s) :=
  IsInducing.subtypeVal.isCompact_preimage' ((s.finite_toSet.image _).isCompact_convexHull ℝ)
    (convexHull_min (image_subset_range _ _) (by rwa [Subtype.range_coe]))

theorem ne_nil (m : p ∈ hull s) : s ≠ [] := by rintro rfl; simp [hull] at m

theorem cob_at : cob P s r = cob (P · r) s := map_cob (Finsupp.applyAddHom (M := ℤ) r) _ _

variable (X) in
def cocyc : AddSubgroup (List X → ℤ) where
  carrier := {α | Cpt α ∧ cob α = 0}
  zero_mem' := ⟨⟨∅, isCompact_empty, fun _ k => (k rfl).elim⟩, funext fun _ => cob_zero⟩
  add_mem' := by
    rintro α β ⟨⟨A, a, u⟩, c⟩ ⟨⟨B, b, v⟩, d⟩
    refine ⟨⟨_, a.union b, fun s k => ?_⟩, funext fun s => cob_add.trans (by simp [c, d])⟩
    obtain k | k : α s ≠ 0 ∨ β s ≠ 0 := by rw [Pi.add_apply] at k; omega
    exacts [(u s k).imp fun _ => .imp_left .inl, (v s k).imp fun _ => .imp_left .inr]
  neg_mem' := by
    rintro α ⟨⟨A, a, u⟩, c⟩
    exact ⟨⟨A, a, fun s k => u s (neg_ne_zero.1 k)⟩, funext fun s => cob_neg.trans (by simp [c])⟩

def trHom (o : Orient X D) : cocyc X →+ ℤ := .ofMapSub (o.tr ·) fun a b => o.tr_sub _ _ a.2.1 b.2.1 a.2.2 b.2.2

theorem θ_mem (o : Orient X D) (p : X) : o.θ p ∈ cocyc X := ⟨⟨_, isCompact_singleton, o.supp p⟩, o.closed p⟩

theorem tr_smul (o : Orient X D) (a : α ∈ cocyc X) (n : ℤ) : o.tr (n • α) = n * o.tr α := map_zsmul (trHom o) n ⟨α, a⟩

theorem tr_sub_smul (o : Orient X D) (a : α ∈ cocyc X) (b : η ∈ cocyc X) (n : ℤ) : o.tr (α - n • η) = o.tr α - n * o.tr η := by
  rw [← tr_smul o b]; exact map_sub (trHom o) ⟨α, a⟩ ⟨_, zsmul_mem b n⟩

theorem split (o : Orient X D) (c : IsCompact K) (cv : Cvx K) (m : p ∈ K) (u : CochainSupportedOn K α) (cl : cob α = 0) :
    ∃ β, CochainSupportedOn K β ∧ cob β = α - o.tr α • o.θ p := by
  have a : α ∈ cocyc X := ⟨⟨K, c, u⟩, cl⟩
  refine o.exact K _ c cv (fun s k => ?_) (sub_mem a (zsmul_mem (θ_mem o p) _)).2 (by rw [tr_sub_smul o a (θ_mem o p), o.tr_θ]; simp)
  by_cases e : α s = 0
  · obtain ⟨_, rfl, e⟩ := o.supp p s fun e' => k (by simp [e, e'])
    exact ⟨_, m, e⟩
  · exact u s e

theorem high (o : Orient X D) (c : IsCompact K) (cv : Cvx K) (u : CochainSupportedOn K α) (cl : cob α = 0) (len : ∀ s, α s ≠ 0 → s.length = L) (lt : D + 1 < L) :
    ∃ β, cob β = α ∧ ∀ s, β s ≠ 0 → (∃ t, α t ≠ 0) ∧ s.length + 1 = L ∧ ∃ q ∈ K, q ∈ hull s := by
  by_cases! z : ∀ t, α t = 0
  · exact ⟨fun _ => 0, funext (by simp [z]), by simp⟩
  obtain ⟨p, m, -⟩ := u _ z.choose_spec
  obtain ⟨β, b, e⟩ := split o c cv m u cl
  refine ⟨fun s => if s.length + 1 = L then β s else 0, funext fun s => ?_, fun s k => ⟨z, (ite_ne_right_iff.1 k).imp_right (b s)⟩⟩
  by_cases l : s.length = L
  · rw [cob_congr (c' := β) fun t _ e => if_pos (e.trans l), e]
    simp [not_imp_comm.1 (o.len p s) (by omega)]
  · rw [cob_congr (c' := fun _ => 0) fun t _ e => if_neg (by omega), cob_zero, not_imp_comm.1 (len s) l]

theorem cpt_act (h : IsLin Γ X) (γ : Γ) : Cpt α → Cpt fun s => α (s.map (γ • ·)) := fun ⟨_, c, u⟩ =>
  ⟨_, c.image (cont h γ⁻¹), fun s k => let ⟨p, a, b⟩ := u _ k; ⟨_, ⟨p, a, rfl⟩, undo γ s ▸ hull_act h γ⁻¹ b⟩⟩

theorem tr_act (h : IsLin Γ X) {o : Orient X D} (inv : o.Inv Γ) (c : IsCompact K) (cv : Cvx K) (m : p ∈ K) (u : CochainSupportedOn K α) (cl : cob α = 0) (γ : Γ) :
    o.tr (fun s => α (s.map (γ • ·))) = o.tr α := by
  have mem {α} (a : α ∈ cocyc X) : (fun s : List X => α (s.map (γ • ·))) ∈ cocyc X :=
    ⟨cpt_act h γ a.1, funext fun s => (cob_map _ _ _).symm.trans (congrFun a.2 _)⟩
  obtain ⟨β, b, e⟩ := split o c cv m u cl
  have := tr_sub_smul o (mem (α := α) ⟨⟨K, c, u⟩, cl⟩) (mem (θ_mem o p)) (o.tr α)
  rw [inv, mul_one] at this
  rw [← sub_eq_zero, ← this, ← o.tr_cob _ (cpt_act h γ ⟨K, c, b⟩)]
  exact congrArg _ (funext fun s => by rw [← cob_map, e]; rfl)

variable (Γ B) in
def MeetsOrbit (r : List X) : Prop := ∃ γ : Γ, ∃ p ∈ hull r, γ • p ∈ B

theorem MeetsOrbit.of (a : p ∈ B) (b : p ∈ hull r) : MeetsOrbit Γ B r := ⟨1, p, b, by simpa⟩

theorem meetsOrbit_map_smul (h : IsLin Γ X) (γ : Γ) : MeetsOrbit Γ B (r.map (γ • ·)) ↔ MeetsOrbit Γ B r := by
  have (γ : Γ) {r} : MeetsOrbit Γ B r → MeetsOrbit Γ B (r.map (γ • ·)) := fun ⟨σ, p, a, b⟩ => ⟨σ * γ⁻¹, _, hull_act h γ a, by simpa [mul_smul]⟩
  exact ⟨fun m => undo γ r ▸ this γ⁻¹ m, this γ⟩

theorem smul_mem_car_map (h : IsLin Γ X) (γ : Γ) (m : q ∈ car Γ B δ r) : γ • q ∈ car Γ B δ (r.map (γ • ·)) := fun σ p a b => by
  simpa [mul_smul] using m (σ * γ) (γ⁻¹ • p) (undo γ r ▸ hull_act h γ⁻¹ a) (by simpa [mul_smul])

theorem isCompact_car (h : IsLin Γ X) (cδ : IsCompact (cthickening δ B)) : MeetsOrbit Γ B r → IsCompact (car Γ B δ r) := fun ⟨γ, p, a, b⟩ => by
  refine (cδ.image (cont h γ⁻¹)).of_isClosed_subset ?_ fun q m => ⟨_, mem_cthickening_of_dist_le _ _ _ _ b (m γ p a b), by simp⟩
  simp only [car, setOf_forall]
  exact isClosed_iInter fun γ => isClosed_biInter fun p _ => isClosed_iInter fun _ => isClosed_le ((cont h γ).dist continuous_const) continuous_const

theorem cvx_car_of_isLin (h : IsLin Γ X) : Cvx (car Γ B δ r) := by
  choose A e using h.lin
  refine isConvex_of_mem_iff h.convex (C := ⋂ γ : Γ, ⋂ p ∈ hull r, ⋂ _ : γ • p ∈ B, (A γ).toLinearMap ⁻¹' closedBall (γ • p).1 δ)
    (convex_iInter fun γ => convex_iInter₂ fun p _ => convex_iInter fun _ => (convex_closedBall _ _).linear_preimage _) fun x => ?_
  simp only [mem_iInter, mem_preimage, ContinuousLinearMap.coe_coe, ← e]; rfl

theorem cpt_ball (cδ : IsCompact (cthickening δ B)) (m : p ∈ B) : IsCompact (closedBall p δ) :=
  cδ.of_isClosed_subset isClosed_closedBall (closedBall_subset_cthickening m δ)

theorem IsNet.on (N : IsNet Γ B δ P H) (a : p ∈ B) (b : p ∈ hull r) : CochainSupportedOn (closedBall p δ) (P · r) := fun s k =>
  (N.onP r (ne_nil b) s k).imp fun q => .imp_left fun m => by simpa using m 1 p b (by simpa)

variable (B) in
def Low (P : List X → List X →₀ ℤ) (L : ℕ) : Prop := ∀ s r, ∀ p ∈ B, p ∈ hull r → P s r ≠ 0 → r.length ≤ L

theorem IsNet.closed (h : IsLin Γ X) (N : IsNet Γ B δ P H) (low : Low B P r.length) : MeetsOrbit Γ B r → cob (P · r) = 0 := fun ⟨γ, p, a, b⟩ =>
  funext fun s => by_contra fun k => by
    rw [← cob_at, ← N.isOp.bd] at k
    obtain ⟨u, k, f⟩ := ex_ne k
    have := low (s.map (γ • ·)) _ _ b (hull_act h γ (hull_le (fun y m => vertex ((face_of f).1 m)) a)) (by rwa [eqv_iff.1 N.isOp.eqv])
    rw [List.length_map, ← (face_of f).2] at this; omega

theorem IsNet.exists_fill (h : IsProper Γ X) (o : Orient X D) (cδ : IsCompact (cthickening δ B)) (N : IsNet Γ B δ P H) (low : Low B P L) (lt : D + 1 < L) :
    ∃ G : List X → List X →₀ ℤ, Eqv Γ G ∧ ∀ r, (MeetsOrbit Γ B r ∧ r.length = L → ∀ s, cob (G · r) s = P s r) ∧
      ∀ s, G s r ≠ 0 → (MeetsOrbit Γ B r ∧ r.length = L) ∧ (∃ t, P t r ≠ 0) ∧ s.length + 1 = L ∧ ∃ q ∈ car Γ B δ r, q ∈ hull s := by
  have l := h.toIsLin
  have Pe := eqv_iff.1 N.isOp.eqv
  let R (r : List X) (β : List X → ℤ) : Prop := (MeetsOrbit Γ B r ∧ r.length = L → ∀ s, cob β s = P s r) ∧
    ∀ s, β s ≠ 0 → (MeetsOrbit Γ B r ∧ r.length = L) ∧ (∃ t, P t r ≠ 0) ∧ s.length + 1 = L ∧ ∃ q ∈ car Γ B δ r, q ∈ hull s
  have (r : List X) : ∃ β, R r β := by
    by_cases m : MeetsOrbit Γ B r ∧ r.length = L
    · obtain ⟨β, a, b⟩ := high o (isCompact_car l cδ m.1) (cvx_car_of_isLin l) (N.onP r (let ⟨_, _, a, _⟩ := m.1; ne_nil a)) (N.closed l (m.2 ▸ low) m.1)
        (fun s k => (N.isOp.len _ _ k).symm.trans m.2) lt
      exact ⟨β, fun _ => congrFun a, fun s k => ⟨m, b s k⟩⟩
    · exact ⟨0, fun k => (m k).elim, fun _ k => (k rfl).elim⟩
  choose β hβ using this
  have act (γ : Γ) {r β} (k : R r β) : R (r.map (γ • ·)) fun s => β (s.map (γ⁻¹ • ·)) := by
    simp only [R, meetsOrbit_map_smul l, List.length_map]
    refine ⟨fun m s => by rw [← cob_map, k.1 m, ← Pe γ, undo'], fun s n => ?_⟩
    obtain ⟨a, ⟨t, b⟩, c, q, d, e⟩ := k.2 _ n
    exact ⟨a, ⟨t.map (γ • ·), by rwa [Pe]⟩, by rwa [List.length_map] at c, _, smul_mem_car_map l γ d, undo' γ s ▸ hull_act l γ e⟩
  obtain ⟨b, hb, be⟩ : ∃ b : List X → List X → ℤ, (∀ r, R r (b r)) ∧ ∀ (γ : Γ) (s r : List X), r ≠ [] → b (r.map (γ • ·)) (s.map (γ • ·)) = b r s := by
    obtain ⟨g, hg⟩ : ∃ g : List X → Γ, ∀ (γ : Γ) (r : List X), r ≠ [] → g (r.map (γ • ·)) = γ * g r := by
      obtain ⟨g, hg⟩ := exists_gauge Γ X
      exact ⟨fun r => r.head?.elim 1 g, fun γ r n => match r with | x :: _ => hg x (free_pt h · x) γ⟩
    refine ⟨fun r s => β (r.map ((g r)⁻¹ • ·)) (s.map ((g r)⁻¹ • ·)), fun r => ?_, fun γ s r n => ?_⟩
    · have := act (g r) (hβ (r.map ((g r)⁻¹ • ·))); rwa [undo'] at this
    · simp only [hg γ r n, List.map_map, Function.comp_def, mul_inv_rev, mul_smul, inv_smul_smul]
  have fin (s) : (Function.support (b · s)).Finite :=
    ((h.proper _ (cδ.union (cpt_hull h.convex s))).image2 (fun (γ : Γ) (r : List X) => r.map (γ⁻¹ • ·)) N.fin).subset fun r k => by
      obtain ⟨⟨⟨γ, p, a, b⟩, -⟩, ⟨t, c⟩, -, q, d, e⟩ := (hb r).2 s k
      exact ⟨γ, ⟨q, .inr e, .inl (mem_cthickening_of_dist_le _ _ _ _ b (d γ p a b))⟩, _,
        ⟨⟨_, b, hull_act l γ a⟩, t.map (γ • ·), by rwa [Pe]⟩, undo γ r⟩
  refine ⟨fun s => .ofSupportFinite _ (fin s), eqv_iff.2 fun γ s r => ?_, hb⟩
  obtain rfl | n := eq_or_ne r []
  · have (s : List X) : b [] s = 0 := by_contra fun k => let ⟨_, _, a, _⟩ := ((hb []).2 s k).1.1; ne_nil a rfl
    exact (this _).trans (this _).symm
  · exact be γ s r n

theorem IsNet.lower (h : IsProper Γ X) (o : Orient X D) (cδ : IsCompact (cthickening δ B)) (N : IsNet Γ B δ P H) (low : Low B P (L + 1)) (lt : D < L) :
    ∃ P H, IsNet Γ B δ P H ∧ Low B P L := by
  obtain ⟨G, Ge, hG⟩ := N.exists_fill h o cδ low (by omega)
  have three {s r} (k : (P s - FiniteDomination.bd (G s) - cob G s) r ≠ 0) :
      P s r ≠ 0 ∨ (∃ u, G s u ≠ 0 ∧ cob dl u r ≠ 0) ∨ ∃ t ⊆ s, t.length + 1 = s.length ∧ G t r ≠ 0 :=
    Or.imp_right (Or.imp ex_ne cob_ne) (show _ ∨ FiniteDomination.bd (G s) r ≠ 0 ∨ cob G s r ≠ 0 by simp only [Finsupp.sub_apply] at k; omega)
  have two {s r} (k : (H s + G s) r ≠ 0) : H s r ≠ 0 ∨ G s r ≠ 0 := by rw [Finsupp.add_apply] at k; omega
  have mono {r u : List X} (a : r ⊆ u) : hull r ⊆ hull u := hull_le fun y m => vertex (a m)
  refine ⟨fun s => P s - FiniteDomination.bd (G s) - cob G s, fun s => H s + G s, ⟨fun γ s => by simp only [map_add, N.eqv γ, Ge γ], fun s => ?_, fun s r k => ?_, ?_,
    fun r n s k => ?_, fun r p a b s k => ?_, ?_⟩, fun s r p a b k => ?_⟩
  · rw [map_add, cob_add, N.bd]; abel
  · exact (two k).elim (N.len s r) fun k => let ⟨a, _, b, _⟩ := (hG r).2 s k; a.2.trans b.symm
  · rw [N.nil, zero_add]; exact Finsupp.ext fun r => by_contra fun k => by have := ((hG r).2 [] k).2.2.1; rw [List.length_nil] at this; omega
  · obtain k | ⟨u, k, f⟩ | ⟨t, f, -, k⟩ := three k
    · exact N.onP r n s k
    · exact ((hG u).2 s k).2.2.2.imp fun q => .imp_left fun m γ p a => m γ p (mono (face_of f).1 a)
    · exact ((hG r).2 t k).2.2.2.imp fun q => .imp_right (mono f ·)
  · exact (two k).elim (N.onH r p a b s) fun k => ((hG r).2 s k).2.2.2.imp fun q => .imp_left fun m => by simpa using m 1 p b (by simpa)
  · refine (N.fin.union (N.fin.biUnion fun u _ => (cob dl u).support.finite_toSet)).subset ?_
    rintro r ⟨m, s, k⟩
    obtain k | ⟨u, k, f⟩ | ⟨t, -, -, k⟩ := three k
    · exact .inl ⟨m, s, k⟩
    · exact .inr (mem_biUnion (x := u) ⟨m.imp fun p => .imp_right (mono (face_of f).1 ·), ((hG u).2 s k).2.1⟩ (Finsupp.mem_support_iff.2 f))
    · exact .inl ⟨m, ((hG r).2 t k).2.1⟩
  by_contra! le
  have no (u) (k : G s u ≠ 0) (f : cob dl u r ≠ 0) : False := by have := ((hG u).2 s k).1.2; have := (face_of f).2; omega
  have len : r.length = L + 1 := by
    obtain k | ⟨u, k, f⟩ | ⟨t, -, -, k⟩ := three k
    exacts [(low s r p a b k).antisymm le, (no u k f).elim, ((hG r).2 t k).1.2]
  simp only [Finsupp.sub_apply, cob_at, (hG r).1 ⟨.of a b, len⟩] at k
  obtain ⟨u, k, f⟩ := ex_ne (show FiniteDomination.bd (G s) r ≠ 0 by omega)
  exact no u k f

variable [FiniteDimensional ℝ V]

theorem exists_low (h : IsProper Γ X) (o : Orient X D) (cp : IsCompact B) (pos : 0 < δ) (cδ : IsCompact (cthickening δ B)) :
    ∃ P H, IsNet Γ B δ P H ∧ Low B P (D + 1) := by
  obtain ⟨L, k⟩ : ∃ L P H, IsNet Γ B δ P H ∧ Low B P (D + 1 + L) := by
    obtain ⟨P, H, N⟩ := exists_isNet h cp pos cδ
    obtain ⟨L, le⟩ := (N.fin.image List.length).bddAbove
    exact ⟨L, P, H, N, fun s r p a b k => le_add_left (le ⟨r, ⟨⟨p, a, b⟩, s, k⟩, rfl⟩)⟩
  induction L with
  | zero => exact k
  | succ L ih => obtain ⟨P, H, N, low⟩ := k; exact ih (N.lower h o cδ low (by omega))

theorem cycle (h : IsProper Γ X) (o : Orient X D) (inv : o.Inv Γ) (cp : IsCompact B) :
    ∃ z : List X → ℤ, IsCh (1 : Representation ℤ Γ ℤ) (D + 1) z ∧ Off B (bdry z) ∧ ∀ p ∈ B, pair (o.θ p) z = 1 := by
  classical
  have l := h.toIsLin
  have := h.isOpen.locallyCompactSpace
  obtain ⟨δ, pos, cδ⟩ := cp.exists_isCompact_cthickening
  obtain ⟨P, H, N, low⟩ := exists_low h o cp pos cδ
  have Pe := eqv_iff.1 N.isOp.eqv
  have cl {r p} (a : p ∈ B) (b : p ∈ hull r) (e : r.length = D + 1) : cob (P · r) = 0 := N.closed l (e ▸ low) (.of a b)
  obtain ⟨z, hz⟩ : ∃ z : List X → ℤ, ∀ r, z r = if MeetsOrbit Γ B r ∧ r.length = D + 1 then o.tr (P · r) else 0 := ⟨_, fun _ => rfl⟩
  have supp {r} (k : z r ≠ 0) : (MeetsOrbit Γ B r ∧ r.length = D + 1) ∧ ∃ s, P s r ≠ 0 := (ite_ne_right_iff.1 (hz r ▸ k)).imp_right fun k => by
    contrapose! k; simp only [k]; exact map_zero (trHom o)
  have key {η} (u : CochainSupportedOn B η) (len : ∀ r, η r ≠ 0 → r.length = D + 1) :
      (fun s => ex η (P s)) ∈ cocyc X ∧ pair η z = o.tr fun s => ex η (P s) := by
    have one (r) : η r • (P · r) ∈ cocyc X ∧ η r • z r = o.tr (η r • (P · r)) := by
      by_cases k : η r = 0
      · simp only [k, zero_smul]; exact ⟨zero_mem _, (map_zero (trHom o)).symm⟩
      obtain ⟨p, a, b⟩ := u r k
      have m : (P · r) ∈ cocyc X := ⟨⟨_, cpt_ball cδ a, N.on a b⟩, cl a b (len r k)⟩
      exact ⟨zsmul_mem m _, by rw [tr_smul o m, hz, if_pos ⟨.of a b, len r k⟩]; rfl⟩
    have e : (fun s => ex η (P s)) = (∑ r ∈ N.fin.toFinset, ⟨_, (one r).1⟩ : cocyc X).1 := funext fun s => by
      rw [AddSubgroup.val_finsetSum, Finset.sum_apply, ex, Finsupp.linearCombination_apply, Finsupp.sum,
        ← finsum_eq_sum_of_support_subset (fun r => P s r • η r) fun r k => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul k),
        finsum_eq_sum_of_support_subset (fun r => P s r • η r) (s := N.fin.toFinset)
          fun r k => N.fin.mem_toFinset.2 ⟨u r (right_ne_zero_of_smul k), s, left_ne_zero_of_smul k⟩]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [e]
    refine ⟨Subtype.mem _, Eq.trans ?_ (map_sum (trHom o) _ _).symm⟩
    rw [pair, finsum_eq_sum_of_support_subset (fun r => η r • z r) (s := N.fin.toFinset)
      fun r k => N.fin.mem_toFinset.2 ⟨u r (left_ne_zero_of_smul k), (supp (right_ne_zero_of_smul k)).2⟩]
    exact Finset.sum_congr rfl fun r _ => (one r).2
  refine ⟨z, ⟨fun r k => (supp k).1.2, fun γ r => ?_, N.fin.toFinset, fun r k => ?_⟩, fun r p a b => ?_, fun p a => ?_⟩
  · change _ = z r
    simp only [hz, meetsOrbit_map_smul l, List.length_map]
    refine ite_congr rfl (fun ⟨⟨σ, p, a, b⟩, e⟩ => ?_) fun _ => rfl
    have (γ : Γ) : o.tr (P · (r.map (γ • ·))) = o.tr (P · (r.map (σ • ·))) := by
      rw [← tr_act l inv (cpt_ball cδ b) (isConvex_closedBall h.convex _ _) (mem_closedBall_self pos.le) (N.on b (hull_act l σ a))
        (cl b (hull_act l σ a) (by rwa [List.length_map])) (σ * γ⁻¹)]
      exact congrArg _ (funext fun s => by rw [← Pe (σ * γ⁻¹) s]; simp only [List.map_map, Function.comp_def, mul_smul, inv_smul_smul])
    rw [this, ← this 1]; simp only [one_smul, List.map_id']
  · obtain ⟨⟨⟨γ, p, a, b⟩, -⟩, s, k⟩ := supp k
    exact ⟨γ, N.fin.mem_toFinset.2 ⟨⟨_, b, hull_act l γ a⟩, s.map (γ • ·), by rwa [Pe]⟩⟩
  · have e : bdry z r = pair (cob dl · r) z := finsum_congr fun u => by
      dsimp only; rw [cob_at]; congr 2; ext t; by_cases e : t = r <;> simp [dl, e]
    rw [e]
    by_cases len : r.length = D
    · rw [(key (η := (cob dl · r)) (fun u k => ⟨p, a, hull_le (fun y m => vertex ((face_of k).1 m)) b⟩) fun u k => len ▸ (face_of k).2.symm).2,
        ← o.tr_cob _ ⟨_, cpt_ball cδ a, N.on a b⟩]
      exact congrArg _ (funext fun s => by rw [← cob_at, ← N.isOp.bd]; exact (FiniteDomination.map_ex (Finsupp.lapply r) _ _).symm)
    · exact finsum_eq_zero_of_forall_eq_zero fun u => by_contra fun k => by
        have := (face_of (left_ne_zero_of_smul k)).2; have := (supp (right_ne_zero_of_smul k)).1.2; omega
  obtain ⟨m, e⟩ := key (η := o.θ p) (fun r k => (o.supp p r k).imp fun q e => ⟨singleton_subset_iff.2 a e.1, e.2⟩) (o.len p)
  have := o.tr_cob (fun s => ex (o.θ p) (H s)) ⟨_, cpt_ball cδ a, fun s k => by
    obtain ⟨r, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun r => H s r • o.θ p r) k
    obtain ⟨_, rfl, b⟩ := o.supp p r (right_ne_zero_of_smul k)
    exact N.onH r _ a b s (left_ne_zero_of_smul k)⟩
  rw [e, ← o.tr_θ p, eq_comm, ← sub_eq_zero, ← o.tr_sub _ _ (θ_mem o p).1 m.1 (o.closed p) m.2, ← this]
  refine congrArg _ (funext fun s => ?_)
  have := congrArg (ex (o.θ p)) (N.bd s)
  rw [FiniteDomination.ex_bd, o.closed, map_sub, map_sub, FiniteDomination.extend_delta, map_cob, show ex (0 : List X → ℤ) (H s) = 0 by simp [ex]] at this
  exact sub_eq_zero.1 this.symm

end ArtinAllFields.Ch.PD.Top
