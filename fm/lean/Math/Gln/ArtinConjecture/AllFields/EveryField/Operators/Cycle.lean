import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cocycle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ClassicalVectors
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.GoodBoxes
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

omit [NumberField k] [NeZero a] [NeZero b] in
theorem Tm.map_rad {K : Type} [Field K] [Algebra k K] (w : Matrix (Fin a) (Fin b) K) {U : Submodule k (SquareMatrix₁₃ (a + b) K)} (h : U = ⊥ ∨ U = ⊤ ∨ ∃ E, U = above k E) :
    U.map (LinearMap.mulLeftRight k ((rad w).val, (1 : GL _ K)⁻¹.val)) = U := by
  have key (w : Matrix (Fin a) (Fin b) K) : ∀ x ∈ U, tri 1 w * x ∈ U := by
    obtain rfl | rfl | ⟨E, rfl⟩ := h
    iterate 2 simp
    simp only [Tm.mem_above]
    rintro _ ⟨l, m, w', rfl⟩
    exact ⟨l, m, _, by rw [tri_mul, one_mul]⟩
  exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun x m => by simpa [rad] using key w x m) fun x m =>
    ⟨_, key (-w) x m, by simp [rad, ← mul_assoc, tri_mul, tri_one]⟩

namespace Stage
variable (𝔰 : Stage Q K F)

open Tm

theorem good_one {Y} (h : Kron.IsTest (dom p 𝔰.j K N) Y) {U : Submodule k (SquareMatrix₁₃ N K)} (g : U = ⊥ ∨ GoodOn p 𝔰.j U Y) : Good 𝔰.cut {U} (𝔰.fourier Y) :=
  𝔰.good_fourier h (Set.pairwise_singleton ..) (forall_eq.2 g)

theorem good_fourier_and_apt_flag_eq_smul {L : Type} [Fintype L] (e : Module.Basis L k (SquareMatrix₁₃ N K)) {Y} (h : Kron.IsTest (fine p 𝔰.j e) Y) (c : Witt p) :
    (∀ T ≠ .univ, Good 𝔰.cut {.span k (e '' T)} (c • 𝔰.fourier Y)) ∧ apt (𝔰.flag (c • 𝔰.fourier Y)) e = c • apt (𝔰.J N) e Y := by
  have t : Kron.IsTest (dom p 𝔰.j K N) Y := ⟨h.1, h.2, fun _ m => (h.3 m).1⟩
  have g {T} (n : T ≠ .univ) : Submodule.span k (e '' T) = ⊥ ∨ GoodOn p 𝔰.j (.span k (e '' T)) Y :=
    (eq_or_ne T ∅).imp (by simp +contextual) fun z y m => (h.3 m).2 T z n
  refine ⟨fun T n => (𝔰.good_one t (g n)).map (.mulLeft c), ?_⟩
  have : apt (𝔰.J N) e Y = apt (𝔰.flag (𝔰.fourier Y)) e := (cube_apply ..).trans <| cube_congr fun s _ l =>
    (𝔰.isJ N).eq _ _ t (l.map _ fun _ _ => (span_le_span e).2) (List.forall_mem_map.2 fun T _ => or_left_comm.1 ((eq_or_ne T .univ).imp (by simp +contextual) g))
  rw [this]
  refine .trans (cube_susp (fun _ => .rfl) fun s _ l n => ?_) (map_cube_susp (DistribSMul.toAddMonoidHom (Dual F N) c) ..).symm
  have gd := good_chain (U := Prod.snd) (𝔰.good_one t (.inl rfl)) (l.map (fun T => ((1, .span k (e '' T)) : MatrixSiteVertex k K N)) fun _ _ => (span_le_span e).2)
    (List.forall_mem_map.2 fun T m _ => 𝔰.good_one t (g fun z => n T m (by simp [z])))
  simpa only [sub_smul, one_smul, sub_add_cancel, DistribSMul.toAddMonoidHom_apply] using 𝔰.curveCocycle_lin gd gd (c - 1)

theorem const_opened {L : Type} [Fintype L] (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) {Y} (h : Kron.IsTest (dom p 𝔰.j K (a + b)) Y)
    (g : ∀ U ∈ inner k e, GoodOn p 𝔰.j U Y) :
    ∀ᶠ n in big p, ∀ D', Const 𝔰.s (cycle (𝔰.opened (𝔰.fourier Y)) n e) D' → Const 𝔰.s (cycle (𝔰.J _ · Y) n e) D' := by
  have := nontrivial_idx a b 𝔰
  have := (e.indexEquiv ((𝔰.basis a).prod (𝔰.basis b))).nontrivial
  have J := 𝔰.isJ (a + b)
  filter_upwards [big_move (p := p) h] with n mv D' C t t' H
  rw [← C t t' H]
  choose T ι _ T₁ T₂ inv et _ using fun v => exists_along (H v)
  obtain ⟨τ, eτ, r⟩ := exists_tensor 𝔰 𝔰.s T
  simp only [et, ← eτ]
  change val τ (cycle (𝔰.J _ · Y) n e) = val τ (cycle (𝔰.opened (𝔰.fourier Y)) n e)
  let U (z : Prop) (T : Set L) := if z then opn e T else above k (e '' T)
  let w (T : Prop × Set (Dir K a b ⊕ L)) : MatrixSiteVertex k K (a + b) := ((1, rad (∑ d with .inl d ∈ T.2, n • dirs K a b d)), U T.1 (Sum.inr ⁻¹' T.2))
  have e₀ : cycle (𝔰.J _ · Y) n e = cube (𝔰.J _ · Y) fun T => w (False, T) := by simp only [cycle, w, U, if_false, dirs_eq_single_integralBasis]
  have e₁ : cycle (𝔰.opened (𝔰.fourier Y)) n e = cube (𝔰.J _ · Y) fun T => w (True, T) := by
    simp only [cycle_opened, w, U, if_true]
    refine cube_congr fun s _ l => (J.eq _ _ h (l.map _ fun _ _ l => openPart_mono e (Set.preimage_mono l)) (List.forall_mem_map.2 fun T _ => ?_)).symm
    simp only [opn]; split_ifs with x y
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (g _ ⟨_, x, y, rfl⟩))]
  rw [e₀, e₁, map_cube, map_cube]
  refine cube_htpy w (fun s _ => by rw [← ArtinSoluble.Z.K.map_cob, J.closed _ _ h, map_zero]) ?_
  rintro (i | i) s out
  · have mem : n • dirs K a b i ∈ lt K a b n := AddSubgroup.subset_closure ⟨i, rfl⟩
    have := congrArg (val τ) (J.sym (1, rad (n • dirs K a b i)) (s.map w) Y h)
    rw [mv _ mem, val_act, inv_one, r.pull_rad inv (lt_int 𝔰 mem), List.map_map] at this
    refine .trans (congrArg (fun s => val τ (𝔰.J _ s Y)) (List.map_congr_left fun T m => ?_)) this
    simp only [w, Function.comp_apply, MatrixSiteVertex.act, Prod.mk_mul_mk, mul_one, ← Tm.rad_add]
    refine Prod.ext (congrArg (fun x => ((1 : GeneralLinearOver K (a + b)), rad x)) ?_) ((congrArg (U T.1) (by ext; simp)).trans (map_rad _ ?_).symm)
    · rw [← Finset.sum_insert (f := (n • dirs K a b ·)) (by simpa using out T m)]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · simp only [U, opn]; split_ifs
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩), .inr (.inr ⟨_, rfl⟩)]
  have mono {T T' : Set L} (l : T ⊆ T') := above_le.2 ((span_le_span e).2 l)
  have ge (z T) (m : i ∈ T) : above k (e '' {i}) ≤ U z T := by
    simp only [U, opn, if_neg (Set.Nonempty.ne_empty ⟨i, m⟩)]; split_ifs
    exacts [le_top, mono (by simpa), mono (by simpa)]
  have le (z T) (m : i ∉ T) : U z T ≤ above k (e '' {i}ᶜ) := by
    simp only [U, opn, if_neg ((Set.ne_univ_iff_exists_notMem T).2 ⟨i, m⟩)]; split_ifs
    exacts [bot_le, mono (by simpa), mono (by simpa)]
  refine congrArg (val τ) ((J.supp _ _ h fun y m => ?_).trans (J.supp _ _ h fun y m => ?_).symm)
  · refine ((g _ ⟨{i}, Set.singleton_ne_empty _, Set.singleton_ne_univ _, rfl⟩ y m.1).2
      (MayerVietoris₅.kills_anti ?_ m.2.2.1)).elim
    simp only [le_iInf₂_iff, List.forall_mem_map, w]
    with_reducible exact fun T _ => ge T.1 (Sum.inr ⁻¹' insert (Sum.inr i) T.2) (by simp)
  · have : ⨆ v ∈ s.map w, v.2 ≤ above k (e '' {i}ᶜ) := iSup₂_le (List.forall_mem_map.2 fun T m => le _ _ (out T m))
    exact ((g _ ⟨{i}ᶜ, by simp, by simp, rfl⟩ y m.1).1 (MayerVietoris₅.near_mono this m.2.1)).elim

theorem exists_const_J {L : Type} [Fintype L] (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) {Y} (h : Kron.IsTest (dom p 𝔰.j K (a + b)) Y)
    (g : ∀ U ∈ inner k e, GoodOn p 𝔰.j U Y) : ∀ᶠ n in big p, ∃ D', Const 𝔰.s (cycle (𝔰.J _ · Y) n e) D' := 
  ((𝔰.exists_const e fun U m => 𝔰.good_one h (.inr (g U m))).and (𝔰.const_opened e h g)).mono fun _ h => h.1.imp h.2

theorem const_J : ∃ c : (Witt p)ˣ, ∀ (a b : ℕ) [NeZero a] [NeZero b], ∃ u : ℤˣ,
    ∀ (e₁ : Module.Basis (Fin (dimX K a)) k (SquareMatrix₁₃ a K)) (e₂ : Module.Basis (Fin (dimX K b)) k (SquareMatrix₁₃ b K)) Y, Kron.IsTest (dom p 𝔰.j K (a + b)) Y →
    (∀ U ∈ inner k (e₁.prod e₂), GoodOn p 𝔰.j U Y) → ∀ᶠ n in big p, Const 𝔰.s (cycle (𝔰.J _ · Y) n (e₁.prod e₂)) fun β =>
      (u : ℤ) * c.val ^ (a * b) * integ (apt (𝔰.J a) e₁ · β.1) fun y₁ => integ (apt (𝔰.J b) e₂ · β.2) fun y₂ => (tameTerm p n Y (y₁, y₂) : Witt p) := by
  obtain ⟨c, H⟩ := 𝔰.const_prod
  obtain ⟨c', H'⟩ := 𝔰.ratTerm_fourier
  refine ⟨c * c', fun a b _ _ => (H a b).imp fun u H e₁ e₂ Y t g => ?_⟩
  filter_upwards [H e₁ e₂ _ fun U m => 𝔰.good_one t (.inr (g U m)), H' a b Y t, 𝔰.const_opened _ t g] with n H H' op
  obtain ⟨ι, _, Y₁, Y₂, r, t₁, t₂, e⟩ := exists_boxes n (Witt p) e₁ e₂ t g
  have f₁ (i) := 𝔰.good_fourier_and_apt_flag_eq_smul e₁ (t₁ i) (c' ^ (a * b))
  have f₂ (i) := 𝔰.good_fourier_and_apt_flag_eq_smul e₂ (t₂ i) (r i)
  have df (N) [NeZero N] (l) : Kron.IsDist (dom p 𝔰.j K N) (𝔰.fourier · l) := fun _ _ a b c => congrFun (𝔰.isDist_fourier N _ _ a b c) l
  have dJ (N) [NeZero N] (e : Fin (dimX K N) → SquareMatrix₁₃ N K) (α) : Kron.IsDist (dom p 𝔰.j K N) (apt (𝔰.J N) e · α) := fun _ _ a b c => by
    simp only [apt, cube_apply, (𝔰.isJ N).dist _ _ _ a b c]; exact Kron.kuhn_add _ _ _
  refine op _ ((congrArg (Const 𝔰.s _) (funext fun β => ?_)).mp (H ι _ _ (fun i => (f₁ i).1) (fun i => (f₂ i).1) fun l => ?_))
  · rw [e _ _ (dJ a e₁ _) (dJ b e₂ _)]
    simp only [(f₁ _).2, (f₂ _).2, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Units.val_mul]
    exact Fintype.sum_congr _ _ fun i => by ring
  · rw [H', e _ _ (df a _) (df b _), Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun i => by simp only [Pi.smul_apply, smul_eq_mul]; ring

end ArtinAllFields.EF.Op.Stage
