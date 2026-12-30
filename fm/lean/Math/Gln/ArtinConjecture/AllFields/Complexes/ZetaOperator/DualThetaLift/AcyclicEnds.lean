import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ShearGroups
import Gln.ArtinConjecture.AllFields.Chains.CorestrictionGluing
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift.AcyclicEnds
open Matrix Ch Ch.Corestriction₄ ArtinAllFields.Cx Lc Topology Function
attribute [-simp] Subgroup.coe_subtype
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {b : Bool}

def half (b : Bool) : Submodule K (Kron.Rat K (Fin n)) := LinearMap.ker (bif b then LinearMap.snd K _ _ else LinearMap.fst K _ _)

variable {t τ : Kron.Rat K (Fin n)}

theorem onRat_mem (m) (h : t ∈ half b) : AmalgamFibre.onRat m t ∈ half b := by
  show Kron.actRat _ t ∈ _
  cases b <;> simp_all [half, Kron.actRat]

theorem allowed_iff {r : List (ShearedFramedSubspace n K)} : Allowed r ↔ ∀ b, ¬ AtEnd (!b) r → ∀ x ∈ r, ∀ y ∈ r, -x.2 + y.2 ∈ half b ∧ -x.1.τ + y.1.τ ∈ half b := by
  by_cases AtEnd true r <;> by_cases AtEnd false r <;> simp [Allowed, half, neg_add_eq_zero, forall_and, -Prod.forall, *]
  exact and_and_and_comm

theorem shift_half (h : t ∈ half b) (k : τ ∈ half b) (y) : idem (if b then X.Pᶜ else X.P) • shift X t τ y = 0 := by
  have {t : Kron.Rat K (Fin n)} (h : t ∈ half b) : idem (if b then X.Pᶜ else X.P) • Kron.pt X.P t = 0 := by
    funext i; cases b <;> simp [half] at h <;> simp [Kron.pt, h, ← mul_assoc, idem_mul]
  rw [shift, smul_add, ← smul_vecMul, this h, this k]; simp

theorem shift_plus (t τ t' τ' : Kron.Rat K (Fin n)) (y) : shift X (t + t') (τ + τ') y = shift X t τ y + shift X t' τ' y := by
  have (t t' : Kron.Rat K (Fin n)) : Kron.pt X.P (t + t') = Kron.pt X.P t + Kron.pt X.P t' := by funext i; simp [Kron.pt]; ring
  simp only [shift, this, add_vecMul]; abel

theorem pt_nil : Kron.pt X.P (0 : Kron.Rat K (Fin n)) = 0 := by funext i; simp [Kron.pt]

variable (n R X)

def tr (t τ : Kron.Rat K (Fin n)) : (big n R X).ker := ⟨⟨1, 1, t, τ⟩, rfl⟩

def shearEndSubgroup (b : Bool) : Subgroup (big n R X).ker where
  carrier := {g | g.1.t ∈ half b ∧ g.1.τ ∈ half b}
  one_mem' := ⟨zero_mem _, zero_mem _⟩
  mul_mem' h k := ⟨add_mem h.1 (onRat_mem _ k.1), add_mem h.2 (onRat_mem _ k.2)⟩
  inv_mem' h := ⟨neg_mem (onRat_mem _ h.1), neg_mem (onRat_mem _ h.2)⟩

def smallG : Subgroup (big n R X).ker where
  carrier := {g | g.1.t = 0}
  one_mem' := rfl
  mul_mem' := by simp +contextual
  inv_mem' := by simp +contextual

def toLevi : (big n R X).ker →* GeneralLinearOver K n × GeneralLinearOver K n × GeneralLinearOver K 1 := ⟨⟨fun g => (g.1.γ, g.1.m), rfl⟩, fun _ _ => rfl⟩

variable {n R X}

def shearEndVertices (b : Bool) : Set (FlagBorelPoint n K (ShearedFramedSubspace n K)) := {x | x.2.1.E = (if b then ⊥ else ⊤) ∧ x.2.2 ∈ half b ∧ x.2.1.τ ∈ half b}
def smallV : Set (FlagBorelPoint n K (ShearedFramedSubspace n K)) := {x | x.2.2 = 0}

theorem tr_mul (t' τ') : tr n R X t τ * tr n R X t' τ' = tr n R X (t + t') (τ + τ') := Subtype.ext (by ext1 <;> simp [tr, Prod.mk_one_one])

theorem eq_tr {g} (h : g ∈ (toLevi n R X).ker) : g = tr n R X g.1.t g.1.τ :=
  Subtype.ext (Grp.ext (congrArg Prod.fst (MonoidHom.mem_ker.1 h)) (congrArg Prod.snd (MonoidHom.mem_ker.1 h)) rfl rfl)

theorem act_eq (g x) : ((big n R X).cov X S).act g x = ((g.1.γ • x.1.1, g.1.m.1 • x.1.2), x.2.1.move g.1, g.1.t + AmalgamFibre.onRat g.1.m x.2.2) := rfl

theorem act_tr (x) : ((big n R X).cov X S).act (tr n R X t τ) x = (x.1, ⟨x.2.1.u, x.2.1.E, τ + x.2.1.τ⟩, t + x.2.2) :=
  Prod.ext (congrArg Prod.fst (((big_system_ok (R := R) (X := X)).valid_cov (S := S)).act_one x) :) (by rw [act_eq]; simp [tr, FramedSubspacePoint.move, Prod.mk_one_one])

theorem act_end (g x) : (((big n R X).cov X S).act g x).2.1.E = (if b then ⊥ else ⊤) ↔ x.2.1.E = if b then ⊥ else ⊤ := by
  show x.2.1.E.map (GeneralLinearGroup.toLin g.1.lin).toLinearEquiv.toLinearMap = _ ↔ _
  cases b; exacts [Submodule.map_eq_top_iff, Submodule.map_eq_bot_iff]

theorem stalk {s : List (FlagBorelPoint n K (ShearedFramedSubspace n K))} [NeZero n] (ne : s ≠ []) (h : ∀ i ∈ s, i ∈ shearEndVertices b) :
    ((big n R X).cov X S).sub s = (if (fib K n n).ok (s.map (·.1.1)) then schwartzOn R ((big n R X).dom p S) else ⊥) ∧
    ((big n R X).cov X S).null s = vanish R R {z | ¬ (fib K n n).bd (s.map (·.1.1)) ∧ idem (if b then X.Pᶜ else X.P) • z.2.2 = 0} := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil s ne
  have e (c) : AtEnd c (s.map Prod.snd) ↔ c = b := by
    rw [AtEnd, List.forall_mem_map]
    refine ⟨fun k => ?_, fun e j m => e ▸ (h j m).1⟩
    have := (k i hi).symm.trans (h i hi).1
    revert this; cases b <;> cases c <;> simp
  have al : Allowed (s.map Prod.snd) := allowed_iff.2 fun c k => by
    obtain rfl : c = b := by simpa [e] using k
    simp only [List.forall_mem_map]
    exact fun x m y n => ⟨add_mem (neg_mem (h x m).2.1) (h y n).2.1, add_mem (neg_mem (h x m).2.2) (h y n).2.2⟩
  refine ⟨if_congr (and_iff_left (.inr al)) rfl rfl, congrArg (vanish R R) (Set.ext fun z => and_congr_right' ?_)⟩
  simp only [big_cell, Set.mem_setOf_eq, e, forall_eq, List.mem_map, exists_exists_and_eq_and, smul_sub, sub_eq_zero]
  exact ⟨fun ⟨x, m, e⟩ => e.trans (shift_half (h x m).2.1 (h x m).2.2 _), fun e => ⟨i, hi, e.trans (shift_half (h i hi).2.1 (h i hi).2.2 _).symm⟩⟩

theorem quasiIso_cor_fibre [NeZero n] (nil : IsNilpotent (p : R)) (Δ : Type) [Group Δ] (ι : Δ →* (big n R X).ker) (inj : Injective ι)
    (ra : ι.range = (toLevi n R X).ker ⊓ shearEndSubgroup n R X b) (s) (ne : s ≠ []) (h : ∀ i ∈ s, i ∈ shearEndVertices b) (v : (fibre ((big n R X).cov X S) ι s).Valid) :
    IsQuasiIsomorphism (cor (fibre ((big n R X).cov X S) ι s) ((smallG n R X).comap ι)) := by
  obtain ⟨s1, s2⟩ := stalk (R := R) (X := X) (S := S) ne h
  by_cases bd : (fib K n n).bd (s.map (·.1.1))
  · exact isQuasiIsomorphism_of_le fun _ _ _ => s2.ge fun _ m => (m.1 bd).elim
  split_ifs at s1; swap
  · exact isQuasiIsomorphism_of_le fun _ => s1.le.trans bot_le
  have (γ : Δ) : ∃ x : half (K := K) (n := n) b × half (K := K) (n := n) b, ι γ = tr n R X x.1 x.2 :=
    have m := Subgroup.mem_inf.1 (ra.le ⟨γ, rfl⟩); ⟨(⟨_, m.2.1⟩, ⟨_, m.2.2⟩), eq_tr m.1⟩
  choose c hc using this
  have uq {γ} {x : half b × half b} (e : ι γ = tr n R X x.1.1 x.2.1) : c γ = x := by
    rw [hc] at e; exact Prod.ext (Subtype.ext (congrArg (·.1.t) e)) (Subtype.ext (congrArg (·.1.τ) e))
  have ci : Injective c := fun _ _ e => inj (by rw [hc, hc, e])
  have cs : Surjective c := fun x => (ra.ge (x := tr n R X x.1 x.2) ⟨rfl, x.1.2, x.2.2⟩).imp fun _ => uq
  have cm (γ δ) : c (γ * δ) = c γ + c δ := uq (by rw [map_mul, hc, hc, tr_mul]; rfl)
  have cp (γ) : c (γ ^ p) = (p : K) • c γ :=
    ((AddMonoidHom.mk' (fun x : Additive Δ => c x.toMul) cm).map_nsmul _ _).trans (Nat.cast_smul_eq_nsmul K p (c γ)).symm
  have cH (γ) : γ ∈ (smallG n R X).comap ι ↔ (c γ).1 = 0 := by rw [Subgroup.mem_comap, hc]; exact Submodule.coe_eq_zero (x := (c γ).1)
  generalize (smallG n R X).comap ι = H at cH
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have dv : Bijective fun γ : Δ => γ ^ p := ⟨fun _ _ e => ci (by simpa only [cp, inv_smul_smul₀ p0] using congrArg ((p : K)⁻¹ • c ·) e),
    fun γ => (cs ((p : K)⁻¹ • c γ)).imp fun _ e => ci (by rw [cp, e, smul_inv_smul₀ p0])⟩
  have : IsMulCommutative Δ := ⟨⟨fun _ _ => ci (by rw [cm, cm, add_comm])⟩⟩
  have : Nonempty (FlagBorelPoint n K (ShearedFramedSubspace n K)) := ⟨s.head ne⟩
  have sh (γ) := shift_half (X := X) (c γ).1.2 (c γ).2.2
  have ex (w : Fin n → K) : ∃ t ∈ half b, Kron.pt X.P t = idem (if b then X.Pᶜ else X.P)ᶜ • (algebraMap K (Af K) ∘ w) := by
    cases b; exacts [⟨(0, w), rfl, funext fun _ => by simp [Kron.pt]⟩, ⟨(w, 0), rfl, funext fun _ => by simp [Kron.pt]⟩]
  generalize (if b then X.Pᶜ else X.P) = T at sh ex s2
  have mq {x : Fin n → Af K} : x ∈ supportedOnPlaces (Fin n) Tᶜ ↔ idem T • x = 0 := by rw [Blk.mem_supportedOnPlaces, idem_compl, sub_smul, one_smul, sub_eq_self]
  obtain ⟨e, ad, -⟩ := exists_adic (p := p) (fun _ : Fin n => Tᶜ) (supportedOnPlaces (Fin n) Tᶜ) (fun x => Blk.mem_supportedOnPlaces.trans funext_iff) rfl
  have cl : IsClosed (supportedOnPlaces (Fin n) Tᶜ : Set (Fin n → Af K)) := by
    rw [show (supportedOnPlaces (Fin n) Tᶜ : Set (Fin n → Af K)) = {x | idem T • x = 0} from Set.ext fun _ => mq]
    exact isClosed_eq (continuous_const_smul _) continuous_const
  obtain ⟨σ, hσ⟩ : ∃ σ : Δ → AdelicLatticeSpace p n S × Mat K n n → supportedOnPlaces (Fin n) Tᶜ, ∀ γ y, (σ γ y).1 = shift X (c γ).1 (c γ).2 y.2 :=
    ⟨fun γ y => ⟨_, mq.2 (sh γ y.2)⟩, fun _ _ => rfl⟩
  have σm (y γ δ) : σ (γ * δ) y = σ γ y + σ δ y := Subtype.ext (by simp [hσ, cm, shift_plus])
  have de (y) : DenseRange fun γ : H => σ γ y := Blk.denseRange_toPl_algebraMap.mono <| Set.range_subset_iff.2 fun w => by
    obtain ⟨t, m, e⟩ := ex w
    obtain ⟨γ, k⟩ := cs (0, ⟨t, m⟩)
    exact ⟨⟨γ, by rw [cH, k]⟩, Subtype.ext (by simp [hσ, k, shift, pt_nil, e, Blk.val_toPl_eq_idem_smul])⟩
  refine Shear.qis_cor_schwartz_of_isDense (O := {y : AdelicLatticeSpace p n S × Mat K n n | y.2 ∈ invOn n S}) ad nil (supportedOnPlaces (Fin n) Tᶜ).subtype.toAddMonoidHom cl.isClosedEmbedding_subtypeVal
    (.prodAssoc _ _ _) v σ H (fun γ f y a => ?_) (fun _ => SetLike.ext_iff.1 s1) (fun _ f => (SetLike.ext_iff.1 s2 f).trans ?_) (fun γ => ?_)
    (fun y => ⟨dv, σm y, .of_comp (g := Subtype.val) (de y)⟩)
    fun y => ⟨⟨fun _ _ e => Subtype.ext (dv.1 (congrArg Subtype.val e)), fun γ => ?_⟩, fun _ _ => σm y _ _, de y⟩
  · have i : σ γ⁻¹ y = -σ γ y := (AddMonoidHom.mk' (fun x : Additive Δ => σ x.toMul y) (σm y)).map_neg (.ofMul γ)
    show (big n R X).wt (ι γ).1 * f ((big n R X).mvPt X S ((ι γ)⁻¹).1 (y.1, y.2, a)) = f (y.1, y.2, a - (σ γ y).1)
    rw [← map_inv, hc, hc, sub_eq_neg_add, ← Submodule.coe_neg, ← i, hσ]
    simp [tr, Dat.mvPt, Prod.mk_one_one, Side.mvMat, Kron.act, ← add_smul, idem_add_compl]
  · exact ⟨fun m y x => m (y.1, y.2, x.1) ⟨bd, mq.1 x.2⟩, fun m z k => m (z.1, z.2.1) ⟨z.2.2, mq.2 k.2⟩⟩
  · refine continuous_induced_rng.2 ?_
    simp only [comp_def, hσ]
    exact (continuous_const.matrix_vecMul continuous_snd).add continuous_const
  · obtain ⟨δ, e : δ ^ p = _⟩ := dv.2 γ
    have := γ.2
    rw [← e, cH, cp] at this
    exact ⟨⟨δ, by simpa [cH, p0] using this⟩, Subtype.ext e⟩

theorem isRetr : Corestriction₄.IsRetr ((big n R X).cov X S) (smallG n R X) smallV fun x => (x.1, x.2.1, 0) :=
  ⟨fun g x (h : _ = _) => by rw [act_eq]; simp [smallV, smallG, h], fun _ => rfl, fun g (h : _ = _) x => by rw [act_eq, act_eq]; simp [h]⟩

theorem rel_end [NeZero n] (nil : IsNilpotent (p : R)) (b) :
    ∀ x ∈ ((big n R X).cov X S).chainsOnVertices (shearEndVertices b), d x ∈ Sys.chainsOnVertices _ (shearEndVertices b ∩ smallV) → ∃ z, x + d z ∈ Sys.chainsOnVertices _ smallV := by
  have v : ((big n R X).cov X S).Valid := big_system_ok.valid_cov
  refine isRetr.rel_block (G := shearEndSubgroup n R X b) (N := (toLevi n R X).ker) v (fun g x h => (and_iff_right ((act_end g x).2 h.1)).trans
    (and_congr (add_mem_cancel_right (onRat_mem _ h.2.1)) (add_mem_cancel_right (onRat_mem _ h.2.2)))) inferInstance
    (fun g h => ⟨tr n R X (-g.1.t) 0, ⟨neg_mem h.1, zero_mem _⟩, rfl, by simp [smallG, tr]⟩)
    (fun x h => ⟨tr n R X x.2.2 0, ⟨h.2.1, zero_mem _⟩, rfl, by rw [act_tr]; simp⟩) (fun s t ne hs ht o => ?_) (quasiIso_cor_fibre nil)
  choose! ν a m using o
  obtain ⟨u, l, nu, e⟩ : ∃ u ⊆ s, u ≠ [] ∧ u.map (·.1.1) = t.map (·.1.1) :=
    ⟨t.map fun i => ((big n R X).cov X S).act (ν i) i, List.forall_mem_map.2 m, by simpa, by
      rw [List.map_map]; exact List.map_congr_left fun i h => by rw [Function.comp_apply, eq_tr (a i h), act_tr]⟩
  obtain ⟨u1, u2⟩ := stalk (R := R) (X := X) (S := S) nu fun i h => hs i (l h)
  rw [(stalk ne ht).1, (stalk ne ht).2, ← e, ← u1, ← u2]
  exact ⟨v.sub_anti nu l, v.null_anti nu l⟩

theorem rel [NeZero n] (nil : IsNilpotent (p : R)) {x} : d x ∈ ((big n R X).cov X S).chainsOnVertices smallV → ∃ z, x + d z ∈ Sys.chainsOnVertices _ smallV := by
  have al {s} (h : ¬ ((big n R X).cov X S).sub s ≤ ((big n R X).cov X S).null s) : Allowed (s.map Prod.snd) := by
    by_contra k
    by_cases bd : (fib K n n).bd (s.map (·.1.1))
    exacts [h fun _ _ _ m => (m.1 bd).elim, h ((if_neg fun h : _ ∧ (_ ∨ _) => h.2.elim bd k).le.trans bot_le)]
  simp only [allowed_iff, AtEnd, List.forall_mem_map] at al
  have uq {b c : Bool} {E : CoordSubspace K n} : (E = if b then ⊥ else ⊤) → (E = if c then ⊥ else ⊤) → b = c := by rintro rfl; cases b <;> cases c <;> simp
  have en {s : List (FlagBorelPoint n K (ShearedFramedSubspace n K))} {b : Bool} (h : ¬ ((big n R X).cov X S).sub s ≤ ((big n R X).cov X S).null s) {i : FlagBorelPoint n K (ShearedFramedSubspace n K)} (m : i ∈ s) (k : ∀ j ∈ (s : List (FlagBorelPoint n K (ShearedFramedSubspace n K))), j.2.1.E = if b then ⊥ else ⊤) (j) (hj : j ∈ s) :
      ((big n R X).cov X S).act (tr n R X (-i.2.2) (-i.2.1.τ)) j ∈ shearEndVertices b :=
    Set.mem_of_eq_of_mem (act_tr j) ⟨k j hj, al (s := s) h b (fun l => Bool.not_ne_self b (uq (l i m) (k i m))) i m j hj⟩
  refine rel_of_cover (V := shearEndVertices) big_system_ok.valid_cov (fun b c γ i h k => uq h.1 ((act_end γ i).1 k.1)) (fun s h => ?_) (fun b s h z ⟨γ, k⟩ => ?_) (rel_end nil)
  all_goals
    obtain rfl | ne := eq_or_ne s []
    · simp only [List.not_mem_nil, false_imp_iff, implies_true, exists_const, or_self]
    obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil s ne
  · by_cases k : ∃ b : Bool, ∀ j ∈ s, j.2.1.E = if b then ⊥ else ⊤
    · exact .inr (k.imp fun b k => ⟨_, en h m k⟩)
    · refine .inl ⟨tr n R X (-i.2.2) 0, fun j hj => ?_⟩
      have this (b) := (al h b (fun l => k ⟨_, l⟩) i m j hj).1
      rw [act_tr]; exact Prod.ext (this false) (this true)
  · refine ⟨_, fun j hj => ⟨en h m (fun j hj => (act_end γ j).1 (k j hj).1) j hj, ?_⟩⟩
    rw [act_tr]; exact neg_add_eq_zero.2 (Eq.trans (z i m) (Eq.symm (z j hj)))

variable (R X S) in
theorem stalk_up (s) : ((big n R X).cov X S).sub (List.map up s) = ((small n R X).cov X S).sub s ∧
    ((big n R X).cov X S).null (s.map up) = ((small n R X).cov X S).null s := by
  have a : (s.map up).map (·.1.1) = s.map (·.1.1) := List.map_map
  have b : (s.map up).map Prod.snd = (s.map Prod.snd).map (·, 0) := by rw [List.map_map, List.map_map]; rfl
  dsimp only [Sys.res, Dat.cov, Dat.sys]; rw [a, b]; exact ⟨rfl, rfl⟩

theorem isMap_up : ((small n R X).cov X S).IsMap ((big n R X).cov X S) (fun g => ⟨Grp.ofSmall g.1, g.2⟩) up id :=
  ⟨fun g x => Prod.ext rfl (Prod.ext rfl (by rw [act_eq]; simp)), fun _ _ => linOn_id, fun g _ _ f _ => funext fun z =>
    congrArg (fun k => (big n R X).wt (Grp.ofSmall g.1) * f ((big n R X).mvPt X S k z)) (map_inv Grp.ofSmall g.1),
    fun s _ _ m => (stalk_up R X S s).1.ge m, fun s _ _ _ m => (stalk_up R X S s).2.ge m⟩

theorem incl_injective : Injective (incl n R X S) := by
  refine Corestriction₄.map_injective isMap_up isValidActionData_small.valid_cov big_system_ok.valid_cov (fun s t γ _ _ e => ?_) fun s _ _ m => (stalk_up R X S s).2.le m
  rcases s with _ | ⟨i, s⟩
  · exact ⟨1, by simpa using e⟩
  obtain ⟨j, -, k⟩ := List.mem_map.1 (e ▸ List.mem_cons_self : ((big n R X).cov X S).act γ (up i) ∈ t.map up)
  have z : γ.1.t = 0 := ((isRetr (S := S)).block γ (up i) rfl).1 (by rw [← k]; rfl)
  obtain ⟨δ, rfl⟩ : ∃ g : (small n R X).ker, ⟨Grp.ofSmall g.1, g.2⟩ = γ :=
    ⟨⟨(⟨γ.1.τ, γ.1.γ, γ.1.m.2⟩, γ.1.m.1), γ.2⟩, Subtype.ext (Grp.ext rfl rfl z.symm rfl)⟩
  refine ⟨δ, (LeftInverse.injective (f := up) (g := fun x : FlagBorelPoint n K (ShearedFramedSubspace n K) => (x.1, x.2.1)) fun _ => rfl).list_map ?_⟩
  rw [← e, List.map_map, List.map_map]; exact List.map_congr_left fun x _ => isMap_up.act δ x

theorem qis [NeZero n] (nil : IsNilpotent (p : R)) : IsQuasiIsomorphism (incl n R X S) := by
  have c : ∀ x, d (incl n R X S x) = incl n R X S (d x) := (isMap_up.isHom isValidActionData_small.valid_cov big_system_ok.valid_cov).comm
  have r : ((big n R X).cov X S).chainsOnVertices smallV ≤ LinearMap.range (incl n R X S) := Corestriction₄.chainsOnVertices_le fun s h a m _ => by
    obtain ⟨s, rfl⟩ : ∃ t, List.map up t = s := ⟨s.map fun x => (x.1, x.2.1), List.map_map.trans <|
      (List.map_congr_left fun x m => by exact Prod.ext rfl (Prod.ext rfl (Eq.symm (h x m)))).trans (List.map_id s)⟩
    exact ⟨_, isMap_up.map_of ((stalk_up R X S s).1.le m)⟩
  have r' (x) : incl n R X S x ∈ Sys.chainsOnVertices _ smallV := by
    induction x using Sys.Ch.ind with
    | of s a m => rw [incl, isMap_up.map_of m]; exact of_chainsOnVertices (List.forall_mem_map.2 fun _ _ => by rfl) _
    | add _ _ a b => rw [map_add]; exact add_mem a b
  have k (x y) (e : d y = incl n R X S x) : ∃ u z, d u = x ∧ incl n R X S u = y + d z := by
    obtain ⟨z, m⟩ := rel (x := y) nil (e ▸ r' x)
    obtain ⟨u, h⟩ := r m
    exact ⟨u, z, incl_injective (by rw [← c, h, map_add, big_system_ok.valid_cov.isDifferentialGraded₂.dd, add_zero, e]), h⟩
  exact ⟨fun x y _ e => (k x y e).imp fun _ ⟨_, h⟩ => h.1, fun y e => k 0 y (by rwa [map_zero])⟩

end ArtinAllFields.Zeta.DualThetaLift.AcyclicEnds
