import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace ArtinAllFieldsProofs.FrameExchangeSubstitution
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Topology
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R R' K : Type} [CommRing R] [CommRing R'] [CommRing K]

theorem val_map (f : R →+* R') (a : ElementCoordinate n) (g : El n R) : a.val (g.map f) = f (a.val g) := by
  cases a with
  | y i k => by_cases h : i = k <;> simp [ElementCoordinate.val, Matrix.one_apply, h]
  | e j => simp [ElementCoordinate.val]

theorem val_of (f : ElementCoordinate n → R) (a : ElementCoordinate n) : a.val (ElementCoordinate.of f) = f a := by
  cases a <;> simp [ElementCoordinate.val, ElementCoordinate.of]

theorem elementCoord_of_val (g : El n R) : ElementCoordinate.of (fun a => a.val g) = g :=
  El.ext (by ext i k; simp [ElementCoordinate.val, ElementCoordinate.of]) rfl

theorem map_ECo_of_eq_of_comp (f : R →+* R') (a : ElementCoordinate n → R) : (ElementCoordinate.of a).map f = ElementCoordinate.of (f ∘ a) :=
  El.ext (by ext i k; by_cases h : i = k <;> simp [ElementCoordinate.of, Matrix.one_apply, h]) rfl

theorem par_co_map (f : R →+* R') (P : Par F n R) (a : PCo F n) : (P.map f).co a = f (P.co a) := by
  cases a <;> simp [Par.co]

theorem sol_co_map (f : R →+* R') (P : Sol F n R) (a : SCo F n) : (P.map f).co a = f (P.co a) := by
  cases a with
  | loc a => cases a with
    | par a => exact par_co_map f P.toPar a
    | t j => rfl
    | c v g a => exact val_map f a _
  | x g a => exact val_map f a _
  | η v i => rfl
  | j v a => exact val_map f a _

theorem sol_co_of (f : SCo F n → R) (a : SCo F n) : (Sol.of f).co a = f a := by
  cases a with
  | loc a => cases a with
    | par a => cases a <;> simp [Sol.of, Sol.co, Loc.of, Loc.co, Par.of, Par.co]
    | t j => rfl
    | c v g a => exact val_of _ a
  | x g a => exact val_of _ a
  | η v i => rfl
  | j v a => exact val_of _ a

theorem sol_map_of (f : R →+* R') (a : SCo F n → R) : (Sol.of a).map f = Sol.of (f ∘ a) := by
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · funext v g i; simp [Sol.of, Loc.of, Par.of]
  · rfl
  · funext v g; exact map_ECo_of_eq_of_comp f _
  · funext g; exact map_ECo_of_eq_of_comp f _
  · rfl
  · funext v; exact map_ECo_of_eq_of_comp f _

theorem sol_map_map (P : Sol F n R) (f : R → R') (g : R' → K) : (P.map f).map g = P.map (g ∘ f) := rfl

theorem dat_map_map (P : Dat F n R) (f : R → R') (g : R' → K) : (P.map f).map g = P.map (g ∘ f) := rfl

variable (t : Fin n → R) {up : Bool} {k : Mat n R}

theorem isUni_one : IsUni up (1 : Mat n R) := by
  refine ⟨fun i j h => Matrix.one_apply_ne ?_, fun i => Matrix.one_apply_eq i⟩
  rintro rfl
  cases up <;> simp [Out] at h

theorem groupElement_map_mk (f : R →+* R') (y : Mat n R) : (⟨y, 0⟩ : El n R).map f = ⟨y.map f, 0⟩ :=
  El.ext rfl (funext fun _ => by simp)

theorem unipotentInv_one : uinv t (1 : Mat n R) = 1 := by
  have h := ((isUni_one (up := true) (n := n) (R := R)).uinv t).2.1
  simpa using congrArg El.y h

theorem unipotentInv_unipotentInv (hk : IsUni up k) : uinv t (uinv t k) = k := by
  have h1 := (hk.uinv t).2.1
  have h2 := ((hk.uinv t).1.uinv t).2.1
  have h3 : groupLaw₂ t (groupLaw₂ t ⟨uinv t (uinv t k), 0⟩ ⟨uinv t k, 0⟩) ⟨k, 0⟩ = (⟨k, 0⟩ : El n R) := by
    rw [h2, one_groupMul]
  rw [groupMul_assoc, h1, groupMul_one] at h3
  exact congrArg El.y h3

theorem uconj_uinv_uconj_cancel (hk : IsUni up k) (g : El n R) : unipotentConj t (uinv t k) (unipotentConj t k g) = g := by
  rw [unipotentConj, unipotentInv_unipotentInv t hk, unipotentConj]
  simp only [← groupMul_assoc, (hk.uinv t).2.2, one_groupMul]
  simp only [groupMul_assoc, (hk.uinv t).2.2, groupMul_one]

theorem uconj_uconj_uinv_cancel (hk : IsUni up k) (g : El n R) : unipotentConj t k (unipotentConj t (uinv t k) g) = g := by
  rw [unipotentConj, unipotentConj, unipotentInv_unipotentInv t hk]
  simp only [← groupMul_assoc, (hk.uinv t).2.1, one_groupMul]
  simp only [groupMul_assoc, (hk.uinv t).2.1, groupMul_one]

theorem det_uconj (hk : IsUni up k) (g : El n R) : (toMat t (unipotentConj t k g).y).det = (toMat t g.y).det := by
  have h := congrArg (fun z : El n R => (toMat t z.y).det) (hk.uinv t).2.1
  simp only [groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul, El.one_y, toMat_one, Matrix.det_one] at h
  simp only [unipotentConj, groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul]
  linear_combination (toMat t g.y).det * h

theorem isCont_iff {T : Type} [TopologicalSpace T] (h : T → R) :
    IsCont R h ↔ ∀ (m : ℕ) (x : T), ∀ᶠ x' in 𝓝 x, h x' - h x ∈ Ring.jacobson R ^ m := by
  constructor
  · rintro ⟨N, -, -, c⟩ m x
    filter_upwards [c m x] with x' hx
    exact (Submodule.smul_le.2 fun r hr s _ => by simpa using Ideal.mul_mem_right s _ hr :
      Ring.jacobson R ^ m • N ≤ (Ring.jacobson R ^ m : Ideal R)) hx
  · intro c
    refine ⟨⊤, ⟨{1}, by simp⟩, fun _ => Submodule.mem_top, fun m x => ?_⟩
    filter_upwards [c m x] with x' hx
    simpa [Ideal.mul_top] using hx

theorem finite_ECo₂ : Finite (ElementCoordinate n) := by
  refine Finite.of_surjective
    (fun a : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin n => Sum.elim (fun q => ElementCoordinate.y q.1 q.2) ElementCoordinate.e a) ?_
  intro a
  cases a with
  | y i k => exact ⟨.inl (i, k), rfl⟩
  | e j => exact ⟨.inr j, rfl⟩

theorem cont_uconj {T : Type} [TopologicalSpace T] (k : Mat n R) (c : T → El n R)
    (hc : ∀ a : ElementCoordinate n, IsCont R fun g => a.val (c g)) (a : ElementCoordinate n) :
    IsCont R fun g => a.val (unipotentConj t k (c g)) := by
  haveI := finite_ECo₂ (n := n)
  rw [isCont_iff]
  intro m x
  have H : ∀ᶠ x' in 𝓝 x, ∀ b : ElementCoordinate n, b.val (c x') - b.val (c x) ∈ Ring.jacobson R ^ m :=
    Filter.eventually_all.2 fun b => (isCont_iff _).1 (hc b) m x
  filter_upwards [H] with x' hx
  let π := Ideal.Quotient.mk (Ring.jacobson R ^ m)
  have e : (c x').map π = (c x).map π := by
    refine El.ext ?_ ?_
    · ext i j
      exact Ideal.Quotient.eq.2 (by simpa [ElementCoordinate.val] using hx (.y i j))
    · funext j
      exact Ideal.Quotient.eq.2 (hx (.e j))
  refine Ideal.Quotient.eq.1 ?_
  change π _ = π _
  rw [← val_map π, ← val_map π, map_uconj, map_uconj, e]

def reframe (σ : WildPrime F → Fin (n + 1) → Fin (n + 1)) (k : WildPrime F → Mat n R) (P : Sol F n R) : Sol F n R :=
  ⟨⟨⟨P.w, fun v g i => P.δ v g (σ v i)⟩, P.t, fun v g => unipotentConj P.t (k v) (P.c v g)⟩, P.x, P.η,
    fun v => groupLaw₂ P.t (P.j v) ⟨k v, 0⟩⟩

theorem map_reframe (f : R →+* R') (σ : WildPrime F → Fin (n + 1) → Fin (n + 1)) (k : WildPrime F → Mat n R) (P : Sol F n R) :
    (reframe σ k P).map f = reframe σ (fun v => (k v).map f) (P.map f) := by
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · funext v g; exact map_uconj P.t f (k v) (P.c v g)
  · rfl
  · rfl
  · funext v
    have := map_groupMul P.t f (P.j v) ⟨k v, 0⟩
    rw [groupElement_map_mk] at this
    exact this

theorem reframe_inv (σ τ : WildPrime F → Fin (n + 1) → Fin (n + 1)) (hσ : ∀ v i, σ v (τ v i) = i) (u : WildPrime F → Bool)
    (k : WildPrime F → Mat n R) (P : Sol F n R) (hk : ∀ v, IsUni (u v) (k v)) :
    reframe τ (fun v => uinv P.t (k v)) (reframe σ k P) = P := by
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · funext v g i; exact congrArg (P.δ v g) (hσ v i)
  · rfl
  · funext v g; exact uconj_uinv_uconj_cancel P.t (hk v) _
  · rfl
  · rfl
  · funext v
    show groupLaw₂ P.t (groupLaw₂ P.t (P.j v) ⟨k v, 0⟩) ⟨uinv P.t (k v), 0⟩ = P.j v
    rw [groupMul_assoc, ((hk v).uinv P.t).2.2, groupMul_one]

theorem reframe_inv' (σ τ : WildPrime F → Fin (n + 1) → Fin (n + 1)) (hσ : ∀ v i, τ v (σ v i) = i) (u : WildPrime F → Bool)
    (k : WildPrime F → Mat n R) (P : Sol F n R) (hk : ∀ v, IsUni (u v) (k v)) :
    reframe σ k (reframe τ (fun v => uinv P.t (k v)) P) = P := by
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · funext v g i; exact congrArg (P.δ v g) (hσ v i)
  · rfl
  · funext v g; exact uconj_uconj_uinv_cancel P.t (hk v) _
  · rfl
  · rfl
  · funext v
    show groupLaw₂ P.t (groupLaw₂ P.t (P.j v) ⟨uinv P.t (k v), 0⟩) ⟨k v, 0⟩ = P.j v
    rw [groupMul_assoc, ((hk v).uinv P.t).2.1, groupMul_one]

theorem isSol_reframe {S : F.Lev} {P : Sol F n R} (h : IsSol S P) (σ : WildPrime F → Fin (n + 1) → Fin (n + 1))
    (u : WildPrime F → Bool) (k : WildPrime F → Mat n R) (hk : ∀ v, IsUni (u v) (k v)) : IsSol S (reframe σ k P) where
  chr v i := h.chr v (σ v i)
  comp v := {
    one := by
      show unipotentConj P.t (k v) (P.c v 1) = 1
      rw [(h.comp v).one, (hk v).uconj_one]
    mul := fun g g' => by
      show unipotentConj P.t (k v) (P.c v (g * g')) = groupLaw₂ P.t (unipotentConj P.t (k v) (P.c v g)) (unipotentConj P.t (k v) (P.c v g'))
      rw [(h.comp v).mul, (hk v).uconj_gmul_distrib]
    cont := cont_uconj P.t (k v) (P.c v) (h.comp v).cont }
  tors v g hg := by
    refine ⟨(det_uconj P.t (hk v) _).trans (h.tors v g hg).1, fun j => ?_⟩
    show (unipotentConj P.t (k v) (P.c v g)).a P.t j = 1
    rw [(hk v).a_unipotentConj]
    exact (h.tors v g hg).2 j
  rep := h.rep
  unr := h.unr
  chart := h.chart
  η_zero := h.η_zero
  frame v g := by
    show groupLaw₂ P.t (P.x g) (groupLaw₂ P.t (P.j v) ⟨k v, 0⟩) =
      groupLaw₂ P.t (groupLaw₂ P.t (P.j v) ⟨k v, 0⟩) (groupLaw₂ P.t (groupLaw₂ P.t ⟨uinv P.t (k v), 0⟩ (P.c v g)) ⟨k v, 0⟩)
    rw [← groupMul_assoc, h.frame v g]
    simp only [← groupMul_assoc]
    congr 2
    rw [groupMul_assoc P.t (P.j v), ((hk v).uinv P.t).2.2, groupMul_one]

theorem reframe_triv (σ : WildPrime F → Fin (n + 1) → Fin (n + 1)) :
    reframe σ (fun _ => 1) (Sol.of fun _ => (0 : R)) = Sol.of (fun _ => (0 : R)) := by
  have h : ElementCoordinate.of (fun _ => (0 : R)) = (1 : El n R) := El.ext (by ext i j; simp [ElementCoordinate.of]) rfl
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · funext v g; exact one_unipotentConj _ _
  · rfl
  · rfl
  · funext v; exact groupMul_one _ _

variable (D : Setting p)

def perm (n : ℕ) (v : WildPrime D.K) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.addLeft (if v ∈ DistinguishedWildPrimes D then Fin.ofNat (n + 1) (n / 2 + 1) else 0)

theorem swap_eq {R : Type} (P : Par D.K n R) : P.swap D = ⟨P.w, fun v g i => P.δ v g (perm D n v i)⟩ := by
  unfold Par.swap
  congr 1
  funext v g i
  congr 1
  unfold perm
  split_ifs with h
  · apply Fin.ext
    simp [sh, Fin.val_add, Nat.add_mod]
  · simp

theorem perm_perm (k : ℕ) (v : WildPrime D.K) (i : Fin (k + k + 1 + 1)) : perm D (k + k + 1) v (perm D _ v i) = i := by
  unfold perm
  split_ifs with h
  · have e : (k + k + 1) / 2 = k := by omega
    have c : Fin.ofNat (k + k + 1 + 1) ((k + k + 1) / 2 + 1) + Fin.ofNat (k + k + 1 + 1) ((k + k + 1) / 2 + 1) = 0 := by
      apply Fin.ext
      simp only [e, Fin.val_add, Fin.val_ofNat, ← Nat.add_mod, Fin.val_zero]
      rw [show k + 1 + (k + 1) = k + k + 1 + 1 by omega, Nat.mod_self]
    show Fin.ofNat (k + k + 1 + 1) ((k + k + 1) / 2 + 1) + (Fin.ofNat (k + k + 1 + 1) ((k + k + 1) / 2 + 1) + i) = i
    rw [← add_assoc, c, zero_add]
  · simp

theorem turn_eq (ζ : R) (P : Sol D.K n R) :
    P.turn D ζ = reframe (fun v => perm D n v) (fun v => turnMat D ζ P.t v) P := by
  unfold Sol.turn reframe
  rw [swap_eq]

theorem turnMat_uni (ζ : R) (t : Fin n → R) (v : WildPrime D.K) : IsUni (!ArtinAllFields.Gal.up v.1) (turnMat D ζ t v) := by
  unfold turnMat
  by_cases h : v ∈ DistinguishedWildPrimes D
  · cases hu : ArtinAllFields.Gal.up v.1 <;> simp only [h, hu, if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false]
    · refine ⟨fun i j o => ?_, fun i => ?_⟩
      · have o : j.1 < i.1 := by simpa [Out] using o
        simp [Matrix.one_apply_ne (show i ≠ j by intro e; omega), show j.1 ≠ n / 2 + 1 + i.1 by omega]
      · simp [show i.1 ≠ n / 2 + 1 + i.1 by omega]
    · refine ⟨fun i j o => ?_, fun i => ?_⟩
      · have o : i.1 < j.1 := by simpa [Out] using o
        simp [Matrix.one_apply_ne (show i ≠ j by intro e; omega), show i.1 ≠ n / 2 + 1 + j.1 by omega]
      · simp [show i.1 ≠ n / 2 + 1 + i.1 by omega]
  · simpa [h] using isUni_one

theorem map_turnMat (f : R →+* R') (ζ : R) (t : Fin n → R) (v : WildPrime D.K) :
    (turnMat D ζ t v).map f = turnMat D (f ζ) (f ∘ t) v := by
  unfold turnMat
  ext i j
  split_ifs <;> simp [Matrix.one_apply, apply_ite f, map_prod]

theorem turnMat_zero (t : Fin n → R) (v : WildPrime D.K) : turnMat D 0 t v = 1 := by
  unfold turnMat
  ext i j
  split_ifs <;> simp

def inverseFrameTurn (ζ : R) (P : Sol D.K n R) : Sol D.K n R :=
  reframe (fun v => (perm D n v).symm) (fun v => uinv P.t (turnMat D ζ P.t v)) P

theorem inverseFrameTurn_turn (ζ : R) (P : Sol D.K n R) : inverseFrameTurn D ζ (P.turn D ζ) = P := by
  rw [turn_eq]
  exact reframe_inv _ _ (fun v i => (perm D n v).apply_symm_apply i) (fun v => !ArtinAllFields.Gal.up v.1) _ P
    (fun v => turnMat_uni D ζ P.t v)

theorem turn_inverseFrameTurn (ζ : R) (P : Sol D.K n R) : (inverseFrameTurn D ζ P).turn D ζ = P := by
  rw [turn_eq]
  exact reframe_inv' _ _ (fun v i => (perm D n v).symm_apply_apply i) (fun v => !ArtinAllFields.Gal.up v.1) _ P
    (fun v => turnMat_uni D ζ P.t v)

theorem sol_map_turn (f : R →+* R') (ζ : R) (P : Sol D.K n R) : (P.turn D ζ).map f = (P.map f).turn D (f ζ) := by
  simp only [turn_eq, map_reframe, map_turnMat]
  rfl

theorem sol_map_inverseFrameTurn (f : R →+* R') (ζ : R) (P : Sol D.K n R) :
    (inverseFrameTurn D ζ P).map f = inverseFrameTurn D (f ζ) (P.map f) := by
  simp only [inverseFrameTurn, map_reframe, map_unipotentInverse, map_turnMat]
  rfl

theorem isSol_turn {S : D.K.Lev} {P : Sol D.K n R} (h : IsSol S P) (ζ : R) : IsSol S (P.turn D ζ) := by
  rw [turn_eq]
  exact isSol_reframe h _ (fun v => !ArtinAllFields.Gal.up v.1) _ (fun v => turnMat_uni D ζ P.t v)

theorem isSol_inverseFrameTurn {S : D.K.Lev} {P : Sol D.K n R} (h : IsSol S P) (ζ : R) : IsSol S (inverseFrameTurn D ζ P) :=
  isSol_reframe h _ (fun v => !ArtinAllFields.Gal.up v.1) _ (fun v => ((turnMat_uni D ζ P.t v).uinv P.t).1)

variable {O : Type} [CommRing O] [IsScal p O]

theorem zeta_mem (e : ℕ) : ((p : 𝒰 O D.K n) ^ (e + 1)) ∈ maximalIdeal (𝒰 O D.K n) := by
  refine Ideal.pow_mem_of_mem _ ?_ _ (Nat.succ_pos e)
  rw [← map_natCast (algebraMap O (𝒰 O D.K n)) p]
  haveI : IsLocalHom (algebraMap O (𝒰 O D.K n)) := AnalyticLocalRing.loc
  exact fun hu => (IsScal.p_mem (p := p) (O := O)) (IsLocalHom.map_nonunit _ hu)

theorem map_universalSolution_ringHom {B : Type} [CommRing B] (f : 𝒰 O D.K n →+* B) :
    (uS O D.K n).map f = Sol.of fun a => f (Ser.X O a) := sol_map_of f _

theorem turn_mem (e : ℕ) (a : SCo D.K n) :
    ((uS O D.K n).turn D ((p : 𝒰 O D.K n) ^ (e + 1))).co a ∈ maximalIdeal _ := by
  rw [← residue_eq_zero_iff, ← sol_co_map, sol_map_turn, map_universalSolution_ringHom, residue_eq_zero_iff _ |>.2 (zeta_mem D e)]
  have h : (fun a => residue (𝒰 O D.K n) (Ser.X O a)) = fun _ => 0 :=
    funext fun a => (residue_eq_zero_iff _).2 (Ser.X_mem a)
  rw [h, turn_eq]
  simp only [turnMat_zero, reframe_triv, sol_co_of]

theorem inverseFrameTurn_mem (e : ℕ) (a : SCo D.K n) :
    (inverseFrameTurn D ((p : 𝒰 O D.K n) ^ (e + 1)) (uS O D.K n)).co a ∈ maximalIdeal _ := by
  rw [← residue_eq_zero_iff, ← sol_co_map, sol_map_inverseFrameTurn, map_universalSolution_ringHom, residue_eq_zero_iff _ |>.2 (zeta_mem D e)]
  have h : (fun a => residue (𝒰 O D.K n) (Ser.X O a)) = fun _ => 0 :=
    funext fun a => (residue_eq_zero_iff _).2 (Ser.X_mem a)
  rw [h, inverseFrameTurn]
  simp only [turnMat_zero, unipotentInv_one, reframe_triv, sol_co_of]

theorem map_turn (e : ℕ) :
    (uS O D.K n).map (turn O D n e) = (uS O D.K n).turn D ((p : 𝒰 O D.K n) ^ (e + 1)) :=
  Sol.map_hom (turn_mem D e)

def back (e : ℕ) : 𝒰 O D.K n →ₐ[O] 𝒰 O D.K n :=
  (inverseFrameTurn D ((p : 𝒰 O D.K n) ^ (e + 1)) (uS O D.K n)).hom O

theorem map_back (e : ℕ) :
    (uS O D.K n).map (back D e) = inverseFrameTurn D ((p : 𝒰 O D.K n) ^ (e + 1)) (uS O D.K n) :=
  Sol.map_hom (inverseFrameTurn_mem D e)

theorem sol_ext_hom {f g : 𝒰 O D.K n →ₐ[O] 𝒰 O D.K n} (h : (uS O D.K n).map f = (uS O D.K n).map g) : f = g := by
  rw [← Sol.hom_map f, h, Sol.hom_map g]

theorem turn_back (e : ℕ) : (turn O D n e).comp (back D e) = AlgHom.id O _ := by
  refine sol_ext_hom D ?_
  rw [AlgHom.coe_comp, ← sol_map_map, map_back]
  refine (sol_map_inverseFrameTurn D (turn O D n e : 𝒰 O D.K n →+* 𝒰 O D.K n) _ _).trans ?_
  rw [map_pow, map_natCast, show (uS O D.K n).map ((turn O D n e : 𝒰 O D.K n →+* 𝒰 O D.K n)) = _ from map_turn D e,
    inverseFrameTurn_turn]
  rfl

theorem back_turn (e : ℕ) : (back D e).comp (turn O D n e) = AlgHom.id O _ := by
  refine sol_ext_hom D ?_
  rw [AlgHom.coe_comp, ← sol_map_map, map_turn]
  refine (sol_map_turn D ((back D e : 𝒰 O D.K n →ₐ[O] 𝒰 O D.K n) : 𝒰 O D.K n →+* 𝒰 O D.K n) _ _).trans ?_
  rw [map_pow, map_natCast, show (uS O D.K n).map ((back D e : 𝒰 O D.K n →ₐ[O] 𝒰 O D.K n) : 𝒰 O D.K n →+* 𝒰 O D.K n) = _ from map_back D e,
    turn_inverseFrameTurn]
  rfl

theorem turn_bijective (e : ℕ) : Function.Bijective (turn O D n e) :=
  Function.bijective_iff_has_inverse.2
    ⟨back D e, fun r => DFunLike.congr_fun (back_turn D e) r, fun r => DFunLike.congr_fun (turn_back D e) r⟩

theorem comap_turn_sols (e : ℕ) (S : D.K.Lev) : (sols O n S).comap (turn O D n e) = sols O n S := by
  ext r
  simp only [sols, Ser.cut, Ideal.mem_comap, Submodule.mem_iInf, RingHom.mem_ker]
  constructor
  · intro h B _ _ hB f hf hs
    haveI : IsLocalHom (f.comp (back D e)) :=
      ⟨fun a ha => IsLocalHom.map_nonunit (f := back D e) a (IsLocalHom.map_nonunit (f := f) _ ha)⟩
    have hs' : IsSol S ((uS O D.K n).map (f : 𝒰 O D.K n →+* B)) := by rw [map_universalSolution_ringHom]; exact hs
    have key : IsSol S ((uS O D.K n).map ((f.comp (back D e) : 𝒰 O D.K n →ₐ[O] B) : 𝒰 O D.K n →+* B)) := by
      show IsSol S (((uS O D.K n).map (back D e)).map (f : 𝒰 O D.K n →+* B))
      rw [map_back, sol_map_inverseFrameTurn]
      exact isSol_inverseFrameTurn D hs' _
    rw [map_universalSolution_ringHom] at key
    have := h B _ _ hB (f.comp (back D e)) inferInstance key
    rwa [AlgHom.comp_apply, show back D e (turn O D n e r) = r from DFunLike.congr_fun (back_turn D e) r] at this
  · intro h B _ _ hB f hf hs
    haveI : IsLocalHom (f.comp (turn O D n e)) :=
      ⟨fun a ha => IsLocalHom.map_nonunit (f := turn O D n e) a (IsLocalHom.map_nonunit (f := f) _ ha)⟩
    have hs' : IsSol S ((uS O D.K n).map (f : 𝒰 O D.K n →+* B)) := by rw [map_universalSolution_ringHom]; exact hs
    have key : IsSol S ((uS O D.K n).map ((f.comp (turn O D n e) : 𝒰 O D.K n →ₐ[O] B) : 𝒰 O D.K n →+* B)) := by
      show IsSol S (((uS O D.K n).map (turn O D n e)).map (f : 𝒰 O D.K n →+* B))
      rw [map_turn, sol_map_turn]
      exact isSol_turn D hs' _
    rw [map_universalSolution_ringHom] at key
    exact h B _ _ hB (f.comp (turn O D n e)) inferInstance key

theorem map_heckeSwap_universal :
    (uT O D.K n).map (swapParameters O D n) = { uT O D.K n with toPar := (uT O D.K n).toPar.swap D } := by
  refine Dat.map_hom fun a => ?_
  cases a with
  | par a =>
    cases a with
    | w => exact Ser.X_mem _
    | δ v g i =>
      show (1 + Ser.X O _) - 1 ∈ maximalIdeal _
      rw [add_sub_cancel_left]
      exact Ser.X_mem _
  | η v i => exact Ser.X_mem _
  | a v i => exact Ser.X_mem _

theorem dat_ext_hom {B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] [AnalyticLocalRing O B] {f g : 𝕋 O D.K n →ₐ[O] B}
    [IsLocalHom f] [IsLocalHom g] (h : (uT O D.K n).map f = (uT O D.K n).map g) : f = g := by
  rw [← Dat.hom_map f, h, Dat.hom_map g]

theorem heckeSwap_heckeSwap (k : ℕ) (r : 𝕋 O D.K (k + k + 1)) :
    swapParameters O D (k + k + 1) (swapParameters O D _ r) = r := by
  refine DFunLike.congr_fun (dat_ext_hom D (f := (swapParameters O D (k + k + 1)).comp (swapParameters O D _))
    (g := AlgHom.id O _) ?_) r
  rw [AlgHom.coe_comp, ← dat_map_map, map_heckeSwap_universal]
  show Dat.mk (((uT O D.K (k + k + 1)).map (swapParameters O D _)).toPar.swap D) ((uT O D.K (k + k + 1)).map (swapParameters O D _)).η
    ((uT O D.K (k + k + 1)).map (swapParameters O D _)).a = _
  rw [map_heckeSwap_universal]
  simp only [swap_eq, perm_perm]
  rfl

theorem turn_data (e : ℕ) (r : 𝕋 O D.K n) :
    turn O D n e (data O D.K n r) = data O D.K n (swapParameters O D n r) := by
  refine DFunLike.congr_fun (dat_ext_hom D (f := (turn O D n e).comp (data O D.K n))
    (g := (data O D.K n).comp (swapParameters O D n)) ?_) r
  rw [AlgHom.coe_comp, ← dat_map_map, map_data, AlgHom.coe_comp, ← dat_map_map, map_heckeSwap_universal]
  refine (Sol.dat_map _ (turn O D n e : 𝒰 O D.K n →+* 𝒰 O D.K n)).symm.trans ?_
  rw [show (uS O D.K n).map ((turn O D n e : 𝒰 O D.K n →+* 𝒰 O D.K n)) = _ from map_turn D e]
  show _ = Dat.mk (((uT O D.K n).map (data O D.K n)).toPar.swap D) ((uT O D.K n).map (data O D.K n)).η
    ((uT O D.K n).map (data O D.K n)).a
  rw [map_data]
  refine Dat.ext ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · funext v i; simp only [Sol.dat, Sol.mat, Sol.turn]

theorem map_poly (f : R →+* R') (a : Fin (n + 1) → R) : (poly a).map f = poly (f ∘ a) := by
  simp [poly, Polynomial.map_sum]

theorem monic_Q (P : Dat F n R) (v : TamePrime F) : (P.Q v).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem map_tr (f : R →+* R') (μ : Mark F) (P : Dat F n R) : μ.tr (P.map f) = f (μ.tr P) := by
  cases μ with
  | tame v a b =>
    simp only [Mark.tr, map_sum, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ (monic_Q P v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Dat.Q, map_poly, Polynomial.map_mul, Polynomial.map_pow]
    rfl
  | wild v g => simp [Mark.tr]

theorem tr_swap {R : Type} [CommRing R] (P : Dat D.K n R) (μ : Mark D.K) :
    μ.tr (R := R) { P with toPar := P.toPar.swap D } = μ.tr P := by
  cases μ with
  | tame v a b => rfl
  | wild v g =>
    simp only [Mark.tr, swap_eq]
    exact Equiv.sum_comp (perm D n v) fun i => P.δ v g i

theorem heckeSwap_mark_trace (μ : Mark D.K) : swapParameters O D n (μ.tr (uT O D.K n)) = μ.tr (uT O D.K n) := by
  refine (map_tr (swapParameters O D n : 𝕋 O D.K n →+* 𝕋 O D.K n) μ _).symm.trans ?_
  rw [show (uT O D.K n).map ((swapParameters O D n : 𝕋 O D.K n →+* 𝕋 O D.K n)) = _ from map_heckeSwap_universal D]
  exact tr_swap D _ μ

end ArtinAllFieldsProofs.FrameExchangeSubstitution
