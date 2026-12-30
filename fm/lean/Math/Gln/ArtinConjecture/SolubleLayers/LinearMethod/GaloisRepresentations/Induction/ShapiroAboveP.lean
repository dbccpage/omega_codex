import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Induction.LocalBases
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Induction.Shapiro
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.VolumeDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.ModelDeterminant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Charpoly
noncomputable section
namespace ArtinSoluble.L.Rep.Ind
open Matrix Module IsLocalRing Lines Point
open ArtinSoluble.C.Gal (val app val_eq IsLocDet)
variable {p : ℕ} [Fact p.Prime] {K L : LimitField p} {A R R' N ν V κ : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] [MulAction K.toSubgroup ν] [AddCommGroup N] [Module R N] {S Z : Set (Place p)}
  {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]

variable (K L ν G) in
structure Sites extends C : Cosets K L ν where
  w : V → Place p
  reps : IsReps L.toSubgroup (pPlaces p) w
  δ : ∀ v, G v ≃ₜ* ↥((w v).D ⊓ L.toSubgroup)
  split : ∀ v, (w v).Split K L

variable (K) in
theorem exists_move : ∃ t : Place p → K.toSubgroup, ∀ v w, (t w)⁻¹ • w ∈ ((t v)⁻¹ • v).prime K → (t w)⁻¹ • w = (t v)⁻¹ • v := by
  choose t ht using fun w : Place p => Quotient.mk_out (s := MulAction.orbitRel K.toSubgroup (Place p)) w
  refine ⟨fun w => (t w)⁻¹, fun v w => ?_⟩
  simp only [inv_inv, ht]
  exact fun ⟨g, m, e⟩ => congrArg _ (Quotient.out_equiv_out.1 ⟨⟨g, m⟩, e⟩)

namespace Sites
variable (P : Sites K L ν G) {W : MatRep K.toSubgroup ν R} {r : MatRep L.toSubgroup Unit R} {v : V}

def t (v : V) : K.toSubgroup := (exists_move K).choose (P.w v)
def γ (v : V) : G v →ₜ* L.toSubgroup :=
  ⟨(Subgroup.inclusion inf_le_right).comp (P.δ v).toMonoidHom, (continuous_subtype_val.comp (P.δ v).continuous).subtype_mk _⟩
def pt (g : G v) : K.toSubgroup := (P.t v)⁻¹ * P.inc (P.γ v g) * P.t v

variable (W) in
def chain (c : G v →₀ R) : Chain K R ν := c.sum fun g a => .single (P.pt g) (a • W (P.t v) P.o)

theorem chain_sum (c : G v →₀ R) {N : Type} [AddCommGroup N] (F : K.toSubgroup → (ν → R) → N) (h : ∀ g a b, F g (a + b) = F g a + F g b) :
    (P.chain W c).sum F = ∑ g ∈ c.support, F (P.pt g) (c g • W (P.t v) P.o) := by
  have z (g) : F g 0 = 0 := by simpa using h g 0 0
  rw [chain, Finsupp.sum_sum_index z h]
  exact Finset.sum_congr rfl fun g _ => Finsupp.sum_single_index (z _)

theorem chain_map (f : R →+* R') (c : G v →₀ R) : (P.chain W c).map f = P.chain (W.map f) (c.mapRange f f.map_zero) := by
  classical
  rw [chain, chain, Finsupp.sum_mapRange_index (by simp)]
  ext g i
  simp only [Chain.map, Finsupp.mapRange_apply, Function.comp_apply, Finsupp.sum, Finsupp.finset_sum_apply, Finset.sum_apply, map_sum,
    Finsupp.single_apply]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp

theorem mem_D {g : K.toSubgroup} : g.1 ∈ ((P.t v)⁻¹ • P.w v).D ↔ (P.t v * g * (P.t v)⁻¹).1 ∈ (P.w v).D := by
  change g • (P.t v)⁻¹ • P.w v = _ ↔ (P.t v * g * (P.t v)⁻¹) • P.w v = _
  rw [eq_inv_smul_iff, mul_smul, mul_smul]

theorem t_pt (g : G v) : P.t v * P.pt g = P.inc (P.γ v g) * P.t v := by simp [pt, mul_assoc]

theorem pt_mem (g : G v) : (P.pt g).1 ∈ ((P.t v)⁻¹ • P.w v).D := by rw [mem_D, t_pt, mul_inv_cancel_right]; exact (P.δ v g).2.1

variable (v) in
theorem exists_back : ∃ b : ↥(((P.t v)⁻¹ • P.w v).D ⊓ K.toSubgroup) →ₜ* G v, (∀ g, P.pt (b g) = ⟨g, g.2.2⟩) ∧ ∀ x : G v, b (inK _ (P.pt x)) = x := by
  have m (g : ↥(((P.t v)⁻¹ • P.w v).D ⊓ K.toSubgroup)) := (P.mem_D (g := ⟨g, g.2.2⟩)).1 g.2.1
  let b : ↥(((P.t v)⁻¹ • P.w v).D ⊓ K.toSubgroup) →ₜ* ↥((P.w v).D ⊓ L.toSubgroup) :=
    ⟨.mk' (fun g => ⟨(P.t v).1 * g * (P.t v).1⁻¹, m g, P.split v ⟨m g, (P.t v * ⟨g, g.2.2⟩ * (P.t v)⁻¹).2⟩⟩) fun _ _ => Subtype.ext (by simp),
      .subtype_mk (by fun_prop) _⟩
  have e (g) : (b g).1 = (P.t v).1 * g * (P.t v).1⁻¹ := rfl
  have e' (x : G v) : (P.pt x).1 = (P.t v).1⁻¹ * P.δ v x * P.t v := rfl
  refine ⟨.comp ⟨(P.δ v).symm.toMonoidHom, (P.δ v).symm.continuous⟩ b, fun g => Subtype.ext ((e' ((P.δ v).symm (b g))).trans ?_),
    fun x => (P.δ v).symm_apply_eq.2 (Subtype.ext ((e _).trans ?_))⟩
  · simp [e, mul_assoc]
  · rw [inK_of_mem (Subgroup.mem_inf.2 ⟨P.pt_mem x, (P.pt x).2⟩)]; simp [e', mul_assoc]

variable {P}

section
variable (h : IsInd P.C W r)
include h

theorem chain_val {c : G v →₀ R} (cl : KillsCoboundaries (fun g => r (P.γ v g) () ()) c) {y : K.toSubgroup → ν → N} (hy : ∀ g a, y (g * a) = y g + mvec (W g) (y a)) :
    ((P.chain W c).sum fun g a => dot a (y g)) = ∑ g ∈ c.support, c g • y (P.inc (P.γ v g)) P.o := by
  have (a : R) (g : G v) : dot (a • W (P.t v) P.o) (y (P.pt g)) = a • y (P.inc (P.γ v g)) P.o + (a * (r (P.γ v g) () () - 1)) • y (P.t v) P.o := by
    have := congrFun (hy (P.t v) (P.pt g)) P.o
    rw [t_pt, hy, Pi.add_apply, Pi.add_apply, h.mvec (P.fix _), h.corner] at this
    rw [show dot (a • W (P.t v) P.o) (y (P.pt g)) = a • mvec (W (P.t v)) (y (P.pt g)) P.o by simp [dot, Fintype.linearCombination_apply, mvec, Finset.smul_sum, mul_smul]]
    linear_combination (norm := module) -a • this
  rw [chain_sum _ _ _ (by simp [dot, add_smul, Finset.sum_add_distrib])]
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_smul, add_eq_left]
  exact smul_eq_zero_of_left cl _

theorem isCycle {c : G v →₀ R} (cl : KillsCoboundaries (fun g => r (P.γ v g) () ()) c) : IsCycle W ((P.t v)⁻¹ • P.w v) (P.chain W c) := by
  classical
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hg)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]; exact P.pt_mem x
  have (g : G v) : W (P.t v) P.o ᵥ* (W (P.pt g) - 1) = (r (P.γ v g) () () - 1) • W (P.t v) P.o := by
    rw [vecMul_sub, vecMul_one, ← mul_apply_eq_vecMul, ← map_mul, t_pt, sub_smul, one_smul, ← h.corner]
    exact congrArg (· - _) (funext (h.mul (P.fix _) _))
  rw [chain_sum _ _ _ fun _ _ _ => add_vecMul ..]
  simp only [smul_vecMul, this, smul_smul, ← Finset.sum_smul]
  exact smul_eq_zero_of_left cl _

variable {ι : V → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] (k : κ ≃ Σ v, ι v)

theorem indep {c : ∀ v, ι v → G v →₀ R} (hc : ∀ v, Free A (fun g => r (P.γ v g) () ()) (c v)) :
    Indep A W fun i => P.chain W (c _ (k i).2) := by
  classical
  refine ⟨fun i => (P.t (k i).1)⁻¹ • P.w (k i).1, fun i => ⟨Place.smul_mem_pPlaces.2 (P.reps.mem _), isCycle h ((hc _).cl _)⟩,
    fun _ _ => (exists_move K).choose_spec _ _, fun i => ?_⟩
  suffices ∀ i : Σ v, ι v, ∃ y ∈ W.localOneCocycles A ((P.t i.1)⁻¹ • P.w i.1), ∀ j : Σ v, ι v, (P.t j.1)⁻¹ • P.w j.1 = (P.t i.1)⁻¹ • P.w i.1 →
      ((P.chain W (c _ j.2)).sum fun g a => a ⬝ᵥ y (inK _ g)) = if j = i then 1 else 0 from
    (this (k i)).imp fun y hy => ⟨hy.1, fun j e => (hy.2 _ e).trans (by simp)⟩
  rintro ⟨v, i⟩
  obtain ⟨b, b1, b2⟩ := P.exists_back v
  obtain ⟨z, hz, du⟩ := (hc v).dual i
  refine ⟨fun g => z (b g) • (W (P.t v)⁻¹ · P.o), ⟨fun g x => ?_, (hz.2.comp b.continuous).smul (.const _), nofun⟩, fun ⟨u, j⟩ e => ?_⟩
  · change _ = _ + W ⟨g, g.2.2⟩ *ᵥ _
    rw [← b1, mulVec_smul, map_mul, hz.1]; ext a
    change _ * _ = _ * _ + _ * (W _ * W (P.t v)⁻¹) a P.o
    rw [← map_mul, pt, mul_inv_cancel_right, h.mul_inc]; ring
  have : W (P.t u) P.o ⬝ᵥ (W (P.t v)⁻¹ · P.o) = W (P.t u * (P.t v)⁻¹) P.o P.o := by rw [map_mul]; rfl
  rw [chain_sum _ _ _ fun _ _ _ => add_dotProduct ..]
  simp only [smul_dotProduct, dotProduct_smul, this]
  obtain rfl | ne := eq_or_ne v u
  · simpa [b2, val_eq, mul_comm] using du j
  · rw [h.zero _ _ _ fun a => ne (P.reps.inj _ _ _ ((P.mem _).1 a) ((mul_smul (P.t u) _ _).trans (inv_smul_eq_iff.1 e).symm))]
    simp [ne.symm]

end

variable [CA.IsCNL A] {ι : V → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)] (k : κ ≃ Σ v, ι v)

theorem residual {F : Type} [Field F] [Algebra A F] {W : MatRep K.toSubgroup ν F} {r} (h : IsInd P.C W r) (hr : r.IsRep A S)
    (e : localInv W.lin (P.w v) = ⊥ ∧ localInv (W.tate A).lin (P.w v) = ⊥) : (∃ g, r (P.γ v g) () () ≠ 1) ∧
    FiniteDimensional F ((r.pull (P.γ v).toMonoidHom).cocycleFam A ∅ F) ∧
      finrank F ((r.pull (P.γ v).toMonoidHom).cocycleFam A ∅ F) ≤ (P.w v).locDeg L + 1 := by
  have key {W : MatRep K.toSubgroup ν F} {r} (h : IsInd P.C W r) (e : localInv W.lin (P.w v) = ⊥) : ∃ g, r (P.γ v g) () () ≠ 1 := by
    by_contra! a
    refine absurd (e.le (x := Pi.single P.o 1) fun g hg => ?_) (by simp)
    obtain ⟨x, hx⟩ := (P.δ v).surjective ⟨g, hg, P.split v ⟨hg, g.2⟩⟩
    obtain rfl : P.inc (P.γ v x) = g := Subtype.ext (congrArg Subtype.val hx :)
    ext i
    obtain rfl | n := eq_or_ne i P.o
    · simp [h.corner, a]
    · simp [n, h.zero _ i _ ((P.fix _).trans_ne n.symm)]
  obtain ⟨g, hg⟩ := key (W := W.tate A) (r := r.tate A) ⟨fun g i j a => by
    simp [MatRep.tate_apply, h.zero g⁻¹ j i fun e => a (inv_smul_eq_iff.1 e).symm], fun l => by
    refine congrArg₂ (fun (a : Fˣ) (b : F) => a * b) (?_ : epsChar _ A F (P.inc l) = epsChar _ A F l) (h.corner l⁻¹)
    unfold epsChar; split <;> rfl⟩ e.2
  obtain ⟨_, n⟩ := (hr.isTate (P.w v)).finrank_contCocycles
  have : ((r.tate A).loc (P.w v)).lin.invariants = ⊥ := eq_bot_iff.2 fun x hx => funext fun _ => by
    have : (r.tate A (P.γ v g) *ᵥ x) () = x () := congrFun (hx (P.δ v g)) ()
    exact eq_zero_of_mul_eq_self_left hg (by simpa [mulVec, dotProduct] using this)
  rw [this, Dual.pDeg, if_pos (P.reps.mem v)] at n
  let f := (LinearMap.funLeft F (Unit → F) (P.δ v).symm).restrict (p := (r.pull (P.γ v).toMonoidHom).cocycleFam A ∅ F) (q := r.localOneCocycles A (P.w v))
    fun y (hy : IsContCocycle ..) => ⟨(P.δ v).surjective.forall₂.2 fun a b => by
      simp only [LinearMap.funLeft_apply, map_mul, ContinuousMulEquiv.symm_apply_apply]; exact hy.mul a b,
      hy.cont.comp (P.δ v).symm.continuous, nofun⟩
  have inj : Function.Injective f := fun a b e =>
    Subtype.ext (LinearMap.funLeft_injective_of_surjective F _ _ (P.δ v).symm.surjective (congrArg Subtype.val e))
  exact ⟨key h e.1, .of_injective f inj, (f.finrank_le_finrank_of_injective inj).trans (n.le.trans (by simp [add_comm]))⟩

variable {W : MatRep K.toSubgroup ν A} {r : MatRep L.toSubgroup Unit A} (h : IsInd P.C W r)

theorem map_app {Γ : Type} (f : R →+* R') (d : (Option κ → Γ) → R) (g) (c : κ → Γ →₀ R) :
    f (app d (Option.elim' (.single g 1) c)) = app (f ∘ d) (Option.elim' (.single g 1) fun i => (c i).mapRange f f.map_zero) :=
  (ArtinSoluble.C.Gal.map_app ..).trans (congrArg _ (funext fun i => by cases i <;> simp))

include h

theorem isVolume [Finite V] [∀ v, Nonempty (ι v)] (hr : r.IsRep A S) (card : ∀ v, Fintype.card (ι v) = (P.w v).locDeg L)
    {c : ∀ v, ι v → G v →₀ R} (cl : ∀ v i, KillsCoboundaries (fun g => r.base R (P.γ v g) () ()) (c v i))
    (vol : ∀ v, ∃ d, IsLocDet A (r.pull (P.γ v).toMonoidHom) d ∧ ∃ u : Aˣ, ∀ g,
      app (algebraMap A R ∘ d) (Option.elim' (.single g 1) (c v)) = algebraMap A R (u * (r (P.γ v g) () () - 1))) :
    IsVolume W fun i => P.chain (W.base R) (c _ (k i).2) := fun O _ _ _ ed => by
  classical
  have := Fintype.ofFinite V
  choose d hd u vol using vol
  have cont (v) := hr.cont.pull (f := (P.γ v).toMonoidHom) (P.γ v).continuous
  have res (v) := residual (v := v) ((h.map (algebraMap A O)).map (algebraMap O (ResidueField O))) ((hr.base O).base _) (ed _ (P.reps.mem v))
  choose g hg using fun v => (res v).1
  replace hg (v) : IsUnit (algebraMap A O (r (P.γ v (g v)) () ()) - 1) := (residue_ne_zero_iff_isUnit _).1 (sub_ne_zero.2 (hg v))
  choose e he E using fun v => @exists_free A O (G v) (ι v) _ _ _ _ _ _ _ _ _ _ (g v) _ _ ((cont v).base O) ((hd v).base_local O) (hg v)
    (res v).2.1 (card v ▸ (res v).2.2) _ (((u v).isUnit.map (algebraMap A O)).mul (hg v))
  refine ⟨_, indep (h.map _) k he, fun F _ _ f x => ?_⟩
  have c1 (v i) := (cl v i).map x.toRingHom fun _ => x.commutes _
  have c2 (v i) := ((he v).cl i).map f.toRingHom fun _ => f.commutes _
  have hg' (v) : IsUnit (algebraMap A F (r (P.γ v (g v)) () ()) - 1) := by simpa using (hg v).map f
  have e1 (v) := (map_app x.toRingHom _ _ _).symm.trans (congrArg x (vol v (g v)))
  have e2 (v) := (map_app f.toRingHom _ _ _).symm.trans (congrArg f (E v))
  simp only [show ∀ v, x.toRingHom ∘ algebraMap A R ∘ d v = algebraMap A F ∘ d v from fun _ => funext fun _ => x.commutes _,
    show ∀ v, f.toRingHom ∘ algebraMap A O ∘ d v = algebraMap A F ∘ d v from fun _ => funext fun _ => f.commutes _,
    map_mul, map_sub, map_one, AlgHom.commutes] at e1 e2
  choose a a1 a2 using fun v => exists_matrix ((cont v).base F) ((hd v).base_local F) (hg' v) (c1 v) (c2 v)
    ((congrArg IsUnit (e2 v)).mpr (((u v).isUnit.map _).mul (hg' v))) ((e1 v).trans (e2 v).symm)
  refine ⟨(blockDiagonal' a).submatrix k k, by simp [Selmer.det_blockDiagonal', a1], fun T y (hy : IsContCocycle ..) i => ?_⟩
  have ev' {R : Type} [CommRing R] [Algebra A R] (x : R →ₐ[A] F) {v} {c : G v →₀ R}
      (cl : KillsCoboundaries (fun g => r.base F (P.γ v g) () ()) (c.mapRange x.toRingHom (RingHom.map_zero _))) :
      ev ((P.chain (W.base R) c).map x.toRingHom) y = val (c.mapRange x.toRingHom (RingHom.map_zero _)) fun g => y (P.inc (P.γ v g)) P.o := by
    rw [chain_map, show (W.base R).map x.toRingHom = W.base F from MonoidHom.ext fun _ => Matrix.ext fun _ _ => x.commutes _, ev_apply]
    exact chain_val (h.map _) cl (y := y) hy.mul
  simp only [fun v i => ev' x (c1 v i), fun v i => ev' f (c2 v i), submatrix_apply]
  generalize k i = i
  rw [k.sum_comp fun j => blockDiagonal' a i j * val ((e j.1 j.2).mapRange f.toRingHom (RingHom.map_zero _)) fun g => y (P.inc (P.γ j.1 g)) P.o]
  obtain ⟨v, i⟩ := i
  rw [Fintype.sum_sigma, Fintype.sum_eq_single v fun u n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]
  simp only [blockDiagonal'_apply_eq]
  refine a2 v (fun g => y (P.inc (P.γ v g)) P.o) ⟨fun a b => ?_, (hy.cont.comp ((continuous_inclusion P.le).comp (P.γ v).continuous)).apply _⟩ i
  simp only [map_mul, hy.mul, Pi.add_apply]
  have := (h.map (algebraMap A F)).mvec (P.fix (P.γ v a)) (y (P.inc (P.γ v b)))
  rw [(h.map _).corner] at this
  exact (add_right_inj _).2 this

theorem exists_model (hS : IsStable K S) (hZ : IsStable K Z) (hu : UnramOutside K L S) {z} (hz : z ∈ Z) {Δ : (κ → 𝔾 p) → A}
    (hΔ : ArtinSoluble.C.Gal.IsGal A r S Z z Δ) {κ' : Type} [Fintype κ'] [DecidableEq κ'] (k : κ' ≃ κ) :
    ∃ M : GModel A W S Z κ', ∀ (v : κ → V) (c : ∀ i, G (v i) →₀ R), (∀ i, KillsCoboundaries (fun g => r.base R (P.γ (v i) g) () ()) (c i)) →
      (M.detAt (algebraMap A R) fun i => P.chain (W.base R) (c (k i))) =
        app (algebraMap A R ∘ Δ) fun i => (c i).mapDomain fun g => (P.γ (v i) g).1 := by
  obtain ⟨n, _, _, D, u, Q, E⟩ := hΔ
  obtain ⟨u', Q, eu⟩ := h.presents hS hZ hu Q
  let m := (Fintype.equivFin n).symm
  refine ⟨⟨z, hz, _, _, _, Q.reindex m (m.sumCongr k)⟩, fun v c cl => ?_⟩
  replace Q := Q.base_symbol R
  obtain ⟨M, hM⟩ := PluckerModels.exists_model (K := K) (T := S) Q hz (.refl _)
  rw [ArtinSoluble.C.Gal.app_det (D := D.map (algebraMap A R)) (fun g => (u' (z, inK K.toSubgroup (inK L.toSubgroup g) • z)).map (algebraMap A R) P.o) fun g => by
    rw [Function.comp_apply, E, RingHom.map_det]; congr 1; ext (i | i) j
    · rfl
    · simp [eu, inK_of_mem (P.le (inK L.toSubgroup (g i)).2), Subgroup.smul_def]]
  refine .trans ?_ ((hM (P.chain (W.base R) <| c ·) (fromRows (D.map (algebraMap A R))
    (of fun i => PluckerModels.row z (fun t => (u' t).map (algebraMap A R)) (P.chain (W.base R) (c i)))) ⟨fun _ => rfl, fun _ _ _ _ _ _ => rfl⟩).symm.trans
      (hM _ _ ⟨fun _ => rfl, fun N _ _ x hx i => ?_⟩))
  · rw [← det_submatrix_equiv_self (m.sumCongr k), GModel.detAt]; congr 1; ext (i | i) j
    · rfl
    · simp [PluckerModels.row, Finsupp.sum, vecMul, dotProduct]
  let _ := Module.compHom N (algebraMap A R)
  have : IsScalarTower A R N := .of_algebraMap_smul fun _ _ => rfl
  have hb : IsSymbol .. := (Q N).mapsTo hx
  rw [PluckerModels.dot_row, chain_val (y := fun g => mvec ((u' (z, g • z)).map (algebraMap A R)) x) (h.map (algebraMap A R)) (cl i) fun g a => ?_]
  · change dot (Finsupp.linearCombination R _ (Finsupp.mapDomain _ _)) x = _
    rw [Finsupp.linearCombination_mapDomain]
    refine (Finsupp.apply_linearCombination R (Fintype.linearCombination R x) _ _).trans (Finset.sum_congr rfl fun g _ => ?_)
    simp only [Function.comp_apply, inK_coe, inK_of_mem (P.le (P.γ _ g).2)]
    rfl
  · rw [mul_smul]
    exact (hb.add z hz (g • z) (hZ _ g.2 _ hz) (g • a • z) (hZ _ g.2 _ (hZ _ a.2 _ hz))).symm.trans (congrArg _ (hb.equiv g _ _))

end Sites
end ArtinSoluble.L.Rep.Ind
