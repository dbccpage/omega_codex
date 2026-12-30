import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Conditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.CommutatorValues
open Matrix Function Module IsLocalRing
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Tate Selmer Lines D D.Cond
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Z : Set (Place p)} {A R k ν σ m G : Type} [CommRing A] [CA.IsCNL A] [CommRing R]
  [Field k] [Algebra A k] [Algebra A R] [Algebra R k] [IsScalarTower A R k] [Fintype ν] [DecidableEq ν] [Fintype σ] [Fintype m]
  {v : σ → Place p} {ρ : MatRep K.toSubgroup ν R} {L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)} [Group G]
  {L₀ : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)} {Q : m → Marked p} {ℓ : m → ν → R} {q : Marked p}

theorem isUnit_tame (d : q.IsDeep K) (u : q.w.I ≤ K) : IsUnit (q.w.tame q.τ) :=
  let ⟨τ, m, e⟩ := Place.tame_surjOn d.moving.not_mem_pPlaces 1; isUnit_of_dvd_one (e ▸ d.isTau.2 τ ⟨m, u m⟩)

omit [CA.IsCNL A] in
theorem fixed_τ (r : ρ.IsRep A S) (d : q.IsDeep K) (n : q.w ∉ S) {h} (c : h ∈ ρ.cocycles A T) :
    ρ (inK K q.φ) *ᵥ h (inK K q.τ) = h (inK K q.τ) := by
  have := Bundle.rel d c
  rw [r.unr _ (τ_mem_inertiaOff d n), one_mulVec] at this
  linear_combination -this

omit [Fintype ν] [DecidableEq ν] [Group G] [Algebra R k] in
theorem spans_map {W : G → Matrix ν ν R} (s : Submodule.span R (.range W) = ⊤) {f : R →+* k} (o : Surjective f) :
    Submodule.span k (.range fun g => (W g).map f) = ⊤ := by
  have : RingHomSurjective f := ⟨o⟩
  let F : Matrix ν ν R →ₛₗ[f] Matrix ν ν k := f.toSemilinearMap.mapMatrix
  show Submodule.span k (.range (F ∘ W)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, s, Submodule.map_top, LinearMap.range_eq_top]
  exact o.comp_left.comp_left

theorem dual_scalar {W : MatRep G ν R} {ε : G →* Rˣ} {z} {ζ : Rˣ} (hz : W z = (ζ : R) • 1) (e : ε z = 1) : W.dual.twist ε z = (ζ⁻¹ : Rˣ).1 • 1 := by
  have := congrArg ((ζ⁻¹ : Rˣ).1 • ·) (inv_mul W z)
  simp only [hz, Matrix.mul_smul, mul_one, smul_smul, Units.inv_mul, one_smul] at this
  simp [e, this]

variable [IsLocalRing R]

theorem absorb {W : MatRep G ν R} {ε : G →* Rˣ} {z γ φ} {ζ : Rˣ} (hz : W z = (ζ : R) • 1) (ez : ε z = 1) (u : IsUnit (ζ.1 - (ζ⁻¹).1))
    (s : Submodule.span R (.range W) = ⊤) {l e e' : ν → R} (o : l ⬝ᵥ e = 1) {h b} {g : m → _} (ch : h ∈ Coc W) (cg : ∀ i, g i ∈ Coc W)
    (cb : b ∈ Coc (W.dual.twist ε)) (eφ : ε φ = 1) (fix : W φ *ᵥ e' = e') (un : IsUnit (e' ⬝ᵥ b φ)) {B β : m → G → R}
    (af : ∀ i, Aff z (ζ⁻¹).1 (B i) (β i)) (eq : ∀ η ∈ core z, l ⬝ᵥ h (η * γ) * e ⬝ᵥ b (η * γ) = ∑ i, l ⬝ᵥ g i (η * γ) * B i η) :
    ∃ c : m → R, ∑ i, c i • g i - h ∈ Cob W := by
  have t := dual_scalar hz ez
  have u1 : IsUnit (ζ.1 - 1) := isUnit_of_dvd_unit ⟨1 + (ζ⁻¹).1, by linear_combination -ζ.mul_inv⟩ u
  have u2 : IsUnit ((ζ⁻¹).1 - 1) := isUnit_of_dvd_unit ⟨-ζ, by linear_combination ζ.mul_inv⟩ u1
  obtain ⟨y, hy, un⟩ : ∃ y ∈ core z, IsUnit (e ⬝ᵥ b y) := by
    simp only [← residue_ne_zero_iff_isUnit, RingHom.map_dotProduct] at un ⊢
    contrapose! un
    have key (g a v) : a ⬝ᵥ (W.dual.twist ε).map (residue R) g *ᵥ v = residue R (ε g) * v ⬝ᵥ (W g⁻¹).map (residue R) *ᵥ a := by
      rw [show (W.dual.twist ε).map (residue R) g = residue R (ε g) • ((W g⁻¹).map (residue R))ᵀ by ext; simp,
        smul_mulVec, dotProduct_smul, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]; rfl
    have mv (M : Matrix ν ν R) (v) : M.map (residue R) *ᵥ residue R ∘ v = residue R ∘ (M *ᵥ v) := funext fun i => (RingHom.map_mulVec ..).symm
    obtain ⟨x, hx⟩ := sees (ρ := (W.dual.twist ε).map (residue R)) (h := fun g => residue R ∘ b g) (z := z) (ζ := residue R (ζ⁻¹).1)
      (by rw [MatRep.map_apply, t, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]) (u2.map (residue R))
      (fun v h => left_zero (spans_map s residue_surjective) (((residue R).map_dotProduct l e).symm.trans (congrArg _ o)) v fun g => by
        have := h g⁻¹
        rwa [key, inv_inv, ((ε _).isUnit.map _).mul_right_eq_zero] at this)
      (fun x y => by simp only [cb x y, MatRep.map_apply, mv]; rfl) un
    have : W φ⁻¹ *ᵥ e' = e' := mulVec_inj W φ (by simp [fix])
    rw [show residue R ∘ b φ = _ from hx φ, dotProduct_sub, key, mv, this, eφ, dotProduct_comm]; simp
  obtain ⟨a, ha⟩ := un.exists_right_inv
  refine ⟨fun i => β i y * a, sees hz u1 (right_zero s o) (sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (cg i)) ch) fun x hx => ?_⟩
  have := polar (ι := Option m) (B := fun i => i.elim (fun η => e ⬝ᵥ b (η * γ)) B) (b := fun i => i.elim (e ⬝ᵥ b ·) β)
    (fun i => aff (show i.elim (-h) g ∈ Coc W from i.rec (neg_mem ch) cg) (.id _) hz l γ)
    (Option.forall.2 ⟨aff cb (.id _) t e γ, af⟩) u (fun η m => by simp [eq η m]) hx hy
  simp [sum_dotProduct, dotProduct_sum, mul_comm _ (l ⬝ᵥ _), ← mul_assoc, ← Finset.sum_mul] at this ⊢
  linear_combination a * this + (l ⬝ᵥ h x) * ha

theorem exists_duals (surj : Surjective (algebraMap R k)) (ne : Z.Nonempty) (c : IsCond A ρ S Z L) (reg : IsRegular A (ρ.base k) S Z L₀)
    (inv : ∀ i, localInv (ρ.base k).lin (v i) = ⊥) {ι : Type} [Fintype ι] {x : ι → _} (hx : Bd ρ v ⊔ Submodule.span R (.range x) = L)
    (hx₀ : Bd (ρ.base k) v ⊔ Submodule.span k (.range fun t i => Selmer.red k (x t i)) = L₀)
    (rk : Fintype.card ι + finrank k (Bd (ρ.base k) v) ≤ finrank k L₀)
    (hQ : IsNew K S Q) (unr : ∀ i, (Q i).w.I ≤ K) (line : ∀ i, IsLineMat 1 (ρ (inK K (Q i).φ)) (ℓ i) 0 0)
    (acyc : ∀ h ∈ (ρ.base k).cocycles A (S ∪ primes K Q), locs v h ∈ L₀ → (∀ i, (algebraMap R k ∘ ℓ i) ⬝ᵥ h (inK K (Q i).φ) = 0) → h ∈ Cob (ρ.base k))
    (ψ : ℤ_[p] →+* A) (a : m) : ∃ b ∈ (ρ.tate A).cocycles A (S ∪ primes K Q),
      (∃ e, ρ (inK K (Q a).φ) *ᵥ e = e ∧ IsUnit (e ⬝ᵥ b (inK K (Q a).φ))) ∧ ∀ q, IsNew K S (Sum.elim Q fun _ : Unit => q) → q.w.I ≤ K →
      ∀ h ∈ ρ.cocycles A (S ∪ primes K (Sum.elim Q fun _ : Unit => q)), locs v h ∈ L → (∀ i, ℓ i ⬝ᵥ h (inK K (Q i).φ) = 0) →
        ψ (q.w.tame q.τ) • (ℓ a ⬝ᵥ h (inK K (Q a).τ)) = h (inK K q.τ) ⬝ᵥ b (inK K q.φ) := by
  classical
  choose e one fix using fun i => (line i).exists_fixed
  choose τ hτ tm using fun i => Place.tame_surjOn (hQ.deep i).moving.not_mem_pPlaces 1
  let P : m ↪ Marked p := ⟨fun i => ⟨(Q i).w, τ i, (Q i).φ⟩, fun i j e => hQ.inj i j 1 (one_mem _) (by simpa using congrArg Marked.w e)⟩
  have ln (i) : Cond.IsLine ρ S (P i) (ℓ i) (e i) := have d := hQ.deep i
    ⟨.of_frob d.moving ⟨hτ i, unr i (hτ i)⟩ (tm i) d.isFrob (d.deep.2 ⟨d.isFrob.mem_D, d.isFrob.mem⟩), unr i, hQ.not_mem i, line i, one i, fix i⟩
  have lv : lev K S (Finset.univ.map P) = S ∪ primes K Q := by ext; simp; rfl
  have g : IsGalUnit A ρ S Z L L₀ (.range P) (extend P ℓ 0) (extend P e 0)
      fun J => if SelmerCocycles₂ A (ρ.base k) S L₀ (Selmer.red k (extend P ℓ 0)) J ≤ LinearMap.range (cobd (ρ.base k).lin) then 1 else 0 :=
    ⟨surj, ne, c, reg, fun i y m => ⟨0, zero_mem _, by rw [show y = 0 from (inv i).le m]; ext; simp⟩,
      ⟨_, x ∘ (Fintype.equivFin ι).symm, by simpa using hx, by rwa [← (Fintype.equivFin ι).symm.surjective.range_comp] at hx₀, rk⟩,
      by simpa [P.injective.extend_apply] using ln, fun J _ _ => by split_ifs with h <;> simp [h]⟩
  obtain ⟨b, hb, o, f⟩ := g.exists_dual (J := Finset.univ.map P) (by simp)
    (Finset.forall_mem_map.2 fun i _ => Finset.forall_mem_map.2 fun j _ g hg e => congrArg P (hQ.inj i j g hg e)) (by
      rw [if_pos]; exact isUnit_one
      refine fun h hh => Bundle.mem_range_iff.2 (acyc h (lv ▸ hh.1.1) hh.1.2 fun i => ?_)
      have := co_self_eq_zero.1 hh.2 (P i) (by simp)
      rwa [Selmer.red, P.injective.extend_apply] at this)
    fun q => if q.1 = P a then -algebraMap A R (ψ ((Q a).w.tame (Q a).τ)) else 0
  rw [lv] at hb
  have f (i) : e i ⬝ᵥ b (inK K (P i).φ) = if i = a then -algebraMap A R (ψ ((Q a).w.tame (Q a).τ)) else 0 := by
    simpa [co_apply, P.injective.extend_apply] using congrFun f ⟨P i, by simp⟩
  replace f (i) : e i ⬝ᵥ b (inK K (Q i).φ) = _ := f i
  have ut (i) := (isUnit_tame (hQ.deep i) (unr i)).map ψ
  refine ⟨b, hb.1, ⟨_, fix a, by simpa [f] using (ut a).map (algebraMap A R)⟩, fun q new uq h hh hL z => ?_⟩
  obtain ⟨n, w, hw⟩ := (c.level.toIsPrimeSet.diff c.stable).exists_reps
  have sum := sum_pair c.complex (Bundle.level c.level _) (reps_sum c.level.stable Set.subset_union_left (reps_sum c.stable c.subset c.reps hw)
    (by rw [Set.union_diff_cancel_left fun _ h => new.disjoint c.level.stable h.2 h.1]; exact new.isReps))
    (c.rep.mono Set.subset_union_left) hh
    (MatRep.cocycles_mono (Set.union_subset_union_right _ (Set.iUnion_mono' fun i => ⟨Sum.inl i, le_rfl⟩)) hb.1)
  obtain ⟨F, hF⟩ : ∃ F : Place p → R, ∀ w, pair A (loc w h) (loc w b) = F w := ⟨_, fun _ => rfl⟩
  have r' := c.rep.tate c.level.pPlaces_subset
  have h0 : ∑ i, F (v i) = 0 := by simp only [← hF]; exact o _ hL
  have h1 (i) : F (w i) = 0 := by
    obtain ⟨x, hx⟩ := (mem_trivialOn_iff hb.1 hw).1 hb.2 i
    rw [← hF, ← hx, (c.rep.isTate _).pair_cobd' (loc_mem hh _)]
  have key {q : Marked p} (d : q.IsDeep K) (u : q.w.I ≤ K) (n : q.w ∉ S) :
      ψ (q.w.tame q.τ) • F q.w = h (inK K q.τ) ⬝ᵥ b (inK K q.φ) - h (inK K q.φ) ⬝ᵥ b (inK K q.τ) := by
    have : ψ (q.w.tame (inK K q.τ)) • pair A (loc q.w h) (loc q.w b) = md A (h (inK K q.τ)) (ρ.tate A (inK K q.τ) *ᵥ b (inK K q.φ)) -
        md A (h (inK K q.φ)) (ρ.tate A (inK K q.φ) *ᵥ b (inK K q.τ)) :=
      (c.rep.isTate q.w).pair_deep (loc_mem hh _) (loc_mem hb.1 _) (τ := ⟨_, τ_mem_D d, Subtype.prop _⟩)
        (φ := ⟨_, φ_mem_D d, Subtype.prop _⟩) (by simpa only [coe_τ d, coe_φ d] using d) u ψ
    rwa [coe_τ d, hF, md_eq_dotProduct, md_eq_dotProduct, fixed_τ r' d n hb.1, r'.unr _ (τ_mem_inertiaOff d n), one_mulVec] at this
  have h2 (i) : F (Q i).w = if i = a then -(ℓ a ⬝ᵥ h (inK K (Q a).τ)) else 0 := by
    have t := (ln i).tate A
    rw [← (ut i).smul_left_cancel, key (hQ.deep i) (unr i) (hQ.not_mem i),
      Bundle.eq_smul_of_fixed (line i) ⟨one i, fix i⟩ (fixed_τ c.rep (hQ.deep i) (hQ.not_mem i) hh),
      Bundle.eq_smul_of_fixed t.line ⟨t.one, t.fix⟩ (fixed_τ r' (hQ.deep i) (hQ.not_mem i) hb.1 :),
      smul_dotProduct, dotProduct_smul, dotProduct_comm _ (ℓ i), z, f]
    split_ifs with e <;> simp [e, Algebra.smul_def, mul_comm]
  have d : q.IsDeep K := new.deep (.inr ())
  have : ℓ a ⬝ᵥ h (inK K (Q a).τ) = F q.w := by simpa [hF, h0, h1, h2, neg_add_eq_zero] using sum
  rw [this, key d uq (new.not_mem (.inr ())), hb.1.unr _ (τ_mem_inertiaOff d fun H => H.elim (new.not_mem (.inr ())) fun H =>
    let ⟨i, g, e⟩ := mem_primes.1 H; nomatch new.inj (.inl i) (.inr ()) g g.2 e)]
  simp

end ArtinSoluble.L.Crys.CrystallineAscent
