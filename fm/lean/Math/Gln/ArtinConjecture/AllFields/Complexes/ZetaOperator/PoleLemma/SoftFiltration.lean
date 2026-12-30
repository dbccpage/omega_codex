import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.TopHomology
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Pol
open Ch Fn Function
variable {R G I 𝒜 Z W U M B : Type} [CommRing R] [Group G] [MulAction G Z] [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M]
  [AddCommGroup B] [Module R B] {𝔉 : Fib G I} {D n : ℕ} {Δ₀ : Subgroup G} {α : G →* Equiv.Perm 𝒜} {O : Set Z} {ℓ : Z → 𝒜}

variable (R G Z W) in
def rep : Representation R G (Z → W) where
  toFun γ := LinearMap.funLeft R W (γ⁻¹ • ·)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]

@[simp] theorem rep_apply (γ κ z) : rep R G Z W γ κ z = κ (γ⁻¹ • z) := rfl

section
variable (v : 𝔉.Valid) {ρ : Representation R G B} {ρ' : Representation R G M} {S : Submodule R B}
include v

theorem average (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) {Γ Δ : Subgroup G} (fin : Δ.relIndex Γ ≠ 0) (un : IsUnit (Δ.relIndex Γ : R)) {w : List I → B}
    (sup : Sup 𝔉 Γ n w) (mem : ∀ t, w t ∈ S) (per : ∀ γ ∈ Δ, ∀ t, w (t.map (𝔉.act γ)) = ρ γ (w t))
    (inv : ∀ γ ∈ Γ, ∀ t, del 𝔉 w (t.map (𝔉.act γ)) = ρ γ (del 𝔉 w t)) :
    ∃ w' : List I → B, Sup 𝔉 Γ n w' ∧ (∀ t, w' t ∈ S) ∧ (∀ t, del 𝔉 w' t = del 𝔉 w t) ∧ ∀ γ ∈ Γ, ∀ t, ρ γ (w' (t.map (𝔉.act γ⁻¹))) = w' t := by
  have := Subgroup.fintypeOfIndexNeZero fin
  obtain ⟨r, hr⟩ := un.exists_left_inv
  obtain ⟨x, hx⟩ : ∃ x : Γ ⧸ Δ.subgroupOf Γ → List I → B, ∀ γ : Γ, x γ = fun t => ρ γ (w (t.map (𝔉.act γ.1⁻¹))) := by
    refine ⟨fun c t => ρ c.out (w (t.map (𝔉.act c.out.1⁻¹))), fun γ => funext fun t => ?_⟩
    obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (Δ.subgroupOf Γ) γ
    simp only [e, Subgroup.coe_mul, map_mul, Module.End.mul_apply, ← per δ.1.1 δ.2, mv_mv v, mul_inv_rev, mul_inv_cancel_left]
  have sum (T : Finset _) : Sup 𝔉 Γ n (fun t => ∑ c ∈ T, x c t) ∧ ∀ t, del 𝔉 (fun t => ∑ c ∈ T, x c t) t = (T.card : R) • del 𝔉 w t := by
    induction T using Finset.cons_induction with
    | empty => exact ⟨.zero, by simp⟩
    | cons c T _ ih =>
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
      have s := sup.conj (γ := γ) (Δ' := Γ) v fun δ m => mul_mem (mul_mem γ.2 m) (inv_mem γ.2)
      have s' : Sup 𝔉 Γ n (x γ) := s.mono (by simp +contextual [hx])
      simp only [Finset.sum_cons]
      refine ⟨s'.add ih.1, fun t => ?_⟩
      rw [(s'.lf v).del_add (ih.1.lf v), ih.2, hx, (s.lf v).del_map, del_mv v, inv _ (inv_mem γ.2), Finset.card_cons]
      simp [add_smul, add_comm]
  obtain ⟨s, e⟩ := sum .univ
  refine ⟨fun t => r • ∑ c, x c t, s.mono (by simp +contextual), fun t => S.smul_mem _ (sum_mem fun c _ => ?_), fun t => ?_, fun γ m t => ?_⟩
  · obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
    rw [hx]; exact st _ _ (mem _)
  · refine ((s.lf v).del_map (LinearMap.lsmul R B r) t).trans ?_
    rw [e, LinearMap.lsmul_apply, smul_smul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact (congrArg (· • _) hr).trans (one_smul _ _)
  · rw [map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (MulAction.toPerm (⟨γ, m⟩ : Γ)) _ _ fun c => ?_)
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective c
    simp [hx, mv_mv v, -List.map_map]

theorem exists_over (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) (φ : B →ₗ[R] M) (eqv : ∀ γ b, φ (ρ γ b) = ρ' γ (φ b)) {w} (h : IsCh 𝔉 ρ' (S.map φ) (n + 1) w) :
    ∃ w', IsCh 𝔉 ρ S (n + 1) w' ∧ ∀ t, φ (w' t) = w t := by
  obtain ⟨σ, sol, hσ⟩ := eqv_choice (fun γ (t : List I) => t.map (𝔉.act γ)) (fun γ b => ρ γ b) (mv_one v) (fun _ _ _ => (mv_mv v ..).symm) (by simp)
    (fun t b => b ∈ S ∧ φ b = w t ∧ (w t = 0 → b = 0))
    (fun γ t b k => ⟨st _ _ k.1, by rw [eqv, h.eqv, k.2.1], fun e => by rw [k.2.2 (by simpa [h.eqv] using congrArg (ρ' γ⁻¹) e), map_zero]⟩) fun t => by
      by_cases z : w t = 0
      · exact ⟨0, by simp [z]⟩
      obtain ⟨b, m, e⟩ := h.mem t
      exact ⟨b, ⟨m, e, fun e => (z e).elim⟩, fun γ k => by simp [mv_free v (h.mixed.ne z).1 (k.trans (mv_one v t).symm)]⟩
  exact ⟨σ, ⟨h.sup.mono fun t => (sol t).2.2, fun t => (sol t).1, hσ⟩, fun t => (sol t).2.1⟩

theorem isCh_del_and_del_del_eq_zero (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) {w} (h : IsCh 𝔉 ρ S (n + 2) w) : IsCh 𝔉 ρ S (n + 1) (del 𝔉 w) ∧ ∀ t, del 𝔉 (del 𝔉 w) t = 0 := by
  have dg := (valid_sys v st).isDifferentialGraded₂
  obtain ⟨z, k, e⟩ := exists_isEquivariantChain_chainOfFun_eq v st (n := n) (x := d (ch 𝔉 ρ S w)) (by simpa using dg.d_mem h.deg)
  obtain rfl : z = del 𝔉 w := funext fun t => by rw [← k.mixed.funOfChain_chainOfFun v, e, co_d v st, h.mixed.funOfChain_chainOfFun v]
  exact ⟨k, (k.closed v st).1 (by rw [e, dg.dd])⟩

variable (M Δ₀ D) in
def triv : AddSubgroup (List I → M) where
  carrier := {x | ∃ w, Sup 𝔉 Δ₀ (D + 2) w ∧ ∀ t, x t = del 𝔉 w t}
  zero_mem' := ⟨_, .zero, by simp⟩
  add_mem' := fun ⟨_, s, e⟩ ⟨_, s', e'⟩ => ⟨_, s.add s', fun t => by rw [(s.lf v).del_add (s'.lf v), ← e, ← e']; rfl⟩
  neg_mem' := fun ⟨w, s, e⟩ => ⟨fun t => (-AddMonoidHom.id M) (w t), s.mono (by simp), fun t => by rw [(s.lf v).del_map, ← e]; rfl⟩
end

variable (R 𝔉 D Δ₀ α O ℓ) in
structure Labels : Prop where
  valid : 𝔉.Valid
  eqv : ∀ γ : G, ∀ z ∈ O, γ • z ∈ O ∧ ℓ (γ • z) = α γ (ℓ z)
  comm : ∀ a, (stab α [a]).Commensurable Δ₀
  dual : ∀ a, ∃ Δ ≤ stab α [a], Δ.relIndex (stab α [a]) ≠ 0 ∧ IsUnit (Δ.relIndex (stab α [a]) : R) ∧ ∃ c, 𝔉.IsDual Δ D c

variable (R W O ℓ) in
def big : Submodule R (Z → W) where
  carrier := {κ | support κ ⊆ O ∧ (ℓ '' support κ).Finite}
  zero_mem' := by simp
  add_mem' a b := ⟨(support_add _ _).trans (Set.union_subset a.1 b.1),
    (a.2.union b.2).subset ((Set.image_mono (support_add _ _)).trans (Set.image_union ..).subset)⟩
  smul_mem' r _ a := ⟨(support_const_smul_subset r _).trans a.1, a.2.subset (Set.image_mono (support_const_smul_subset r _))⟩

namespace Labels
variable (L : Labels R 𝔉 D Δ₀ α O ℓ)
include L

theorem soft : IsSoft α .univ (rep R G Z W) (MulAction.toPermHom G Z) (big R W O ℓ) ℓ where
  act _ _ := ⟨.refl _ _, by simp⟩
  stable γ κ h := by
    have k (z) (ne : κ (γ⁻¹ • z) ≠ 0) := L.eqv γ _ (h.1 ne)
    simp only [smul_inv_smul] at k
    exact ⟨fun z ne => (k z ne).1, (h.2.image (α γ)).subset (Set.image_subset_iff.2 fun z ne => ⟨_, ⟨_, ne, rfl⟩, (k z ne).2.symm⟩)⟩
  lat _ h z ne := ⟨trivial, fun γ => (L.eqv γ z (h.1 ne)).2⟩
  cut κ h a := by
    have : support ({z | ℓ z = a}.indicator κ) ⊆ support κ := by simp
    exact ⟨this.trans h.1, h.2.subset (Set.image_mono this)⟩
  fin _ h := h.2

theorem bounds {S : Submodule R (Z → U → R)} (le : S ≤ big R _ O ℓ) (st : ∀ γ, ∀ b ∈ S, rep R G Z _ γ b ∈ S)
    (cut : ∀ b ∈ S, ∀ a, {z | ℓ z = a}.indicator b ∈ S) (l : D ≤ n) {x} (hx : IsCh 𝔉 (rep R G Z _) S (n + 1) x) (cl : ∀ t, del 𝔉 x t = 0)
    (tr : n = D → ∀ z u, (x · z u) ∈ triv R D Δ₀ L.valid) : ∃ w, IsCh 𝔉 (rep R G Z _) S (n + 2) w ∧ ∀ t, x t = del 𝔉 w t := by
  have v := L.valid
  have s : IsSoft α .univ (rep R G Z _) (MulAction.toPermHom G Z) S ℓ := ⟨L.soft.act, st, fun b m => L.soft.lat b (le m), cut, fun b m => (le m).2⟩
  generalize rep R G Z (U → R) = ρ at *
  obtain ⟨⟨T, fin⟩, sup⟩ := hx.cut s v
  have ct t := soft_cut s (s.cut _ (hx.mem t))
  obtain ⟨σ, sol, hσ⟩ := eqv_choice (fun γ a => α γ a) (fun γ (w : List I → Z → U → R) t => ρ γ (w (t.map (𝔉.act γ⁻¹))))
    (by simp) (by simp) (fun _ _ _ => by simp only [mv_mv v, mul_inv_rev, map_mul, Module.End.mul_apply])
    (fun a w => (∀ t, w t ∈ S) ∧ (w ≠ 0 → ∃ γ, α γ a ∈ T) ∧ Sup 𝔉 (stab α [a]) (n + 2) w ∧ ∀ t, {z | ℓ z = a}.indicator (x t) = del 𝔉 w t)
    (fun γ a w ⟨m, g, p, e⟩ => by
      refine ⟨fun _ => st _ _ (m _), fun k => ?_, (p.move v γ).mono (by simp +contextual), fun t => ?_⟩
      · obtain ⟨δ, m⟩ := g fun e => k (by ext; simp [e])
        exact ⟨δ * γ⁻¹, by simpa⟩
      · have := congrArg (ρ γ) (e (t.map (𝔉.act γ⁻¹)))
        rwa [ct, ← hx.eqv, mv_inv v, ← del_mv v, ← ((p.move v γ).lf v).del_map] at this)
    fun a => by
      obtain g | g := em (∃ γ, α γ a ∈ T); swap
      · refine ⟨fun _ => 0, ⟨fun _ => zero_mem _, fun k => (k rfl).elim, .zero, fun t => funext fun z => ?_⟩, by simp⟩
        simpa using fun k : ℓ z = a => by_contra fun ne => g (k ▸ fin t z ne)
      obtain ⟨Δ, le, fi, un, c, du⟩ := L.dual a
      obtain ⟨b, w, -, m, -, o, p, k⟩ := dual_lift (R := R) v du (ρ.comp Δ.subtype) S.toAddSubgroup (fun γ => st γ) l
        ⟨(sup a).index v fi, fun γ t => by simp [ct, hx.eqv, mem_stab₁.1 (le γ.2)]⟩ (fun t => cut _ (hx.mem t) _)
        fun t => ((hx.sup.lf v).del_map (Set.indicatorHom _ _) t).trans (by rw [cl, map_zero])
      obtain rfl : b = 0 := l.lt_or_eq.elim o fun e => funext₂ fun z u => by
        subst e
        have h₁ : (fun t => {z | ℓ z = a}.indicator (x t) z u) ∈ triv R D Δ₀ v := by
          by_cases h : ℓ z = a <;> simp [h]
          exacts [tr rfl z u, zero_mem _]
        have h₂ : (del 𝔉 w · z u) ∈ triv R D Δ₀ v := ⟨(w · z u), ((p.1.le le).index v (L.comm a).2.1).mono (by simp +contextual),
          fun t => ((p.1.lf v).del_map (AddMonoidHom.mk' (fun b : Z → U → R => b z u) fun _ _ => rfl) t).symm⟩
        obtain ⟨w', s', e⟩ := sub_mem h₁ h₂
        exact dual_uniq v du ((s'.index v (L.comm a).1.1).index v fi) fun t => by simp [← e, k]
      simp only [smul_zero, zero_add] at k
      obtain ⟨w', s', m', e, inv⟩ := average v st fi un (p.1.le le) m (fun γ m => p.2 ⟨γ, m⟩) fun γ m t => by simp [← k, ct, hx.eqv, mem_stab₁.1 m]
      exact ⟨w', ⟨m', fun _ => g, s', fun t => by rw [e, k]⟩, fun γ k => funext (inv γ (mem_stab₁.2 k))⟩
  choose m g p e using sol
  obtain ⟨w, a, -, c⟩ := exists_total (ρ := ρ) v _ p m (fun γ a t => by simp only [hσ, inv_mv v]) ⟨T, fun a t k => g a fun e => k (by simp [e])⟩
  exact ⟨w, a, fun t => funext fun z => by simp only [c, ← e, sum_cut]⟩

theorem filtered {ι : Type} [Fintype ι] [PartialOrder ι] {ρ : Representation R G B} {Y : Submodule R B} (st : ∀ γ, ∀ b ∈ Y, ρ γ b ∈ Y)
    (φ : ι → B →ₗ[R] Z → U → R) (eqv : ∀ T γ b, φ T (ρ γ b) = rep R G Z _ γ (φ T b)) (le : ∀ T, ∀ b ∈ Y, φ T b ∈ big R _ O ℓ)
    (inj : ∀ b ∈ Y, (∀ T, φ T b = 0) → b = 0)
    (cut : ∀ T, ∀ b ∈ Y, (∀ T' > T, φ T' b = 0) → ∀ a, ∃ b' ∈ Y, (∀ T', ¬ T' ≤ T → φ T' b' = 0) ∧ φ T b' = {z | ℓ z = a}.indicator (φ T b))
    (l : D ≤ n) {x} (hx : IsCh 𝔉 ρ Y (n + 1) x) (cl : ∀ t, del 𝔉 x t = 0) (tr : n = D → ∀ T z u, (fun t => φ T (x t) z u) ∈ triv R D Δ₀ L.valid) :
    ∃ w, IsCh 𝔉 ρ Y (n + 2) w ∧ ∀ t, x t = del 𝔉 w t := by
  have v := L.valid
  obtain ⟨𝓡, low, zero⟩ : ∃ 𝓡 : Finset ι, (∀ T ∈ 𝓡, ∀ T' ≤ T, T' ∈ 𝓡) ∧ ∀ t, ∀ T ∉ 𝓡, φ T (x t) = 0 := ⟨.univ, by simp⟩
  induction 𝓡 using Finset.strongInduction generalizing x with | H 𝓡 ih =>
  obtain rfl | ne := 𝓡.eq_empty_or_nonempty
  · exact ⟨_, .zero, fun t => by simpa using inj _ (hx.mem t) (by simpa using zero t)⟩
  obtain ⟨T, max⟩ := 𝓡.exists_maximal ne
  obtain ⟨S, hS⟩ : ∃ S : Submodule R B, ∀ b, b ∈ S ↔ b ∈ Y ∧ ∀ T ∉ 𝓡, φ T b = 0 := ⟨Y ⊓ ⨅ T ∉ 𝓡, LinearMap.ker (φ T), by simp⟩
  have st' (γ b) (m : b ∈ S) : ρ γ b ∈ S := by rw [hS] at m ⊢; exact ⟨st γ b m.1, fun T h => by rw [eqv, m.2 T h, map_zero]⟩
  obtain ⟨w₀, hw₀, e⟩ := L.bounds (S := S.map (φ T)) (Submodule.map_le_iff_le_comap.2 fun b m => le T b ((hS b).1 m).1)
    (by rintro γ _ ⟨b, m, rfl⟩; exact ⟨_, st' γ b m, eqv ..⟩)
    (by rintro _ ⟨b, m, rfl⟩ a
        obtain ⟨b', m', z, e⟩ := cut T b ((hS b).1 m).1 (fun T' gt => ((hS b).1 m).2 T' (max.not_prop_of_gt gt)) a
        exact ⟨b', (hS b').2 ⟨m', fun T' h => z T' (mt (low T max.1 T') h)⟩, e⟩) l (x := fun t => φ T (x t))
    ⟨hx.sup.mono (by simp +contextual), fun t => ⟨_, (hS _).2 ⟨hx.mem t, zero t⟩, rfl⟩, fun γ t => by rw [hx.eqv, eqv]⟩
    (fun t => by rw [(hx.sup.lf v).del_map, cl, map_zero]) fun e => tr e T
  obtain ⟨w, hw, ov⟩ := exists_over v st' (φ T) (eqv T) hw₀
  obtain rfl := funext ov
  obtain ⟨dw, dd⟩ := isCh_del_and_del_del_eq_zero v st' hw
  refine (ih _ (Finset.erase_ssubset max.1) (x := fun t => x t - del 𝔉 w t)
    ⟨hx.sup.sub dw.sup, fun t => sub_mem (hx.mem t) ((hS _).1 (dw.mem t)).1, by simp [hx.eqv, dw.eqv]⟩
    (fun t => by rw [(hx.sup.lf v).del_sub (dw.sup.lf v), cl, dd, sub_self]) ?_ (fun T₁ m T₂ le => ?_) fun t T' h => ?_).elim fun w' k =>
    ⟨_, ⟨hw.sup.add k.1.sup, fun t => add_mem ((hS _).1 (hw.mem t)).1 (k.1.mem t), by simp [hw.eqv, k.1.eqv]⟩,
      fun t => by rw [(hw.sup.lf v).del_add (k.1.sup.lf v), ← k.2, add_sub_cancel]⟩
  · rintro rfl T z u
    have : IsCh 𝔉 (rep R G Z _) (big R _ O ℓ) _ fun t => φ T (w t) :=
      ⟨hw.sup.mono (by simp +contextual), fun t => le T _ ((hS _).1 (hw.mem t)).1, fun γ t => by rw [hw.eqv, eqv]⟩
    have : (fun t => φ T (del 𝔉 w t) z u) ∈ triv R n Δ₀ v := ⟨fun t => φ T (w t) z u,
      (((this.cut L.soft v).2 (ℓ z)).index v (L.comm _).2.1).mono fun t e => by simpa using congrFun₂ e z u,
      fun t => ((hw.sup.lf v).del_map (AddMonoidHom.mk' (fun b => φ T b z u) (by simp)) t).symm⟩
    simp only [map_sub]
    exact sub_mem (tr rfl T z u) this
  · rw [Finset.mem_erase] at m ⊢
    exact ⟨fun e => m.1 (max.eq_of_ge m.2 (e ▸ le)), low _ m.2 _ le⟩
  obtain rfl | ne := eq_or_ne T' T
  · rw [map_sub, e, (hw.sup.lf v).del_map, sub_self]
  · have h : T' ∉ 𝓡 := by simpa [ne] using h
    rw [map_sub, zero t T' h, ((hS _).1 (dw.mem t)).2 T' h, sub_self]

end Labels
end ArtinAllFields.Zeta.Pol
