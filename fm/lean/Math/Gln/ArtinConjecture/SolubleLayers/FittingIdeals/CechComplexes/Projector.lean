import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Sections
noncomputable section
namespace ArtinSoluble.R.Bundle
open Function
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {P G : Type} [Group G] {u : R}
variable {M : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
variable {W : Bundle u P G} {B N : Subgroup G} {Q : Finset P} {T : Submonoid R} {m k : ℕ} {v w : P ⊕ P → G → M}

variable (u) in
def modVec (m : ℕ) : (P ⊕ P → G → M) →+ (P ⊕ P → G → M ⧸ (Ideal.span {u} ^ m • ⊤ : Submodule R M)) :=
  .mk' (push (modPow u M m)) fun _ _ => rfl

omit [Group G] in
theorem modVec_congr (π : Module.End S (P ⊕ P → G → M)) (h : modVec u m v = modVec u m w) :
    modVec u m (π v) = modVec u m (π w) := by
  rw [← sub_eq_zero, ← map_sub] at h ⊢
  choose y hy using fun i g => modPow_eq_zero.1 (congrFun₂ h i g)
  rw [← map_sub, ← show u ^ m • y = v - w from funext₂ hy, π.map_smul_of_tower]
  exact funext₂ fun i g => modPow_eq_zero.2 ⟨_, rfl⟩

variable (W B N Q m) in
structure IsApprox (e : Module.End S (P ⊕ P → G → M)) : Prop where
  isFn : ∀ v, IsFn N (Q.disjSum Q) (e v)
  mem : ∀ v, W.Mem N Q (modVec u m (e v))
  equiv : ∀ v, IsFn N (Q.disjSum Q) v → ∀ g ∈ B, e (act g v) = act g (e v)
  fix : ∀ k ≤ m, ∀ v, W.Mem N Q (modVec u k v) → modVec u k (e v) = modVec u k v

variable (S) in
theorem SplitOn.exists_approx (h : W.SplitOn B N Q T) (hM : CLives u M T) (m) :
    ∃ e : Module.End S (P ⊕ P → G → M), W.IsApprox B N Q m e := by
  have := h.finiteIndex
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨t, ht, E, hE⟩ := h.out m
  let c := fun a : (Q.disjSum Q) × G ⧸ N => E (delta R a)
  obtain ⟨δ, hδ⟩ : ∃ δ : M →ₗ[S] M, ∀ x, t • δ x = x :=
    let e := LinearEquiv.ofBijective (DistribSMul.toLinearMap S M t) (hM.bij t ht)
    ⟨e.symm, e.apply_symm_apply⟩
  let o : Module.End S (P ⊕ P → G → M) := ⟨⟨op c, map_add _⟩, fun s => op_push c (DistribSMul.toLinearMap R M s)⟩
  have ho k v : modVec u k (o v) = op c (modVec u k v) := (op_push c (modPow u M k) v).symm
  refine ⟨o ∘ₗ (δ.compLeft G).compLeft _, fun v => ?_, fun v => ?_, fun v hv g hg => ?_, fun k hk v hv => ?_⟩
  · exact (fn R N _ M).sum_mem fun a _ => (hE.isFn _).tens _
  · rw [LinearMap.comp_apply, ho]
    exact (W.sec R N Q _).sum_mem fun a _ => .tens (hE.mem _) (hE.isFn _) (modPow_kill _)
  · refine (hv.push (map_zero δ)).induction R (C := fun v => op c (rep R _ G M g v) = rep R _ G M g (op c v))
      (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb]) fun w x hw => ?_
    change op c (tens (act g w) x) = _
    rw [op_tens, op_tens, op_delta E hw, op_delta E (hw.act g), hE.equiv w hw g hg]; rfl
  · have hE' : W.IsProj B N Q k t E := ⟨hE.isFn, fun w => W.anti Q hk (hE.mem w), hE.equiv, fun j hj => hE.fix j (hj.trans hk)⟩
    have : t • op c (modVec u k (push δ v)) = t • modVec u k v := by
      rw [← map_smul, ← hE'.op_eq modPow_kill hv]
      exact congrArg _ (funext₂ fun i g => congrArg (modPow u M k) (hδ _))
    rw [LinearMap.comp_apply, ho]
    exact funext₂ fun i g => ((hM.quot k).bij t ht).1 (congrFun₂ this i g)

theorem IsApprox.improve {π e : Module.End S (P ⊕ P → G → M)} (h : W.IsApprox B N Q m π) (he : W.IsApprox B N Q (m + 1) e) :
    W.IsApprox B N Q (m + 1) (e * (π + e - π * e)) ∧ ∀ v, modVec u m ((e * (π + e - π * e)) v) = modVec u m (π v) := by
  have key k (hk : k ≤ m + 1) {v w} (hw : W.Mem N Q w) (E : modVec u k v = w) : modVec u k (e v) = w := by
    subst E; exact he.fix k hk v hw
  refine ⟨⟨fun _ => he.isFn _, fun _ => he.mem _, fun v hv g hg => ?_, fun k hk v hv => key k hk hv ?_⟩,
    fun v => key m m.le_succ (h.mem v) ?_⟩
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply]
    rw [h.equiv v hv g hg, he.equiv v hv g hg, h.equiv _ (he.isFn v) g hg]
    exact he.equiv _ (((h.isFn v).add (he.isFn v)).sub (h.isFn (e v))) g hg
  · simp [modVec_congr π (he.fix k hk v hv), he.fix k hk v hv]
  · simp [h.fix m le_rfl (e v) ((he.mem v).push (AdicCompletion.transitionMap _ M m.le_succ))]

variable (S) in
theorem SplitOn.exists_complete_equivariant_projector (h : W.SplitOn B N Q T) (hM : CLives u M T) : ∃ π : Module.End S (P ⊕ P → G → M),
    (∀ v, W.IsAdicSection N Q (π v)) ∧ (∀ v, W.IsAdicSection N Q v → π v = v) ∧
    (∀ v, IsFn N (Q.disjSum Q) v → ∀ g ∈ B, π (act g v) = act g (π v)) ∧
    ∀ k v, W.Mem N Q (modVec u k v) → modVec u k (π v) = modVec u k v := by
  choose e he using h.exists_approx S hM
  let π : ℕ → Module.End S (P ⊕ P → G → M) := Nat.rec (e 0) fun m π => e (m + 1) * (π + e (m + 1) - π * e (m + 1))
  have hπ m : W.IsApprox B N Q m (π m) := by
    induction m with
    | zero => exact he 0
    | succ m ih => exact (ih.improve (he _)).1
  have lim v : ∃ w, ∀ m, modVec u m w = modVec u m (π m v) := by
    choose w hw using fun i g => hM.complete.prec' (fun m => π m v i g)
      ((AdicCompletion.isAdicCauchy_iff _ _ _).2 fun m => (congrFun₂ (((hπ m).improve (he _)).2 v) i g).symm)
    exact ⟨w, fun m => funext₂ fun i g => (hw i g m).symm⟩
  choose L hL using lim
  have ext {v w : P ⊕ P → G → M} (H : ∀ m, modVec u m v = modVec u m w) : v = w :=
    funext₂ fun i g => hM.ext fun m => congrFun₂ (H m) i g
  have mem v m : W.Mem N Q (modVec u m (L v)) := by rw [hL]; exact (hπ m).mem v
  have fix k v hv := (hL v k).trans ((hπ k).fix k le_rfl v hv)
  refine ⟨⟨⟨L, fun _ _ => ext (by simp [hL])⟩, fun s v => ext fun m => ?_⟩,
    fun v => ⟨⟨fun i hi g => hM.ext fun m => (mem v m).isFn.supp i hi g,
      fun i g n hn => hM.ext fun m => (mem v m).isFn.inv i g n hn⟩, mem v⟩,
    fun v hv => ext fun m => fix m v (hv.mem m), fun v hv g hg => ext fun m => ?_, fix⟩
  · exact (hL _ m).trans (by rw [map_smul]; exact modVec_congr (LinearMap.lsmul S _ s) (hL v m).symm)
  · exact (hL _ m).trans (by rw [(hπ m).equiv v hv g hg]; exact modVec_congr (rep S _ G M g) (hL v m).symm)

end ArtinSoluble.R.Bundle
