import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.UnitTriples.SpanningPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YUnit
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} (z : Point (Y n b S))

theorem exists_notMem_sup {y : Y n b S} (hy : z.f y ≠ 0) : ∃ m : ℕ, y ∉ RingHom.ker z.f ⊔ maximalIdeal (Y n b S) ^ m := by
  by_contra hn
  push Not at hn
  apply hy
  have key : Submodule.Quotient.mk (p := RingHom.ker z.f) y ∈
      (⨅ m : ℕ, maximalIdeal (Y n b S) ^ m • ⊤ : Submodule (Y n b S) (Y n b S ⧸ RingHom.ker z.f)) := by
    refine (Submodule.mem_iInf _).2 fun m => ?_
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (hn m)
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 ha, zero_add]
    have := Submodule.smul_mem_smul hc (Submodule.mem_top (x := (Submodule.Quotient.mk 1 : Y n b S ⧸ RingHom.ker z.f)))
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at this
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top, Submodule.mem_bot,
    Submodule.Quotient.mk_eq_zero] at key
  exact key

def IsAdicContinuous₃ {A : Type} [CommRing A] [IsLocalRing A] {X : Type} [TopologicalSpace X] (M : X → A) : Prop :=
  ∀ m : ℕ, IsLocallyConstant fun x => Ideal.Quotient.mk (maximalIdeal A ^ m) (M x)

section
variable {A : Type} [CommRing A] [IsLocalRing A] {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {M M' : X → A}
theorem IsAdicContinuous₃.const (a : A) : IsAdicContinuous₃ fun _ : X => a := fun _ => .const _
theorem IsAdicContinuous₃.add (h : IsAdicContinuous₃ M) (h' : IsAdicContinuous₃ M') : IsAdicContinuous₃ fun x => M x + M' x := fun m => by
  simpa using (h m).comp₂ (h' m) (· + ·)
theorem IsAdicContinuous₃.sub (h : IsAdicContinuous₃ M) (h' : IsAdicContinuous₃ M') : IsAdicContinuous₃ fun x => M x - M' x := fun m => by
  simpa using (h m).comp₂ (h' m) (· - ·)
theorem IsAdicContinuous₃.mul (h : IsAdicContinuous₃ M) (h' : IsAdicContinuous₃ M') : IsAdicContinuous₃ fun x => M x * M' x := fun m => by
  simpa using (h m).comp₂ (h' m) (· * ·)
theorem IsAdicContinuous₃.prod {ι : Type} (s : Finset ι) {N : ι → X → A} (h : ∀ i, IsAdicContinuous₃ (N i)) : IsAdicContinuous₃ fun x => ∏ i ∈ s, N i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsAdicContinuous₃.const 1
  | insert i t hi ih => simpa [Finset.prod_insert hi] using (h i).mul ih
theorem IsAdicContinuous₃.comp (h : IsAdicContinuous₃ M) {f : X' → X} (hf : Continuous f) : IsAdicContinuous₃ fun x => M (f x) := fun m => (h m).comp_continuous hf
theorem co_of_isCont (h : IsCont A M) : IsAdicContinuous₃ M := fun m => by
  obtain ⟨N, -, -, c⟩ := h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => (c m x).mono fun y hy => Ideal.Quotient.eq.2 ?_
  rw [ringJacobson_eq_maximalIdeal] at hy
  exact Submodule.smul_le.2 (fun r hr a _ => by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr) hy
end

theorem co_y (i k : Fin (n + 1)) : IsAdicContinuous₃ fun g => ((upt n b S).x g).y i k := co_of_isCont ((isLocPt_universalPoint n b S).cont_y i k)
theorem co_e (j : Fin n) : IsAdicContinuous₃ fun g => ((upt n b S).x g).e j := co_of_isCont ((isLocPt_universalPoint n b S).cont_e j)

theorem isOpen_ne {X : Type} [TopologicalSpace X] {M : X → Y n b S} (h : IsAdicContinuous₃ M) : IsOpen {x | z.f (M x) ≠ 0} := by
  refine isOpen_iff_eventually.2 fun x hx => ?_
  obtain ⟨m, hm⟩ := exists_notMem_sup z hx
  refine ((h m).eventually_eq x).mono fun y hy e => hm ?_
  have := Ideal.add_mem (RingHom.ker z.f ⊔ maximalIdeal (Y n b S) ^ m) (Ideal.mem_sup_left (RingHom.mem_ker.2 e))
    (Ideal.mem_sup_right (Ideal.Quotient.eq.1 hy.symm))
  rwa [add_sub_cancel] at this

theorem isOpen_ne_mul {X : Type} [TopologicalSpace X] {M D : X → Y n b S} (hM : IsAdicContinuous₃ M) (hD : IsAdicContinuous₃ D) (r : z.k) :
    IsOpen {x | z.f (D x) ≠ 0 ∧ z.f (M x) ≠ r * z.f (D x)} := by
  by_cases h : ∃ a c, z.f c ≠ 0 ∧ z.f a = r * z.f c
  · obtain ⟨a, c, hc, e⟩ := h
    convert (isOpen_ne z hD).inter (isOpen_ne z ((hM.mul (IsAdicContinuous₃.const c)).sub ((IsAdicContinuous₃.const a).mul hD))) using 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, map_sub, map_mul, e]
    refine and_congr_right fun _ => not_congr ⟨fun h => by rw [h]; ring, fun h => mul_right_cancel₀ hc (by linear_combination h)⟩
  · convert isOpen_ne z hD using 1
    ext x
    exact ⟨And.left, fun hx => ⟨hx, fun e => h ⟨_, _, hx, e⟩⟩⟩

variable (n b S) in
def thetaDenominatorLift (j : Fin n) (g : F.G) : Y n b S :=
  ((upt n b S).x g).y j.castSucc j.castSucc * ((upt n b S).x g⁻¹).y j.succ j.succ - 1
variable (n b S) in
def thetaNumeratorLift (j : Fin n) (g : F.G) : Y n b S :=
  ((upt n b S).x g).e j * (∏ i : Fin (n + 1) with j.1 < i.1, ((upt n b S).x g⁻¹).y i i) * thetaDenominatorLift n b S j g -
    ((upt n b S).x g).y j.succ j.castSucc * ((upt n b S).x g⁻¹).y j.succ j.succ *
      (((upt n b S).x g).y j.castSucc j.succ * ((upt n b S).x g⁻¹).y j.succ j.succ)

theorem co_thetaDenominatorLift (j : Fin n) : IsAdicContinuous₃ (thetaDenominatorLift n b S j) :=
  ((co_y _ _).mul ((co_y _ _).comp continuous_inv)).sub (IsAdicContinuous₃.const 1)
theorem co_thetaNumeratorLift (j : Fin n) : IsAdicContinuous₃ (thetaNumeratorLift n b S j) :=
  (((co_e j).mul (IsAdicContinuous₃.prod _ fun i => (co_y i i).comp continuous_inv)).mul (co_thetaDenominatorLift j)).sub
    (((co_y _ _).mul ((co_y _ _).comp continuous_inv)).mul ((co_y _ _).mul ((co_y _ _).comp continuous_inv)))

variable {z} (h0 : I0 n b S ≤ z.ker) {j : Fin n}
include h0

theorem map_thetaDenominatorLift (g : F.G) : z.f (thetaDenominatorLift n b S j g) = cR z.pt j g - 1 := by
  have e : cR z.pt j g = z.pt.χ j.castSucc g * z.pt.χ j.succ g⁻¹ := by rw [χ_inv h0, cR, div_eq_mul_inv]
  rw [e]; simp [thetaDenominatorLift, GPt.χ, Point.pt]

theorem map_thetaNumeratorLift (g : F.G) (hg : cR z.pt j g ≠ 1) : z.f (thetaNumeratorLift n b S j g) = theta z.pt j g * (cR z.pt j g - 1) := by
  have e1 : cE z.pt j g = (z.pt.x g).e j * ∏ i : Fin (n + 1) with j.1 < i.1, z.pt.χ i g⁻¹ := by
    rw [Finset.prod_congr rfl fun i _ => χ_inv h0 i g, Finset.prod_inv_distrib, cE, minor_zero, div_eq_mul_inv]; rfl
  have e2 : cC z.pt j g = (z.pt.x g).y j.succ j.castSucc * z.pt.χ j.succ g⁻¹ := by rw [χ_inv h0, cC, div_eq_mul_inv]
  have e3 : cB z.pt j g = (z.pt.x g).y j.castSucc j.succ * z.pt.χ j.succ g⁻¹ := by rw [χ_inv h0, cB, div_eq_mul_inv]
  rw [theta, sub_mul, div_mul_cancel₀ _ (sub_ne_zero.2 hg), thetaNumeratorLift, map_sub, map_mul, map_thetaDenominatorLift h0, e1, e2, e3]
  simp [GPt.χ, Point.pt, map_prod]

omit h0

abbrev ClassGroupModPowers (S : F.Lev) : Type := S.LevelClassGroup ⧸ (powMonoidHom p : S.LevelClassGroup →* S.LevelClassGroup).range

theorem isClosed_pow (S : F.Lev) : IsClosed ((powMonoidHom p : S.LevelClassGroup →* S.LevelClassGroup).range : Set S.LevelClassGroup) := by
  rw [MonoidHom.coe_range]; exact (isCompact_range (continuous_pow p)).isClosed

instance finite_classGroupModPowers (S : F.Lev) : Finite (ClassGroupModPowers S) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (G := S.LevelClassGroup)
  let q : S.LevelClassGroup →* ClassGroupModPowers S := QuotientGroup.mk' _
  have hc : IsClosed ((powMonoidHom p : S.LevelClassGroup →* S.LevelClassGroup).range : Set S.LevelClassGroup) := isClosed_pow S
  let K : Subgroup (ClassGroupModPowers S) := Subgroup.closure (q '' (s : Set S.LevelClassGroup))
  have tor : ∀ x : K, x ^ p = 1 := fun x => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ x.1
    refine Subtype.ext ?_
    rw [SubmonoidClass.coe_pow, ← ha, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩
  have : Group.FG K := Group.closure_finite_fg _
  have : Finite K := CommGroup.finite_of_fg_isMulTorsion K fun x => isOfFinOrder_iff_pow_eq_one.2 ⟨p, (Fact.out : p.Prime).pos, tor x⟩
  have hK : IsClosed (q ⁻¹' (K : Set (ClassGroupModPowers S))) := (Set.toFinite (K : Set (ClassGroupModPowers S))).isClosed.preimage continuous_quot_mk
  have h : ∀ x, q x ∈ K := fun x => hK.closure_subset_iff.2 (fun a ha => (Subgroup.closure_le (K.comap q)).2 (fun c hc => Subgroup.subset_closure ⟨c, hc, rfl⟩) ha) (hs x)
  exact Finite.of_surjective (fun x : K => x.1) fun y =>
    (QuotientGroup.mk'_surjective _ y).elim fun x e => ⟨⟨y, e ▸ h x⟩, rfl⟩

def classModPthPowers (S : F.Lev) : F.G →* ClassGroupModPowers S := (QuotientGroup.mk' _).comp S.toCl.toMonoidHom

theorem isLocallyConstant_classModPthPowers (S : F.Lev) : IsLocallyConstant (classModPthPowers S) := by
  have := isClosed_pow S
  have : T1Space (ClassGroupModPowers S) := QuotientGroup.t1Space_iff.2 this
  exact fun s => (compl_compl s ▸ (Set.toFinite sᶜ).isClosed.isOpen_compl : IsOpen s).preimage (continuous_quot_mk.comp S.toCl.continuous)

end ArtinAllFieldsProofs.YUnit
