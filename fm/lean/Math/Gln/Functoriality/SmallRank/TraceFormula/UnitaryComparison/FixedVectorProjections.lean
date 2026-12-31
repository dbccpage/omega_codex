import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.LimitsOfContractions
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
section

open scoped Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Spec
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G H : Type} [Group G] [Group H]

def Uni (L : G →* (E →L[ℂ] E)) : Prop := ∀ g, star (L g) = L g⁻¹
def eU (L : G →* (E →L[ℂ] E)) (U : Subgroup G) : E →L[ℂ] E := pj fun k : U => L k - 1
section
variable {L : G →* (E →L[ℂ] E)} {U : Subgroup G}
theorem Uni.comp (h : Uni L) (i : H →* G) : Uni (L.comp i) := fun g => by simp [h (i g)]
theorem Uni.norm (h : Uni L) (g) : ‖L g‖ ≤ 1 := by
  have := CStarRing.norm_star_mul_self (x := L g)
  rw [h, ← map_mul, inv_mul_cancel, map_one] at this
  have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (L g)]
theorem e_fixed {k} (hk : k ∈ U) (v) : L k (eU L U v) = eU L U v :=
  sub_eq_zero.1 (apply_kernelProjection (S := fun k : U => L k - 1) v ⟨k, hk⟩)
theorem L_e {k} (hk : k ∈ U) : L k * eU L U = eU L U := ContinuousLinearMap.ext (e_fixed hk)
theorem e_star : star (eU L U) = eU L U := star_proj₂
theorem e_e : eU L U * eU L U = eU L U := proj_mul_proj₂
theorem e_L (h : Uni L) {k} (hk : k ∈ U) : eU L U * L k = eU L U := by
  simpa only [star_mul, e_star, h _, inv_inv] using congrArg star (L_e (L := L) (inv_mem hk))
theorem e_fix {v} (h : ∀ k ∈ U, L k v = v) : eU L U v = v := kernelProjection_eq_self fun k => sub_eq_zero.2 (h k k.2)
theorem e_mul {Y} (h : ∀ k ∈ U, L k * Y = Y) : eU L U * Y = Y :=
  ContinuousLinearMap.ext fun v => e_fix fun k hk => congrArg (· v) (h k hk)
theorem e_comm {B : E →L[ℂ] E} (h : ∀ k ∈ U, ∃ k' ∈ U, L k * B = B * L k')
    (h' : ∀ k ∈ U, ∃ k' ∈ U, L k * star B = star B * L k') : Commute B (eU L U) :=
  have t : ∀ B : E →L[ℂ] E, (∀ k ∈ U, ∃ k' ∈ U, L k * B = B * L k') →
      ∀ v, (∀ k : U, (L k - 1) v = 0) → ∀ k : U, (L k - 1) (B v) = 0 := fun B h v hv k => by
    obtain ⟨k', a, b⟩ := h k k.2
    have c : L k' v = v := sub_eq_zero.1 (hv ⟨k', a⟩)
    exact sub_eq_zero.2 ((congrArg (· v) b).trans (congrArg B c))
  commute_kernelProjection (t _ h) (t _ h')
theorem Uni.star_comm (h : Uni L) {B} {k} (c : Commute B (L k⁻¹)) : Commute (star B) (L k) := by
  simpa only [h _, inv_inv] using c.star_star
theorem e_comm' (h : Uni L) {B : E →L[ℂ] E} (c : ∀ k ∈ U, Commute B (L k)) : Commute B (eU L U) :=
  e_comm (fun k hk => ⟨k, hk, (c k hk).eq.symm⟩) fun k hk => ⟨k, hk, (h.star_comm (c _ (inv_mem hk))).eq.symm⟩
theorem fixedProjection_eq_doubleCosetAverage (h : Uni L) {g} (hf : (dc U g).Finite) {v} (hv : ∀ k ∈ U, L k v = v) :
    eU L U (L g v) = av U g fun x => L x v := by
  have r : ∀ u ∈ U, ∀ x, L (x * u) v = L x v := fun u hu x => by rw [map_mul]; exact congrArg _ (hv u hu)
  have a : eU L U (av U g fun x => L x v) = av U g fun x => L x v := e_fix fun k hk => by
    refine .trans ?_ (doubleCosetAverage_mul_left r hk); simpa using map_doubleCosetAverage hf (L k).toLinearMap fun x => L x v
  rw [← a, ← doubleCosetAverage_const hf (eU L U (L g v))]
  refine .trans (doubleCosetAverage_congr fun u hu u' hu' => ?_) (map_doubleCosetAverage hf (eU L U).toLinearMap _).symm
  rw [r _ hu', map_mul]
  exact (congrArg (· (L g v)) (e_L h hu)).symm
end

structure Loc (H : Type) [Group H] where
  G : Type
  [grp : Group G]
  i : G →* H
  p : H →* G
  pi : ∀ g, p (i g) = g
  comm : ∀ x g, p x = 1 → Commute x (i g)
attribute [instance] Loc.grp
variable {L : H →* (E →L[ℂ] E)} (l : Loc H) {J : Subgroup l.G}
variable (L) in
def Loc.e (J : Subgroup l.G) : E →L[ℂ] E := eU (L.comp l.i) J
variable (L) in
def Loc.T (J : Subgroup l.G) (g : l.G) : E →L[ℂ] E := l.e L J * L (l.i g) * l.e L J
theorem Loc.T_star (h : Uni L) (g) : star (l.T L J g) = l.T L J g⁻¹ := by
  simp [Loc.T, Loc.e, e_star, h _, mul_assoc]
theorem Loc.T_norm (h : Uni L) (g) : ‖l.T L J g‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀ norm_proj_le_one (norm_nonneg _) (h.norm _)))
    (norm_nonneg _) norm_proj_le_one)
theorem Loc.ce (h : Uni L) {B} (c : ∀ g, Commute B (L (l.i g))) : Commute B (l.e L J) :=
  e_comm' (h.comp _) fun k _ => c k
theorem Loc.cT (h : Uni L) {B} (c : ∀ g, Commute B (L (l.i g))) (g) : Commute B (l.T L J g) :=
  ((l.ce h c).mul_right (c g)).mul_right (l.ce h c)
theorem Loc.commute_of_biinvariant {X : E →L[ℂ] E} (h1 : ∀ c, l.p c = 1 → Commute (L c) X) (h2 : ∀ k ∈ J, L (l.i k) * X = X)
    (h3 : ∀ k ∈ J, X * L (l.i k) = X) {x} (hx : l.p x ∈ J) : Commute (L x) X := by
  rw [← mul_inv_cancel_left (l.i (l.p x)) x, map_mul]
  exact Commute.mul_left ((h2 _ hx).trans (h3 _ hx).symm) (h1 _ (by simp [l.pi]))
theorem Loc.L_e {k} (hk : k ∈ J) : L (l.i k) * l.e L J = l.e L J := Spec.L_e (L := L.comp l.i) hk
theorem Loc.e_L (h : Uni L) {k} (hk : k ∈ J) : l.e L J * L (l.i k) = l.e L J := Spec.e_L (h.comp l.i) hk
theorem Loc.commute_fixedProjection_of_mem (h : Uni L) {x} (hx : l.p x ∈ J) : Commute (L x) (l.e L J) :=
  l.commute_of_biinvariant (fun c hc => l.ce h fun g => (l.comm c g hc).map L) (fun _ => l.L_e) (fun _ => l.e_L h) hx
theorem Loc.commute_heckeOperator (h : Uni L) {x} (hx : l.p x ∈ J) (g) : Commute (L x) (l.T L J g) :=
  l.commute_of_biinvariant (fun c hc => l.cT h (fun g => (l.comm c g hc).map L) g)
    (fun k hk => by rw [Loc.T, ← mul_assoc, ← mul_assoc, l.L_e hk])
    (fun k hk => by rw [Loc.T, mul_assoc, l.e_L h hk]) hx
theorem Loc.T_eq (h : Uni L) (a : G →* H) {U : Subgroup G} (h1 : ∀ u ∈ U, l.p (a u) ∈ J)
    (h2 : ∀ k ∈ J, ∃ u ∈ U, a u = l.i k) (g) {v} (hv : ∀ u ∈ U, L (a u) v = v) :
    l.T L J g v = eU (L.comp a) U (L (l.i g) v) := by
  have b : l.e L J v = v := e_fix fun k hk => by
    obtain ⟨u, x, y⟩ := h2 k hk
    simpa [y] using hv u x
  have c : eU (L.comp a) U * l.e L J = eU (L.comp a) U := by
    have : l.e L J * eU (L.comp a) U = eU (L.comp a) U := e_mul fun k hk => by
      obtain ⟨u, x, y⟩ := h2 k hk
      simpa [y] using Spec.L_e (L := L.comp a) x
    simpa only [star_mul, Loc.e, e_star] using congrArg star this
  rw [← e_fix (L := L.comp a) (U := U) (v := l.T L J g v) fun u hu =>
    (congrArg (· v) (l.commute_heckeOperator h (h1 u hu) g).eq).trans (congrArg (l.T L J g) (hv u hu))]
  simp only [Loc.T, mul_apply_eq_comp, b]
  exact congrArg (· (L (l.i g) v)) c

section rep
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ G Y} {J K : Subgroup G}
structure IsAverage₂ (ρ : Representation ℂ G Y) (J : Subgroup G) (a : Module.End ℂ Y) : Prop where
  fix : ∀ k ∈ J, ∀ y, ρ k (a y) = a y
  map : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (D : Y →ₗ[ℂ] W) y z, (∀ k ∈ J, D (ρ k y) = z) → D (a y) = z
  right : ∀ k ∈ J, ∀ y, a (ρ k y) = a y
theorem IsAverage₂.eq {a} (h : IsAverage₂ ρ J a) {y} (hy : ∀ k ∈ J, ρ k y = y) : a y = y := h.map Y .id y y hy
theorem mem_span_averaged_products (hi : SymplecticTransfer.Irred ρ) {a b} (ha : IsAverage₂ ρ J a) (hb : IsAverage₂ ρ K b) (le : J ≤ K)
    [FiniteDimensional ℂ (LinearMap.range a)] {y₀} (h0 : y₀ ≠ 0) (hy : b y₀ = y₀) {lam : Y →ₗ[ℂ] ℂ}
    (hl : ∀ y, b y = lam y • y₀) :
    a ∈ Submodule.span ℂ {x | ∃ g g', x = a * ρ g * a * b * (a * ρ g' * a)} := by
  set S := Submodule.span ℂ {x | ∃ g g', x = a * ρ g * a * b * (a * ρ g' * a)}
  have ab : ∀ y, a (b y) = b y := fun y => ha.eq fun k hk => hb.fix k (le hk) y
  have ba : ∀ y, b (a y) = b y := fun y => ha.map Y b y _ fun k hk => hb.right k (le hk) y
  have aa : ∀ y, a (a y) = a y := fun y => ha.eq fun k hk => ha.fix k hk y
  set M := LinearMap.range a
  let a' := a.rangeRestrict
  have s1 : Submodule.span ℂ (Set.range fun g => ρ g y₀) = ⊤ := (hi.2 _ fun h ξ hξ => by
      refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (ρ h) _)).2 ?_ hξ)
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨h * g, by simp⟩).resolve_left fun e =>
    h0 ((Submodule.eq_bot_iff _).1 e _ (Submodule.subset_span ⟨1, by simp⟩))
  have s2 : Submodule.span ℂ (Set.range fun g => (lam ∘ₗ ρ g ∘ₗ M.subtype : M →ₗ[ℂ] ℂ)) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    by_contra! t
    rcases hi.2 (⨅ g, LinearMap.ker (lam ∘ₗ ρ g)) (fun h ξ hξ => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hξ ⊢
      exact fun g => by simpa using hξ (g * h)) with e | e
    · exact hz (Subtype.ext ((Submodule.eq_bot_iff _).1 e _ ((Submodule.mem_iInf _).2 fun g => t _ ⟨g, rfl⟩)))
    · have := (Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := y₀))) 1
      have h2 := hl y₀
      rw [hy, show lam y₀ = 0 by simpa using this, zero_smul] at h2
      exact h0 h2
  have key : ∀ (f : M →ₗ[ℂ] ℂ) (y : Y), (f ∘ₗ a').smulRight (a y) ∈ S := fun f y => by
    induction (s1.ge (Submodule.mem_top (x := y))) using Submodule.span_induction with
    | zero => simp
    | add x x' _ _ h h' => convert add_mem h h' using 1; ext; simp
    | smul c x _ h => convert S.smul_mem c h using 1; ext; simp [smul_comm c]
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      induction (s2.ge (Submodule.mem_top (x := f))) using Submodule.span_induction with
      | zero => convert S.zero_mem; ext; simp
      | add x x' _ _ h h' => convert add_mem h h' using 1; ext; simp [add_smul]
      | smul c x _ h => convert S.smul_mem c h using 1; ext; simp [mul_smul]
      | mem x hx =>
        obtain ⟨g', rfl⟩ := hx
        refine Submodule.subset_span ⟨g, g', LinearMap.ext fun v => ?_⟩
        simp only [Module.End.mul_apply, ab, ba]
        simp [hl, a']
  let e := Module.finBasis ℂ M
  convert S.sum_mem fun i (_ : i ∈ Finset.univ) => key (e.coord i) (e i)
  ext v
  have : ∀ i, a (e i) = e i := fun i => by obtain ⟨y, hy⟩ := (e i).2; rw [← hy, aa]
  have t := congrArg M.subtype (e.sum_repr (a' v))
  rw [map_sum] at t
  simp only [LinearMap.sum_apply, this]
  exact t.symm
end rep
end UnitaryTraceComparison.Spec
end
end
section

open scoped Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Spec
variable {H : Type} [Group H] [TopologicalSpace H] (π : LocalHarmonicAnalysis.UnitaryContinuousRep H)
def UnitaryActionHom : H →* (π.E →L[ℂ] π.E) where
  toFun := π.L
  map_one' := ContinuousLinearMap.ext π.one
  map_mul' g h := ContinuousLinearMap.ext (π.mul g h)
theorem LH_apply_eq_rho (g v) : UnitaryActionHom π g v = π.ρ g v := rfl
theorem uni_LH : Uni (UnitaryActionHom π) := fun g =>
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => by
    simpa only [inv_inv, LH_apply_eq_rho] using π.adj g⁻¹ x y).symm
def HeckeOperatorSubScalar (l : ℕ → Loc H) (Jl : ∀ i, Subgroup (l i).G) (g : ∀ i, (l i).G) (ξ : ℕ → ℂ) (i : ℕ) : π.E →L[ℂ] π.E :=
  (l i).T (UnitaryActionHom π) (Jl i) (g i) - ξ i • 1
variable {π} {l : ℕ → Loc H} {Jl : ∀ i, Subgroup (l i).G} {g : ∀ i, (l i).G} {ξ : ℕ → ℂ}
theorem commute_unitaryActionHom_of_mem_level {x} (hx : ∀ i, (l i).p x ∈ Jl i) (i) : Commute (UnitaryActionHom π x) (HeckeOperatorSubScalar π l Jl g ξ i) :=
  ((l i).commute_heckeOperator (uni_LH π) (hx i) _).sub_right ((Commute.one_right _).smul_right _)
theorem P_L {x} (hx : ∀ i, (l i).p x ∈ Jl i) : Commute (UnitaryActionHom π x) (pj (HeckeOperatorSubScalar π l Jl g ξ)) :=
  commute_proj_of_commute_star (commute_unitaryActionHom_of_mem_level hx) fun i => by
    rw [uni_LH π]; exact commute_unitaryActionHom_of_mem_level (fun i => by simpa using hx i) i
theorem P_comm {B} (h : ∀ i x, Commute B (UnitaryActionHom π ((l i).i x))) : Commute B (pj (HeckeOperatorSubScalar π l Jl g ξ)) :=
  have k : ∀ B, (∀ i x, Commute B (UnitaryActionHom π ((l i).i x))) → ∀ i, Commute B (HeckeOperatorSubScalar π l Jl g ξ i) := fun _ h i =>
    ((l i).cT (uni_LH π) (h i) _).sub_right ((Commute.one_right _).smul_right _)
  commute_proj_of_commute_star (k _ h) (k _ fun i x => (uni_LH π).star_comm (map_inv (l i).i x ▸ h i x⁻¹))

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l₀ : Loc H} (ρ : Representation ℂ l₀.G Y)
def Eqv (j : Y →ₗ[ℂ] π.E) : Prop := ∀ g y, j (ρ g y) = UnitaryActionHom π (l₀.i g) (j y)
def Rel (x : Module.End ℂ Y) (X : π.E →L[ℂ] π.E) : Prop :=
  (∀ c, l₀.p c = 1 → Commute (UnitaryActionHom π c) X) ∧ ∀ j, Eqv ρ j → ∀ y, X (j y) = j (x y)
variable {ρ}
theorem Rel.mul {x x' X X'} (h : Rel (π := π) ρ x X) (h' : Rel ρ x' X') : Rel ρ (x * x') (X * X') :=
  ⟨fun c hc => (h.1 c hc).mul_right (h'.1 c hc), fun j hj y => by simp [h.2 j hj, h'.2 j hj]⟩
theorem Rel.add {x x' X X'} (h : Rel (π := π) ρ x X) (h' : Rel ρ x' X') : Rel ρ (x + x') (X + X') :=
  ⟨fun c hc => (h.1 c hc).add_right (h'.1 c hc), fun j hj y => by simp [h.2 j hj, h'.2 j hj]⟩
theorem Rel.smul {x X} (h : Rel (π := π) ρ x X) (a : ℂ) : Rel ρ (a • x) (a • X) :=
  ⟨fun c hc => (h.1 c hc).smul_right a, fun j hj y => by simp [h.2 j hj]⟩
theorem rel_L (g) : Rel ρ (ρ g) (UnitaryActionHom π (l₀.i g)) :=
  ⟨fun c hc => (l₀.comm c g hc).map _, fun _ hj y => (hj g y).symm⟩
theorem rel_e {J a} (h : IsAverage₂ ρ J a) : Rel ρ a (l₀.e (UnitaryActionHom π) J) :=
  ⟨fun c hc => l₀.commute_fixedProjection_of_mem (uni_LH π) (hc ▸ one_mem _), fun j hj y => by
    have := h.map _ ((l₀.e (UnitaryActionHom π) J).toLinearMap ∘ₗ j) y (l₀.e (UnitaryActionHom π) J (j y)) fun k hk => by
      simp only [LinearMap.comp_apply, hj k]
      exact congrArg (· (j y)) (l₀.e_L (uni_LH π) hk)
    rw [← this]
    exact e_fix fun k hk => (hj k _).symm.trans (congrArg j (h.fix k hk y))⟩
theorem rel_T {J a} (h : IsAverage₂ ρ J a) (g) : Rel ρ (a * ρ g * a) (l₀.T (UnitaryActionHom π) J g) :=
  ((rel_e h).mul (rel_L g)).mul (rel_e h)
theorem kill (hd : ∀ W, π.IsClosedInvariant W → W ≠ ⊥ → ∃ V ≤ W, π.IrrSub V) {Q : π.E →L[ℂ] π.E}
    (hQ : ∀ B, (∀ x, Commute B (UnitaryActionHom π x)) → Commute B Q)
    (iso : ∀ V, π.IrrSub V → ∀ u, Q u ∈ V → Q u ≠ 0 → ∃ j, j ≠ 0 ∧ (∀ y, j y ∈ V) ∧ Eqv (π := π) ρ j)
    {x X X'} (h : Rel ρ x X) (h' : Rel ρ x X') : X * Q = X' * Q := by
  let N := X - X'
  let W := kerS fun h : H => N * Q * UnitaryActionHom π h
  have ci : π.IsClosedInvariant W := ⟨kerS_closed _, fun g v hv => mem_kerS.2 fun h => by
    simpa only [map_mul, mul_apply_eq_comp, LH_apply_eq_rho, π.mul] using mem_kerS.1 hv (h * g)⟩
  by_cases e : Wᗮ = ⊥
  · have := ci.hop
    rw [Submodule.orthogonal_eq_bot_iff] at e
    rw [← sub_eq_zero, ← sub_mul]
    exact ContinuousLinearMap.ext fun v => by simpa [N] using mem_kerS.1 (e.ge (Submodule.mem_top (x := v))) 1
  obtain ⟨V, le, hV⟩ := hd _ ci.orth e
  have := hV.1.hop
  have c := hQ V.starProjection fun x => ContinuousLinearMap.ext (hV.1.proj x)
  have k : ∀ u ∈ V, N (Q u) = 0 := fun u hu => by
    have m : Q u ∈ V := by
      rw [← Submodule.starProjection_eq_self_iff] at hu ⊢
      exact (congrArg (· u) c.eq).trans (congrArg Q hu)
    by_contra ne
    obtain ⟨j, j0, jV, hj⟩ := iso V hV u m fun t => ne (by rw [t, map_zero])
    let W' := kerS fun h : H => N * UnitaryActionHom π h
    have ci' : π.IsClosedInvariant W' := ⟨kerS_closed _, fun g v hv => mem_kerS.2 fun h => by
      simpa only [map_mul, mul_apply_eq_comp, LH_apply_eq_rho, π.mul] using mem_kerS.1 hv (h * g)⟩
    have jW : ∀ y, j y ∈ W' := fun y => mem_kerS.2 fun z => by
      have a : l₀.p (z * (l₀.i (l₀.p z))⁻¹) = 1 := by simp [l₀.pi]
      rw [← inv_mul_cancel_right z (l₀.i (l₀.p z)), mul_assoc z, inv_mul_cancel, mul_one,
        ← inv_mul_cancel_right z (l₀.i (l₀.p z)), map_mul, ← mul_assoc, ← ((h.1 _ a).sub_right (h'.1 _ a)).eq]
      simp only [mul_apply_eq_comp, ← hj _ y, sub_apply, h.2 j hj, h'.2 j hj, sub_self, map_zero]
    rcases hV.2.2 (V ⊓ W') inf_le_left (hV.1.inf ci') with t | t
    · exact j0 (LinearMap.ext fun y => (Submodule.eq_bot_iff _).1 t _ ⟨jV y, jW y⟩)
    · exact ne (by simpa using mem_kerS.1 (t.ge m).2 1)
  refine (hV.2.1 ((Submodule.eq_bot_iff _).2 fun v hv => ?_)).elim
  exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 (le hv) v
    (mem_kerS.2 fun h => k _ (hV.1.2 h v hv)))

theorem core (hd : ∀ W, π.IsClosedInvariant W → W ≠ ⊥ → ∃ V ≤ W, π.IrrSub V) {J K : Subgroup l₀.G} {JH : Subgroup H}
    (θ : H ≃* H) (θ₀ : l₀.G → l₀.G) {I R : π.E →L[ℂ] π.E} {τ : (π.E →L[ℂ] π.E) →ₗ[ℂ] ℂ}
    (II : I * I = 1) (sI : star I = I) (IL : ∀ x, I * UnitaryActionHom π x = UnitaryActionHom π (θ x) * I) (θθ : ∀ x, θ (θ x) = x)
    (cyc : ∀ M Q, M * R = R * M → τ (Q * M) = τ (M * Q)) (dep : ∀ Q Q', Q * R = Q' * R → τ Q = τ Q')
    (hR : ∀ B, (∀ x, (∀ i, (l i).p x ∈ Jl i) → l₀.p x ∈ J → Commute (UnitaryActionHom π x) B) → Commute B R)
    (hJR : ∀ j ∈ JH, UnitaryActionHom π j * R = R) (h1 : ∀ i x, (l i).p (l₀.i x) = 1)
    (h2 : ∀ i j x, (l i).p (θ ((l j).i x)) = 1) (h3 : ∀ x, θ (l₀.i x) = l₀.i (θ₀ x))
    (θJ : ∀ x ∈ J, θ₀ x ∈ J) (θK : ∀ x ∈ K, θ₀ x ∈ K) (le : J ≤ K)
    (h4 : ∀ j ∈ JH, (∀ i, (l i).p j ∈ Jl i) ∧ l₀.p j ∈ J ∧ θ j ∈ JH) (h5 : ∀ k ∈ J, l₀.i k ∈ JH)
    (hi : SymplecticTransfer.Irred ρ) {a b} (ha : IsAverage₂ ρ J a) (hb : IsAverage₂ ρ K b) [FiniteDimensional ℂ (LinearMap.range a)]
    {y₀} (h0 : y₀ ≠ 0) (hy : b y₀ = y₀) {lam : Y →ₗ[ℂ] ℂ} (hl : ∀ y, b y = lam y • y₀)
    (iso : ∀ V, π.IrrSub V → ∀ v ∈ V, v ≠ 0 → (∀ j ∈ JH, UnitaryActionHom π j v = v) → (∀ i, HeckeOperatorSubScalar π l Jl g ξ i v = 0) →
      (∀ i, HeckeOperatorSubScalar π l Jl g ξ i (I v) = 0) → ∃ j, j ≠ 0 ∧ (∀ y, j y ∈ V) ∧ Eqv (π := π) ρ j)
    (hz : τ (I * pj (HeckeOperatorSubScalar π l Jl g ξ) * l₀.e (UnitaryActionHom π) K) = 0) : τ (I * pj (HeckeOperatorSubScalar π l Jl g ξ)) = 0 := by
  have u := uni_LH π
  set P := pj (HeckeOperatorSubScalar π l Jl g ξ) with hP
  set e := l₀.e (UnitaryActionHom π) K
  set eJ := eU (UnitaryActionHom π) JH
  have LI : ∀ x, UnitaryActionHom π x * I = I * UnitaryActionHom π (θ x) := fun x => by rw [IL, θθ]
  have II' : ∀ X, I * (I * X) = X := fun X => by rw [← mul_assoc, II, one_mul]
  have cj : ∀ {X x}, Commute X (UnitaryActionHom π (θ x)) → Commute (I * X * I) (UnitaryActionHom π x) := fun {X x} h => by
    rw [Commute, SemiconjBy, mul_assoc, IL, ← mul_assoc, mul_assoc I, h.eq, ← mul_assoc, ← LI, mul_assoc, mul_assoc,
      mul_assoc]
  have cj' : ∀ {X X'}, Commute (I * X * I) X' → Commute X (I * X' * I) := fun {X X'} h => by
    simpa only [Commute, SemiconjBy, mul_assoc, II', II, mul_one] using congrArg (fun z => I * z * I) h.eq
  have PP' : Commute (I * P * I) P := P_comm fun i x => cj (P_L fun j => by rw [h2]; exact one_mem _).symm
  have P0 : ∀ x, Commute P (UnitaryActionHom π (l₀.i x)) := fun x => (P_L fun j => by rw [h1]; exact one_mem _).symm
  have P0' : ∀ x, Commute (I * P * I) (UnitaryActionHom π (l₀.i x)) := fun x => cj (h3 x ▸ P0 _)
  have PJ : Commute P eJ := e_comm' u fun k hk => (P_L (h4 k hk).1).symm
  have PJ' : Commute (I * P * I) eJ := e_comm' u fun k hk => cj (P_L (h4 _ (h4 k hk).2.2).1).symm
  have Ie : ∀ J : Subgroup l₀.G, (∀ x ∈ J, θ₀ x ∈ J) → Commute I (l₀.e (UnitaryActionHom π) J) := fun J h =>
    have t : ∀ k ∈ J, ∃ k' ∈ J, (UnitaryActionHom π).comp l₀.i k * I = I * (UnitaryActionHom π).comp l₀.i k' := fun k hk =>
      ⟨_, h k hk, by simpa [h3] using LI (l₀.i k)⟩
    e_comm t (sI.symm ▸ t)
  have IT : ∀ x, l₀.T (UnitaryActionHom π) J x * I = I * l₀.T (UnitaryActionHom π) J (θ₀ x) := fun x => by
    rw [Loc.T, Loc.T, mul_assoc, ← (Ie J θJ).eq, ← mul_assoc, mul_assoc _ _ I, LI, h3, ← mul_assoc,
      ← (Ie J θJ).eq, mul_assoc, mul_assoc, mul_assoc]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = I * P * I * P * eJ := ⟨_, rfl⟩
  have PP : P * P = P := proj_mul_proj₂
  have PR : Commute P R := hR _ fun x h _ => P_L h
  have eR : Commute e R := hR _ fun x _ h => l₀.commute_fixedProjection_of_mem u (le h)
  have TR : ∀ x, Commute (l₀.T (UnitaryActionHom π) J x) R := fun x => hR _ fun _ _ h => l₀.commute_heckeOperator u h x
  have Qe : Commute Q e := hQ ▸ ((l₀.ce u P0').mul_left (l₀.ce u P0)).mul_left
    (e_comm' u fun k hk => (l₀.commute_fixedProjection_of_mem u (le (h4 k hk).2.1)).symm).symm
  have QT : ∀ x, Commute Q (l₀.T (UnitaryActionHom π) J x) := fun x => hQ ▸ ((l₀.cT u P0' x).mul_left (l₀.cT u P0 x)).mul_left
    (e_comm' u fun k hk => (l₀.commute_heckeOperator u (h4 k hk).2.1 x).symm).symm
  have red : ∀ X, Commute X R → Commute P X → τ (I * P * X) = τ (I * Q * X) := fun X h h' => by
    have : I * P * X = I * P * X * P := by rw [mul_assoc _ X, ← h'.eq, ← mul_assoc, mul_assoc I P P, PP]
    rw [this, cyc _ _ PR.eq]
    refine dep _ _ ?_
    simp only [hQ, mul_assoc, II', h.eq]
    rw [← mul_assoc eJ, e_mul hJR]
  have kl : ∀ {x X X'}, Rel ρ x X → Rel ρ x X' → X * Q = X' * Q := kill hd
    (fun B h => hQ ▸ ((cj' (P_comm fun _ _ => cj (h _))).mul_right (P_comm fun _ _ => h _)).mul_right
      (e_comm' u fun _ _ => h _))
    fun V hV v m ne => iso V hV _ m ne (fun j hj => by
      rw [hQ, (PJ'.mul_left PJ).eq]; exact e_fixed hj _)
      (fun i => by rw [hQ, PP'.eq, mul_assoc]; exact apply_kernelProjection _ i)
      fun i => by
        have : I * Q = P * (I * P * eJ) := by simp only [hQ, mul_assoc, II']
        rw [← mul_apply_eq_comp I, this]; exact apply_kernelProjection (S := HeckeOperatorSubScalar π l Jl g ξ) _ i
  have z1 : τ (I * Q * e) = 0 := by rw [← red e eR (l₀.ce u P0), hz]
  have z2 : ∀ x x', τ (I * Q * (l₀.T (UnitaryActionHom π) J x * e * l₀.T (UnitaryActionHom π) J x')) = 0 := fun x x' => by
    set T := l₀.T (UnitaryActionHom π) J
    have r := ((rel_e (π := π) hb).mul ((rel_T ha (θ₀ x')).mul (rel_T ha x))).mul (rel_e hb)
    have : b * (a * ρ (θ₀ x') * a * (a * ρ x * a)) * b = lam ((a * ρ (θ₀ x') * a * (a * ρ x * a)) y₀) • b := by
      ext y
      rw [Module.End.mul_apply, Module.End.mul_apply, hl y, map_smul, map_smul, hl, LinearMap.smul_apply, hl y,
        smul_comm]
    have k := kl (this ▸ r) ((rel_e hb).smul _)
    have ee : e * e = e := e_e
    calc _ = τ (I * Q * T x * e * e * T x') := by simp only [mul_assoc _ e e, ee]; simp only [mul_assoc]
      _ = τ (e * (T x' * (I * Q * T x * e))) := by
        rw [mul_assoc _ e (T x'), cyc _ _ (eR.mul_left (TR x')).eq, mul_assoc]
      _ = τ (I * (e * (T (θ₀ x') * T x) * e * Q)) := by
        congr 1
        have a1 : e * I = I * e := (Ie K θK).eq.symm
        have a2 : Q * (T x * e) = T x * e * Q := ((QT x).mul_right Qe).eq
        simp only [mul_assoc]
        rw [← mul_assoc (T x'), IT, a2, mul_assoc I, ← mul_assoc e I, a1]
        simp only [mul_assoc]
      _ = 0 := by rw [k, smul_mul_assoc, mul_smul_comm, map_smul, ← Qe.eq, ← mul_assoc I Q, z1, smul_zero]
  have : ∀ x ∈ Submodule.span ℂ {x | ∃ g g', x = a * ρ g * a * b * (a * ρ g' * a)},
      ∃ X, Rel ρ x X ∧ Commute Q X ∧ τ (I * Q * X) = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | zero => exact ⟨_, by simpa using (rel_e (π := π) hb).smul 0, Commute.zero_right _, by simp⟩
    | add _ _ _ _ h h' =>
      obtain ⟨X, p, q, r⟩ := h
      obtain ⟨X', p', q', r'⟩ := h'
      exact ⟨_, p.add p', q.add_right q', by rw [mul_add, map_add, r, r', add_zero]⟩
    | smul c _ _ h =>
      obtain ⟨X, p, q, r⟩ := h
      exact ⟨_, p.smul c, q.smul_right c, by rw [mul_smul_comm, map_smul, r, smul_zero]⟩
    | mem x hx =>
      obtain ⟨x, x', rfl⟩ := hx
      exact ⟨_, ((rel_T ha x).mul (rel_e hb)).mul (rel_T ha x'), ((QT x).mul_right Qe).mul_right (QT x'), z2 x x'⟩
  obtain ⟨X, p, q, r⟩ := this a (mem_span_averaged_products hi ha hb le h0 hy hl)
  have QJ : Commute Q (l₀.e (UnitaryActionHom π) J) := hQ ▸ ((l₀.ce u P0').mul_left (l₀.ce u P0)).mul_left
    (e_comm' u fun k hk => (l₀.commute_fixedProjection_of_mem u (h4 k hk).2.1).symm).symm
  rw [mul_assoc, q.eq, kl p (rel_e ha), ← QJ.eq, ← mul_assoc] at r
  rw [← mul_one (I * P), red 1 (Commute.one_left _) (Commute.one_right _), ← r]
  refine dep _ _ ?_
  rw [mul_one, mul_assoc (I * Q) _ R, show l₀.e (UnitaryActionHom π) J * R = R from e_mul fun k hk => hJR _ (h5 k hk)]
end UnitaryTraceComparison.Spec
end
end
section

open scoped Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Spec
open SymplecticTransfer LocalHarmonicAnalysis EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}

theorem bump (μ : Measure H) [μ.IsHaarMeasure] {U : Set H} (hU : U ∈ 𝓝 1) : ∃ α : H → ℝ, Continuous α ∧
    HasCompactSupport α ∧ Function.support α ⊆ U ∧ (∀ x, 0 ≤ α x) ∧ ∫ x, α x ∂μ = 1 := by
  obtain ⟨V, hV, hVo, h1⟩ := mem_nhds_iff.1 hU
  obtain ⟨a, a1, a0, as, ar⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : H)))
    hVo.isClosed_compl (by simpa using h1)
  have ip : 0 < ∫ x, a x ∂μ := a.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero as
    (fun x => (ar x).1) (x := 1) (by rw [a1 rfl]; simp)
  refine ⟨fun x => (∫ x, a x ∂μ)⁻¹ * a x, by fun_prop, as.mul_left, fun x hx => hV (not_not.1 fun h => hx ?_),
    fun x => mul_nonneg (inv_nonneg.2 ip.le) (ar x).1, by rw [integral_const_mul, inv_mul_cancel₀ ip.ne']⟩
  simp [a0 h]
theorem smoother (hD : IsFundamentalDomain Γ D μ) (hc : ∃ Q, IsCompact Q ∧ D ⊆ Q) : Smoother Γ 𝒩 μ D := fun U hU => by
  obtain ⟨α, ac, as, aU, a0, a1⟩ := bump μ hU
  refine ⟨α, ac, as, aU, a0, a1, fun φ hφ => ?_⟩
  obtain ⟨Q, hQ, le⟩ := hc
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hφ.1.continuousOn
  have ae : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M := hD.ae_covers.mono fun x ⟨γ, h⟩ => by
    rw [← hφ.2.1 γ γ.2 x]; exact hM _ (le h)
  have al : ∀ x, ‖φ x‖ ≤ M := fun x => by
    have o : IsOpen {x | M < ‖φ x‖} := isOpen_lt continuous_const hφ.1.norm
    have := (o.measure_eq_zero_iff μ).1 (by simpa [ae_iff] using ae)
    exact not_lt.1 fun h => (this.le h :)
  refine ⟨∫ x, α x * M ∂μ, fun g => norm_integral_le_of_norm_le
    ((ac.integrable_of_hasCompactSupport as).mul_const M) (.of_forall fun x => ?_)⟩
  rw [norm_mul, Complex.norm_of_nonneg (a0 x)]
  exact mul_le_mul_of_nonneg_left (al _) (a0 x)
theorem exists_smooth_vector_mem_ne_zero (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
    (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) {Z : Submodule ℂ (HS hσ)} (hZ : IsClosed (Z : Set (HS hσ)))
    {U : Set H} (hU : U ∈ 𝓝 1) {w} (hi : ∀ g ∈ U, π0 hσ g w ∈ Z) (hne : w ≠ 0) :
    ∃ φ, jH hσ φ ∈ Z ∧ φ ≠ 0 := by
  have wp : 0 < ‖w‖ := norm_pos_iff.2 hne
  obtain ⟨a, ac0, as, aU, a0, a1⟩ := bump μ (inter_mem hU (π0_near hσ hD w (‖w‖ / 2) (by positivity)))
  have ac : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp ac0
  have as' : HasCompactSupport fun x => (a x : ℂ) := as.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  obtain ⟨m, e⟩ := ev_mem hσ hD hΓ ac as' w
  have : CompleteSpace Z := hZ.completeSpace_coe
  refine ⟨⟨_, m⟩, ?_, fun z => ?_⟩
  · rw [e, ← Z.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro u hu
    refine (integral_inner (integrable_smul_rep_apply hσ hD μ continuous_id ac as' w) u).symm.trans
      (integral_eq_zero_of_ae (.of_forall fun x => ?_))
    by_cases h : a x = 0
    · simp [h]
    · simp only [inner_smul_right, id, (Submodule.mem_orthogonal' _ _).1 hu _ (hi _ (aU h).1), mul_zero, Pi.zero_apply]
  · have z2 : ∫ x, (a x : ℂ) • π0 hσ (id x) w ∂μ = 0 := e.symm.trans (by rw [z, map_zero])
    have := norm_integral_smul_rep_sub_smul_le hσ hD μ continuous_id ac0 as a0 (v := w) (δ := ‖w‖ / 2) fun x hx => (aU hx).2
    rw [z2, a1] at this
    simp at this
    linarith

variable (π : UnitaryContinuousRep H) {φ : H → ℂ}
theorem op_comm (hφ : Integrable φ μ) {B : π.E →L[ℂ] π.E} (h : ∀ x, φ x ≠ 0 → Commute (UnitaryActionHom π x) B) :
    Commute B (π.op μ hφ) := ContinuousLinearMap.ext fun v => by
  refine (B.integral_comp_comm (π.op_int hφ v)).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
  by_cases e : φ x = 0
  · simp [e]
  · simp only [map_smul]
    exact congrArg _ (congrArg (· v) (h x e).eq).symm
def lt (g : H) : (H → ℂ) →ₗ[ℂ] H → ℂ := LinearMap.funLeft ℂ ℂ fun y => g⁻¹ * y
theorem lt_apply (g : H) (φ y) : lt g φ y = φ (g⁻¹ * y) := rfl
theorem L_int (hφ : Integrable φ μ) (g v) :
    UnitaryActionHom π g (∫ x, φ x • π.ρ x v ∂μ) = ∫ x, lt g φ x • π.ρ x v ∂μ := by
  rw [← (UnitaryActionHom π g).integral_comp_comm (π.op_int hφ v), ← integral_mul_left_eq_self (fun x => lt g φ x • π.ρ x v) g]
  simp only [lt_apply, inv_mul_cancel_left, map_smul, π.mul]
  rfl
variable (μ) {X Δ : Type} [MeasurableSpace X] (ν : Measure X) (κ : X → Δ → H) (R I : π.E →L[ℂ] π.E)
  (τ : (π.E →L[ℂ] π.E) →ₗ[ℂ] ℂ)
def KernelTracePairs : Submodule ℂ ((H → ℂ) × (π.E →L[ℂ] π.E)) where
  carrier := {p | Integrable p.1 μ ∧ (∀ v, p.2 v = ∫ x, p.1 x • π.ρ x v ∂μ) ∧
    (∀ g, (∀ᵐ x ∂ν, Summable fun δ => p.1 (g⁻¹ * κ x δ)) ∧ Integrable (fun x => ∑' δ, p.1 (g⁻¹ * κ x δ)) ν) ∧
    ∃ Y, p.2 = Y * R ∧ ∀ g, τ (I * UnitaryActionHom π g * Y) = ∫ x, ∑' δ, p.1 (g⁻¹ * κ x δ) ∂ν}
  zero_mem' := ⟨integrable_zero _ _ _, by simp, by simp [summable_zero], 0, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨a, b, c, Y, d, e⟩ ⟨a', b', c', Y', d', e'⟩
    have t : ∀ g, (fun x => ∑' δ, (p + q).1 (g⁻¹ * κ x δ)) =ᵐ[ν]
        fun x => ∑' δ, p.1 (g⁻¹ * κ x δ) + ∑' δ, q.1 (g⁻¹ * κ x δ) := fun g => by
      filter_upwards [(c g).1, (c' g).1] with x h h' using h.tsum_add h'
    refine ⟨a.add a', fun v => ?_, fun g => ⟨?_, ((c g).2.add (c' g).2).congr (t g).symm⟩, Y + Y',
      by rw [add_mul, ← d, ← d']; rfl, fun g => ?_⟩
    · simp only [Prod.snd_add, Prod.fst_add, add_apply, Pi.add_apply, add_smul, b, b']
      exact (integral_add (π.op_int a v) (π.op_int a' v)).symm
    · filter_upwards [(c g).1, (c' g).1] with x h h' using h.add h'
    · rw [integral_congr_ae (t g), integral_add (c g).2 (c' g).2, mul_add, map_add, e, e']
  smul_mem' := by
    rintro z p ⟨a, b, c, Y, d, e⟩
    refine ⟨a.smul z, fun v => ?_, fun g => ⟨(c g).1.mono fun x h => h.mul_left z, ?_⟩, z • Y,
      by rw [smul_mul_assoc, ← d]; rfl, fun g => ?_⟩
    · simp [b, mul_smul, integral_smul]
    · simpa [tsum_mul_left] using (c g).2.const_mul z
    · simp [tsum_mul_left, integral_const_mul, e]
variable {π μ ν κ R I τ}
theorem lt_mem_MS {ψ Y} (h : (ψ, Y) ∈ KernelTracePairs μ π ν κ R I τ) (g) : (lt g ψ, UnitaryActionHom π g * Y) ∈ KernelTracePairs μ π ν κ R I τ := by
  obtain ⟨a, b, c, Y', d, e⟩ := h
  refine ⟨a.comp_mul_left g⁻¹, fun v => ?_, fun g' => ?_, UnitaryActionHom π g * Y', by rw [mul_assoc, ← d], fun g' => ?_⟩
  · exact (congrArg (UnitaryActionHom π g) (b v)).trans (L_int π a g v)
  · simpa only [lt_apply, mul_inv_rev, mul_assoc] using c (g' * g)
  · simpa only [lt_apply, mul_inv_rev, mul_assoc, map_mul] using e (g' * g)
theorem LH_mul_eq_of_mem_MS_of_invariant {ψ Y} (h : (ψ, Y) ∈ KernelTracePairs μ π ν κ R I τ) {g} (e : lt g ψ = ψ) : UnitaryActionHom π g * Y = Y :=
  ContinuousLinearMap.ext fun v => ((lt_mem_MS h g).2.1 v).trans (by rw [e]; exact (h.2.1 v).symm)
theorem integral_tsum_eq_tau_of_mem_MS (dep : ∀ Q Q', Q * R = Q' * R → τ Q = τ Q') {ψ Y} (h : (ψ, Y * R) ∈ KernelTracePairs μ π ν κ R I τ) :
    ∫ x, ∑' δ, ψ (κ x δ) ∂ν = τ (I * Y) := by
  obtain ⟨-, -, -, Y', d, e⟩ := h
  have := e 1
  simp only [inv_one, one_mul, map_one, mul_one] at this
  rw [← this]
  exact dep _ _ (by rw [mul_assoc, mul_assoc, ← d])
theorem average_mem_MS {G : Type} [Group G] (a : G →* H) {U : Subgroup G} {y} (hf : (dc U y).Finite) {ψ Y}
    (h : (ψ, Y) ∈ KernelTracePairs μ π ν κ R I τ) (hU : ∀ u ∈ U, lt (a u) ψ = ψ) :
    (fun x => av U y fun b => ψ ((a b)⁻¹ * x), eU ((UnitaryActionHom π).comp a) U * UnitaryActionHom π (a y) * Y) ∈ KernelTracePairs μ π ν κ R I τ := by
  refine (congrArg (· ∈ KernelTracePairs μ π ν κ R I τ) ?_).mpr (doubleCosetAverage_mem (g := y) hf fun b => lt_mem_MS h (a b))
  refine Prod.ext (funext fun x => ?_) (ContinuousLinearMap.ext fun v => ?_)
  · exact (map_doubleCosetAverage hf ((LinearMap.proj x : (H → ℂ) →ₗ[ℂ] ℂ).comp (LinearMap.fst ℂ _ (π.E →L[ℂ] π.E))) fun b => (lt (a b) ψ, UnitaryActionHom π (a b) * Y)).symm
  · refine .trans (fixedProjection_eq_doubleCosetAverage ((uni_LH π).comp a) hf fun u hu => congrArg (· v) (LH_mul_eq_of_mem_MS_of_invariant h (hU u hu))) ?_
    exact (map_doubleCosetAverage hf ((ContinuousLinearMap.apply ℂ π.E v).toLinearMap.comp (LinearMap.snd ℂ (H → ℂ) (π.E →L[ℂ] π.E)))
      fun b => (lt (a b) ψ, UnitaryActionHom π (a b) * Y)).symm
theorem hecke_operator_mem_MS {G : Type} [Group G] (a : G →* H) {U : Subgroup G} {y} (hf : (dc U y).Finite) {ψ Y}
    (h : (ψ, Y) ∈ KernelTracePairs μ π ν κ R I τ) (hU : ∀ u ∈ U, lt (a u) ψ = ψ) (l : Loc H) {J : Subgroup l.G}
    (h1 : ∀ u ∈ U, l.p (a u) ∈ J) (h2 : ∀ k ∈ J, ∃ u ∈ U, a u = l.i k) {g} (e : a y = l.i g) {ψ'}
    (e' : ∀ x, ψ' x = av U y fun b => ψ ((a b)⁻¹ * x)) : (ψ', l.T (UnitaryActionHom π) J g * Y) ∈ KernelTracePairs μ π ν κ R I τ := by
  have k := average_mem_MS a hf h hU
  rw [← funext e', e] at k
  refine (congrArg (fun z => (ψ', z) ∈ KernelTracePairs μ π ν κ R I τ) (ContinuousLinearMap.ext fun v => ?_)).mpr k
  exact l.T_eq (uni_LH π) a h1 h2 g fun u hu => congrArg (· v) (LH_mul_eq_of_mem_MS_of_invariant h (hU u hu))
end UnitaryTraceComparison.Spec
end
end
section

open scoped Topology Classical ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Vec
open Spec
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : Type} [Group H] {L : H →* (E →L[ℂ] E)}
def Irr (L : H →* (E →L[ℂ] E)) : Prop :=
  ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, ∀ x ∈ W, L g x ∈ W) → W = ⊥ ∨ W = ⊤
theorem Lmul (a b : H) (x : E) : L (a * b) x = L a (L b x) := by rw [map_mul]; rfl
theorem p_dec (l : Loc H) (x : H) : l.p (x * (l.i (l.p x))⁻¹) = 1 := by simp [l.pi]
theorem kill (hi : Irr L) (l : Loc H) {A : E →L[ℂ] E} (hA : ∀ c, l.p c = 1 → Commute (L c) A) {x : E} (x0 : x ≠ 0)
    (h : ∀ g, A (L (l.i g) x) = 0) : A = 0 := by
  rcases hi (kerS fun h : H => A * L h) (kerS_closed _) (fun g y hy => mem_kerS.2 fun h =>
    (congrArg A (Lmul h g y).symm).trans (mem_kerS.1 hy (h * g))) with e | e
  · refine (x0 ((Submodule.eq_bot_iff _).1 e x (mem_kerS.2 fun k => ?_))).elim
    have := congrArg (· (L (l.i (l.p k)) x)) (hA _ (p_dec l k)).eq
    simp only [mul_apply_eq_comp, h, map_zero, ← Lmul, inv_mul_cancel_right] at this
    exact this.symm
  · ext y
    simpa using mem_kerS.1 (e ▸ trivial : y ∈ kerS fun h : H => A * L h) 1
theorem comb (hi : Irr L) (l : Loc H) {A B : E →L[ℂ] E} (hA : ∀ c, l.p c = 1 → Commute (L c) A)
    (hB : ∀ g, Commute (L (l.i g)) B) (A0 : A ≠ 0) {v} (B0 : B v ≠ 0) : A * B ≠ 0 := fun e =>
  A0 (kill hi l hA B0 fun g => (congrArg A (congrArg (· v) (hB g).eq)).trans (congrArg (· (L (l.i g) v)) e))
theorem step (hu : Uni L) (hi : Irr L) (l : Loc H) {J : Subgroup l.G} {U U' : Subgroup H} {A B : E →L[ℂ] E}
    (hA : ∀ c, l.p c = 1 → Commute (L c) A) (hB : ∀ g, Commute (L (l.i g)) B) (A0 : A * l.e L J ≠ 0)
    (hU : ∀ x ∈ U', l.p x ∈ J ∧ x * (l.i (l.p x))⁻¹ ∈ U) {v} (hv : ∀ u ∈ U, L u v = v) (B0 : B v ≠ 0) :
    ∃ v, (∀ u ∈ U', L u v = v) ∧ (A * B) v ≠ 0 := by
  have ce : ∀ c, l.p c = 1 → Commute (L c) (l.e L J) := fun c hc => l.ce hu fun g => (l.comm c g hc).map L
  have := comb hi l (A := A * l.e L J) (B := B * eU L (U ⊓ l.p.ker)) (fun c hc => (hA c hc).mul_right (ce c hc))
    (fun g => (hB g).mul_right (e_comm' hu fun k hk => ((l.comm k g hk.2).map L).symm)) A0 (v := v)
    (by rwa [mul_apply_eq_comp, e_fix (U := U ⊓ l.p.ker) fun k hk => hv k hk.1])
  obtain ⟨u, h⟩ : ∃ u, _ := not_forall.1 fun a => this (ContinuousLinearMap.ext a)
  refine ⟨l.e L J (eU L (U ⊓ l.p.ker) u), fun x hx => ?_, fun e => h ?_⟩
  · rw [← inv_mul_cancel_right x (l.i (l.p x)), Lmul]
    refine (congrArg _ (DFunLike.congr_fun (l.L_e (hU x hx).1) _)).trans ((DFunLike.congr_fun (ce _ (p_dec l x)).eq _).trans
      (congrArg (l.e L J) (e_fixed (U := U ⊓ l.p.ker) ⟨(hU x hx).2, p_dec l x⟩ u)))
  · rw [mul_assoc, ← mul_assoc _ B, ← (l.ce hu fun g => (hB g).symm).eq]
    exact e

variable {ι : Type} (l : ι → Loc H) (H₀ : Subgroup H)
def fam (J : ∀ u, Subgroup (l u).G) : Subgroup H := H₀ ⊓ ⨅ u, (J u).comap (l u).p
variable {l H₀}
theorem mem_fam {J x} : x ∈ fam l H₀ J ↔ x ∈ H₀ ∧ ∀ u, (l u).p x ∈ J u := by simp [fam, Subgroup.mem_iInf]
def Reps {G Y : Type} [Group G] (K J : Subgroup G) (a : Y → G) : Prop :=
  (∀ y, a y ∈ K) ∧ ∀ k ∈ K, ∃! y, (a y)⁻¹ * k ∈ J
def KernelOperatorNeZero (L : H →* (E →L[ℂ] E)) (l : Loc H) (K J : Subgroup l.G) (χ : l.G → ℂ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (a : Y → l.G), Reps K J a ∧ (∑ y, χ (a y) • L (l.i (a y))) * l.e L J ≠ 0
theorem build (hu : Uni L) (hi : Irr L) (ort : ∀ u w g, u ≠ w → (l u).p ((l w).i g) = 1)
    (h0 : ∀ w g, (l w).i g ∈ H₀) (J₀ J K : ∀ u, Subgroup (l u).G) (χ : ∀ u, (l u).G → ℂ) {v₀} (v0 : v₀ ≠ 0)
    (hv : ∀ x ∈ fam l H₀ J₀, L x v₀ = v₀) (P : Finset ι)
    (hP : ∀ w ∈ P, KernelOperatorNeZero L (l w) (K w) (J w) (χ w)) :
    ∃ (I : Type) (_ : Fintype I) (x : I → H), (∀ i, x i ∈ H₀ ∧ (∀ u ∈ P, (l u).p (x i) ∈ K u) ∧
      ∀ u ∉ P, (l u).p (x i) = 1) ∧ (∀ k, (∀ u ∈ P, (l u).p k ∈ K u) → ∃! i, ∀ u ∈ P, (l u).p ((x i)⁻¹ * k) ∈ J u) ∧
      ∃ v, (∀ y ∈ fam l H₀ (fun u => if u ∈ P then J u else J₀ u), L y v = v) ∧
        (∑ i, (∏ u ∈ P, χ u ((l u).p (x i))) • L (x i)) v ≠ 0 := by
  induction P using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, fun _ => ⟨one_mem _, by simp, by simp⟩,
      fun k _ => ⟨(), by simp, fun _ _ => rfl⟩, v₀, by simpa using hv, by simpa using v0⟩
  | insert w P hw ih =>
    obtain ⟨I, _, x, h1, h2, v, h3, h4⟩ := ih fun u hu => hP u (Finset.mem_insert_of_mem hu)
    obtain ⟨Y, _, a, ⟨a1, a2⟩, a3⟩ := hP w (Finset.mem_insert_self _ _)
    have pw : ∀ y i, (l w).p ((l w).i (a y) * x i) = a y := fun y i => by simp [(l w).pi, (h1 i).2.2 w hw]
    have ne : ∀ u ∈ P, u ≠ w := fun u hu e => hw (e ▸ hu)
    have pu : ∀ u, u ≠ w → ∀ y i, (l u).p ((l w).i (a y) * x i) = (l u).p (x i) := fun u hu y i => by
      simp [ort u w _ hu]
    obtain ⟨v', b1, b2⟩ := step hu hi (l w) (U' := fam l H₀ fun u => if u ∈ insert w P then J u else J₀ u)
      (fun c hc => Commute.sum_right _ _ _ fun y _ => (((l w).comm c _ hc).map L).smul_right _)
      (fun g => Commute.sum_right _ _ _ fun i _ =>
        (((l w).comm _ g ((h1 i).2.2 w hw)).map L).symm.smul_right _) a3 (fun z hz => by
        obtain ⟨z0, z1⟩ := mem_fam.1 hz
        refine ⟨by simpa using z1 w, mem_fam.2 ⟨mul_mem z0 (inv_mem (h0 _ _)), fun u => ?_⟩⟩
        by_cases e : u = w
        · subst e; rw [p_dec]; exact one_mem _
        · simpa [ort u w _ e, e] using z1 u) h3 h4
    refine ⟨Y × I, inferInstance, fun p => (l w).i (a p.1) * x p.2, fun p => ⟨mul_mem (h0 _ _) (h1 _).1,
      fun u hu => ?_, fun u hu => ?_⟩, fun k hk => ?_, v', b1, ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · rw [pw]; exact a1 _
      · rw [pu u (ne u hu)]; exact (h1 _).2.1 u hu
    · rw [Finset.mem_insert, not_or] at hu
      rw [pu u hu.1, (h1 _).2.2 u hu.2]
    · obtain ⟨y, c1, c2⟩ := a2 _ (hk w (Finset.mem_insert_self _ _))
      obtain ⟨i, d1, d2⟩ := h2 k fun u hu => hk u (Finset.mem_insert_of_mem hu)
      refine ⟨(y, i), fun u hu => ?_, fun p hp => Prod.ext (c2 _ ?_) (d2 _ fun u hu => ?_)⟩
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · rwa [map_mul, map_inv, pw]
        · have := d1 u hu
          rwa [map_mul, map_inv, ← pu u (ne u hu) y, ← map_inv, ← map_mul] at this
      · have := hp w (Finset.mem_insert_self _ _)
        rwa [map_mul, map_inv, pw] at this
      · have := hp u (Finset.mem_insert_of_mem hu)
        rwa [map_mul, map_inv, pu u (ne u hu), ← map_inv, ← map_mul] at this
    · convert b2 using 2
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_insert hw, pw, Finset.prod_congr rfl fun u hu => by rw [pu u (ne u hu)], map_mul,
        smul_mul_smul_comm]

theorem cut (hu : Uni L) {U : Subgroup H} {T : E →L[ℂ] E} {v} (hv : ∀ u ∈ U, L u v = v) (T0 : T v ≠ 0) :
    ∃ Z : Submodule ℂ E, IsClosed (Z : Set E) ∧ (∃ w ∈ Z, w ≠ 0) ∧ (∀ w ∈ Z, ∀ u ∈ U, L u w = w) ∧
      (∀ w ∈ Z, T w = 0 → w = 0) ∧ ∀ a, Commute (L a⁻¹) (T * eU L U) → ∀ w ∈ Z, L a w ∈ Z := by
  let N := kerS fun _ : Unit => T * eU L U
  have mN : ∀ y, y ∈ N ↔ T (eU L U y) = 0 := fun y => mem_kerS.trans ⟨fun h => h (), fun h _ => h⟩
  have ee : ∀ y, eU L U (eU L U y) = eU L U y := fun y => congrArg (· y) e_e
  have fx : ∀ w ∈ Nᗮ, eU L U w = w := fun w hw => by
    have a := (Submodule.mem_orthogonal _ _).1 hw (w - eU L U w) ((mN _).2 (by rw [map_sub, ee, sub_self, map_zero]))
    have b : ⟪w - eU L U w, eU L U w⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, e_star, map_sub, ee,
        sub_self, inner_zero_left]
    rw [eq_comm, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, a, b, sub_zero]
  have : CompleteSpace N := (kerS_closed _).completeSpace_coe
  refine ⟨Nᗮ, N.isClosed_orthogonal, ?_, fun w hw u h => by rw [← fx w hw]; exact e_fixed h w,
    fun w hw h => inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hw w ((mN _).2 (by rwa [fx w hw]))),
    fun a ha w hw => (Submodule.mem_orthogonal _ _).2 fun y hy => ?_⟩
  · refine (Submodule.ne_bot_iff _).1 fun e => T0 ?_
    have := (mN v).1 ((Submodule.orthogonal_eq_bot_iff.1 e) ▸ trivial)
    rwa [e_fix hv] at this
  · rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hu]
    refine (Submodule.mem_orthogonal _ _).1 hw _ ((mN _).2 ((congrArg (· y) ha.eq).symm.trans ?_))
    exact (congrArg (L a⁻¹) ((mN y).1 hy)).trans (map_zero _)

theorem exists_ne_zero_fixed_of_almost_fixed (hn : ∀ g x, ‖L g x‖ = ‖x‖) {U : Subgroup H} {v : E} {r : ℝ} (hr : r < ‖v‖)
    (h : ∀ u ∈ U, ‖L u v - v‖ ≤ r) : ∃ y, y ≠ 0 ∧ ∀ u ∈ U, L u y = y := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  let X : Set E := ⋂ u : U, Metric.closedBall (L u v) r
  have m : ∀ y, y ∈ X ↔ ∀ u ∈ U, ‖y - L u v‖ ≤ r := fun y => by simp [X, dist_eq_norm]
  have cv : Convex ℝ X := convex_iInter fun _ => convex_closedBall _ _
  obtain ⟨y, hy, e⟩ := exists_norm_eq_iInf_of_complete_convex ⟨v, (m v).2 fun u hu => by
    rw [norm_sub_rev]; exact h u hu⟩ (isClosed_iInter fun _ => Metric.isClosed_closedBall).isComplete cv 0
  refine ⟨y, fun z => ?_, fun u hu => ?_⟩
  · have := (m y).1 hy 1 (one_mem _)
    simp [z] at this; linarith
  · have m' : L u y ∈ X := (m _).2 fun k hk => by
      rw [← mul_inv_cancel_left u k, Lmul, ← map_sub, hn]; exact (m y).1 hy _ (mul_mem (inv_mem hu) hk)
    have a := (norm_eq_iInf_iff_real_inner_le_zero cv hy).1 e _ m'
    have b := norm_sub_sq_real (L u y) y
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at a
    rw [hn] at b
    have : ‖L u y - y‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))))
end UnitaryTraceComparison.Vec
end
end
section

open scoped Topology Classical ComplexConjugate InnerProductSpace
open Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.CommonComponents
open SymplecticTransfer LocalHarmonicAnalysis Spec
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
def In (A : URep G) (a : A.E) (E : URep H) (j : G →* H) : Prop :=
  ∃ x : E.E, x ≠ 0 ∧ ∀ g, ⟪a, a⟫_ℂ * ⟪x, E.ρ (j g) x⟫_ℂ = A.co a a g * ⟪x, x⟫_ℂ
theorem co_smul {A : URep G} {a : A.E} {E : URep H} {j : G →* H} (a0 : a ≠ 0) {x : E.E} (x0 : x ≠ 0)
    (h : ∀ g, ⟪a, a⟫_ℂ * ⟪x, E.ρ (j g) x⟫_ℂ = A.co a a g * ⟪x, x⟫_ℂ) :
    ∃ s : ℂ, ∀ g, E.co (s • x) (s • x) (j g) = A.co a a g := by
  have p : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by simpa using a0
  have q : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by simpa using x0
  refine ⟨((‖a‖ / ‖x‖ : ℝ) : ℂ), fun g => ?_⟩
  have := h g
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  rw [URep.co, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  field_simp
  exact this.trans (mul_comm _ _)
theorem In.co {A : URep G} {a : A.E} {E : URep H} {j : G →* H} (a0 : a ≠ 0) (h : In A a E j) :
    ∃ x : E.E, ∀ g, E.co x x (j g) = A.co a a g :=
  let ⟨_, x0, h⟩ := h; let ⟨_, h⟩ := co_smul a0 x0 h; ⟨_, h⟩
theorem in_of_hom {A : URep G} {E : URep H} {j : G →* H} (h : BoundedIntertwiners A (ur E) j ≠ ⊥) {a : A.E} (a0 : a ≠ 0) :
    In A a E j := by
  obtain ⟨T, m, T0⟩ := (Submodule.ne_bot_iff _).1 h
  exact ⟨T a, fun e => T0 (hom_zero m a0 e), fun g => intertwinerValues_matrixCoefficient (π := ur E) ⟨⟨T, m⟩, rfl⟩ ⟨⟨T, m⟩, rfl⟩ g⟩
def Sh (E E' : URep H) (U : Subgroup H) : Prop :=
  ∃ (A : URep U) (a : A.E), a ≠ 0 ∧ In A a E U.subtype ∧ In A a E' U.subtype
theorem sh_range {E E' : URep H} {j : G →* H} {q : H →* G} (qc : Continuous q) (qj : ∀ g, q (j g) = g)
    {A : URep G} {a : A.E} (a0 : a ≠ 0) (h : In A a E j) (h' : In A a E' j) : Sh E E' j.range := by
  have k : ∀ {E : URep H}, In A a E j → In (unitaryPullback A (q.comp j.range.subtype) (qc.comp continuous_subtype_val)
      fun g => ⟨⟨j g, g, rfl⟩, qj g⟩) a E j.range.subtype := fun ⟨x, x0, h⟩ => ⟨x, x0, by
    rintro ⟨_, g, rfl⟩
    exact (h g).trans (congrArg (fun t => A.co a a t * _) (qj g).symm)⟩
  exact ⟨unitaryPullback A _ _ _, a, a0, k h, k h'⟩
theorem unitaryEquiv_of_hasCommonComponent {I : Type} [Fintype I] (U : I → Subgroup H)
    (cm : Pairwise fun i j => ∀ x y, x ∈ U i → y ∈ U j → Commute x y) (top : ⨆ i, U i = ⊤) {E E' : URep H}
    (h : ∀ i, Sh E E' (U i)) : UEq E E' := by
  choose A a a0 h h' using h
  refine (productGroupComponentsProperty_holds I (fun i => U i) H (Subgroup.noncommPiCoprod cm) (by
    rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range, top]) A a a0).2 E E' (fun i => ?_) fun i => ?_
  · simp only [Subgroup.noncommPiCoprod_mulSingle]; exact (h i).co (a0 i)
  · simp only [Subgroup.noncommPiCoprod_mulSingle]; exact (h' i).co (a0 i)
theorem cyc_irr (π : UnitaryContinuousRep G) {y} (y0 : y ≠ 0) {K : Set G} (hy : ∀ k ∈ K, π.ρ k y = y)
    (h : ∀ g, ∃ c : ℂ, ∀ z, (∀ k ∈ K, π.ρ k z = z) → ⟪z, π.ρ g y⟫_ℂ = c * ⟪z, y⟫_ℂ) : π.IrrSub (π.cyc y) := by
  refine ⟨π.cyc_ci y, (Submodule.ne_bot_iff _).2 ⟨y, π.mem_cyc y, y0⟩, fun W le hW => ?_⟩
  have := hW.hop
  set z := W.starProjection y with hz
  have zW : z ∈ W := W.starProjection_apply_mem y
  obtain ⟨t, ht⟩ : ∃ t : ℂ, ⟪z - t • y, y⟫_ℂ = 0 := ⟨conj (⟪z, y⟫_ℂ / ⟪y, y⟫_ℂ), by
    have : ⟪y, y⟫_ℂ ≠ 0 := by simpa using y0
    rw [inner_sub_left, inner_smul_left, Complex.conj_conj]; field_simp; simp⟩
  have o : ∀ x ∈ π.cyc y, ⟪z - t • y, x⟫_ℂ = 0 := fun x hx => by
    have : π.cyc y ≤ (innerSL ℂ (z - t • y)).ker := Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨c, hc⟩ := h g
      exact (hc _ fun k hk => by rw [map_sub, map_smul, hz, ← hW.proj, hy k hk]).trans (by rw [ht, mul_zero])))
      (ContinuousLinearMap.isClosed_ker _)
    exact this hx
  have e : z = t • y := sub_eq_zero.1 (inner_self_eq_zero.1
    (o _ (sub_mem (le zW) (Submodule.smul_mem _ _ (π.mem_cyc y)))))
  by_cases t0 : t = 0
  · refine .inl (eq_bot_iff.2 fun x hx => ?_)
    have : y ∈ Wᗮ := (Submodule.starProjection_apply_eq_zero_iff W).1 (by rw [← hz, e, t0, zero_smul])
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hx (UnitaryContinuousRep.cyc_le hW.orth this (le hx)))
  · exact .inr (le_antisymm le (UnitaryContinuousRep.cyc_le hW ((W.smul_mem_iff t0).1 (e ▸ zW))))
def ActsByScalarOnFixed (E : URep H) (K : Set H) (g : H) (c : ℂ) : Prop := ∀ z y : E.E, (∀ k ∈ K, E.ρ k z = z) →
  (∀ k ∈ K, E.ρ k y = y) → ⟪z, E.ρ g y⟫_ℂ = c * ⟪z, y⟫_ℂ
theorem sh_cyc {E E' : URep H} {R : Subgroup H} {K : Set H} (le : K ⊆ R)
    (h : ∀ g ∈ R, ∃ c, ActsByScalarOnFixed E K g c ∧ ActsByScalarOnFixed E' K g c) {y : E.E} (y0 : y ≠ 0) (hy : ∀ k ∈ K, E.ρ k y = y)
    {y' : E'.E} (y0' : y' ≠ 0) (hy' : ∀ k ∈ K, E'.ρ k y' = y') : Sh E E' R := by
  let π := (ur E).comp R.subtype continuous_subtype_val
  have i : π.IrrSub (π.cyc y) := cyc_irr π y0 (K := {k | k.1 ∈ K}) (fun k hk => hy _ hk) fun g =>
    (h g g.2).imp fun c hc z hz => hc.1 z y (fun k hk => hz ⟨k, le hk⟩ hk) hy
  refine ⟨i.irreducibleSubrep, ⟨y, π.mem_cyc y⟩, fun e => y0 (congrArg Subtype.val e), ⟨y, y0, fun g => mul_comm _ _⟩,
    y', y0', fun g => ?_⟩
  obtain ⟨c, h1, h2⟩ := h g g.2
  show ⟪y, y⟫_ℂ * ⟪y', E'.ρ g y'⟫_ℂ = ⟪y, E.ρ g y⟫_ℂ * _
  rw [h1 y y hy hy, h2 y' y' hy' hy']; ring
theorem hecke (l : Loc H) [TopologicalSpace l.G] [IsTopologicalGroup l.G] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : Representation ℂ l.G Y} (sm : Smooth τ) {K : Subgroup l.G} (Kc : IsCompact (K : Set l.G))
    (un : ∀ y y', y ≠ 0 → (∀ k ∈ K, τ k y = y) → (∀ k ∈ K, τ k y' = y') → ∃ a : ℂ, y' = a • y) (g : l.G) :
    ∃ c, ∀ (E : URep H) (φ : Y →ₗ[ℂ] E.E), φ ≠ 0 → (∀ g y, φ (τ g y) = E.ρ (l.i g) (φ y)) →
      ActsByScalarOnFixed E (K.map l.i) (l.i g) c := by
  choose m hm hm' using fun y => exists_fixed_average_mem_invariant sm Kc (W := ⊤) (fun _ _ _ => trivial) (w := y) trivial
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ y, ∃ (t : ℂ) (y₀ : Y), m y = t • y₀ ∧ m (τ g y₀) = c • y₀ ∨ m y = 0 := by
    by_cases ex : ∃ y₀, y₀ ≠ 0 ∧ ∀ k ∈ K, τ k y₀ = y₀
    · obtain ⟨y₀, a, b⟩ := ex
      obtain ⟨c, hc⟩ := un y₀ _ a b (hm (τ g y₀)).2
      exact ⟨c, fun y => (un y₀ _ a b (hm y).2).imp fun t ht => ⟨y₀, .inl ⟨ht, hc⟩⟩⟩
    · exact ⟨0, fun y => ⟨0, 0, .inr (by_contra fun e => ex ⟨_, e, (hm y).2⟩)⟩⟩
  refine ⟨c, fun E φ φ0 eq z y hz hy => ?_⟩
  let L := UnitaryActionHom (ur E)
  have U : Uni L := uni_LH _
  have em : ∀ y, l.e L K (φ y) = φ (m y) := fun y => by
    have f : l.e L K (φ (m y)) = φ (m y) := e_fix fun k hk => (eq k _).symm.trans (congrArg φ ((hm y).2 k hk))
    refine ext_inner_left ℂ fun v => ?_
    rw [← f]
    exact (hm' y (innerₛₗ ℂ v ∘ₗ (l.e L K).toLinearMap ∘ₗ φ) fun k hk x => congrArg (inner ℂ v)
      ((congrArg (l.e L K) (eq k x)).trans (DFunLike.congr_fun (l.e_L U hk) (φ x)))).symm
  obtain ⟨x, x0⟩ := DFunLike.ne_iff.1 φ0
  have k : l.T L K g - c • l.e L K = 0 := Vec.kill (L := L) E.irr l (fun b hb =>
    (l.commute_heckeOperator U (hb ▸ one_mem K) g).sub_right ((l.commute_fixedProjection_of_mem U (hb ▸ one_mem K)).smul_right c)) x0 fun b => by
      show l.e L K (E.ρ _ (l.e L K (E.ρ _ (φ x)))) - c • l.e L K (E.ρ _ (φ x)) = 0
      rw [← eq, em, ← eq]
      obtain ⟨t, y₀, ⟨h1, h2⟩ | h⟩ := hc (τ b x)
      · rw [h1, map_smul, map_smul, map_smul, em, h2, map_smul, map_smul, smul_comm, sub_self]
      · simp [h]
  have fy : l.e L K y = y := e_fix fun k hk => hy _ ⟨k, hk, rfl⟩
  have fz : l.e L K z = z := e_fix fun k hk => hz _ ⟨k, hk, rfl⟩
  have k' : l.e L K (E.ρ (l.i g) y) = c • y := by
    have : l.e L K (E.ρ (l.i g) (l.e L K y)) = c • l.e L K y := congrArg (· y) (sub_eq_zero.1 k)
    rwa [fy] at this
  have s : ContinuousLinearMap.adjoint (l.e L K) = l.e L K := e_star
  rw [← inner_smul_right, ← k', ← ContinuousLinearMap.adjoint_inner_left, s, fz]
variable {ι : Type} (l : ι → Loc H) (l0 : Loc H) (T : Finset ι) (K : ∀ u, Subgroup (l u).G)
def TrivialAtFinsetSubgroup : Subgroup H := l0.p.ker ⊓ ⨅ w ∈ T, (l w).p.ker
theorem mem_trivialAtFinset_iff {h} : h ∈ TrivialAtFinsetSubgroup l l0 T ↔ l0.p h = 1 ∧ ∀ w ∈ T, (l w).p h = 1 := by simp [TrivialAtFinsetSubgroup, Subgroup.mem_iInf]
def RestrictedLevelSet : Set H := {h | h ∈ TrivialAtFinsetSubgroup l l0 T ∧ ∀ w, (l w).p h ∈ K w}
variable {l l0 T K} (ort : ∀ u w g, u ≠ w → (l u).p ((l w).i g) = 1) (o0 : ∀ w g, l0.p ((l w).i g) = 1)
include ort o0
theorem localEmbedding_mem_trivialAtFinset {w} (hw : w ∉ T) (g) : (l w).i g ∈ TrivialAtFinsetSubgroup l l0 T :=
  (mem_trivialAtFinset_iff _ _ _).2 ⟨o0 w g, fun u hu => ort u w g fun e => hw (e ▸ hu)⟩
theorem prod_sc {E E' : URep H} (hk : ∀ w ∉ T, ∀ g, ∃ c, ActsByScalarOnFixed E ((K w).map (l w).i) ((l w).i g) c ∧
    ActsByScalarOnFixed E' ((K w).map (l w).i) ((l w).i g) c) (s : Finset ι) : ∀ h ∈ TrivialAtFinsetSubgroup l l0 T, (∀ w ∉ s, (l w).p h ∈ K w) →
    ∃ c, ActsByScalarOnFixed E (RestrictedLevelSet l l0 T K) h c ∧ ActsByScalarOnFixed E' (RestrictedLevelSet l l0 T K) h c := by
  induction s using Finset.induction_on with
  | empty => exact fun h a b => ⟨1, fun z y _ hy => by rw [hy h ⟨a, by simpa using b⟩, one_mul],
      fun z y _ hy => by rw [hy h ⟨a, by simpa using b⟩, one_mul]⟩
  | insert w s _ ih =>
    intro h a b
    by_cases hw : w ∈ T
    · refine ih h a fun u hu => ?_
      by_cases e : u = w
      · rw [e, ((mem_trivialAtFinset_iff _ _ _).1 a).2 w hw]; exact one_mem _
      · exact b u (by simp [e, hu])
    obtain ⟨c, c1, c2⟩ := hk w hw ((l w).p h)
    have p1 : (l w).p (((l w).i ((l w).p h))⁻¹ * h) = 1 := by simp [(l w).pi]
    obtain ⟨d, d1, d2⟩ := ih (((l w).i ((l w).p h))⁻¹ * h) (mul_mem (inv_mem (localEmbedding_mem_trivialAtFinset ort o0 hw _)) a) fun u hu => by
      by_cases e : u = w
      · rw [e, p1]; exact one_mem _
      · rw [map_mul, map_inv, ort u w _ e, inv_one, one_mul]; exact b u (by simp [e, hu])
    have sub : ∀ k ∈ K w, (l w).i k ∈ RestrictedLevelSet l l0 T K := fun k m => ⟨localEmbedding_mem_trivialAtFinset ort o0 hw k, fun u => by
      by_cases e : u = w
      · subst e; rwa [(l u).pi]
      · rw [ort u w _ e]; exact one_mem _⟩
    have k : ∀ {E : URep H}, ActsByScalarOnFixed E ((K w).map (l w).i) ((l w).i ((l w).p h)) c →
        ActsByScalarOnFixed E (RestrictedLevelSet l l0 T K) (((l w).i ((l w).p h))⁻¹ * h) d → ActsByScalarOnFixed E (RestrictedLevelSet l l0 T K) h (c * d) := fun {E} c1 d1 z y hz hy => by
      rw [mul_assoc, ← d1 z y hz hy, ← c1 z _ (by rintro _ ⟨k, m, rfl⟩; exact hz _ (sub k m)) (by
        rintro _ ⟨k, m, rfl⟩
        rw [← (ur E).mul, ← ((l w).comm _ k p1).eq, (ur E).mul, hy _ (sub k m)]), ← (ur E).mul, mul_inv_cancel_left]
    exact ⟨_, k c1 d1, k c2 d2⟩
theorem gen {W : Subgroup H} (h1 : TrivialAtFinsetSubgroup l l0 T ≤ W) (h2 : ∀ w ∈ T, ∀ g, (l w).i g ∈ W) : TrivialAtFinsetSubgroup l l0 ∅ ≤ W := by
  induction T using Finset.induction_on with
  | empty => exact h1
  | insert w s n ih =>
    refine ih (fun h a => ?_) fun u hu => h2 u (by simp [hu])
    rw [← mul_inv_cancel_left ((l w).i ((l w).p h)) h]
    refine mul_mem (h2 w (by simp) _) (h1 ((mem_trivialAtFinset_iff _ _ _).2 ?_))
    have := (mem_trivialAtFinset_iff _ _ _).1 (mul_mem (inv_mem (localEmbedding_mem_trivialAtFinset ort o0 n ((l w).p h))) a)
    exact ⟨this.1, Finset.forall_mem_insert _ _ _ |>.2 ⟨by simp [(l w).pi], this.2⟩⟩
theorem main (fin : ∀ h, {w | (l w).p h ∉ K w}.Finite) {E E' : URep H} (h0 : Sh E E' l0.i.range)
    (hT : ∀ w ∈ T, Sh E E' (l w).i.range) (hk : ∀ w ∉ T, ∀ g, ∃ c, ActsByScalarOnFixed E ((K w).map (l w).i) ((l w).i g) c ∧
      ActsByScalarOnFixed E' ((K w).map (l w).i) ((l w).i g) c) {y : E.E} (y0 : y ≠ 0) (hy : ∀ k ∈ RestrictedLevelSet l l0 T K, E.ρ k y = y)
    {y' : E'.E} (y0' : y' ≠ 0) (hy' : ∀ k ∈ RestrictedLevelSet l l0 T K, E'.ρ k y' = y') : UEq E E' := by
  let U : Option (Option T) → Subgroup H := fun i => i.elim l0.i.range fun i => i.elim (TrivialAtFinsetSubgroup l l0 T) fun w => (l w).i.range
  refine unitaryEquiv_of_hasCommonComponent U ?_ (eq_top_iff.2 fun h _ => ?_) ?_
  · rintro (_ | _ | u) (_ | _ | w) ne x y a b
    · exact (ne rfl).elim
    · obtain ⟨g, rfl⟩ := a; exact (l0.comm _ g ((mem_trivialAtFinset_iff _ _ _).1 b).1).symm
    · obtain ⟨g, rfl⟩ := a; obtain ⟨g', rfl⟩ := b; exact (l0.comm _ g (o0 _ _)).symm
    · obtain ⟨g, rfl⟩ := b; exact l0.comm _ g ((mem_trivialAtFinset_iff _ _ _).1 a).1
    · exact (ne rfl).elim
    · obtain ⟨g, rfl⟩ := b; exact (l w).comm _ g (((mem_trivialAtFinset_iff _ _ _).1 a).2 _ w.2)
    · obtain ⟨g, rfl⟩ := b; obtain ⟨g', rfl⟩ := a; exact l0.comm _ g (o0 _ _)
    · obtain ⟨g, rfl⟩ := a; exact ((l u).comm _ g (((mem_trivialAtFinset_iff _ _ _).1 b).2 _ u.2)).symm
    · obtain ⟨g, rfl⟩ := b; obtain ⟨g', rfl⟩ := a
      exact (l w).comm _ g (ort _ _ _ fun e => ne (by rw [Subtype.ext e]))
  · rw [← mul_inv_cancel_left (l0.i (l0.p h)) h]
    refine mul_mem (le_iSup U none ⟨_, rfl⟩) (gen ort o0 (T := T) (le_iSup U (some none))
      (fun w hw g => le_iSup U (some (some ⟨w, hw⟩)) ⟨g, rfl⟩) ((mem_trivialAtFinset_iff _ _ _).2 ⟨by simp [l0.pi], by simp⟩))
  · rintro (_ | _ | u)
    · exact h0
    · exact sh_cyc (fun _ h => h.1) (fun g hg => prod_sc ort o0 hk (fin g).toFinset g hg fun w hw => by simpa using hw)
        y0 hy y0' hy'
    · exact hT _ u.2
end UnitaryTraceComparison.CommonComponents
end
end
section

open scoped Topology Classical ComplexConjugate InnerProductSpace
open Filter MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.CommonComponents
open SymplecticTransfer LocalHarmonicAnalysis Spec
structure L2ClosureModel {H : Type} [Group H] [TopologicalSpace H] (σ : Submodule ℂ (H → ℂ)) (nrm : (H → ℂ) → ENNReal) where
  π : URep H
  j : σ →ₗ[ℂ] π.E
  rt : H → σ →ₗ[ℂ] σ
  rightTranslateVal : ∀ g φ, (rt g φ).1 = SymplecticTransfer.rt g φ.1
  inj : Function.Injective j
  eqv : ∀ g φ, π.ρ g (j φ) = j (rt g φ)
  nm : ∀ φ : σ, nrm φ.1 = ‖j φ‖ₑ
  sm : ∀ Z : Submodule ℂ π.E, IsClosed (Z : Set π.E) → ∀ U ∈ nhds (1 : H), ∀ w, (∀ g ∈ U, π.ρ g w ∈ Z) → w ≠ 0 →
    ∃ φ, j φ ∈ Z ∧ φ ≠ 0
  fl : ∀ (G1 G2 : Type) [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2]
    (j1 : G1 →* H) (j2 : G2 →* H) (f : Fl j1 j2), ∃ E : URep G1, JSp E (ur π) j1 j2 ≠ ⊥ ∧
      Admis (UnitaryMultiplicityRepresentation f.toGen2 E (ur π)) ∧ Irred (UnitaryMultiplicityRepresentation f.toGen2 E (ur π))
open EisensteinContinuation.N in
theorem nonempty_l2ClosureModel {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
    {σ : Submodule ℂ (H → ℂ)} (hσ : SymplecticTransfer.CuspRep Γ ∅ μ D σ) (hD : IsFundamentalDomain Γ D μ)
    (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (hc : ∃ Q, IsCompact Q ∧ D ⊆ Q) :
    Nonempty (L2ClosureModel σ fun f => eLpNorm f 2 (μ.restrict D)) := by
  have ca := ((discreteSpectralDecomposition_holds H Γ μ D ∅ hD hΓ (let ⟨_, a, b⟩ := hc; (measure_mono b).trans_lt a.measure_lt_top)
    (smoother hD hc)).1 σ hσ.1).1
  refine ⟨⟨hsURep hσ hD hΓ, jH hσ.1, rtL hσ.1, fun _ _ => rfl, hilbertEmbedding_injective hσ.1 hD, π0_j hσ.1 hD, fun φ => ?_,
    fun _ a _ b _ => exists_smooth_vector_mem_ne_zero hσ.1 hD hΓ a b, fun G1 G2 _ _ _ _ _ j1 j2 f => ?_⟩⟩
  · rw [← ofReal_norm]
    exact (ENNReal.ofReal_toReal (hσ.1.1 φ.2).2.2.1.eLpNorm_ne_top).symm.trans (congrArg _ (norm_hilbertEmbedding hσ.1 φ).symm)
  · obtain ⟨E, h⟩ := (unitaryFlathProperty_holds G1 G2 j1 j2 f (hsURep hσ hD hΓ) μ ca).1
    obtain ⟨_, p⟩ := flath_of f.toGen2 f.lg _ E h (admissible_JRep f ca E)
    exact ⟨E, h, p.adm, p.irr⟩
variable {H G G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2]
  {j1 : G1 →* H} {j2 : G2 →* H} {σ : Submodule ℂ (H → ℂ)} {nrm : (H → ℂ) → ENNReal} (M : L2ClosureModel σ nrm)
theorem L2ClosureModel.back : ∃ b : M.π.E →ₗ[ℂ] H → ℂ, ∀ φ, b (M.j φ) = φ.1 :=
  let ⟨g, h⟩ := M.j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 M.inj)
  ⟨σ.subtype ∘ₗ g, fun φ => congrArg Subtype.val (DFunLike.congr_fun h φ)⟩
theorem L2ClosureModel.occ {X : URep G} (i : G → H) (T : X.E →ₗᵢ[ℂ] M.π.E) (e : ∀ g u, T (X.ρ g u) = M.π.ρ (i g) (T u))
    {u φ} (u0 : u ≠ 0) (h : T u = M.j φ) : OccursIn X i σ nrm := by
  obtain ⟨b, hb⟩ := M.back
  refine ⟨(LinearMap.range M.j).comap T.toLinearMap, b ∘ₗ T.toLinearMap, (Submodule.ne_bot_iff _).2 ⟨u, ⟨φ, h.symm⟩, u0⟩, ?_⟩
  rintro y ⟨ψ, hy⟩
  have hy : M.j ψ = T y := hy
  have v : (b ∘ₗ T.toLinearMap) y = ψ.1 := (congrArg b hy.symm).trans (hb ψ)
  have r : ∀ g, T (X.ρ g y) = M.j (M.rt (i g) ψ) := fun g => by rw [e, ← hy, M.eqv]
  refine ⟨v ▸ ψ.2, by rw [v, M.nm, hy, T.enorm_map], fun g => ⟨⟨_, (r g).symm⟩, ?_⟩⟩
  rw [v, ← M.rightTranslateVal, ← hb, ← r]; rfl
theorem L2ClosureModel.toH {Y : Type} [AddCommGroup Y] [Module ℂ Y] {j : Y →ₗ[ℂ] H → ℂ} (j0 : j ≠ 0) (jm : ∀ y, j y ∈ σ) :
    ∃ j' : Y →ₗ[ℂ] M.π.E, j' ≠ 0 ∧ (∀ y, nrm (j y) = ‖j' y‖ₑ) ∧
      ∀ x y y', j y' = SymplecticTransfer.rt x (j y) → j' y' = M.π.ρ x (j' y) :=
  ⟨M.j ∘ₗ j.codRestrict σ jm, fun e => j0 (LinearMap.ext fun y => congrArg Subtype.val
    (M.inj ((DFunLike.congr_fun e y).trans (map_zero _).symm))), fun y => M.nm ⟨_, jm y⟩, fun x y _ e =>
    (congrArg M.j (a₁ := ⟨_, jm _⟩) (a₂ := M.rt x ⟨_, jm y⟩) (Subtype.ext (e.trans (M.rightTranslateVal x ⟨_, jm y⟩).symm))).trans
      (M.eqv x ⟨_, jm y⟩).symm⟩
theorem L2ClosureModel.homG_ne_bot_of_occursIn {X : URep G} (i : G →* H) (h : OccursIn X i σ nrm) : BoundedIntertwiners X (ur M.π) i ≠ ⊥ := by
  obtain ⟨X₀, j, x0, h⟩ := h
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 x0
  let f : X₀ →ₗᵢ[ℂ] M.π.E := ⟨M.j ∘ₗ (j ∘ₗ X₀.subtype).codRestrict _ fun y => (h _ y.2).1, fun y => by
    have := (M.nm ⟨_, (h _ y.2).1⟩).symm.trans (h _ y.2).2.1
    exact congrArg NNReal.toReal (ENNReal.coe_injective this)⟩
  obtain ⟨T, t1, t2⟩ := gns X (ur M.π) i y (f ⟨y, hy⟩) y0 fun g => by
    have : M.π.ρ (i g) (f ⟨y, hy⟩) = f ⟨_, ((h y hy).2.2 g).1⟩ :=
      (M.eqv (i g) ⟨_, (h y hy).1⟩).trans (congrArg M.j (Subtype.ext ((M.rightTranslateVal _ _).trans ((h y hy).2.2 g).2.symm)))
    exact (congrArg _ this).trans (f.inner_map_map _ _)
  exact (Submodule.ne_bot_iff _).2 ⟨T.toContinuousLinearMap, t2, fun e =>
    y0 (T.injective ((DFunLike.congr_fun e y).trans (map_zero T).symm))⟩
theorem exists_occursIn_both_of_unitaryEquiv {σ' : Submodule ℂ (H → ℂ)} (M' : L2ClosureModel σ' nrm) (h : UEq M.π M'.π) :
    ∃ X, OccursIn X id σ nrm ∧ OccursIn X id σ' nrm := by
  obtain ⟨e, he⟩ := h
  have k : ∀ {σ} (M : L2ClosureModel σ nrm), ∃ φ, M.j φ ≠ 0 := fun M => by
    obtain ⟨v, v0⟩ := @exists_ne _ M.π.nontriv 0
    obtain ⟨φ, -, h⟩ := M.sm ⊤ isClosed_univ _ univ_mem v (fun _ _ => trivial) v0
    exact ⟨φ, fun z => h (M.inj (z.trans (map_zero _).symm))⟩
  obtain ⟨φ, a⟩ := k M
  obtain ⟨φ', a'⟩ := k M'
  exact ⟨M.π, M.occ id LinearIsometry.id (fun _ _ => rfl) a rfl, M'.occ id e.toLinearIsometry he
    (u := e.symm (M'.j φ')) (by simpa using a') (e.apply_symm_apply _)⟩
theorem L2ClosureModel.smT (f : Fl j1 j2) {E : URep G1} (T : JSp E (ur M.π) j1 j2) (T0 : T ≠ 0) :
    ∃ u φ, T.1 u ≠ 0 ∧ T.1 u = M.j φ := by
  obtain ⟨J, Jo, -, hJ⟩ := f.lg _ T.2.2
  obtain ⟨u, u0⟩ := DFunLike.ne_iff.1 fun e : T.1 = 0 => T0 (Subtype.ext e)
  obtain ⟨φ, ⟨v, hv⟩, φ0⟩ := M.sm (LinearMap.range T.1.toLinearMap) (hom_range T.2.1) _ (f.nb J Jo) (T.1 u) (by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨E.ρ a u, (T.2.1 a u).trans (((ur M.π).mul _ _ _).trans (congrArg _ (hJ hb u))).symm⟩) u0
  exact ⟨v, φ, fun z => φ0 (M.inj ((hv.symm.trans z).trans (map_zero _).symm)), hv⟩
include M in
theorem L2ClosureModel.arch (f : Fl j1 j2) : ∃ X : URep G1, OccursIn X j1 σ nrm := by
  obtain ⟨E, h, -⟩ := M.fl G1 G2 j1 j2 f
  obtain ⟨T, m, T0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨u, φ, a, b⟩ := M.smT f ⟨T, m⟩ fun e => T0 (congrArg Subtype.val e)
  have u0 : u ≠ 0 := fun e => a (by rw [e, map_zero])
  obtain ⟨s, hs⟩ := co_smul (E := M.π) u0 a fun g => intertwinerValues_matrixCoefficient (π := ur M.π) ⟨⟨T, m.1⟩, rfl⟩ ⟨⟨T, m.1⟩, rfl⟩ g
  obtain ⟨T', t1, t2⟩ := gns E (ur M.π) j1 u _ u0 hs
  exact ⟨E, M.occ j1 T' t2 u0 (φ := s • φ) (by rw [t1, map_smul, ← b])⟩
theorem L2ClosureModel.loc (f : Fl j1 j2) : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ G2 Y),
    Admis τ ∧ Irred τ ∧ (∃ j : Y →ₗ[ℂ] H → ℂ, j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ g y, j (τ g y) = SymplecticTransfer.rt (j2 g) (j y)) ∧
    ∀ (E' : URep H) (φ : Y →ₗ[ℂ] E'.E), φ ≠ 0 → (∀ g y, φ (τ g y) = E'.ρ (j2 g) (φ y)) →
      ∃ (A : URep G2) (a : A.E), a ≠ 0 ∧ In A a M.π j2 ∧ In A a E' j2 := by
  obtain ⟨E, h, ad, ir⟩ := M.fl G1 G2 j1 j2 f
  obtain ⟨T, m, T0⟩ := (Submodule.ne_bot_iff _).1 h
  have T0' : (⟨T, m⟩ : JSp E (ur M.π) j1 j2) ≠ 0 := fun e => T0 (congrArg Subtype.val e)
  obtain ⟨u, φ₀, a, b⟩ := M.smT f ⟨T, m⟩ T0'
  have u0 : u ≠ 0 := fun e => a (by rw [e, map_zero])
  let ψ : JSp E (ur M.π) j1 j2 →ₗ[ℂ] M.π.E := ⟨⟨fun S => S.1 u, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ψe : ∀ g y, ψ (UnitaryMultiplicityRepresentation f.toGen2 E (ur M.π) g y) = M.π.ρ (j2 g) (ψ y) := fun _ _ => rfl
  obtain ⟨bk, hb⟩ := M.back
  have all : ∀ y, ∃ φ, M.j φ = ψ y := fun y => by
    rcases ir.2 ((LinearMap.range M.j).comap ψ) (fun g y ⟨φ, e⟩ => ⟨M.rt (j2 g) φ, by rw [← M.eqv, ψe, e]⟩) with e | e
    · exact (T0' (e.le (⟨φ₀, b.symm⟩ : (⟨T, m⟩ : JSp E (ur M.π) j1 j2) ∈ (LinearMap.range M.j).comap ψ))).elim
    · exact e.ge (trivial : y ∈ ⊤)
  refine ⟨_, _, _, _, ad, ir, ⟨bk ∘ₗ ψ, fun e => a ?_, fun y => ?_, fun g y => ?_⟩, fun E' φ φ0 φe => ?_⟩
  · have : bk (T u) = 0 := DFunLike.congr_fun e ⟨T, m⟩
    rw [show T u = _ from b, hb] at this
    rw [b, show φ₀ = 0 from Subtype.ext this, map_zero]
  · obtain ⟨φ, e⟩ := all y
    rw [LinearMap.comp_apply, ← e, hb]; exact φ.2
  · obtain ⟨φ, e⟩ := all y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ψe, ← e, M.eqv, hb, hb, M.rightTranslateVal]
  have i := intertwinerValues_irreducible f.toGen2 M.π (A := E) ((Submodule.ne_bot_iff _).2 ⟨T, m.1, T0⟩) u0
  obtain ⟨c, hc⟩ := form_uniq f.lg ad ir (ip := pull (innerₛₗ ℂ) ψ) (isPositiveDefiniteHermitian_inner.pull fun S e => Subtype.ext (hom_zero S.2.1 u0 e))
    (fun g x y => (M.π.ρ (j2 g)).inner_map_map _ _) (pull (innerₛₗ ℂ) φ) fun g x y => by
      show ⟪φ _, φ _⟫_ℂ = ⟪φ x, φ y⟫_ℂ
      rw [φe, φe, LinearIsometryEquiv.inner_map_map]
  have hc : ∀ x y, ⟪φ x, φ y⟫_ℂ = c * ⟪ψ x, ψ y⟫_ℂ := hc
  refine ⟨i.irreducibleSubrep, ⟨T u, ⟨T, m.1⟩, rfl⟩, fun e => a (congrArg Subtype.val e), ⟨T u, a, fun g => mul_comm _ _⟩,
    φ ⟨T, m⟩, fun e => T0' (inj_of ir.2 φ0 (ρ := fun g => (E'.ρ (j2 g)).toLinearEquiv.toLinearMap) φe
      (e.trans (map_zero φ).symm)), fun g => ?_⟩
  show ⟪ψ ⟨T, m⟩, ψ ⟨T, m⟩⟫_ℂ * _ = ⟪ψ ⟨T, m⟩, M.π.ρ (j2 g) (ψ ⟨T, m⟩)⟫_ℂ * _
  rw [← φe, hc, hc, ψe]; ring
end UnitaryTraceComparison.CommonComponents
end
end
