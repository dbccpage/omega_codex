import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.ResidualRank

set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinSoluble.R
open Bundle Setting Layer Charts Matrix

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {B : D.Layer} {Q : Finset D.Probe}

namespace Relabel
variable (j : Relabel D) {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (i : D.Probe → D.Probe ⊕ D.Probe)

def un₁ (y : B.Places Q → M) (q : D.Probe) (g : D.GK) : M :=
  if h : q ∈ Q then j.sgn (i q) • y (⟨q, h⟩, (j.fibre B (i q)).symm (B.toGal g)) else 0

def un (y : B.Places Q ⊕ B.Places Q → M) : D.Probe ⊕ D.Probe → D.GK → M :=
  Sum.elim (j.un₁ .inl (y ∘ .inl)) (j.un₁ .inr (y ∘ .inr))

theorem isFn_un₁ (y : B.Places Q → M) : IsFn B.sub Q (j.un₁ i y) :=
  ⟨fun _ h _ => dif_neg h, fun q g n hn => by simp [un₁, (B.toGal_eq_one).2 hn]⟩

theorem isFn_inverse (y : B.Places Q ⊕ B.Places Q → M) : IsFn B.sub (Q.disjSum Q) (j.un y) := by
  constructor
  · rintro (q | q) h g <;> exact dif_neg (by simpa using h)
  · rintro (q | q) <;> exact (j.isFn_un₁ _ _).inv q

theorem fn_un₁ (y : B.Places Q → M) (w : B.Places Q) :
    j.sgn (i w.1) • j.un₁ i y w.1 (j.pw (B.lift w.2) * j.shift (i w.1)) = y w := by
  rw [un₁, dif_pos w.1.2, ← fibre_toGal, smul_smul, Int.units_mul_self]; simp

theorem un₁_fn {v : D.Probe → D.GK → M} (h : IsFn B.sub Q v) :
    j.un₁ i (fun w : B.Places Q => j.sgn (i w.1) • v w.1 (j.pw (B.lift w.2) * j.shift (i w.1))) = v := by
  funext q g
  rw [un₁]; split_ifs with hq
  · rw [smul_smul, Int.units_mul_self, one_smul]
    exact h.congr_gal _ (by rw [← fibre_toGal]; simp)
  · exact (h.supp q hq g).symm

theorem fn_inverse (y : B.Places Q ⊕ B.Places Q → M) : B.toFin Q (j.fn (j.un y)) = y := by
  ext (w | w)
  exacts [j.fn_un₁ .inl (y ∘ .inl) w, j.fn_un₁ .inr (y ∘ .inr) w]

theorem inverse_fn {v : D.Probe ⊕ D.Probe → D.GK → M} (h : IsFn B.sub (Q.disjSum Q) v) : j.un (B.toFin Q (j.fn v)) = v := by
  funext k; rcases k with q | q
  · exact congrFun (j.un₁_fn .inl (B := B) (Q := Q) (v := v ∘ .inl) ⟨fun q hq => h.supp _ (by simpa), fun _ => h.inv _⟩) q
  · exact congrFun (j.un₁_fn .inr (B := B) (Q := Q) (v := v ∘ .inr) ⟨fun q hq => h.supp _ (by simpa), fun _ => h.inv _⟩) q

theorem inverse_injective : Function.Injective (j.un (B := B) (Q := Q) (M := M)) :=
  Function.LeftInverse.injective (g := fun v => B.toFin Q (j.fn v)) j.fn_inverse

variable {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M']

theorem push_un₁ (φ : F) (y : B.Places Q → M) : Bundle.push φ (j.un₁ i y) = j.un₁ i (φ ∘ y) := by
  ext q g; by_cases h : q ∈ Q <;> simp [un₁, h, Units.smul_def]

theorem push_inverse (φ : F) (y : B.Places Q ⊕ B.Places Q → M) : Bundle.push φ (j.un y) = j.un (φ ∘ y) := by
  funext k; rcases k with q | q <;> exact congrFun (j.push_un₁ _ φ _) q

variable (B Q M) (S : Type) [Semiring S] [Module S M]

def jInverseLinearSummand : (B.Places Q → M) →ₗ[S] D.Probe → D.GK → M where
  toFun := j.un₁ i
  map_add' a b := by ext q g; by_cases h : q ∈ Q <;> simp [un₁, h]
  map_smul' s a := (j.push_un₁ i (DistribSMul.toAddMonoidHom M s) a).symm

def jInverseLinear : (B.Places Q ⊕ B.Places Q → M) →ₗ[S] D.Probe ⊕ D.Probe → D.GK → M where
  toFun := j.un
  map_add' a b := by ext (q | q) g <;> by_cases h : q ∈ Q <;> simp [un, un₁, h]
  map_smul' s a := (j.push_inverse (DistribSMul.toAddMonoidHom M s) a).symm

variable {B Q} in
theorem equiv_un {R : Type} [CommRing R] (y : B.Places Q ⊕ B.Places Q → R) : j.equiv B Q R (B.toFin Q (j.un y)) = y := by
  ext (w | w) <;> simp [un, un₁, smul_smul]

end Relabel

namespace Layers

theorem mem_lat_one {A Ab : Type} [CommRing A] [CommRing Ab] [IsDomain Ab] (r : Reduction A Ab)
    (F : Bundle.Family (r.O ⊥) D.Probe (Layer.sub (D := D))) {S : Type} [CommRing S] [Algebra A S] (φ : r.O ⊥ →+* S)
    (hφ : ∀ a, φ (algebraMap A _ a) = algebraMap A S a) (o : Function.Surjective φ) (k : ∀ x, φ x = 0 ↔ r.uO ⊥ ∣ x) {w}
    (hw : IsFn B.sub (Q.disjSum Q) w) :
    w ∈ (F.bundle r.u).lat Q 1 ↔ (F.bundle r.u).Mem B.sub Q (Bundle.push (algebraMap A S) w) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · convert Mem.tens (x := (1 : S)) h hw (by simpa [Algebra.smul_def, ← hφ] using (k _).2 dvd_rfl)
    ext; simp [Algebra.smul_def]
  have : ∀ v, (F.bundle r.u).Mem B.sub Q v → ∃ x ∈ ⨆ L, F.mod L Q, ∀ i g, φ (x i g) = v i g := fun v hv => by
    induction hv with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ a b =>
      obtain ⟨a, a1, a2⟩ := a; obtain ⟨b, b1, b2⟩ := b
      exact ⟨a + b, add_mem a1 b1, by simp [a2, b2]⟩
    | @tens m w a h1 _ h3 =>
      rcases m with _ | m
      · exact ⟨0, zero_mem _, by simp [show a = 0 by simpa using h3]⟩
      obtain ⟨x, x1, x2⟩ := h1
      obtain ⟨a, rfl⟩ := o a
      refine ⟨a • x, Submodule.smul_mem _ a x1, fun i g => ?_⟩
      have := (k _).2 ((dvd_pow_self _ m.succ_ne_zero).trans (x2 i g))
      rw [map_sub, hφ, sub_eq_zero] at this
      simp [Algebra.smul_def, this, mul_comm]
  obtain ⟨x, x1, x2⟩ := this _ h
  exact ⟨x, x1, fun i g => by rw [pow_one]; exact (k _).1 (by simp [x2, hφ])⟩

variable {X : Slice D}
attribute [local instance] isLocalHom_residue

theorem exists_frame {y : D.Pt X.toSliceRing} (s : B.Sufficient y Q) (o) :
    ∃ (n : Type) (_ : Fintype n) (Y : Matrix _ n (Localization.AtPrime y.asIdeal)), galSpace X B Q _ o = colSpan Y ∧
      galSpace X B Q y.asIdeal.ResidueField o = colSpan (Y.map (algebraMap _ _)) := by
  rcases o with _ | t
  · obtain ⟨n, Y, -, -, a, b⟩ := (s.lined D.K_le_E).bundle_Y (k := y.asIdeal.ResidueField) D.p_ne_two (s.isBundlePoint _)
    exact ⟨_, _, Y, a, b y.asIdeal.ResidueField⟩
  · obtain ⟨Y, -, -, -, a, b⟩ := (s.lined (E := D.side t) (by cases t <;> exact D.K_le_E)).bundle_L
      (k := y.asIdeal.ResidueField) D.p_ne_two (s.isBundlePoint _)
    exact ⟨_, _, Y, a, b y.asIdeal.ResidueField⟩

theorem mem_colSpan_map {R S a b : Type} [CommRing R] [CommRing S] [Fintype b] {φ : R →+* S} (h : Function.Bijective φ)
    (Y : Matrix a b R) (v : a → R) : φ ∘ v ∈ colSpan (Y.map φ) ↔ v ∈ colSpan Y := by
  refine h.2.comp_left.exists.trans (exists_congr fun c => ?_)
  rw [← h.1.comp_left.eq_iff (b := v)]
  exact Eq.congr_left (funext (φ.map_mulVec Y c)).symm

theorem Reduced.un_mem_lattice_iff [X.Principal] {C : X.LagrangianModules} {j : Relabel D} (h : Reduced C j B Q ⊥) (o)
    (y : B.Places Q ⊕ B.Places Q → Iwasawa X.Λ D.Γ) : j.un y ∈ (C.W o).lat Q 1 ↔
      algebraMap _ _ ∘ (X.reduction D.Γ).π ∘ y ∈ galSpace X B Q (⊥ : D.Pt X.toSliceRing).asIdeal.ResidueField o := by
  let S := Localization.AtPrime (⊥ : D.Pt X.toSliceRing).asIdeal
  let : Algebra (Iwasawa X.Λ D.Γ) S := ((algebraMap _ S).comp (X.reduction D.Γ).π).toAlgebra
  refine (mem_lat_one (X.reduction D.Γ) (C.family o) (S := S) _ (Reduction.red_algebraMap _ ⊥)
    (Reduction.red_surjective _ _) (Reduction.red_eq_zero_iff _ _) (j.isFn_inverse y)).trans
    ((h.mem_iff (fun _ => rfl) o _).trans ?_)
  obtain ⟨n, _, Y, a, b⟩ := exists_frame h.sufficient o
  rw [j.push_inverse, and_iff_right (j.isFn_inverse _), j.equiv_un, a, b]
  refine (mem_colSpan_map (φ := IsLocalRing.residue S) ⟨?_, IsLocalRing.residue_surjective⟩ Y _).symm
  rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue, ← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_bot

end Layers
end ArtinSoluble.R
