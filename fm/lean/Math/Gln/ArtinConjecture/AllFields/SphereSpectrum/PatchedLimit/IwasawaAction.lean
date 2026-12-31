import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.TensorWithComplex
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open Function
attribute [local instance 10] Fintype.ofFinite
variable {p : ℕ} {O A A' Γ J : Type} [CommRing O] [CommRing A] [CommRing A'] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [SmallCategory J]

theorem sub_sum_mem [PComplete p O] (U : OpenSubgroup Γ) (μ : Iwasawa O Γ) :
    μ - ∑ g, algebraMap O _ ((proj U μ).coeff g) * of O g.out ∈ augIdeal O U := by
  classical
  rw [← ker_proj, RingHom.mem_ker, map_sub, sub_eq_zero]
  ext g; simp [← Algebra.smul_def, Finsupp.single_apply]

theorem apply_eq_sum [PComplete p O] {B : Type} [Ring B] (f : Iwasawa O Γ →+* B) {U : OpenSubgroup Γ} (h : ∀ u ∈ U, f (of O u) = 1) (μ) :
    f μ = ∑ g, f (algebraMap O _ ((proj U μ).coeff g)) * f (of O g.out) := by
  simpa [sub_eq_zero] using (augIdeal_le (I := RingHom.ker f)).2 (fun u m => by simp [h u m]) (sub_sum_mem U μ)

omit [IsFiniteZpModule p Γ] in
theorem exists_pt (w : O →+* A) (χ : Γ →* A) (U : OpenSubgroup Γ) (h : ∀ u ∈ U, χ u = 1) :
    ∃ x : Pt O Γ A, (∀ a, x (algebraMap O _ a) = w a) ∧ ∀ t, x (of O t) = χ t :=
  ⟨(MonoidAlgebra.liftNCRingHom w (QuotientGroup.lift U.toSubgroup χ h) fun _ _ => .all _ _).comp (proj U).toRingHom, by simp, by simp⟩

theorem HasPresentation.map {R R' V V' α β : Type} [CommRing R] [CommRing R'] [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A V'] [Fintype α]
    {ρ : R →+* Module.End A V} {ρ' : R' →+* Module.End A V'} (h : HasPresentation α β ρ) {f : R →+* R'} (su : Surjective f) {π : V' →ₗ[A] V} (bi : Bijective π)
    (k : ∀ r v, π (ρ' (f r) v) = ρ r (π v)) : HasPresentation α β ρ' := by
  obtain ⟨e, s, a, ker⟩ := h
  obtain ⟨e, rfl⟩ := bi.2.comp_left e
  have : RingHomSurjective f := ⟨su⟩
  let F : (α → R) →ₛₗ[f] α → R' := ⟨⟨(f ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have c (r) : comb ρ (π ∘ e) r = π (comb ρ' e (F r)) := by simp [comb_apply, F, k]
  refine ⟨e, fun v => (s (π v)).elim fun r h => ⟨F r, bi.1 (c r ▸ h)⟩, F ∘ a, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, ← ker, ← Submodule.map_comap_eq_of_surjective (f := F) su.comp_left (comb ρ' e).ker]
  congr 1; ext; simp [c, map_eq_zero_iff π bi.1]

namespace Grid
variable (G : Grid Γ J) (c : J)

def U : OpenSubgroup Γ := ⟨(G.q c).ker, G.isOpen c⟩

theorem act_apply (μ f x) : G.act A c μ f x = ∑ g, (proj (G.U c) μ).coeff g * f (G.q c g.out * x) := by
  show MonoidAlgebra.lift A _ (Γ ⧸ (G.U c).toSubgroup) ((shift A).comp (QuotientGroup.kerLift (G.q c))) (proj (G.U c) μ) f x = _
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp), LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun g _ => congrArg (fun k => (proj (G.U c) μ).coeff g * f (QuotientGroup.kerLift (G.q c) k * x)) g.out_eq.symm

include p in
theorem act_coeff (π : A' →+* A) (μ f) : π ∘ G.act A' c μ f = G.act A c (mapCoeff Γ π μ) (π ∘ f) := by ext; simp [act_apply]

theorem act_map [PComplete p A] {c c'} (u : c ⟶ c') (μ f) : G.act A c μ f ∘ G.map u = G.act A c' μ (f ∘ G.map u) := by
  have k (c t) (m : G.q c t = 1) : G.act A c (of A t) = 1 := LinearMap.ext fun _ => funext (by simp [m])
  rw [apply_eq_sum (G.act A c) (U := G.U c ⊓ G.U c') fun t m => k c t m.1, apply_eq_sum (G.act A c') (U := G.U c ⊓ G.U c') fun t m => k c' t m.2]
  ext; simp [G.map_mul]

theorem exists_fp : ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β), ∀ {A A' : Type} [CommRing A] [CommRing A'] [PComplete p A'] (π : A' →+* A) (m : A'),
    Surjective π → (∀ a, π a = 0 ↔ m ∣ a) → HasPresentation α β ((G.act A c).comp (mapCoeff Γ π)) := by
  classical
  obtain ⟨T, le, gen⟩ := IsFiniteZpModule.exists_finset (G.U c : Set Γ)
  let t : (Γ ⧸ (G.U c).toSubgroup) ⊕ T → Γ := Sum.elim Quotient.out Subtype.val
  refine ⟨G.Q c, Option ((Γ ⧸ (G.U c).toSubgroup) ⊕ T) × G.Q c, inferInstance, inferInstance, fun {A A'} _ _ _ π m su ker => ⟨(Pi.single · 1), ?_⟩⟩
  set C := comb ((G.act A c).comp (mapCoeff Γ π)) (Pi.single · 1)
  let e (x : G.Q c) : G.Q c → Iwasawa A' Γ := Pi.single x 1
  let K := (Algebra.linearMap A' (Iwasawa A' Γ)).compLeft (G.Q c)
  have CK (f) : C (K f) = π ∘ f := by ext; simp [C, K, comb_apply, Pi.single_apply]
  have Ke (x) : K (Pi.single x 1) = e x := by ext1; simp [K, e, Pi.single_apply]
  have Ce (x) : C (e x) = Pi.single x 1 := by rw [← Ke, CK]; ext; simp [Pi.single_apply]
  have sum (r : G.Q c → Iwasawa A' Γ) : r = ∑ x, r x • e x := by ext1; simp [e, Pi.single_apply]
  let a (l : Option ((Γ ⧸ (G.U c).toSubgroup) ⊕ T) × G.Q c) :=
    l.1.elim (algebraMap A' (Iwasawa A' Γ) m • e l.2) fun k => of A' (t k) • e l.2 - e ((G.q c (t k))⁻¹ * l.2)
  let N := Submodule.span (Iwasawa A' Γ) (Set.range a)
  have mem (l x) : a (l, x) ∈ N := Submodule.subset_span ⟨_, rfl⟩
  have NC : N ≤ C.ker := Submodule.span_le.2 (by
    rintro _ ⟨⟨_ | k, x⟩, rfl⟩ <;> show C _ = 0 <;> simp only [a, Option.elim, map_sub, C.map_smulₛₗ, Ce] <;> ext <;>
      simp [(ker m).2 dvd_rfl, Pi.single_apply, eq_inv_mul_iff_mul_eq])
  refine ⟨su.comp_left.forall.2 fun f => ⟨_, CK f⟩, a, le_antisymm (fun r (z : C r = 0) => ?_) NC⟩
  have : r ∈ N.restrictScalars A' ⊔ K.range := by
    rw [sum r]
    refine sum_mem fun x _ => ?_
    have aug : augIdeal A' (G.U c : Set Γ) ≤ N.comap (LinearMap.toSpanSingleton _ _ (e x)) :=
      (Ideal.span_mono (Set.image_mono gen)).trans ((augIdeal_topologicalClosure (A := A') _).le.trans (augIdeal_le.2 fun g k => by
        simpa [a, t, sub_smul, show G.q c g = 1 from le k] using mem (some (.inr ⟨g, k⟩)) x))
    have := aug (sub_sum_mem (G.U c) (r x))
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, sub_smul, Finset.sum_smul] at this
    refine (Submodule.sub_mem_iff_left _ (sum_mem fun g _ => ?_)).1 (Submodule.mem_sup_left this)
    rw [mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_sup.2 ⟨_, mem (some (.inl g)) x, _, ⟨_, Ke _⟩, sub_add_cancel ..⟩)
  obtain ⟨u, hu, _, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.1 this
  rw [map_add, NC hu, zero_add, CK] at z
  rw [sum (K f)]
  refine N.add_mem hu (sum_mem fun x _ => ?_)
  obtain ⟨b, hb⟩ := (ker _).1 (congrFun z x)
  rw [show K f x = algebraMap A' _ (f x) from rfl, hb, mul_comm, _root_.map_mul, mul_smul]
  exact N.smul_mem _ (mem none x)

end ArtinAllFields.SphereSpectrum.Lim.Grid
