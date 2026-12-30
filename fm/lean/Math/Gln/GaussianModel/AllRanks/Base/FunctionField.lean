import Gln.GaussianModel.AllRanks.Base.Hulls
import Gln.GaussianModel.AllRanks.Base.Systems
import Gln.GaussianModel.MaassForms.Descent.TameElements.CoordinateAlgebra

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent (HalfOscillationLe Steady)
open Maass.Descent.Counting (quotient subbundle)
open GaussianFoundations.Integers (constants)

variable {Ω Ω' L L' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [World L] [World L'] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P]
  [MulAction G P'] [Points G P'] {C : Curve Ω G P} {C' : Curve Ω' G P'} {v : C.Var} {v' : C'.Var} {j : SitedFieldEmbedding L Ω} {j' : SitedFieldEmbedding L' Ω'} {ι : Type} [Finite ι]
  {Λ t b : ℝ} {l : G.Level G}

@[simp] theorem level_scale (p : 0 < t) : (HaarGroup.Level.ofEquiv (.refl G) t p).scale = t := HaarGroup.Level.scale_ofEquiv _ _ _ (.id _)
@[simp] theorem level_profile (p : 0 < t) (ψ : Profile G) : (HaarGroup.Level.ofEquiv (.refl G) t p).profile ψ = t • ψ := by ext; simp [p.le]

theorem eventually_smul {p : Profile G → Prop} (h : ∀ᶠ α in thin G, p α) (z : 0 < b) : ∀ᶠ α in thin G, ∀ t ∈ Set.Ioc 0 b, p (t • α) := by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨V, n, δ / b, by positivity, fun α a s l t i => h _ ?_ (fun g m => s (right_ne_zero_of_mul m)) fun g => ?_⟩
  · rw [← Divisor.mass_pos] at a ⊢; simpa [i.1, i.1.le]
  · rw [Divisor.smul_apply, max_eq_left i.1.le]
    exact (mul_le_mul_of_nonneg_right i.2 (α.nonneg g)).trans ((le_div_iff₀' z).1 (l g))

structure Presents (v : C.Var) (j : SitedFieldEmbedding L Ω) : Prop where
  range_eq : j.range = v.field
  bdl_iff {ι : Type} [Finite ι] {X : L.Sub ι} : v.Subbundle₃ (j X) ↔ Bdl X
  ht_eq {ι : Type} [Finite ι] (X : L.Sub ι) : v.ht (j X) = ht X
  h0_eq {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → v.h0 (j X) = h0 ⊥ X
  steady {A : ℕ → L.Sub Unit} : (∀ n, Bdl (A n)) → UniformlyNearlyConstantOnCells v (.range fun n => j (A n)) → Steady A

namespace Presents
variable (h : Presents v j)
include h

theorem field (X : L.Sub ι) : v.field (j X) := h.range_eq ▸ j.range_self X
theorem surjective {X : Ω.Sub ι} (x : v.field X) : ∃ Y, j Y = X := by simpa using (h.range_eq ▸ x : j.range X)
theorem const_iff {X : L.Sub ι} : v.const (j X) ↔ Neutral X := by rw [v.const_iff, h.bdl_iff, h.ht_eq]; rfl

theorem rawHull_eq (Λ : ℝ) (N A : L.Sub ι) : rawHull v.const Λ (j N) (j A) = rawHull (constants L) Λ N A :=
  unnormalisedHull_emb (j.toPartialFieldEmb ⊤) le_top (fun _ => ⟨fun x => let ⟨Y, e⟩ := h.surjective (v.const_le x); ⟨Y, h.const_iff.1 (e ▸ x), e⟩,
    fun ⟨_, y, e⟩ => e ▸ h.const_iff.2 y⟩) trivial trivial Λ

theorem minimiser_iff {N A K : L.Sub ι} : IsMinimiser v.const Λ (j N) (j A) (j K) ↔ IsMinimiser (constants L) Λ N A K :=
  ⟨fun m => ⟨m.nonneg, h.const_iff.1 m.source, h.const_iff.1 m.mem, j.le_iff.1 m.le, by simpa [h.rawHull_eq] using m.eq⟩,
    fun m => ⟨m.nonneg, h.const_iff.2 m.source, h.const_iff.2 m.mem, j.le_iff.2 m.le, by simpa [h.rawHull_eq] using m.eq⟩⟩

theorem targetLe_iff {B : L.Sub ι} : TargetLe v (j B) b ↔ Bdl B ∧ SlopesLe 0 B ⊤ b := by
  rw [slopesLe_zero]
  refine ⟨fun t => ⟨h.bdl_iff.1 t.1, fun X x l _ => by simpa [h.ht_eq] using t.2 (h.bdl_iff.2 x) (j.mono l)⟩, fun t => ⟨h.bdl_iff.2 t.1, fun X x l => ?_⟩⟩
  obtain ⟨X, rfl⟩ := h.surjective x.1
  simpa [h.ht_eq] using t.2 X (h.bdl_iff.1 x) (j.le_iff.1 l) le_top

theorem exists_lift {K : Lin} [Tensor K] (σ : SitedFieldEmbedding K Ω) (m : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), v.field (σ X)) :
    ∃ τ : SitedFieldEmbedding K L, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), j (τ X) = σ X :=
  ⟨j.invOn.after σ fun _ _ X => h.range_eq ▸ m X, fun X => j.apply_invOn (h.range_eq ▸ m X)⟩

end Presents

variable [IsRich Ω] [IsRich Ω']

variable (v) in
theorem exists_presents : ∃ (L : Lin) (_ : World L) (j : SitedFieldEmbedding L Ω), Presents v j := by
  obtain ⟨L, _, _, Q, _, _, ⟨s⟩⟩ := v.exists_small
  refine ⟨L, _, s.ext.emb, s.range_eq, s.bdl_iff, s.ht_eq, fun b => (s.h0_eq _).trans (s.world.h0_eq b).symm, fun {A} b u => ?_⟩
  replace b (n) := s.world.bdl_iff.1 (b n)
  refine Maass.Descent.Equicontinuous.steady (S := { Ω := L, P := Q, C := s.curve, v := s.var, W := s.world, x := s.var.base, rational := s.var.rational_base })
    ((Maass.Descent.equicontinuous_iff (v := s.var) b).2 fun ε p => (u ε p).mono fun α h n T m o => ?_) b
  have := h _ ⟨n, rfl⟩ (s.ext.frame T) (s.frames_eq ▸ ⟨T, m, rfl⟩) (s.ext.sites_eq m.1 ▸ s.ext.emb.on o)
  simpa only [Frame.jets, Frame.mark, s.Γ_eq m o, ← s.pt_eq, s.ext.K_about m.1, s.ext.K_zero m.1, s.ext.unit_eq m.1, pow_unit, ← Hom.map_inf,
    ← Hom.map_sup, Emb.excess_hom_eq] using this

theorem Presents.keeps (h : Presents v j) (h' : Presents v' j') (ρ : v.Hom v' l) {σ : SitedFieldEmbedding L L'} (e : ∀ X : L.Sub Unit, j' (σ X) = ρ.emb (j X))
    (quot : ∀ {X : L.Sub Unit} w, Bdl X → ∀ Y, v'.Subbundle₃ Y → ρ.emb (j X) ≤ Y → l.scale * (ht X + w * (rk Y - rk X) - h0 X ⊤ w) ≤ v'.ht Y) : Keeps σ l.scale := by
  have b {X : L.Sub Unit} (x : Bdl X) : Bdl (σ X) := by rwa [← h'.bdl_iff, e, ρ.subbundle_emb_iff (h.field X), h.bdl_iff]
  have t (X : L.Sub Unit) : ht (σ X) = l.scale * ht X := by rw [← h'.ht_eq, e, ρ.ht_eq (h.field X), h.ht_eq]
  refine ⟨l.scale_pos, b, fun _ => t _, fun w x => by rw [← h'.h0_eq (b x), e, ρ.h0_eq (h.field _), h.h0_eq x],
    fun {X} w x => h0_le (quotient (b x)) fun Y y le _ => ?_, fun {Λ N A K} m => h'.minimiser_iff.1 ?_⟩
  · have := quot w x _ (h'.bdl_iff.2 y) (e X ▸ j'.mono le)
    simp only [h'.ht_eq, t, Emb.rk_eq] at this ⊢; linarith
  · replace m := h.minimiser_iff.2 m
    simp only [e]
    exact ⟨m.nonneg, ρ.const m.source, ρ.const m.mem, ρ.emb.mono (h.field _) (h.field _) m.le,
      by simp only [rawHull_hom ρ m.source (h.field _) m.nonneg, ρ.emb.exc_apply_apply (h.field _) (h.field _), m.eq]⟩

theorem Presents.exists_keeps (h : Presents v j) (h' : Presents v' j') (ρ : v.Hom v' (.refl G)) :
    ∃ σ : SitedFieldEmbedding L L', Keeps σ 1 ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), j' (σ X) = ρ.emb (j X) := by
  obtain ⟨σ, e⟩ := h'.exists_lift (ρ.emb.after j fun _ _ => h.field) fun X => ρ.field (h.field X)
  refine ⟨σ, HaarGroup.Level.scale_refl (G := G) ▸ h.keeps h' ρ e fun {X} w x Y y l => ?_, e⟩
  have := target_hom (b := -w) (e := h0 X ⊤ w) ρ (h.bdl_iff.2 x) (fun Y y l => by
    obtain ⟨Y, rfl⟩ := h.surjective y.1
    simp only [h.ht_eq, Emb.rk_eq]; linarith [le_h0 (quotient x) (h.bdl_iff.1 y) (j.le_iff.1 l) le_top w]) y l
  simp only [h.ht_eq, Emb.rk_eq, HaarGroup.Level.scale_refl] at this ⊢; linarith

theorem Presents.exists_frob (h : Presents v j) (φ : Flow v) : ∃ ψ : Frob L, ∀ t > 0, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), j (ψ.emb t X) = φ.emb t (j X) := by
  have : Nonempty (SitedFieldEmbedding L L) := ⟨.id L⟩
  have lift (t : ℝ) (p : 0 < t) : ∃ σ : SitedFieldEmbedding L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), j (σ X) = φ.emb t (j X) :=
    h.exists_lift ((φ.emb t).after j fun _ _ => h.field) fun X => (φ.hom p).field (h.field X)
  choose! σ e using lift
  refine ⟨⟨σ, fun A => j.isometry.injective (by rw [e 1 one_pos, φ.emb_one (h.field A)]),
    fun A p q => j.isometry.injective (by rw [e _ (mul_pos p q), e _ p, e _ q, φ.emb_mul p q (h.field A)]), fun {t} p => ?_, fun {A t} b one => ?_⟩, e⟩
  · refine (congrArg (Keeps (σ t)) (level_scale p)).mp (h.keeps h (φ.hom p) (e t p) fun {X} w x Y y l => ?_)
    obtain ⟨Y, rfl⟩ : ∃ Z, (φ.hom p).emb (j Z) = Y := (h.surjective ((φ.hom (inv_pos.2 p)).field y.1)).imp fun Z e => by
      simp [e, ← φ.emb_mul p (inv_pos.2 p) y.1, p.ne', φ.emb_one y.1]
    rw [(φ.hom p).subbundle_emb_iff (h.field _), h.bdl_iff] at y
    rw [(φ.hom p).emb.le_iff (h.field _) (h.field _), j.le_iff] at l
    rw [(φ.hom p).ht_eq (h.field _), (φ.hom p).emb.rk_eq (h.field _), h.ht_eq, j.rk_eq, level_scale]
    linear_combination t * le_h0 (quotient x) y l le_top w
  have p (n) := one_pos.trans_le (one n)
  replace b := h.bdl_iff.2 b
  refine h.steady (fun n => h.bdl_iff.1 (e _ (p n) A ▸ ((φ.hom (p n)).subbundle_emb_iff b.1).2 b)) fun η z => ?_
  filter_upwards [eventually_smul ((UniformlyNearlyConstantOnCells.shifts b η z).and thin_mass_pos) one_pos] with α k
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, q⟩ := k (t n)⁻¹ ⟨inv_pos.2 (p n), inv_le_one_of_one_le₀ (one n)⟩
  convert oscLe_hom (k _ (mem_shifts _)) (φ.hom (p n)) b q using 1
  · exact e _ (p n) A
  · ext; simp [(p n).le, (p n).ne']
  · simp [(p n).le, mul_left_comm (t n) η, (p n).ne']

end Grand.Base
