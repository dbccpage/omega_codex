import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Transfer

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module TrivSqZeroExt Filter
open scoped Classical
theorem matrixCoboundaries_map_le_vm {A C U S : Type} [Fintype S] [CommRing A] [CommRing C] (e : A →+* C) (ρ : U → Matrix S S A) : MatrixCoboundaries₂ (fun x => (ρ x).map e) ≤ vm e (MatrixCoboundaries₂ ρ) := by
  rintro _ ⟨a, rfl⟩
  rw [pi_eq_sum_univ' a, map_sum]
  exact sum_mem fun i _ => by
    rw [map_smul]; exact smul_mem _ _ (subset_span ⟨_, ⟨Pi.single i 1, rfl⟩, funext₂ fun x T => by simp [one_apply, Pi.single_apply, apply_ite e]⟩)
theorem mem_Zc_iff_mem_Zr_unit {A U : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Group U] [TopologicalSpace U] {θ : U →* A} {c} : c ∈ ContinuousTwistedCocycles θ ↔ (fun x _ => c x) ∈ MatrixCocycles₃ fun x => of fun _ _ : Unit => θ x := by
  simp [mem_continuousTwistedCocycles_iff₂, mem_matrixCocycles_iff, continuous_pi_iff, funext_iff, mulVec, dotProduct]
variable {p : ℕ} [Fact p.Prime] {A P U S J : Type} [CommRing A] [TopologicalSpace A] [Group U] [TopologicalSpace U] {ev : P → A →+* ℂ_[p]} [Fintype S] [Fintype J] {r : S → ℕ} {o : S} {N : Set (U → U)}
def dm2 (ρ : U → Matrix S S ℂ_[p]) (ξ : U → ℂ_[p]) (x : U) : Matrix (S ⊕ S) (S ⊕ S) ℂ_[p] := fromBlocks (ρ x) 0 (ξ x • ρ x) (ρ x)
def io : (S → DualNumber ℂ_[p]) →ₗ[ℂ_[p]] S ⊕ S → ℂ_[p] := ⟨⟨fun a => Sum.elim (fst ∘ a) (snd ∘ a), fun _ _ => by ext (_ | _) <;> rfl⟩, fun _ _ => by ext (_ | _) <;> rfl⟩
def IsJetAt (ev : P → A →+* ℂ_[p]) (Ψ : P) (e : A →+* DualNumber ℂ_[p]) : Prop := ∃ (Q : ℕ → P) (t : ℕ → ℂ_[p]), ∀ f, (e f).fst = ev Ψ f ∧ Tendsto (fun n => t n * (ev (Q n) f - ev Ψ f)) atTop (nhds (e f).snd)
variable {Ψ : P} {e : A →+* DualNumber ℂ_[p]} (j : IsJetAt ev Ψ e) {ρ : U → Matrix S S A} {ξ : U → ℂ_[p]} (h : ∀ x T J, (e (ρ x T J)).snd = ξ x * ev Ψ (ρ x T J))
include j h
omit [TopologicalSpace A] [Group U] [TopologicalSpace U] in
theorem io_map_mulVec (x a) : io ((ρ x).map e *ᵥ a) = dm2 (pv (ev Ψ) ρ) ξ x *ᵥ io a := by
  obtain ⟨_, _, j⟩ := j
  ext (T | T) <;> simp [io, dm2, mulVec, dotProduct, fst_sum, snd_sum, j, h, Finset.sum_add_distrib, add_comm, mul_comm]
variable [IsTopologicalRing A] [IsTopologicalGroup U] [CompactSpace U] (z : ξ ∈ ContinuousTwistedCocycles (1 : Pt p U))
include z
theorem map_mem_matrixCocycles_of_continuousAction (ba : LimitCocycleContinuous) (c : ∀ Ψ, Continuous (ev Ψ)) (k : IsContinuousMatrixAction ρ) {b} (m : b ∈ MatrixCocycles₃ ρ) : (e ∘ b ·) ∈ MatrixCocycles₃ fun x => (ρ x).map e := by
  have q : ∀ x y, e ∘ b (x * y) = e ∘ b x + (ρ x).map e *ᵥ e ∘ b y := fun x y => funext fun T => by simp [(mem_matrixCocycles_iff.1 m).2, RingHom.map_mulVec]
  have i := io_map_mulVec j h
  obtain ⟨Q, t, j⟩ := j
  obtain ⟨k1, k2, k3⟩ := k.e _ (c Ψ)
  obtain ⟨z, z'⟩ := mem_continuousTwistedCocycles_iff₂.1 z
  have u := fun Ψ T => (c Ψ).comp ((continuous_apply T).comp (mem_matrixCocycles_iff.1 m).1)
  have := ba p U _ (dm2 (pv (ev Ψ) ρ) ξ) (fun x => io (e ∘ b x)) (fun n x => Sum.elim (ev Ψ ∘ b x) fun T => t n * (ev (Q n) (b x T) - ev Ψ (b x T))) (.matrix_fromBlocks k1 continuous_const (z.smul k1) k1)
    (by simp [dm2, k2, show ξ 1 = 0 by simpa using z' 1 1]; congr!) (fun x y => ⟨by simp [dm2, k3, z', fromBlocks_multiply, add_smul], by rw [q, map_add, i]⟩)
    (fun n => continuous_pi (Sum.rec (u Ψ) fun T => continuous_const.mul ((u _ T).sub (u Ψ T)))) (tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 (Sum.rec (fun T => tendsto_const_nhds_iff.2 (j _).1.symm) fun T => (j _).2))
  exact mem_matrixCocycles_iff.2 ⟨continuous_pi fun T => ((continuous_apply (Sum.inl T)).comp this).prodMk ((continuous_apply (Sum.inr T)).comp this), q⟩
theorem xa_pt [T2Space A] [IsDomain A] [IsNoetherianRing A] (ba : LimitCocycleContinuous) {θ : S → U →* A} {x : J → U} {W : Submodule A (U → A)} {M} (t : TriangularFamily₂ ev ρ r θ x) (z0 : r o = 0) [Module.Finite A W] (F : FractionFieldSection ρ N o W M) (k : finrank A W ≤ finrank ℂ_[p] (vs (ev Ψ) W))
    {d} (d0 : ev Ψ d ≠ 0) (on : ∀ c ∈ W, ∃ b ∈ M, (b · o) = d • c) (zw : ∀ s ∈ ContinuousTwistedCocycles (θ o), ∀ k ∈ N, s ∘ k - s ∈ W) (zs : ContinuousTwistedCocycles (pc (ev Ψ) (θ o)) ≤ vs (ev Ψ) (ContinuousTwistedCocycles (θ o))) {σ} (hσ : ∀ y, σ y = !![ev Ψ (θ o y), 0; ev Ψ (θ o y) * ξ y, ev Ψ (θ o y)]) :
    ∃ L ≤ MatrixCocycles₃ (dm2 (pv (ev Ψ) ρ) ξ), (∀ b ∈ L, (∀ k ∈ N, b ∘ k ∈ L) ∧ ((fun y => b y ∘ ![.inl o, .inr o]) ∈ MatrixCoboundaries₂ σ → b ∈ MatrixCoboundaries₂ (dm2 (pv (ev Ψ) ρ) ξ))) ∧
      ∀ β ∈ MatrixCoboundaries₂ σ ⊔ span _ {d | ∃ k ∈ N, ∃ c ∈ MatrixCocycles₃ σ, d = c ∘ k - c}, ∃ b ∈ L, (fun y => b y ∘ ![.inl o, .inr o]) = β := by
  have i := io_map_mulVec j h
  have j1 : ∀ f, (e f).fst = ev Ψ f := fun f => (j.choose_spec.choose_spec f).1
  have un : ∀ a, ev Ψ a ≠ 0 → IsUnit (e a) := fun a n => isUnit_iff_isUnit_fst.2 (j1 a ▸ n.isUnit)
  have h0 : ∀ y, (e (θ o y)).snd = ξ y * ev Ψ (θ o y) := fun y => t.dg y o ▸ h y o o
  let κ : (U → Fin 2 → ℂ_[p]) →ₗ[ℂ_[p]] U → DualNumber ℂ_[p] := (LinearEquiv.finTwoArrow ℂ_[p] ℂ_[p]).toLinearMap.compLeft U
  have k1 : ∀ y (a : Fin 2 → ℂ_[p]), LinearEquiv.finTwoArrow ℂ_[p] ℂ_[p] (σ y *ᵥ a) = e (θ o y) * (inl (a 0) + inr (a 1) : DualNumber ℂ_[p]) := fun y a => Prod.ext (show (σ y *ᵥ a) 0 = TrivSqZeroExt.fst _ by simp [hσ, j1, vecHead]) (show (σ y *ᵥ a) 1 = TrivSqZeroExt.snd _ by simp [hσ, j1, h0, vecHead, vecTail]; ring)
  have k2 : ∀ a : Fin 2 → ℂ_[p], LinearEquiv.finTwoArrow ℂ_[p] ℂ_[p] a = (inl (a 0) + inr (a 1) : DualNumber ℂ_[p]) := fun a => (inl_fst_add_inr_snd_eq _).symm
  have kb : ∀ β ∈ MatrixCoboundaries₂ σ, κ β ∈ TwistedCoboundaries (e.toMonoidHom.comp (θ o)) := fun β m => (mem_matrixCoboundaries_iff.1 m).elim fun a u => mem_coboundaries_iff_exists_mul_sub_one.2 ⟨inl (a 0) + inr (a 1), fun y => (congrArg _ (u y)).trans ((map_sub ..).trans ((congrArg₂ _ (k1 y a) (k2 a)).trans
    (show _ * _ - _ = (_ : DualNumber ℂ_[p]) * (e (θ o y) - 1) by ring)))⟩
  have bm := (matrixCoboundaries_map_le_vm e ρ).trans (span_mono (Set.image_mono F.bo))
  have l : LinearMap.range (bt _ U o ∘ₗ M.subtype) ≤ W := by rintro _ ⟨s, rfl⟩; exact F.w _ s.2
  have := Module.Finite.of_injective _ (inclusion_injective l)
  refine ⟨((vm e M).restrictScalars ℂ_[p]).map (io.compLeft U), map_le_iff_le_comap.2 fun b m => ?_, ?_, fun β m => ?_⟩
  · obtain ⟨a, b⟩ := mem_matrixCocycles_iff.1 (specializedSpan_le_of_forall_mem (fun b m => map_mem_matrixCocycles_of_continuousAction j h z ba t.cv t.rp (F.zr m)) m)
    exact mem_matrixCocycles_iff.2 ⟨continuous_pi (Sum.rec (fun T => ((continuous_apply T).comp a).fst) fun T => ((continuous_apply T).comp a).snd), fun x y => (congrArg io (b x y)).trans (by rw [map_add, i]; rfl)⟩
  · rintro _ ⟨b, m, rfl⟩
    refine ⟨fun l u => ⟨b ∘ l, map_mem_of_mem_span_of_forall m (.funLeft _ _ l) _ (Set.forall_mem_image.2 fun b m => comp_mem_vm _ (F.st b m l u)), rfl⟩, fun u => (mem_matrixCoboundaries_iff.1 (mem_matrixCoboundaries_of_entry_mem (tri_e t.tr e) z0 (θ := e.toMonoidHom.comp (θ o)) (fun y => congrArg e (t.dg y o)) bm
      (fun b m => snd_mem_of_mem_span_of_fst_eq_zero (ev Ψ) e un _ ((sv _).comp M.subtype) _ W rfl l (k.trans (finrank_mono (valueSpan_le fun c m => (on c m).elim fun b u => (smul_mem_iff _ d0).1 (by
        convert comp_mem_valueSpan (ev Ψ) (LinearMap.mem_range_self (bt A U o ∘ₗ M.subtype) ⟨b, u.1⟩) using 1; ext y; simp [congrFun u.2 y])))) _ (fun s i => map_mem_matrixCoboundaries _ (F.ij _ s.2 i)) (y := (_, b))
        (map_mem_of_mem_span_of_forall m ((bt _ U o).prod .id) _ (Set.forall_mem_image.2 fun b m => subset_span ⟨⟨b, m⟩, rfl⟩))) m (kb _ u))).elim fun a w => mem_matrixCoboundaries_iff.2 ⟨io a, fun y => (congrArg io (w y)).trans (by rw [map_sub, i])⟩⟩
  suffices κ β ∈ (vm e M).map (bt _ U o) from this.elim fun b u => ⟨_, ⟨b, u.1, rfl⟩, funext fun y => (LinearEquiv.finTwoArrow ℂ_[p] ℂ_[p]).injective (congrFun u.2 y)⟩
  refine (sup_le (c := (((vm e M).map (bt _ U o)).restrictScalars ℂ_[p]).comap κ) (fun β m => ((mem_coboundaries_iff_entry_matrixCoboundary (θ := e.toMonoidHom.comp (θ o)) (tri_e t.tr e) z0 fun y => congrArg e (t.dg y o)).1 (kb β m)).imp fun b u => ⟨bm u.1, u.2⟩) (span_le.2 ?_)) m
  rintro _ ⟨l, u, c, m, rfl⟩
  let Z := span (DualNumber ℂ_[p]) ((e ∘ ·) '' (ContinuousTwistedCocycles (θ o) : Set (U → A)))
  have zz : Z ≤ ContinuousTwistedCocycles (e.toMonoidHom.comp (θ o)) := span_le.2 (Set.forall_mem_image.2 fun s m => mem_Zc_iff_mem_Zr_unit.2 (map_mem_matrixCocycles_of_continuousAction j (ρ := fun y => of fun _ _ : Unit => θ o y) (fun y _ _ => h0 y) z ba t.cv
    ⟨continuous_matrix fun _ _ => funext (t.dg · o) ▸ t.rp.1.matrix_elem o o, by ext; simp, fun _ _ => by ext; simp [mul_apply]⟩ (mem_Zc_iff_mem_Zr_unit.1 m)))
  have zf : ∀ c ∈ ContinuousTwistedCocycles (pc (ev Ψ) (θ o)), ∃ γ ∈ Z, fst ∘ γ = c := fun c m => valueSpan_le (P := (Z.restrictScalars ℂ_[p]).map ((fstHom ℂ_[p] _ _).toLinearMap.compLeft U)) (fun s m => ⟨_, subset_span ⟨s, m, rfl⟩, funext fun y => j1 _⟩) (zs m)
  have kc : κ c ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp (θ o)) := mem_continuousTwistedCocycles_iff₂.2 ⟨((continuous_apply 0).comp (mem_matrixCocycles_iff.1 m).1).prodMk ((continuous_apply 1).comp (mem_matrixCocycles_iff.1 m).1), fun a b =>
    (congrArg _ ((mem_matrixCocycles_iff.1 m).2 a b)).trans ((map_add ..).trans (congrArg _ ((k1 ..).trans (congrArg _ (k2 _).symm))))⟩
  obtain ⟨γ, g1, g2⟩ := zf (fst ∘ κ c) (mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 kc).1.fst, fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 kc).2, j1]⟩)
  obtain ⟨a1, a2⟩ := mem_continuousTwistedCocycles_iff₂.1 (sub_mem kc (zz g1))
  have a0 : ∀ y, ((κ c - γ) y).fst = 0 := fun y => sub_eq_zero.2 (congrFun g2 y).symm
  obtain ⟨γ', g3, g4⟩ := zf (snd ∘ (κ c - γ)) (mem_continuousTwistedCocycles_iff₂.2 ⟨a1.snd, fun a b => by simp only [Function.comp, a2, snd_add, DualNumber.snd_mul, a0]; simp [j1]⟩)
  have : κ c ∈ Z := (sub_mem_iff_left _ g1).1 (by convert Z.smul_mem DualNumber.eps g3 using 1; ext y; exacts [(a0 y).trans (by simp), (congrFun g4 y).symm.trans (by simp)])
  exact map_mem_of_mem_span_of_forall this (LinearMap.funLeft _ _ l - .id) ((vm e M).map (bt _ U o)) (Set.forall_mem_image.2 fun s m => (on _ (zw s m l u)).elim fun b w => (smul_mem_iff_of_isUnit _ (un d d0)).1 ⟨_, comp_mem_vm e w.1, funext fun y => by simp [congrFun w.2 y, mul_sub]⟩)
end ProPGrothendieck.VirtuallySolubleAction
