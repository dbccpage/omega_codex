import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CurveGroupSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.OuterActionHomomorphism

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem cg_emb {p : ℕ} [Fact p.Prime] {n : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [T2Space B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    {χ : B →* ℤ_[p]ˣ} (X : Mx χ 0 (n + 3) P E) : IsEmbedding fun e => (X.π e, fun q => e * X.j q * e⁻¹) := by
  refine (Continuous.isClosedEmbedding (X.π.continuous.prodMk (continuous_pi fun q => by fun_prop)) fun e e' h => ?_).isEmbedding
  obtain ⟨u, v⟩ := Prod.mk.inj h
  obtain ⟨g, w⟩ := (X.ex (e⁻¹ * e')).1 (by rw [map_mul, map_inv, show X.π e = X.π e' from u, inv_mul_cancel])
  have : g = 1 := em_centre layersGenusZero_holds (layerTowerIntersection_of_layersGenusZero layersGenusZero_holds tj_holds₂) X.S fun q => X.inj (by
    have : e * X.j q * e⁻¹ = e' * X.j q * e'⁻¹ := congrFun v q
    rw [map_mul, map_mul, map_inv, w, mul_inv_rev, inv_inv, mul_assoc e⁻¹, mul_assoc e⁻¹, ← mul_assoc (e' * _), ← this]; group)
  rw [this, map_one] at w
  exact inv_mul_eq_one.1 w.symm
theorem cg_holds : CurveGroupIffAction := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  refine ⟨⟨?_, ?_⟩, fun k κ _ _ _ ι ⟨ac, hK, ⟨ν⟩, _⟩ => ⟨?_, ?_⟩⟩
  · rintro ⟨F, _, _, _, M, θ, h, i, ⟨C, mc⟩, ci, a, b⟩
    refine ⟨F, _, _, ‹_›, M, C, θ, h, i, mc, ci, fun e => ?_, a, b⟩
    have := mc.1.2.2.2.1
    obtain ⟨ρ, r1, r2, -⟩ := MarkedLine.exists_surjective_restriction_to_constants θ M mc.1.2.2.1
    obtain ⟨s, hs⟩ := r2 (X.π e)
    have : X.π (i s) = X.π e := AlgEquiv.ext fun y => θ.injective ((b s y).trans (hs ▸ (r1 s y).symm))
    obtain ⟨q, hq⟩ := (X.ex (e * (i s)⁻¹)).1 (by rw [map_mul, map_inv, this, mul_inv_cancel])
    obtain ⟨u, rfl⟩ := mc.2.2.1 q
    exact ⟨u.1 * s, by rw [map_mul, ← a, hq, inv_mul_cancel_right]⟩
  · rintro ⟨F, _, _, _, M, C, θ, h, i, mc, ci, -, a, b⟩
    exact ⟨F, _, _, ‹_›, M, θ, h, i, ⟨C, mc⟩, ci, a, b⟩
  · rintro ⟨F, _, _, _, M, C, θ, h, mc, H⟩
    have := mc.1.2.2.2.1
    have : CharZero k := (ν.comp (algebraMap k κ)).charZero
    have := Ge_normal₃ M
    obtain ⟨ρ, r1, -, r3, -⟩ := MarkedLine.exists_surjective_restriction_to_constants θ M mc.1.2.2.1
    have emb := cg_emb X
    have ex : ∀ s : F ≃ₐ[M] F, ∃ e, (∀ y, ι (X.π e y) = ρ s (ι y)) ∧ ∀ u, e * X.j (h u) * e⁻¹ = X.j (h (MulAut.conjNormal s u)) := fun s => by
      obtain ⟨τ, hτ⟩ := f0_res (K := K) ι (ρ s).toRingEquiv fun c => by
        obtain ⟨d, hd⟩ := hK c
        rw [← hd]; exact (ρ s).commutes d
      obtain ⟨x, rfl⟩ := X.surj τ
      choose c hc using fun q => (X.ex (x * X.j q * x⁻¹)).1 (by rw [map_mul, map_mul, (X.ex _).2 ⟨q, rfl⟩, mul_one, map_inv, mul_inv_cancel])
      obtain ⟨q, hq⟩ := H s (ρ s) c (r1 s) ⟨x, hτ, hc⟩
      refine ⟨X.j q * x, fun y => ?_, fun u => ?_⟩
      · rw [map_mul, (X.ex _).2 ⟨q, rfl⟩, one_mul]; exact hτ y
      · rw [hq u (MulAut.conjNormal s u) rfl, map_mul, map_mul, hc, map_inv]; group
    choose f pa cj using ex
    have uq : ∀ s e, (∀ y, ι (X.π e y) = ρ s (ι y)) → (∀ u, e * X.j (h u) * e⁻¹ = X.j (h (MulAut.conjNormal s u))) → e = f s := fun s e a b =>
      emb.injective (Prod.ext (AlgEquiv.ext fun y => ι.injective ((a y).trans (pa s y).symm)) (funext (mc.2.2.1.forall.2 fun u => (b u).trans (cj s u).symm)))
    have mul : ∀ a b, f (a * b) = f a * f b := fun a b => (uq _ _ (fun y => by rw [map_mul, AlgEquiv.mul_apply, pa, pa, map_mul]; rfl) fun u => by
      rw [map_mul, MulAut.mul_apply, ← cj, ← cj]; group).symm
    refine ⟨F, _, _, ‹_›, M, θ, h, MonoidHom.mk' f mul, ⟨C, mc⟩, emb.continuous_iff.2 (Continuous.prodMk ?_ (continuous_pi (mc.2.2.1.forall.2 fun u => ?_))), fun s => uq _ _ (fun y => ?_) fun u => ?_,
      fun s y => (congrArg θ (pa s y)).trans (r1 s _)⟩
    · exact continuous_to_galoisGroup_of_eventually_eq _ fun t z => (eventually_algEquiv_apply_eq₂ t (θ (ι z))).mono fun s e => ι.injective ((pa s z).trans (.trans (θ.injective ((r1 s _).trans (e.trans (r1 t _).symm))) (pa t z).symm))
    · exact ((X.j.continuous.comp mc.2.1).comp (continuous_induced_rng.2 (by fun_prop : Continuous fun s : F ≃ₐ[M] F => s * u.1 * s⁻¹))).congr fun s => (cj s u).symm
    · rw [(X.ex _).2 ⟨_, rfl⟩, (r3 _).2 s.2]; rfl
    · rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]; rfl
  · rintro ⟨F, _, _, _, M, θ, h, i, ⟨C, mc⟩, -, a, b⟩
    refine ⟨F, _, _, ‹_›, M, C, θ, h, mc, fun s σ c hs ⟨e, h1, h2⟩ => ?_⟩
    have : X.π (i s) = X.π e := AlgEquiv.ext fun y => ι.injective (θ.injective ((b s y).trans ((hs _).symm.trans (congrArg θ (h1 y).symm))))
    obtain ⟨q, hq⟩ := (X.ex (i s * e⁻¹)).1 (by rw [map_mul, map_inv, this, mul_inv_cancel])
    refine ⟨q, fun u v w => X.inj ?_⟩
    rw [map_mul, map_mul, map_inv, h2, hq, a, a, w, map_mul, map_mul, map_inv]; group
end ProPGrothendieck.AbsoluteGenusZero
