import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.FractionFieldSections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module
open scoped Classical
theorem exists_prime_dvd_map_eq_zero {A C : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field C] (e : A →+* C) (d : A) : d ≠ 0 → e d = 0 → ∃ f, Prime f ∧ f ∣ d ∧ e f = 0 := by
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ x u => exact fun _ h => ((u.map e).ne_zero h).elim
  | h₃ a f n q ih => exact fun _ h => (mul_eq_zero.1 ((map_mul ..).symm.trans h)).elim (⟨f, q, dvd_mul_right .., ·⟩) fun h => (ih n h).imp fun _ o => ⟨o.1, o.2.1.mul_left _, o.2.2⟩
def sv {A C U S : Type} [CommRing A] [CommRing C] (e : A →+* C) : (U → S → A) →ₛₗ[e] U → S → C := ⟨⟨fun b x => e ∘ b x, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
abbrev bt (A U : Type) {S : Type} [CommRing A] (o : S) : (U → S → A) →ₗ[A] U → A := (LinearMap.proj o : (S → A) →ₗ[A] A).compLeft U
theorem valueSpan_le {A C J : Type} [CommRing A] [Field C] {e : A →+* C} {W : Submodule A (J → A)} {P} (h : ∀ b ∈ W, e ∘ b ∈ P) : vs e W ≤ P := span_le.2 (Set.forall_mem_image.2 h)
theorem map_comp_mem_coboundaries {A C U : Type} [CommRing A] [CommRing C] [Group U] (e : A →+* C) {θ : U →* A} {c} (h : c ∈ TwistedCoboundaries θ) : e ∘ c ∈ TwistedCoboundaries (e.toMonoidHom.comp θ) := (mem_coboundaries_iff_exists_mul_sub_one.1 h).elim fun a h => mem_coboundaries_iff_exists_mul_sub_one.2 ⟨e a, fun y => by simp [h]⟩
variable {p : ℕ} [Fact p.Prime] {A P U S J : Type} [CommRing A] [TopologicalSpace A] [Group U] [TopologicalSpace U] {ev : P → A →+* ℂ_[p]} [Fintype S] [Fintype J] {r : S → ℕ} {o : S} {N : Set (U → U)}
  [IsTopologicalRing A] [T2Space A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] {ρ : U → Matrix S S A} {θ : S → U →* A} {x : J → U} {W : Submodule A (U → A)} {M : Submodule A (U → S → A)}
theorem TriangularFamily₂.xb (t : TriangularFamily₂ ev ρ r θ x) (v : HasCocycleRelationMatrix ev ρ x) (z : r o = 0) [Module.Finite A W] (bw : TwistedCoboundaries (θ o) ≤ W) (sw : ∀ k ∈ N, (∀ c ∈ W, c ∘ k ∈ W) ∧ ∀ b ∈ MatrixCocycles₃ ρ, b ∘ k ∈ MatrixCocycles₃ ρ ∧ ρ ∘ k = ρ) (F : FractionFieldSection ρ N o W M) (Ψ₀ : P)
    (k : finrank A W ≤ finrank ℂ_[p] (vs (ev Ψ₀) W)) (np : ∀ Ψ f, RingHom.ker (ev Ψ) = Ideal.span {f} → ev Ψ₀ f = 0 → ∀ T ≠ o, HasNoInvariantMap N (pc (ev Ψ) (θ o)) (pc (ev Ψ) (θ T)) (vs (ev Ψ) W)) :
    (∃ d, ev Ψ₀ d ≠ 0 ∧ ∀ c ∈ W, ∃ b ∈ M, (b · o) = d • c) ∧ IsInvariantSectionGraph (pv (ev Ψ₀) ρ) N o (vs (ev Ψ₀) W) (vm (ev Ψ₀) M) := by
  have bo := fun {c} => mem_coboundaries_iff_entry_matrixCoboundary t.tr z (t.dg · o) (c := c)
  have b1 : ⇑(θ o) - 1 ∈ TwistedCoboundaries (θ o) := subset_span rfl
  obtain ⟨d, d0, h⟩ : ∃ d : A, ev Ψ₀ d ≠ 0 ∧ ∀ c ∈ W, ∃ b ∈ M, (b · o) = d • c := by
    obtain ⟨d, d0, h⟩ := F.on
    induction d using WellFounded.induction (wellFounded_dvdNotUnit (α := A)) with
    | _ d ih =>
      by_cases n : ev Ψ₀ d = 0
      swap; · exact ⟨d, n, h⟩
      obtain ⟨f, q, ⟨d, rfl⟩, f0⟩ := exists_prime_dvd_map_eq_zero _ d d0 n
      refine ih d ⟨right_ne_zero_of_mul d0, f, q.not_unit, mul_comm ..⟩ (right_ne_zero_of_mul d0) fun c m => ?_
      obtain ⟨Ψ, e⟩ := t.gp _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
      have f1 : ev Ψ f = 0 := e.ge (Ideal.mem_span_singleton_self f)
      let E := W.prod M ⊓ (TwistedCoboundaries (θ o)).comap (bt _ U o ∘ₗ .snd _ _ _ - (f * d) • .fst _ _ _)
      have g : ∀ c ∈ W, ∀ b ∈ M, (b · o) = (f * d) • c → (c, b) ∈ E := fun c u b w y => ⟨⟨u, w⟩, show (b · o) - _ ∈ TwistedCoboundaries _ by rw [y]; simp⟩
      let π := LinearMap.fst _ _ _ ∘ₗ E.subtype
      let y := (sv (ev Ψ)).comp (LinearMap.snd _ _ _ ∘ₗ E.subtype)
      obtain ⟨b, u, w⟩ := h c m
      obtain ⟨a, a1, a2⟩ := t.md e (snd_mem_matrixCoboundaries (θ := fun T => pc (ev Ψ) (θ T)) (tri_e t.tr _) (fun y T => congrArg _ (t.dg y T)) (fun T => (t.ne e T).elim fun i n => DFunLike.ne_iff.2 ⟨_, n⟩) (np Ψ f e f0) (span _ (Set.range fun s => (ev Ψ ∘ π s, y s)))
        (fun c m => (valueSpan_le (P := map (.fst _ _ _) (span _ (Set.range fun s => (ev Ψ ∘ π s, y s)))) (fun c m => (h c m).elim fun b u => ⟨_, subset_span ⟨⟨_, g c m b u.1 u.2⟩, rfl⟩, rfl⟩) m).elim fun w u => ⟨w.2, u.2 ▸ u.1⟩)
        (fun b m => map_mem_of_mem_span_of_forall (matrixCoboundaries_map_le_vm_of_field _ ρ m) (.inr _ _ _) (span _ (Set.range fun s => (ev Ψ ∘ π s, y s))) (Set.forall_mem_image.2 fun b m => subset_span ⟨⟨(0, b), ⟨zero_mem _, F.bo m⟩, by simpa using bo.2 ⟨b, m, show _ = bt A U o b from rfl⟩⟩, Prod.ext (funext fun _ => map_zero _) rfl⟩))
        (fun w m => ⟨map_mem_of_mem_span_of_forall m (.fst _ _ _) _ (Set.forall_mem_range.2 fun s => comp_mem_valueSpan _ s.2.1.1), map_mem_of_mem_span_of_forall m (.snd _ _ _) _ (Set.forall_mem_range.2 fun s => map_mem_matrixCocycles _ (t.cv Ψ) (F.zr s.2.1.2)),
          map_mem_of_mem_span_of_forall m (bt _ U o ∘ₗ .snd _ _ _) _ (Set.forall_mem_range.2 fun s => show (fun x => ev Ψ (s.1.2 x o)) ∈ TwistedCoboundaries _ by convert map_comp_mem_coboundaries (ev Ψ) s.2.2 using 1; ext; simp [f1]), fun i => (mem_coboundaries_iff_exists_mul_sub_one.1 i).elim fun a i => by
            simpa [y] using fr_ker (ev Ψ) π y W W (le_antisymm (by rintro _ ⟨s, rfl⟩; exact s.2.1.1) fun c m => (h c m).elim fun b u => ⟨⟨_, g c m b u.1 u.2⟩, rfl⟩) le_rfl
              (k.trans ((fr_le _ W).2 _ (e.trans_le ((Ideal.span_singleton_le_iff_mem _).2 f0)))) _ (fun s i => map_mem_matrixCoboundaries _ (mem_matrixCoboundaries_of_entry_mem t.tr z (t.dg · o) F.bo F.ij s.2.1.2 (show bt A U o s.1.2 ∈ _ by simpa [show s.1.1 = 0 from i] using s.2.2)))
              (sub_mem m (smul_mem _ a (subset_span ⟨⟨(_, 0), ⟨bw b1, zero_mem _⟩, by simpa using smul_mem _ _ b1⟩, rfl⟩))) (funext fun y => by simp [π, i]),
          fun l i => map_mem_of_mem_span_of_forall m (.prodMap (.funLeft _ _ l) (.funLeft _ _ l)) _ (Set.forall_mem_range.2 fun s => subset_span ⟨⟨(s.1.1 ∘ l, s.1.2 ∘ l), ⟨(sw l i).1 _ s.2.1.1, F.st _ s.2.1.2 l i⟩,
            (bo.1 s.2.2).elim fun c w => bo.2 ⟨c ∘ l, ((sw l i).2 0 (zero_mem _)).2 ▸ precomp_mem_matrixCoboundaries l w.1, congrArg (· ∘ l) w.2⟩⟩, rfl⟩)⟩) _ (subset_span ⟨⟨_, g c m b u w⟩, rfl⟩))
      obtain ⟨s, s1, s2⟩ := t.dv v q.ne_zero (sub_mem (F.zr u) (t.rp.bo a1)) a2
      obtain ⟨α, a3⟩ := mem_coboundaries_iff_exists_mul_sub_one.1 (bo.2 ⟨a, a1, rfl⟩)
      have s3 : ∀ y, f * d * c y - α * (θ o y - 1) = f * s y o := fun y => by simpa [congrFun w y, a3 y] using congrFun (congrFun s2 y) o
      obtain ⟨α, rfl⟩ : f ∣ α := (t.ne e o).elim fun i n => Ideal.mem_span_singleton.1 (e.le (by simpa [f1, sub_eq_zero, n] using congrArg (ev Ψ) (s3 (x i))))
      obtain ⟨β, b2, b3⟩ := bo.1 (smul_mem _ α b1)
      have s4 : ((s + β) · o) = d • c := funext fun y => mul_left_cancel₀ q.ne_zero (by simp only [Pi.add_apply, congrFun b3 y, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; linear_combination -s3 y)
      exact ⟨_, F.sa f q.ne_zero _ (add_mem s1 (t.rp.bo b2)) (s4 ▸ smul_mem _ d m) (by rw [smul_add, ← s2]; exact add_mem (sub_mem u (F.bo a1)) (smul_mem _ _ (F.bo b2))), s4⟩
  have q : ∀ {P : Submodule ℂ_[p] _}, (∀ b ∈ M, ev Ψ₀ ∘ (b · o) ∈ P) → vs (ev Ψ₀) W ≤ P := fun a => valueSpan_le fun c m => (h c m).elim fun b u => (smul_mem_iff _ d0).1 (by convert a b u.1 using 1; rw [u.2]; ext; simp)
  have l : LinearMap.range (bt _ U o ∘ₗ M.subtype) ≤ W := by rintro _ ⟨s, rfl⟩; exact F.w _ s.2
  have := Module.Finite.of_injective _ (inclusion_injective l)
  exact ⟨⟨d, d0, h⟩, (matrixCoboundaries_map_le_vm_of_field _ ρ).trans (span_mono (Set.image_mono F.bo)), specializedSpan_le_of_forall_mem fun b m => map_mem_matrixCocycles _ (t.cv _) (F.zr m), fun c => ⟨fun m => q (P := map (bt _ U o) _) (fun b m => ⟨_, comp_mem_vm _ m, rfl⟩) m,
    fun ⟨b, m, e⟩ => e ▸ map_mem_of_mem_span_of_forall m (bt _ U o) _ (Set.forall_mem_image.2 fun b m => comp_mem_valueSpan _ (F.w b m))⟩, fun b m => ⟨fr_ker (ev Ψ₀) _ ((sv _).comp M.subtype) _ W rfl l (k.trans (finrank_mono (q fun b m => comp_mem_valueSpan _ ⟨⟨b, m⟩, rfl⟩))) _
      (fun s i => map_mem_matrixCoboundaries _ (F.ij _ s.2 i)) (y := (_, b)) (map_mem_of_mem_span_of_forall m ((bt _ U o).prod .id) _ (Set.forall_mem_image.2 fun b m => subset_span ⟨⟨b, m⟩, rfl⟩)), fun l i => map_mem_of_mem_span_of_forall m (.funLeft _ _ l) _ (Set.forall_mem_image.2 fun b m => comp_mem_vm _ (F.st b m l i))⟩⟩
end ProPGrothendieck.VirtuallySolubleAction
