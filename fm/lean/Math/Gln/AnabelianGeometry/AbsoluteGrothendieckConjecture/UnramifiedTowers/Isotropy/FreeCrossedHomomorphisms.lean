import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.CupCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.RelatorCupFormula

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CrossedHomIsotropy
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem relG_eq_mul_ofFn_prod {G : Type} [Group G] {r : ℕ} (s : Gen 0 (r + 1) → G) :
    surfaceRelator₄ s = s (gx 0) * (List.ofFn fun i : Fin r => s (gx i.succ)).prod := by
  simp [surfaceRelator₄, List.ofFn_succ]

theorem exists_pres_of_freeP {G : Type} [Group G] [TopologicalSpace G] (h : IsFreeProP p (⊤ : Subgroup G)) :
    ∃ (r : ℕ) (s : Gen 0 (r + 1) → G), Pres p s := by
  obtain ⟨r, a, ha⟩ := h
  let up : G →* (⊤ : Subgroup G) := (MonoidHom.id G).codRestrict ⊤ fun x => Subgroup.mem_top x
  have hup : Continuous up := continuous_id.subtype_mk _
  refine ⟨r, Sum.elim Fin.elim0 (Sum.elim Fin.elim0
    (Fin.cons (List.ofFn fun i : Fin r => (a i : G)).prod⁻¹ fun i : Fin r => (a i : G))), ?_, ?_⟩
  · rw [relG_eq_mul_ofFn_prod]
    simp
  · intro P _ _ hP σ hσ
    rw [relG_eq_mul_ofFn_prod] at hσ
    obtain ⟨t, ⟨ht1, ht2⟩, hu⟩ := ha P hP fun i => σ (gx i.succ)
    have ht3 : ∀ i, (t.comp up) (a i : G) = σ (gx i.succ) := fun i => ht2 i
    refine ⟨t.comp up, ⟨ht1.comp_continuous hup, ?_⟩, fun t' ht' => ?_⟩
    · rintro (i | i | c)
      · exact i.elim0
      · exact i.elim0
      · refine Fin.cases ?_ (fun i => ?_) c
        · show (t.comp up) (List.ofFn fun i : Fin r => (a i : G)).prod⁻¹ = _
          rw [map_inv, map_list_prod, List.map_ofFn, eq_inv_of_mul_eq_one_left hσ]
          congr 3
          exact funext ht3
        · exact ht3 i
    · have e := hu (t'.comp (⊤ : Subgroup G).subtype)
        ⟨ht'.1.comp_continuous continuous_subtype_val, fun i => ht'.2 (gx i.succ)⟩
      rw [← e]
      rfl

theorem ev_z_eq_zero_of_relG_eq_one (hS : Sec_Cut p) {V G : Type} [Group V] [TopologicalSpace V] [CompactSpace V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (π : V →* G) (hπ : Continuous π) (hs : Function.Surjective π) (hP : ProP p G)
    (hF : IsFreeProP p (⊤ : Subgroup G)) {R : Type} [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R] (hR : IsCoef p R)
    (ψ : V →* Rˣ) (hψ : Continuous fun v : V => (ψ v : R)) (φ φ' : V → R) (hφ : IsCoc ψ φ) (hφ' : IsCoc ψ⁻¹ φ')
    (hk : ∀ v, π v = 1 → ψ v = 1 ∧ φ v = 0 ∧ φ' v = 0) {g n : ℕ} (S : Gen g n → V) (hr : surfaceRelator₄ S = 1)
    (hc : ∀ c, π (S (gx c)) = 1) : (ev (ψ ∘ S) (φ ∘ S) (φ' ∘ S)).z = 0 := by
  obtain ⟨r, s, hs0⟩ := exists_pres_of_freeP hF
  have hq : Topology.IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hs
  let j : G → V := Function.surjInv hs
  have hj : ∀ v, ψ (j (π v)) = ψ v ∧ φ (j (π v)) = φ v ∧ φ' (j (π v)) = φ' v := fun v => by
    have h1 : π (v⁻¹ * j (π v)) = 1 := by
      rw [map_mul, map_inv, show π (j (π v)) = π v from Function.surjInv_eq hs _, inv_mul_cancel]
    obtain ⟨a1, a2, a3⟩ := hk _ h1
    have e : j (π v) = v * (v⁻¹ * j (π v)) := by group
    refine ⟨?_, ?_, ?_⟩
    · rw [e, map_mul, a1, mul_one]
    · rw [e, hφ.2, a2, mul_zero, add_zero]
    · rw [e, hφ'.2, a3, mul_zero, add_zero]
  let ψ1 : G →* Rˣ := MonoidHom.mk' (fun x => ψ (j x)) fun x y => by
    obtain ⟨v, rfl⟩ := hs x
    obtain ⟨w, rfl⟩ := hs y
    rw [← map_mul, (hj _).1, (hj _).1, (hj _).1, map_mul]
  have e1 : ∀ v, ψ1 (π v) = ψ v := fun v => (hj v).1
  have c1 : Continuous fun x : G => (ψ1 x : R) := hq.continuous_iff.mpr (by
    simpa only [Function.comp_def, e1] using hψ)
  have c2 : IsCoc ψ1 fun x => φ (j x) := ⟨hq.continuous_iff.mpr (by
    simpa only [Function.comp_def, fun v => (hj v).2.1] using hφ.1), fun x y => by
      obtain ⟨v, rfl⟩ := hs x
      obtain ⟨w, rfl⟩ := hs y
      beta_reduce
      rw [← map_mul, (hj _).2.1, (hj _).2.1, (hj _).2.1, e1, hφ.2]⟩
  have c3 : IsCoc ψ1⁻¹ fun x => φ' (j x) := ⟨hq.continuous_iff.mpr (by
    simpa only [Function.comp_def, fun v => (hj v).2.2] using hφ'.1), fun x y => by
      obtain ⟨v, rfl⟩ := hs x
      obtain ⟨w, rfl⟩ := hs y
      beta_reduce
      rw [← map_mul, (hj _).2.2, (hj _).2.2, (hj _).2.2, MonoidHom.inv_apply, e1, hφ'.2, MonoidHom.inv_apply]⟩
  obtain ⟨z, -, hz⟩ := exists_continuous_cup_primitive s hP hs0 (Nat.succ_pos r) hS hR ψ1 c1 _ _ c2 c3
  have hz' : ∀ v w : V, z (π (v * w)) = z (π v) + z (π w) + φ' v * ψ v * φ w := fun v w => by
    rw [map_mul, hz, (hj _).2.2, (hj _).2.1, e1]
  have hz1 : z 1 = 0 := by
    have h := hz' 1 1
    rw [mul_one, map_one, crossedHom_map_one_eq_zero ψ φ hφ.2] at h
    linear_combination -h
  have h := rel_z ψ φ φ' (fun v => z (π v)) hφ.2 hφ'.2 (fun _ _ => 0) rfl
    (fun v w => by rw [hz', add_zero]) S hr (fun _ => 0) (fun _ _ => by ring)
  simpa [hc, hz1] using h

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.CrossedHomIsotropy
