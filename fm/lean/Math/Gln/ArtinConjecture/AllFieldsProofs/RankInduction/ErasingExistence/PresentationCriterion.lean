import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.JacobianCriterion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open IsLocalRing ArtinSoluble.CA MvPowerSeries Function ArtinAllFields.EF ArtinAllFields.EF.Smo

variable {A U D : Type} [CommRing A] [CommRing U] [CommRing D] {n : ℕ}
variable [IsCNL A] {𝔭 : Ideal U} [pr : 𝔭.IsPrime]

theorem of_weak_pres [IsCNL D] [IsDomain D] {φ : U →+* D} (sφ : Surjective φ) (hk : RingHom.ker φ = 𝔭)
    (π : PS n A →+* U) (s : Surjective π)
    (h : ∀ l, Fn (φ.comp π) (RingHom.ker π) l → ∃ u ≠ 0, ∃ d, Der (φ.comp π) d ∧ (∀ a, d (C a) = 0) ∧
      ∀ x, π x = 0 → d x = u * l x) :
    ∃ (c : ℕ) (e : Fin c → PS n A) (d : Fin c → Derivation A (PS n A) (PS n A)),
      (∀ j, π (e j) = 0) ∧ RingHom.ker π ≤ sat (.span (.range e)) (𝔭.comap π) ∧
      π (Matrix.of fun i k => d i (e k)).det ∉ 𝔭 := by
  obtain ⟨c, e, z, le⟩ : ∃ (c : ℕ) (e : Fin c → PS n A), (∀ i, π (e i) = 0) ∧
      RingHom.ker π ≤ sat (.span (.range e)) (𝔭.comap π) := by
    obtain ⟨c, e, q⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker π))
    exact ⟨c, e, fun i => q.le (Submodule.subset_span ⟨i, rfl⟩),
      fun x m => sat_iff.2 ⟨1, Ideal.one_notMem _, by rw [one_mul]; exact q.ge m⟩⟩
  induction c with
  | zero => exact ⟨0, e, 0, z, le, by simpa using 𝔭.one_notMem⟩
  | succ c ih =>
  have sp (i) : Ideal.span (.range e) ≤ .span (insert (e i) (.range (e ∘ i.succAbove))) :=
    Ideal.span_mono (Set.range_subset_iff.2 ((Fin.forall_iff_succAbove i).2 ⟨.inl rfl, fun k => .inr ⟨k, rfl⟩⟩))
  obtain ⟨v, hv, mv⟩ := sat_fg le
  choose! a ha using fun i x m => (Ideal.mem_span_insert' ..).1 (sp i (mv x m))
  by_cases! mi : ∃ i b, b * e i ∈ Ideal.span (.range (e ∘ i.succAbove)) ∧ b ∉ 𝔭.comap π
  · obtain ⟨i, b, k, hb⟩ := mi
    exact ih (e ∘ i.succAbove) (fun _ => z _) fun x m => sat_iff.2 ⟨b * v, (pr.comap π).mul_notMem hb hv, by
      convert sub_mem (Ideal.mul_mem_left _ b (ha i x m)) (Ideal.mul_mem_left _ (a i x) k) using 1; ring⟩
  subst hk
  have (i : Fin (c + 1)) : ∃ E : Derivation A (PS n A) (PS n A), φ (π (E (e i))) ≠ 0 ∧ ∀ k ≠ i, φ (π (E (e k))) = 0 := by
    have key {x} (m : x ∈ RingHom.ker π) (b) (k : v * x + b * e i ∈ Ideal.span (.range (e ∘ i.succAbove))) :
        φ (π (a i x)) = φ (π b) :=
      (RingHom.sub_mem_ker_iff (φ.comp π)).1 (mi i _ (by convert sub_mem (ha i x m) k using 1; ring))
    obtain ⟨u, hu, d, hd, dc, q⟩ := h (fun x => φ (π (a i x))) ⟨fun x m y k => by
      simpa using key (add_mem m k) (a i x + a i y) (by convert add_mem (ha i x m) (ha i y k) using 1; ring), fun x y k => by
      simpa using key (Ideal.mul_mem_left _ x k) (x * a i y) (by convert Ideal.mul_mem_left _ x (ha i y k) using 1; ring),
      by simp +contextual⟩
    obtain ⟨E, hE : ∀ x, φ (π _) = _⟩ := hd.lift (X_mem (π := φ.comp π) (sφ.comp s)) dc (sφ.comp s)
    refine ⟨E, ?_, fun k ne => ?_⟩ <;> rw [hE, q _ (z _)]
    · rw [key (z i) (-v) (by simp)]; simpa [hu] using hv
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ne
      rw [key (z _) 0 (by rw [zero_mul, add_zero]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))]; simp
  choose E e1 e2 using this
  refine ⟨c + 1, e, E, z, le, ?_⟩
  rw [RingHom.mem_ker, π.map_det, φ.map_det, Matrix.det_of_upperTriangular (by exact fun i k l => e2 i k l.ne)]
  exact Finset.prod_ne_zero_iff.2 fun i _ => e1 i

end ArtinAllFieldsProofs.ErasingExistenceDerivation
