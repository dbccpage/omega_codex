import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Operator.OperatorPairing
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Operator.LeadingOperator
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.GoodLattices
noncomputable section
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Ch ArtinAllFields.Cx O
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L R G G₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G]
  [MulSemiringAction G L] [Group G₀] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G}

theorem IsLayer.reduces_of_stairs [Algebra ℤ_[p] R] [MulSemiringAction G₀ K] (h : IsLayer X T Y S i σ) (h₀ : IsGalLev G₀ X T) (ch : (p : R) = 0)
    {f f₀ e e₀} (hf : IsEqFund (N := N) (G := G) Y f) (hf₀ : IsEqFund (N := N) (G := G₀) X f₀)
    (he : (eqSite N R G Y S).IsCocycle (dimX L N - 1) e) (he₀ : (eqSite N R G₀ X T).IsCocycle (dimX K N - 1) e₀)
    {u v A H B H'} (a : IsFundamentalStaircase Y i σ f f₀ u A H) (b : IsKernelStaircase Y S i σ e e₀ v B H') :
    ∃ ε : ℤˣ, Reduces X T Y S i σ f e f₀ e₀ ((ε : ℤ) * u.val * v) := by
  refine ⟨1, fun la cl inv W W₀ _ _ _ _ π π₀ m r om hr mem mem₀ => ?_⟩
  have C : Ctx G Y S la := ⟨h.up, ch, cl⟩
  have C₀ : Ctx G₀ X T (la ∘ ideleMap i) := ⟨h₀, ch, .comp_ideleMap i T (h.places ▸ cl)⟩
  have ev : dimX K N % 2 = 0 := Nat.even_iff.1 ((X.even_deg.mul_right N).mul_right N)
  have pos : dimX K N ≠ 0 := by simp [dimX, NeZero.ne N]
  have lt : 2 * dimX K N ≤ dimX L N := (Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le).trans (F.dim_eq h).ge
  obtain ⟨c, P, c0, c1⟩ := C.exists_pairing inv mem (orderOf_dvd_iff_pow_eq_one.1 h.order.dvd) om
  obtain ⟨z, dz, sz, bz, cz, ⟨k, dk, ck, bk⟩, E, sE, ez⟩ := P.stairs (k := dimX K N - 2) (m := dimX L N - dimX K N) (by omega) (by omega) (by omega) hf he a b
  have eqv {E} (e : c 1 E = E) (x) : E ((Src G Y S π).map _ (galoisActVertex σ) (galFn σ m) x) = Sys.map _ _ (vertexEmbeddingMap (gal L σ)) (galFn σ m) (E x) := by
    simpa only [zero_add, e, c0] using (c1 0 E x).symm
  have hI := h.up.isMap_src mem
  have sec : (Y.sys (coef S (cong p L N) π) .univ).IsMap (Src G Y S π) id (·, 1) id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id,
      fun _ _ _ _ n => funext fun x => n x fun _ _ => .inr (.inr trivial)⟩
  have pr : (Src G Y S π).IsMap (Y.sys (coef S (cong p L N) π) .univ) id Prod.fst id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, by rintro _ _ _ _ (rfl : _ = _); exact zero_mem _⟩
  have hz : IsHom 0 z := ⟨dz, fun x => by simpa only [bd_apply, sgn_sgn, LinearMap.zero_apply, sub_eq_zero] using LinearMap.congr_fun bz (sgn _ x)⟩
  refine ⟨z ∘ₗ Sys.map _ _ (·, 1) id, hz.comp (sec.isHom (BorelIwasawa.valid_sys Y) EquivariantOperator.valid_src), fun x => ?_, ⟨k ∘ₗ sgn _, fun n x l => ?_, fun x => ⟨?_, ?_⟩⟩,
    fun β β₁ β₂ s φ hφ fφ => ?_⟩ <;> simp only [LinearMap.comp_apply]
  · refine Sys.Ch.ind (fun s φ l => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
    have l' := h.up.galFn_coef mem φ l
    rw [← eqv cz, (h.up.isMap_sys mem (.inr rfl)).map_of l, sec.map_of l, sec.map_of l', id, id, hI.map_of l]
    exact strict_eq sz l' (by simp [galoisActVertex])
  · rw [sgn_deg l]; exact dk (zsmul_mem l _)
  · rw [sgn_map hI, eqv ck]
  · rw [sgn_d EquivariantOperator.valid_src, map_neg, ← sub_eq_add_neg, ← bd_apply, ← bk, C.eqZeta_eq hf he, LinearMap.sub_apply, sub_right_inj]
    refine Sys.Ch.ind (fun s φ l => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
    rw [pr.map_of l, id, sec.map_of l]
    exact strict_eq sz l (by simp)
  · have n (j) : β (c j E (Sys.of _ ((s.map (vertexEmbeddingMap i)).map (·, 1)) φ)) = β (E (Sys.of _ ((s.map (vertexEmbeddingMap i)).map (·, 1)) φ)) := by
      induction j with
      | zero => rw [c0]
      | succ j ih =>
        rw [← ih, ← β₁, c1, hI.map_of hφ, fφ]
        exact congrArg β (strict_eq (P.c_st j E sE) hφ (by simp [galoisActVertex, ← vertexEmbeddingMap_comp, fix h]))
    rw [sec.map_of hφ, id, ez, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, Finset.sum_congr rfl fun j _ => n j, Finset.sum_const,
      Finset.card_range, killed ch, zero_add, C₀.eqZeta_eq hf₀ he₀, List.map_map, Units.val_one, Int.cast_one, one_mul]
    exact operator_brauerQuotient h C hr inv hφ fφ a C₀ om mem mem₀ (by omega) hf₀ (cochain_mem he₀.1) b β β₁ β₂ s

end ArtinAllFields.SphereSpectrum.BrauerQuotient
