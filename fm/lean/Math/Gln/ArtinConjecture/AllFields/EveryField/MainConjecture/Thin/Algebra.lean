import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Form
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Words
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.VerticalConstants.FlatAlgebras
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
noncomputable section
namespace ArtinAllFields.EF.MC.ThinLocus
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open scoped Classical
variable {O B σ τ : Type} [CommRing O] [CommRing B] [Finite σ] {I 𝔶 : Ideal (Ser O τ)}

theorem smooth_free [IsCNL O] {𝔭 : Ideal (Ser O σ)} (q : 𝔭.IsPrime) : SmoothAt (Algebra.ofId O _) ⊥ ⊥ 𝔭 := by
  obtain ⟨a, ⟨e⟩⟩ : ∃ a, Nonempty (MvPowerSeries (Fin a) O ≃ₐ[O] Ser O σ) :=
    (Finite.exists_equiv_fin σ).imp fun _ ⟨e⟩ => ⟨(Ser.exists_equiv.choose.trans (MvPowerSeries.renameEquiv O e)).symm⟩
  obtain ⟨m, b, c⟩ : ∃ m : MvPowerSeries (Fin a) (O ⧸ (⊥ : Ideal O)) →+* MvPowerSeries (Fin a) O, Bijective m ∧ ∀ x, m (.C (Ideal.Quotient.mk _ x)) = algebraMap O _ x :=
    ⟨MvPowerSeries.map (RingEquiv.quotientBot O).toRingHom, (RingEquiv.quotientBot O).bijective.comp_left, fun _ => MvPowerSeries.map_C _ _⟩
  replace b : Bijective ((Ideal.Quotient.mk (⊥ : Ideal (Ser O σ))).comp (e.toAlgHom.toRingHom.comp m)) :=
    (RingEquiv.quotientBot (Ser O σ)).symm.bijective.comp (e.bijective.comp b)
  have := Ideal.Quotient.nontrivial_iff.2 (bot_ne_top (α := Ideal O))
  refine ⟨isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective, q, bot_le, bot_le, a, 0, _, 0, 0, b.2, ?_, (·.elim0), ?_, ?_⟩
  · refine RingHom.ext (Ideal.Quotient.mk_surjective.forall.2 fun x => ?_)
    simp [c]
  · rw [(RingHom.injective_iff_ker_eq_bot _).1 b.1]; exact bot_le
  · rw [Matrix.det_isEmpty, RingHom.comp_apply, Ideal.mem_quotient_iff_mem bot_le, map_one]; exact q.one_notMem

theorem tan_onto [IsCNL O] [IsCNL B] [IsDomain B] [Algebra O B] (f : Ser O σ →ₐ[O] Ser O τ) {g : Ser O τ →ₐ[O] B} (s : Surjective g)
    (h : ∀ e, ∃ d ∈ Tan g I, d (f (Ser.X O e)) ≠ 0 ∧ ∀ e' ≠ e, d (f (Ser.X O e')) = 0) {t} (d) (hd : d ∈ Tan (g.comp f) t) :
    ∃ d' ∈ Tan g I, ∃ u ≠ 0, ∀ a, d' (f a) = u * d a := by
  have := Fintype.ofFinite σ
  have := local_onto s
  have := local_alg g
  have : IsLocalHom (g.comp f) := ⟨fun a u => .of_map f a (.of_map g _ u)⟩
  choose δ m ne z using h
  obtain ⟨u, u0, dv⟩ : ∃ u ≠ 0, ∀ e, δ e (f (Ser.X O e)) ∣ u :=
    ⟨∏ e, δ e (f (Ser.X O e)), Finset.prod_ne_zero_iff.2 fun e _ => ne e, fun e => Finset.dvd_prod_of_mem _ (Finset.mem_univ e)⟩
  choose c hc using dv
  have m : ∑ e, (c e * d (Ser.X O e)) • δ e ∈ Tan g I := sum_mem fun e _ => Submodule.smul_mem _ _ (m e)
  refine ⟨_, m, u, u0, DFunLike.congr_fun (Ser.tan_ext _ (SerAux.tan_comp m f) (Submodule.smul_mem _ u hd) fun e => ?_)⟩
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply]
  rw [Fintype.sum_eq_single e fun e' n => by rw [z e' e n.symm, mul_zero], hc e]; ring

theorem smooth_of_dual [IsCNL O] (f : Ser O σ →ₐ[O] Ser O τ) (s : SmoothAt (Algebra.ofId O _) ⊥ I 𝔶)
    (h : ∀ e, ∃ d ∈ Tan (Ideal.Quotient.mkₐ O 𝔶) I, d (f (Ser.X O e)) ≠ 0 ∧ ∀ e' ≠ e, d (f (Ser.X O e')) = 0) : SmoothAt f ⊥ I 𝔶 := by
  have q := s.prime
  have := s.isCompleteNoetherianLocal_quotient₄
  have := Smo.isCompleteNoetherianLocal_quotient_of_le s.mem le_rfl q
  exact .of_tan (by rwa [Algebra.comp_ofId]) (smooth_free (q.comap f)) bot_le (tan_onto f Ideal.Quotient.mk_surjective h)

variable {g : Ser O τ →+* B} {𝔮 : Ideal B} [q : 𝔮.IsPrime] (su : Surjective g) (k : RingHom.ker g = sat I (𝔮.comap g))
include su k

theorem flat_of_smooth [IsCNL O] {f : Ser O σ →ₐ[O] Ser O τ} (s : SmoothAt f ⊥ I (𝔮.comap g)) (C : Type) [CommRing C] [Algebra B C]
    [IsLocalization.AtPrime C 𝔮] : ((algebraMap B C).comp (g.comp f.toRingHom)).Flat := by
  let := ((algebraMap B C).comp (g.comp f.toRingHom)).toAlgebra
  have key (J : Ideal (Ser O σ)) (r) : algebraMap B C (g r) ∈ J.map (algebraMap _ C) ↔ r ∈ sat (I ⊔ J.map f) (𝔮.comap g) := by
    rw [RingHom.algebraMap_toAlgebra, ← Ideal.map_map, IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔮.primeCompl, ← Ideal.map_map, su.exists]
    have iff (u : Ser O τ) : g u * g r ∈ (J.map f.toRingHom).map g ↔ u * r ∈ sat I (𝔮.comap g) ⊔ J.map f := by
      rw [← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' g su, k, sup_comm]; rfl
    simp only [iff]
    exact ⟨fun ⟨u, a, b⟩ => Smo.sat_cancel (u := u) a (sup_le (sat_mono le_sup_left le_rfl) (le_sup_right.trans (le_sat s.prime)) b),
      fun m => (mem_sat s.prime).1 (sat_mono (sup_le_sup_right (le_sat s.prime) _) le_rfl m)⟩
  refine VerticalConstants.flat_of_colon fun J a x m => ?_
  obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮.primeCompl x
  obtain ⟨r, rfl⟩ := su r
  rw [show a • IsLocalization.mk' C (g r) u = _ from IsLocalization.mul_mk'_eq_mk'_of_mul (g (f a)) _ _, ← map_mul] at m
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, IsLocalization.mk'_mem_iff, key] at m ⊢
  exact s.cancel bot_le (fun x h => by simpa [mul_comm] using h) m

theorem words {p N : ℕ} [Fact p.Prime] [IsScal p O] [IsCNL B] [IsDomain B] {V : Type} [Finite V]
    {f : Ser O (V × Fin 3 × {e : Fin N × Fin N // e.1 ≤ e.2}) →ₐ[O] Ser O τ} (s : SmoothAt f ⊥ I (𝔮.comap g)) (hp : (p : B) ∈ 𝔮)
    (m : ∀ e, g (f (Ser.X O e)) ∈ 𝔮) (x : V → Fin 3 → Matrix (Fin N) (Fin N) B)
    (hx : ∀ v a i k, (x v a - 1) i k = if h : i ≤ k then g (f (Ser.X O (v, a, ⟨(i, k), h⟩))) else 0) {b : B}
    (h : ∀ (𝔞 : Ideal B) (e : ℕ), maximalIdeal B ^ e ≤ 𝔞 →
      (∀ v, let y a := (x v a).map (Ideal.Quotient.mk 𝔞); y 0 ∈ Submonoid.closure {y 1, y 2}) → b ∈ 𝔞) : b = 0 := by
  obtain ⟨φ, fl, hφ⟩ : ∃ φ : Entries p V N →+* B, ((algebraMap B (Localization.AtPrime 𝔮)).comp φ).Flat ∧ ∀ e, φ (.X e) = g (f (Ser.X O e)) := by
    obtain ⟨e, he⟩ := Ser.exists_equiv (O := O) (σ := V × Fin 3 × {e : Fin N × Fin N // e.1 ≤ e.2})
    have := (flat_mvPowerSeries_map_padicInt.comp (.of_bijective (f := e.symm.toAlgHom.toRingHom) e.symm.bijective)).comp (flat_of_smooth su k s (Localization.AtPrime 𝔮))
    rw [RingHom.comp_assoc] at this
    exact ⟨_, this, fun i => by simp [← he]⟩
  let := φ.toAlgebra
  refine eq_zero_of_words (p := p) (V := V) (N := N) 𝔮 (fun r hr => ?_) (RingHom.flat_algebraMap_iff.1 fl) fun 𝔞 e l w => h 𝔞 e l fun v => ?_
  · obtain ⟨e, he⟩ := Ser.exists_equiv (O := ℤ_[p]) (σ := V × Fin 3 × {e : Fin N × Fin N // e.1 ≤ e.2})
    obtain ⟨r, rfl⟩ := e.surjective r
    have c := (Ser.mem_max_iff (r := r)).1 fun u => hr (u.map e)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at c
    exact (((𝔮.comap φ).comap e).sub_mem_iff_left (Ideal.mem_of_dvd _ (map_dvd (algebraMap ℤ_[p] _) c) (by simpa))).1
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa [he, hφ] using m i) (Ser.sub_const_mem r))
  · have eq (a : Fin 3) : x v a = (genTri p N v a).map φ := by
      rw [genTri, Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ), ← sub_eq_iff_eq_add']
      ext i k
      rw [hx]; simp [apply_dite φ, hφ]
    simp only [eq]; exact w v

end ArtinAllFields.EF.MC.ThinLocus
