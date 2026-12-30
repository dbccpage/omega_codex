import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Steps
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

namespace FrobeniusCycles₂
theorem count {Γ X P : Type} [Group Γ] [Fintype X] [MulAction Γ X] {Dg : ℕ → Γ → Prop} {Φ : Γ} {w : X → P} {f : P → ℕ} {T : Finset P}
    (mul : ∀ i j σ τ, Dg i σ → Dg j τ → Dg (i + j) (σ * τ)) (pw : ∀ i, Dg i (Φ ^ i)) (on : ∀ u, u ∈ T ↔ ∃ x, w x = u)
    (sum : ∑ u ∈ T, f u = Fintype.card X) (keep : ∀ j σ x, Dg j σ → w (σ • x) = w x) (dvd : ∀ j σ x, Dg j σ → σ • x = x → f (w x) ∣ j) :
    (∀ u ∈ T, Nat.card {x // w x = u} = f u) ∧ ∀ j σ x, Dg j σ → f (w x) ∣ j → σ • x = x := by
  have df : ∀ x i i', i ≤ i' → Φ ^ i' • x = Φ ^ i • x → f (w x) ∣ i' - i := fun x i i' le e => dvd _ _ x (pw _) (MulAction.injective (Φ ^ i) (by
    show Φ ^ i • _ = Φ ^ i • x
    rw [← e, ← mul_smul, ← pow_add, Nat.add_sub_cancel' le]))
  have cd : ∀ x, ((Finset.range (f (w x))).image fun i => Φ ^ i • x).card = f (w x) := fun x => by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi i' hi' e
    rw [Finset.mem_coe, Finset.mem_range] at hi hi'
    rcases le_total i i' with le | le
    · have := Nat.eq_zero_of_dvd_of_lt (df x i i' le e.symm) (by omega); omega
    · have := Nat.eq_zero_of_dvd_of_lt (df x i' i le e) (by omega); omega
  have sub : ∀ x, ((Finset.range (f (w x))).image fun i => Φ ^ i • x) ⊆ Finset.univ.filter fun y => w y = w x := fun x y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    simpa using keep _ _ x (pw i)
  have eq : ∀ u ∈ T, f u = (Finset.univ.filter fun y => w y = u).card := by
    refine (Finset.sum_eq_sum_iff_of_le fun u hu => ?_).1 (sum.trans (Finset.card_eq_sum_card_fiberwise fun x _ => (on _).2 ⟨x, rfl⟩))
    obtain ⟨x, rfl⟩ := (on u).1 hu
    exact (cd x).ge.trans (Finset.card_le_card (sub x))
  have all : ∀ x y, w y = w x → ∃ i < f (w x), Φ ^ i • x = y := fun x y h => by
    have : y ∈ Finset.univ.filter fun y => w y = w x := by simpa using h
    rw [← Finset.eq_of_subset_of_card_le (sub x) ((eq _ ((on _).2 ⟨x, rfl⟩)).symm.trans (cd x).symm).le] at this
    simpa using this
  refine ⟨fun u hu => by rw [eq u hu, Nat.card_eq_fintype_card, Fintype.card_subtype], fun j σ x h d => ?_⟩
  have z : ∀ i < f (w x), f (w x) ∣ f (w x) - i → i = 0 := fun i hi h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨i, hi, e⟩ := all x _ (keep _ _ x (pw (f (w x))))
  obtain rfl := z i hi (df x _ _ hi.le e.symm)
  obtain ⟨i, hi, e'⟩ := all x _ (keep _ _ x h)
  obtain rfl := z i hi ((Nat.dvd_add_left d).1 (dvd _ _ x (mul _ _ _ _ (pw (f (w x) - i)) h) (by
    rw [mul_smul, ← e', ← mul_smul, ← pow_add, Nat.sub_add_cancel hi.le, ← e, pow_zero, one_smul])))
  rw [← e', pow_zero, one_smul]

variable {K E N : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra K N]

theorem placeNorm_pos₄ (v : Pl K) : 0 < placeAbsNorm₂ v := Nat.pos_of_ne_zero fun z => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 z)

theorem keep {Q : Pl N} {n : ℕ} (hn : 0 < n) {σ : Gal(N/K)} (h : IsFr Q n σ) (x : E →ₐ[K] N) : below (σ.toAlgHom.comp x).toRingHom Q = below x.toRingHom Q :=
  HeightOneSpectrum.ext (Ideal.ext fun y => by
    have := Q.isPrime
    change σ • RingOfIntegers.mapRingHom x.toRingHom y ∈ Q.asIdeal ↔ RingOfIntegers.mapRingHom x.toRingHom y ∈ Q.asIdeal
    rw [← Ideal.IsPrime.pow_mem_iff_mem this n hn (r := RingOfIntegers.mapRingHom x.toRingHom y)]
    exact ⟨(Submodule.sub_mem_iff_right _ · |>.1 (h _)), (Submodule.sub_mem_iff_left _ · |>.1 (h _))⟩)

theorem under (Q : Pl N) (x : E →ₐ[K] N) : (below x.toRingHom Q).under (𝓞 K) = Q.under (𝓞 K) := ((s_PlacesAndEmbeddings_placesAlongEmbeddingTower K E N x).1 Q).1

theorem dvd [IsGalois K N] {Q : Pl N} {j : ℕ} {σ : Gal(N/K)} (h : IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ) {x : E →ₐ[K] N} (e : σ.toAlgHom.comp x = x) :
    (below x.toRingHom Q).asIdeal.inertiaDeg (𝓞 K) ∣ j := by
  have n := ((numberFieldPlaces_aux_holds K E).2.2 (below x.toRingHom Q)).2
  rw [under, q, q, ← Nat.cast_pow, Nat.cast_inj] at n
  let := x.toRingHom.toAlgebra
  have : IsScalarTower K E N := .of_algebraMap_eq fun y => (x.commutes y).symm
  have : IsGalois E N := .tower_top_of_isGalois K E N
  exact (s_fr E N).dvd Q { σ with commutes' := fun y => DFunLike.congr_fun e y } _ _ j n h
end FrobeniusCycles₂

theorem s_cyc : St_cyc := by
  intro K E _ _ _ _ _
  obtain ⟨N, _, _, _, _, ⟨x₀⟩, -⟩ := s_RecurrencesAndSeparation_St_M K E
  have cd : Fintype.card (E →ₐ[K] N) = Module.finrank K E := AlgHom.card_of_splits K E N fun y => by
    rw [← minpoly.algHom_eq x₀ x₀.injective]; exact Normal.splits inferInstance _
  refine ⟨N, _, ‹_›, _, ‹_›, Nat.card_eq_fintype_card.trans cd, fun Ω _ _ t => ?_, fun Q un => ?_⟩
  · let := t.toAlgebra
    let u : N →ₐ[K] Ω := IsAlgClosed.lift
    refine ⟨u, u.comp_algebraMap, fun t' => ⟨fun h => ?_, ?_⟩⟩
    · have b : Function.Bijective fun x : E →ₐ[K] N => u.comp x := (Fintype.bijective_iff_injective_and_card _).2
        ⟨fun x y e => AlgHom.ext fun a => u.injective (DFunLike.congr_fun e a), cd.trans (AlgHom.card K E Ω).symm⟩
      obtain ⟨x, hx⟩ := b.2 ⟨t', fun a => DFunLike.congr_fun h a⟩
      exact ⟨x, congrArg AlgHom.toRingHom hx⟩
    · rintro ⟨x, rfl⟩
      exact (u.comp x).comp_algebraMap
  · let : MulAction Gal(N/K) (E →ₐ[K] N) := { smul σ x := σ.toAlgHom.comp x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
    have F := s_fr K N
    have p0 := FrobeniusCycles₂.placeNorm_pos₄ (Q.under (𝓞 K))
    obtain ⟨Φ, hΦ⟩ := F.ex Q
    obtain ⟨T, hT, s, -⟩ := s_GodementJacquet_St_fib K E (Q.under (𝓞 K))
    obtain ⟨c, fx⟩ := FrobeniusCycles₂.count (X := E →ₐ[K] N) (Dg := fun j σ => IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ) (Φ := Φ) (w := fun x => below x.toRingHom Q)
      (f := fun w => w.asIdeal.inertiaDeg (𝓞 K)) (T := T) (fun i j σ τ h h' => by rw [pow_add]; exact F.mul Q _ _ σ τ (pow_pos p0 i) h h') (fun i => F.pow Q _ Φ i p0 hΦ)
      (fun w => (hT w).trans ⟨(s_PlacesAndEmbeddings_placesFromEmbeddingsSurjective K E N Q).2 x₀ w, fun ⟨x, e⟩ => e ▸ FrobeniusCycles₂.under Q x⟩)
      (by rw [cd, ← s]; exact Finset.sum_congr rfl fun w hw => by rw [un w ((hT w).1 hw), one_mul])
      (fun j σ x h => FrobeniusCycles₂.keep (pow_pos p0 j) h x) fun j σ x h e => FrobeniusCycles₂.dvd h e
    exact ⟨fun w hw => c w ((hT w).2 hw), fun x => ⟨FrobeniusCycles₂.under Q x, fun σ j h => ⟨FrobeniusCycles₂.keep (pow_pos p0 j) h x, FrobeniusCycles₂.dvd h, fx j σ x h⟩⟩⟩

end GeneralLinearForms.Twisted
