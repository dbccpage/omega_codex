import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.CauchyArtinReesTrace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.OverconvergentSolutions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.LinearFormExtension
namespace ArtinSoluble.L.Multivectors.Germ.OverconvergenceDescent
open Function IsLocalRing Iwasawa Fam.Retract
section
variable {R R' : Type} [CommRing R] [IsNoetherianRing R] [CommRing R'] (I : Ideal R) (T : R)

theorem torsion (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ e, ∀ (k j : ℕ) (b : M), T ^ j • b ∈ I ^ k • (⊤ : Submodule R M) → T ^ (e * k) • b ∈ I ^ k • (⊤ : Submodule R M) := by
  let _ : Module Rᵐᵒᵖ M := .compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  have : Module.Finite R (TrivSqZeroExt R M) := inferInstanceAs (Module.Finite R (R × M))
  have := Algebra.FiniteType.isNoetherianRing R (TrivSqZeroExt R M)
  refine (Bdry.exists_linear_torsion (I.map (algebraMap R (TrivSqZeroExt R M))) (algebraMap R _ T) ⊥).imp fun e h k j b m => ?_
  have q : ∀ x, x ∈ (I ^ k).map (algebraMap R _) ↔ x ∈ I ^ k • (⊤ : Submodule R (TrivSqZeroExt R M)) := by simp [Ideal.smul_top_eq_map]
  specialize h k j (TrivSqZeroExt.inrHom R M b)
  simp only [bot_sup_eq, ← map_pow, ← Ideal.map_pow, ← Algebra.smul_def, q, ← map_smul] at h
  exact Submodule.smul_top_le_comap_smul_top _ (TrivSqZeroExt.sndHom R M) (h (Submodule.smul_top_le_comap_smul_top _ _ m))

variable {I T} in
theorem isOver {I' : Ideal R'} {T'} [Bdry.Regular I T] [Bdry.Regular I' T'] {F : Bdry I T →+* Bdry I' T'} {f} (h : Bdry.Extends F f) (fin : f.Finite) (inj : Injective f)
    (hT : f T = T') {e : ℕ} (le : I' ^ e ≤ I.map f) {x} (o : (F x).IsOver) : x.IsOver := by
  algebraize [f]
  obtain ⟨r, rees⟩ := ArtinReesTrace.rees (Algebra.linearMap R R') inj I
  set N := LinearMap.range (Algebra.linearMap R R')
  obtain ⟨t, tor⟩ := torsion I T (R' ⧸ N)
  obtain ⟨c, m, o⟩ := o
  refine ⟨t + c * e, (t + c * e) * (1 + r) + m, Bdry.over_iff.2 fun k => ?_⟩
  rw [show (t + c * e) * k + ((t + c * e) * (1 + r) + m) = t * (k + 1 + r) + (c * (e * (k + 1 + r)) + m) by ring]
  specialize rees (k + 1)
  generalize k + 1 + r = K at rees
  obtain ⟨b, hb⟩ := Bdry.over_iff.1 o (e * K)
  generalize c * (e * K) + m = n at hb
  obtain ⟨a, i, ha⟩ := Bdry.approx x (e * K + (k + 1))
  have u := h.mem_pow (Ideal.pow_le_pow_right (Nat.le_add_right ..) ha)
  rw [map_sub, h.term hT] at u
  replace u := close u (Ideal.pow_le_pow_right (Nat.le_add_right ..) hb)
  rw [term_sub, Bdry.term_mem_iff, pow_mul] at u
  replace u : T' ^ n * f a - T' ^ i * b ∈ I ^ K • (⊤ : Submodule R R') := by
    rw [Ideal.smul_top_eq_map, Ideal.map_pow]; exact Ideal.pow_right_mono le K u
  specialize tor K i (N.mkQ b)
  simp only [← map_smul, ← Submodule.mem_comap (f := N.mkQ), Submodule.comap_smul_top_of_surjective _ _ N.mkQ_surjective, N.ker_mkQ, Submodule.mem_sup] at tor
  have al : algebraMap R R' = f := rfl
  obtain ⟨w, hw, _, ⟨a', rfl⟩, q⟩ := tor ⟨_, neg_mem u, _, ⟨T ^ n * a, rfl⟩, by simp [Algebra.smul_def, al, hT]⟩
  refine ⟨a', close' (Ideal.pow_le_pow_right (Nat.le_add_left ..) ha) ?_⟩
  rw [term_sub, Bdry.term_mem_iff]
  refine (Ideal.mul_top _).le (rees _ ?_)
  convert add_mem (Submodule.smul_mem _ (T ^ (t * K)) u) (Submodule.smul_mem _ (T ^ i) hw) using 1
  simp only [Algebra.linearMap_apply, Algebra.smul_def, al, map_sub, map_mul, map_pow, hT] at q ⊢
  linear_combination -T' ^ i * q
end

variable {p : ℕ} [Fact p.Prime] {G A A' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A'] [PComplete p A']
  (E : Edge p G) (f : A →+* A') [IsLocalHom f]

theorem of_injective (fin : f.Finite) (inj : Injective f) {x} (o : (E.spec f x).IsOver) : x.IsOver := by
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := E.I A') (J := (E.I A).map (mapCoeff G f)) (E.I_le
    (fun a m => ((CA.radical_map_maximalIdeal fin.to_isIntegral).ge m).imp fun n k => map_pow (algebraMap A' (Iwasawa A' G)) a n ▸
      (Ideal.map_le_iff_le_comap (K := ((E.I A).map (mapCoeff G f)).comap (algebraMap A' _))).2
        (fun a m => by simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.algebraMap_mem_I m)) k)
    fun d x y => Ideal.le_radical (by simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.of_sub_one_mem_I A x y))) (IsNoetherian.noetherian _)
  refine isOver (E.extends_spec f) ?_ (fun a b h => (Kernel.piEquiv A G).injective (funext fun i => inj (by simp only [← Kernel.piEquiv_mapCoeff, h]))) (E.mapCoeff_T f) le o
  obtain ⟨n, s, gen⟩ : ∃ (n : ℕ) (s : Fin n → A'), ∀ x, ∃ w : Fin n → A, ∑ i, f (w i) * s i = x := by
    algebraize [f]
    obtain ⟨n, s, h⟩ := Module.Finite.exists_fin (R := A) (M := A')
    exact ⟨n, s, fun x => (Submodule.mem_span_range_iff_exists_fun A).1 (h.ge trivial)⟩
  choose w hw using gen
  let _ := (mapCoeff G f).toAlgebra
  refine Module.Finite.of_surjective (Fintype.linearCombination (Iwasawa A G) fun i => algebraMap A' (Iwasawa A' G) (s i)) fun x =>
    ⟨fun i => (Kernel.piEquiv A G).symm fun j => w (Kernel.piEquiv A' G x j) i, (Kernel.piEquiv A' G).injective (funext fun j => ?_)⟩
  have : ∀ (a : Iwasawa A G) s, a • algebraMap A' (Iwasawa A' G) s = s • mapCoeff G f a := fun a s => (mul_comm (mapCoeff G f a) _).trans (Algebra.smul_def s _).symm
  simp [Fintype.linearCombination_apply, this, Kernel.piEquiv_mapCoeff, mul_comm (s _), hw]

theorem of_surjective (sur : Surjective f) {x : E.𝔸 A'} (o : x.IsOver) : ∃ y : E.𝔸 A, y.IsOver ∧ E.spec f y = x := by
  obtain ⟨c, m, b, h⟩ := o
  choose a ha e using fun k => (Ideal.mem_map_iff_of_surjective _ (mapCoeff_surjective sur)).1
    (show b k ∈ (E.I A ^ k).map (mapCoeff G f) by rw [Ideal.map_pow, E.map_I f sur]; exact h.mem k)
  obtain ⟨y, hy⟩ := Bdry.exists_hasExp (T := E.T A) c m ha
  refine ⟨y, ⟨c, m, a, hy⟩, sub_eq_zero.1 (Adic.eq_zero (E.𝕀 A') fun k => close' ?_ (sub_mem_comm_iff.1 (h.sub_mem k)))⟩
  simpa only [map_sub, map_sum, E.spec_term, e] using (E.extends_spec f).mem_pow (hy.sub_mem k)

end ArtinSoluble.L.Multivectors.Germ.OverconvergenceDescent
