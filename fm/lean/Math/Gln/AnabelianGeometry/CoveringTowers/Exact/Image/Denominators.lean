import Gln.AnabelianGeometry.CoveringTowers.First.Conductor

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open First

variable {p : ℕ} [Fact p.Prime] {T L N V W : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T] [Field L]
  [Algebra (Reduced p T) L] [IsFractionRing (Reduced p T) L] [AddCommGroup N] [Module (Iwasawa p T) N]
  [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W] (m : N →ₛₗ[genericPoint p T L] V)

omit [IsFree p T] in
theorem exists_eq_smul_of_mem_span {P : Submodule (Iwasawa p T) N} {v : V} (hv : v ∈ Submodule.span L (m '' P)) :
    ∃ d, genericPoint p T L d ≠ 0 ∧ ∃ x ∈ P, m x = genericPoint p T L d • v := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact ⟨1, by simp, by simpa using hv⟩
  | zero => exact ⟨1, by simp, 0, zero_mem _, by simp⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨d, hd, x, hx, e⟩ := hv
    obtain ⟨d', hd', x', hx', e'⟩ := hv'
    refine ⟨d * d', by simp [hd, hd'], _, add_mem (P.smul_mem d' hx) (P.smul_mem d hx'), ?_⟩
    simp only [map_add, m.map_smulₛₗ, e, e', map_mul]
    module
  | smul c v _ hv =>
    obtain ⟨d, hd, x, hx, e⟩ := hv
    obtain ⟨s, a, hs, ha⟩ := exists_genericPoint_mul p T c
    refine ⟨d * s, by simp [hd, hs], _, P.smul_mem a hx, ?_⟩
    rw [m.map_smulₛₗ, e, ← ha, map_mul]
    module

omit [IsFree p T] in
theorem exists_linearMap_comp (f : N →ₛₗ[genericPoint p T L] W) (h : ∀ x, m x = 0 → f x = 0) :
    ∃ w : V →ₗ[L] W, ∀ x, w (m x) = f x := by
  let u : N →ₛₗ[genericPoint p T L] V × W := ⟨⟨fun x => (m x, f x), by simp⟩, by simp⟩
  let Γ := Submodule.span L (u '' (⊤ : Submodule (Iwasawa p T) N))
  obtain ⟨w, hw⟩ := (LinearMap.fst L V W ∘ₗ Γ.subtype).exists_leftInverse_of_injective <|
    LinearMap.ker_eq_bot'.2 fun v (hv : v.1.1 = 0) => by
      obtain ⟨d, hd, x, -, e⟩ := exists_eq_smul_of_mem_span u v.2
      have := (congrArg Prod.snd e).symm.trans (h x ((congrArg Prod.fst e).trans (by simp [hv])))
      exact Subtype.ext (Prod.ext hv (by simpa [hd] using this))
  exact ⟨LinearMap.snd L V W ∘ₗ Γ.subtype ∘ₗ w, fun x =>
    congrArg (·.1.2) (LinearMap.congr_fun hw ⟨u x, Submodule.subset_span ⟨x, trivial, rfl⟩⟩)⟩

theorem exists_forall_smul_mem [Module.Finite (Iwasawa p T) N] (P : Submodule (Iwasawa p T) N)
    (h : ∀ x, ∃ d, ¬(p : Iwasawa p T) ∣ d ∧ d • x ∈ P) : ∃ d, ¬(p : Iwasawa p T) ∣ d ∧ ∀ x, d • x ∈ P := by
  obtain ⟨n, u, hu⟩ := Module.Finite.exists_fin (R := Iwasawa p T) (M := N)
  choose d hd hP using fun i => h (u i)
  refine ⟨∏ i, d i, fun hp => ?_, fun x => ?_⟩
  · obtain ⟨i, -, hi⟩ := (Iwasawa.prime_p p T).exists_mem_finset_dvd hp
    exact hd i hi
  refine (hu.ge.trans (Submodule.span_le.2 ?_) : ⊤ ≤ P.comap (LinearMap.lsmul _ N (∏ i, d i))) trivial
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  simpa [hc, smul_smul, mul_comm] using P.smul_mem c (hP i)

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
