import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.DerivativeCondition
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev Iwasawa ArtinAllFields.CyclicPatchedModules IsLocalRing ArtinAllFields.PointAux
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {K : Type} [Field K] [PComplete p K]

theorem taylor_aug' {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {R : Type} [CommRing R] [PComplete p R]
    (μ : Iwasawa R Γ) : Pt.taylor ((aug R Γ).toRingHom : Pt R Γ R) μ = μ := by
  have : Pt.taylor ((aug R Γ).toRingHom : Pt R Γ R) = RingHom.id _ := by
    refine ringHom_ext' (pIdeal p R Γ) natCast_mem_pIdeal (fun g => ?_) ?_ ?_
    · simpa [Pt.taylor_of, Pt.coe_chr] using of_sub_one_mem_adicIdeal (A := R) (Ideal.span {(p : R)}) g
    all_goals simp [Pt.taylor_of, Pt.coe_chr]
  exact RingHom.congr_fun this μ

theorem hom_dε (μ : Iwasawa K S.LevelClassGroup) {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) :
    S.int (S.int ((Pt.univ K S.LevelClassGroup).taylor μ) F.dε) η = S.int μ fun t => F.dε t * η t := by
  obtain ⟨a, ea⟩ : S.IsFn F.dε := isFn_dε
  obtain ⟨c, hc⟩ := isFn_of_mem h
  have val (g) : (c : S.LevelClassGroup → ℤ_[p]) g = η (S.out g) := by rw [hc, Function.comp_apply, toCl_out]
  have add (g g') : (c : S.LevelClassGroup → ℤ_[p]) (g * g') = c g + c g' := by
    have := h.1 (S.out g) (S.out g')
    rw [hc, Function.comp_apply, Function.comp_apply, Function.comp_apply, map_mul, toCl_out, toCl_out] at this
    exact this
  let f : S.LevelClassGroup →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun g => .ofAdd ((c : S.LevelClassGroup → ℤ_[p]) g))
    fun g g' => congrArg Multiplicative.ofAdd (add g g')
  rw [show (fun t => F.dε t * η t) = (fun s => (a : S.LevelClassGroup → ℤ_[p]) s * (f s).toAdd) ∘ S.toCl from funext fun t => by simp [ea, hc, f],
    int_comp, show S.int ((Pt.univ K S.LevelClassGroup).taylor μ) F.dε = measureIntegral ((Pt.univ K S.LevelClassGroup).taylor μ) a by rw [ea, int_comp], hc, int_comp]
  have := moment_moment_taylor₂ (μ := μ) a.continuous (continuous_toAdd.comp (IsFiniteZpModule.continuous f)) ((aug K S.LevelClassGroup).toRingHom : Pt K S.LevelClassGroup K)
  rw [taylor_aug', taylor_aug'] at this
  exact this

theorem isFibreTaylorCondition_taylor_zeta (hp : (p : K) = 0) {𝔭 : Ideal S.Λ} (l : S.IsLink 𝔭) (x : Pt ℤ_[p] S.LevelClassGroup K) (e : RingHom.ker x = 𝔭) :
    IsFibreTaylorCondition S (x.taylor S.zeta) := by
  have zero : aug K _ (x.taylor S.zeta) = 0 := by
    rw [Pt.aug_taylor]; exact (e.ge l.zeta_mem : _)
  have z' : S.int (x.taylor S.zeta) F.dε = 0 := by
    rw [← apply_zetaMul isFn_dε]; exact (e.ge l.zeta'_mem : _)
  obtain ⟨η, hη, η', hη', minor⟩ := l.exists_minor
  rw [← e, RingHom.mem_ker, map_sub, map_mul, map_mul] at minor
  refine ⟨by rw [int_one, zero], z', ?_, fun m => ?_⟩
  · by_contra! w
    rw [apply_zetaMul (isFn_of_mem hη), apply_zetaMul (isFn_of_mem hη'), w _ hη, w _ hη'] at minor
    simp at minor
  · obtain ⟨_, hy, t, ht, eq⟩ := Submodule.mem_sup.1 m
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hy
    have rel {η} (hη : η ∈ S.homs ℤ_[p]) :
        x (S.zetaMul (F.dε * η)) = aug K _ y * x (S.zetaMul η) := by
      rw [apply_zetaMul (isFn_dε.mul (isFn_of_mem hη)), apply_zetaMul (isFn_of_mem hη),
        show F.dε * η = fun g => F.dε g * η g from rfl, ← hom_dε _ hη, ← eq,
        int_plus (isFn_of_mem hη), (tors_null hp ht).2.2.1 η hη, add_zero, int_hom_mul hη, zero]
      ring
    apply minor
    rw [rel hη, rel hη']
    ring

end ArtinAllFields.CyclicPatchedModules.S1
