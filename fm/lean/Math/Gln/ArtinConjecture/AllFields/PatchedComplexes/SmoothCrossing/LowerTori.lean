import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Defs
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool} (H : IsReal Pa Th) (a : At Pa σ 𝔤 c)

theorem base_pt : base a.pt = σ.δ.map a.f := congrArg a.f.comp a.base_eq

include H
theorem good_head (e) (lo : j.1 + 1 ≤ m) (hi : m ≤ n + 2) : Pa.IsGoodPt a.z e (head S m _) a.pt := (a.good e).head H.imports lo hi

open scoped PolarWords in
theorem central (e) (lo : j.1 ≤ m) (hi : m ≤ n + 1) : ∀ u ∈ S.U, a.f (σ.δ.chr (head S (m + 1) _ fun _ => u)) - 1 ∈ a.T e (m + 1) := fun u hu => by
  have g := good_head (m := m + 1) H a e (by omega) (by omega)
  obtain ⟨w, hw⟩ := MovedPoints.exists_exact H.imports g
  obtain ⟨_, d⟩ := hw.df H.imports g
  have : base a.pt (of O (head S (m + 1) _ fun _ => u) - 1) ∈ a.T e (m + 1) := MovedPoints.defines_const d ((MovedPoints.basic e H.imports σ.large _).central u hu)
  rwa [map_sub, map_one, base_pt] at this

theorem exists_over {l : Fin (n + 1)} (le : j ≤ l) : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : PerfectField (ResidueField A))
    (y : (ℕ → S.𝔸 O (l + 1)) →+* A) (ι : A →+* a.R), IsOverStalk (head S (l + 2) _) (σ.δ.map a.f) (base y) ι ∧
      Function.Surjective ((residue a.R).comp ι) ∧ ι.comp y = movedPointPullback a.pt (head S (l + 1) _) ∧ ∀ e, Pa.IsGoodPt a.z e (.id _) y ∧
      IsCyc S (base y) (Pa.movedModuleIdeal a.z e (.id _) y) ∧ a.T e (l + 1) = (Pa.movedModuleIdeal a.z e (.id _) y).map ι := by
  have g (e) := (good_head (m := l + 1) H a e (by omega) (by omega)).pull H.imports
  have g₂ := good_head (m := l + 2) H a (fun _ => true) (by omega) (by omega)
  obtain ⟨A, _, _, _, y, ι, st, loc, su, eq, ul⟩ := MovedPoints.lowStalk (S := S) (MovedPoints.good_p g₂) (movedPointPullback a.pt (head S (l + 1) _))
  refine ⟨A, _, ‹_›, ‹_›, y, ι, ⟨σ.large.toFull, g₂.par, ⟨a.cnl, residue_surjective, a.stalk.etale.comp σ.stalk.etale, σ.stalk.flat.comp a.stalk.flat⟩,
    st, loc, ?_, ?_⟩, su, eq, fun e => ?_⟩
  · rw [← Pt.pull_pull, Sh.head_trunc, ← base_pt]; exact congrArg base eq
  · rw [← base_pt]
    exact le_trans (le_sup_of_le_right (le_iSup₂_of_le (Fin.last _) (by simpa using le) le_rfl)) g₂.global
  have u : MovedPoints.IsUltraMove Pa a.z ((ContinuousMonoidHom.id _).comp (head S _ _)) y := ⟨H.imports, σ.large, (g e).1.ultra.imp fun _ h => ⟨h.1, ul _ _ _ h.2⟩⟩
  have h := (MovedPoints.good_map u ι).1 (eq ▸ (g e).1)
  exact ⟨h, Pt.pull_id (base y) ▸ h.isCyc H.imports st, by rw [← h.movedModuleIdeal_comp H.imports ι, eq, (g e).2, At.T]⟩

theorem Inv.eq {r X} (h : Inv a r e m X) (lo : j.1 + 1 ≤ m) (hi : m ≤ n + 2) : a.X m = X := by
  have key (e e') : sat (a.T₀ e m) (a.bdry m) ≤ sat (a.T₀ e' m) (a.bdry m) := by
    obtain ⟨k, hk⟩ := a.agree H e e' lo hi
    have le : a.bdry m ^ k * a.T₀ e m ≤ a.T₀ e' m := by rw [At.T₀, Ideal.mul_sup]; exact sup_le_sup hk (Ideal.mul_le_inf.trans inf_le_right)
    refine iSup_le fun t => le_iSup_of_le (k + t) fun x hx => Submodule.mem_colon.2 fun b hb => ?_
    rw [SetLike.mem_coe, pow_add] at hb
    refine Submodule.mul_induction_on hb (fun b hb d hd => ?_) fun _ _ h k => by rw [smul_add]; exact add_mem h k
    rw [smul_eq_mul, mul_left_comm]; exact le (Ideal.mul_mem_mul hb (Submodule.mem_colon.1 hx d hd))
  refine le_antisymm ((key _ e).trans (iSup_le fun k x hx => h.mem_iff.2 ⟨k, fun b hb => mul_comm x b ▸ Submodule.mem_colon.1 hx b hb⟩)) fun x hx => key e _ ?_
  obtain ⟨k, hk⟩ := h.mem_iff.1 hx
  exact Ideal.mem_iSup_of_mem k (Submodule.mem_colon.2 fun b hb => by rw [smul_eq_mul, mul_comm]; exact hk b hb)

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
