import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.BimoduleTensor
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.IntegralDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CompletedBaseChange.Completeness
noncomputable section
namespace ArtinAllFields.SphereSpectrum.Lim.FlatTensorProducts
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch TensorProduct ArtinAllFields.Pat.Ex
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram)
variable {R A A' V M : Type} [CommRing R] [CommRing A] [CommRing A'] [AddCommGroup V] [AddCommGroup M] [Module R M]

theorem exists_projection_piece [DifferentialGrading M] (h : IsDifferentialGraded R M) (n) : ∃ π : M →ₗ[R] h.piece n, ∀ m, ∀ x ∈ DifferentialGrading.X m, (π x).1 = if m = n then x else 0 := by
  let _ := DirectSum.IsInternal.chooseDecomposition h.piece h.internal
  refine ⟨DirectSum.component R ℤ (fun n => h.piece n) n ∘ₗ (DirectSum.decomposeLinearEquiv h.piece).toLinearMap, fun m x hx => ?_⟩
  split_ifs with e
  exacts [DirectSum.decompose_of_mem_same h.piece (e ▸ hx), DirectSum.decompose_of_mem_ne h.piece hx e]

theorem projective_piece [DifferentialGrading M] (h : IsDifferentialGraded R M) (_ : Module.Projective R M) (n) : Module.Projective R (h.piece n) :=
  (exists_projection_piece h n).elim fun π e => .of_split (h.piece n).subtype π (LinearMap.ext fun x => Subtype.ext ((e n x x.2).trans (if_pos rfl)))

theorem rel_projective [pr : Module.Projective R M] {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ideal R} {a : κ → R} {m : κ → M}
    {ρ : ι → κ → R} (gen : ∀ r : κ → R, ∑ k, r k * a k ∈ I → ∃ c : ι → R, ∀ k, r k = ∑ l, c l * ρ l k)
    (h : ∑ k, a k • m k ∈ I • (⊤ : Submodule R M)) : ∃ y : ι → M, ∀ k, m k = ∑ l, ρ l k • y l := by
  classical
  obtain ⟨s, hs⟩ := pr
  choose c hc using fun w => gen (fun k => s (m k) w) (by
    simpa [mul_comm] using Submodule.smul_top_le_comap_smul_top I (Finsupp.lapply w ∘ₗ s) h)
  refine ⟨fun l => ∑ w ∈ Finset.univ.biUnion fun k => (s (m k)).support, c w l • w, fun k => ?_⟩
  simp only [Finset.smul_sum, smul_smul, mul_comm (ρ _ _)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← hc]
  exact (hs _).symm.trans (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun k => (s (m k)).support) (Finset.mem_univ k)) _ (by simp))

theorem flat_patched_mod_maximalIdeal_pow [IsLocalRing R] [IsNoetherianRing R] {I : Type} {A : I → Type} [∀ i, CommRing (A i)] {𝒰} {x : (∀ i, A i) →+* R}
    (h : ArtinAllFields.Pat.IsLim 𝒰 x) (Y : ∀ i, OperatorCalculus.Cx (A i)) (n) (pr : ∀ i, Module.Projective (A i) ((Y i).X n)) (e : ℕ) :
    Module.Flat (R ⧸ maximalIdeal R ^ e) ((R ⧸ maximalIdeal R ^ e) ⊗[R] (ArtinAllFields.Pat.pat x Y).X n) := by
  obtain ⟨J, u⟩ : ∃ J, Ultra 𝒰 x J (maximalIdeal R ^ e) := (exists_filt h).elim fun _ u => ⟨_, u e⟩
  generalize maximalIdeal R ^ e = 𝔟 at u
  refine .of_forall_isTrivialRelation fun {l f z} rel => ?_
  choose a ha using fun k => (Ideal.Quotient.mk_surjective.comp h.surj) (f k)
  choose m hm using fun k => ((mk_surjective R _ (R ⧸ 𝔟) Ideal.Quotient.mk_surjective).comp (toPatched₂_surjective h Y n)) (z k)
  simp only [Function.comp_apply] at ha hm
  have sm (r : R) (w : (R ⧸ 𝔟) ⊗[R] (ArtinAllFields.Pat.pat x Y).X n) : r • w = Ideal.Quotient.mk 𝔟 r • w := (algebraMap_smul (R ⧸ 𝔟) r w).symm
  have z₀ : TensorProduct.mk R (R ⧸ 𝔟) _ 1 (toPatched₂ x Y n (∑ k, a k • m k)) = 0 := by
    simpa only [map_sum, LinearMap.map_smulₛₗ, RingHom.id_apply, sm, ha, hm] using rel
  have ev := (toPatched₂_mem h u Y n _).1 ((Submodule.Quotient.mk_eq_zero _).1 ((quotTensorEquivQuotSMul _ 𝔟).symm.map_eq_zero_iff.1 z₀))
  obtain ⟨ι, _, ρ, hρ, gen⟩ := exists_relations h u (Submodule.comap (Fintype.linearCombination R fun k => x (a k)) 𝔟)
    fun v hv => show ∑ k, v k * x (a k) ∈ 𝔟 from 𝔟.sum_mem fun k _ => 𝔟.mul_mem_right _ (hv k)
  simp only [Submodule.mem_comap, Fintype.linearCombination_apply, smul_eq_mul] at hρ gen
  have los : ∀ᶠ i in 𝒰, ∀ r : Fin l → A i, ∑ k, r k * a k i ∈ J i → ∃ c : ι → A i, ∀ k, r k = ∑ l, c l * ρ l k i := by
    by_contra no
    obtain ⟨r, hr⟩ := Filter.skolem.1 ((Ultrafilter.eventually_not.2 no).mono fun _ => not_forall.1)
    obtain ⟨i, h₁, h₂⟩ := (hr.and (gen (fun k i => r i k) (by
      simp only [← map_mul, ← map_sum]
      exact (u _).2 (hr.mono fun i k => by simpa using of_not_imp k)))).exists
    exact h₁ fun _ => h₂
  obtain ⟨y, hy⟩ := Filter.skolem.1 ((los.and ev).mono fun i k => rel_projective (m := (m · i)) k.1 (by simpa using k.2))
  obtain ⟨d, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨d, fun k j => Ideal.Quotient.mk 𝔟 (x (ρ (σ.symm j) k)), fun j => TensorProduct.mk R (R ⧸ 𝔟) _ 1 (toPatched₂ x Y n (y · (σ.symm j))), fun k => ?_, fun j => ?_⟩
  · rw [← hm, congr_vec (toPatched₂ x Y n) h (m := m k) (m' := ∑ l, ρ l k • (y · l)) (hy.mono fun i e => by simpa using e k), ← σ.symm.sum_comp]
    simp only [map_sum, LinearMap.map_smulₛₗ, RingHom.id_apply, sm]
  · simpa [ha, mul_comm] using Ideal.Quotient.eq_zero_iff_mem.2 (hρ (σ.symm j))

variable (V) in
def Exact (a b : ℕ) : Prop := ∀ v : V, a • v = 0 ↔ ∃ w, b • w = v

theorem Exact.equiv {a b} (h : Exact V a b) (e : V ≃+ M) : Exact M a b := e.surjective.forall.2 fun v => by
  simpa only [e.surjective.exists, ← map_nsmul, e.map_eq_zero_iff, e.apply_eq_iff_eq] using h v

theorem Exact.tensor [Module R V] [Module.Flat R M] {a b} (h : Exact V a b) : Exact (V ⊗[R] M) a b := by
  have e (c : ℕ) : LinearMap.rTensor M (c • (.id : V →ₗ[R] V)) = c • .id := by ext; rfl
  have := Module.Flat.rTensor_exact M (f := b • (.id : V →ₗ[R] V)) (g := a • (.id : V →ₗ[R] V)) h
  rwa [e, e] at this

variable [Module A V] {ρ : R →+* Module.End A V} {Y : OperatorCalculus.Cx R}

theorem Exact.tens {X : DGModule A} {t a b} (h : Exact V a b) (is : Lim.IsTens ρ Y X t) {I : Ideal R} (kill : ∀ r ∈ I, ρ r = 0)
    (fl : ∀ n, Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] Y.X n)) (x : X) (hx : a • x = 0) : ∃ y, b • y = x := by
  classical
  let _ := Module.compHom V ρ
  let _ := Module.compHom V (Ideal.Quotient.lift I ρ kill)
  have : IsScalarTower R (R ⧸ I) V := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨e, -⟩ := is.exists_sum fun _ _ => rfl
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [← map_nsmul, e.map_eq_zero_iff] at hx
  choose y hy using fun n => (h.tensor.equiv (AlgebraTensorModule.cancelBaseChange R (R ⧸ I) (R ⧸ I) V (Y.X n)).toAddEquiv (x n)).1 congr($hx n)
  exact ⟨e (∑ n ∈ x.support, .of _ n (y n)), by simp only [← map_nsmul, Finset.smul_sum, hy, DirectSum.sum_support_of]⟩

theorem lift_add {X : DGModule A} {b} (is : Lim.IsTens ρ Y X b) {T : Type} [AddCommGroup T] (f : ∀ n, V →+ Y.X n →+ T)
    (bal : ∀ n r v y, f n (ρ r v) y = f n v (r • y)) : ∃ g : X →+ T, ∀ n y v, g (b n y v) = f n v y := by
  let _ := Module.compHom V ρ
  obtain ⟨e, he⟩ := is.exists_sum fun _ _ => rfl
  exact ⟨(DirectSum.toAddMonoid fun n => liftAddHom (f n) (bal n)).comp e.symm.toAddMonoidHom, by simp [← he]⟩

variable {p j : ℕ} {B Γ J : Type} [CommGroup B] [CommGroup Γ] [TopologicalSpace Γ] [SmallCategory J] (G : Grid Γ J)

theorem meas_ind (U : OpenSubgroup Γ) {P : Iwasawa A Γ → Prop} (congr : ∀ μ ν, proj U μ = proj U ν → P μ → P ν)
    (one : ∀ a t, P (algebraMap A _ a * of A t)) (add : ∀ μ ν, P μ → P ν → P (μ + ν)) (μ) : P μ := by
  suffices ∀ z, ∃ ν, proj U ν = z ∧ P ν from (this _).elim fun ν h => congr ν μ h.1 h.2
  refine fun z => MonoidAlgebra.induction_linear z ⟨_, by simp, one 0 1⟩ ?_ (QuotientGroup.mk_surjective.forall.2 fun t a => ⟨_, by simp, one a t⟩)
  rintro _ _ ⟨μ, rfl, h⟩ ⟨ν, rfl, k⟩
  exact ⟨_, map_add .., add μ ν h k⟩

theorem act_congr {c} {U : OpenSubgroup Γ} (le : U ≤ ⟨(G.q c).ker, G.isOpen c⟩) {μ ν} (e : proj U μ = proj U ν) : G.act A c μ = G.act A c ν :=
  congrArg (MonoidAlgebra.lift A _ _ ((shift A).comp (QuotientGroup.kerLift (G.q c))))
    ((transition_proj le μ).symm.trans (e ▸ transition_proj le ν))

theorem act_nat {c c'} (u : c ⟶ c') (μ f) : G.act A c μ f ∘ G.map u = G.act A c' μ (f ∘ G.map u) := by
  induction μ using meas_ind (⟨(G.q c).ker, G.isOpen c⟩ ⊓ ⟨(G.q c').ker, G.isOpen c'⟩) with
  | congr μ ν e h => rwa [← act_congr G inf_le_left e, ← act_congr G inf_le_right e]
  | one a t => ext; simp [G.map_mul]
  | add μ ν h k => simp only [map_add, LinearMap.add_apply, ← h, ← k]; rfl

theorem act_map (π : A' →+* A) (c μ f) : G.act A c (mapCoeff Γ π μ) (π ∘ f) = π ∘ G.act A' c μ f := by
  induction μ using meas_ind ⟨(G.q c).ker, G.isOpen c⟩ with
  | congr μ ν e h => rwa [← act_congr G le_rfl e, ← act_congr G (μ := mapCoeff Γ π μ) (ν := mapCoeff Γ π ν) le_rfl (congrArg (MonoidAlgebra.mapRingHom _ π) e)]
  | one a t => ext; simp
  | add μ ν h k => ext; simp [h, k]

variable {G} in
theorem isRed [Algebra (ZMod p) A] [Algebra (ZMod (p ^ j)) A'] {π : A' →+* A} {β' : B →* A'} {β : B →* A} (th : IsThick p j π β' β)
    {C : LinearComplexDiagram A' J} {X : LinearComplexDiagram A J} (r : ∀ c, C.obj c →+ X.obj c) {φ : R →+* Iwasawa A' Γ} {φ₀} (hφ : φ₀ = (mapCoeff Γ π).comp φ)
    (s : Tens G φ Y C) (t : Tens G φ₀ Y X) (e : ∀ c n y f, r c (s.b c n y f) = t.b c n y (π ∘ f))
    (fl : ∀ c, ∃ I : Ideal R, (∀ a ∈ I, G.act A' c (φ a) = 0) ∧ ∀ n, Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] Y.X n)) :
    Pat.IsRed (C.cx (p ^ j) β') (X.cx p β) fun c => r c.1 := by
  subst hφ
  refine ⟨⟨fun ⟨c, _⟩ => (⟨?_, (s.is c).ind ?_ ?_⟩ : IsHom 0 (r c)), fun {c c'} u => (s.is c.1).ind (fun n y f => ?_) fun x y a b => ?_⟩,
    fun c => (t.is c.1).ind (fun n y => th.surj.comp_left.forall.2 fun f => ⟨_, e ..⟩) ?_, fun ⟨c, _⟩ x hx => ?_, fun ⟨c, _⟩ => ?_⟩
  · intro m x hx
    obtain ⟨pr, h⟩ := exists_projection_piece (C.obj c).isDG m
    have : ∀ x, r c (pr x) ∈ DifferentialGrading.X m := (s.is c).ind (fun n y f => by
      rw [h _ _ ((s.is c).deg n y f)]
      split_ifs with k
      · rw [e, ← k]; apply (t.is c).deg
      · simp) (by simp +contextual [add_mem])
    simpa [h m x hx] using this x
  · simp [e, (s.is c).comm, (t.is c).comm]
  · simp +contextual
  · change r _ (β' u.2 • C.map u.1 _) = β u.2 • X.map u.1 (r _ _)
    rw [e, s.nat, t.nat, ← map_smul, ← map_smul, e]
    congr 1; ext; simp [th.map]
  · simp only [map_add, a, b]
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add ..⟩
  · obtain ⟨Q, _, q, hq⟩ : ∃ (Q : Type) (_ : AddCommGroup Q) (q : C.obj c →+ Q), ∀ x, q x = 0 ↔ ∃ y, p • y = x :=
      ⟨_, inferInstance, QuotientAddGroup.mk' (nsmulAddMonoidHom p).range, QuotientAddGroup.eq_zero_iff⟩
    have ex (n : ℤ) : ∃ g : (G.Q c → A) →+ Y.X n →+ Q, ∀ f y, g (π ∘ f) y = q (s.b c n y f) := by
      have le : (π.toAddMonoidHom.compLeft _).ker ≤ ((LinearMap.toAddMonoidHom'.comp (s.b c n)).flip.compr₂ q).ker := fun f hf => by
        choose g hg using fun x => (th.ker (f x)).1 (congrFun hf x)
        obtain rfl : f = p • g := by ext; simp [hg]
        exact AddMonoidHom.ext fun y => (hq _).2 ⟨_, (map_nsmul (s.b c n y) p g).symm⟩
      exact ⟨_, fun f => DFunLike.congr_fun ((π.toAddMonoidHom.compLeft _).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv th.surj.comp_left)
        ⟨(LinearMap.toAddMonoidHom'.comp (s.b c n)).flip.compr₂ q, le⟩ f)⟩
    choose g hg using ex
    obtain ⟨k, hk⟩ := lift_add (t.is c) g fun n a => th.surj.comp_left.forall.2 fun f y => by
      simp only [RingHom.comp_apply, act_map, hg, (s.is c).bal]
    have : ∀ x, q x = k (r c x) := (s.is c).ind (by simp [e, hk, hg]) (by simp +contextual)
    exact (hq x).1 ((this x).trans ((congrArg k hx).trans k.map_zero))
  · obtain ⟨I, kill, fl⟩ := fl c
    refine Exact.tens (fun f => ⟨fun h => ?_, ?_⟩) (s.is c) kill fl
    · choose g hg using fun x => th.flat (f x) (by simpa using congrFun h x)
      exact ⟨g, by ext; simp [hg]⟩
    · rintro ⟨g, rfl⟩
      have : (p : A') ^ j = 0 := by rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ j)) A'), ZMod.natCast_self, map_zero]
      ext; simp [← mul_assoc, ← pow_succ', pow_eq_zero_of_le (show j ≤ j - 1 + 1 by omega) this]

end ArtinAllFields.SphereSpectrum.Lim.FlatTensorProducts
