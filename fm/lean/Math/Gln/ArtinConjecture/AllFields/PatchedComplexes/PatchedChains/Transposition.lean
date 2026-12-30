import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Level
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.TamePrime
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open scoped ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem perm_emb (v : S.primes) (s : Equiv.Perm (Fin N)) (k a) :
    S.perm v s (S.emb k a) = S.emb k (S.part {v}ᶜ a) * S.emb (s k) (S.part {v} a) := funext fun j => by
  have e : ∀ (i j : Fin N) a, S.emb i a j = if j = i then a else 1 := fun i j a => Pi.mulSingle_apply i a j
  change S.part {v}ᶜ (S.emb k a j) * S.part {v} (S.emb k a (s⁻¹ j)) = _
  simp only [Pi.mul_apply, e, Equiv.Perm.inv_eq_iff_eq, apply_ite (S.part _), map_one]

variable (W) in
theorem chr_perm (δ : S.Tor N →ₜ* Γ) (v : S.primes) (s : Equiv.Perm (Fin N)) (j : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ (x : (ArtinAllFields.Cx.Af (F.StageField m))ˣ) k,
    chr W (δ.comp (S.perm v s)) (j, m) k x = chr W δ (j, m) k (part (S.st m \ {v.1.st m}) x) * chr W δ (j, m) (s k) (part {v.1.st m} x) := by
  refine Fld.eventually_forall fun x => ?_
  have one : ∀ w : S.primes, (∀ᶠ m in NatHyperfilter, w.1.st m = v.1.st m) ↔ w = v := fun w => by
    simpa only [Set.image_singleton, Set.mem_singleton_iff] using st_mem_image (V := {v}) (v := w)
  have mem : ∀ (w : S.primes) m, w.1.st m ∈ S.st m := fun w _ => .inl ⟨_, w.2, rfl⟩
  filter_upwards [chr_eq W (δ.comp (S.perm v s)) j x, chr_eq W δ j fun m => part (S.st m \ {v.1.st m}) (x m),
    chr_eq W δ j fun m => part {v.1.st m} (x m)] with m a b c k
  rw [a, b, c, ← map_mul, ← QuotientGroup.mk_mul, ← map_mul, S.localArtinSymbol_part, S.localArtinSymbol_part]
  simp only [Set.mem_diff, mem, true_and, Ultrafilter.eventually_not, Set.mem_singleton_iff, one]
  exact congrArg (fun t => StageRing.of W (δ t : Qt Γ j)) (perm_emb v s k (S.localArtinSymbol x))

theorem eventually_isSame_stageComplex_perm (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮 : Set (S.Fam (n + 1))) (v : S.primes) (h : S.IsSupport 𝒮) (ig : S.Ignores 𝒮 v)
    (deep : v.1.place.IsDeep F.G) (s) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsSame p (S.st i.2) (stC κ (δ.comp (S.perm v s)) 𝒮 i) (stC κ δ 𝒮 i) := by
  choose b H using stageSwap p n
  have dp : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Ideal.absNorm (v.1.st i.2).asIdeal ≡ 1 [MOD p ^ b (i.1 + 1)] := StageUltrafilter₃.of_forall fun j => v.1.deep_st deep (b (j + 1))
  have e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (x : StageIdeles F i) k, chr W (δ.comp (S.perm v s)) i k x =
      chr W δ i k (part (S.st i.2 \ {v.1.st i.2}) x) * chr W δ i (s k) (part {v.1.st i.2} x) := StageUltrafilter₃.of_forall (chr_perm W δ v s)
  filter_upwards [StageUltrafilter₃.snd (agree_ignores h ig), dp, e] with i ⟨A, hA, ag⟩ dp e
  rw [stC, stC, ord_congr (δ := chr W δ i) (fun _ _ => rfl) ag, ord_congr (δ := chr W (δ.comp (S.perm v s)) i) (fun _ _ => rfl) ag]
  refine H (i.1 + 1) (F.StageField i.2) (StageRing W Γ i.1) (F.side i.2) (S.st i.2) (v.1.st i.2) _ _ A _ s (isChar W δ i) (isChar W _ i) (.inl ⟨v.1, v.2, rfl⟩) hA
    (isKernel_ker κ i) StageRing.p_pow (fun k => MonoidHom.ext fun x => ?_) dp fun k x => by rw [chr_part, e]
  rw [MonoidHom.pow_apply, chr, MonoidHom.comp_apply, ← map_pow, Qt.pow_eq_one, map_one, MonoidHom.one_apply]

theorem exists_homotopyEquiv_inter_op {C C' : ∀ i : StageIndex₂, StChains (F.StageField i.2) (StageRing W Γ i.1)} (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsSame p (S.st i.2) (C' i) (C i))
    {D D' : OperatorComplex (Iwasawa (OO W) Γ) (Name S S (Iwasawa (OO W) Γ))} (e' : (patchedOperatorComplex (lim W Γ) fun i : StageIndex₂ => (C' i).named (stName i)) = D')
    (e₀ : (patchedOperatorComplex (lim W Γ) fun i : StageIndex₂ => (C i).named (stName i)) = D) :
    ∃ f : HomotopyEquiv D'.X D.X, ∀ a, CyclicPatchedModules.Inter ⊥ 0 (mat f.hom) (D'.op a) (D.op a) := by
  subst e' e₀
  dsimp only [StChains.named]
  let P (i : StageIndex₂) (f : (C' i).Y ⟶ (C i).Y) := ∀ a : StName p (StageRing W Γ i.1) (S.st i.2) (S.st i.2), CyclicPatchedModules.Inter ⊥ 0 (mat f) ((C' i).op a) ((C i).op a)
  obtain ⟨f, k, e, H⟩ := (isLim W Γ).equiv (P := P) h
  refine ⟨k, fun a => ?_⟩
  rw [e, ← patchedGradedMap_mat]
  exact (isLim W Γ).inter into_bot (H.mono fun _ h => h _)

theorem real_swap (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮 v) (h : S.IsSupport 𝒮) (ig : S.Ignores 𝒮 v) (deep : v.1.place.IsDeep F.G) (s) :
    (real κ).Swap δ 𝒮 v s := by
  have a := eventually_isSame_stageComplex_perm κ δ 𝒮 v h ig deep s
  have b := exists_homotopyEquiv_inter_op a (patchedOperatorComplex_named κ (δ.comp (S.perm v s)) 𝒮) (patchedOperatorComplex_named κ δ 𝒮)
  exact b

end ArtinAllFields.Pat
