import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Operators
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Cones
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open scoped ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

section Stage
open ArtinAllFields.Cx (Af Pl Side Pos Ker IsLev IsChar)
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]

def diamonds (δ : Fin N → (Af K)ˣ →* Rˣ) (v : Pl K) : Ideal R := .span {r | ∃ x i, IsSUnit ∅ x ∧ r = (δ i (part {v} x) : R) - 1}

variable (p n) in
theorem stageLevel_unit : ∃ k, ∀ (K R : Type) [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K)) (v : Pl K)
    (hv : v ∉ S) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (A : Set (Pos K)) (c : Ker (n + 1) (n + 1) K R), IsLev p S → IsChar p (insert v S) δ →
    X.IsSupp S A → X.IsKernel c → ∀ u, IsSUnit ∅ u →
    IsRaise p hv (fun i => (δ i (unif v * part {v} u) : R)) (diamonds δ v) k (ord X S δ A c) (ord X (insert v S) δ A c) :=
  ⟨2 * Tm.expo (n + 1) + 3, fun _ _ _ _ _ _ _ _ _ hv _ _ _ lev ch su ker _ hu => Tm.isRaise_unit hv lev ch su ker hu⟩

def StChains.named {ι : Type} {S T : Set (Pl K)} (C : StChains K R) (f : ι → StName p R S T) : OperatorComplex R ι := rename f ⟨C.Y, C.op⟩

theorem IsRaise.raised {ι : Type} {S T : Set (Pl K)} {v} {hv : v ∉ S} {x : Fin N → R} {𝔡 k C C'} (h : IsRaise p hv x 𝔡 k C C') (e : T = insert v S)
    {f : ι → StName p R S T} {a : ℕ → ι} {g : ι → Prop} (ha : ∀ j, f (a j) = .hecke v hv j) (hg : ∀ b, g b → ∀ j, f b ≠ .hecke v hv j) :
    Raised p k a g x 𝔡 (C.named f) (C'.named f) := by
  subst e
  obtain ⟨L, α, β, ko, c, i, r⟩ := h
  exact ⟨rename f L, isKoszul_rename f (fun j => a (j + 1)) (by simpa only [ha] using ko), α, β, c, fun b m => i _ (hg b m), r⟩

end Stage

variable (S) in
theorem exists_frob {w : Place p} {φ} (h : w.IsFrob F.G φ) :
    ∃ u : F.IdeleSequence, (∀ m, IsSUnit ∅ (u m)) ∧ (S.localArtinSymbol fun m => unif ((F.prime w).st m) * part {(F.prime w).st m} (u m)) = S.loc w φ := by
  obtain ⟨ψ, k, e⟩ := S.exists_frobenius_localArtinSymbol_uniformiser w
  have m := k.isFrob_iff.1 h
  obtain ⟨u, hu, e'⟩ := (S.image_inertia w).le ⟨_, m, rfl⟩
  refine ⟨u, hu, ?_⟩
  rw [← mul_inv_cancel_left ψ φ, S.loc_mul ⟨k.mem_D, k.mem⟩ ⟨w.D.mul_mem (w.D.inv_mem k.mem_D) h.mem_D, m.2⟩, e, ← e', ← map_mul, Pi.mul_def]

theorem into_diamonds (δ : S.Tor (n + 1) →ₜ* Γ) (w : Place p) : Into (lim W Γ) (fun i : StageIndex₂ => diamonds (chr W δ i) ((F.prime w).st i.2))
    (.span {x | ∃ g ∈ w.I, ∃ k, x = of (OO W) (δ (S.emb k (S.loc w g))) - 1}) := by
  refine (isLim W Γ).into_span (fun i => ⟨_, 1, 0, fun _ _ => by rw [Units.val_one, map_one], rfl⟩) fun a m => ?_
  choose x k hx e using m
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := StageUltrafilter₃) (P := fun j i => k i = j)).1 (.of_forall fun _ => ⟨_, rfl⟩)
  rw [(isLim W Γ).congr (a := a) (b := (fun i : StageIndex₂ => (chr W δ i j (part {(F.prime w).st i.2} (x i))).val) - 1)
    (hj.mono fun i h => by rw [e, h, Pi.sub_apply, Pi.one_apply]), map_sub, map_one, lim_chr]
  refine Ideal.span_mono ?_ ((augIdeal_topologicalClosure (A := OO W) ((fun g => δ (S.emb j (S.loc w g))) '' w.I)).le
    (Ideal.subset_span ⟨_, ?_, rfl⟩))
  · rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩; exact ⟨g, m, j, rfl⟩
  refine mem_closure_of_tendsto (((map_continuous (δ.comp (S.emb j))).tendsto _).comp
    (tendsto_lim fun l => S.localArtinSymbol fun m => part {(F.prime w).st m} (x (l, m)))) (.of_forall fun l => Subgroup.subset_closure ?_)
  obtain ⟨g, m, e⟩ := (S.image_inertia w).ge ⟨fun m => x (l, m), fun m => hx (l, m), rfl⟩
  exact ⟨g, m.1, congrArg (fun a => δ (S.emb j a)) e⟩

theorem patchedOperatorComplex_named {S' : F.Lev} (δ : S'.Tor N →ₜ* Γ) (𝒮) :
    (patchedOperatorComplex (lim W Γ) fun i : StageIndex₂ => (stC κ δ 𝒮 i).named (stName (S := S) (T := T) i)) = ⟨(chains κ δ).Y 𝒮, (chains κ δ).op 𝒮⟩ := by
  rw [funext (op_eq (S := S) (T := T) κ δ 𝒮)]; dsimp only [patchedOperatorComplex, StChains.named]

variable (W) in
theorem chr_toTor (δ : T.Tor N →ₜ* Γ) (j : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ (x : (ArtinAllFields.Cx.Af (F.StageField m))ˣ) k,
    chr W (δ.comp (S.toTor T N le_rfl)) (j, m) k x = chr W δ (j, m) k (part (S.st m) x) := by
  refine Fld.eventually_forall fun x => ?_
  filter_upwards [chr_eq W (δ.comp (S.toTor T N le_rfl)) j x, chr_eq W δ j fun m => part (S.st m) (x m)] with m a b k
  rw [a, b, ← map_localArtinSymbol_eq_part, ← torMap_emb]; rfl

theorem eventually_raised_stageComplex {w} (hw : w ∉ S) (δ : (S.add w).Tor (n + 1) →ₜ* Γ) (𝒮 : Set (S.Fam (n + 1))) (h : S.IsSupport 𝒮) (u : F.IdeleSequence)
    (hu : ∀ m, IsSUnit ∅ (u m)) : ∃ k, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Raised (ι := Name S (S.add w) (Iwasawa (OO W) Γ)) p k (.hecke w hw)
      (fun a => ∀ v h j, a = .hecke v h j → (F.prime v).st i.2 ∉ (S.add w).st i.2)
      (fun j => (chr W δ i j (unif ((F.prime w).st i.2) * part {(F.prime w).st i.2} (u i.2))).val) (diamonds (chr W δ i) ((F.prime w).st i.2))
      ((stC κ (δ.comp (S.toTor _ _ le_rfl)) 𝒮 i).named (stName i)) ((stC κ δ (raise (S.add w) 𝒮) i).named (stName i)) := by
  obtain ⟨k, H⟩ := stageLevel_unit p n
  have e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (x : StageIdeles F i) k, chr W (δ.comp (S.toTor _ _ le_rfl)) i k x = chr W δ i k (part (S.st i.2) x) :=
    StageUltrafilter₃.of_forall (chr_toTor W δ)
  use k
  filter_upwards [st_notMem hw, e, StageUltrafilter₃.snd (agree_raise (S.le_add w) h)] with i m e ag
  have R := H (F.StageField i.2) (StageRing W Γ i.1) (F.side i.2) _ _ m (chr W δ i) _ _ (S.isLev_st i.2) (by rw [← S.st_add]; exact isChar W δ i)
    (isSupp_supp i.2 𝒮) (isKernel_ker κ i) _ (hu i.2)
  rw [← S.st_add, ← ord_congr (S := (S.add w).st i.2) (δ := chr W δ i) (fun _ _ => rfl) ag,
    ← ord_congr (S := S.st i.2) (δ := chr W (δ.comp (S.toTor _ _ le_rfl)) i) (δ' := chr W δ i) (A := supp 𝒮 i.2)
      (fun k x => by rw [chr_part, e]) fun _ _ => .rfl] at R
  refine R.raised (S.st_add w i.2) (fun _ => dif_neg m) ?_
  rintro (_ | ⟨v, hv, l⟩) g j <;> rw [stName]
  · simp
  · have := g v hv l rfl
    rw [S.st_add, Set.mem_insert_iff, not_or] at this
    simp [this]

theorem real_level {w} (hw : w ∉ S) (φ) (h : w.IsFrob F.G φ) (δ : (S.add w).Tor (n + 1) →ₜ* Γ) (𝒮) (h𝒮 : S.IsSupport 𝒮) :
    (real κ).Level hw φ δ 𝒮 := by
  obtain ⟨u, hu, e⟩ := exists_frob (S.add w) h
  obtain ⟨k, H⟩ := eventually_raised_stageComplex κ hw δ 𝒮 h𝒮 u hu
  have R := (isLim W Γ).raised (into_diamonds δ w) H
  simp only [lim_chr, ideleLimit_const fun m => unif ((F.prime w).st m) * part {(F.prime w).st m} (u m), e, patchedOperatorComplex_named] at R
  obtain ⟨L, ko, α, β, a, b, c⟩ := R
  refine ⟨L, α, β, k, ko, a, fun x g => b x ?_, c⟩
  obtain _ | ⟨v, hv, j⟩ := x
  · exact .of_forall fun _ _ _ _ e => by cases e
  · exact (st_notMem (g v hv j rfl)).mono fun _ m _ _ _ e => by cases e; exact m

end ArtinAllFields.Pat
