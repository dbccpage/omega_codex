import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.CoverRankOne
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open L.Loc Filter
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p} {F : Loc.Model 𝔈 K}
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {E : Edge p 𝒢} {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p}

variable (F s) in
structure Cover : Type 1 where
  G : C.Rec.Cover p K (Fin a)
  v : Bool → G.X
  base : ∀ t, G.IsBase (C.Rec.emb K ∘ s t) (v t)
  ind : ∃ r b, G.IsInd 2 r b ∧ ∀ t τ, τ ∈ Set.range (C.Rec.emb K ∘ s t) ↔ r τ ≡ rot t [MOD 2]
  e : C.Rec.Pole p (F.Idx 1) ≃ C.Rec.Pole p (Fin a)
  act : ∀ (g : GL (Fin 1) K) (α : C.Rec.M p (Fin a)) (β : C.Rec.M p (F.Idx 1)), (∀ i, α (e i) = β i) → ∀ i, G.act (g 0 0) α (e i) = F.pull g 1 β i
  act_p : ∀ (n : ℕ) (α : C.Rec.M p (Fin a)) i, G.act ((p : K) ^ n) α (e i) = dilate n (α ∘ e) i
  sign : Bool → ℤˣ
  bracket : ∀ t χ (k : C.Rec.Emb p K → ℤ), F.PosOn t .one χ → (∀ σ, k (cEmb σ) = integerWeights χ σ) → ∀ x y i,
    ((∏ j, ((k (C.Rec.emb K (s t j)) - 1).toNat.factorial : ℂ_[p])) •
      G.F 𝔈.toRoots (C.Rec.emb K ∘ s t) (v t) (ext0 fun u => (χ u : ℂ_[p])) k) (e i) =
      (sign t : ℤ) * F.tM t .one χ (fun g => if ‖g 0 0‖ = 1 then 1 else 0) x y i

variable (F) in
theorem nonempty_cover (hp : 7 ≤ p) (hs : IsList K s) : Nonempty (Cover F s) := by
  obtain rfl : a = F.a := by simpa using Fintype.card_of_bijective (F.emb.symm.bijective.comp hs.bij)
  have ex t : ∃ π : Equiv.Perm (Fin F.a), C.Rec.emb K ∘ s t = (fun i => cEmb (F.emb (t, i))) ∘ π := by
    have (i : Fin F.a) : ∃ j, (s t i).toAlgHom.comp K.val = F.emb (t, j) := by
      obtain ⟨⟨u, j⟩, e⟩ := F.emb.surjective ((s t i).toAlgHom.comp K.val)
      obtain rfl : u = t := by rw [← F.side_emb u j, e, hs.side]
      exact ⟨j, e.symm⟩
    choose π h using this
    exact ⟨.ofBijective π (Finite.injective_iff_bijective.1 fun i j e => congrArg Prod.snd (@hs.bij.1 (t, i) (t, j) (by simp only [h, e]))),
      funext fun i => congrArg cEmb (h i)⟩
  choose π hπ using ex
  refine ⟨F.cover, F.xS, fun t => hπ t ▸ CoverRankOne.isBase_perm (F.isBase t) _, ⟨_, _, F.isInd, fun t τ => ?_⟩, (LocalModelAction.poleCongr F.idxOne).symm,
    fun g α β h i => ?_, fun n α i => F.cover_act_p n α _, fun t => (π t).sign, fun t χ k hχ hk x y i => ?_⟩
  · obtain ⟨⟨u, j⟩, rfl⟩ := cEmb_bijective.2.comp F.emb.surjective τ
    rw [hπ, (π t).surjective.range_comp]
    cases t <;> cases u <;> simp [cEmb_bijective.1.eq_iff, Nat.ModEq]
  · obtain rfl : α = LocalModelAction.renameVariables F.idxOne β := DFunLike.ext _ _ fun i => h (subPole F.idxOne i)
    rw [F.cover_act_rename]; exact congrArg (F.pull g 1 β) ((LocalModelAction.poleCongr _).apply_symm_apply i)
  have e (u : Kˣ) : C.Rec.smooth (ext0 fun u => (χ u : ℂ_[p])) k u = sm χ u := by
    rw [C.Rec.smooth, ext0, Units.val_injective.extend_apply, C.Rec.algChar, ← cEmb_bijective.prod_comp]
    change _ = ((χ u / algHom (integerWeights χ) u : ℂ_[p]ˣ) : ℂ_[p])
    simp only [hk, Units.val_div_eq_div_val, algHom_apply]; rfl
  rw [C.Rec.Cover.F]
  generalize C.Rec.smooth (ext0 fun u => (χ u : ℂ_[p])) k = η at e
  have ok : F.cover.FractionHypotheses (fun i => cEmb (F.emb (t, i))) (F.xS t) (C.Rec.onUnits η) k := ⟨F.isBase t, C.Rec.LF.isSchwartz_onUnits₂ fun a ha => by
    lift a to Kˣ using ha.isUnit
    have := FiniteDimensional.complete ℚ_[p] K
    rw [← Units.isOpenEmbedding_val.map_nhds_eq, eventually_map]
    exact (hχ.isAlg.smooth.eventually_eq a).mono fun u h => by rw [e, e, h],
    fun i => by simpa [hk, Weight.one] using hχ.pos i, .inl (by simp [C.Rec.onUnits])⟩
  have q : F.tM t .one χ (fun g => if ‖g 0 0‖ = 1 then 1 else 0) x y = F.pol t (fun g => C.Rec.onUnits η (g 0 0)) (fun _ => 1) (fun σ => k (cEmb σ)) := by
    refine congr (congrArg₂ (F.pol t) (funext fun g => ?_) (funext fun σ => ?_)) (funext fun σ => ?_)
    · rw [← e, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
      exact (ite_div ..).trans (if_congr .rfl (one_div _) (zero_div _))
    · exact map_one _
    · simp [hk, Weight.shift, Weight.one]
  have f : ∏ j, ((k (C.Rec.emb K (s t j)) - 1).toNat.factorial : ℂ_[p]) = ∏ j, ((k (cEmb (F.emb (t, j))) - 1).toNat.factorial : ℂ_[p]) :=
    Fintype.prod_equiv (π t) _ _ fun j => congrArg (fun τ => ((k τ - 1).toNat.factorial : ℂ_[p])) (congrFun (hπ t) j)
  rw [f, hπ, smul_smul, ok.frac_perm, smul_comm, ← F.rename_pol ok (by simp [C.Rec.onUnits]), ← q, Units.smul_def, ← zsmul_eq_mul]
  exact congrArg (fun i => ((π t).sign : ℤ) • F.tM t .one χ _ x y i) ((LocalModelAction.poleCongr F.idxOne).apply_symm_apply i)

end ArtinSoluble.L.CharacterCase
