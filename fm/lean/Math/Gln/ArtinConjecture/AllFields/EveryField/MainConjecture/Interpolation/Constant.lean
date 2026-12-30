import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Patching
noncomputable section
namespace ArtinAllFields.EF.MC.Interpolation₂
open CategoryTheory HomologicalComplex Filter Sh IsLocalRing
open Pat (OO ultraLimitHom)
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {Λ O k : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing O] [IsLocalRing O] [Field k]

theorem exists_stMap (ψ : Λ →+* O) [IsLocalHom ψ] (j) : ∃ φ : TruncatedStageRing Λ j →+* TruncatedStageRing O j, ∀ a, φ (algebraMap Λ _ a) = algebraMap O _ (ψ a) :=
  ⟨Ideal.quotientMap (I := maximalIdeal Λ ^ (j + 1)) (maximalIdeal O ^ (j + 1)) ψ
    (Ideal.map_le_iff_le_comap.1 ((Ideal.map_pow ..).trans_le (Ideal.pow_right_mono (map_maximalIdeal_le ψ) _))), fun _ => rfl⟩

theorem numbered_map {A B : Type} [CommRing A] [CommRing B] {z : Datum N A S} (h : z.Numbered) (q : A →+* B) : (z.map q).Numbered :=
  ⟨fun v => funext fun i => by simp [Datum.map, h.s, esym], fun v i => by simp [Datum.map, Datum.poly, h.τ, Polynomial.eval_finset_sum]⟩

theorem disc_map {A B : Type} [CommRing A] [CommRing B] (z : Datum N A S) (q : A →+* B) : (z.map q).disc = q z.disc := by simp [Datum.disc, Sh.disc, Datum.map]

variable [IsNoetherianRing Λ] [IsNoetherianRing O]

theorem ae_comp (g : OO Λ →+* k) : FactorsThroughGerm (g.comp (Sh.lim Λ)) := fun a h =>
  (congrArg g (factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ)) (isLim_lim Λ) a h)).trans g.map_zero

variable [Algebra ℤ_[p] Λ] [Algebra ℤ_[p] O]

def ActsOn (V : Set F.Prime) (x : StageRingProduct (TruncatedStageRing Λ) →+* k) (y : Datum N Λ S) (t : F.Prime → Polynomial k) (T : D.Ops N S (TruncatedStageRing Λ)) (θ : k) : Prop :=
  ∀ d, ∀ c ∈ D.heckePart V (D.sop ⊥ x y.st) t d, (homologyMap (D.sop ⊥ x y.st T) d).hom c = θ • c

theorem ActsOn.limit {D V} {g : OO Λ →+* k} {y : Datum N Λ S} {t T θ} (acts : ActsOn D V (g.comp (Sh.lim Λ)) y t T θ) (hV : ∀ v ∈ V, ∀ m, D.pl v m = D.pl v 0)
    (cen : ∀ v k, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (T i * Oper.hecke _ _ v k - Oper.hecke _ _ v k * T i).Null) (dp : S.IsDeep) (pm : ¬ IsUnit (p : O)) (sy : y.Small)
    (ψ : Λ →+* O) [IsLocalHom ψ] (u : OO O →+* k) (hψ : ∀ a, g (ultraLimitHom _ a) = u (ultraLimitHom O (ψ ∘ a))) (δ : Fin N → S.H →* Oˣ) (sδ : ∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O)
    (hδ : ∀ i a, ψ (y.δ i (D.toH S a)) = δ i (D.toH S a)) (nb : Datum.Numbered { y.map ψ with δ })
    (inj : ∀ v : Sh.Tame S, Function.Injective fun i => u (ultraLimitHom O fun _ => δ i v.φ)) (T' : D.Ops N S (TruncatedStageRing O))
    (null : ∀ j (φ : TruncatedStageRing Λ j →+* TruncatedStageRing O j), IsSt p (TruncatedStageRing Λ j) → IsSt p (TruncatedStageRing O j) → (∀ a, φ (algebraMap Λ _ a) = algebraMap O _ (ψ a)) →
      ∀ᶠ m in ArtinSoluble.NatHyperfilter, ((T (j, m)).push φ _ - T' (j, m)).Null) (t' : ℕ → F.Prime → ℕ → O)
    (ht : ∀ v ∈ V, v ∉ S.primes → ∀ k, u (ultraLimitHom O fun i => t' i.2 v k) = (t v).coeff k) (θ' : ℕ → O) (d)
    (st : ∀ j, ∀ᶠ m in ArtinSoluble.NatHyperfilter, Stage D V (D.lev S m) (fun i => D.chr ((Units.map (algebraMap O (TruncatedStageRing O j)).toMonoidHom).comp (δ i)) m) d (T' (j, m))
      (fun v k => algebraMap O _ (t' m v k)) (algebraMap O _ (θ' m))) : θ = u (ultraLimitHom O fun i => θ' i.2) := by
  choose φ hφ using fun i : StageIndex₂ => exists_stMap ψ i.1
  have rd (a) : sqMap (R := TruncatedStageRing Λ) (R' := TruncatedStageRing O) φ (red Λ a) = red O (ψ ∘ a) := funext fun i => hφ i _
  have eq : y.st.map (sqMap (R := TruncatedStageRing Λ) (R' := TruncatedStageRing O) φ) = (y.map ψ).st :=
    congrArg y.map (show (sqMap (R := TruncatedStageRing Λ) (R' := TruncatedStageRing O) φ).comp (algebraMap Λ _) = (algebraMap O _).comp ψ from RingHom.ext fun a => rd fun _ => a)
  let z : Datum N O S := { y.map ψ with δ }
  have sm : (y.map ψ).Small := ⟨fun i a u => sy.δ i a (.of_map ψ _ (by rwa [map_sub, map_one])), fun v i => map_nonunit ψ _ (sy.η v i)⟩
  have ok : z.st.Ok := Datum.Small.ok (y := z) ⟨sδ, sm.η⟩ dp pm
  have oy := sy.ok dp fun h => pm (by simpa using h.map ψ)
  have same := sharp_congr D (sm.ok dp pm) ok (fun i a => Units.ext (congrArg (algebraMap O (StageRingProduct (TruncatedStageRing O))) (hδ i a))) rfl rfl
  rw [← eq] at same
  obtain ⟨X, ae, hX⟩ : ∃ X : StageRingProduct (TruncatedStageRing O) →+* k, FactorsThroughGerm X ∧ ∀ a, X (red O a) = u (ultraLimitHom O a) := ⟨_, ae_comp u, fun a => congrArg u (lim_red O a)⟩
  simp only [← hX] at ht inj ⊢
  refine limit_eq D oy hV cen (acts d) φ ok (numbered_map nb _) same ae (RingHom.ext ((red_surjective _).forall.2 fun a => ?_)) ?_ (T' := T')
    (Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun j => ?_)) _ ht _ (Pat.eventually_stageUltrafilter_iff.2 (.of_forall st))
  · rw [RingHom.comp_apply, RingHom.comp_apply, rd, hX, lim_red, hψ]
  · simp only [Datum.disc, Sh.disc, _root_.map_prod X, Finset.prod_ne_zero_iff, X.map_sub, sub_ne_zero]
    exact fun v _ i m => (inj v).ne (Finset.mem_offDiag.1 m).2.2
  · refine (null j (φ (j, 0)) (oy.ring j) (ok.ring j) (hφ (j, 0))).mono fun m h => ?_
    rwa [show φ (j, m) = φ (j, 0) from RingHom.ext (Ideal.Quotient.mk_surjective.forall.2 fun a => (hφ (j, m) a).trans (hφ (j, 0) a).symm)]

end ArtinAllFields.EF.MC.Interpolation₂
