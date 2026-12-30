import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Units.Basis
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Units.AnnihilatorIdeal
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

variable (S) in
structure UBasis where
  r : ℕ
  u : ∀ m, Fin (r + 1) → (F.StageField m)ˣ
  τ : Fin (r + 1) → S.H →* Multiplicative (ZMod F.q)
  ψ : Fin (r + 1) → S.LevelClassGroup →* Multiplicative (ZMod p)
  basis : S.IsUBasis fun a => S.localArtinSymbol fun m => princ (u m a)
  τ_smooth : ∀ a, IsLocallyConstant (τ a)
  ψ_smooth : ∀ a, IsLocallyConstant (ψ a)
  kum : ∀ a g, S.kummerClass (S.localArtinSymbol fun m => princ (u m a)) g = (ψ a (S.toCl g)).toAdd
  stage : ∀ᶠ m in NatHyperfilter, Zeta.IsBasis (S.st m) (u m) 0 (fun a => S.stageCharacter (τ a) m) fun a => S.chrCl (ψ a) m

theorem exists_uBasis (h : S.Ample) : Nonempty (UBasis S) := by
  have s := Fld.Lev.Ample.surj h
  obtain ⟨r, u, hu, root, hb⟩ := UnitBasis.exists_basis h
  choose τ sτ dual using UnitBasis.exists_dual (Fld.Lev.Ample.hypU h) hb
  obtain ⟨ζ, hζ, H⟩ := UnitBasis.exists_zeta s
  choose ψ sψ kum res using fun a => H _ (hu a)
  refine ⟨r, fun m a => u a m, τ, ψ, hb, sτ, sψ, kum, ?_⟩
  filter_upwards [S.pic_st s, F.deg_st, S.bijOn_st, eventually_all.2 res,
    eventually_all.2 fun a => eventually_all.2 fun b => (S.isChrH (sτ a)).lim fun m => princ (u b m)] with m ⟨n, hn, pic⟩ deg bij res lim
  refine ⟨?_, ⟨n, hn, fun x => (pic x).elim fun a h => ⟨a⁻¹, by rwa [map_inv, ← div_eq_mul_inv]⟩⟩, ?_, fun a => UnitBasis.mem_units.1 (hu a) m,
    congrFun root m, fun a => ?_, fun a b => ((S.isChrH (sτ a)).part m _).trans ((lim a b).trans (dual a b)),
    fun a => (S.isChrCl (sψ a)).cls m, ζ m, hζ m, res⟩
  · obtain ⟨k, pos, e⟩ := F.q_spec
    exact ⟨k - 1, by rwa [Nat.sub_add_cancel pos]⟩
  · rw [Zeta.rk, deg, ← bij.image_eq, bij.injOn.ncard_image, Set.ncard_coe_finset, ← UnitBasis.card_basis h hb]; rfl
  · simpa only [Function.comp_def, (S.isChrH (sτ a)).part] using (S.isChrH (sτ a)).smooth m

theorem exists_stKills {r : ℕ} (u : Fin (r + 1) → ∀ i : StageIndex₂, StageRing W Γ i.1) {χ : S.LevelClassGroup →ₜ* Γ} {l} (h : Kills (spanPSupIU p (lim W Γ ∘ u)) χ l) :
    ∃ la, Approx l la ∧ ∀ i : StageIndex₂, StKills (p := p) (S.st i.2) (chrCl W χ i) (spanPSupIU p (u · i)) (la i) := by
  obtain ⟨f, hf, e⟩ := UnitBasis.exists_polar (isLim W Γ) u (PolarWords.letter_mul χ h.1) (UnitBasis.killsG_letter h)
  have cls := fun i : StageIndex₂ => UnitBasis.cls₂ (hf i).1 (isClassFn_chrCl W χ i) fun a b => a * b⁻¹.1
  refine ⟨fun i x => f i x * (chrCl W χ i x)⁻¹.1, ⟨cls, fun x => ?_⟩,
    fun i => ⟨cls i, by simpa only [Units.inv_mul_cancel_right] using (hf i).2⟩⟩
  refine ((Group.isUnit (χ (limCl S x))).map (of (OO W))).mul_left_cancel ?_
  rw [← e, ← (approx_chrCl W χ).lim x, ← map_mul, mul_comm]
  exact congrArg _ (funext fun i => Units.inv_mul_cancel_right _ _)

theorem real_katz_mem (g h : S.LevelClassGroup) :
    (of (OO W) g - 1) * (of (OO W) h - 1) * (real κ).katz S ∈ S.J (OO W) ⊔ Ideal.span {(p : Iwasawa (OO W) S.LevelClassGroup)} := by
  let ρ : Iwasawa W S.LevelClassGroup →+* ∀ i : StageIndex₂, StageRing W S.LevelClassGroup i.1 := RingHom.pi fun i => red W S.LevelClassGroup i.1
  have hρ : ∀ g, lim W S.LevelClassGroup (ρ (of W g)) = of (OO W) g := fun g =>
    (congrArg _ (funext fun _ => red_of g)).trans (lim_of (g := fun _ => g) tendsto_const_nhds)
  let C := S.J W ⊔ Ideal.span {(p : Iwasawa W S.LevelClassGroup)}
  have hC : C.map ((lim W S.LevelClassGroup).comp ρ) = S.J (OO W) ⊔ Ideal.span {(p : Iwasawa (OO W) S.LevelClassGroup)} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    refine congrArg (· ⊔ _) ((map_prod (Ideal.mapHom ((lim W S.LevelClassGroup).comp ρ)) _ _).trans (Finset.prod_congr rfl fun v _ => ?_))
    simp only [Ideal.mapHom_apply, augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one, RingHom.comp_apply, hρ]
  have key : ∀ a : ∀ i : StageIndex₂, StageRing W S.LevelClassGroup i.1, (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, a i ∈ C.map (red W S.LevelClassGroup i.1)) → lim W S.LevelClassGroup a ∈ C.map ((lim W S.LevelClassGroup).comp ρ) := by
    intro a ev
    rw [(isLim W S.LevelClassGroup).congr (b := fun i => if a i ∈ C.map (red W S.LevelClassGroup i.1) then a i else 0) (ev.mono fun _ h => (if_pos h).symm), ← Ideal.map_map]
    refine Ideal.mem_map_of_mem _ (mem_of_eval (Ideal.FG.map (IsNoetherian.noetherian C) _) fun i => ?_)
    rw [Ideal.map_map]
    split_ifs with h
    exacts [h, zero_mem _]
  rw [← hC]
  convert key (ρ ((of W g - 1) * (of W h - 1)) * fun i : StageIndex₂ => Zeta.zetaOne (κ.kr F S.LevelClassGroup i) (S.st i.2) fun x => (StageRing.of W (Pat.toCl S i x)).1)
    (StageUltrafilter₃.of_forall fun j => ?_) using 1
  · simp only [map_mul, map_sub, map_one, hρ]; rfl
  obtain ⟨x, rfl⟩ := S.recCl_surjective g
  obtain ⟨y, rfl⟩ := S.recCl_surjective h
  have H := isChr_toCl S j
  filter_upwards [UnitBasis.polar_st (pw S.LevelClassGroup j), H.lim x, H.lim y] with m k hx hy
  have := UnitBasis.zetaOne_mem (κ.kr F S.LevelClassGroup (j, m)) (S.isLev_st m) StageRing.nil (𝔞 := C.map (red W S.LevelClassGroup j))
    (by simpa only [map_natCast] using C.mem_map_of_mem (red W S.LevelClassGroup j) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    (χ := fun x => (StageRing.of W (Pat.toCl S (j, m) x)).1) (fun _ _ => by rw [map_mul, map_mul, Units.val_mul])
    (UnitBasis.cls₂ (H.cls m) (H.cls m) fun _ g => (StageRing.of W g).1)
    (k _ (fun g => Ideal.Quotient.mk _ (StageRing.of W g).1) ((UnitBasis.killsG_of ((Ideal.Quotient.mk (C.map (red W S.LevelClassGroup j))).comp (red W S.LevelClassGroup j)).toAddMonoidHom
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (C.mem_map_of_mem _ (Ideal.mem_sup_left h))).map (.id _)
        fun g => congrArg (Ideal.Quotient.mk _) (red_of g).symm)) (x m) (y m)
  rw [hx, hy] at this
  rw [Pi.mul_apply, RingHom.pi_apply, map_mul, map_sub, map_sub, map_one, red_of, red_of]
  exact this

end ArtinAllFields.Pat
