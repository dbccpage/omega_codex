import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ComponentChains.Height
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ComponentChains.FrobeniusGenerator
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ComponentChains.LevelChain
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.MeasureTwists.LevelRaising
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.DerivationDivisibility.Basic
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {V : F.Lev} {𝓝 : Set (Ideal S.Λ)}
  {ψ : F.G → ℤ_[p]} {m m' : ℕ}

theorem Adm.exists_admissible_larger_level (hf : 𝓝.Finite) (h𝓝 : ∀ 𝔭 ∈ 𝓝, IsPlain S 𝔭) (hT : Adm S 𝓝 T) {𝔭} (h𝔭 : IsPlain T 𝔭) {P} (h : HoldsAtLargerLevel T P) :
    ∃ V, ∃ le : T ≤ V, Adm S 𝓝 V ∧ Spares T V 𝔭 ∧ P V le := by
  have h1 : ∀ᶠ w in fresh F, ∀ 𝔫 ∈ 𝓝, ¬ S.Collides 𝔫 w := (Filter.eventually_all_finite hf).2 fun 𝔫 h𝔫 => (h𝓝 𝔫 h𝔫).fresh
  obtain ⟨V, le, a, hP⟩ := h _ ((fresh_deep.and (h1.and h𝔭.fresh)) : ∀ᶠ w in fresh F, _)
  refine ⟨V, le, ⟨⟨hT.1.le.trans le, fun w hw hS => ?_⟩, fun 𝔫 h𝔫 w hw hS => ?_⟩, fun w hw hT' => (a w hw hT').2.2, hP⟩
  · exact (em (w ∈ T)).elim (fun h' => hT.1.deep w h' hS) fun h' => (a w hw h').1.1
  · exact (em (w ∈ T)).elim (fun h' => hT.2 𝔫 h𝔫 w h' hS) fun h' => (a w hw h').2.1 𝔫 h𝔫

section
variable {A : Type} [CommRing A] [CA.IsCNL A] [PComplete p A] {υ θ Θ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup} {𝔓 : Ideal (Iwasawa A T.LevelClassGroup)}

theorem height_comap_le {r : ℕ} {f : Fin r → Iwasawa A T.LevelClassGroup} (h : 𝔓 ∈ (fib T A ⊔ Ideal.span (Set.range f)).minimalPrimes) :
    (𝔓.comap (coef T A)).height ≤ (r + 1 : ℕ) := ArtinAllFieldsProofs.GoodComponentLevelChain.height_comap_coef_le _ h

theorem lt_height_of_kills {𝔭 : Ideal T.Λ} [𝔭.IsPrime] (hp : (p : T.Λ) ∈ 𝔭) {r : ℕ} {g : Fin r → F.G} {η : Fin r → F.G → ℤ_[p]}
    (hη : ∀ i, η i ∈ T.homs ℤ_[p]) (hd : (Matrix.of fun i j => η i (g j)).det ≠ 0) (hg : ∀ i, of ℤ_[p] (T.toCl (g i)) - 1 ∈ 𝔭) :
    r < 𝔭.height := by
  choose f hf using fun i => T.mem_homs_iff.1 (hη i)
  exact ArtinAllFieldsProofs.GoodComponentLevelChain.lt_height_of_det hp (g := fun j => T.toCl (g j)) (f := f) (by simpa only [hf] using hd) hg

theorem isPlain_of_height (hT : T.Full) {𝔭 : Ideal T.Λ} [𝔭.IsPrime] (hp : (p : T.Λ) ∈ 𝔭) (h : 𝔭.height ≤ 5) : IsPlain T 𝔭 := by
  refine ⟨inferInstance, hp, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨g, η, hη, hd, hg⟩ := ArtinAllFieldsProofs.GoodComponentLevelChain.exists_kills hT
  exact (lt_height_of_kills hp hη hd fun i => hc _ (hg i)).not_ge (by exact_mod_cast h)

theorem IsSystem.lower (h : IsSystem S 𝓝 υ m θ) (hT : Adm S 𝓝 T) (hV : Adm S 𝓝 V) (le : T ≤ V) [𝔓.IsPrime] (hf : fib T A ≤ 𝔓)
    (hs : Spares T V (𝔓.comap (coef T A))) : ∃ e ∉ 𝔓, push A (Lev.lower le) (θ V) = e * θ T := by
  have lower_toCl : ∀ {U W : F.Lev} (a : U ≤ W) (g : F.G), Lev.lower a (W.toCl g) = U.toCl g := fun {U W} a g => by
    have := Cl.map_cl (K := F.G) (L := F.G) le_rfl a g.2
    rwa [cl_coe, cl_coe] at this
  have comp : ∀ {U W : F.Lev} (a : T ≤ U) (b : U ≤ W) (x : Iwasawa A W.LevelClassGroup),
      push A (Lev.lower a) (push A (Lev.lower b) x) = push A (Lev.lower (a.trans b)) x := fun {U W} a b x => by
    rw [push_push]
    congr 2
    refine ContinuousMonoidHom.ext fun c => ?_
    rw [← W.toCl_out c, ContinuousMonoidHom.comp_toFun, lower_toCl, lower_toCl, lower_toCl]
  have self : Lev.lower (le_refl T) = ContinuousMonoidHom.id T.LevelClassGroup := ContinuousMonoidHom.ext fun c => by
    rw [← T.toCl_out c, lower_toCl]
    rfl
  refine (Lev.induction_add T (P := fun W => W ≤ V → ∀ le : T ≤ W, ∃ e ∉ 𝔓, push A (Lev.lower le) (θ W) = e * θ T) le
    (fun _ _ => ⟨1, fun h1 => Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one 𝔓).2 h1), by rw [self, push_id, one_mul]⟩)
    fun U hTU hUV w hw hwU ih _ le' => ?_) le_rfl le
  obtain ⟨e₀, he₀, h₀⟩ := ih hUV hTU
  have adm : ∀ W : F.Lev, T ≤ W → W ≤ V → Adm S 𝓝 W := fun W a b =>
    ⟨⟨hT.1.le.trans a, fun v hv hS => hV.1.deep v (b hv) hS⟩, fun 𝔫 h𝔫 v hv hS => hV.2 𝔫 h𝔫 v (b hv) hS⟩
  have hadd : U.add w ≤ V := fun v hv => hv.elim (fun h' => hUV h') fun ⟨g, hg, e⟩ => e ▸ (V.smul_mem_iff hg).2 hw
  obtain ⟨φ₀, hφ⟩ := Place.exists_isFrob F.K w
  let φ : F.G := ⟨φ₀, hφ.1⟩
  obtain ⟨e, ⟨u, hu⟩, he⟩ := h.euler U (adm U hTU hUV) w hwU (adm _ (hTU.trans (U.le_add w)) hadd) φ hφ
  have hφT : 1 - of A (T.toCl φ) ∉ 𝔓 := fun h1 => by
    refine hs w hw (fun h' => hwU (hTU h')) (ArtinAllFieldsProofs.GoodComponentLevelChain.collides_of_frob (φ := φ) (fun h' => hwU (hTU h')) hφ ?_)
    rw [Ideal.mem_comap, coef, map_sub, map_one, mapCoeff_of]
    simpa only [neg_sub] using neg_mem h1
  have exists_place_above₆ : push A (Lev.lower hTU) (e - (1 - of A (U.toCl φ)) ^ m) ∈ fib T A := by
    refine (show (fib U A).map (push A (Lev.lower hTU)).toRingHom ≤ fib T A from ?_) (Ideal.mem_map_of_mem _ he)
    rw [fib, Ideal.map_sup]
    refine sup_le_sup ?_ ?_
    · rw [Ideal.map_map]
      exact le_of_eq (congrArg (fun f => Ideal.map f (maximalIdeal A)) (push A (Lev.lower hTU)).comp_algebraMap)
    · rw [Ideal.map_le_iff_le_comap, tors, augIdeal_le]
      intro g hg
      simpa [Ideal.mem_comap, tors] using of_sub_one_mem_augIdeal (A := A) (show Lev.lower hTU g ∈ (CommGroup.torsion T.LevelClassGroup : Set T.LevelClassGroup) from
        MonoidHom.isOfFinOrder (Lev.lower hTU).toMonoidHom hg)
  have he' : push A (Lev.lower hTU) e ∉ 𝔓 := fun h1 => by
    have := sub_mem h1 (hf exists_place_above₆)
    rw [map_sub, sub_sub_cancel, map_pow, map_sub, map_one, push_of, lower_toCl] at this
    exact hφT (Ideal.IsPrime.mem_of_pow_mem inferInstance m this)
  refine ⟨push A (Lev.lower hTU) (↑u⁻¹ : Iwasawa A U.LevelClassGroup) * push A (Lev.lower hTU) e * e₀, fun h1 => ?_, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h1 | h1
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h1 | h1
      · exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1 ((Units.isUnit u⁻¹).map _))
      · exact he' h1
    · exact he₀ h1
  · rw [show le' = hTU.trans (U.le_add w) from rfl, ← comp hTU (U.le_add w), mul_assoc, ← h₀, ← map_mul, ← map_mul]
    exact congrArg _ (Units.eq_inv_mul_iff_mul_eq u |>.2 ((mul_comm _ _).trans hu) |>.trans (mul_assoc _ _ _).symm)

theorem dvdAt_of_good (hF : IsFrame S 𝓝 ψ υ) (hθ : IsSystem S 𝓝 υ m θ) (hΘ : IsSystem S 𝓝 υ m' Θ)
    (h : ∀ T, Adm S 𝓝 T → ∀ 𝔓, IsGood T ψ (υ T) 𝔓 → DvdAt T 𝔓 (θ T) (Θ T)) (hT : Adm S 𝓝 T) (hL : T.L2) (h𝔓 : IsComp T (υ T) 𝔓)
    (hsh : ∀ w ∈ S, T.Collides (𝔓.comap (coef T A)) w → w ∈ pPlaces p ∨ w.IsDeep F.G) : DvdAt T 𝔓 (θ T) (Θ T) := ArtinAllFieldsProofs.GoodComponentLevelChain.dvdAt_of_good hF hθ hΘ (fun m θ hθ T V hT hV le 𝔓 hp hf hs => by have := hp; exact hθ.lower hT hV le hf hs) h hT hL h𝔓 hsh
end

variable {W : Type} [CommRing W] [IsCoef p W] {υ θ Θ : ∀ T : F.Lev, Iwasawa W T.LevelClassGroup} {𝔓 : Ideal (Iwasawa W T.LevelClassGroup)}

theorem memAt_link (hF : IsFrame S 𝓝 ψ υ) (hθ : IsSystem S 𝓝 υ 1 θ) (hΘ : IsSystem S 𝓝 υ m Θ) (h : HasLinks S 𝓝 ψ υ θ Θ)
    (hT : Adm S 𝓝 T) [𝔓.IsPrime] (hυ : υ T ∉ 𝔓) (hs : IsSimple T (𝔓.comap (coef T W))) (h' : coef T W T.zeta' ∈ 𝔓) :
    MemAt 𝔓 (tors W T.LevelClassGroup ⊔ Ideal.span {θ T, diff T (θ T) * diffInv T (θ T)}) (Θ T) :=
  ArtinAllFieldsProofs.LargeLevelJetDerivation.memAt_link hF hθ hΘ h (fun _ _ _ _ hm => height_comap_le hm)
    (fun _ _ _ _ hn hT hV le _ hP hf hs => haveI := hP; hn.lower hT hV le hf hs)
    (fun _ hT _ h𝔭 _ hl => Adm.exists_admissible_larger_level hF.finite hF.plain hT h𝔭 hl) hT hυ hs h'

theorem dvdAt_of_invariant (hψ : ψ ∈ T.homs ℤ_[p]) {υ θ Θ Θ' u u' : Iwasawa W T.LevelClassGroup} (h𝔓 : IsGood T ψ υ 𝔓) (hu : u ∉ 𝔓) (hu' : u' ∉ 𝔓)
    (hθ : θ - u * coef T W T.zeta ∈ fib T W) (hΘ : Θ - u' * coef T W T.zeta ^ p ∈ fib T W)
    {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (ν : Γ →ₜ* T.LevelClassGroup) (hν : ∀ g, bar ψ (T.out (ν g)) = 0)
    (i : Θ ∈ (push W ν).range) (i' : Θ' ∈ (push W ν).range) (d : DvdAt T 𝔓 θ Θ) (d' : DvdAt T 𝔓 θ Θ') : DvdAt T 𝔓 Θ Θ' :=
  ArtinAllFieldsProofs.TaylorMomentDivisibility.dvdAt_of_invariant hψ h𝔓 hu hu' hθ hΘ ν hν i i' d d'

end ArtinAllFields.BaseChange₃
