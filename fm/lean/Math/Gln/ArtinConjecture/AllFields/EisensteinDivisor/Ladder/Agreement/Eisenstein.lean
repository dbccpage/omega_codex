import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Representations
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Selmer
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
namespace ArtinAllFields.EisensteinLadder.EisensteinDivisorAgreement
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R : Type} [CommRing O] [IsCoef p O] [CommRing R] [IsLocalRing R] [CommRing A] [CA.IsCNL A]
  {n : ℕ} {S : F.Lev} {Th : Theory E O}

open Polynomial in
theorem charpoly_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : R) (M : Matrix ι ι R) :
    (c • M).charpoly = (M.charpolyRev.comp (.C c * .X)).reflect (Fintype.card ι) := by
  have : M.charpolyRev.comp (.C c * .X) = (c • M).charpolyRev := by
    rw [Matrix.charpolyRev, Matrix.charpolyRev, ← coe_compRingHom_apply, RingHom.map_det, _root_.map_sub, _root_.map_one]
    refine congrArg (fun N : Matrix ι ι R[X] => (1 - N).det) (Matrix.ext fun i k => ?_)
    change (Polynomial.X * Polynomial.C (M i k)).comp (Polynomial.C c * Polynomial.X) = Polynomial.X * Polynomial.C (c * M i k)
    rw [mul_comp, X_comp, C_comp, C_mul]; ring
  rw [this, ← Matrix.reverse_charpoly, reverse, Matrix.charpoly_natDegree_eq_dim, reflect_reflect]

theorem charpoly_mul [Algebra A R] {ρ : MatRep F.G (Fin (n + 2)) R} {σ : MatRep F.G (Fin (n + 1)) R} {τ : MatRep F.G Unit R}
    (hρ : ρ.IsRep A S.set) (hσ : σ.IsRep A S.set) (hτ : τ.IsRep A S.set)
    (H : ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → (ρ φ).charpolyRev = (σ φ).charpolyRev * (τ φ).charpolyRev) (c : R) (g) :
    (c • ρ g).charpoly = (c • σ g).charpoly * (c • τ g).charpoly := by
  have e : Fin (n + 1) ⊕ Unit ≃ Fin (n + 2) := Fintype.equivOfCardEq (by simp)
  let b : MatRep F.G (Fin (n + 1) ⊕ Unit) R := ⟨⟨fun g => .fromBlocks (σ g) 0 0 (τ g), by simp⟩, by simp [Matrix.fromBlocks_multiply]⟩
  let s : MatRep F.G (Fin (n + 2)) R := ⟨⟨fun g => (b g).reindex e e, by simp⟩, by simp⟩
  have cont : b.Cont A := by
    rintro (i | i) (k | k)
    exacts [hσ.cont i k, IsCont.const (0 : R), IsCont.const (0 : R), hτ.cont i k]
  have key (c : R) g : (c • s g).charpoly = (c • σ g).charpoly * (c • τ g).charpoly :=
    (Matrix.charpoly_reindex e (c • b g)).trans (by simp [b, Matrix.fromBlocks_smul])
  rw [← key, charpoly_smul, charpoly_smul, DeterminantLimits.charpolyRev_eq hρ (ρ' := s) ⟨hρ.p_mem, fun i k => cont _ _, fun g m => by simp [s, b, hσ.unr g m, hτ.unr g m]⟩]
  intro w hw φ f
  have k := key 1 φ
  simp only [one_smul] at k
  rw [H w hw φ f, ← (s φ).reverse_charpoly, k, Polynomial.reverse_mul, Matrix.reverse_charpoly, Matrix.reverse_charpoly]
  rw [(σ φ).charpoly_monic, (τ φ).charpoly_monic]; simp

theorem exists_char {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (y : Pt O Γ R) (c : S.LevelClassGroup →ₜ* Γ) : letI := y.toAlgebra
    ∃ τ : MatRep F.G Unit R, τ.IsRep (Iwasawa O Γ) S.set ∧ (∀ g i k, τ g i k = y.chr (c (S.toCl g))) ∧
      τ.selmerDetIdeal (Iwasawa O Γ) S.set (S.set \ E.P) = Ideal.span {(y.pull c).zp S.zeta} := by
  let _ := y.toAlgebra
  have hZ := IsBalanced.xi F.le S.isLevel
  have h := FlagFilling.ScalarSelmerTopology.isRep_universalCharacterRep (S := S)
  have : IsLocalHom (padicIntHom p O) := ⟨fun a => not_imp_not.1 fun m => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le m)
    rw [map_mul, map_natCast]; exact Ideal.mul_mem_right _ _ (PComplete.mem_maximalIdeal p O)⟩
  let φ : S.Λ →+* Iwasawa O Γ := (push O c).toRingHom.comp (mapCoeff _ (padicIntHom p O))
  have : IsLocalHom φ := ⟨fun a u => isUnit_of_map_unit (mapCoeff S.LevelClassGroup (padicIntHom p O)) a ((isLocalHom_push (A := O) c).1 _ u)⟩
  refine ⟨(FlagFilling.ScalarSelmerTopology.universalCharacterRep S).map (y.pull c).zp, (h.localHom φ).base R, fun g i k => ?_, ?_⟩
  · rw [MatRep.map_apply, Matrix.map_apply, MatRep.ofChar_apply, ← Pt.chr_pull, ← Pt.character_padicIntPoint (y.pull c)]; rfl
  · rw [h.selmerDetIdeal_map hZ φ (y.pull c).zp fun _ => rfl, ← h.span_selDet hZ, Ideal.map_span, Set.image_singleton]; rfl

theorem chain_of_le {𝔰 𝔱 : Ideal (S.𝔸 O (n + 1))} (h : IsChainPt 𝔰) (s : S.IsSeedPt 𝔱) (le : 𝔱 ≤ 𝔰) : S.IsChain (S.ratios 𝔱) := fun i j e => by
  obtain ⟨k, lt, l, -⟩ := s.seed j (by omega)
  obtain ⟨_, -, -, u⟩ := h.seed.seed j (by omega)
  rw [u i (by omega) (h.chain i j e), ← u k lt (Ideal.comap_mono le l.zeta_mem)]; exact l.zeta_mem

theorem span_eq [IsArtinianRing R] (L : Th.AtLevel S (n + 1)) (hC : Th.Carries S (n + 1)) (ih : Th.IsGalois S n) {𝔰 : Ideal (S.𝔸 O (n + 2))} {Ξ : S.BoundedMeasures 𝔰}
    {θ : S.BoundedMeasures (𝔰.comap (push O (S.trunc _)))} (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (y : Pt O (S.Tor (n + 2) × S.LevelClassGroup) R) (on : Th.IsPointOfSheet y.fst)
    (le : y.fst.centre ≤ 𝔰) (iu : S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker y.fst) (ht : tors O _ ≤ RingHom.ker y.snd) :
    Ideal.span {Ξ.val S y} = Ideal.span {θ.val S (y.pull ((S.trunc _).prodMap (.id _))) * (y.pull (mulTw le_rfl (Fin.last _))).zp S.zeta} := by
  let _ := y.toAlgebra
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 2) × S.LevelClassGroup)) := {}
  have hp : (p : Iwasawa O (S.Tor (n + 2) × S.LevelClassGroup)) ∈ maximalIdeal _ := Lo.p_mem_max
  have s := hΞ.seed
  have s' : IsChainPt (𝔰.comap (push O (S.trunc _))) := ⟨s.f1, s.deep, s.large, s.seed.trunc, fun i j e => by rw [ratios_trunc]; exact s.chain _ _ e⟩
  obtain ⟨on', hecke⟩ := L.eis _ on iu
  have le' : (y.fst.pull (S.trunc _)).centre ≤ 𝔰.comap (push O (S.trunc _)) := by rw [Pt.centre_pull]; exact Ideal.comap_mono le
  have e₁ : (y.pull ((S.trunc _).prodMap (.id _))).fst = y.fst.pull (S.trunc _) := by simp only [Pt.fst, Pt.pull_pull]; rfl
  have e₂ : (y.pull ((S.trunc _).prodMap (.id _))).snd = y.snd := by
    rw [Pt.snd, Pt.pull_pull]; exact congrArg y.pull (ContinuousMonoidHom.ext fun a => Prod.ext (map_one (S.trunc _)) rfl)
  obtain ⟨Q, a, m, f⟩ := DeterminantLimits.exists_flagged_representation hC s y _ _ rfl on le
  obtain ⟨Q', a', m', f'⟩ := DeterminantLimits.exists_flagged_representation ih.carries s' y _ _ (Pt.pull_pull ..) on' le'
  have r := DeterminantLimits.isRep_flaggedMatrixRep hp f
  have r' := DeterminantLimits.isRep_flaggedMatrixRep hp f'
  have refl : S.DeepLE S := ⟨le_rfl, fun _ a b => (b a).elim⟩
  have xi := ih.katz S refl (fun _ a b => (b a).elim) hθ (Iwasawa O (S.Tor (n + 2) × S.LevelClassGroup)) (y.pull ((S.trunc _).prodMap (.id _))) Q'
  rw [e₁, e₂] at xi
  have co := DeterminantLimits.contOver_pull y (.id _)
  rw [Pt.pull_id] at co
  obtain ⟨τ, t, v, z⟩ := exists_char y (mulTw (le_refl S) (Fin.last _))
  obtain ⟨τ₀, t₀, v₀, -⟩ := exists_char y ((ContinuousMonoidHom.inl _ _).comp (S.glob (Fin.last _)))
  rw [← Ideal.span_singleton_mul_span_singleton, ← z,
    xi on' le' (chain_of_le s' on'.near.seed le') (DeterminantLimits.contOver_pull y _) ht f' a' ((DeterminantLimits.flaggedMatrixRep f').twist (y.snd.chr.comp S.toCl.toMonoidHom)) fun _ => rfl,
    hΞ.spec S refl _ y Q on le co f a ((DeterminantLimits.flaggedMatrixRep f).twist (y.snd.chr.comp S.toCl.toMonoidHom)) fun _ => rfl]
  refine ArtinSoluble.Selmer.selIdeal_mul F.odd (IsBalanced.xi F.le S.isLevel) (DeterminantLimits.isRep_twist r le_rfl _ (DeterminantLimits.isCont_chr y _))
    (DeterminantLimits.isRep_twist r' le_rfl _ (DeterminantLimits.isCont_chr y _)) t fun g => ?_
  rw [show τ g = (y.snd.chr (S.toCl g)).1 • τ₀ g from Matrix.ext fun i k => by
    rw [Matrix.smul_apply, v, v₀, smul_eq_mul, Pt.chr_pull, ← Units.val_mul, ← y.chr.map_mul]
    have e : Cl.map (le_refl F.G) (subset_refl S.set) (ArtinSoluble.toCl _ S.set g) = ArtinSoluble.toCl _ S.set g := by rw [← cl_coe]; exact Cl.map_cl _ _ g.2
    exact congrArg (fun a => (y.chr a).1) (Prod.ext ((congrArg (S.glob (Fin.last (n + 1))) e).trans (one_mul _).symm) (mul_one _).symm)]
  refine charpoly_mul r r' t₀ (fun w hw φ h => ?_) _ g
  rw [DeterminantLimits.flaggedMatrixRep_apply, DeterminantLimits.flaggedMatrixRep_apply, ← m w hw φ h, ← m' w hw φ h, hecke w hw φ h, Matrix.charpolyRev, Matrix.det_unique, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, v₀, smul_eq_mul, Polynomial.X_mul, Pt.chr_pull]
  rfl

theorem assoc {a b : R} (h : Ideal.span {a} = Ideal.span {b}) : Associated a b := by
  obtain ⟨c, rfl⟩ := Ideal.span_singleton_le_span_singleton.1 h.ge
  obtain ⟨d, e⟩ := Ideal.span_singleton_le_span_singleton.1 h.le
  rcases isUnit_or_isUnit_one_sub_self (c * d) with u | u
  · exact associated_mul_unit_right _ _ (isUnit_of_mul_isUnit_left u)
  · rw [show a = 0 from u.mul_left_eq_zero.1 (by linear_combination e), zero_mul]

theorem main (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hA : PartA Th (n + 1)) (ih : Th.IsGalois S n) {x : Pt O (S.Tor (n + 2)) R} {θ Ξ : S.BoundedMeasures x.centre}
    (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (hx : Th.IsPointOfSheet x) {d} (hd : (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ .span {d}) : AgreeMod S θ Ξ x d := by
  intro R' _ _ _ g y z e ov ht
  have s := hΞ.seed
  have L : Th.AtLevel S (n + 1) := P.atLevel s.large n
  have le : y.fst.centre ≤ x.centre := fun a m => not_not.1 fun k => m (ov.2 a k)
  have on : Th.IsPointOfSheet y.fst := by
    rw [e] at ov le ⊢
    have eis : S.eis O _ ≤ (x.map g).centre := have := ov.1
      Ideal.map_le_iff_le_comap.1 ((IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le)
    have : Th.sheet x ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map x ≤ (maximalIdeal R').comap g :=
      sup_le (hx.eq_bot.le.trans bot_le) (Ideal.map_le_iff_le_comap.2 ((iSup_le IU_le_eis_ideal).trans eis))
    rw [P.sheet_sup_sums s.large hx.near, Ideal.map_le_iff_le_comap] at this
    exact P.on_map s.large hx ⟨ov.1, (s.seed.iff_of_le le).2 (sup_le eis (le_sup_right.trans this))⟩
  have iu : S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker y.fst := fun a m => by
    rw [e]; exact hd.trans ((Ideal.span_singleton_le_iff_mem (RingHom.ker g)).2 z) (Ideal.mem_map_of_mem x m)
  obtain ⟨k, nil⟩ := DeterminantLimits.exists_nil on.near.seed
  obtain ⟨θ₁, θ', h₁, h', as⟩ := L.katz_eis _ s.seed k
  exact (P₂.katzUnique s.large s.large le_rfl le_rfl s.deep (fun _ a b => (b a).elim) h₁ hθ y on le
    (fun w hw g _ i => by rw [S.loc_of_not_mem hw, map_one, map_one]) ht y (by rw [toTor_self]; exact y.pull_id.symm) on le).trans
    ((as y on le (sup_le iu nil)).trans (assoc (span_eq L (PartA.carries P hA s.f1 s.deep s.large) ih h' hΞ y on le iu ht).symm))

end ArtinAllFields.EisensteinLadder.EisensteinDivisorAgreement
