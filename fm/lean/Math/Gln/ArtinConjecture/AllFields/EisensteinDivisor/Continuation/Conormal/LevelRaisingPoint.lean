import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.LevelRaisingAlgebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.LevelRaisingGalois
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Family
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Pencil
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.SpecialPoint
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.LeadingPart
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.Points
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.NodeAlgebra
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}

theorem isTriple_down {Λ Λ' D : Type} [CommRing Λ] [CommRing Λ'] [CommRing D] {𝓔 : Eis Λ S.U₀} {𝓔' : Eis Λ' T.U₀} (Pn : Pencil 𝓔 m)
    (Pn' : Pencil 𝓔' m) (le : S ≤ T) (h : Pn'.A →+* Pn.A) [IsLocalHom h] (hρ : ∀ g, (Pn'.ρ g).map h = Pn.ρ g) {ψ : Λ →+* D} {ψ' : Λ' →+* D}
    (hf : ∀ μ, ψ' (Pn'.f μ) = ψ (Pn.f (mapCoeff _ h (push _ (Fld.Lev.lower le) μ))))
    (reg : ∀ v ∈ T.primes \ S.primes, IsUnit (Pn.f (Pn.M (frob v) - 1).det)) (ι : S.U₀ → T.U₀) (old : ∀ a, T.mapH S le_rfl (ι a) = a)
    (new : ∀ a (v : T.primes), v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} (ι a) = T.loc v.1.place τ) {γ : T.U₀ → D}
    (tr : Pn'.IsTriple ψ' γ) (u : ∃ a, IsUnit (γ (ι a))) : Pn.IsTriple ψ (γ ∘ ι) := by
  let := (ψ.comp Pn.f).toAlgebra
  let := (ψ'.comp Pn'.f).toAlgebra
  let := ((mapCoeff S.LevelClassGroup h).comp (push Pn'.A (Fld.Lev.lower le)).toRingHom).toAlgebra
  have : IsScalarTower (Iwasawa Pn'.A T.LevelClassGroup) (Iwasawa Pn.A S.LevelClassGroup) D := .of_algebraMap_eq hf
  have J : Ring.jacobson (Iwasawa Pn'.A T.LevelClassGroup) ≤ (Ring.jacobson (Iwasawa Pn.A S.LevelClassGroup)).comap (algebraMap _ _) := by
    rw [ringJacobson_eq_maximalIdeal, ringJacobson_eq_maximalIdeal]
    exact fun x hx u => hx ((u.of_map (mapCoeff S.LevelClassGroup h) _).of_map (push Pn'.A (Fld.Lev.lower le)) _)
  obtain ⟨-, b, c, s, s', e, hb, hc, he, hγ⟩ := tr
  have low g : Fld.Lev.lower le (T.toCl g) = S.toCl g := congrArg S.toCl (Subtype.ext (show 1 * g.1 * 1⁻¹ = g.1 by simp))
  have hM : Pn'.M.base D = Pn.M.base D := MonoidHom.ext fun g => Matrix.ext fun i k =>
    (hf (Pn'.M g i k)).trans (congrArg (fun x => ψ (Pn.f x)) (show _ = Pn.M g i k by simp [Pn.M_eq, Pn'.M_eq, ← hρ, low]))
  rw [hM] at hb hc
  have ext {ρ : MatRep F.G (Fin m) D} {b s side} (h : IsArrow (Iwasawa Pn'.A T.LevelClassGroup) T ρ b s side) : IsArrow (Iwasawa Pn.A S.LevelClassGroup) T ρ b s side :=
    ⟨⟨h.mem.1, h.mem.2.extend J, h.mem.3⟩, h.split⟩
  have rep : (Pn.M.base D).IsRep (Iwasawa Pn.A S.LevelClassGroup) S.set := Pn.isRep.base D
  have reg' (v : F.Prime) (hv : v ∈ T.primes \ S.primes) : IsUnit (Pn.M.base D (frob v) - 1) := by
    have : IsUnit (algebraMap _ D (Pn.M (frob v) - 1).det) := (reg v hv).map ψ
    rwa [RingHom.map_det, map_sub, map_one, ← Matrix.isUnit_iff_isUnit_det] at this
  have hb' := arrow_down (Pn'.deep.deepLE le) rep.unr (fun v hv => ⟨_, frob_mem v, reg' v hv⟩) (ext hb)
  have hc' := arrow_down (Pn'.deep.deepLE le) rep.dual.unr (fun v hv => ⟨_, inv_mem (frob_mem v), by
    have := (Matrix.isUnit_transpose _).2 (reg' v hv)
    rwa [Matrix.transpose_sub, Matrix.transpose_one, ← inv_inv (frob v)] at this⟩) (ext hc)
  obtain ⟨e', he'⟩ := IsArrow.exists_corner rep hb' hc' Pn.f1 Pn.l1
  refine ⟨u, b, c, s, s', e', hb', hc', he', fun a => (hγ _).trans ?_⟩
  rw [triple_down rep.p_mem le (ext hb) (ext hc) hb' hc' ⟨he.1, he.2.extend J, he.3⟩ he' (ι a).2.1 (new a), old]

variable {σ : Spot Th S j}

theorem isUnit_det (fam : σ.Family b) {g : F.G} (sep : Function.Injective fun i => σ.χ i g) : IsUnit (fam.f (fam.M g - 1).det) := by
  have ht i : residue σ.Λ (fam.f (algebraMap _ _ (fam.P.t i))) = 0 := (residue_eq_zero_iff _).2 (fam.above.t_mem i)
  have le : j.1 + 1 ≤ n + 2 := by omega
  have ne (i : Fin (j + 1)) : IsUnit (σ.π (σ.δ.chr (S.glob (i.castLE le) (S.toCl g)) - σ.δ.chr (S.glob j.succ (S.toCl g)))) := by
    refine .map _ ?_
    rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
    exact sep.ne (Fin.ne_of_lt i.2)
  have diag (i : Fin (j + 1)) : residue σ.Λ (fam.f (algebraMap _ _ ((fam.P.x g).y i i))) = residue σ.Λ (σ.π (σ.δ.chr (S.glob (i.castLE le) (S.toCl g)))) := by
    have := (residue_eq_zero_iff _).2 (fam.above.diag g i)
    rwa [map_sub, sub_eq_zero, Pt.coe_chr_map, Pt.chr_pull, show head S _ _ (S.glob i (S.toCl g)) = _ from Sh.head_emb le i _] at this
  have tw : fam.f (of _ (S.toCl g)) * σ.π (σ.δ.chr (S.glob j.succ (S.toCl g))) = 1 := by
    have := RingHom.congr_fun fam.twist (of O (S.toCl g))
    rw [RingHom.comp_apply, mapCoeff_of] at this
    rw [this, ← Pt.coe_chr, Pt.coe_chr_map, Pt.chr_pull, ← map_mul, ← Units.val_mul, ← map_mul,
      show (S.glob j.succ)⁻¹ (S.toCl g) * S.glob j.succ (S.toCl g) = 1 from inv_mul_cancel _, map_one, Units.val_one, map_one]
  replace tw := congrArg (residue σ.Λ) tw
  rw [map_mul, map_one] at tw
  have hM i k : fam.M g i k = of _ (S.toCl g) * algebraMap _ _ (wt fam.P.t i k * (fam.P.x g).y i k) := by rw [fam.M_eq, fam.ρ_eq]; rfl
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.map_det, Matrix.det_of_upperTriangular, Finset.prod_ne_zero_iff]
  · intro i _ z
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, hM, wt_self, one_mul, Matrix.one_apply_eq, map_sub, map_mul, map_one, diag] at z
    refine (residue_ne_zero_iff_isUnit _).2 (ne i) ?_
    rw [map_sub, map_sub, sub_eq_zero]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one tw) ((sub_eq_zero.1 z).trans tw.symm)
  · intro i k (lt : k < i)
    have : residue σ.Λ (fam.f (algebraMap _ _ (wt fam.P.t i k))) = 0 := by
      simp only [wt, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩) (by rw [if_pos ⟨le_rfl, lt⟩, ht])
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, hM, Matrix.one_apply_ne lt.ne', sub_zero, map_mul, this, zero_mul, mul_zero]

theorem le_height {𝔶 : Ideal σ.Λ} [𝔶.IsPrime] (sm : CoordAt 𝔶 ![(p : σ.Λ)]) {v : S.primes} (wild : Wild v.1) {i} (lt : i < j.succ)
    (h : σ.coll v i ≤ 𝔶.comap σ.π) : (v.1.place.locDeg F.G + 2 : ℕ) ≤ 𝔶.height := by
  obtain ⟨B⟩ := nonempty_locBasis σ.f1 wild
  have hp : (p : σ.Λ) ∈ 𝔶 := ConeAux.coordAt_le sm (ConeAux.mem_ideal _ 0)
  have ind : ConeAux.Ind σ.eis.der 𝔶 fun l => σ.π (σ.u i (S.loc v.1.place (B.g l).1) - σ.u j.succ (S.loc v.1.place (B.g l).1)) := by
    refine ⟨fun l => ContinuationLifting.coll_le.1 h _ (B.g l).2, fun c hc k => ?_⟩
    obtain ⟨a, ha⟩ := exists_dual σ.large.toFull wild B k
    have E i l := Ideal.Quotient.eq_zero_iff_mem.2 (𝔶.mem_of_dvd (σ.der_eq a i _ _ (S.artin_loc (S.mem_primes.1 v.2) (B.g l).1 (B.g l).2)) hp)
    simp only [map_add, add_eq_zero_iff_eq_neg, ha] at E
    have := hc a
    simp only [Spot.u, sub_sub_sub_cancel_right, map_sub, E, if_neg lt.not_ge, le_refl, if_true, map_zero, neg_zero, zero_sub, neg_neg] at this
    rw [Fintype.sum_eq_single k fun l ne => by simp [ne.symm], if_pos rfl, ZMod.val_one, Nat.cast_one, one_mul] at this
    exact (((Units.isUnit _).map σ.π).map (Ideal.Quotient.mk 𝔶)).mul_left_eq_zero.1 this
  simpa only [Fintype.card_fin] using ConeAux.coordAt_card (ind.coordAt sm)

variable (H : Imports F Th n) {σ' : Spot Th T j} {e : σ.Seed} {e' : σ'.Seed}
include H

variable (e) in
theorem generic : e.𝔢 ≤ (maximalIdeal e.D).comap e.ψ ∧ σ.eis.Good e.𝔢 := by
  have pr : (Ideal.span {(p : e.D)}).IsPrime := by simpa [ideal] using ConeAux.coord_prime (e.smooth H.one)
  have le : e.𝔢 ≤ (maximalIdeal e.D).comap e.ψ := Ideal.comap_mono (le_maximalIdeal pr.ne_top)
  obtain ⟨g, hg, -⟩ := e.flat H.one
  obtain ⟨a, b, h⟩ := (e.good H.one).indep
  refine ⟨le, pr.comap _, ?_, a, b, fun m => h (le m)⟩
  rw [Eis.J, Ideal.span_insert]
  refine sup_le (by simp [Spot.Seed.𝔢, σ.p_eq]) fun x hx => Ideal.mem_comap.2 ?_
  rw [← hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  exact zero_mem _

theorem map_subsequentParameterIdeal_le (U : e.Up e') : (σ'.subsequentParameterIdeal.map e'.φ).map U.onX ≤ σ.subsequentParameterIdeal.map e.φ := by
  have := U.isLocalHom
  have := isSheet_noetherian H.one σ'.large e'.sheet
  have near : T.Near ((σ'.δ.map e'.φ).map U.onX) := by
    refine ⟨?_, by rw [Pt.centre_map]; exact e'.sheet.on.near.seed⟩
    let := U.onX.toAlgebra
    have : Module.Finite e'.X e.X := RingHom.Finite.of_surjective _ (U.onto H).1
    have := e'.sheet.on.near.complete
    have := (IsAdicComplete.map_algebraMap_iff (S := e.X) _ _).2 (isAdicComplete_of_finite (M := e.X) ((T.eis O _).map (σ'.δ.map e'.φ)))
    rwa [Ideal.map_map] at this
  have dn : Sheet.LevelChange₄.dn S ((σ'.δ.map e'.φ).map U.onX) = σ.δ.map e.φ := by
    rw [Sheet.LevelChange₄.dn, Pt.map_pull, Pt.map_pull, ← U.δ_eq]
    exact RingHom.ext fun _ => U.onX_toB _
  choose a _ ha using fun l : Fin (n + 1) => e.sheet.on.near.seed.exists_isT σ.large l.succ
  choose c hc eq using fun l => Sheet.LevelChange₄.exists_isT_up (BaseChange₃.hypU_of_full σ.large.toFull) (BaseChange₃.hypU_of_full σ'.large.toFull) U.le near U.unrX
    (dn.symm ▸ e.sheet.on.near) (j := Fin.succ l) (a := a l) (dn.symm ▸ ha l)
  rw [Spot.subsequentParameterIdeal, Ideal.map_map _ e'.φ, Ideal.map_map, Ideal.map_le_iff_le_comap]
  refine iSup₂_le fun i hi => Ideal.map_le_iff_le_comap.1 ((H.one.globalCharacterIdeal_le_sup_span σ'.large near hc i).trans ?_)
  rw [(H.one.on_map σ'.large e'.sheet.on near).eq_bot, bot_sup_eq, Ideal.span_le]
  rintro _ ⟨l, hl, rfl⟩
  have : of O (S.emb l.succ (a l)) - 1 ∈ ⨆ i > j.succ, S.GlobalCharacterIdeal O i :=
    le_biSup (S.GlobalCharacterIdeal O) (s := Set.Ioi j.succ) (hi.trans_le hl) (Ideal.subset_span ⟨_, ⟨_, (ha l).1, rfl⟩, rfl⟩)
  have := Ideal.mem_map_of_mem e.φ (Ideal.mem_map_of_mem σ.δ this)
  simp only [map_sub, map_one] at this
  simp only [← Sheet.LevelChange₄.delta_apply₂, eq, dn]
  exact this

theorem ratio_unique {a₀ γ γ'} (h : e.IsRatio a₀ γ) (h' : e.IsRatio a₀ γ') (a) : e.ρ (γ' a) = e.ρ (γ a) := by
  have ι := (Finite.equivFin (Set.Ioi j)).symm
  choose c hc using fun i => ContinuationLifting.exists_isT σ (ne_of_gt (ι i).2)
  obtain ⟨G, -, hρ, ht, -, -, -, -, hw, -⟩ := e.exists_germ H.one (H.moves.good e) (e.site H.one (.inr (generic H e).2) le_rfl) h.1 h.2 ι c hc
  have := isSheet_noetherian H.one σ.large e.sheet
  have pr : (σ.subsequentParameterIdeal.map e.φ).IsPrime := hw ▸ Box.frame_prime_comp G.frame (Fin.succ ∘ Fin.succ)
  have nm := Box.frame_notMem G.frame (V := Set.range (Fin.succ ∘ Fin.succ)) (i := Fin.succ 0) fun ⟨_, h⟩ => Fin.succ_ne_zero _ (Fin.succ_inj.1 h)
  rw [← Set.range_comp] at nm
  rw [← RingHom.sub_mem_ker_iff, e.ker]
  refine Ideal.map_mono le_sup_right ((pr.mem_or_mem (x := G.t) ?_).resolve_left (hw ▸ nm))
  convert sub_mem (h.2 a) (h'.2 a) using 1
  rw [ht]; ring

end ArtinAllFields.EisensteinContinuation₃.NodeAlgebra
