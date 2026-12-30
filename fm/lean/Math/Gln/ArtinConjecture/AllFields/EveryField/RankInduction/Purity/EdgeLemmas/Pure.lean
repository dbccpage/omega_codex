import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Geometry
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.PurePoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Words.Letter
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.LocalCharacters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

namespace EdgePurity
open EisensteinLadder.FlagFilling (ch)
variable (σ : Site 𝒪 𝔰 ν) [IsLocalRing R] [IsArtinianRing R] (q : σ.B →+* R)

theorem dvd_disc {ι Q : Type} [Fintype ι] [CommRing Q] (x : ι → Fin (n + 1) → Q) (v) {i c} (ne : i ≠ c) : x v i - x v c ∣ Sh.disc x :=
  (Finset.dvd_prod_of_mem (fun a : _ × _ => x v a.1 - x v a.2) (s := Finset.univ.offDiag) (a := (i, c)) (by simpa)).trans
    (Finset.dvd_prod_of_mem (fun v => ∏ a ∈ Finset.univ.offDiag, (x v a.1 - x v a.2)) (Finset.mem_univ v))

def toR : ν.Λ →+* R := (q.comp σ.f).comp (Fr.const _)

theorem character_map_eq_image_delta (i a) : ch (σ.x.map q) i a = toR σ q (ν.y.δ i a).1 := congrArg (q.comp σ.f) (EdgeWords.δ_of σ i a)

theorem apart (v : Sh.Tame S) (i c) (ne : i ≠ c) : IsUnit (ch (σ.x.map q) i v.φ - ch (σ.x.map q) c v.φ) := by
  have : IsUnit (q (σ.f (Sh.lim ν.Λ (algebraMap ν.Λ _ (ν.y.δ i v.φ).1 - algebraMap ν.Λ _ (ν.y.δ c v.φ).1)))) :=
    (isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (dvd_disc (fun (v : Sh.Tame S) i => (ν.y.st.δ i v.φ).1) v ne))) σ.disc).map q
  rw [map_sub, map_sub, map_sub, NumberedRoots.lim_const, NumberedRoots.lim_const] at this
  rwa [character_map_eq_image_delta, character_map_eq_image_delta]

theorem delta_tameGenerator_eq_one_add_sum (v : Sh.Tame S) (i) : toR σ q (ν.y.δ i v.τ).1 = 1 + ∑ l, toR σ q (ν.y.η v l) * (toR σ q (ν.y.δ i v.φ).1 - 1) ^ l.1 := by
  rw [ν.nb.τ, map_add, NumberedRoots.map_poly, map_sub, RingHom.map_one]

theorem γ_η (v : Sh.Tame S) (i) : σ.γ (σ.f (Fr.const _ (ν.y.η v i))) = σ.u ((uS _ _ n).η ⟨v.1.1, v.2⟩ i) := by
  rw [ν.η_eq, ← ν.oo_const_eq_const_algebraMap, σ.gamma_ultrapowerMap]
  exact congrArg σ.u ((congrArg _ ((𝔱.fr n S).η v i)).trans (congrArg (·.η ⟨v.1.1, v.2⟩ i) (map_data (O := OO W) (F := D.K) (n := n))))

variable (s : Clear b 𝔶 S 𝔰) (su : Function.Surjective q) (sh : 𝒪.Th.sheet σ.x ≤ RingHom.ker q)
include s su sh
set_option maxHeartbeats 800000

theorem exists_pt (ρ : σ.G →+* ResidueField R) [IsLocalHom ρ] (eρ : ∀ a, ρ (σ.γ a) = residue R (q a)) (c : OO W →+* OO ν.Λ) (ec : ∀ a, σ.z (c a) = σ.j (algebraMap _ _ a)) :
    ∃ f : 𝒰 (OO W) D.K n →+* R, Cond.all (OO W) n {} S ≤ RingHom.ker f ∧ (residue R).comp f = ρ.comp σ.u ∧ (∀ a, f (algebraMap _ _ a) = q (σ.f (c a))) ∧
      letI P := (uS (OO W) D.K n).map f
      (∀ v g i, P.δ v g i = ch (σ.x.map q) i (S.loc v.1.place g.1)) ∧ ∀ (v : TamePrime D.K) (m : v.1 ∈ S.primes), (P.η v = fun i => toR σ q (ν.y.η ⟨⟨_, m⟩, v.2⟩ i)) ∧
        (toMat P.t (P.x (frob v.1)).y).charpoly = ∏ i, (.X - .C (ch (σ.x.map q) i (S.loc v.1.place (frob v.1)))) := by
  have := su.isLocalHom
  have := ν.regular.2
  have cp : EisensteinLadder.IsChainPt (σ.x.map q).centre := by rw [σ.x.centre_map q]; exact σ.chain
  have nr := σ.near.map_finite (.of_surjective q su)
  obtain ⟨ζ, eζ⟩ : ∃ ζ, ρ.comp (algebraMap σ.Z σ.G) = ζ := ⟨_, rfl⟩
  have eu : ρ.comp σ.u = ζ.comp σ.j := by rw [← eζ, ← σ.u_eq]; rfl
  have ez (a) : residue R (q (σ.f a)) = ζ (σ.z a) := by rw [← eρ, ← eζ, σ.γ_eq]; rfl
  have kj : Cond.all (OO W) n {} S ≤ RingHom.ker σ.j := by rw [← RingHom.ker_comp_of_injective _ σ.inj, σ.u_eq]; exact σ.ker
  obtain ⟨A, _, _, _, i, a, li, la, ri, ai, ra, cov⟩ := exists_cover (EisensteinLadder.FlagFilling.p_mem cp) c σ.z σ.j (le_sup_left.trans kj) ec (q.comp σ.f) ζ ez
  obtain ⟨P₁, -, γ, _, _, h⟩ := EisensteinLadder.FlagFilling.exists_def_of_on (A := A) (𝒪.partIII cp.f1 cp.deep cp.large n).carries cp
    ⟨σ.δ.map i, ⟨fun _ u => σ.loc_δ.1 _ (li.1 _ u)⟩, fun μ u => u.ne_zero (sub_eq_zero.2 (ri _).symm)⟩
    ⟨nr, ((𝒪.real.partI.atLevel cp.large _).sheet_map _ _ σ.near nr).trans ((Ideal.map_eq_bot_iff_le_ker _).2 sh)⟩
  obtain ⟨P, et, ex, rep, dat, ab⟩ := σ.rep
  replace ab : (P.map ζ).Above ((σ.x.map q).map (residue R)) := by
    have := ArtinAllFields.EisensteinContinuation₃.CrossingDeformations.above_local ab ρ
    rw [show (σ.x.map σ.γ).map ρ = (σ.x.map q).map (residue R) from RingHom.ext fun _ => eρ _] at this
    rwa [← eζ]
  let := ζ.toAlgebra
  obtain ⟨γ', _, _, h'⟩ := EisensteinLadder.FlagFilling.exists_def (A := σ.Z) (x := (σ.x.map q).map (residue R)) (by rwa [(σ.x.map q).centre_map])
    ⟨σ.δ.map σ.z, ⟨fun _ u => σ.loc_δ.1 _ (σ.loc_z.1 _ u)⟩, fun μ u => u.ne_zero (sub_eq_zero.2 (ez _))⟩
    (IsFlagged.map (A' := σ.Z) (f := ζ) (.id _) le_rfl (fun _ => rfl) rep.repIsFlagged) ab
  have eδ (v g i) : ζ.comp σ.j ((uS _ _ n).δ v g i) = ch ((σ.x.map q).map (residue R)) i (S.loc v.1.place g.1) :=
    ((congrArg ζ (dat.δ v g i)).trans (P.δ_map ζ ..).symm).trans (ab.wild _ v.2 _ g.2 i)
  have ap : Apart ((σ.x.map q).map (residue R)) := fun v i l ne => by
    by_cases w : Wild v.1
    · obtain ⟨g, m⟩ := s.avoids 0 ⟨_, w⟩ ne
      refine ⟨g, g.2, ?_⟩
      rw [← eδ ⟨_, w⟩, ← eδ ⟨_, w⟩, ← eu, ← sub_ne_zero, ← map_sub]
      exact ((σ.unit _ (by simpa [epow] using m)).map ρ).ne_zero
    · exact ⟨_, frob_mem _, sub_ne_zero.1 ((apart σ q ⟨v, w⟩ i l ne).map (residue R)).ne_zero⟩
  obtain ⟨D₂, h₂, e₂⟩ := exists_lift h h' ap (cont_of a ra)
  obtain ⟨Q, ok, eQ, H⟩ := exists_sol h₂ ap (isFlaggedSolution_map (ζ.comp σ.j) fun _ m => (congrArg ζ (kj m)).trans ζ.map_zero) ((congrArg (ζ ∘ ·) et).symm.trans (t_zero h')) (unit_j _)
    (fun g => (e₂ g).trans (congrArg (El.map ζ) (congrFun ex g))) eδ (fun v m i => toR σ q (ν.y.η ⟨⟨_, m⟩, v.2⟩ i))
    (fun v m i => (eρ _).symm.trans ((congrArg ρ (γ_η σ ⟨⟨_, m⟩, v.2⟩ i)).trans (RingHom.congr_fun eu _))) (fun v m => apart σ q ⟨⟨_, m⟩, v.2⟩)
    fun v m i => by rw [character_map_eq_image_delta, character_map_eq_image_delta]; exact delta_tameGenerator_eq_one_add_sum σ q ⟨⟨_, m⟩, v.2⟩ i
  obtain ⟨f, fc, rfl, rf, so⟩ := ok.exists_point (i.comp c) a σ.j ζ (fun _ => (ai _).trans (ec _)) ra cov eQ
  exact ⟨f, sup_le so ok.ideal_le, rf.trans eu.symm, fun _ => (fc _).trans (ri _), H⟩

theorem exists_retr (w : q (σ.f (wOf ν)) = 0) : ∃ φ : σ.G →+* R, φ.comp σ.γ = q := by
  have := su.isLocalHom
  have : FFinite p (OO W) := NumberedRoots.isFFinite _
  have hp : (p : R) ∈ maximalIdeal R := map_natCast q p ▸ map_nonunit q _ (EisensteinLadder.FlagFilling.p_mem σ.chain)
  obtain ⟨ρ, _, eρ⟩ := exists_res σ.γ σ.stalkB.surj q
  obtain ⟨c, -, -, cC, cw, cX, et⟩ := ν.coords
  have ec (a) : σ.z (c (.C a)) = σ.j (algebraMap _ _ a) := by
    obtain ⟨a, rfl⟩ := Sh.Tot.ultralimit_surjective a
    rw [cC, σ.z_eq]
    exact congrArg σ.j ((congrArg _ ((𝔱.fr n S).scalar a)).trans (AlgHom.commutes ..))
  obtain ⟨f, k, rf, fc, wild, tame⟩ := exists_pt σ q s su sh ρ eρ (c.comp MvPowerSeries.C) ec
  obtain ⟨φ, ⟨e, rfl⟩, -⟩ := et_lift hp σ.stalkG.etale (Ideal.Quotient.lift _ f k) ρ (Ideal.Quotient.ringHom_ext rf.symm)
  obtain rfl : φ.comp σ.u = f := RingHom.ext fun a => RingHom.congr_fun e (Ideal.Quotient.mk _ a)
  have ju (a) : algebraMap σ.Z σ.G (σ.j a) = σ.u a := RingHom.congr_fun σ.u_eq a
  obtain ⟨ψ, nb, eψ⟩ := σ.numbers
  replace eψ (i a) : toR σ (φ.comp σ.γ) (ν.y.δ i a).1 = φ.comp (algebraMap σ.Z σ.G) (ψ i a) := congrArg φ ((σ.γ_eq _).trans (congrArg _ (eψ i a)))
  have root (v : Sh.Tame S) (i) : toR σ (φ.comp σ.γ) (ν.y.δ i v.φ).1 = toR σ q (ν.y.δ i v.φ).1 := by
    rw [← character_map_eq_image_delta σ q]
    refine root_eq (r := fun i => ch (σ.x.map q) i v.φ) (apart σ q v i) (by rw [character_map_eq_image_delta]; exact eρ _) ?_
    refine (congrArg _ (tame ⟨_, v.2⟩ v.1.2).2.symm).trans ?_
    rw [eψ, ← σ.u_eq]
    exact is_root _ σ.j (φ.comp (algebraMap σ.Z σ.G)) (nb.roots ⟨_, v.2⟩ v.1.2) i
  refine ⟨φ, et_ext hp (et σ.stalkB.etale ?_) eρ (et_ext hp (.mvPowerSeries p _ _) (fun _ => eρ _) (MvPolynomial.ringHom_ext (fun a => ?_) fun k => ?_))⟩
  · have := σ.disc
    simp only [Sh.Datum.disc, Sh.disc, map_prod, map_sub, ← NumberedRoots.lim_const] at this ⊢
    exact this
  all_goals simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
  · rw [σ.γ_eq, ec, ju]; exact fc a
  obtain rfl | ne := eq_or_ne k (𝔱.fr n S).w
  · rw [cw]; exact ((congrArg φ σ.γ_w).trans φ.map_zero).trans w.symm
  simp only [eq_sub_of_add_eq' (cX k ne), RingHom.map_sub, RingHom.map_one, sub_left_inj]
  show toR σ (φ.comp σ.γ) _ = toR σ q _
  obtain ⟨v, g, i, e⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := NumberedSplittingAlgebra.var_cases ne
  · rw [e, NumberedSplittingAlgebra.torusElementOf, eψ, ← character_map_eq_image_delta, ← wild, nb.wild]; exact congrArg φ (ju _)
  · rw [NumberedRoots.var_aIndex]; exact root x.1 x.2
  · rw [NumberedRoots.var_etaIndex]
    refine (delta_tameGenerator_eq_one_add_sum σ _ x.1 x.2).trans (.trans ?_ (delta_tameGenerator_eq_one_add_sum σ _ x.1 x.2).symm)
    have η (l) : toR σ (φ.comp σ.γ) (ν.y.η x.1 l) = toR σ q (ν.y.η x.1 l) := (congrArg φ (γ_η σ x.1 l)).trans (congrFun (tame ⟨_, x.1.2⟩ x.1.1.2).1 l)
    simp only [root, η]

end EdgePurity

theorem Site.pure (σ : Site 𝒪 𝔰 ν) (s : Seed b 𝔶 S 𝔰) (U : IsUnobstructed₃ 𝔶 S) (I : Ideal σ.B) : (I.map σ.γ).comap σ.γ ≤ I ⊔ 𝒪.Th.sheet σ.x ⊔ .span {σ.f (wOf ν)} := fun a m =>
  EdgePurity.mem_of_quot fun R _ _ _ q su l => by
    rw [sup_le_iff, sup_le_iff, Ideal.span_singleton_le_iff_mem] at l
    obtain ⟨φ, rfl⟩ := EdgePurity.exists_retr σ q s.toClear su l.1.2 l.2
    exact (Ideal.map_le_iff_le_comap (f := σ.γ) (K := RingHom.ker φ)).2 l.1.1 m

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
