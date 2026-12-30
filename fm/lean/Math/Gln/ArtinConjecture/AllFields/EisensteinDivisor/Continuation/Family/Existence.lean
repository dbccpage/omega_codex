import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Construction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.LevelRaising.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.Cone
import Gln.ArtinConjecture.AllFields.GaloisPoints.Versality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Level
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
open ArtinSoluble CA IsLocalRing Function Iwasawa
open Gal hiding lower up
open Sheet.LevelChange₄ (dn rho dl up_dn)
open Fld.Lev (lower)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {O A R : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [IsCNL A] [CommRing R] {Th : Theory E O}

theorem lower_toCl (le : S ≤ T) (g : F.G) : lower le (T.toCl g) = S.toCl g := by
  simpa only [cl_of_mem g.2] using Cl.map_cl (S := S.set) (T := T.set) le_rfl le g.2

section
variable {P : GPt F n A} (pt : IsLocPt b S P) {ι : O →+* A} {f : A →+* R}
include pt

theorem pt_mono (le : S ≤ T) : IsLocPt b T P := ⟨pt.toIsPt.mono le, pt.p_mem, pt.mem⟩

theorem exists_trunc (t : P.t = 0) {k : ℕ} (le : k ≤ n) : ∃ Q : GPt F k A, IsLocPt b S Q ∧ Q.t = 0 ∧
    ∀ g i l, (Q.x g).y i l = (P.x g).y (i.castLE (by omega)) (l.castLE (by omega)) := by
  induction le with
  | refl => exact ⟨P, pt, t, fun _ _ _ => rfl⟩
  | step _ ih => exact ih (pt.trunc (congrFun t _)) (congrArg Fin.init t)

theorem torus_of_sum (deep : S.IsDeep) (t : P.t = 0) (x : Pt O (S.Tor (n + 1)) A) (e : ∀ i a g, S.art a = S.toCl g → x.chr (S.emb i a) = P.χ i g) :
    IsLocalHom x ∧ P.ToTorus b S (x.comp (algebraMap O _)) (.id A) x := by
  have := InitialPoints₂.coef_local (x.comp (algebraMap O _)) pt.p_mem
  have : PComplete p A := .of_mem (maximalIdeal A) pt.p_mem
  have one : (x.map (residue A)).chr = 1 := MonoidHom.pi_ext fun i a => Units.ext ((congrArg (residue A) (e i a _ (S.toCl_out _).symm)).trans
    (Ideal.Quotient.eq.2 (by simpa [GPt.coord, Frame.o, GPt.χ] using pt.mem (.y (S.out (S.art a)) i i))))
  have := pt_local x (x.comp (algebraMap O _)) (fun _ => rfl) fun a => Ideal.Quotient.eq.1 (congrArg Units.val (DFunLike.congr_fun one a))
  obtain ⟨y, h, k⟩ := CollisionDescent.exists_sum (x.comp (algebraMap O _)) pt deep (f := .id A) (congrFun t)
  have c : x.chr = y.chr := MonoidHom.pi_ext fun i a => Units.ext ((e i a _ (S.toCl_out _).symm).trans (k i a _ (S.toCl_out _).symm).symm)
  obtain rfl := local_ext x y (RingHom.congr_fun (h.chars pt.p_mem).2.symm) fun a => congrArg Units.val (DFunLike.congr_fun c a)
  exact ⟨‹_›, h⟩

theorem torus_dn (le : S ≤ T) (deep : T.IsDeep) {y : Pt O (T.Tor (n + 1)) R} (h : P.ToTorus b T ι f y) : P.ToTorus b S ι f (dn S y) ∧ T.Unr S y := by
  constructor
  · obtain ⟨B, _, _, j, g, δ, fin, e, c, one, rfl⟩ := h
    have k {v} (m : v ∈ S.primes) (i) (g : F.G) : δ.comp (S.toTor T _ le_rfl).toMonoidHom (S.emb i (S.loc v.place g)) = δ (T.emb i (T.loc v.place g)) := by
      rw [← S.levelNormHom_loc T le_rfl (S.mem_primes.1 m) g.2]
      exact congrArg δ (funext (Pi.apply_mulSingle (fun _ => S.mapH T le_rfl) (fun _ => map_one _) i _))
    refine ⟨B, _, ‹_›, j, g, δ.comp (S.toTor T _ le_rfl).toMonoidHom, fin, e, ⟨fun v w => by simpa only [k (w.mem S)] using c.wild v w,
      fun w m => by simpa only [k m] using c.roots w (primes_subset.2 le m), fun w m => by simpa only [k m] using c.chart w (primes_subset.2 le m)⟩, fun _ => one _, ?_⟩
    rw [dn, Pt.map_pull, Pt.ofChr_pull]
    exact ⟨maximalIdeal B, inferInstance, map_natCast j p ▸ (radical_map_maximalIdeal fin.to_isIntegral).le (Ideal.le_radical (Ideal.mem_map_of_mem j pt.p_mem)), one⟩
  intro w n g hg i
  by_cases m : w ∈ T; swap; simp [T.loc_of_not_mem m]
  by_cases mg : g ∈ w.D ⊓ F.G; swap; simp [T.loc_of_not_mem_D mg]
  have hI : F.mover w * g * (F.mover w)⁻¹ ∈ (F.prime w).place.I ⊓ F.G :=
    Subgroup.mem_inf.2 ⟨F.mover_smul w ▸ Place.conj_mem_I_smul.2 hg, mul_mem (mul_mem (F.mover_mem w) mg.2) (inv_mem (F.mover_mem w))⟩
  rw [← T.loc_smul (F.mover_mem w), F.mover_smul, ← Pt.chr_pull]
  rw [← Univ.prime_mem] at m n
  generalize F.prime w = v at m n hI ⊢
  have dp := NonSpan.deep_of_mem deep m (Univ.not_wild n)
  have τ : (y.pull (T.emb i)).chr (T.loc v.place (tau v)) = 1 := by
    simpa [pt.η_zero v fun h => n (S.mem_primes.2 h.2)] using (h.chars pt.p_mem).1.chart v m dp i
  generalize y.pull (T.emb i) = z at τ ⊢
  have c : IsClosed (z.chr.ker : Set T.H) := by
    convert Fld.Lev.Sd.isClosed_ker (RingHom.ker z) using 2
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Fld.Lev.Sd.character_eq_one_iff_sub_one_mem, RingHom.sub_mem_ker_iff, map_one, Units.ext_iff]; rfl
  have c' : IsClosed ((z.chr.ker.comap (T.locHom v.place).toMonoidHom).map (Subgroup.subtype _) : Set (𝔾 p)) :=
    (v.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ (c.preimage (T.locHom v.place).continuous)
  obtain ⟨a, ha, e⟩ := (isTau_tau dp.not_wild).1.I_le (K := F.K) dp.1 c' ⟨⟨_, tau_mem dp.not_wild, (tau v).2⟩, τ, rfl⟩ hI
  exact (congrArg (fun a => z.chr (T.loc v.place a)) e).symm.trans ha

omit pt in
theorem Lies.raise [IsCNL R] {z : Pt O (T.Tor (n + 1)) R} (h : Lies b P ι f (dn S z)) (W : LevelRaising₂.Two Th S T) (deep : T.IsDeep) (fills : Th.Fills T n)
    (hz : Th.IsPointOfSheet z) (unr : T.Unr S z) (chain : T.IsChain (T.ratios z.centre)) (sep : ∀ w ∈ T.primes \ S.primes, (P.map f).Sep w) : Lies b P ι f z := by
  have pt := pt_mono h.pt W.le
  obtain ⟨y, ⟨t, o⟩, -⟩ := pt.existsUnique_inOrder deep ι f (maximalIdeal R) h.t fun w m dp => by
    by_cases s : w ∈ S.primes; exacts [h.sep w s dp, sep w (Finset.mem_sdiff.2 ⟨m, s⟩)]
  obtain ⟨t', u⟩ := torus_dn h.pt W.le deep t
  have e := h.unique t' fun w m dp i => by
    change (dl (dn S y) i _).1 - _ ∈ _
    rw [Sheet.LevelChange₄.dl_dn_eq_dl_mapH, S.levelNormHom_loc T le_rfl (S.mem_primes.1 m) (frob w).2]; exact o w (primes_subset.2 W.le m) dp i
  have eis : T.eis O _ ≤ y.centre := Fld.Lev.eis_le_iff.2 ⟨by simpa using h.seed.eis_le Fld.Lev.p_mem_eis, fun i a m => by
    have := Ideal.Quotient.eq.1 (CollisionDescent.chr_sum pt deep (f := (residue R).comp f) (fun j => (residue_eq_zero_iff _).2 (h.t j)) (t.map (residue R))
      (fun w m dp i => Ideal.Quotient.eq.2 (o w m dp i)) i (a := a) (g := 1) m)
    rwa [show P.χ i 1 = 1 by simp [GPt.χ, pt.one], map_one, ← map_one y, show (y : _ → R) _ - y 1 = _ from (map_sub ..).symm] at this⟩
  have c : y.centre = z.centre := by rw [Sheet.LevelChange₄.centre_unr W.uS W.le eis u, Sheet.LevelChange₄.centre_unr W.uS W.le hz.near.seed.eis_le unr, e]
  have k : Lies b P ι f y := ⟨⟨h.ok.base, deep, W.hT.l1⟩, W.hT, pt, c ▸ hz.near.seed, c ▸ chain, h.t, t, o, h.spans⟩
  have nr := Fld.Lev.Near.of_complete h.seed
  rwa [(W.isRaise (k.isOn W.one fills) u (e ▸ nr)).unique W.PS W.theory_upTo W.le hz.near unr (W.isRaise hz unr nr).roots e]

end

open Matrix in
theorem selmerCorank_up {B k : Type} [CommRing B] [IsCNL B] [Field k] [CharP k p] {a : Algebra A k} {c : Algebra B k} (φ : A →+* B) (_ : IsLocalHom φ)
    (e : ∀ x, algebraMap A k x = algebraMap B k (φ x)) {ρ ρ' : MatRep F.G (Fin n) k} (eq : ρ' = ρ) (le : S ≤ T) (hA : ρ'.IsRep A T.set) (hB : ρ.IsRep B S.set)
    (reg : ∀ w ∈ T.primes \ S.primes, (1 - ρ (frob w)).det ≠ 0) : selmerCorank A T ρ' = selmerCorank B S ρ ∧ ∀ Z, IsVersal B T ρ Z → IsVersal A T ρ' Z := by
  subst ρ'
  let _ := φ.toAlgebra
  have : IsLocalHom (algebraMap A B) := ‹_›
  have : IsScalarTower A B k := .of_algebraMap_eq e
  refine ⟨?_, fun Z => (isVersal_extend hA B).1⟩
  have rep : ρ.IsRep A S.set := ⟨hA.1, hA.2, hB.3⟩
  have bal := IsBalanced.xi F.le S.isLevel
  obtain ⟨m, D, u, -, P, -⟩ := rep.exists_square bal
  have reps : IsReps F.G (T.set \ S.set) fun v : ↥(T.primes \ S.primes) => v.1.place :=
    { mem v := by simpa only [Finset.mem_sdiff, Fld.Lev.mem_primes] using! v.2
      inj v w g m h := Subtype.ext (congrArg (fun v : T.primes => v.1) ((Mx.reps T).inj ⟨v, Finset.sdiff_subset v.2⟩ ⟨w, Finset.sdiff_subset w.2⟩ g m h))
      surj w h := ⟨⟨F.prime w, by simpa only [Finset.mem_sdiff, Univ.prime_mem] using! h⟩, _, inv_mem (F.mover_mem w), by simp [← F.mover_smul]⟩ }
  obtain ⟨N, u', Q, -⟩ := Selmer.presents_level (K := F.K) S.isLevel.1.stable T.isLevel.1.stable bal.stable (fun _ h => h.1) le (E.nonempty_Pbar.mono bal.lower) rep reps
    (φ := fun v => frob v.1) (fun v => isFrob_frob v.1) P
  rw [show S.set \ E.P ∪ T.set \ S.set = T.set \ E.P by
    ext w; have := @le w; have := fun h => S.isLevel.2 (E.P_subset (a := w) h); simp_all only [Set.mem_union, Set.mem_sdiff, Fld.Lev.mem_set]; tauto] at Q
  refine (Mx.PresAt.finrank (Q k)).trans (.trans ?_ (Mx.PresAt.finrank (rep.presents_H1_extend B S.isLevel.1 bal.stable P k)).symm)
  have un : IsUnit (blockDiagonal fun v : ↥(T.primes \ S.primes) => 1 - ρ (frob v.1)) := by
    rw [isUnit_iff_isUnit_det, det_blockDiagonal]; exact IsUnit.prod_univ_iff.2 fun v => (reg v v.2).isUnit
  generalize blockDiagonal (fun v : ↥(T.primes \ S.primes) => 1 - ρ (frob v.1)) = G at un ⊢
  have mem (x) : x ∈ (fromBlocks D 0 N G).mulVecLin.ker ↔ D *ᵥ (x ∘ .inl) = 0 ∧ G *ᵥ (x ∘ .inr) = -(N *ᵥ (x ∘ .inl)) := by
    rw [LinearMap.mem_ker, mulVecLin_apply, fromBlocks_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff, zero_mulVec, add_zero, add_eq_zero_iff_eq_neg']
  refine (LinearEquiv.ofBijective ((LinearMap.funLeft k k Sum.inl).restrict fun x h => ((mem x).1 h).1) ⟨fun x y h => ?_, fun x => ?_⟩).finrank_eq
  · have l : x.1 ∘ Sum.inl = y.1 ∘ Sum.inl := congrArg Subtype.val h
    have r : x.1 ∘ Sum.inr = y.1 ∘ Sum.inr := mulVec_injective_iff_isUnit.2 un (by rw [((mem _).1 x.2).2, ((mem _).1 y.2).2, l])
    exact Subtype.ext (funext (Sum.rec (congrFun l) (congrFun r)))
  · obtain ⟨y, h⟩ := mulVec_surjective_iff_isUnit.2 un (-(N *ᵥ x.1))
    exact ⟨⟨Sum.elim x.1 y, (mem _).2 ⟨x.2, h⟩⟩, rfl⟩

variable {j : Fin (n + 1)} {σ : Spot Th S j}

variable (σ) in
include σ in
theorem ok_of_isBase (h : F.IsBase (n + 2) b.A) : Ok j b S :=
  ⟨{ h with deg_ge := fun w m => le_trans (by gcongr 100 * ?_ ^ 4; omega) (h.deg_ge w m) }, σ.deep, σ.large.l1⟩

theorem diag_eq (fam : σ.Family b) (i g) : residue σ.Λ (fam.f (algebraMap _ _ (fam.P.χ i g))) = ResidueField.map σ.π (σ.χ (i.castLE (LevelRaising₂.val_succ_le_add_two j)) g) := by
  have := fam.above.diag g i
  rw [← residue_ne_zero_iff_isUnit, not_not, map_sub, sub_eq_zero, GPt.χ_map, RingHom.comp_apply] at this
  rw [this, Pt.coe_chr_map, Pt.chr_pull]; exact congrArg (fun t => residue _ (σ.π (σ.δ.chr t))) (Sh.head_emb _ _ _)

theorem f_of (fam : σ.Family b) (c) : fam.f (of _ c) = ((dl (σ.δ.map σ.π) j.succ (S.sec c))⁻¹).1 := by
  have := RingHom.congr_fun fam.twist (of O c)
  rw [RingHom.comp_apply, mapCoeff_of, Pt.map_apply, Pt.pull_apply, push_of] at this
  exact this.trans (congrArg Units.val (map_inv (σ.δ.map σ.π).chr (S.glob j.succ c)))

theorem regular (fam : σ.Family b) {g} (h : Injective fun i => σ.χ i g) : IsUnit (fam.f (1 - fam.M g).det) := by
  rw [← residue_ne_zero_iff_isUnit, ← RingHom.comp_apply, RingHom.map_det, Matrix.det_of_upperTriangular, Finset.prod_ne_zero_iff]
  · intro i _ e
    have u : residue _ (fam.f (of _ (S.toCl g))) * ResidueField.map σ.π (σ.χ j.succ g) = 1 := by rw [f_of]; exact congrArg (residue _) (Units.inv_mul _)
    have d := diag_eq fam i g
    rw [GPt.χ] at d
    simp [fam.M_apply, fam.ρ_eq, GPt.mat, toMat_apply, d, sub_eq_zero] at e
    exact i.2.ne' (congrArg Fin.val (h ((ResidueField.map σ.π).injective (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) (u.trans e)))))
  · intro i l (lt : l < i)
    have : residue _ (fam.f (algebraMap _ _ (wt fam.P.t i l))) = 0 := by
      simp only [wt, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨l, by omega⟩ : Fin j)) (by rw [if_pos ⟨le_rfl, lt⟩]; exact (residue_eq_zero_iff _).2 (fam.above.t_mem _))
    simp [fam.M_apply, fam.ρ_eq, GPt.mat, toMat_apply, this, lt.ne']

variable (H : Imports F Th n)
include H

theorem nonempty {S₀ : F.Lev} (le : S₀ ≤ S) (base : F.IsBase (n + 2) b.A) (std : b.ψ = 0) {𝒜 : Base O (n + 1) b S₀} {ζ : 𝒜.A →+* ResidueField σ.B}
    (sends : 𝒜.Sends ζ (σ.δ.map (residue _))) (spans : (𝒜.P.map ζ).Spans) {v : F.Prime} (indep : (𝒜.P.map ζ).Indep v) : Nonempty (σ.Family b) := by
  have pt := pt_mono (InitialPoints₂.isLocPt 𝒜) le
  have t0 (j) : ζ (𝒜.P.t j) = 0 := maximalIdeal_eq_bot.le (sends.le (InitialPoints₂.t_mem 𝒜 j))
  have Z : GaloisCoincidences.SpecialFibreEquations (𝒜.P.map ζ) := GaloisCoincidences.isZ (ζ.comp 𝒜.ι) t0
  obtain ⟨C, _, _, φ, g, su, inj, rfl⟩ := exists_image ζ
  have := IsLocalHom.of_surjective φ su
  have : PComplete p C := .of_mem (maximalIdeal C) (pt.map φ).p_mem
  replace t0 (j) : φ (𝒜.P.t j) = 0 := inj ((t0 j).trans g.map_zero.symm)
  have al {w} (m : w ∈ S.primes) := S.artin_loc (S.mem_primes.1 m) _ (frob_mem w)
  obtain ⟨s, t, hs⟩ := CollisionDescent.exists_sum (algebraMap O _) pt σ.deep t0
  have e := CollisionDescent.torus_ext pt σ.deep sends.torus (t.map g) fun w m dp i =>
    (sub_eq_zero.1 (maximalIdeal_eq_bot.le (sends.order w m dp i))).trans (congrArg g (hs i _ _ (al m))).symm
  have := (torus_of_sum (pt.map φ) σ.deep (funext t0) s hs).1
  obtain ⟨Q, hQ, tQ, yQ⟩ := exists_trunc (pt.map φ) (funext t0) j.2.le
  have hx (i a g) (e : S.art a = S.toCl g) : (s.pull (head S (j + 1) _)).chr (S.emb i a) = Q.χ i g := by
    rw [Pt.chr_pull, Sh.head_emb (LevelRaising₂.val_succ_le_add_two j), hs _ _ _ e]; exact (yQ ..).symm
  obtain ⟨lx, tx⟩ := torus_of_sum hQ σ.deep tQ _ hx
  obtain ⟨f, fa, fo⟩ : ∃ f : Pt C S.LevelClassGroup C, (∀ a, f (algebraMap _ _ a) = a) ∧ ∀ c, f (of C c) = (s.pull (S.glob j.succ)⁻¹).chr c :=
    have := pull_local s (S.glob j.succ)⁻¹
    ⟨.ofChr (.id C) (s.pull (S.glob j.succ)⁻¹).chr, Pt.ofChr_algebraMap (.id C), Pt.ofChr_of _ (small _)⟩
  obtain ⟨q, hq⟩ := AdicCompletionLimits.exists_factor σ.onto ((le_maximalIdeal (RingHom.ker_ne_top σ.π)).trans (ker_residue (R := σ.B)).ge)
  replace hq : q.comp σ.π = residue _ := by first | exact hq | exact hq.symm
  have sq : Surjective q := .of_comp (g := σ.π) (by rw [← RingHom.coe_comp, hq]; exact residue_surjective)
  have := IsLocalHom.of_surjective q sq
  have el : (low σ).map q = (s.pull (head S (j + 1) _)).map g := by rw [Pt.map_map, hq, ← Pt.map_pull, e]; rfl
  suffices h : Pre b σ q Q (s.pull (head S (j + 1) _)) (g.comp f) by
    refine (h.exists_family H sq std base (fun a h => indep a fun x _ ε => ?_) fun C _ _ i _ si _ a => ?_).nonempty
    · rw [← h x ε]; congr! 2 with i
      rw [Z.δ, Spot.χ, ← Pt.coe_chr_map, e]
      exact (congrArg g (hs i _ x ((H.one.hypU σ.large).artin_section _))).symm
    · obtain ⟨x, hx⟩ := sq (g (f (algebraMap _ _ a)))
      exact (si (residue _ x)).imp fun c h => (congrArg (ResidueField.lift q) h).trans hx
  refine ⟨lx, ?_, .id _, fun _ => rfl, ?_⟩
  · rw [show (g.comp f).comp (algebraMap C _) = g from RingHom.ext fun a => congrArg g (fa a)]
    refine ⟨ok_of_isBase σ base, σ.large, hQ, by rw [Pt.centre_map]; exact (on_low σ H.one).near.seed, by rw [Pt.centre_map]; exact chain_low σ, by simp [tQ],
      el ▸ tx.map g, fun w m _ i => by rw [el, Pt.coe_chr_map, hx i _ _ (al m), GPt.χ_map, sub_self]; exact zero_mem _, ?_⟩
    let sub : Mat (n + 1) (ResidueField σ.B) →ₗ[ResidueField σ.B] Mat j (ResidueField σ.B) :=
      ⟨⟨fun y => y.submatrix (Fin.castLE (LevelRaising₂.val_succ_le_add_two j)) (Fin.castLE (LevelRaising₂.val_succ_le_add_two j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have := congrArg (Submodule.map sub) spans
    rw [Submodule.map_span, Set.image_image, Submodule.map_top, LinearMap.range_eq_top.2 fun y =>
      ⟨y.submatrix (fun i => Fin.ofNat _ i) fun i => Fin.ofNat _ i, by ext i l; exact congrArg₂ y (Fin.ofNat_val_eq_self i) (Fin.ofNat_val_eq_self l)⟩] at this
    rw [← this]; congr 2; ext x i l; exact congrArg g (yQ x i l)
  · rw [pair, Pt.map_map, hq, ← Pt.map_pull, e, Pt.map_pull, ← Pt.map_map]
    have := pull_local s (((head S (j + 1) _).comp (.id _)).coprod (S.glob j.succ)⁻¹)
    refine congrArg (Pt.map · g) (local_ext _ _ (by simp [Pt.map_apply, Pt.pull_apply, fa]) fun a => ?_).symm
    simp [Pt.map_apply, Pt.germ_of, fa, fo, Pt.coe_chr, Pt.pull_apply]

theorem lies (fam : σ.Family b) : Lies b fam.P fam.ι (fam.f.comp (algebraMap _ _)) (low σ) := by
  have sd := (on_low σ H.one).near.seed
  refine ⟨ok_of_isBase σ fam.base, σ.large, fam.pt, sd, chain_low σ, fam.above.t_mem, fam.torus, fun w m _ i => ?_, span_lift residue_surjective fam.spans⟩
  have : (dl (low σ) i (S.loc w.place (frob w) / S.sec (S.toCl (frob w)))).1 - 1 ∈ maximalIdeal _ := by
    have := (Fld.Lev.eis_le_iff.1 sd.eis_le).2 i (S.loc w.place (frob w) / S.sec (S.toCl (frob w))) (show S.art _ = 1 by
      rw [map_div, (H.one.hypU σ.large).artin_section, S.artin_loc (S.mem_primes.1 m) _ (frob_mem w), div_self'])
    rwa [Ideal.mem_comap, map_sub, map_one] at this
  replace this := Ideal.mul_mem_right (dl (low σ) i (S.sec (S.toCl (frob w)))).1 _ this
  rw [sub_mul, ← Units.val_mul, ← map_mul, div_mul_cancel, one_mul] at this
  exact Ideal.Quotient.eq.1 ((Ideal.Quotient.eq.2 this).trans (Ideal.Quotient.eq.2 (fam.above.diag (frob w) i)).symm)

variable {σ' : Spot Th T j} {e : σ.Seed} {e' : σ'.Seed}

theorem glob_up (U : e.Up e') (c) : dl ((σ'.δ.map σ'.π).map U.onΛ) j.succ (T.sec c) = dl (σ.δ.map σ.π) j.succ (S.sec (lower U.le c)) := by
  have W : LevelRaising₂.Two Th S T := ⟨H.one, H.two, σ.large, σ'.large, U.le⟩
  rw [LevelRaising₂.dl_eq_dl_up_dn W.uS U.le U.unrΛ ((LevelRaising₂.low_Λ U W).1.glob _ le_rfl), Sheet.LevelChange₄.delta_up, LevelRaising₂.dn_Λ, W.uT.artin_section]

theorem exists_raise (fam : σ.Family b) (U : e.Up e') : ∃ (fam' : σ'.Family b) (h : fam'.A →+* fam.A), IsLocalHom h ∧ fam'.P.map h = fam.P ∧
    ∀ μ, U.onΛ (fam'.f μ) = fam.f.pull (lower U.le) (mapCoeff _ h μ) := by
  have W : LevelRaising₂.Two Th S T := ⟨H.one, H.two, σ.large, σ'.large, U.le⟩
  have su := LevelRaising₂.onΛ_onto U
  have := IsLocalHom.of_surjective _ su
  have hz : Th.IsPointOfSheet ((low σ').map U.onΛ) := (LevelRaising₂.low_Λ U W).1.1
  have unr : T.Unr S ((low σ').map U.onΛ) := LevelRaising₂.unr_head (LevelRaising₂.val_succ_le_add_two j) U.unrΛ
  have d : dn S ((low σ').map U.onΛ) = low σ := (LevelRaising₂.dn_head ((σ'.δ.map σ'.π).map U.onΛ)).trans (by rw [LevelRaising₂.dn_Λ]; rfl)
  have d' (t) : U.onΛ (σ'.π (σ'.δ.chr (head T _ _ (S.toTor T (j + 1) le_rfl t)))) = σ.π (σ.δ.chr (head S _ _ t)) := by
    simpa only [dn, Pt.chr_pull, Pt.coe_chr_map] using congrArg (fun x => (Pt.chr x t).1) d
  obtain ⟨x₀, κ, _, ι, hκ, jt⟩ := fam.joint
  refine Pre.exists_family (x₀ := x₀.pull (rho U.le _)) H ⟨pull_local _ _, ?_, (S.toTor T _ le_rfl).comp (κ.comp (rho U.le _)), fun t => ?_, ?_⟩ su fam.std fam.base
    (fun a h => fam.indep a fun g ε => (ResidueField.map σ.π).injective ?_) fun C _ _ i x si hx a => ?_
  · rw [show (x₀.pull (rho U.le _)).comp (algebraMap O _) = fam.ι by rw [← ι]; ext; simp [Pt.pull_apply],
      show (fam.f.pull (lower U.le)).comp (algebraMap fam.A _) = fam.f.comp (algebraMap _ _) by ext; simp [Pt.pull_apply]]
    refine Lies.raise (by rw [d]; exact lies H fam) W σ'.deep (H.ih F (.inl rfl) T σ'.deep σ'.large j j.is_le).fills hz unr
      (by rw [Pt.centre_map]; exact chain_low σ') fun w m i l ne => (residue_ne_zero_iff_isUnit _).1 ?_
    simp only [map_sub, GPt.χ_map, RingHom.comp_apply, diag_eq, sub_ne_zero]
    exact (RingHom.injective _).ne ((U.sep w m).ne ((Fin.castLE_injective _).ne ne))
  · apply (ResidueField.map U.onΛ).injective
    have : residue _ _ = residue σ.Λ _ := Ideal.Quotient.eq.2 (up_dn W.uS U.le unr hz.near.seed.eis_le (of O t))
    simp only [d, ← Pt.coe_chr, Sheet.LevelChange₄.up, Pt.chr_pull, Pt.coe_chr_map] at this
    simp only [ResidueField.map_residue, ContinuousMonoidHom.comp_toFun, d', hκ, this]
  · rw [show fam.f.pull (lower U.le) = fam.f.comp _ from rfl, ← Pt.map_map, Pt.germ_push, Pt.germ_pull, ← Pt.map_pull, ← Pt.map_pull, jt, pair]
    simp only [← Pt.map_pull]
    rw [Pt.pull_pull, Pt.pull_pull, ← LevelRaising₂.dn_Λ U, dn, Pt.pull_pull]
    refine Pt.pull_congr _ fun a => ?_
    rw [ContinuousMonoidHom.comp_toFun, ← Pt.chr_pull, ← dn, LevelRaising₂.dn_Λ]
    have inv (S : F.Lev) (x : Pt O (S.Tor (n + 2)) σ.Λ) (c) : x.chr ((S.glob j.succ)⁻¹ c) = (dl x j.succ (S.sec c))⁻¹ := map_inv x.chr (S.glob j.succ c)
    simp only [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.coprod_toFun, ContinuousMonoidHom.prodMap_toFun, ContinuousMonoidHom.id_toFun, map_mul, inv,
      glob_up H U, mul_left_inj]
    simp only [Units.ext_iff, Pt.coe_chr_map, d']
  · have k := congrArg (fun x => ResidueField.map U.onΛ (ResidueField.map σ'.π x)) (h g ε)
    simp only [map_prod, map_zpow₀, map_one] at k ⊢
    refine .trans (Finset.prod_congr rfl fun i _ => congrArg (· ^ a i) ?_) k
    have : residue σ.Λ _ = residue σ.Λ (dl (Sheet.LevelChange₄.up U.le (dn S ((σ'.δ.map σ'.π).map U.onΛ))) i (T.sec (T.toCl g))) := Ideal.Quotient.eq.2 (up_dn W.uS U.le U.unrΛ
      (show _ ≤ Pt.centre _ by rw [Pt.centre_map, Pt.centre_map]; exact σ'.eis_le) (of O (T.emb i (T.sec (T.toCl g)))))
    rw [Sheet.LevelChange₄.delta_up, LevelRaising₂.dn_Λ, W.uT.artin_section, lower_toCl] at this
    exact this.symm
  · rw [Pt.pull_apply, AlgHom.commutes]
    refine fam.const C (U.onΛ.comp i) (dn S x) ?_ (d.symm.trans (by rw [← hx]; rfl)).symm a
    exact (residue_surjective.comp su).forall.2 fun x => (si (residue _ x)).imp fun _ h => congrArg (ResidueField.map U.onΛ) h

theorem exists_up (fam : σ.Family b) (U : e.Up e') : ∃ (fam' : σ'.Family b) (h : fam'.A →+* fam.A), IsLocalHom h ∧ fam'.P.map h = fam.P ∧
    (∀ μ, U.onΛ (fam'.f μ) = fam.f (mapCoeff _ h (push _ (lower U.le) μ))) ∧
    ∀ y : Point σ.Λ, (p : σ.Λ) ∈ y.ker → fam'.corank (y.comap U.onΛ) = fam.corank y ∧ ∀ Z, fam.VersalAt T y Z → fam'.VersalAt T (y.comap U.onΛ) Z := by
  obtain ⟨fam', h, _, hP, hf⟩ := exists_raise H fam U
  simp only [Pt.pull_apply, push_mapCoeff] at hf
  refine ⟨fam', h, ‹_›, hP, hf, fun y hp => ?_⟩
  have : CharP y.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using hp)
  let a := ((y.f.comp U.onΛ).comp fam'.f).toAlgebra
  let c := (y.f.comp fam.f).toAlgebra
  have k := selmerCorank_up (a := a) (c := c) ((mapCoeff _ h).comp (push _ (lower U.le)).toRingHom)
    ⟨fun _ u => .of_map (push _ (lower U.le)) _ (.of_map (mapCoeff _ h) _ u)⟩ (fun μ => congrArg y.f (hf μ)) ?_ U.le (fam'.isRep.base y.k) (fam.isRep.base y.k) fun w m => ?_
  · exact ⟨k.1, fun _ => k.2 _⟩
  · ext g i l
    change y.f (U.onΛ (fam'.f (fam'.M g i l))) = y.f (fam.f (fam.M g i l))
    rw [hf, fam'.M_apply, fam.M_apply, fam'.ρ_eq, fam.ρ_eq, ← hP, GPt.mat_map, map_mul, push_of, AlgHom.commutes, map_mul, mapCoeff_of, mapCoeff_algebraMap, lower_toCl]; rfl
  · have := ((regular fam (U.sep w m)).map y.f).ne_zero
    rwa [← RingHom.comp_apply, RingHom.map_det, map_sub, map_one] at this

end ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
