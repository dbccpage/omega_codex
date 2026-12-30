import Gln.ArtinConjecture.AllFields.Assembly.GenericStalks
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.Special
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.Top.Gen
open ArtinSoluble CA Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] {n : ℕ}
  [CommRing A] [IsCNL A] [CommRing R] [CommRing R'] {b : Frame F} {S : F.Lev} {x : Pt O (S.Tor (n + 1)) R} {Th : Theory E O}

theorem exists_level (hF : F.IsBase (n + 1) b.A) (d : S.IsDeep) : ∃ T, S ≤ T ∧ Seeded n b T ∧ T.Large := by
  obtain ⟨T, l, -, h⟩ := backports_seeded_of_isDeep hF d _ Filter.univ_mem
  obtain ⟨𝒬, m, H⟩ := h.lasts
  obtain ⟨V, l', q, L⟩ := BaseChange₃.exists_level_large T h.full.witness h.full.witnessBar 𝒬 m
  exact ⟨V, l.trans l', (H V l' q).1, L⟩

theorem deep_of (h : S.IsDeep) {w} (m : w ∈ S.primes) (t : ¬ Wild w) : Deep w := (h _ (S.mem_primes.1 m)).resolve_left t

omit [IsCoef p O] in
theorem above_map {P : GPt F n R} (h : P.Above x) (g : R →+* R') [IsLocalHom g] (hg : Function.Surjective g) : (P.map g).Above (x.map g) where
  t_mem j u := h.t_mem j (.of_map g _ u)
  span := top_unique fun m _ => (map_span _ hg).2 ⟨m.map (Function.surjInv hg), h.span.ge trivial, by ext; exact Function.surjInv_eq hg _⟩
  wild v w a m i := by rw [GPt.δ_map, h.wild v w a m, Pt.coe_chr_map]
  diag a i u := h.diag a i (.of_map g _ (by rw [map_sub]; exact u))
  tame v m w := by
    obtain ⟨k, u, H⟩ := h.tame v m w
    refine ⟨k.map g, ⟨fun i l o => by simp [u.1 i l o], fun i => by simp [u.2]⟩, fun a m => ?_⟩
    rw [show unipotentConj (P.map g).t (k.map g) ((P.map g).x a) = _ from (map_uconj P.t g k (P.x a)).symm]
    exact ⟨fun i l o => (congrArg g ((H a m).1 i l o)).trans g.map_zero, fun i => congrArg g ((H a m).2 i)⟩

theorem chr_glob {k : Type} [Field k] {P : GPt F n A} {ι : O →+* A} {f : A →+* k} {x : Pt O (S.Tor (n + 1)) k} (h : IsLocPt b S P) (ok : Ok n b S)
    (hx : P.ToTorus b S ι f x) (ht : ∀ j, f (P.t j) = 0) (ho : (P.map f).InOrder S x.chr ⊥) (g i) : f (P.χ i g) = x.chr (S.glob i (S.toCl g)) := by
  obtain ⟨B, _, _, q, _, f', rfl, h0⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (q : A →+* B) (_ : IsLocalHom q) (f' : B →+* k),
      f = f'.comp q ∧ (P.map q).t = 0 :=
    ⟨f.range, _, isCNL_of_surjective_of_nontrivial _ f.rangeRestrict_surjective, _, .of_surjective _ f.rangeRestrict_surjective, f.range.subtype, rfl,
      funext fun j => Subtype.ext (ht j)⟩
  have h' := h.map q
  let χ (i) : F.G →* Bˣ := MonoidHom.toHomUnits
    ⟨⟨(P.map q).χ i, by rw [GPt.χ, h'.one]; simp⟩, fun _ _ => by simp only [GPt.χ]; rw [h'.mul, groupMul_y_eq_algebraMul, h0, triangularAlgebraMul_zero_diag]⟩
  obtain ⟨has, tt, io⟩ := h'.toTorus_sum ok.deep (q.comp ι) h0 χ fun _ _ => rfl
  have c := Pt.chr_ofChr (q.comp ι) (η := S.sum χ) ⟨maximalIdeal B, inferInstance, h'.p_mem, sum_sub_one_mem has fun i g => by
    simpa [GPt.coord, Frame.o, χ, GPt.χ] using h'.mem (.y g i i)⟩
  rw [(h.existsUnique_torus ok.deep ι _ _ (hx.chars h.p_mem).1.roots).unique ⟨hx, fun _ _ _ _ => rfl⟩
    ⟨(h.toTorus_comp ok.deep q f').1 (tt.map f'), fun w m d i => by
      rw [Pt.coe_chr_map, c, sub_eq_zero.1 (io w m d i), sub_eq_zero.1 (ho w m d i)]; rfl⟩,
    Pt.coe_chr_map, c, show S.glob i (S.toCl g) = S.emb i (S.sec (S.toCl g)) from rfl, sum_emb, (BaseChange₃.hypU_of_full ok.full).artin_section, S.desc_toCl (has i)]
  rfl

theorem on_of_fills (h1 : Th.ComplexesTheorems) (hS : S.Large) (h : Th.Fills S n) [IsCNL R] [Algebra A R] {P : GPt F n R} (s : S.IsSeedPt x.centre)
    (c : S.IsChain (S.ratios x.centre)) (ct : x.ContOver A) (fl : IsFlagged S A P) (ab : P.Above x) : Th.IsPointOfSheet x ∧ Th.Matches x P := by
  have key (a b : R) (H : ∀ {R' : Type} [CommRing R'] [IsLocalRing R'] (g : R →+* R'),
      Th.IsPointOfSheet (x.map g) ∧ Th.Matches (x.map g) (P.map g) → g a = g b) : a = b := by
    refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)).2 fun k => ?_
    rw [smul_eq_mul, Ideal.mul_top]
    rcases subsingleton_or_nontrivial (R ⧸ maximalIdeal R ^ k) with _ | _
    · exact Subsingleton.elim _ _
    have su := Ideal.Quotient.mk_surjective (I := maximalIdeal R ^ k)
    have := IsLocalRing.of_surjective' _ su
    have := IsLocalHom.of_surjective _ su
    have : IsArtinianRing (R ⧸ maximalIdeal R ^ k) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2
      ⟨k, by rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]; exact Ideal.map_quotient_self _⟩
    exact H (Ideal.Quotient.mk (maximalIdeal R ^ k)) (h A _ _ (by rwa [Pt.centre_map]) (by rwa [Pt.centre_map])
      (ct.imp fun y e => ⟨e.1, fun μ u => e.2 μ (.of_map (Ideal.Quotient.mk (maximalIdeal R ^ k)) _ (by rw [map_sub]; exact u))⟩)
      (fl.map (.id A) le_rfl _ fun _ => rfl) (above_map ab _ su))
  have nr := Near.of_complete s
  refine ⟨⟨nr, bot_unique fun a m => key a 0 fun g o => ?_⟩, fun w hw φ hφ => Polynomial.ext fun i => key _ _ fun g o => ?_⟩
  · rw [map_zero]; exact (h1.on_map_iff hS nr o.1.near).1 o.1 m
  · rw [← Polynomial.coeff_map, ← (h1.atLevel hS n).hecke_map x g nr o.1 w hw, o.2 w hw φ hφ, GPt.mat_map]
    simp only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]
    rw [Matrix.charpoly_map, Polynomial.coeff_map]

variable [IsCNL R] {φ : Y n b S →+* A} {ι : O →+* A} {f : A →+* R} (hz : (Point.mk (((residue R).comp f).comp φ)).IsSeed)
include hz

omit [IsCNL A] in
theorem t_mem (j) : f (((upt n b S).map φ).t j) ∈ maximalIdeal R :=
  (residue_eq_zero_iff _).1 (hz.le (Ideal.subset_span (.inr ⟨j, rfl⟩)))

variable (ok : Ok n b S)
include ok
omit [IsCNL A] in
theorem sep (w) (m : w ∈ S.primes) (d : Deep w) : (((upt n b S).map φ).map f).Sep w := fun _ _ ne =>
  .of_map (residue R) _ (by rw [map_sub]; exact (hz.spans ok).2.2 w m d ne)

variable [IsLocalHom φ] (hx : ((upt n b S).map φ).ToTorus b S ι f x) (ho : (((upt n b S).map φ).map f).InOrder S x.chr (maximalIdeal R))
include hx ho

theorem centre : S.IsSeedPt x.centre ∧ S.IsRegularPt x.centre ∧ S.ratios x.centre = (Point.mk (((residue R).comp f).comp φ)).characterRatioPrimes := by
  have k := torus_ker φ (hx.map (residue R))
    (fun w m d i => Ideal.mem_bot.2 ((map_sub (residue R) _ _).symm.trans ((residue_eq_zero_iff _).2 (ho w m d i)))) ok hz.le
  rw [show RingHom.ker (x.map (residue R)) = x.centre from Ideal.ext fun _ => residue_eq_zero_iff _] at k
  exact ⟨⟨inferInstance, k.1, by rw [k.2.1]; exact hz.seed⟩, fun I a c => hz.regular I ((k.2.2 I).1 ⟨a, c⟩), k.2.1⟩

theorem chain : S.IsChain (S.ratios x.centre) := by rw [(centre hz ok hx ho).2.2]; exact hz.chain

theorem above : (((upt n b S).map φ).map f).Above x :=
  have h := (isLocPt_universalPoint n b S).map φ
  ⟨t_mem hz, span_of_residue _ (top_unique ((Eq.ge (hz.spans ok).1).trans (Submodule.span_mono (Set.image_subset_range _ _)))),
    fun v w g m i => ((hx.chars h.p_mem).1.wild v w g m i).symm,
    fun w m t => have d := deep_of ok.deep m t; h.exists_deep_flag ok.deep hx (t_mem hz) ho m d (sep hz ok w m d),
    fun g i => (Ideal.Quotient.eq (I := maximalIdeal R)).1 (chr_glob h ok (hx.map (residue R)) (fun j => (residue_eq_zero_iff _).2 (t_mem hz j))
      (fun w m d i => Ideal.mem_bot.2 ((map_sub (residue R) _ _).symm.trans ((residue_eq_zero_iff _).2 (ho w m d i)))) g i)⟩

theorem on_seed [IsLocalHom ι] (h1 : Th.ComplexesTheorems) (hS : S.Large) (h : Th.Fills S n) : Th.IsPointOfSheet x ∧ Th.Matches x (((upt n b S).map φ).map f) := by
  obtain ⟨B, _, _, j, g, δ, fin, rfl, -, sm, e⟩ := id hx
  have := local_of_finite fin
  have pt := ((isLocPt_universalPoint n b S).map φ).map j
  let _ := g.toAlgebra
  exact on_of_fills (A := B) h1 hS h (centre hz ok hx ho).1 (chain hz ok hx ho)
    ⟨_, (local_ofChr pt.p_mem (j.comp ι) sm).1, fun μ => by rw [e, Pt.map_apply, RingHom.algebraMap_toAlgebra, sub_self]; exact not_isUnit_zero⟩
    (pt.toIsFlagged.map (.id B) le_rfl g fun _ => rfl) (above hz ok hx ho)

theorem exists_triple (hS : S.Large) (j : Fin n) : ∃ a ∈ S.U, (Point.mk (((residue R).comp f).comp φ)).pt.tripleAt S j a ≠ 0 := by
  obtain ⟨s, -, e⟩ := centre hz ok hx ho
  obtain ⟨a, -, ha, H⟩ := s.exists_isT hS j.succ
  rw [e] at H
  have c := hz.chain j.castSucc j.succ rfl
  obtain ⟨i, -, l, un⟩ := hz.seed j.succ j.1.succ_pos
  obtain rfl := un _ j.castSucc_lt_succ c
  obtain ⟨u, ne, k⟩ := tripleAt_eq_dzeta hz.le ok j (BaseChange₃.isSimple_of_isLink l)
  exact ⟨a, ha, (k a ha).trans_ne (mul_ne_zero ne fun h => H _ j.castSucc_lt_succ c ((Ideal.ker_quotient_lift (((residue R).comp f).comp φ) hz.le).le h))⟩

theorem interior (hS : S.Large) (cl : Clean n b S) (fl : (f.comp φ).Flat) : S.IsInterior x.chr := by
  rintro I ⟨fam, H⟩
  obtain ⟨w, hw, -⟩ := hS.witness
  have v : S.primes := ⟨F.prime w, S.prime_mem_primes.2 (S.isLevel.2 (E.P_subset hw))⟩
  obtain ⟨I, rfl⟩ : ∃ J, I = fun _ => J :=
    ⟨I v, funext fun u => (centre hz ok hx ho).2.1 I fam
      (((x.augIdeal_le_ker).2 (Set.forall_mem_image.2 H)).trans (Ideal.ker_le_comap _)) u v⟩
  obtain ⟨r, h0, h1, e⟩ := fam
  obtain rfl := e v
  obtain ⟨j, jump⟩ := exists_jump S.U h0 h1
  have := cl.isPrime {some j}ᶜ
  obtain ⟨Q, hQ⟩ := exists_below fl (maximalIdeal R) (face p (upt n b S).t {some j}ᶜ) fun y m =>
    (residue_eq_zero_iff _).1 (hz.le (face_univ.le (Ideal.span_mono (Set.image_mono (by simp)) m)))
  have pt := (isLocPt_universalPoint n b S).map φ
  have cut (l) {a} (ha : a ∈ S.U) := pt.torus_cut ok.deep hx (t_mem hz) ho l ha fun w d => .inr (sep hz ok w w.2 d)
  have one (t) : (x.map (Ideal.Quotient.mk Q)).chr t = 1 ↔ (x.chr t).1 - 1 ∈ Q := by
    rw [← Units.val_eq_one, Pt.coe_chr_map, Ideal.Quotient.mk_eq_one_iff_sub_mem]
  obtain ⟨a, ha, ne⟩ := exists_triple hz ok hx ho hS j
  obtain ⟨γ, e, hγ⟩ := cut j ha
  refine cl.nice.notMem {some j}ᶜ (a := some j) (by simp) (Ideal.mem_sup_right (hQ.le ?_))
  refine (Q.mul_unit_mem_iff_mem (x := f (((upt n b S).map φ).t j)) ((residue_ne_zero_iff_isUnit γ).1 (hγ.trans_ne ne))).1 ?_
  rw [← e, ← one]
  refine jump _ (fun a ha => ?_) (fun l ne a ha => ?_) (fun a ha => ?_) a ha <;> rw [one]
  · simp [(pt.torus_det ok.deep hx).2 a ha]
  · obtain ⟨γ, e, -⟩ := cut l ha
    rw [e]
    exact Q.mul_mem_right _ (hQ.ge (Ideal.subset_span ⟨some l, by simpa using ne, rfl⟩))
  · rw [← S.torusElementOfFamily_const, H a ha]; simp

end ArtinAllFields.Top.Gen
