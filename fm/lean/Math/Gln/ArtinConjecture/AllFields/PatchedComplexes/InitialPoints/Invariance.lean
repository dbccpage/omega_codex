import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.RankStep
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Operators
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.DirectFactor
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InitialPoints
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Completion
import Gln.ArtinConjecture.AllFields.CharacterSpaces.NaturalFunctions
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}

scoped instance isFFinite_iwasawa : FFinite p (Iwasawa O Γ) := have : FFinite p O := Sheet.isFFinite_coef ..; inferInstance

section
variable {Λ G : Type} [CommRing Λ] [IsCNL Λ] [CommGroup G] [TopologicalSpace G] {l l' : G → Λ} {𝔟 : Ideal Λ}

theorem integ_congr [IsFiniteZpModule p G] (a : IsLetter l) (b : IsLetter l') (c : ∀ g, l g - l' g ∈ 𝔟) (μ) : integ μ l - integ μ l' ∈ 𝔟 := by
  have := (a.add (b.smul (-1))).integ_mem μ (𝔟 := 𝔟) fun g => by simpa [sub_eq_add_neg] using c g
  rwa [a.integ_add μ (b.smul _), b.integ_smul, neg_one_mul, ← sub_eq_add_neg] at this

theorem integ_mem_iff [IsFiniteZpModule p G] (a : IsLetter l) (b : IsLetter l') (c : ∀ g, l g - l' g ∈ 𝔟) (μ) : integ μ l ∈ 𝔟 ↔ integ μ l' ∈ 𝔟 := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 (integ_congr a b c μ)]
end

section
variable (Pa) (δ : S.Tor (n + 1) →ₜ* Γ) (e : ℕ → Bool) (z : List (S.LevelClassGroup → Iwasawa O Γ))

structure IsAdaptedInitialPoint [IsLocalRing R] (x : Pt O Γ R) : Prop where
  par : IsPar δ
  seed : S.IsSeedPt (x.pull δ).centre
  ad : Pa.IsAdapted δ x.centre x.centre z

def Pol : Prop := ∃ l ∈ z, Kills (Ideal.span {(p : Iwasawa O Γ)}) (δ.comp (S.glob (Fin.last n))) l

def Gens (M : Submonoid (End ((Pa.ch δ).Y (S.ends e (n + 1))) × Iwasawa O Γ)) : Prop :=
  ∀ T (le : S ≤ T), ∃ c : Oˣ, ∀ l, IsLetter l → (End.of ((Pa.ch δ).Z _ T l), (c : O) • integ (Pa.tail δ le 0) l) ∈ M

variable (S n) in
structure Inv : Prop where
  imp : Pa.Imports
  large : S.Polar
  out : ∀ {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {δ : S.Tor (n + 1) →ₜ* Γ}, IsPar δ → ∃ M, Gens Pa δ e M ∧
    ∀ {R : Type} [CommRing R] [IsCNL R] [FFinite p R] {x : Pt O Γ R} {z}, IsStalk p x (residue R) → IsAdaptedInitialPoint Pa δ z x → Pol δ z → ∃ 𝔞 v,
      OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 1)) ∧ OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) 𝔞 v ∧
      IsCyc S (x.pull δ) 𝔞 ∧ ∀ f a, (f, a) ∈ M → v f - x a ∈ 𝔞 ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map (x.pull δ)
end

variable {δ : S.Tor (n + 1) →ₜ* Γ} {e : ℕ → Bool} {z z' : List (S.LevelClassGroup → Iwasawa O Γ)} {x : Pt O Γ R}

theorem lower_refl : lower (le_refl S) = .id _ := ContinuousMonoidHom.ext fun g => by rw [← S.toCl_out g, Fld.Lev.Sd.lower_toCl]; rfl

theorem tail_top : Pa.tail δ le_rfl (n + 1) = 1 := Finset.prod_eq_one fun i h => absurd (Finset.mem_filter.1 h).2 i.2.not_ge

theorem tail_last : Pa.tail δ le_rfl n = shift (δ.comp (S.glob (Fin.last n))) (Pa.katz S) := by
  rw [Patched.tail, Finset.prod_filter, Fintype.prod_eq_single (Fin.last n) fun i h => if_neg (Fin.val_lt_last h).not_ge, lower_refl]
  exact if_pos le_rfl

theorem tail_zero (le : S ≤ T) :
    Pa.tail δ le 0 = shift ((δ.comp (S.glob (Fin.last n))).comp (lower le)) (Pa.katz T) * Pa.tail (δ.comp (S.trunc n)) le 0 := by
  have (i : Fin n) : (δ.comp (S.trunc n)).comp (S.glob i) = δ.comp (S.glob i.castSucc) := ContinuousMonoidHom.ext fun g => congrArg δ (trunc_emb ..)
  simp only [Patched.tail, zero_le, Finset.filter_true, Fin.prod_univ_castSucc, this]; exact mul_comm _ _

theorem on_append (z z' : List (T.LevelClassGroup → Iwasawa O Γ)) : Pa.on δ e (z ++ z') = Pa.on δ e z * Pa.on δ e z' := by
  simp only [Patched.on, Chains.word, List.map_append, List.prod_append]

theorem on_cons (l) (z : List (T.LevelClassGroup → Iwasawa O Γ)) : Pa.on δ e (l :: z) = End.of ((Pa.ch δ).Z _ T l) * Pa.on δ e z := rfl

theorem basic (H : Pa.Imports) (hS : S.Ample) (δ : S.Tor (n + 1) →ₜ* Γ) (e) : Pa.Basic δ (S.ends e _) := (H.ample hS Γ).basic δ _ (isSupport_ends e)

theorem exists_lift (H : Pa.Imports) (hS : S.Ample) (δ : S.Tor (n + 1) →ₜ* Γ) (e) {Γ' : Type} [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ']
    (φ : Γ →ₜ* Γ') (δ') (h : δ' = φ.comp δ) : ∃ L : OperatorCalculus.Lift (push O φ).toRingHom ((Pa.ch δ).Y (S.ends e _)) ((Pa.ch δ').Y (S.ends e _)),
      (∀ z : List (S.LevelClassGroup → _), (∀ l ∈ z, IsLetter l) → L.map (Pa.on δ e z) = Pa.on δ' e (z.map (push O φ ∘ ·))) ∧
      (∀ T ≥ S, ∀ l, IsLetter l → L.map ((Pa.ch δ).Z _ T l) = (Pa.ch δ').Z _ T (push O φ ∘ l)) ∧
      ∀ w ∉ S, ∀ k, L.map ((Pa.ch δ).hecke _ (F.prime w) k) = (Pa.ch δ').hecke _ (F.prime w) k := by
  obtain ⟨L, a, b⟩ := (basic H hS δ e).ext φ δ' h
  refine ⟨L, fun z hz => ?_, a, b⟩
  simp only [Patched.on, Chains.word, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun l hl => a S le_rfl l (hz l hl))

theorem ad_map [IsLocalRing R] [IsLocalRing R'] (g : R →+* R') [IsLocalHom g] : IsAdaptedInitialPoint Pa δ z (x.map g) ↔ IsAdaptedInitialPoint Pa δ z x := by
  constructor <;> exact fun ⟨a, b, c⟩ => ⟨a, by simpa only [Pt.map_pull, Pt.centre_map] using b, by simpa only [Pt.centre_map] using c⟩

theorem ad_of_word [IsLocalRing R] (h : Pa.IsSeedWord δ x.centre z) : IsAdaptedInitialPoint Pa δ z x :=
  ⟨h.par, h.seed, h.letter, h.unit, fun i => (h.polar i).imp fun _ k => ⟨k.1, k.2.1, fun j hj => Ideal.map_le_iff_le_comap.2 h.seed.eis_le (k.2.2 j hj)⟩⟩

theorem IsAdaptedInitialPoint.push [IsLocalRing R] {z} (h : IsAdaptedInitialPoint Pa (.id _) z (x.pull δ)) (par : IsPar δ) : IsAdaptedInitialPoint Pa δ (z.map (push O δ ∘ ·)) x :=
  ⟨par, by simpa only [Pt.pull_id] using h.seed, h.ad.map δ le_rfl le_rfl⟩

theorem par_id : IsPar (.id (S.Tor N)) := ⟨.id _, fun _ => rfl⟩

theorem comap_id (𝔰 : Ideal (Iwasawa O Γ)) : 𝔰.comap (push O (.id Γ)) = 𝔰 := Ideal.ext fun a => by rw [Ideal.mem_comap, push_id]

theorem seedWord_spec (H : Pa.Imports) (hS : S.Polar) {𝔰 : Ideal (S.𝔸 O (n + 1))} (h : S.IsSeedPt 𝔰) : Pa.IsSeedWord (.id _) 𝔰 (Pa.seedWord 𝔰) :=
  have := h.prime
  Classical.epsilon_spec (H.exists_seedWord hS.1 hS.2 par_id (by rwa [comap_id]))

theorem exists_pol (H : Pa.Imports) (hS : S.Ample) {𝔟 𝔰} (h : Pa.IsAdapted δ 𝔟 𝔰 z) (hp : (p : Iwasawa O Γ) ∈ 𝔟) (le : 𝔟 ≤ 𝔰) :
    ∃ z', Pa.IsAdapted δ 𝔟 𝔰 z' ∧ Pol δ z' ∧ ∀ e i, OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy 𝔟 0 (Pa.on δ e z' - Pa.on δ e z : End _) i := by
  obtain ⟨_, m, k⟩ := h.polar (Fin.last n)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 m
  have ll := h.letter l hl
  rw [Fin.val_last, tail_top, ll.conv_one] at k
  obtain ⟨l', k', c⟩ := k.exists_congr hp
  clear k
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hl
  have mem {u l} (l') (h : u ∈ s ++ l :: t) : u = l ∨ u ∈ s ++ l' :: t := by
    simp only [List.mem_append, List.mem_cons] at h ⊢; rcases h with h | h | h <;> simp [h]
  refine ⟨s ++ l' :: t, ⟨fun u hu => ?_, fun u hu => ?_, fun i => ?_⟩, ⟨l', by simp, k'⟩, fun e i => ?_⟩
  · exact (mem l hu).elim (· ▸ k'.1) (h.letter u)
  · exact (mem l hu).elim (· ▸ fun q => h.unit l hl ((integ_mem_iff ll k'.1 (fun g => le (c g)) _).2 q)) (h.unit u)
  · obtain ⟨_, m, k⟩ := h.polar i
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
    rcases mem l' hu with rfl | hu
    · refine ⟨_, List.mem_map_of_mem (a := l') (by simp), k'.1.conv _, fun j hj => ?_⟩
      rw [k'.1.integ_conv, ← integ_mem_iff ll k'.1 c, ← ll.integ_conv]; exact k.2 j hj
    · exact ⟨_, List.mem_map_of_mem hu, k⟩
  · rw [on_append, on_append, on_cons, on_cons, ← mul_sub, ← sub_mul]
    refine .post (.pre (.hasRankModIdealHomotopy_of_rankModIdeal (.of_mem ?_)) _) _
    exact OperatorCalculus.Mod.Sm.map (H.Z_sub_mem (δ := δ) hS (isSupport_ends e) le_rfl k'.1 ll fun g => sub_mem_comm_iff.1 (c g))
      ⟨⟨fun f => f.f i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem IsAdaptedInitialPoint.exists_pol [IsLocalRing R] (h : IsAdaptedInitialPoint Pa δ z x) (H : Pa.Imports) (hS : S.Ample) :
    ∃ z', IsAdaptedInitialPoint Pa δ z' x ∧ Pol δ z' ∧ ∀ e, OperatorCalculus.Null ((residue R).comp x) (Pa.on δ e z' - Pa.on δ e z : End _) := by
  obtain ⟨z', a, b, c⟩ := Sd.exists_pol H hS h.ad (map_natCast (Iwasawa.push O δ) p ▸ h.seed.eis_le p_mem_eis) le_rfl
  exact ⟨z', ⟨h.1, h.2, a⟩, b, fun e i => ((c e i).le fun _ m => (residue_eq_zero_iff _).2 m).rankAt⟩

theorem Gens.word [IsLocalRing R] {M} (g : Gens Pa δ e M) (h : IsAdaptedInitialPoint Pa δ z x) : ∃ a, (Pa.on δ e z, a) ∈ M ∧ IsUnit (x a) := by
  obtain ⟨c, k⟩ := g S le_rfl
  refine ⟨_, pair_prod z fun l hl => k l (h.ad.letter l hl), ?_⟩
  rw [map_list_prod, List.map_map]
  refine List.prod_isUnit (List.forall_mem_map.2 fun l hl => ?_)
  rw [Function.comp_apply, Algebra.smul_def, map_mul]
  exact ((c.isUnit.map _).map _).mul (not_not.1 (h.ad.unit l hl))

theorem isPatch (h : PEtale p x) : IsPatch p (x.toMonoidHom.comp (of O (G := Γ))) :=
  have : FFinite p O := Sheet.isFFinite_coef ..
  (IsPatch.iwasawa (Γ := Γ) (Sheet.etale_coef O)).comp h

theorem isCohenMacaulay_of_isStalk [IsCNL R] [FFinite p R] (st : IsStalk p x (residue R)) (h : S.IsSeedPt (x.pull δ).centre) : IsCM R :=
  (LocalRingTheory.Tower.flat_cm (ι := .id R) (i := .id Γ) ⟨isPatch st.etale, isPatch st.etale, fun _ => rfl, map_natCast (x.pull δ) p ▸ h.eis_le p_mem_eis⟩
    (.id Γ) fun _ => rfl).2

theorem hat_eq [IsCNL R] {D : Ends E O} {y : Pt O (S.Tor N) R} (s : S.IsSeedPt y.centre) {J : Ideal R}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q], D.T e (y.map q) = J.map q) : D.hat e y = J := by
  have on (K : Ideal R) [IsArtinianRing (R ⧸ K)] [IsLocalRing (R ⧸ K)] : D.IsPointOfLocus e (y.map (Ideal.Quotient.mk K)) ↔ J ≤ K := by
    have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := K))
    refine Iff.trans ⟨(·.2), (⟨AdicCompletionLimits.nil_map s _, ·⟩)⟩ ?_
    rw [h, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  refine le_antisymm (fun a ha => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_) (le_sInf fun K ⟨_, _, k⟩ => (on K).1 k)
  have := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top q)
  have l := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := RingHom.ker q))
  have : IsArtinianRing (R ⧸ RingHom.ker q) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 <| (isNilpotent_of_le_maximalIdeal (map_maximalIdeal_le q)).imp fun k e => by
    rwa [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker,
      Ideal.mk_ker, ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
  exact Ideal.mem_sInf.1 ha (I := RingHom.ker q) ⟨this, l, (on _).2 le⟩

namespace Inv
variable (I : Inv S n Pa e)
include I

theorem exists_defines [IsCNL R] (h : IsAdaptedInitialPoint Pa δ z x) : ∃ 𝔞 v, OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) 𝔞 v ∧ 𝔞 ≠ ⊤ ∧
    (x.Flat → OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 1)) ∧ (IsCM R → IsCyc S (x.pull δ) 𝔞)) := by
  obtain ⟨B, _, _, _, u, g, st, _, fl, rfl⟩ := exists_stalk p x
  have hu := (ad_map (x := u) g).1 h
  obtain ⟨z', a, pol, c⟩ := hu.exists_pol I.imp I.large.1
  obtain ⟨M, -, k⟩ := I.out h.par
  obtain ⟨𝔞, v, o, d, cy, -⟩ := k st a pol
  obtain ⟨o, v, d, -⟩ := o.congr d (c e)
  have ne : 𝔞.map g ≠ ⊤ := ((Ideal.map_mono (le_maximalIdeal cy.ne)).trans_lt (map_maximalIdeal_lt_top g)).ne
  have := isCohenMacaulay_of_isStalk st hu.seed
  have := (Near.of_complete hu.seed).pComplete
  refine ⟨_, _, d.map g (n := 1) ((pow_one _).trans_le (map_maximalIdeal_le g)), ne, fun f => ⟨?_, fun _ => cy.map (fl f) ne⟩⟩
  obtain ⟨L, hL⟩ := OperatorCalculus.Lift.exists_of_iso (.refl ((Pa.ch δ).Y (S.ends e _)))
  have := o.baseChange L (x' := g.comp u) rfl (fl f) (by rw [maximalIdeal_comap]; exact o.cuts.riesz)
  rwa [hL] at this

theorem art [IsLocalRing R] [IsArtinianRing R] (h : IsAdaptedInitialPoint Pa δ z x) :
    OperatorCalculus.Cuts x (Pa.on δ e z) (topDeg F (n + 1)) ∧ OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) ≠ ⊤ := by
  have := isCompleteNoetherianLocal_mk R
  obtain ⟨𝔞, v, d, ne, -⟩ := I.exists_defines h
  obtain ⟨a, b, -⟩ := cuts_ideal_val_comp_of_isArtinianRing d (.id R)
  exact ⟨a, (b.trans (Ideal.map_id _)).trans_ne ne⟩

theorem cuts {𝔰} (h : Pa.IsSeedWord δ 𝔰 z) (nil : IsNilpotent ((S.eis O _).map (x.pull δ))) (un : ∀ a ∉ 𝔰, IsUnit (x a)) :
    OperatorCalculus.Cuts x (Pa.on δ e z) (topDeg F (n + 1)) := by
  have := h.prime
  let 𝔦 := (S.eis O _).map (push O δ)
  obtain ⟨L, _, _, _, u, g, c, rfl⟩ : ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L) (_ : IsNoetherianRing L) (u : Pt O Γ L) (g : L →+* R),
      u.centre = 𝔰 ∧ g.comp u = x := ⟨Localization.AtPrime 𝔰, _, inferInstance, inferInstance, algebraMap _ _, _,
    IsLocalization.AtPrime.under_maximalIdeal _ 𝔰, IsLocalization.lift_comp (M := 𝔰.primeCompl) fun a => un a a.2⟩
  obtain ⟨C, _, _, _, q, _, -, k⟩ := AdicCompletionLimits.exists_quot (J := 𝔦.map u) (Ideal.map_le_iff_le_comap.2 ((Ideal.map_le_iff_le_comap.2 h.seed.eis_le).trans c.ge))
  subst c
  refine (OperatorCalculus.Cuts.of_residue (x := u.map q) (I.art ((ad_map (residue C)).2 ((ad_map q).2 (ad_of_word h)))).1
    (I.imp.riesz h.full h.par h.toIsAdapted le_rfl e (fun a ha => ⟨1, (pow_one _).trans (k.ge (Ideal.mem_map_of_mem u ha))⟩)
      fun a ha => (not_not.1 ha).map q)).of_ker (fun a ha => nil.imp fun m e => e.le (Ideal.pow_mem_pow ?_ m)) fun a ha => (ha.of_map q).map g
  rw [← AdicCompletionLimits.map_pull, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem g (k.le ha)

theorem eig_of_le (par : IsPar δ) : ∃ M, Gens Pa δ e M ∧ ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] {x : Pt O Γ R} {z},
    IsAdaptedInitialPoint Pa δ z x → (∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker (x.pull δ)) →
    (∀ z', IsAdaptedInitialPoint Pa δ z' x → OperatorCalculus.ideal x (Pa.on δ e z') (topDeg F (n + 1)) ≤ OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1))) →
    ∀ f a, (f, a) ∈ M → OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) f (x a) := by
  obtain ⟨M, G, k⟩ := I.out par
  refine ⟨M, G, fun {R _ _ _ x z} h iu le f a hf => ?_⟩
  obtain ⟨z', h', pol, -⟩ := h.exists_pol I.imp I.large.1
  obtain ⟨c, hc, un⟩ := G.word h
  refine val_transfer (I.art h).1 (le z' h') (fun f a hf => ?_) hc un hf
  have := isCompleteNoetherianLocal_mk R
  obtain ⟨B, _, _, _, u, g, st, _, -, rfl⟩ := exists_stalk p x
  obtain ⟨𝔞, v, -, d, -, m⟩ := k st ((ad_map (x := u) g).1 h') pol
  obtain ⟨-, i, w⟩ := cuts_ideal_val_comp_of_isArtinianRing d g
  have := Ideal.mem_map_of_mem g (m f a hf)
  rw [Ideal.map_sup, Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker (g.comp (Pt.pull u δ))).2 (iSup_le iu), sup_bot_eq, ← i, map_sub] at this
  exact (w f).iff.2 this

section
variable [IsLocalRing R] (h : IsAdaptedInitialPoint Pa δ z x) (c : OperatorCalculus.Cuts x (Pa.on δ e z) (topDeg F (n + 1)))
include h c

theorem ne_top : OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) ≠ ⊤ := fun t =>
  (I.art ((ad_map (residue R)).2 h)).2 ((c.ideal_map _).trans (by rw [t, Ideal.map_top]))

theorem unit (h' : IsAdaptedInitialPoint Pa δ z' x) (m : ℕ) : ∃ r, IsUnit r ∧ OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) (Pa.on δ e z' ^ m) r := by
  obtain ⟨M, G, k⟩ := I.eig_of_le h.par
  obtain ⟨a, ha, u⟩ := G.word ((ad_map (residue R)).2 h')
  exact exists_unit c (I.ne_top h c) (k ((ad_map (residue R)).2 h) (fun i a ha => (residue_eq_zero_iff _).2 (h.seed.eis_le (IU_le_eis_ideal i ha)))
    (fun _ k => ((Ideal.eq_bot_or_top _).resolve_right (I.art k).2).trans_le bot_le) _ _ (pair_pow ha m)) (by rw [map_pow]; exact (u.pow m).ne_zero)

theorem ideal_congr (h' : IsAdaptedInitialPoint Pa δ z' x) (c' : OperatorCalculus.Cuts x (Pa.on δ e z') (topDeg F (n + 1))) :
    OperatorCalculus.ideal x (Pa.on δ e z') (topDeg F (n + 1)) = OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) := by
  obtain ⟨m, s⟩ := c'.riesz (topDeg F (n + 1))
  obtain ⟨r, u, v⟩ := I.unit h c h' m
  exact c.ideal_eq (a := 𝟙 _) (b := 𝟙 _) c' s v u (I.ne_top h c)

omit h c in
theorem cuts_seed {y : Pt O (S.Tor (n + 1)) R} (nil : S.Nil y) : OperatorCalculus.Cuts y (Pa.on (.id _) e (Pa.seedWord y.centre)) (topDeg F (n + 1)) :=
  I.cuts (seedWord_spec I.imp I.large nil.seed) (nil.nil.imp fun k h => by
    rwa [Pt.pull_id, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]) fun _ => not_not.1

theorem ideal_eq (nil : S.Nil (x.pull δ)) : OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) = Pa.toEnds.T e (x.pull δ) := by
  have w := seedWord_spec I.imp I.large nil.seed
  obtain ⟨L, k, -⟩ := exists_lift I.imp I.large.1 (.id _) e δ δ rfl
  have c₀ := I.cuts_seed nil
  have c' := L.cuts (x := x) c₀
  have i := OperatorCalculus.Cuts.ideal_lift (x := x) L c₀
  rw [k _ w.letter] at c' i
  exact (I.ideal_congr h c ((ad_of_word w).push h.par) c').symm.trans i
end

theorem eig (par : IsPar δ) : ∃ M, Gens Pa δ e M ∧ ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] {x : Pt O Γ R} {z},
    IsAdaptedInitialPoint Pa δ z x → (∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker (x.pull δ)) → ∀ f a, (f, a) ∈ M → OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) f (x a) := by
  obtain ⟨M, G, k⟩ := I.eig_of_le par
  exact ⟨M, G, fun h iu => k h iu fun _ h' => (I.ideal_congr h (I.art h).1 h' (I.art h').1).le⟩

theorem value_sub_eigenvalue_mem (par : IsPar δ) : ∃ M, Gens Pa δ e M ∧ ∀ {R : Type} [CommRing R] [IsCNL R] {x : Pt O Γ R} {z 𝔞 v}, IsAdaptedInitialPoint Pa δ z x →
    OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) 𝔞 v → ∀ f a, (f, a) ∈ M → v f - x a ∈ 𝔞 ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map (x.pull δ) := by
  obtain ⟨M, G, k⟩ := I.eig par
  refine ⟨M, G, fun h d f a hf => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_⟩
  rw [sup_le_iff, Ideal.map_le_iff_le_comap, iSup_le_iff] at le
  obtain ⟨-, i, w⟩ := cuts_ideal_val_comp_of_isArtinianRing d q
  rw [map_sub, sub_eq_zero]
  exact val_unique (w f) (k ((ad_map q).2 h) le.2 f a hf) (i.trans ((Ideal.map_eq_bot_iff_le_ker _).2 le.1))

variable [IsCNL R]

theorem hat_eq (h : IsAdaptedInitialPoint Pa δ z x) {𝔞 v} (d : OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) 𝔞 v) : Pa.toEnds.hat e (x.pull δ) = 𝔞 :=
  Sd.hat_eq h.seed fun _ _ _ _ q _ => have k := (ad_map q).2 h; (I.ideal_eq k (I.art k).1 (AdicCompletionLimits.nil_of_isArtinianRing k.seed)).symm.trans (cuts_ideal_val_comp_of_isArtinianRing d q).2.1

theorem defines (h : IsAdaptedInitialPoint Pa δ z x) : ∃ v, OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) (Pa.toEnds.hat e (x.pull δ)) v := by
  obtain ⟨𝔞, v, d, -⟩ := I.exists_defines h
  exact ⟨v, by rwa [I.hat_eq h d]⟩

theorem oneModule (h : IsAdaptedInitialPoint Pa δ z x) (fl : x.Flat) : OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 1)) := by
  obtain ⟨_, _, -, -, k⟩ := I.exists_defines h
  exact (k fl).1

variable {y : Pt O (S.Tor (n + 1)) R} (s : S.IsSeedPt y.centre)
include s

theorem isCyc [IsCM R] (fl : y.Flat) : IsCyc S y (Pa.toEnds.hat e y) := by
  have h := ad_of_word (seedWord_spec I.imp I.large s)
  obtain ⟨𝔞, v, d, -, k⟩ := I.exists_defines h
  simpa only [← I.hat_eq h d, Pt.pull_id] using (k fl).2 ‹_›

theorem hat_map [IsCNL R'] (g : R →+* R') [IsLocalHom g] : Pa.toEnds.hat e (y.map g) = (Pa.toEnds.hat e y).map g := by
  have h := ad_of_word (seedWord_spec I.imp I.large s)
  obtain ⟨v, d⟩ := I.defines h
  simpa only [Pt.pull_id] using I.hat_eq ((ad_map g).2 h) (d.map g (n := 1) ((pow_one _).trans_le (map_maximalIdeal_le g)))

theorem T_map [IsLocalRing R'] [IsArtinianRing R'] (g : R →+* R') [IsLocalHom g] : Pa.toEnds.T e (y.map g) = (Pa.toEnds.hat e y).map g := by
  have h := ad_of_word (seedWord_spec I.imp I.large s)
  have k := (ad_map g).2 h
  obtain ⟨v, d⟩ := I.defines h
  simpa only [Pt.pull_id] using (I.ideal_eq k (I.art k).1 (AdicCompletionLimits.nil_of_isArtinianRing k.seed)).symm.trans (cuts_ideal_val_comp_of_isArtinianRing d g).2.1

end Inv
end ArtinAllFields.CyclicPatchedModules.Sd
