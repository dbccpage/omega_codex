import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPoint
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Completion
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Boundary
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Smooth
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.ColonIdeals
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.InitialPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ColonsAlongFlatMaps
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.Fld.Lev

theorem ideal_map_comap {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime] (K₀ : Ideal (Localization.AtPrime P)) (K : Ideal (Localization.AtPrime P ⧸ K₀)) :
    (K.comap ((Ideal.Quotient.mk K₀).comp (algebraMap A _))).map ((Ideal.Quotient.mk K₀).comp (algebraMap A _)) = K := by
  rw [← Ideal.comap_comap, ← Ideal.map_map, IsLocalization.map_comap P.primeCompl, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

section Ultra
variable {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]

theorem ultra_comp {P : Ideal A} {P' : Ideal A'} (α : A →+* A') (e : P'.comap α = P) {y : (ℕ → A') →+* R} (h : IsUltra P' y) :
    IsUltra P (y.comp (α.compLeft ℕ)) := by
  obtain ⟨hp', g, hg⟩ := h
  have hp : P.IsPrime := e ▸ Ideal.comap_isPrime α P'
  let l := Localization.localRingHom P P' α e.symm
  have le (a : ℕ → Localization.AtPrime P) (h : UltraRing.mk a = 0) : UltraRing.mk (fun m => l (a m)) = 0 := by
    rw [UltraRing.mk_eq_zero] at h ⊢
    exact fun n => (h n).mono fun m hm =>
      Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => by
        rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]; exact fun hu => (mem_nonunits_iff.1 ((mem_maximalIdeal x).1 hx)) (isUnit_of_map_unit l x hu)) n (Ideal.map_pow l _ n ▸ Ideal.mem_map_of_mem l hm)
  let L : UltraRing (Localization.AtPrime P) →+* UltraRing (Localization.AtPrime P') :=
    RingHom.liftOfSurjective _ UltraRing.mk_surjective ⟨UltraRing.mk.comp (l.compLeft ℕ), fun a ha => le a ha⟩
  refine ⟨hp, g.comp L, RingHom.ext fun a => ?_⟩
  rw [hg]
  have eL (b : ℕ → Localization.AtPrime P) : L (UltraRing.mk b) = UltraRing.mk (fun m => l (b m)) :=
    RingHom.liftOfSurjective_comp_apply _ _ _ b
  change g _ = g (L (UltraRing.mk _))
  rw [eL]
  exact congrArg g (congrArg UltraRing.mk (funext fun m => (Localization.localRingHom_to_map P P' α e.symm (a m)).symm))

theorem ultra_map {R' : Type} [CommRing R'] {P : Ideal A} {y : (ℕ → A) →+* R} (h : IsUltra P y) (g : R →+* R') : IsUltra P (g.comp y) :=
  let ⟨hp, g', hg⟩ := h; ⟨hp, g.comp g', by rw [hg, RingHom.comp_assoc]⟩

end Ultra

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : EisensteinContinuation₃.Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem head_eq {N : ℕ} : EisensteinContinuation₃.head S N N = .id (S.Tor N) := ContinuousMonoidHom.ext fun t => funext fun i => dif_pos i.2

variable (σ) in
abbrev GenericPointIdeal : Ideal σ.B := (eisFrom S (n + 2) O (j.1 + 1)).map σ.δ

variable (σ) in
abbrev bdB : Ideal σ.B := (bdryAll S O (n + 2)).map σ.δ

theorem map_Jb_eq (a : At Pa σ 𝔤 c) : (GenericPointIdeal σ).map a.f = a.𝔧 := Ideal.map_map _ _

theorem mem_X (a : At Pa σ 𝔤 c) (r : a.R) :
    r ∈ a.X (n + 2) ↔ ∃ k : ℕ, ∀ β ∈ bdB σ ^ k, a.f β * r ∈ a.T₀ (fun _ => true) (n + 2) := by
  have e : a.bdry (n + 2) = (bdB σ).map a.f := by
    rw [At.bdry, Ideal.map_map, head_eq, Pt.pull_id]; rfl
  have dir : Directed (· ≤ ·) fun m : ℕ => (a.T₀ (fun _ => true) (n + 2)).colon ((a.bdry (n + 2) ^ m : Ideal a.R) : Set a.R) :=
    Monotone.directed_le fun i k ik => Submodule.colon_mono le_rfl fun x hx => Ideal.pow_le_pow_right ik hx
  rw [At.X, ArtinAllFields.CyclicPatchedModules.sat, Submodule.mem_iSup_of_directed _ dir]
  refine exists_congr fun k => ⟨fun h β hβ => ?_, fun h => Submodule.mem_colon.2 fun x hx => ?_⟩
  · rw [mul_comm]
    refine Submodule.mem_colon.1 h _ ?_
    rw [e, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hβ
  · rw [e, ← Ideal.map_pow] at hx
    rw [smul_eq_mul, mul_comm]
    refine (Submodule.span_le (p := (a.T₀ (fun _ => true) (n + 2)).colon ({r} : Set a.R))).2 ?_ hx |> Submodule.mem_colon_singleton.1
    rintro _ ⟨β, hβ, rfl⟩
    exact Submodule.mem_colon_singleton.2 (h β hβ)

theorem seed_𝔪 (s : σ.Seed) : s.𝔪 = (GenericPointIdeal σ).map s.φ := by
  have e : GenericPointIdeal σ = Ideal.span {(p : σ.B)} ⊔ (σ.I ⊔ σ.subsequentParameterIdeal) := by
    simp only [GenericPointIdeal, EisensteinContinuation₃.Spot.I, EisensteinContinuation₃.Spot.subsequentParameterIdeal, eisFrom, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    congr 1
    rw [← Ideal.map_sup]
    congr 1
    refine le_antisymm (iSup₂_le fun i hi => ?_) (sup_le (le_iSup₂_of_le j.succ le_rfl le_rfl) (iSup₂_le fun i hi => le_iSup₂_of_le i (Nat.le_of_lt hi) le_rfl))
    rcases eq_or_lt_of_le (show j.succ ≤ i from hi) with rfl | lt
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le i lt le_rfl)
  rw [EisensteinContinuation₃.Spot.Seed.𝔪, e, Ideal.map_sup, ← s.ker, ← map_natCast s.ρ, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ s.onto, Ideal.map_span, Set.image_singleton, map_natCast]

theorem seed_comap (s : σ.Seed) : s.𝔪.comap s.φ = s.𝔢.comap σ.π := by
  rw [EisensteinContinuation₃.Spot.Seed.𝔪, EisensteinContinuation₃.Spot.Seed.𝔢, Ideal.comap_comap, Ideal.comap_comap, show s.ρ.comp s.φ = s.ψ.comp σ.π from RingHom.ext s.comm]

theorem seed_primary (P : Th.ComplexesTheorems) (s : σ.Seed) :
    s.𝔪.IsPrime ∧ ∀ (m : ℕ) (y x : s.X), y ∉ s.𝔪 → y * x ∈ s.𝔪 ^ m → x ∈ s.𝔪 ^ m := by
  choose a _ ha using s.sheet.on.near.seed.exists_isT σ.large
  obtain ⟨-, ker, co⟩ := EisensteinContinuation₃.Sh.seed_frame P s (ha _) (Fintype.equivFin _).symm (fun _ => ha _) rfl
  obtain ⟨m, rfl⟩ : ∃ m, m = s.𝔪 := ⟨_, rfl⟩
  have e : EisensteinContinuation₃.ideal (Sum.elim ![(p : s.X)] (Matrix.vecCons (s.φ (σ.u j.succ (a j.succ))) (s.φ ∘ fun i =>
      σ.u ((Fintype.equivFin (Set.Ioi j)).symm i).1.succ (a ((Fintype.equivFin (Set.Ioi j)).symm i).1.succ)))) = s.𝔪 := by
    rw [EisensteinContinuation₃.ideal, Set.Sum.elim_range, Ideal.span_union]
    change Ideal.span (Set.range ![(p : s.X)]) ⊔ EisensteinContinuation₃.ideal _ = _
    rw [← ker, EisensteinContinuation₃.Spot.Seed.𝔪, ← map_natCast s.ρ, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective' _ s.onto]
    simp
  have fr := co.isFrame
  rw [← e]
  exact ⟨fr.prime, fun m y x hy h => fr.mem_of_mul_mem hy h⟩

theorem mem_sheet_all {R : Type} [CommRing R] [IsLocalRing R] (P : Th.UpTo S) {x : Pt O (S.Tor (n + 1)) R} (h : S.IsChart x) (r : R) :
    r ∈ Th.sheet x ↔ ∃ k : ℕ, ∀ b ∈ bdryAll S O (n + 1) ^ k, x b * r ∈ Th.T x ⊔ (tors O _).map x := by
  have := h.noetherian
  have := h.isFFinite
  have : WellFoundedLT (PrimeSpectrum (S.𝔸 O (n + 1))) := StrictMono.wellFoundedLT (f := fun 𝔭 => 𝔭.1.height) fun a b l => by
    have l : a.1 < b.1 := l
    first | exact Ideal.height_strict_mono_of_is_prime l | exact Ideal.height_strict_mono_of_isPrime l
  have nl : ¬ bdryAll S O _ ≤ (Th.sheet x ⊔ Ideal.span {(p : R)}).comap x := fun k => by
    obtain ⟨I, a, b⟩ := (bdryAll_le_iff ((P.isPrime h).2.2.comap x)).1 k
    obtain ⟨𝔱, le, m⟩ := exists_minimal_le_of_wellFoundedLT (fun 𝔱 : PrimeSpectrum (S.𝔸 O (n + 1)) => S.IsSeedPt 𝔱.1) ⟨_, h.near.seed.prime⟩ h.near.seed
    exact P.not_famIdeal_le h m.1 le (BaseChange₃.general_regular P.large ⟨m.1, fun 𝔲 s l => m.2 (y := ⟨𝔲, s.prime⟩) s l⟩) a (Ideal.map_le_iff_le_comap.2 b)
  have m := (P.atLevel n).mem_sheet x h.near h.flat
  have pr := (P.isPrime h).1
  obtain ⟨b, hb, nb⟩ := SetLike.not_le_iff_exists.1 nl
  obtain ⟨w, hw⟩ := CyclicPatchedModules.LevelRaising.exists_mem S
  exact ⟨fun hr => ((m r).1 hr).imp fun k e b hb => e b (Ideal.pow_right_mono (bdryAll_le ⟨_, S.prime_mem_primes.2 hw⟩) k hb),
    fun ⟨k, e⟩ => (pr.mem_or_mem ((m _).2 ⟨0, fun _ _ => Ideal.mul_mem_left _ _ (e _ (Ideal.pow_mem_pow hb k))⟩)).resolve_left
      fun l => nb (Ideal.mem_sup_left (pr.mem_of_pow_mem k (by rwa [← map_pow])))⟩

theorem ultra_head (a : At Pa σ 𝔤 c) :
    IsUltra (σ.δ.pull (EisensteinContinuation₃.head S (j.1 + 1) _)).centre (movedPointPullback a.y (EisensteinContinuation₃.head S (j.1 + 1) (n + 2))) :=
  ultra_comp (push O (EisensteinContinuation₃.head S (j.1 + 1) (n + 2))).toRingHom rfl a.ultra

def fam (a : At Pa σ 𝔤 c) (w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))) (P : Ideal σ.B) [P.IsPrime] : ℕ → Ideal σ.B
  | 0 => ⊤
  | M + 1 =>
    let ψ : σ.B →+* Localization.AtPrime P ⧸ (GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)) :=
      (Ideal.Quotient.mk _).comp (algebraMap σ.B _)
    (OperatorCalculus.ideal (ψ.comp a.y) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) ⊔ ((tors O _).map σ.δ).map ψ).comap ψ

variable (H : IsReal Pa Th)
include H

theorem cuts_loc (a : At Pa σ 𝔤 c) {R : Type} [CommRing R] [IsLocalRing R] (f : σ.B →+* R)
    (good : Pa.IsGoodPt a.z (fun _ => true) (.id _) (f.comp a.y)) {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))}
    (hw : Pa.IsMoveWord a.z (fun _ => true) (.id _) (f.comp a.y) w) (P : Ideal σ.B) [P.IsPrime] (cen : (maximalIdeal R).comap f = P)
    (M : ℕ) :
    OperatorCalculus.Cuts (((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)))).comp (algebraMap σ.B _)).comp a.y)
      (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) := by
  subst cen
  have le : GenericPointIdeal σ ≤ (maximalIdeal R).comap f := Ideal.map_le_iff_le_comap.2 (good.global.trans_eq (by
    rw [Pt.pull_id, ← a.base_eq]; rfl))
  set K := (GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime ((maximalIdeal R).comap f)))
  set G := (GenericPointIdeal σ ^ (M + 1)).map f
  have leR : G ≤ maximalIdeal R := Ideal.map_le_iff_le_comap.2 ((Ideal.pow_le_self M.succ_ne_zero).trans le)
  have leC : K ≤ maximalIdeal (Localization.AtPrime ((maximalIdeal R).comap f)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono ((Ideal.pow_le_self M.succ_ne_zero).trans le)
  haveI := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top leR)
  haveI := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top leC)
  haveI : IsLocalRing (R ⧸ G) := .of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : IsLocalRing (Localization.AtPrime ((maximalIdeal R).comap f) ⧸ K) := .of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : FFinite p σ.B := .of_completeNoetherianLocal p σ.B
  let l : Localization.AtPrime ((maximalIdeal R).comap f) →+* R := IsLocalization.lift (M := ((maximalIdeal R).comap f).primeCompl)
    (g := f) fun y => not_not.1 y.2
  have hl : l.comp (algebraMap σ.B _) = f := IsLocalization.lift_comp _
  let g : Localization.AtPrime ((maximalIdeal R).comap f) ⧸ K →+* R ⧸ G := Ideal.quotientMap G l (Ideal.map_le_iff_le_comap.1 (by
    rw [Ideal.map_map, hl]))
  set ψ := (Ideal.Quotient.mk K).comp (algebraMap σ.B _)
  have hg : g.comp ψ = (Ideal.Quotient.mk G).comp f := RingHom.ext fun b => by
    simp [g, ψ, ← hl]
  haveI : IsLocalHom g := ⟨fun x hx => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj ((maximalIdeal R).comap f).primeCompl x
    by_contra hu
    have hx' : x ∈ maximalIdeal _ := fun u => hu (u.map _)
    have hb : f b ∈ maximalIdeal R := by
      have : algebraMap σ.B (Localization.AtPrime ((maximalIdeal R).comap f)) b ∈ maximalIdeal _ := e ▸ Ideal.mul_mem_right _ _ hx'
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ ((maximalIdeal R).comap f) b).1 this
    haveI : IsLocalHom (Ideal.Quotient.mk G) := .of_surjective _ Ideal.Quotient.mk_surjective
    have : IsUnit (l x) := isUnit_of_map_unit (Ideal.Quotient.mk G) _ (by simpa [g] using hx)
    exact hb (by rw [← hl, RingHom.comp_apply, ← e, map_mul]; exact this.mul ((IsLocalization.map_units _ s).map l))⟩
  haveI : IsLocalHom (Ideal.Quotient.mk G) := .of_surjective _ Ideal.Quotient.mk_surjective
  have pos : 0 < j.1 + 1 := j.1.succ_pos
  have ulR : IsUltra (σ.δ.pull (EisensteinContinuation₃.head S (j.1 + 1) _)).centre (movedPointPullback (f.comp a.y) ((ContinuousMonoidHom.id _).comp (EisensteinContinuation₃.head S (j.1 + 1) (n + 2)))) :=
    ultra_map (ultra_head a) f
  have ulC : IsUltra (σ.δ.pull (EisensteinContinuation₃.head S (j.1 + 1) _)).centre (movedPointPullback (ψ.comp a.y) ((ContinuousMonoidHom.id _).comp (EisensteinContinuation₃.head S (j.1 + 1) (n + 2)))) :=
    ultra_map (ultra_head a) ψ
  have iR := H.imports.isGoodPt_map (δ := .id _) (y := f.comp a.y) (e := fun _ => true) (Ideal.Quotient.mk G) σ.large pos a.word ulR
  have iC := H.imports.isGoodPt_map (δ := .id _) (y := ψ.comp a.y) (e := fun _ => true) g σ.large pos a.word ulC
  rw [← RingHom.comp_assoc, hg, RingHom.comp_assoc] at iC
  refine ((iC.1.1 (iR.1.2 good)).cuts H.imports ((iC.2 w).1 ((iR.2 w).2 hw)) ⟨M + 1, ?_⟩).1
  rw [Pt.pull_id, show base (ψ.comp a.y) = σ.δ.map ψ by rw [← a.base_eq]; rfl, show (eisFrom S (n + 2) O (j.1 + 1)).map (σ.δ.map ψ) = (GenericPointIdeal σ).map ψ from (Ideal.map_map _ _).symm,
    Ideal.zero_eq_bot, ← Ideal.map_pow, ← Ideal.map_map, Ideal.map_quotient_self]

theorem fam_key (a : At Pa σ 𝔤 c) (w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))) {P Q : Ideal σ.B} [P.IsPrime] [Q.IsPrime] (h : Q ≤ P) (M : ℕ)
    (cP : OperatorCalculus.Cuts (((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)))).comp (algebraMap σ.B _)).comp a.y)
      (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2))) :
    (fam a w P (M + 1)).map ((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime Q)))).comp (algebraMap σ.B _)) =
      OperatorCalculus.ideal (((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime Q)))).comp (algebraMap σ.B _)).comp a.y)
        (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) ⊔
      ((tors O _).map σ.δ).map ((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime Q)))).comp (algebraMap σ.B _)) := by
  let K (P : Ideal σ.B) [P.IsPrime] := (GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P))
  let ψ (P : Ideal σ.B) [P.IsPrime] := (Ideal.Quotient.mk (K P)).comp (algebraMap σ.B (Localization.AtPrime P))
  show (fam a w P (M + 1)).map (ψ Q) = OperatorCalculus.ideal ((ψ Q).comp a.y) _ _ ⊔ ((tors O _).map σ.δ).map (ψ Q)
  let l : Localization.AtPrime P →+* Localization.AtPrime Q := IsLocalization.lift (M := P.primeCompl)
    (g := algebraMap σ.B (Localization.AtPrime Q)) fun y => IsLocalization.map_units (Localization.AtPrime Q) (⟨y.1, fun q => y.2 (h q)⟩ : Q.primeCompl)
  have hl : l.comp (algebraMap σ.B _) = algebraMap σ.B _ := IsLocalization.lift_comp _
  let g : Localization.AtPrime P ⧸ K P →+* Localization.AtPrime Q ⧸ K Q := Ideal.quotientMap (K Q) l (Ideal.map_le_iff_le_comap.1 (by
    rw [Ideal.map_map, hl]))
  have hg : g.comp (ψ P) = ψ Q := RingHom.ext fun b => congrArg (Ideal.Quotient.mk (K Q)) (RingHom.congr_fun hl b)
  have e1 : (fam a w P (M + 1)).map (ψ P) =
      OperatorCalculus.ideal ((ψ P).comp a.y) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) ⊔ ((tors O _).map σ.δ).map (ψ P) :=
    ideal_map_comap P (K P) _
  rw [← hg, ← Ideal.map_map (ψ P) g, ← Ideal.map_map (ψ P) g, e1, Ideal.map_sup, ← cP.ideal_map g, ← RingHom.comp_assoc]

theorem pow_le_fam (a : At Pa σ 𝔤 c) (w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))) (P : Ideal σ.B) [P.IsPrime] (M : ℕ) :
    GenericPointIdeal σ ^ (M + 1) ≤ fam a w P (M + 1) := fun b hb => by
  change b ∈ (_ : Ideal _).comap ((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)))).comp (algebraMap σ.B _))
  rw [Ideal.mem_comap, show ((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)))).comp (algebraMap σ.B _)) b = 0 from
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hb)]
  exact zero_mem _

theorem fam_pull (a : At Pa σ 𝔤 c) (w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))) {P Q : Ideal σ.B} [P.IsPrime] [Q.IsPrime] (h : Q ≤ P) (M : ℕ)
    (cP : OperatorCalculus.Cuts (((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)))).comp (algebraMap σ.B _)).comp a.y)
      (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2))) {x : σ.B}
    (hx : (Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime Q)))).comp (algebraMap σ.B _) x ∈
      OperatorCalculus.ideal (((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime Q)))).comp (algebraMap σ.B _)).comp a.y)
        (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) ⊔
      ((tors O _).map σ.δ).map ((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime Q)))).comp (algebraMap σ.B _))) :
    ∃ d ∉ Q, d * x ∈ fam a w P (M + 1) := by
  rw [← fam_key H a w h M cP, ← Ideal.map_map, ← Ideal.mem_comap, ← Ideal.comap_comap,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    sup_eq_left.2 (Ideal.map_mono (pow_le_fam H a w P M)), Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at hx
  obtain ⟨d, hd, k⟩ := hx
  exact ⟨d, hd, k⟩

theorem fam_le (a : At Pa σ 𝔤 c) (w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))) {P P' Q : Ideal σ.B} [P.IsPrime] [P'.IsPrime] [Q.IsPrime]
    (h : Q ≤ P) (h' : Q ≤ P')
    (cP : ∀ M : ℕ, OperatorCalculus.Cuts (((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)))).comp (algebraMap σ.B _)).comp a.y)
      (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)))
    (cP' : ∀ M : ℕ, OperatorCalculus.Cuts (((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P')))).comp (algebraMap σ.B _)).comp a.y)
      (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)))
    (M : ℕ) (x : σ.B) (hx : x ∈ fam a w P M) : ∃ d ∉ Q, d * x ∈ fam a w P' M := by
  obtain _ | M := M
  · exact ⟨1, (Ideal.ne_top_iff_one Q).1 Ideal.IsPrime.ne_top', trivial⟩
  refine fam_pull H a w h' M (cP' M) ?_
  rw [← fam_key H a w h M (cP M)]
  exact Ideal.mem_map_of_mem _ hx

theorem comap_smooth (a : At Pa σ 𝔤 c) (s : σ.Seed) (sm : a.Smooth s) [(s.𝔢.comap σ.π).IsPrime] :
    a.X (n + 2) ⊔ a.𝔧 ≠ ⊤ ∧ (a.X (n + 2) ⊔ a.𝔧).comap a.f = s.𝔢.comap σ.π := by
  haveI := sm.eis_regular
  have ne : a.X (n + 2) ⊔ a.𝔧 ≠ ⊤ := fun e => by
    haveI : Subsingleton (a.R ⧸ a.X (n + 2) ⊔ a.𝔧) := Ideal.Quotient.subsingleton_iff.2 e
    exact not_subsingleton (a.R ⧸ a.X (n + 2) ⊔ a.𝔧) inferInstance
  refine ⟨ne, le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.1 sm.eis.ge)⟩
  obtain ⟨d, hd, k⟩ := descend a.stalk.flat (f := a.f) (I := s.𝔢.comap σ.π) (b := x) (sm.eis ▸ hx)
  refine ((Ideal.IsPrime.mem_or_mem inferInstance k).resolve_left fun q => hd ?_)
  exact le_maximalIdeal ne (sm.eis ▸ Ideal.mem_map_of_mem _ q)

theorem fam_map (a : At Pa σ 𝔤 c) (w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))) {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (f : σ.B →+* R) (P : Ideal σ.B) [P.IsPrime] (cen : (maximalIdeal R).comap f = P) (le : GenericPointIdeal σ ≤ P) {T 𝔞 : Ideal R} (h𝔞 : 𝔞 ≤ maximalIdeal R)
    (cP : ∀ M : ℕ, OperatorCalculus.Cuts (((Ideal.Quotient.mk ((GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P)))).comp (algebraMap σ.B _)).comp a.y)
      (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)))
    (hT : ∀ M L : ℕ, OperatorCalculus.ideal (((Ideal.Quotient.mk ((GenericPointIdeal σ).map f ^ (M + 1) ⊔ 𝔞 ^ (L + 1))).comp f).comp a.y)
        (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) = T.map (Ideal.Quotient.mk ((GenericPointIdeal σ).map f ^ (M + 1) ⊔ 𝔞 ^ (L + 1))))
    (M : ℕ) : (fam a w P M).map f = (T ⊔ ((tors O _).map σ.δ).map f) ⊔ (GenericPointIdeal σ).map f ^ M := by
  subst cen
  obtain _ | M := M
  · simp [fam, Ideal.map_top]
  set P := (maximalIdeal R).comap f
  set K := (GenericPointIdeal σ ^ (M + 1)).map (algebraMap σ.B (Localization.AtPrime P))
  set ψ := (Ideal.Quotient.mk K).comp (algebraMap σ.B _)
  let l : Localization.AtPrime P →+* R := IsLocalization.lift (M := P.primeCompl) (g := f) fun y => not_not.1 y.2
  have hl : l.comp (algebraMap σ.B _) = f := IsLocalization.lift_comp _
  have big : (GenericPointIdeal σ).map f ^ (M + 1) ≤ (fam a w P (M + 1)).map f := by
    rw [← Ideal.map_pow]; refine Ideal.map_mono fun b hb => ?_
    change b ∈ (_ : Ideal _).comap ψ
    rw [Ideal.mem_comap]
    rw [show ψ b = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hb)]
    exact zero_mem _
  have key (L : ℕ) : (fam a w P (M + 1)).map f ⊔ 𝔞 ^ (L + 1) = (T ⊔ ((tors O _).map σ.δ).map f ⊔ (GenericPointIdeal σ).map f ^ (M + 1)) ⊔ 𝔞 ^ (L + 1) := by
    set G := (GenericPointIdeal σ).map f ^ (M + 1) ⊔ 𝔞 ^ (L + 1) with hG
    let g : Localization.AtPrime P ⧸ K →+* R ⧸ G := Ideal.quotientMap G l (Ideal.map_le_iff_le_comap.1 (by
      rw [Ideal.map_map, hl, Ideal.map_pow]; exact le_sup_left))
    have hg : g.comp ψ = (Ideal.Quotient.mk G).comp f := RingHom.ext fun b => by simp [g, ψ, ← hl]
    have q : (fam a w P (M + 1)).map ((Ideal.Quotient.mk G).comp f) = (T ⊔ ((tors O _).map σ.δ).map f).map (Ideal.Quotient.mk G) := by
      have e1 : (fam a w P (M + 1)).map ψ =
          OperatorCalculus.ideal (ψ.comp a.y) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) ⊔ ((tors O _).map σ.δ).map ψ :=
        ideal_map_comap P K _
      rw [← hg, ← Ideal.map_map, e1, Ideal.map_sup, ← (cP M).ideal_map g, ← RingHom.comp_assoc, hg, hT M L, Ideal.map_map ψ g, hg, ← Ideal.map_map,
        Ideal.map_sup]
    have := congrArg (Ideal.comap (Ideal.Quotient.mk G)) q
    rw [← Ideal.map_map, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, hG, ← sup_assoc, ← sup_assoc, sup_eq_left.2 big] at this
    exact this
  have step (I : Ideal R) (L : ℕ) : I ⊔ 𝔞 ^ (L + 1) ≤ I ⊔ 𝔞 ^ L :=
    sup_le le_sup_left (le_sup_of_le_right (Ideal.pow_le_pow_right L.le_succ))
  refine le_antisymm (fun r hr => ?_) fun r hr => ?_
  · refine mem_of_forall_sup h𝔞 fun L => step _ L ?_
    rw [← key]; exact Ideal.mem_sup_left hr
  · refine mem_of_forall_sup h𝔞 fun L => step _ L ?_
    rw [key]; exact Ideal.mem_sup_left hr

theorem mem_iff (a : At Pa σ 𝔤 c) (s : σ.Seed) (sm : a.Smooth s) (m : ℕ) (b : σ.B) :
    s.φ b ∈ s.𝔪 ^ m ↔ a.f b ∈ a.X (n + 2) ⊔ a.𝔧 ^ m := by
  classical
  haveI : FFinite p σ.B := .of_completeNoetherianLocal p σ.B
  haveI := sm.eis_regular
  haveI := (sm.regular (n + 2) (by omega) le_rfl).1
  obtain ⟨R', _, _, f', g, chart, fl', _, gf, su, kg⟩ := EisensteinContinuation₃.isSheet_chart H.partI σ.large σ.stalk.flat σ.stalk.etale s.sheet
  haveI := chart.noetherian
  have goodG := a.good fun _ => true
  haveI hlg : IsLocalHom g := .of_surjective g su
  have cenX : (maximalIdeal s.X).comap s.φ = (maximalIdeal R').comap f' := by
    rw [← gf, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap g]
  have goodP : Pa.IsGoodPt a.z (fun _ => true) (.id _) (f'.comp a.y) := by
    refine a.isGoodPt H _ f' (EisensteinContinuation₃.Spot.Seed.good H.partI s) ?_
    have := IsLocalHom.of_surjective s.ρ s.onto
    rw [← cenX, Ideal.comap_comap, show s.ψ.comp σ.π = s.ρ.comp s.φ from RingHom.ext fun b => (s.comm b).symm, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap s.ρ]
  obtain ⟨w, hwG, hwP, -⟩ := goodG.exists_word H.imports goodP a.sec
  set G := (maximalIdeal a.R).comap a.f
  set P := (maximalIdeal R').comap f'
  obtain ⟨mp, prim'⟩ := seed_primary H.partI s
  haveI := mp
  set Q := s.𝔢.comap σ.π with hQ
  have eQ : Q = s.𝔪.comap s.φ := (seed_comap s).symm
  haveI : Q.IsPrime := eQ ▸ Ideal.comap_isPrime _ _
  have cG := cuts_loc H a a.f goodG hwG G rfl
  have cP := cuts_loc H a f' goodP hwP P rfl
  have leG : GenericPointIdeal σ ≤ G := Ideal.map_le_iff_le_comap.2 (goodG.global.trans_eq (by rw [Pt.pull_id, ← a.base_eq]; rfl))
  have leP : GenericPointIdeal σ ≤ P := Ideal.map_le_iff_le_comap.2 (goodP.global.trans_eq (by rw [Pt.pull_id, ← a.base_eq]; rfl))
  obtain ⟨ne, comapG₀⟩ := comap_smooth H a s sm
  have comapG : (a.X (n + 2) ⊔ a.𝔧).comap a.f = Q := comapG₀
  have QG : Q ≤ G := comapG ▸ Ideal.comap_mono (le_maximalIdeal ne)
  have QP : Q ≤ P := by rw [eQ, show P = (maximalIdeal s.X).comap s.φ from cenX.symm]; exact Ideal.comap_mono (le_maximalIdeal mp.ne_top)
  have sideG : a.f b ∈ a.X (n + 2) ⊔ a.𝔧 ^ m ↔ Cond Q (bdB σ) (GenericPointIdeal σ) (fam a w G) m b := by
    have hI : ∀ M, (fam a w G M).map a.f = a.T₀ (fun _ => true) (n + 2) ⊔ (GenericPointIdeal σ).map a.f ^ M := by
      intro M
      have ht : a.T₀ (fun _ => true) (n + 2) = Pa.movedModuleIdeal a.z (fun _ => true) (.id _) a.pt ⊔ ((tors O _).map σ.δ).map a.f := by
        rw [At.T₀, At.T, head_eq, Ideal.map_map]; rfl
      rw [ht]
      refine fam_map H a w a.f G rfl leG (le_refl (maximalIdeal a.R)) cG (fun M L => ?_) M
      obtain ⟨v, hv⟩ := goodG.defines H.imports hwG
      refine (hv _ (Ideal.Quotient.mk _) ⟨L + 1, ?_⟩).2.1
      rw [Ideal.zero_eq_bot]
      refine (Ideal.map_pow _ _ _).symm.trans ?_
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_right
    rw [← comapG, ← map_Jb_eq a]
    refine mem_sup_iff a.stalk.flat (mem_X a) (le_maximalIdeal (by rwa [map_Jb_eq a])) (fun m y x hy h => ?_) hI m b
    exact primary_of_regular (by rw [map_Jb_eq a]; infer_instance) m hy h
  have sideP : s.φ b ∈ s.𝔪 ^ m ↔ Cond Q (bdB σ) (GenericPointIdeal σ) (fam a w P) m b := by
    have near : S.Near (σ.δ.map f') := chart.near
    have hI : ∀ M, (fam a w P M).map f' = (Th.T (σ.δ.map f') ⊔ ((tors O _).map σ.δ).map f') ⊔ (GenericPointIdeal σ).map f' ^ M := by
      refine fam_map H a w f' P rfl leP (Ideal.map_le_iff_le_comap.2 near.seed.eis_le) cP fun M L => ?_
      set K := (GenericPointIdeal σ).map f' ^ (M + 1) ⊔ (S.eis O _).map (σ.δ.map f') ^ (L + 1)
      have hK : K ≤ maximalIdeal R' := sup_le ((Ideal.pow_le_self M.succ_ne_zero).trans (Ideal.map_le_iff_le_comap.2 leP))
        ((Ideal.pow_le_self L.succ_ne_zero).trans (Ideal.map_le_iff_le_comap.2 near.seed.eis_le))
      haveI := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hK)
      haveI : IsLocalRing (R' ⧸ K) := .of_surjective' _ Ideal.Quotient.mk_surjective
      haveI hq : IsLocalHom (Ideal.Quotient.mk K) := .of_surjective _ Ideal.Quotient.mk_surjective
      have iP := H.imports.isGoodPt_map (δ := .id _) (y := f'.comp a.y) (e := fun _ => true) (Ideal.Quotient.mk K) σ.large j.1.succ_pos a.word
        (ultra_map (ultra_head a) f')
      rw [← RingHom.comp_assoc] at iP
      have bq : base (((Ideal.Quotient.mk K).comp f').comp a.y) = (σ.δ.map f').map (Ideal.Quotient.mk K) := by rw [← a.base_eq]; rfl
      have nil : S.Nil ((σ.δ.map f').map (Ideal.Quotient.mk K)) := by
        refine ⟨by rw [Pt.centre_map]; exact near.seed, L + 1, ?_⟩
        intro x hx
        refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right ?_)
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx
      rw [(at_seed H.imports (iP.1.2 goodP) ((iP.2 w).2 hwP) (bq ▸ nil)).1, bq]
      refine Eq.trans (H.gives.T_eq σ.large _ nil).symm ?_
      exact (H.partI.atLevel σ.large (n + 1)).T_map _ _ near (ArtinAllFields.AdicCompletionLimits.near_of_nil nil)
    have hX : ∀ r, r ∈ RingHom.ker g ↔ ∃ k : ℕ, ∀ β ∈ bdB σ ^ k, f' β * r ∈ Th.T (σ.δ.map f') ⊔ ((tors O _).map σ.δ).map f' := fun r => by
      rw [kg, mem_sheet_all (H.partI.upTo σ.large) chart, Ideal.map_map]
      refine exists_congr fun k => ⟨fun h β hβ => ?_, fun h x hx => h _ (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx)⟩
      rw [← Ideal.map_pow] at hβ
      refine Submodule.mem_colon_singleton.1 ((Submodule.span_le (p := Submodule.comap (f'.toSemilinearMap) ((Th.T (σ.δ.map f') ⊔ (tors O _).map (σ.δ.map f')).colon ({r} : Set R')))).2 ?_ hβ)
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.mem_colon_singleton.2 (h x hx)
    have key : ∀ (k : ℕ) r, g r ∈ s.𝔪 ^ k ↔ r ∈ RingHom.ker g ⊔ (GenericPointIdeal σ).map f' ^ k := fun k r => by
      rw [seed_𝔪, ← gf, ← Ideal.map_map, ← Ideal.map_pow (f := g), ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ su, sup_comm]
    rw [← gf, RingHom.comp_apply, key, eQ, ← gf, ← Ideal.comap_comap]
    refine mem_sup_iff fl' hX (le_maximalIdeal ?_) (fun m y x hy h => ?_) hI m b
    · exact (Ideal.comap_isPrime g s.𝔪).ne_top
    · rw [← key] at h ⊢; exact prim' m _ _ hy (by rwa [← map_mul])
  rw [sideG, sideP]
  exact ⟨Cond.mono (fam_le H a w QP QG cP cG), Cond.mono (fam_le H a w QG QP cG cP)⟩

end ArtinAllFieldsProofs.ColonsAlongFlatMaps
