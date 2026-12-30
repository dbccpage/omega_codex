import Gln.ArtinConjecture.AllFields.SphereSpectrum.Towers.CompletedLocalRings
import Gln.ArtinConjecture.AllFields.Lifts.WordSequenceDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.LetterDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPoint
import Gln.ArtinConjecture.AllFields.Assembly.GenericStalks
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.CompletedTowers
open CategoryTheory IsLocalRing ArtinSoluble ArtinSoluble.CA Fld Iwasawa CyclicPatchedModules
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O R κ : Type} [CommRing O] [IsCoef p O] [CommRing R]
  [Field κ] {Pa : Patched E O}

lemma word_pow {Λ : Type} [CommRing Λ] (C : Chains S N Λ) (𝒮) (z : List (S.LevelClassGroup → Λ)) (m : ℕ) :
    C.word 𝒮 (List.replicate m z).flatten = C.word 𝒮 z ^ m := by
  simp only [Chains.word, List.map_flatten, List.map_replicate, List.prod_flatten, List.prod_replicate]

theorem retr (H : Pa.Imports) (hS : S.Full) {𝒮 𝒮'} (h : S.IsSupport 𝒮) (h' : S.IsSupport 𝒮') (Y : (ℕ → S.𝔸 O (N + 1)) →+* R)
    (y : Pt O (S.Tor (N + 1)) κ) (int : S.IsInterior y.chr) (un : ∀ b, y b ≠ 0 → IsUnit (Y fun _ => b))
    (z : ℕ → List (S.LevelClassGroup → S.𝔸 O (N + 1))) (hz : ∀ m, ∀ l ∈ z m, IsLetter l) :
    Retr Y (ArtinAllFields.OperatorCalculus.seq fun m => (Pa.ch (.id (S.Tor (N + 1)))).word 𝒮 (z m)) (ArtinAllFields.OperatorCalculus.seq fun m => (Pa.ch (.id (S.Tor (N + 1)))).word 𝒮' (z m)) := by
  classical
  obtain ⟨b, hb, ne⟩ : ∃ b, (∀ J : S.Fam (N + 1), S.IsFamily J → b ∈ S.famIdeal O J) ∧ y b ≠ 0 := by
    by_contra! h
    have := Fintype.ofFinite (S.Fam (N + 1))
    obtain ⟨J, m, le⟩ := ((RingHom.ker_isPrime y).inf_le' (s := {J | S.IsFamily J}) (f := S.famIdeal O)).1 fun b hb =>
      h b fun J hJ => Submodule.mem_finsetInf.1 hb J (by simpa)
    exact int J ⟨by simpa using m, fun a ha => (Pt.augIdeal_le_ker _).1 le _ ⟨a, ha, rfl⟩⟩
  obtain ⟨k, α, β, e, -, nat⟩ := H.equiv_off hS.ample (δ := .id _) h h' fun J h _ => hb J h
  rw [push_id] at e
  generalize Pa.ch (.id (S.Tor (N + 1))) = C at *
  have w (z : List (S.LevelClassGroup → S.𝔸 O (N + 1))) (hz : ∀ l ∈ z, IsLetter l) : ArtinAllFields.OperatorCalculus.Htpy (C.word 𝒮 z ≫ α) (α ≫ C.word 𝒮' z) := by
    induction z with
    | nil => exact ⟨.refl _⟩
    | cons l z ih =>
      rw [List.forall_mem_cons] at hz
      exact ⟨((nat (.zeta S le_rfl l hz.1)).1.some.compLeft (C.word 𝒮 z)).trans ((ih hz.2).some.compRight (C.Z 𝒮' S l))⟩
  exact ⟨fun _ => b ^ k, ArtinAllFields.OperatorCalculus.piMap fun _ => α, ArtinAllFields.OperatorCalculus.piMap fun _ => β, un _ (by simp [ne]), ArtinAllFields.OperatorCalculus.htpy_piMap fun _ : ℕ => e,
    ArtinAllFields.OperatorCalculus.htpy_piMap fun m => w _ (hz m)⟩

variable [IsCNL R] [PComplete p R] [IsAlgClosed κ] [CharP κ p] [IsCoef p (WittVector p κ)] (η : UltraRing R →+* κ) (y : R →+* WittVector p κ)
  (hy : ∀ r, η (algebraMap R _ r) = WittVector.constantCoeff (y r))
include hy

theorem exists_taylor {Γ B : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [FFinite p B] (x : Pt O Γ R)
    (teich : ∀ t, y (x.chr t) = WittVector.teichmuller p (WittVector.constantCoeff (y (x.chr t))))
    {f : Pt O Γ B} (et : PEtale p f) (τ : B →+* Iwasawa R Γ) [IsLocalHom τ] (hτ : ∀ a, τ (f a) = x.taylor a) :
    ∃ g : UltraRing B →+* Iwasawa (WittVector p κ) Γ, g.Flat ∧ g.comp (algebraMap B _) = (mapCoeff Γ y).comp τ ∧
      (∀ a, WittVector.constantCoeff (aug _ _ (g (ArtinAllFields.OperatorCalculus.ultra f a))) = η (ArtinAllFields.OperatorCalculus.ultra x a)) ∧
      ∀ t, g (algebraMap B _ (f (of O t))) = WittVector.teichmuller p (η (algebraMap R _ (x (of O t)))) • of (WittVector p κ) t := by
  let h := (aug R Γ).toRingHom.comp τ
  have : IsLocalHom h := ⟨fun a u => IsUnit.of_map τ a (by simpa [Iwasawa.isUnit_iff, h] using u)⟩
  have hf (a) : h (f a) = x a := by simp [h, hτ]
  have ha (b) : UltraRing.map h (algebraMap B _ b) = algebraMap R _ (h b) := rfl
  have := FFinite.of_completeNoetherianLocal p O
  have P := (IsPatch.iwasawa Γ (Top.Gen.etale_coef O)).comp et
  obtain ⟨g, st, res, chr⟩ := (P.comp (PEtale.ultraRing p B)).exists_isStalk (η.comp (UltraRing.map h))
  have c (t) : g (algebraMap B _ (f (of O t))) = WittVector.teichmuller p (η (algebraMap R _ (x (of O t)))) • of (WittVector p κ) t := by
    rw [← hf, ← ha, Algebra.smul_def]; exact chr t
  refine ⟨g, st.flat, ?_, fun a => (res _).trans (congrArg η (congrArg UltraRing.mk (funext fun m => hf (a m)))), c⟩
  have ker := ker_eq_maximalIdeal _ st.surj
  refine P.ext (maximalIdeal _) (Ideal.le_radical ?_) (fun t => (c t).trans ?_) fun b => ?_
  · rw [← ker, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  · rw [hy, ← Pt.coe_chr, ← teich]
    simp [hτ, Pt.taylor_of, Algebra.smul_def]
  · rw [← ker, RingHom.sub_mem_ker_iff]
    refine (res _).trans ((hy (h b)).trans (congrArg WittVector.constantCoeff ?_))
    simp [h]

theorem isPart (H : Pa.Imports) (hS : S.Large) (x : Pt O (S.Tor (N + 1)) R) (seed : S.IsSeedPt x.centre) {z}
    (ad : Pa.IsAdapted (.id _) x.centre x.centre z)
    (teich : ∀ t, y (x.chr t) = WittVector.teichmuller p (WittVector.constantCoeff (y (x.chr t))))
    (int : S.IsInterior (x.map (WittVector.constantCoeff.comp y)).chr) :
    GaloisLifts.IsPart (η.comp (ArtinAllFields.OperatorCalculus.ultra x)) Pa (fun m => (List.replicate m z).flatten) ((Pa.toEnds.hat (fun _ => true) x.taylor).map (mapCoeff _ y)) := by
  rw [show x.map (WittVector.constantCoeff.comp y) = base (η.comp (ArtinAllFields.OperatorCalculus.ultra x)) from RingHom.ext fun a => (hy (x a)).symm] at int
  have := FFinite.of_completeNoetherianLocal p O
  have : IsCNL (Iwasawa R (S.Tor (N + 1))) := {}
  have : IsCNL (Iwasawa (WittVector p κ) (S.Tor (N + 1))) := {}
  obtain ⟨B, _, _, _, f : Pt O _ B, τ, et, fl, _, hτ⟩ := exists_hull (p := p) x.taylor fun u => by
    simpa using u.map ((WittVector.constantCoeff.comp y).comp (aug R (S.Tor (N + 1))).toRingHom)
  obtain ⟨g, gf, gτ, res, chr⟩ := exists_taylor η y hy x teich et τ (RingHom.congr_fun hτ)
  rw [show x.centre = x.taylor.centre by ext; simp [Iwasawa.isUnit_iff]] at seed ad
  have par : IsPar (.id (S.Tor (N + 1))) := ⟨.id _, fun _ => rfl⟩
  obtain ⟨v', d'⟩ := H.defines hS.polar (fun _ => true) par (by simpa using seed) ad
  rw [show x.taylor.centre = f.centre from hτ ▸ f.centre_map τ] at seed ad
  obtain ⟨v, d⟩ := H.defines hS.polar (fun _ => true) par (by simpa using seed) ad
  have o := (H.oneModule hS.polar (fun _ => true) par (by simpa using seed) ad fl).move gf
  rw [Pt.pull_id] at d d'
  have d₁ := d.map τ (K := maximalIdeal _) (n := 1) (by rw [pow_one]; exact map_maximalIdeal_le τ)
  rw [hτ] at d₁
  obtain ⟨c, i, -⟩ := d.move
  rw [(d'.unique (maximalIdeal_le_jacobson _) d₁).1, Ideal.map_map, ← gτ, ← Ideal.map_map, ← i, ← c.ideal_map]
  choose w hw using (c.map g).exists_val
  have un (μ : Iwasawa (WittVector p κ) (S.Tor (N + 1))) (u : IsUnit (aug _ _ μ)) : IsUnit μ := by rwa [Iwasawa.isUnit_iff]
  have r {𝒮 𝒮'} (h : S.IsSupport 𝒮) (h' : S.IsSupport 𝒮') := retr H hS.toFull h h' (g.comp (ArtinAllFields.OperatorCalculus.ultra f)) _ int
    (fun b ne => un _ <| WittVector.isUnit_of_coeff_zero_ne_zero _ ((res fun _ => b).trans_ne ne))
    (fun m => (List.replicate m z).flatten) (fun m l h => ad.letter l (by
      obtain ⟨_, a, b⟩ := List.mem_flatten.1 h
      rwa [← List.eq_of_mem_replicate a]))
  have s : S.IsSupport (.univ : Set (S.Fam (N + 1))) := fun _ _ _ _ => trivial
  refine ⟨int, g.comp (ArtinAllFields.OperatorCalculus.ultra f), ?_⟩
  simp only [word_pow] at r ⊢
  obtain ⟨o, v, d⟩ := (r s (isSupport_ends fun _ => true)).oneModule (r (isSupport_ends _) s) o ((c.map g).defines hw _)
  exact ⟨v, ⟨res, chr⟩, o, d⟩

open BaseChange₃ in
theorem h1 (H : Pa.Imports) {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev} {n} (W : Letters le S (N + 1) n) (x : Pt O (S.Tor (N + 1)) R)
    (hx : ∀ k ≤ n, (S.above (le k)).Large ∧ (S.above (le k)).IsSeedPt (bc x (le k)).centre ∧
      Pa.IsAdapted (.id _) (bc x (le k)).centre (bc x (le k)).centre (W.word O k))
    (teich : ∀ t, y (x.chr t) = WittVector.teichmuller p (WittVector.constantCoeff (y (x.chr t))))
    (int : ∀ k ≤ n, (S.above (le k)).IsInterior ((bc x (le k)).map (WittVector.constantCoeff.comp y)).chr) :
    GaloisLifts.LettersDescendFromTopLayer (le := le) (S := S) n Pa fun k => (Pa.toEnds.hat (fun _ => true) (bc x (le k)).taylor).map (mapCoeff _ y) := by
  have := Top.Gen.charP_residue ((IsCoef.maximalIdeal_eq (O := O)).ge (Ideal.mem_span_singleton_self _))
  refine ⟨N + 1, ⟨ZMod p, fun a => a.val, ⟨ZMod.castHom dvd_rfl _, fun a => by rw [map_natCast]; simp⟩, W.φ, fun k c j => (W.l k c j).1,
    fun k c j => (W.l k c j).2, fun k => (IsLocallyConstant.iff_continuous _).2 (by have := W.cont k; fun_prop),
    fun k => by have := W.cont k; fun_prop, fun k l c j => by rw [W.down k l, ZMod.pow_card_pow]⟩,
    fun m => (List.replicate m (List.ofFn id)).flatten, η.comp (ArtinAllFields.OperatorCalculus.ultra x), fun k l => ?_⟩
  have := isPart η y hy H (hx k l).1 _ (hx k l).2.1 (hx k l).2.2 (fun t => by
    simpa only [Pt.coe_chr, Pt.pull_apply, push_of] using teich ((S.above (le k)).toTor S _ (le k) t)) (int k l)
  simp only [Letters.word, ← Nat.cast_smul_eq_nsmul O] at this
  simp only [List.map_flatten, List.map_replicate, List.map_ofFn]
  exact this

end ArtinAllFields.SphereSpectrum.CompletedTowers
