import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Conjugation
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}

namespace Patched.Imports
variable (H : Pa.Imports) (hS : S.Polar) (e : ℕ → Bool) {z : List (S.LevelClassGroup → Iwasawa O Γ)} {x : Pt O Γ R}
include H hS

section
variable {δ : S.Tor (n + 1) →ₜ* Γ}

theorem cuts {𝔰} (h : Pa.IsSeedWord δ 𝔰 z) (nil : IsNilpotent ((S.eis O _).map (x.pull δ))) (un : ∀ a ∉ 𝔰, IsUnit (x a)) :
    OperatorCalculus.Cuts x (Pa.on δ e z) (topDeg F (n + 1)) := (Sd.inv H hS e n).cuts h nil un

theorem ideal_eq [IsLocalRing R] (h : Pa.IsSeedWord δ x.centre z) (nil : S.Nil (x.pull δ)) :
    OperatorCalculus.ideal x (Pa.on δ e z) (topDeg F (n + 1)) = Pa.toEnds.T e (x.pull δ) :=
  (Sd.inv H hS e n).ideal_eq (Sd.ad_of_word h) (H.cuts hS e h (Sd.nil_iff.2 nil.2) fun _ => not_not.1) nil

theorem val_hecke [IsLocalRing R] (h : Pa.IsSeedWord δ x.centre z) (nil : S.Nil (x.pull δ)) {w : Place p} (hw : w ∉ S) (i : ℕ) :
    OperatorCalculus.Val x (Pa.on δ (fun _ => true) z) (topDeg F (n + 1)) ((Pa.ch δ).hecke _ (F.prime w) i)
      ((Pa.toEnds.hecke (x.pull δ) (F.prime w)).coeff i) :=
  Sd.val_hecke H hS (Sd.ad_of_word h) (H.cuts hS _ h (Sd.nil_iff.2 nil.2) fun _ => not_not.1) nil hw i

theorem val_eis (par : IsPar δ) {T : F.Lev} (le : S ≤ T) : ∃ c : Oˣ, ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O Γ R) z,
    S.IsSeedPt (x.pull δ).centre → Pa.IsAdapted δ x.centre x.centre z → (∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker (x.pull δ)) →
    ∀ f : List (T.LevelClassGroup → Iwasawa O Γ), (∀ l ∈ f, IsLetter l) →
      OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 1)) (Pa.on δ e f) (f.map fun l => x ((c : O) • integ (Pa.tail δ le 0) l)).prod := by
  obtain ⟨M, G, m⟩ := (Sd.inv H hS e n).eig par
  obtain ⟨c, k⟩ := G T le
  refine ⟨c, fun x z s a iu f hf => ?_⟩
  have := m ⟨par, s, a⟩ iu _ _ (Sd.pair_prod f fun l h => k l (hf l h))
  rwa [map_list_prod, List.map_map] at this

theorem defines [IsCNL R] (par : IsPar δ) (seed : S.IsSeedPt (x.pull δ).centre) (h : Pa.IsAdapted δ x.centre x.centre z) :
    ∃ v, OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 1)) (Pa.toEnds.hat e (x.pull δ)) v :=
  (Sd.inv H hS e n).defines ⟨par, seed, h⟩

theorem oneModule [IsCNL R] (par : IsPar δ) (seed : S.IsSeedPt (x.pull δ).centre) (h : Pa.IsAdapted δ x.centre x.centre z) (fl : x.Flat) :
    OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 1)) := (Sd.inv H hS e n).oneModule ⟨par, seed, h⟩ fl

theorem isCyc [IsCNL R] [IsCM R] {x : Pt O (S.Tor (n + 1)) R} (seed : S.IsSeedPt x.centre) (fl : x.Flat) : IsCyc S x (Pa.toEnds.hat e x) :=
  (Sd.inv H hS e n).isCyc seed fl
end

variable {δ : S.Tor (n + 2) →ₜ* Γ}

theorem rung [IsCNL R] [PComplete p R] [IsCM R] (h : Pa.IsSeedWord δ x.centre z) (pol : Sd.Pol δ z) (fl : x.Flat) {𝔯₀ v}
    (df : OperatorCalculus.Defines x (maximalIdeal R) (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯₀ v) :
    IsRankStep S (fun a => (x.chr (δ (S.emb (Fin.last _) a)) : R)) (e (n + 1))
      (fun f => v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f))) 𝔯₀ (Pa.toEnds.hat e (x.pull δ)) :=
  Sd.rung H hS (Sd.ad_of_word h) pol fl df

theorem val_down (par : IsPar δ) : ∃ c : Oˣ, ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O Γ R) z,
    Pa.IsSeedWord δ x.centre z → S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker (x.pull δ) → ∀ f r, (∀ l ∈ f, IsLetter l) →
    OperatorCalculus.Val x (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) f)) r →
    OperatorCalculus.Val x (Pa.on δ e z) (topDeg F (n + 2)) (Pa.on δ e f) (x (algebraMap O _ c) ^ f.length * r) := by
  obtain ⟨B, bz, -, m⟩ := Sd.bdry H hS e par
  obtain ⟨c, k⟩ := bz S le_rfl
  refine ⟨c, fun x z h iu f r hf v => ?_⟩
  rw [← map_pow]
  refine m (Sd.ad_of_word h) iu ?_ (v.smul _)
  simp only [Patched.on, Chains.word, Patched.down, List.map_map, Sd.tail_last]
  rw [← Sd.prod_smul]; rw [PolarWords.comp_lower] at k
  exact Sd.pair_prod f fun l h => k l (hf l h)

theorem hecke_eis [IsLocalRing R] [IsArtinianRing R] {x : Pt O (S.Tor (n + 2)) R} (on : Pa.toEnds.IsPointOfLocus (fun _ => true) x)
    (le : S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker x) {w : Place p} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) : Pa.toEnds.hecke x (F.prime w) =
      Pa.toEnds.hecke (x.pull (S.trunc _)) (F.prime w) * (1 - Polynomial.C (x.chr (S.glob (Fin.last _) (S.toCl φ)) : R) * Polynomial.X) := by
  have h := Sd.ad_of_word (Sd.seedWord_spec H hS on.1.1)
  obtain ⟨B, -, bh, m⟩ := Sd.bdry H hS (fun _ => true) h.par
  ext (_ | i)
  · simp [Sd.hecke_zero H hS on hw, Sd.hecke_zero H hS (Sd.on_trunc H hS on le) hw]
  have v := Sd.val_hecke_topDeg_eq_coeff H hS h.down hw
  have := Sd.val_unique (Sd.val_hecke_topDeg_eq_coeff H hS h hw (i + 1)) (m h (by rwa [Pt.pull_id]) (bh w hw φ hφ i) (Sd.val_sub (v _) ((v i).smul _)))
    (by rw [Sd.ideal_on_topDeg_eq_T_pull H hS h, Pt.pull_id, on.2])
  rw [Pt.pull_id] at this
  rw [mul_one_sub, mul_left_comm, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]; exact this

end Patched.Imports
end ArtinAllFields.CyclicPatchedModules
