import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Words
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.FramePower
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPoint
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n k : ℕ} {O Γ Γ' R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommRing R] [CommRing R']
  {Pa : Patched E O} {e : ℕ → Bool} {y : (ℕ → Iwasawa O Γ) →+* R} {w w' : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {l l' : S.LevelClassGroup → Iwasawa O Γ} {r r' : R}

section
variable {δ : S.Tor N →ₜ* Γ}
theorem on_append (a b : List (S.LevelClassGroup → Iwasawa O Γ)) : Pa.on δ e (a ++ b) = Pa.on δ e a * Pa.on δ e b := by
  simp only [Patched.on, Chains.word, List.map_append, List.prod_append]
theorem on_one : Pa.on δ e [l] = (Pa.ch δ).Z _ S l := mul_one (End.of _)
theorem on_rep (a : List (S.LevelClassGroup → Iwasawa O Γ)) : ∀ m, Pa.on δ e (rep a m) = Pa.on δ e a ^ m
  | 0 => rfl
  | m + 1 => by rw [pow_succ', ← on_rep a m]; exact on_append _ _
theorem onSeq_rep (a : List (S.LevelClassGroup → Iwasawa O Γ)) : Pa.onSeq δ e (rep a) = OperatorCalculus.pows (Pa.on δ e a) := congrArg OperatorCalculus.seq (funext (on_rep a))
theorem onSeq_pow (n : ℕ) : (Pa.onSeq δ e fun m => rep (w m) n) = Pa.onSeq δ e w ^ n := by
  simp only [Patched.onSeq, on_rep]; exact map_pow (OperatorCalculus.piEnd _) (fun m => Pa.on δ e (w m)) n

theorem movedPointPullback_movedPointPullback {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] {δ : Δ →ₜ* Γ} (y : (ℕ → Iwasawa O Γ') →+* R) (φ : Γ →ₜ* Γ') : movedPointPullback (movedPointPullback y φ) δ = movedPointPullback y (φ.comp δ) :=
  RingHom.ext fun _ => congrArg y (funext fun _ => push_push' φ δ _)
end

section
variable {A ι : Type} [CommRing A] [IsNoetherianRing A] {X : Cx A} {𝔟 : Ideal A} {x : (ℕ → A) →+* R}
theorem null_seq (le : 𝔟 ≤ RingHom.ker (x.comp (Pi.constRingHom ℕ A))) {f : ℕ → (X ⟶ X)} (h : ∀ m, Null 𝔟 0 (mat (f m))) : OperatorCalculus.Null x (ph f) :=
  PolarWords.null_of_null (Ideal.map_le_iff_le_comap.2 le) (null rfl h (mat_powerHom f))

theorem null_words (le : 𝔟 ≤ RingHom.ker (x.comp (Pi.constRingHom ℕ A))) (Z : ι → (X ⟶ X)) {w w' : ℕ → List ι}
    (h : ∀ m, List.Forall₂ (fun a b => Z a - Z b ∈ 𝔟 • (⊤ : Submodule A (X ⟶ X))) (w m) (w' m)) :
    OperatorCalculus.Null x (OperatorCalculus.seq (fun m => PolarWords.wd Z (w m)) - OperatorCalculus.seq fun m => PolarWords.wd Z (w' m) : End (pw X)) := by
  refine null_seq (f := fun m => PolarWords.wd Z (w m) - PolarWords.wd Z (w' m)) le fun m i j e => ⟨0, 0, ?_⟩
  obtain rfl : i = j := by omega
  have : PolarWords.wd Z (w m) - PolarWords.wd Z (w' m) ∈ 𝔟 • (⊤ : Submodule A (X ⟶ X)) := by
    have := h m
    generalize w m = a, w' m = b at this
    induction this with
    | nil => simp
    | @cons a b s t h _ ih =>
      simpa [PolarWords.wd_cons] using add_mem (small_map (Linear.leftComp A X (PolarWords.wd Z s)) h) (small_map (Linear.rightComp A X (Z b)) ih)
  simpa using small_map (⟨⟨fun f => (f.f i).hom, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (X ⟶ X) →ₗ[A] X.X i →ₗ[A] X.X i) this

omit [IsNoetherianRing A] in
theorem seq_lin (c : A) (a b : X ⟶ X) : (OperatorCalculus.seq fun _ => (c • a + b : X ⟶ X)) = (fun _ : ℕ => c) • (OperatorCalculus.seq fun _ => a) + OperatorCalculus.seq fun _ => b := rfl
end

section
variable (H : Pa.Imports) (hS : S.Large) (δ : S.Tor (n + 1) →ₜ* Γ) (e)
include H hS

theorem basic : Pa.Basic δ (S.ends e _) := (H.at' hS.toFull Γ).basic δ _ (isSupport_ends e)

theorem null_of_cg {𝔟} (le : 𝔟 ≤ RingHom.ker (base y)) (h : ∀ m, AllLetters (w m)) (h' : ∀ m, AllLetters (w' m)) (c : ∀ m, List.Forall₂ (CongruentMod₂ 𝔟) (w m) (w' m)) :
    OperatorCalculus.Null y (Pa.onSeq δ e w - Pa.onSeq δ e w' : End _) := by
  refine null_words le ((Pa.ch δ).Z _ S) fun m => ?_
  have := c m
  rw [List.forall₂_iff_zip] at this ⊢
  exact ⟨this.1, fun k => H.Z_sub_mem hS.toFull.ample (isSupport_ends e) le_rfl (h m _ (List.of_mem_zip k).1) (h' m _ (List.of_mem_zip k).2) (this.2 k)⟩

theorem onSeq_lin (c : Iwasawa O Γ) (h : IsLetter l) (h' : IsLetter l') :
    (Pa.onSeq δ e fun _ => [c • l + l']) = (fun _ : ℕ => c) • (Pa.onSeq δ e fun _ => [l]) + Pa.onSeq δ e fun _ => [l'] := by
  simp only [Patched.onSeq, on_one, (basic e H hS δ).linear S le_rfl c l l' h h']
  exact seq_lin ..

theorem onSeq_zero : (Pa.onSeq δ e fun _ => [0]) = 0 := by
  have := onSeq_lin (l := 0) (l' := 0) e H hS δ 1 (isLetter_const 0) (isLetter_const 0)
  rw [one_smul, add_zero, ← Pi.one_def, one_smul] at this
  exact left_eq_add.1 this

theorem exists_lift (φ : Γ →ₜ* Γ') {δ'} (hδ : δ' = φ.comp δ) :
    ∃ L : OperatorCalculus.Lift ((push O φ).toRingHom.compLeft ℕ) (pw ((Pa.ch δ).Y (S.ends e _))) (pw ((Pa.ch δ').Y (S.ends e _))),
      ∀ w, (∀ m, AllLetters (w m)) → L.map (Pa.onSeq δ e w) = Pa.onSeq δ' e fun m => pz φ (w m) := by
  obtain ⟨L, h, -⟩ := (basic e H hS δ).ext φ δ' hδ
  obtain ⟨M, hM⟩ := OperatorCalculus.Lift.exists_pi (Y := fun _ : ℕ => (Pa.ch δ).Y (S.ends e _)) id fun _ => L
  refine ⟨M, fun w hw => (hM _).trans (congrArg _ (funext fun m => ?_))⟩
  simp only [Patched.on, Chains.word, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun l hl => h S le_rfl l (hw m l hl))
end

variable (Pa) (z : List (S.LevelClassGroup → S.𝔸 O (k + 1))) (δ : S.Tor (k + 1) →ₜ* Γ)

structure IsUltraMove (y : (ℕ → Iwasawa O Γ) →+* R) : Prop where
  imp : Pa.Imports
  large : S.Large
  ultra : ∃ 𝔰, Pa.IsSeedWord (.id _) 𝔰 z ∧ IsUltra 𝔰 (movedPointPullback y δ)

def IsLimitValue (e : ℕ → Bool) (y : (ℕ → Iwasawa O Γ) →+* R) (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) (r : R) : Prop :=
  OperatorCalculus.Val y (Pa.onSeq δ e (rep (pz δ z))) (topDeg F (k + 1)) (Pa.onSeq δ e w) r
def lowestRankIdeal (e : ℕ → Bool) (y : (ℕ → Iwasawa O Γ) →+* R) : Ideal R := OperatorCalculus.ideal y (Pa.onSeq δ e (rep (pz δ z))) (topDeg F (k + 1))

variable {Pa z δ}
theorem lowVal_iff : Pa.LowVal z e δ y l r ↔ IsLimitValue Pa z δ e y (fun _ => [l]) r := by
  rw [IsLimitValue, onSeq_rep]; simp only [Patched.onSeq, on_one]; rfl

theorem low_sub (h : Pa.LowVal z e δ y l r) : Pa.LowVal z e δ y l r' ↔ r - r' ∈ lowestRankIdeal Pa z δ e y := lowVal_iff.trans (OperatorCalculus.Val.iff (lowVal_iff.1 h))

theorem isUltraMove_comp_iff {y : (ℕ → Iwasawa O Γ') →+* R} {φ : Γ →ₜ* Γ'} : IsUltraMove Pa z (φ.comp δ) y ↔ IsUltraMove Pa z δ (movedPointPullback y φ) := by
  constructor <;> exact fun h => ⟨h.1, h.2, by simpa only [movedPointPullback_movedPointPullback] using h.3⟩

namespace IsUltraMove
variable (u : IsUltraMove Pa z δ y) (g : R →+* R')
include u

theorem ls : AllLetters z := u.3.elim fun _ h => h.1.letter

theorem map : IsUltraMove Pa z δ (g.comp y) := ⟨u.1, u.2, u.3.imp fun _ ⟨h, i, a, e⟩ => ⟨h, i, g.comp a, congrArg g.comp e⟩⟩

variable (e) in
theorem cuts : OperatorCalculus.Cuts y (Pa.onSeq δ e (rep (pz δ z))) (topDeg F (k + 1)) ∧ OperatorCalculus.Sharp y (Pa.onSeq δ e (rep (pz δ z))) := by
  obtain ⟨𝔰, h, _, g, hg⟩ := u.3
  obtain ⟨L, hL⟩ := exists_lift e u.1 u.2 (.id _) δ (δ' := δ) rfl
  have m := (OperatorCalculus.isMove_ultra (algebraMap (S.𝔸 O (k + 1)) (Localization.AtPrime 𝔰))).map g
  rw [← hg] at m
  have c := u.1.cuts u.2.polar e (x := (residue _).comp (algebraMap _ (Localization.AtPrime 𝔰))) h ⟨1, by
    rw [pow_one, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
    exact fun a ha => (residue_eq_zero_iff _).2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔰 _).2 (h.seed.eis_le ha))⟩
    fun a ha => (IsLocalization.map_units (M := 𝔰.primeCompl) _ ⟨a, ha⟩).map (residue _)
  have := hL _ (allLetters_rep u.ls)
  simp only [pz, map_rep] at this
  rw [← this, onSeq_rep]
  exact ⟨L.cuts (m.cuts c), L.sharp (m.sharp c.1)⟩

theorem lowestRankIdeal_comp_ringHom : lowestRankIdeal Pa z δ e (g.comp y) = (lowestRankIdeal Pa z δ e y).map g := (u.cuts e).1.ideal_map g
theorem isLimitValue_map (h : IsLimitValue Pa z δ e y w r) : IsLimitValue Pa z δ e (g.comp y) w (g r) := (u.cuts e).1.val_map g h
theorem val_map (h : Pa.LowVal z e δ y l r) : Pa.LowVal z e δ (g.comp y) l (g r) := lowVal_iff.2 (u.isLimitValue_map g (lowVal_iff.1 h))
variable (e l) in
theorem exists_val : ∃ r, Pa.LowVal z e δ y l r := ((u.cuts e).1.exists_val _).imp fun _ => lowVal_iff.2

theorem zero : Pa.LowVal z e δ y 0 r ↔ r ∈ lowestRankIdeal Pa z δ e y := by rw [lowVal_iff, IsLimitValue, onSeq_zero e u.1 u.2]; exact OperatorCalculus.mem_ideal.symm

theorem lin (c) (h : IsLetter l) (h' : IsLetter l') (v : Pa.LowVal z e δ y l r) (v' : Pa.LowVal z e δ y l' r') :
    Pa.LowVal z e δ y ((c : Iwasawa O Γ) • l + l') (base y c * r + r') := by
  rw [lowVal_iff, IsLimitValue] at *
  rw [onSeq_lin e u.1 u.2 δ c h h']
  exact (v.smul _).add v'

theorem isLimitValue_congr {𝔟} (le : 𝔟 ≤ RingHom.ker (base y)) (h : ∀ m, AllLetters (w m)) (h' : ∀ m, AllLetters (w' m)) (c : ∀ m, List.Forall₂ (CongruentMod₂ 𝔟) (w m) (w' m))
    (v : IsLimitValue Pa z δ e y w r) : IsLimitValue Pa z δ e y w' r := OperatorCalculus.Val.congr v (OperatorCalculus.Htpy.null _ ⟨.refl _⟩) (null_of_cg e u.1 u.2 δ le h h' c)

omit u in
theorem push {y : (ℕ → Iwasawa O Γ') →+* R} {φ : Γ →ₜ* Γ'} (u : IsUltraMove Pa z δ (movedPointPullback y φ)) (h : IsLetter l) :
    Pa.LowVal z e (φ.comp δ) y (Iwasawa.push O φ ∘ l) r ↔ Pa.LowVal z e δ (movedPointPullback y φ) l r := by
  obtain ⟨L, hL⟩ := exists_lift e u.1 u.2 δ φ rfl
  rw [lowVal_iff, lowVal_iff, IsLimitValue, IsLimitValue, ← OperatorCalculus.Cuts.val_lift L (u.cuts e).1, hL _ (allLetters_rep (ls_pz_of_ls δ u.ls)), hL _ fun _ => List.forall_mem_singleton.2 h, ← pz_pz_eq_pz_comp]
  simp only [pz, map_rep, List.map_cons, List.map_nil]

omit u in
theorem lowestRankIdeal_comp_eq_pullback {y : (ℕ → Iwasawa O Γ') →+* R} {φ : Γ →ₜ* Γ'} (u : IsUltraMove Pa z δ (movedPointPullback y φ)) : lowestRankIdeal Pa z (φ.comp δ) e y = lowestRankIdeal Pa z δ e (movedPointPullback y φ) := by
  ext r
  rw [← u.zero, ← (isUltraMove_comp_iff.2 u).zero, ← u.push (l := 0) (isLetter_const 0)]
  simp
end IsUltraMove

theorem conv_lin (ν) (c : Iwasawa O Γ) (h : IsLetter l) (h' : IsLetter l') : conv ν (c • l + l') = c • conv ν l + conv ν l' := funext fun g => by
  simp only [Pi.add_apply, Pi.smul_apply, PolarWords.conv_eq ((h.smul c).add h'), PolarWords.conv_eq h, PolarWords.conv_eq h', (h.smul c).integ_add _ h', h.integ_smul, smul_eq_mul]

theorem divBy_add (χ : S.LevelClassGroup →ₜ* Γ) (f f') : divBy O χ (f + f') = (1 : Iwasawa O Γ) • divBy O χ f + divBy O χ f' :=
  funext fun g => by simp [divBy, add_smul]

theorem IsUltraMove.exists_measure_of_isUltraMove [IsCNL R] [PComplete p R] {δ : S.Tor N →ₜ* Γ} (u : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) y) (e i) : ∃ μ, Pa.IsThetaZetaMeasure z e δ y i μ := by
  choose v hv using fun f => u.exists_val e (link Pa δ (k + 1) i f)
  refine (exists_measure _ v fun f f' h h' => (low_sub (hv _)).1 ?_).imp fun μ h f hf => (low_sub (hv f)).2 (h f hf)
  have := u.lin 1 (isLetter_link h) (isLetter_link h') (hv f) (hv f')
  rwa [map_one, one_mul, ← conv_lin _ _ (isLetter_divBy _ h) (isLetter_divBy _ h'), ← divBy_add] at this

theorem IsUltraMove.isL_mapCoeff [PComplete p R] [PComplete p R'] {δ : S.Tor N →ₜ* Γ} (u : IsUltraMove Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) y) {i μ} (h : Pa.IsThetaZetaMeasure z e δ y i μ)
    (g : R →+* R') : Pa.IsThetaZetaMeasure z e δ (g.comp y) i (mapCoeff _ g μ) := fun f hf => map_int μ hf g ▸ u.val_map g (h f hf)

end ArtinAllFields.CyclicPatchedModules.MovedPoints
