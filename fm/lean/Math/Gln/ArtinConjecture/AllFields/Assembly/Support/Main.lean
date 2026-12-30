import Gln.ArtinConjecture.AllFields.Assembly.Support.Defs
import Gln.ArtinConjecture.AllFields.Assembly.Support.ResolutionHeight
import Gln.ArtinConjecture.AllFields.Assembly.UnitRank
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPoint
import Gln.ArtinConjecture.AllFields.Assembly.Support.CohenMacaulayPoint
noncomputable section
namespace ArtinAllFields.Top
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing OperatorCalculus
open CyclicPatchedModules (Patched)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] {n : ℕ}
  {Pa : Patched E O}

theorem ResolutionSupport.null_of_inter {A : Type} [CommRing A] {Y : OperatorCalculus.Cx A} {f z : Y ⟶ Y} (h : CyclicPatchedModules.Inter ⊥ 0 (CyclicPatchedModules.mat f) z z) (x : A →+* R) :
    OperatorCalculus.Null x (z ≫ f - f ≫ z) := fun i => by
  rw [CyclicPatchedModules.Inter, ← CyclicPatchedModules.mat_comp, ← CyclicPatchedModules.mat_comp, ← CyclicPatchedModules.mat_sub] at h
  obtain ⟨a, b, e⟩ := h i i (add_zero i)
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_eq_zero] at e
  exact (null_iff_rankAt_zero.1 ⟨a, b, fun y => by simpa [CyclicPatchedModules.mat, CyclicPatchedModules.dif] using LinearMap.congr_fun e y⟩).of_ker (by simp) fun _ u => u.map x

theorem ResolutionSupport.comm_word (H : Pa.Imports) (hS : S.Full) {𝒮 : Set (S.Fam (n + 1))} (h𝒮 : S.IsSupport 𝒮) {z : List (S.LevelClassGroup → S.𝔸 O (n + 1))}
    (hz : ∀ l ∈ z, CyclicPatchedModules.IsLetter l) {w} (hw : w ∉ S) (i) (x : S.𝔸 O (n + 1) →+* R) :
    letI C := Pa.ch (.id (S.Tor (n + 1)))
    OperatorCalculus.Null x (End.of (C.hecke 𝒮 (F.prime w) i) * C.word 𝒮 z - C.word 𝒮 z * End.of (C.hecke 𝒮 (F.prime w) i) : End _) := by
  have step {Y : Type} [Ring Y] (f a b : Y) : f * (a * b) - a * b * f = (f * a - a * f) * b + a * (f * b - b * f) := by
    noncomm_ring
  induction z with
  | nil => exact Htpy.null x ⟨.ofEq rfl⟩
  | cons l z ih =>
    rw [List.forall_mem_cons] at hz
    have := null_of_inter (((H.at' hS _).basic (.id _) 𝒮 h𝒮).comm w hw i (.zeta S le_rfl l hz.1)) x
    rw [CyclicPatchedModules.Chains.word, List.map_cons, List.prod_cons, step]
    exact fun j => ((this j).precomp _).add ((ih hz.2 j).postcomp _)

theorem Killed.eval_eq_zero (H : Pa.Imports) (hS : S.Full) {𝒮 : Set (S.Fam (n + 1))} (h𝒮 : S.IsSupport 𝒮) {B Z B' : Type} [CommRing B]
    [IsCNL B] [IsCM B] [IsCNL R] [IsDomain R] [CommRing Z] {y : Pt O (S.Tor (n + 1)) B} {z : End ((Pa.ch (.id (S.Tor (n + 1)))).Y 𝒮)}
    {j I v} (one : OneModule y z j) (df : Defines y (maximalIdeal B) z j I v) {m : ℕ} (ht : m ≤ I.height) {g : B →+* R} [IsLocalHom g]
    (le : I ≤ RingHom.ker g) (int : S.IsInterior (y.map g).chr)
    (comm : ∀ w ∉ S, ∀ i, letI h := End.of ((Pa.ch (.id (S.Tor (n + 1)))).hecke 𝒮 (F.prime w) i); OperatorCalculus.Null y (h * z - z * h : End _))
    {θ : F.Prime → ℕ → R} (hθ : ∀ w ∉ S, ∀ i, g (v ((Pa.ch (.id (S.Tor (n + 1)))).hecke 𝒮 (F.prime w) i)) = θ (F.prime w) i)
    {δ : Pt O (S.Tor (n + 1)) Z} {φ : Z →+* R} (eq : δ.map φ = y.map g) {t : Terms S B'} {c : B' → Z} (kill : Killed Pa δ t c (m - j)) :
    t.eval (fun r => φ (c r)) θ = 0 := by
  classical
  rw [Killed, neg_sub] at kill
  obtain ⟨Y, L, a₁, a₂, kill⟩ := kill
  obtain ⟨M, Φ, e, tf, nul, val⟩ := ResolutionSupport.exists_functional_complex_map_eq_smul one df ht le L.C eq
  obtain ⟨b, hb, ne⟩ : ∃ b, (∀ J : S.Fam (n + 1), S.IsFamily J → b ∈ S.famIdeal O J) ∧ g (y b) ≠ 0 := by
    by_contra! h
    obtain ⟨J, m, le⟩ := ((RingHom.ker_isPrime (y.map g)).inf_le' (s := {J | S.IsFamily J}) (f := S.famIdeal O)).1 fun b hb =>
      h b fun J hJ => Submodule.mem_finsetInf.1 hb J (by simpa)
    exact int J ⟨by simpa using m, fun a ha => (Pt.augIdeal_le_ker _).1 le _ ⟨a, ha, rfl⟩⟩
  obtain ⟨k, α, β, αβ, -, nat⟩ := H.equiv_off hS (δ := .id _) h𝒮 (𝒮' := .univ) (fun _ _ _ _ => trivial) fun J h _ => hb J h
  rw [push_id] at αβ
  generalize Pa.ch (.id (S.Tor (n + 1))) = C at *
  let W (l : List ({w : F.Prime // w.place ∉ S} × ℕ)) : End (C.Y .univ) := (l.map fun w => End.of (C.hecke .univ w.1 w.2)).prod
  have word (l) : g (v (α ≫ W l ≫ β)) = (l.map fun w => θ w.1 w.2).prod * g (y b) ^ k := AdicCompletionLimits.eq_of_artinian_localHom fun R' _ _ _ q _ => by
    obtain ⟨-, id, V⟩ := df R' (q.comp g) (by
      obtain ⟨k, h⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R').1 ‹_›
      exact ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono (map_maximalIdeal_le _) k).trans h.le)⟩)
    rw [← Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker g).2 le, Ideal.map_bot] at id
    refine sub_eq_zero.1 (id.le ((V _).iff.1 ?_))
    have zz := Htpy.null ((q.comp g).comp y) (f := z) ⟨.refl _⟩
    induction l with
    | nil =>
      convert (val_one.smul (b ^ k)).congr zz (f' := α ≫ W [] ≫ β) (Htpy.null _ ⟨αβ.some.symm⟩) using 1
      simp
    | cons w l ih =>
      have c := fun i => (comm _ w.1.2 w.2 i).of_ker (y := (q.comp g).comp y) (by simp +contextual) fun _ u => u.map (q.comp g)
      have h := (nat (.hecke _ w.1.2 w.2)).2
      have t := hθ _ w.1.2 w.2
      simp only [CyclicPatchedModules.Chains.op, Fld.prime_place] at c h t
      convert ((V _).mul ih (.inl c)).congr zz (f' := α ≫ W (w :: l) ≫ β) (Htpy.null _ ⟨h.some.symm.compLeft (α ≫ W l)⟩) using 1
      rw [List.map_cons, List.prod_cons, mul_assoc, map_mul, ← t]; rfl
  let Ψ : End Y →ₛₗ[φ] M := Φ.comp (Linear.leftComp Z _ (L.C.cx.map α ≫ L.e.hom) ∘ₗ Linear.rightComp Z _ (L.e.inv ≫ L.C.cx.map β))
  have Ψm (f : C.Y .univ ⟶ C.Y .univ) : Ψ (L.map f) = g (v (α ≫ f ≫ β)) • e := by
    rw [← val]
    exact congrArg Φ (show (L.C.cx.map α ≫ L.e.hom) ≫ (L.e.inv ≫ L.C.cx.map f ≫ L.e.hom) ≫ L.e.inv ≫ L.C.cx.map β = _ by simp)
  have zero : Ψ (t.eval (fun r => algebraMap Z (End Y) (c r)) fun w i => L.map (C.hecke .univ w i)) = 0 :=
    nul _ (((ResolutionSupport.null_iff_rankAt_zero.1 ⟨a₁.hom, a₂.hom, fun y => congr($(kill).hom y)⟩).postcomp _).precomp _)
  refine (mul_eq_zero.1 (tf _ (Eq.trans ?_ zero))).resolve_right (pow_ne_zero k ne)
  clear zero kill
  clear_value Ψ
  unfold Terms.eval
  induction t with
  | nil => simp
  | cons a t ih =>
    have : (a.2.map fun w => L.map (C.hecke .univ w.1 w.2)).prod = L.map (W a.2) := by rw [map_list_prod, List.map_map]; rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_mul, add_smul, ih, map_add, ← Algebra.smul_def, map_smulₛₗ,
      this, Ψm (W a.2), word, smul_smul, mul_assoc]

theorem sees {Th : Theory E O} (H : Pa.Imports) (h1 : Th.ComplexesTheorems) (gv : Pa.toEnds.Gives Th) : Sees Pa Th := by
  intro F S _ hS n Z R B' _ _ _ _ _ δ φ x eq on int t c kill
  have A := h1.atLevel hS n
  have seed := on.near.seed
  obtain ⟨B, _, _, _, y, g, _, fl, rfl⟩ := exists_flat_pt p x
  have ce := (y.centre_map g).symm
  have par : CyclicPatchedModules.IsPar (.id (S.Tor (n + 1))) := ⟨.id _, fun _ => rfl⟩
  have cm (I : Ideal (S.𝔸 O (n + 1))) : I.comap (push O (.id _)) = I := by ext; rw [Ideal.mem_comap, push_id]
  obtain ⟨z, hz⟩ := H.exists_seedWord hS.toFull.ample hS.l2.hypP par (𝔰 := (y.map g).centre) (by rwa [cm])
  have ad : Pa.IsAdapted (.id _) y.centre y.centre z := ce ▸ ⟨hz.letter, hz.unit, fun i => (hz.polar i).imp fun l h =>
    ⟨h.1, h.2.1, fun j m => Ideal.map_le_of_le_comap (seed.eis_le.trans (cm _).ge) (h.2.2 j m)⟩⟩
  have sy : S.IsSeedPt (y.pull (.id _)).centre := by rwa [Pt.pull_id, ce]
  obtain ⟨v, df⟩ := H.defines hS.polar (fun _ => true) par sy ad
  rw [Pt.pull_id] at df
  obtain ⟨r, b, -, hb, -⟩ := (H.at' hS.toFull _).framed (n := 0) (.id _) ⟨.id _, fun _ => rfl⟩ fun _ => true
  have ht := (H.isCyc hS.polar (fun _ => true) (x := y) (ce ▸ seed) fl).height r b hb
  have ny : S.Near y := ⟨ResolutionSupport.complete y (seed.eis_le.trans ce.ge), ce ▸ seed⟩
  have T0 : Th.T (y.map g) = ⊥ := by
    rw [eq_bot_iff, ← on.eq_bot, A.T_map y g ny on.near, A.sheet_map y g ny on.near]
    exact Ideal.map_mono fun r h => (A.mem_sheet y ny fl r).2 ⟨0, fun b _ => Ideal.mem_sup_left (Ideal.mul_mem_left _ _ h)⟩
  generalize Pa.toEnds.hat (fun _ => true) y = I at df ht
  have art (R' : Type) [CommRing R'] [IsLocalRing R'] [IsArtinianRing R'] (q : R →+* R') [IsLocalHom q] : I.map (q.comp g) = ⊥ ∧
      ∀ w ∉ S, ∀ i, q (g (v ((Pa.ch (.id (S.Tor (n + 1)))).hecke _ (F.prime w) i))) = q ((Th.hecke (y.map g) (F.prime w)).coeff i) := by
    obtain ⟨-, id, V⟩ := df R' (q.comp g) (by
      obtain ⟨k, h⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R').1 ‹_›
      exact ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono (map_maximalIdeal_le _) k).trans h.le)⟩)
    have nil := AdicCompletionLimits.nil_map seed q
    have nr := AdicCompletionLimits.near_of_nil nil
    rw [← Pt.centre_map _ q] at hz
    have T := (gv.T_eq hS _ nil).symm.trans (A.T_map _ q on.near nr)
    rw [T0, Ideal.map_bot] at T
    have bot := H.ideal_eq hS.polar (fun _ => true) hz (by rwa [Pt.pull_id])
    rw [Pt.pull_id] at bot
    replace bot := bot.trans T
    refine ⟨id.symm.trans bot, fun w hw i => sub_eq_zero.1 (bot.le ((V _).iff.1 ?_))⟩
    have := H.val_hecke hS.polar hz (by rwa [Pt.pull_id]) hw i
    rwa [Pt.pull_id, ← gv.hecke_eq hS _ ⟨nil, T⟩ w hw,
      A.hecke_map _ q on.near ⟨nr, by rw [A.sheet_map _ q on.near nr, on.eq_bot, Ideal.map_bot]⟩ w hw, Polynomial.coeff_map] at this
  refine Killed.eval_eq_zero H hS.toFull (CyclicPatchedModules.isSupport_ends _) (H.oneModule hS.polar _ par sy ad fl) df (m := n * (r + 1) + r)
    (WithTop.add_right_cancel ENat.one_ne_top (ht.trans (by push_cast; ring : _ = ((n * (r + 1) + r : ℕ) : ℕ∞) + 1))).ge
    (fun a h => AdicCompletionLimits.eq_of_artinian_localHom fun R' _ _ _ q _ => ((art R' q).1.le (Ideal.mem_map_of_mem _ h)).trans (map_zero q).symm) int
    (fun w hw i => ResolutionSupport.comm_word H hS.toFull (CyclicPatchedModules.isSupport_ends _) hz.letter hw i y)
    (fun w hw i => AdicCompletionLimits.eq_of_artinian_localHom fun R' _ _ _ q _ => (art R' q).2 w hw i) eq.symm ?_
  convert kill using 1
  have cd := card_uBasis hS hb
  have pos : 1 ≤ F.d * (n + 1 + 1).choose 2 := Nat.mul_pos (d_pos F) (Nat.choose_pos (by omega))
  rw [topDeg, CyclicPatchedModules.topDeg, Nat.cast_add (_ - 1), Nat.cast_sub pos, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
  zify at cd ⊢
  linear_combination (n + 1 : ℤ) * cd
end ArtinAllFields.Top
