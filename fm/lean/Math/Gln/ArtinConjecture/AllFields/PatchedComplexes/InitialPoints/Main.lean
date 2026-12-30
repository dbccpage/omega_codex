import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.KatzFunction
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Ends
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Conjugation
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}

theorem down_pushWord {Γ' : Type} [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] (φ : Γ →ₜ* Γ') {δ : S.Tor N →ₜ* Γ} {δ'} (eq : δ' = φ.comp δ) {z}
    (h : ∀ l ∈ z, IsLetter l) (k) : Pa.down δ' k (pw φ z) = pw φ (Pa.down δ k z) := by
  simp only [eq, Patched.down, pw, List.map_map, ← PolarWords.map_tail]
  exact List.map_congr_left fun l m => PolarWords.conv_push (φ := φ) (h l m) _

theorem conv_of (χ ψ : T.LevelClassGroup →ₜ* Γ) (μ) : conv (shift χ μ) (fun g => of O (ψ g)) = push O (χ * ψ) μ • fun g => of O (ψ g) := funext fun g => by
  rw [Pi.smul_apply, smul_eq_mul, mul_comm (push O _ μ), ← integ_of, ← (letter_of ψ).integ_smul, conv]
  exact congrArg _ (funext fun a => by simp [mul_comm])

theorem coprod_id : ContinuousMonoidHom.coprod (.inl Γ T.LevelClassGroup) (.inr _ _) = .id _ := ContinuousMonoidHom.ext fun _ => by simp

theorem coprod_map (a : S.Tor N →ₜ* Γ) (b : T.LevelClassGroup →ₜ* T.LevelClassGroup) : ContinuousMonoidHom.coprod (.comp (.inl Γ T.LevelClassGroup) a) (.comp (.inr _ _) b) = a.prodMap b :=
  ContinuousMonoidHom.ext fun _ => by simp

theorem isFFinite_stalk [IsLocalRing R] {x : Pt O (S.Tor N) R} (h : S.IsStalkPt x) : FFinite p R := by
  have := h.stalk.cnl
  have := h.closed
  exact Stalk.isFFinite p h.stalk.surj

variable (H : Pa.Imports) (hS : S.Polar)
include H hS

theorem katz_eis (𝔰 : Ideal (S.𝔸 O (n + 2))) (s : S.IsSeedPt 𝔰) (k : ℕ) :
    ∃ (θ : S.BoundedMeasures 𝔰) (θ' : S.BoundedMeasures (𝔰.comap (push O (S.trunc _)))), Pa.toEnds.IsKatz θ ∧ Pa.toEnds.IsKatz θ' ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (n + 2) × S.LevelClassGroup) R), Pa.toEnds.IsPointOfLocus (fun _ => true) y.fst →
        y.fst.centre ≤ 𝔰 → S.GlobalCharacterIdeal O (Fin.last _) ⊔ S.eis O _ ^ k ≤ RingHom.ker y.fst → Associated (θ.val S y)
          (θ'.val S (y.pull ((S.trunc _).prodMap (.id _))) * (y.pull (mulTw le_rfl (Fin.last _))).zp S.zeta) := by
  have := s.prime
  obtain ⟨z', h'⟩ : ∃ z', Pa.IsSeedWord _ _ z' := ⟨_, seedWord_spec H hS s.trunc⟩
  obtain ⟨a, sp⟩ := exists_splitAt (δ := .comp (.inl _ S.LevelClassGroup) (S.trunc _)) H hS h' (fun _ => true) k
  obtain ⟨z, w, h, -, dn⟩ := exists_above H hS (𝔰 := 𝔰) par_id (by rwa [comap_id])
    (word_map h' (S.trunc _) (δ' := .comp (.id _) (S.trunc _)) rfl par_id.trunc s.prime s.trunc le_rfl).1 a
  obtain ⟨θ, t⟩ := exists_katzOf H hS h fun _ => true
  obtain ⟨θ', t'⟩ := exists_katzOf H hS h' fun _ => true
  refine ⟨θ, θ', isKatz H hS h t, isKatz H hS h' t', fun y on le ker => ?_⟩
  obtain ⟨B, bz, -, m⟩ := bdry H hS (fun _ => true) (par_inl (N := n + 2) (Γ := S.LevelClassGroup))
  obtain ⟨c, b⟩ := bz S le_rfl
  have lt := letter_of (O := O) (.inr (S.Tor (n + 2)) S.LevelClassGroup)
  replace b := b _ lt
  rw [conv_of, mulTw_eq, Z_smul H hS.toAmple _ le_rfl lt] at b
  have o : IsEisensteinNeighbourhoodPoint (𝔰.comap (push O (S.trunc _))) (y.pull (.comp (.inl _ S.LevelClassGroup) (S.trunc _))) := by
    rw [← Pt.pull_pull]; exact .of_le (AdicCompletionLimits.nil_of_isArtinianRing on.1.1.trunc) fun _ m => le m
  have v := val_sandwich (sp o (by
    rw [← Pt.pull_pull]
    refine (Ideal.map_le_iff_le_comap (f := push O (S.trunc _))).1 (le_trans ?_ (le_sup_right.trans ker))
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono (le_sup_left.trans eis_succ.ge) k))
    (Pa.on _ _ (pw (.inl _ S.LevelClassGroup) w)) (val_of H hS h' t' le_rfl o (.inr _ _))
  rw [← on_sand_eq_pow_mul_mul_pow, ← pushWord_pushWord, show sandwichWord a _ _ = Pa.down (.inl _ S.LevelClassGroup) (n + 1) (pw (.inl _ S.LevelClassGroup) z) from ?_] at v; swap
  · rw [down_pushWord (.inl _ S.LevelClassGroup) (δ := .id _) (δ' := .inl _ S.LevelClassGroup) rfl h.letter, dn]; exact (map_sand_eq_sand_map ..).symm
  rw [katz_eq H hS h t le_rfl on le (m (ad_of_word (word_push h par_inl on.1.1 le)) (le_sup_left.trans ker) b ((v.smul _).smul _)),
    associated_isUnit_mul_left_iff ((c.isUnit.map _).map _), mul_comm]
  exact .mul_mul (.of_eq (congrArg (θ'.val S <| y.pull ·) (ContinuousMonoidHom.ext fun _ => by simp))) ((H.ample_zeta hS.toAmple).map (y.pull _))

theorem conj_aux {g} (A : S.ConjBy S g) {c} (hc : c = torMap (n + 1) A.onH) {𝔰 𝔰' : Ideal (S.𝔸 O (n + 1))} {z z'} {θ : S.BoundedMeasures 𝔰} {θ' : S.BoundedMeasures 𝔰'} {e}
    (h : Pa.IsSeedWord (.id _) 𝔰 z) (h' : Pa.IsSeedWord (.id _) 𝔰' z') (t : Pa.IsKatzOf e z θ) (t' : Pa.IsKatzOf e z' θ')
    (eq : pw c z' = z.map (· ∘ A.onCl)) (δ : S.Tor (n + 1) →ₜ* Γ) (χ : S.LevelClassGroup →ₜ* Γ) (y : Pt O Γ R) (o : IsEisensteinNeighbourhoodPoint 𝔰 (y.pull δ))
    (o' : IsEisensteinNeighbourhoodPoint 𝔰' ((y.pull δ).pull c)) (bot : OperatorCalculus.ideal y (Pa.on δ e (pw δ z)) (topDeg F (n + 1)) = ⊥) :
    Associated (θ'.val S (y.pull ((δ.comp c).coprod (χ.comp A.onCl)))) (θ.val S (y.pull (δ.coprod χ))) := by
  obtain ⟨i, -, u, un, k⟩ := val_conj H hS A (congrArg δ.comp hc) (z := pw δ z)
    (List.forall_mem_map.2 fun l m => PolarWords.letter_push (φ := δ) (h.letter l m)) (cuts_push H hS h e o)
  generalize A.onCl = σ at *
  rw [Pt.pull_pull] at o'
  have v := val_of H hS h' t' le_rfl o' (χ.comp σ)
  have v' := k (letter_of χ) (val_of H hS h t le_rfl o χ)
  rw [← pushWord_pushWord, eq, show pw δ (z.map (· ∘ σ)) = (pw δ z).map (· ∘ σ) by simp only [pw, List.map_map, Function.comp_def]] at v
  rw [val_unique v v' (i.trans bot)]; exact associated_unit_mul_left _ _ un

theorem katz_conj {g} (A : S.ConjBy S g) {𝔰 : Ideal (S.𝔸 O (n + 1))} (s : S.IsSeedPt 𝔰) :
    ∃ (θ : S.BoundedMeasures 𝔰) (θ' : S.BoundedMeasures (𝔰.comap (push O (torMap _ A.onH)))), Pa.toEnds.IsKatz θ ∧ Pa.toEnds.IsKatz θ' ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R), Pa.toEnds.IsPointOfLocus (fun _ => true) y.fst →
        y.fst.centre ≤ 𝔰 → Associated (θ'.val S (y.pull ((torMap _ A.onH).prodMap A.onCl))) (θ.val S y) := by
  obtain ⟨z, h, h₁⟩ := exists_conj H hS A s
  have s' := A.isSeedPt hS.hypU s
  have c : (torMap (n + 1) A.onH).comp (torMap _ A.inv.onH) = .id _ := ContinuousMonoidHom.ext fun t => funext fun i => A.onH_inv (t i)
  have h' := word_map h₁ (torMap _ A.inv.onH) (δ' := .id _) (ContinuousMonoidHom.ext fun t => funext fun i => (A.inv_onH (t i)).symm) par_id s'.prime
    (by rwa [comap_id]) fun a m => by rwa [Ideal.mem_comap, Ideal.mem_comap, push_push, c, push_id] at m
  obtain ⟨θ, t⟩ := exists_katzOf H hS h fun _ => true
  obtain ⟨θ', t'⟩ := exists_katzOf H hS h' fun _ => true
  refine ⟨θ, θ', isKatz H hS h t, isKatz H hS h' t', fun y on le => ?_⟩
  have := conj_aux H hS A rfl h h' t t' (by rw [pushWord_pushWord, c, pushWord_id]) (.inl _ S.LevelClassGroup) (.inr _ _) y (.of_le on.1 le)
    (.of_le (AdicCompletionLimits.nil_of_isArtinianRing (by rw [Pt.centre_pull]; exact A.isSeedPt hS.hypU on.1.1)) (by rw [Pt.centre_pull]; exact Ideal.comap_mono le))
    ((ideal_on_topDeg_eq_T_pull H hS (ad_of_word (word_push h par_inl on.1.1 le)) _).trans on.2)
  rwa [coprod_id, coprod_map, Pt.pull_id] at this

theorem on_conj {g} (A : S.ConjBy S g) [IsLocalRing R] [IsArtinianRing R] {x : Pt O (S.Tor (n + 1)) R} (on : Pa.toEnds.IsPointOfLocus (fun _ => true) x) :
    Pa.toEnds.IsPointOfLocus (fun _ => true) (x.pull (torMap _ A.onH)) ∧
      ∀ w ∉ S, Pa.toEnds.hecke (x.pull (torMap _ A.onH)) (F.prime w) = Pa.toEnds.hecke x (F.prime (g • w)) := by
  obtain ⟨z, h, h'⟩ := exists_conj H hS A on.1.1
  obtain ⟨i, k, -⟩ := val_conj H hS A (δ := .id _) (δ' := torMap _ A.onH) rfl h.letter ((inv H hS (fun _ => true) n).art (ad_of_word h)).1
  rw [ideal_on_topDeg_eq_T_pull H hS (ad_of_word h), Pt.pull_id, on.2] at i
  refine ⟨⟨AdicCompletionLimits.nil_of_isArtinianRing h'.seed, (ideal_on_topDeg_eq_T_pull H hS (ad_of_word h') _).symm.trans i⟩, fun w hw => Polynomial.ext fun j => ?_⟩
  simpa only [Pt.pull_id] using val_unique (val_hecke_topDeg_eq_coeff H hS (ad_of_word h') hw j) (k w hw (val_hecke_topDeg_eq_coeff H hS (ad_of_word h) (mt (A.lev w).1 hw) j)) i

section
variable [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} (h : S.Nil x)
include h

theorem val_seed {w} (hw : w ∉ S) (i) : OperatorCalculus.Val x (Pa.on (.id _) (fun _ => true) (Pa.seedWord x.centre)) (topDeg F (n + 1))
    ((Pa.ch (.id (S.Tor _))).hecke _ (F.prime w) i) ((Pa.toEnds.hecke x (F.prime w)).coeff i) := by
  simpa only [Pt.pull_id] using val_hecke H hS (ad_of_word (seedWord_spec H hS h.1)) ((inv H hS _ n).cuts_seed h) (by rwa [Pt.pull_id]) hw i

theorem ad_below [IsLocalRing R'] {g : R →+* R'} (h' : S.Nil (x.map g)) : IsAdaptedInitialPoint Pa (.id _) (Pa.seedWord x.centre) (x.map g) := by
  simpa only [pushWord_id] using ad_of_word (word_push (x := x.map g) (seedWord_spec H hS h.1) par_id (by rw [Pt.pull_id]; exact h'.1)
    (by rw [Pt.pull_id]; exact x.centre_map_le g))
end

theorem atLevel (n) : Pa.toEnds.AtLevel S (n + 1) where
  T_map e _ _ _ _ _ _ _ _ x g h h' := by
    simpa only [Pt.pull_id] using! (ideal_on_topDeg_eq_T_pull H hS (ad_below H hS h h') e).symm.trans (((inv H hS e n).cuts_seed h).ideal_map g)
  hecke_map x g h o w hw := Polynomial.ext fun i => by
    have a := ad_below H hS h o.1
    simpa only [Pt.pull_id, Polynomial.coeff_map] using val_unique (val_hecke_topDeg_eq_coeff H hS a hw i)
      (((inv H hS _ n).cuts_seed h).val_map g (val_seed H hS h hw i)) (by rw [ideal_on_topDeg_eq_T_pull H hS a, Pt.pull_id]; exact o.2)
  T_congr _ _ h _ _ _ _ x _ := T_congr h x
  step e R _ _ x h := by
    have := h.stalk.cnl
    have := isFFinite_stalk h
    exact (ends_step H hS e h.seed h.stalk).imp fun μ k b => k _ fun j l => Function.update_of_ne l.ne ..
  agree e e' _ _ _ x h := have := h.stalk.cnl; agree H hS e e' h.seed
  T_flat x h := by
    have := h.stalk.cnl
    have := isFFinite_stalk h
    have := isCohenMacaulay_of_isStalk (δ := .id _) h.stalk (by rw [Pt.pull_id]; exact h.seed)
    exact ((inv H hS _ n).isCyc h.seed h.stalk.flat).flat
  central x o a ha := Units.ext (sub_eq_zero.1 (o.2.le (central H hS.toAmple (δ := .id _) ha)))
  hecke_deg x o w hw := ⟨hecke_zero H hS o hw, hecke_le _ _⟩
  hecke_bdd x o := by
    obtain ⟨c, u, y, φ, e, v⟩ := ((inv H hS (fun _ => true) n).cuts_seed o.1).exists_coeff
    refine ⟨c, not_not.2 (.of_mul_eq_one_right u e), fun w hw i => ?_⟩
    rw [val_unique (val_seed H hS o.1 hw i) (v _) o.2, mul_left_comm, ← mul_assoc, e, one_mul]; exact ⟨_, rfl⟩
  hecke_eis _ o iu _ hw _ := H.hecke_eis hS o iu hw
  exists_katz _ s := (exists_katzOf H hS (seedWord_spec H hS s) _).imp fun _ => isKatz H hS (seedWord_spec H hS s)
  katz_eis := katz_eis H hS
  conj := by rintro g a b c R _ _ _ x _ rfl o -; exact on_conj H hS ⟨a, b, c⟩ o
  katz_conj := by rintro g a b c _ rfl 𝔰 s -; exact katz_conj H hS ⟨a, b, c⟩ s

omit hS in
theorem partI : Pa.toEnds.PartI where
  atLevel hS := atLevel H hS.polar
  one hS _ _ _ _ _ h := rank_one H hS h.1
  level := by
    rintro F S T hS hT le n R _ _ _ x nil unr _ rfl o reg - roots
    obtain ⟨z, h⟩ := H.exists_seedWord (δ := S.toTor T (n + 2) le_rfl) hS.1.ample hS.2.hypP (par_toTor le par_id) (𝔰 := x.centre) o.1.1
    rw [← Pt.pull_id x] at nil unr reg
    obtain ⟨o', z', h', v⟩ := H.raise hS.polar hT.polar le par_id (δ₀ := S.toTor T _ le_rfl) rfl nil.1 unr reg o roots h
    refine ⟨by rwa [Pt.pull_id] at o', fun w hw => Polynomial.ext fun i => ?_⟩
    simpa only [Pt.pull_id] using val_unique (val_hecke_topDeg_eq_coeff H hT.polar (ad_of_word h') hw i)
      (v (.hecke w hw i) _ (val_hecke_topDeg_eq_coeff H hS.polar (ad_of_word h) (fun m => hw (le m)) i)) ((ideal_on_topDeg_eq_T_pull H hT.polar (ad_of_word h') _).trans o'.2)

end ArtinAllFields.CyclicPatchedModules.Sd
