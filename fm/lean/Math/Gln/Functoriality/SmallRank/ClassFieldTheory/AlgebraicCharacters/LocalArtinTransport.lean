import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero WeilDeligneTheory.F
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
lemma val_eq {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex c f) (h : PlaceLiesOverAlong₂ c v w) (hs : Function.Surjective f) (a) :
    Valued.v (f a) = Valued.v a := by
  obtain ⟨e, -, he⟩ := hf.val h
  obtain ⟨π, hπ⟩ := ex_pi w
  obtain ⟨b, hb⟩ := hs π
  have b0 : b ≠ 0 := by rintro rfl; exact π.ne_zero (hb.symm.trans (map_zero _))
  have := he b
  rw [hb, completion_ord_eq_iff.1 hπ, show Valued.v b = _ from completion_valued_eq_exp_neg_ord₂ (Units.mk0 b b0), ← exp_nsmul, exp_inj] at this
  have : (e : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) (b := od (Units.mk0 b b0)) (by
    simpa using this.symm)
  rw [he, show e = 1 by exact_mod_cast this, pow_one]
end
structure Tp (x x' : Pt) (s : G) (σ : x.k ≃+* x'.k) (F : x.K ≃+* x'.K) : Prop where
  res : ∀ a, (σ a : Qb) = s a
  pl : x'.P = s • x.P
  ex : Ex σ.toRingHom F.toRingHom
variable {x x' : Pt} {s : G} {σ : x.k ≃+* x'.k} {F : x.K ≃+* x'.K}
lemma Tp.ov (h : Tp x x' s σ F) : PlaceLiesOverAlong₂ σ.toRingHom x.v x'.v := liesOver_of_smul_eq _ s h.res h.pl
lemma exists_localTransport (h1 : ∀ a, (σ a : Qb) = s a) (h2 : x'.P = s • x.P) : ∃ F, Tp x x' s σ F :=
  (PlaceLiesOverAlong₂.equiv (liesOver_of_smul_eq σ.toRingHom s h1 h2)).imp fun _ h => ⟨h1, h2, h⟩
lemma Tp.val (h : Tp x x' s σ F) (a) : Valued.v (F a) = Valued.v a := val_eq h.ex h.ov F.surjective a
lemma Tp.gal (h : Tp x x' s σ F) {g : G} : g ∈ Gal x'.k ↔ s⁻¹ * g * s ∈ Gal x.k := by
  simp only [mem_Gal]
  refine ⟨fun H a ha => ?_, fun H b hb => ?_⟩
  · have := H _ (σ ⟨a, ha⟩).2
    rw [h.res] at this
    simp [this]
  · obtain ⟨a, e⟩ := σ.surjective ⟨b, hb⟩
    have e : b = s a := (congrArg Subtype.val e).symm.trans (h.res a)
    have := congrArg s (H a a.2)
    simpa [e] using this
lemma Tp.D (h : Tp x x' s σ F) {g : G} : g ∈ x'.D ↔ s⁻¹ * g * s ∈ x.D :=
  and_congr (by rw [h.pl]; exact mem_Dec_smul) h.gal
lemma Tp.q (h : Tp x x' s σ F) : Nat.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) = Nat.card (𝓞 x'.k ⧸ x'.P.under (𝓞 x'.k)) := by
  rw [x.ov, x'.ov, ← h.ov]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ)
    (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective _).symm).toEquiv
lemma Tp.frob (h : Tp x x' s σ F) {g : G} (H : IsFrob x.k x.P (s⁻¹ * g * s)) : IsFrob x'.k x'.P g := by
  refine ⟨h.gal.2 H.1, fun y => ?_⟩
  rw [← h.q, h.pl, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, mul_smul, smul_pow'] using H.2 (s⁻¹ • y)
lemma Tp.nm (h : Tp x x' s σ F) {y y' : Pt} {τ E} (h' : Tp y y' s τ E) (l : x.IsLocalExtension y) (l' : x'.IsLocalExtension y') (b) :
    x'.nm y' (E b) = F (x.nm y b) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le l).ex
  obtain ⟨f', hf'⟩ := (liesOver_inclusion_of_le l').ex
  have e1 := hf'.comp h.ex
  rw [show (inc l'.1).comp σ.toRingHom = τ.toRingHom.comp (inc l.1) from RingHom.ext fun a => Subtype.ext
    ((h.res a).trans (h'.res (inc l.1 a)).symm)] at e1
  rw [localNorm_eq₂ l'.1 hf', localNorm_eq₂ l.1 hf]
  let _ := f.toAlgebra
  let _ := f'.toAlgebra
  rw [Algebra.norm_eq_of_equiv_equiv F E (e1.uniq (h'.ex.comp hf)), F.apply_symm_apply]
lemma Tp.pull (h : Tp x x' s σ F) {y' : Pt} (l' : x'.IsLocalExtension y') : ∃ y τ E, x.IsLocalExtension y ∧ Tp y y' s τ E := by
  let τ := y'.k.equivMap (s⁻¹ : G).toAlgHom
  let y := ptP (y'.k.map (s⁻¹ : G).toAlgHom) τ.toLinearEquiv.finiteDimensional x.P x.max
  obtain ⟨E, hE⟩ := exists_localTransport (x := y) (x' := y') (s := s) (σ := τ.symm.toRingEquiv) (fun a => by
    obtain ⟨b, rfl⟩ := τ.surjective a
    exact (congrArg Subtype.val (τ.symm_apply_apply b)).trans (s.apply_symm_apply b).symm) (l'.2.symm.trans h.pl)
  exact ⟨y, _, E, ⟨fun a ha => ⟨_, l'.1 (σ ⟨a, ha⟩).2, by rw [h.res]; exact s.symm_apply_apply a⟩, rfl⟩, hE⟩
abbrev un {A B : Type} [Field A] [Field B] (f : A →+* B) : Aˣ →* Bˣ := Units.map f.toMonoidHom
lemma Tp.isPhi (h : Tp x x' s σ F) {φ : x.Kˣ →* Ab x.D} (hp : IsPhiL x φ) {φ' : x'.Kˣ →* Ab x'.D}
    (key : ∀ a (g : x.D) (g' : x'.D), (g : G) = s⁻¹ * g' * s →
      (φ' (un F.toRingHom a) = toAb g' ↔ φ a = toAb g)) : IsPhiL x' φ' := by
  have m1 : ∀ g ∈ x.D, s * g * s⁻¹ ∈ x'.D := fun g hg => h.D.2 (by simpa [mul_assoc])
  have su : ∀ a', ∃ a, un F.toRingHom a = a' := fun a' => ⟨un F.symm.toRingHom a', Units.ext (by simp)⟩
  refine ⟨fun π g' hπ e => ?_, fun y' hy' => ?_⟩
  · obtain ⟨π, rfl⟩ := su π
    exact h.frob (hp.1 π ⟨_, h.D.1 g'.2⟩ ((h.val π).symm.trans hπ) ((key π _ g' rfl).1 e))
  obtain ⟨y, τ, E, hy, t⟩ := h.pull hy'.1
  have hy2 : x.Ab y := ⟨hy, fun a ha b hb => by
    have := t.D.1 (hy'.2 _ (m1 a ha) _ (m1 b hb))
    rwa [show s⁻¹ * (s * a * s⁻¹ * (s * b * s⁻¹) * (s * a * s⁻¹)⁻¹ * (s * b * s⁻¹)⁻¹) * s =
      a * b * a⁻¹ * b⁻¹ by group] at this⟩
  refine ⟨fun a g' e => ?_, fun g' => ?_⟩
  · obtain ⟨a, rfl⟩ := su a
    rw [t.D, (hp.2 y hy2).1 a ⟨_, h.D.1 g'.2⟩ ((key a _ g' rfl).1 e)]
    refine ⟨fun ⟨b, e⟩ => ⟨un E.toRingHom b, (congrArg F e).trans (h.nm t hy hy'.1 b).symm⟩,
      fun ⟨b, e⟩ => ⟨un E.symm.toRingHom b, F.injective (e.trans ?_)⟩⟩
    rw [← h.nm t hy hy'.1]; simp
  obtain ⟨a, g, e, hg⟩ := (hp.2 y hy2).2 ⟨_, h.D.1 g'.2⟩
  refine ⟨_, ⟨_, m1 g g.2⟩, (key a g _ (by group)).2 e, t.D.2 ?_⟩
  change s⁻¹ * ((s * g * s⁻¹)⁻¹ * g') * s ∈ y.D
  rw [show s⁻¹ * ((s * g * s⁻¹)⁻¹ * g') * s = (g : G)⁻¹ * (s⁻¹ * g' * s) by group]; exact hg
lemma Tp.phi (t : Tp x x' s σ F) (h : LocRec) (a : x.Kˣ) (g : x.D) (g' : x'.D)
    (e : (g' : G) = s * g * s⁻¹) (ha : localArtinMap₂ x a = toAb g) : localArtinMap₂ x' (un F.toRingHom a) = toAb g' := by
  obtain ⟨C, -, hF⟩ := exists_galoisAbelianization_conj (H := x.D) (H' := x'.D) s fun g hg => t.D.2 (by simpa [mul_assoc])
  obtain ⟨C', -, hF'⟩ := exists_galoisAbelianization_conj (H := x'.D) (H' := x.D) s⁻¹ fun g hg => by simpa using t.D.1 hg
  have u : ∀ a, un F.symm.toRingHom (un F.toRingHom a) = a := fun a => Units.ext (by simp)
  have := t.isPhi (φ' := (C.comp (localArtinMap₂ x)).comp (un F.symm.toRingHom)) (phi_spec h x) fun a g g' e => by
    rw [MonoidHom.comp_apply, u]
    exact ⟨fun e' => by
      obtain ⟨g₁, eg⟩ := toAb_surj (localArtinMap₂ x a)
      let g₂ : x'.D := ⟨s * g₁ * s⁻¹, t.D.2 (by simp [mul_assoc])⟩
      rw [MonoidHom.comp_apply, eg, hF g₁ g₂ rfl] at e'
      rw [← hF' g' g (by rw [e, inv_inv]), ← e', eg, hF' g₂ g₁ (by simp [g₂, mul_assoc])],
    fun e' => (congrArg C e').trans (hF _ _ (by rw [e]; group))⟩
  rw [(h _).unique (phi_spec h _) this, MonoidHom.comp_apply, u]
  exact (congrArg C ha).trans (hF _ _ e)
theorem Tp.rc (t : Tp x x' s σ F) (h : CFT) (w : x.W) : ∃ w' : x'.W, (w' : G) = s * w * s⁻¹ ∧
    weilReciprocityMap x' w' = un F.toRingHom (weilReciprocityMap x w) := by
  have := t.phi h.lr _ (weilGroupInclusion x w)⁻¹ ⟨s * (w : G)⁻¹ * s⁻¹, t.D.2 (by
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      (inv_mem (weilGroup_le_loc w.2) : (w : G)⁻¹ ∈ x.D))⟩ rfl (localArtinMap_weilReciprocityMap h x w)
  have m := inv_mem (mem_weilGroup_iff_exists_isDeg.2 ⟨_, phi_deg (phi_spec h.lr x') this⟩)
  refine ⟨⟨_, m⟩, by group, phi_inj h.le (phi_spec h.lr _) ((localArtinMap_weilReciprocityMap h x' _).trans (Eq.trans ?_ this.symm))⟩
  exact congrArg toAb (Subtype.ext (inv_inv _))
end WeilDeligneTheory.A
