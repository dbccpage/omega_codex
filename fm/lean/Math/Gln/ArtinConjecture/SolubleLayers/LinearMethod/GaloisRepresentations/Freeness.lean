import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.Ranks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingBounds.Generators
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingBounds.UniversalCharacter
noncomputable section
namespace ArtinSoluble.L.Rep.Rows
open R hiding Setting
open IsLocalRing Iwasawa R.Divides
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]
variable {Y : SelmerModules X} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (P : Split Y θ)
  {L : D.Layer} {Q : Finset D.Probe} {m m' : ℕ} {C : Type} [CommRing C] {x : PrimeSpectrum (BoundaryRing D X.Λbar)} {b : Bool}
  {S : Set (Place p)} [IsFiniteZpModule p (Cl D.K.toSubgroup S)] {U : OpenSubgroup (Cl D.K.toSubgroup S)}
  [Fintype (D.GK ⧸ L.sub)] {η : D.GK →* C} {I : Ideal C}

theorem blk_algebraMap {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    (z : ι → D.GK ⧸ L.sub → A) : Free.blk η (fun i g => algebraMap A B (z i g)) = Free.blk η z := by
  ext; simp only [Free.blk, algebraMap_smul]

theorem map_blk {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra A C] (f : C →+* B)
    (h : ∀ a, f (algebraMap A _ a) = algebraMap _ _ a) (z : ι → D.GK ⧸ L.sub → A) (i) :
    f (Free.blk η z i) = Free.blk (f.toMonoidHom.comp η) z i := by
  simp [Free.blk, Algebra.smul_def, h]

theorem rels_eq [Algebra (Iwasawa X.Λ D.Γ) C] (w) : Y.rels w L Q m η.toHomUnits =
    .span C ((fun z q => Free.blk η z (.inr q)) '' {z | Annihilates (Y.W w) L.sub Q m z}) := by
  obtain rfl : ‹Fintype (D.GK ⧸ L.sub)› = .ofFinite _ := Subsingleton.elim _ _
  unfold SelmerModules.rels Free.blk
  refine congrArg (Submodule.span C) (Set.ext fun v => ?_)
  simp only [Set.mem_image, Set.mem_setOf_eq, MonoidHom.coe_toHomUnits, eq_comm (a := v)]

variable (L m x b η) in
structure Near [Algebra (BoundaryRing D X.Λ) C] : Prop where
  kill : algebraMap _ C ((boundaryRingReduction X).u ^ m) = 0
  unit : ∀ t, (boundaryRingReduction X).π t ∉ x.asIdeal → IsUnit (algebraMap _ C t)
  triv : ∀ g ∈ L.sub, η g = 1
  branch : ∀ g, IsNilpotent (η g - D.branch C b g)

theorem near [Algebra (BoundaryRing D X.Λ) C] (f : Level (BoundaryRing D X.Λ) U →+* C) (h : ∀ a, f (algebraMap (BoundaryRing D X.Λ) _ a) = algebraMap _ _ a)
    (hm : f (algebraMap _ _ ((boundaryRingReduction X).u ^ m)) = 0) (hf : ∀ t, (boundaryRingReduction X).π t ∉ x.asIdeal → IsUnit (f (algebraMap _ _ t)))
    (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) (le : m ≤ m') : Near L m' x b (f.toMonoidHom.comp (eta _ b U)) := by
  rw [h, map_pow] at hm
  refine ⟨(map_pow _ _ _).trans (pow_eq_zero_of_le le hm), fun t k => h t ▸ hf t k,
    fun g k => (congrArg f (eta_eq_one hU k)).trans f.map_one, isNilpotent_eta f ⟨m, zero_dvd_iff.1 (hm ▸ pow_dvd_pow_of_dvd ?_ m)⟩⟩
  exact (map_dvd ((algebraMap (BoundaryRing D X.Λ) C).comp ((algebraMap (Iwasawa X.Λ D.Γ) _).comp (algebraMap X.Λ _))) X.u_dvd_p).trans
    (map_natCast _ p).dvd

variable [Algebra (Iwasawa X.Λ D.Γ) C] (hl : Y.relabel.lam = 1) (hL : L.Admissible X.n) (hQ : L.Sufficient (under x) Q)
include hl hL hQ

include P in
theorem fittLe_bot (f : Level (BoundaryRing D X.Λ) U →+* C) (h : ∀ a, f (algebraMap (Iwasawa X.Λ D.Γ) _ a) = algebraMap _ _ a)
    (hm : f (algebraMap _ _ ((boundaryRingReduction X).u ^ m)) = 0) (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) (le : m ≤ m') :
    FittLe (Y.rels true L Q m' (f.toMonoidHom.comp (eta _ b U)).toHomUnits) (rk D.toR - 1) ⊥ := by
  have r1 := rk_pos D.toR
  have r2 := rk_le_card hQ
  rw [rels_eq]
  refine fittLe_of (Q.card - rk D.toR + 1) (by rw [Fintype.card_coe]; omega) fun e z t hz => ?_
  obtain ⟨d, hd⟩ : ∃ d, ∀ (C : Type) [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C] (f : Level (BoundaryRing D X.Λ) U →+* C),
      (∀ a, f (algebraMap (Iwasawa X.Λ D.Γ) _ a) = algebraMap _ _ a) → f d = (Matrix.of fun q => (e q).elim
        (fun i q => Free.blk (f.toMonoidHom.comp (eta _ b U)) (z i) (.inr q)) fun i => Pi.single (t i) 1).det := by
    refine ⟨(Matrix.of fun q => (e q).elim (fun i q => Free.blk (eta _ b U) (z i) (.inr q)) fun i => Pi.single (t i) 1).det,
      fun C _ _ f h => (f.map_det _).trans (congrArg _ (Matrix.ext fun q r => ?_))⟩
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    cases e q
    · exact map_blk f h _ _
    · simp only [Sum.elim_inr, Pi.single_apply, apply_ite f, f.map_one, f.map_zero]
  rw [← hd C f h, Ideal.mem_bot, ← zero_dvd_iff, ← hm]
  obtain ⟨O, _, φ, h1, h2, h3⟩ := exists_gauss (boundaryRingReduction X) m (Cl D.K.toSubgroup S ⧸ U.toSubgroup)
  let _ := (φ.comp (algebraMap (BoundaryRing D X.Λ) _)).toAlgebra
  let _ := (φ.comp (algebraMap (Iwasawa X.Λ D.Γ) _)).toAlgebra
  have : IsScalarTower (Iwasawa X.Λ D.Γ) (BoundaryRing D X.Λ) O := .of_algebraMap_eq fun _ => rfl
  have n := near (b := b) φ (fun _ => rfl) h1 h2 hU le
  obtain ⟨l, -, -, k⟩ := P.exists_whole (x := ⊥) hl hL (hQ.anti (under_bot.le.trans bot_le)) n.kill n.unit n.triv n.branch
  obtain ⟨y, hy, -⟩ := k L (by rw [under_bot]; exact Cube.mem_layers_bot.2 ⟨le_top, hQ.splits⟩) le_rfl n.triv
  refine map_dvd f (h3 _ ((hd O φ fun _ => rfl).trans (det_eq_zero (Sum.elim (fun i => y i ∘ .inr) fun i => Pi.single (t i) 1)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]; omega) _ fun q => ?_)))
  change (e q).elim _ _ ∈ _
  rcases e q with i | i
  · refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft O O Sum.inr)
      (hy (Submodule.subset_span ⟨_, hz i, rfl⟩)))
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨.inl j, rfl⟩
  · exact Submodule.subset_span ⟨.inr i, rfl⟩

variable [Algebra (BoundaryRing D X.Λ) C] [IsScalarTower (Iwasawa X.Λ D.Γ) (BoundaryRing D X.Λ) C] (n : Near L m x b η) (s : Bool)
include n

theorem exists_gens (h : ∀ z : Q → _, (∀ q, Annihilates (P.W s) L.sub Q m (z q)) →
      complementaryMinor (.of fun q => Free.blk η (z q)) (Charts.sel ∅) ∈ I) :
    ∃ l l' : Fin (rk D.toR) → Q → C,
      Y.rels false L Q m η.toHomUnits ≤ Y.rels true L Q m η.toHomUnits ⊔ (.span C (.range l) ⊔ .span C (.range l')) ∧
      FittLe (Y.rels true L Q m η.toHomUnits ⊔ .span C (.range l)) 0 I := by
  obtain ⟨l, a, k, -⟩ := P.exists_whole hl hL hQ n.kill n.unit n.triv n.branch
  simp only [rels_eq]
  refine ⟨fun i q => Free.blk η (l s i) (.inr q), fun i q => Free.blk η (l (!s) i) (.inr q), ?_, ?_⟩
  · have := Submodule.map_mono (f := LinearMap.funLeft C C (Sum.inr : Q → Q ⊕ Q)) k
    simp only [Free.rows, iSup_bool_eq, Submodule.map_sup, Submodule.map_span, Set.image_image, ← Set.range_comp] at this
    refine this.trans (sup_le_sup le_rfl ?_)
    cases s
    exacts [(sup_comm _ _).le, le_rfl]
  · refine fittLe_zero (g := fun z q => Free.blk η z (.inr q)) (A := {z | Annihilates (P.W s) L.sub Q m z})
      (sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)) fun z hz => by simpa only [complementaryMinor_empty] using! h z hz
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, P.annihilates hQ s hz, by simp only [blk_algebraMap]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, a s i, rfl⟩

theorem fittLe_rk {L₀} (h₀ : L₀ ∈ Cube.layers ⊤ Q (Cube.harmlessSet (under x))) (le : L ≤ L₀) (hη : ∀ g ∈ L₀.sub, η g = 1)
    (h : ∀ z : Q → _, (∀ q, Annihilates (P.W s) L.sub Q m (z q)) → ∀ J,
      complementaryMinor (.of fun q => Free.blk η (z q)) (Charts.sel J) ∈ I) : FittLe (Y.rels true L Q m η.toHomUnits) (rk D.toR) I := by
  obtain ⟨l, a, -, k⟩ := P.exists_whole hl hL hQ n.kill n.unit n.triv n.branch
  obtain ⟨y, hy, k⟩ := k L₀ h₀ le hη
  rw [rels_eq]
  refine fittLe_of (Q.card - rk D.toR) (by rw [Fintype.card_coe, Nat.sub_add_cancel (rk_le_card hQ)]) fun e z t hz => ?_
  obtain ⟨J, hJ⟩ := k s e
  obtain ⟨c, hc⟩ := exists_factor e fun i => hy (Submodule.subset_span ⟨_, hz i, rfl⟩)
  have m : c ∈ I := by
    rw [← I.mul_unit_mem_iff_mem hJ, ← hc]
    convert h (fun q => (e q).elim (fun j i g => algebraMap _ _ (z j i g)) (l s)) (fun q => ?_) J using 4 with q
    · cases e q
      exacts [(blk_algebraMap _).symm, rfl]
    · cases e q
      exacts [P.annihilates hQ s (hz _), a s _]
  have := I.mem_of_dvd ⟨_, hc (fun i => Sum.elim 0 (Pi.single (t i) 1)) (Charts.sel ∅)⟩ m
  rw [complementaryMinor_empty] at this
  convert this using 2
  ext q r
  simp only [Matrix.of_apply, Matrix.toCols₂_apply]
  cases e q <;> rfl

end ArtinSoluble.L.Rep.Rows
