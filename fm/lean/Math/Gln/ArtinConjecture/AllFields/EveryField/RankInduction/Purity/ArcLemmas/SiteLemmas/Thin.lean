import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.Word
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.Rings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.WordProjector
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
open CategoryTheory IsLocalRing Sh Sh.OperatorProjectors _root_.ArtinAllFields.OperatorCalculus
open ArtinSoluble.CA (IsCNL)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A B C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [CommRing B] [IsCNL B] [CommRing C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A} {y : Datum (n + 1) (StageRingProduct R) S} {Ω : Type*} [Monoid Ω]

theorem thin_of {Λ B₀ Q : Type} [CommRing Λ] [CommRing B₀] [IsCNL B₀] [CommRing Q] {Y₀ : ArtinAllFields.OperatorCalculus.Cx Λ} {Y : ArtinAllFields.OperatorCalculus.Cx A} {δ : Λ →+* A} (L : Lift δ Y₀ Y) {f : A →+* B} {u : Λ →+* B₀}
    {h : B₀ →+* B} [IsLocalHom h] (eq : f.comp δ = h.comp u) {z j I v} (one : OneModule u z j) (df : Defines u (maximalIdeal B₀) z j I v) {ψ : B →+* Q} (fl : (ψ.comp h).Flat)
    {l} {ρ : Q →+* C} (a : AlongRegularLocalRings ⊥ l) (b : AlongRegularLocalRings (I.map (ψ.comp h)) l) (su : Function.Surjective ρ) (ker : RingHom.ker ρ = .ofList l) : Thin f (L.map z) j (ρ.comp ψ) := fun m i ne => by
  obtain ⟨m₀, min⟩ := ArtinAllFields.OperatorCalculus.exists_summand one.cuts.riesz
  obtain ⟨ε, t⟩ := df.top m₀ min
  obtain ⟨k, -⟩ := m₀.baseChange L eq (by rw [maximalIdeal_comap]; exact one.cuts.riesz) m
  have r : CyclicPatchedModules.CommonCurve.IsRes m₀.P j I := ⟨fun _ => ⟨inferInstance, inferInstance⟩, t.above,
    (CyclicPatchedModules.Compression₂.isTop_iff t.above).2 ⟨ε, t.surj, fun v => by rw [CyclicPatchedModules.boundary₂, Submodule.bot_smul, sup_bot_eq]; exact t.exact v⟩, fun i l => (CyclicPatchedModules.Compression₂.exactAt_iff i).1 (one.exact m₀ i l.ne)⟩
  have := (exact_quot (Ex.GoodMapLemmas.isRes_tens r fl) a b su ker ne).of_iso
    ((tens ρ).cx.mapIso ((Tot.tens_comp h ψ).some.app m₀.P).symm ≪≫ (Tot.tens_comp ψ ρ).some.app ((tens h).cx.obj m₀.P))
  exact (HomologicalComplex.exactAt_iff_isZero_homology ..).2 (this.isZero_homology.of_iso (((tens (ρ.comp ψ)).F.mapHomotopyEquiv k).toHomologyIso i).symm)

theorem tame_word {O : Type} [CommRing O] [IsCoef p O] {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O} (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large) {δ : ArtinAllFields.Pt O (S.Tor (n + 1)) A} {f : A →+* B}
    (seed : S.IsSeedPt (δ.map f).centre) {z} (hz : Pa.IsSeedWord (.id (S.Tor (n + 1))) (δ.map f).centre z) (tf : tors O _ ≤ RingHom.ker δ) {w : B} (nw : ¬ IsUnit w)
    (fl : (((Ideal.Quotient.mk (.span {w})).comp f).comp (Ideal.Quotient.lift _ δ tf)).Flat) (e) {Y : ArtinAllFields.OperatorCalculus.Cx A} (L : Lift δ ((Pa.ch (.id (S.Tor (n + 1)))).Y (S.ends e (n + 1))) Y)
    {Z} (ze : L.map ((Pa.ch (.id (S.Tor (n + 1)))).word _ z) = Z) : Tame (C := C) p w (Pa.toEnds.hat e (δ.map f)) (Thin f Z (CyclicPatchedModules.topDeg F (n + 1))) := by
  subst ze
  obtain ⟨B₀, _, _, _, u, h, _, ch, eq, col⟩ := exists_base _ seed
  replace col := col_mk.1 (col (tors O _) _ (mt Ideal.span_singleton_eq_top.1 nw)
    (.of_lift (fun a m => (congrArg ((Ideal.Quotient.mk (.span {w})).comp f) (tf m)).trans (map_zero _)) ((congrArg RingHom.Flat (Ideal.Quotient.ringHom_ext (by rfl))).mp fl)))
  rw [eq, ArtinAllFields.Pt.centre_map] at hz
  have one := re.imports.oneModule hS.polar e (x := u) (δ := .id _) ⟨.id _, fun _ => rfl⟩ (by rw [ArtinAllFields.Pt.pull_id]; exact ch.near.seed)
    ⟨hz.letter, hz.unit, fun i => (hz.polar i).imp fun l h => ⟨h.1, h.2.1, fun j m => Ideal.map_le_of_le_comap (ch.near.seed.eis_le.trans (MC.MainConjecturePropagation.comap_push_id ..).ge) (h.2.2 j m)⟩⟩ ch.flat
  have := (re.imports.isCyc hS.polar e ch.near.seed ch.flat).cm
  obtain ⟨v, df, -⟩ := ScalarKoszulComplex.word_defines re hS ch.near.seed hz e
  obtain ⟨v', df', -⟩ := ScalarKoszulComplex.word_defines re hS (y := u.map h) (eq ▸ seed) (z := z) (by rwa [ArtinAllFields.Pt.centre_map]) e
  have d : Defines (u.map h) (maximalIdeal B) (Pa.on (.id _) e z) (CyclicPatchedModules.topDeg F (n + 1)) ((Pa.toEnds.hat e u).map h) (h ∘ v) := fun C _ g ⟨k, nil⟩ => by
    rw [Ideal.map_map]
    exact df C (g.comp h) ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono ((Ideal.map_map h g).ge.trans (Ideal.map_mono (map_maximalIdeal_le h))) k).trans nil.le)⟩
  intro Q _ _ _ ψ c zw hp
  rw [eq, (df'.unique (maximalIdeal_le_jacobson _) d).1, Ideal.map_map]
  obtain ⟨s, un, k⟩ := kill_tors u (ψ.comp h) (fun a m => (congrArg ψ (RingHom.congr_fun eq a)).symm.trans ((congrArg (ψ.comp f) (tf m)).trans (map_zero _))) hp
  have fl := flat_of_col (col_comp col c ((Ideal.span_singleton_le_iff_mem _).2 zw)) un k
  exact fun ne => ⟨cm_flat fl ne, fun l ρ a b su ker => thin_of L eq one df fl a b su ker⟩

variable {D 𝒪} (C) in
theorem exists_single [IsCNL A] [Algebra A B] [IsLocalRing C] {δ : ArtinAllFields.Pt (Pat.OO W) (S.Tor (n + 1)) A} [IsLocalHom δ] (h : MC.MainConjecturePropagation.AtSeed B x y δ) {m m'} [NeZero m] [NeZero m']
    (hN : m + m' = n + 1) {τ : Ω → D.Ops (n + 1) S R} {𝔐} (cells : Cells D 𝒪 x τ 𝔐) {w : B} (nw : ¬ IsUnit w)
    (fl : (((Ideal.Quotient.mk (.span {w})).comp (algebraMap A B)).comp (Ideal.Quotient.lift _ δ h.tf)).Flat) :
    letI f := algebraMap A B; letI I := (Pat.real 𝒪.κ).toEnds.hat (endsAt m false) (δ.map f); letI j := Sh.top (n + 1) D.K
    ∃ (χ : D.Ops (n + 1) S R → B) (Φ : (B →+* C) → Prop), Tame p w I Φ ∧
      (∀ g, Φ g → IsUnit (g (f (p * x y.disc))) → (∀ J ∈ MC.MainConjecturePropagation.contributingFamilies δ ((maximalIdeal C).comap g), ∃ b, J = faceFam S _ m b) → I ≤ (maximalIdeal C).comap g →
        Single ⟨D.patchedFlagComplex ((g.comp f).comp x) (D.faces m m' S {false}) y, fun T => D.patchedOperatorEnd _ _ (τ T) y⟩ 𝔐 (fun T => g (χ (τ T))) j (I.map g)) ∧
      ∀ (L : Type) [Field L] (g : B →+* L), MC.MainConjecturePropagation.contributingFamilies δ (RingHom.ker g) = ∅ → 𝒪.Th.sheet (δ.map f) ≤ RingHom.ker g → ∃ c,
        (∀ v ∉ S.primes, ∀ k, hm (g.comp f) j (D.patchedOperatorEnd x ⊥ (D.hecke _ S R v k) y) c = g ((𝒪.Th.hecke (δ.map f) v).coeff k) • c) ∧
        ∀ T (r : L), hm (g.comp f) j (D.patchedOperatorEnd x ⊥ T y) c = r • c → g (χ T) = r := by
  have := h.finite
  obtain ⟨z, hz⟩ := h.exists_word 𝒪
  obtain ⟨la, ap, lt⟩ : ∃ la, List.Forall₂ (fun a => D.Approx x (T := S) (δ ∘ a)) z la ∧ ∀ a ∈ la, ∃ l : S.LevelClassGroup → A, CyclicPatchedModules.IsLetter l ∧ D.Approx x l a := by
    choose! la ap using fun (l : S.LevelClassGroup → S.𝔸 (Pat.OO W) (n + 1)) (k : CyclicPatchedModules.IsLetter l) => D.exists_approx h.lim (k.map δ)
    exact ⟨z.map la, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun l m => ap l (hz.letter l m)), List.forall_mem_map.2 fun l m => ⟨_, (hz.letter l m).map δ, ap l (hz.letter l m)⟩⟩
  obtain ⟨t, df, he⟩ := D.word_defines 𝒪 h.large h.ok h.lim h.under (algebraMap A B) h.seed hz ap (endsAt m false)
  obtain ⟨L, ze, -⟩ := D.word_lift 𝒪 h.ok h.lim h.under ap hz.letter (S.ends (endsAt m false) _)
  have tame := tame_word (C := C) 𝒪.real h.large h.seed hz h.tf nw fl _ L ze
  rw [← show Sh.top (n + 1) D.K = CyclicPatchedModules.topDeg F (n + 1) by rw [Sh.top, D.deg_eq]; rfl] at tame
  have su := D.supp_isSupp (S.ends (endsAt m false) (n + 1))
  refine ⟨fun T => t (D.patchedOperatorEnd x _ T y), _, tame, fun g th un fa le => ?_, fun L _ g int on => ?_⟩
  · obtain ⟨u, r, un, be, eq⟩ := ends_face D hN h.ok h.large.1 h.lim h.nb (g.comp (algebraMap A B)) un
      (fun J c => fa J (by rw [← ker_residue]; exact h.mem_fams_ker_of_contributes ((residue C).comp g) c)) false
    exact single df be un th (Ideal.map_le_of_le_comap le) (cells.wk h.lim h.ok su lt) fun i => (eq i).imp fun _ c T => c (τ T)
  obtain ⟨⟨u, r, un, be⟩, eq⟩ := h.interior (D := D) int su
  have e : endsAt m false = fun _ => true := Function.update_eq_self_iff.2 rfl
  obtain ⟨_, -, k⟩ := ScalarKoszulComplex.word_defines 𝒪.real h.large h.seed hz (endsAt m false)
  obtain ⟨c, a, b⟩ := exists_vec (fun T => D.patchedOperatorEnd x (D.supp (S.ends (endsAt m false) (n + 1))) T y) _ df be un ((k e).1.trans on) (eq _)
  exact ⟨c, fun v n k => (a _ (he v n k).1).trans (congrArg (· • c) ((RingHom.sub_mem_ker_iff g).1 (on ((he v n k).2 e)))), b⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
