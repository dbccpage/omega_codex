import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.RieszProjector
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.DiagramChase
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.Supports
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Crossing
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.SummandFrame
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open OperatorProjectors IsLocalRing
variable {p N n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {B C L : Type} [CommRing B] [CommRing C] [Field L] {x : StageRingProduct R →+* A} {u : A}

namespace OperatorProjectors
section
variable {H : Type} {κ : Type*} [AddCommGroup H] [Module C H] {g : B →+* C} {a : κ → Module.End C H} {z : κ} {Q Q' : Polynomial B} {I I' : Ideal B}
  {v v' : FreeAlgebra B κ → B} {c c' : H} (h : Cut g a z Q I v c)
include h

theorem Cut.same (k : Cut g a z Q' I' v' c') : ∃ r : C, c' = r • c := k.eigen.elim fun ζ e => h.fix ζ _ e.1 e.2 ▸ h.span c'

theorem Cut.of_comm {w} (k : Commute (act g a w) (a z)) : act g a w c = g (v w) • c := by
  obtain ⟨ζ, u, e⟩ := h.eigen
  rw [← h.val, ← aeval_map (act g a w) (f := a z) (fun h => congr($k.eq h)), h.fix ζ _ u e]
end

theorem isSplit_ker {Y Z : ArtinAllFields.OperatorCalculus.Cx A} {r : Y ⟶ Z} (h : ∀ k, IsSplitEpi (r.f k)) : CyclicPatchedModules.IsSplit (Limits.kernel.ι r) r :=
  ⟨Limits.kernel.condition r, fun k =>
    have t := (h k).exists_splitEpi.some
    have s := ShortComplex.Splitting.ofExactOfSection _ ((ShortComplex.exact_kernel r).map (HomologicalComplex.eval _ _ k)) t.section_
      t.id ((HomologicalComplex.eval _ _ k).map_mono (Limits.kernel.ι r))
    ⟨s.r, s.s, s.f_r, s.s_g, s.id⟩⟩

theorem betti_mid {P Y Z : ArtinAllFields.OperatorCalculus.Cx A} {i : P ⟶ Y} {r : Y ⟶ Z} (sp : CyclicPatchedModules.IsSplit i r) : (∃ r, Betti u P r) → (∃ r, Betti u Z r) → ∃ r, Betti u Y r := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨fun j => b j + a j, fun j => ?_⟩
  obtain ⟨k, ha⟩ := ha j
  obtain ⟨l, hb⟩ := hb j
  exact ⟨k + l, ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq (ArtinAllFields.OperatorCalculus.RieszCalculus.ghost (α := u ^ l • 𝟙 Y) (β := u ^ k • 𝟙 Y) (CyclicPatchedModules.Compression₂.weakKer sp) (by simpa using hb.precomp r) (by simpa using ha.postcomp i))
    (by simp [pow_add, mul_smul])⟩
end OperatorProjectors

def Datum.torChr (y : Datum N (StageRingProduct R) S) (x : StageRingProduct R →+* A) (a : S.Tor N) : Aˣ := ∏ i, (y.map x).δ i (a i)

theorem Datum.exists_dvd_idle_of_not_contributes (y : Datum N (StageRingProduct R) S) (x : StageRingProduct R →+* A) (φ : A →+* L) {d : A} (h : φ d ≠ 0) :
    ∃ u, φ u ≠ 0 ∧ d ∣ u ∧ ∀ J, S.IsFamily J → ¬ S.Contributes (y.torChr (φ.comp x)) J → y.IsNegligibleFamily x u J := by
  have (J : S.Fam N) : ∃ r, φ r ≠ 0 ∧ (S.IsFamily J → ¬ S.Contributes (y.torChr (φ.comp x)) J → y.IsNegligibleFamily x r J) := by
    by_cases! k : ∀ a ∈ S.U, y.torChr (φ.comp x) (S.torusElementOfFamily J a) = 1
    · exact ⟨d, h, fun f c => (c ⟨f, k⟩).elim⟩
    obtain ⟨a, m, ne⟩ := k
    refine ⟨x (∏ i, (y.δ i (S.torusElementOfFamily J a i) : StageRingProduct R)) - 1, fun e => ne (Units.ext ?_), fun _ _ => ⟨a, m, dvd_rfl⟩⟩
    rw [φ.map_sub, φ.map_one, sub_eq_zero, map_prod, map_prod] at e
    rw [torChr, Units.coe_prod]; exact e
  choose r ne k using this
  obtain ⟨s, a, b⟩ : ∃ s, φ s ≠ 0 ∧ ∀ J, r J ∣ s :=
    ⟨∏ J, r J, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun J _ => ne J, fun J => Finset.dvd_prod_of_mem r (Finset.mem_univ J)⟩
  exact ⟨d * s, by simp [h, a], dvd_mul_right .., fun J f c => (k J f c).imp fun _ e => ⟨e.1, (e.2.trans (b J)).mul_left d⟩⟩

variable [IsLocalRing A] [IsNoetherianRing A]

namespace Num
theorem supp_isSupp (𝒮 : Set (S.Fam N)) (m) : D.X.IsSupp (D.lev S m) (D.supp 𝒮 m) := fun _ ⟨J, k, I, e, s⟩ _ t =>
  ⟨J, k, I, e, fun v m => ⟨(s v m).1.trans (t v m).1, fun i => ((s v m).2 i).trans ((t v m).2 i)⟩⟩

theorem faces_isSupp (𝔈 m) : D.X.IsSupp (D.lev S m) (D.faces n n' S 𝔈 m) := D.X.isSupp_allow (D.isLev S m)

section
variable [NeZero N] {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (full : S.Full) (l : Pat.IsLim StageUltrafilter₃ x) {𝒜 𝒜' : ℕ → Set (Pos D.K)} (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m))
include ok full l su

theorem akin (su' : ∀ m, D.X.IsSupp (D.lev S m) (𝒜' m)) (h : ∀ m I, IsFamily N I → ¬ y.IsNegligibleFamily x u (D.fam N S m I) → (I ∈ 𝒜 m ↔ I ∈ 𝒜' m)) :
    (∀ r, Betti u (D.patchedFlagComplex x 𝒜' y) r → Betti u (D.patchedFlagComplex x 𝒜 y) r) ∧ ∀ {C : Type} [CommRing C] (φ : A →+* C) j, IsUnit (φ u) →
      Eqv (fun T => hm φ j (D.patchedOperatorEnd x 𝒜 T y)) fun T => hm φ j (D.patchedOperatorEnd x 𝒜' T y) := by
  have s (m) : D.X.IsSupp (D.lev S m) ((𝒜 ⊓ 𝒜') m) := fun I k J s => ⟨su m I k.1 J s, su' m I k.2 J s⟩
  obtain ⟨k, a⟩ := D.exists_isog_pow_ores_of_idle (u := u) ok full l (inf_le_left : 𝒜 ⊓ 𝒜' ≤ _) (fun m => ⟨su m, s m⟩) fun m I k f => by_contra fun c => k.2 ⟨k.1, (h m I f c).1 k.1⟩
  obtain ⟨k', b⟩ := D.exists_isog_pow_ores_of_idle (u := u) ok full l (inf_le_right : 𝒜 ⊓ 𝒜' ≤ _) (fun m => ⟨su' m, s m⟩) fun m I k f => by_contra fun c => k.2 ⟨(h m I f c).2 k.1, k.1⟩
  refine ⟨fun r h => a.betti.2 (b.betti.1 h), fun φ j un => ?_⟩
  have un (k : ℕ) : IsUnit (φ (u ^ k)) := map_pow φ u k ▸ un.pow k
  exact (eqv_isog φ j a (un _) (D.carries_ores_operator inf_le_left fun m => ⟨su m, s m⟩)).trans (eqv_isog φ j b (un _) (D.carries_ores_operator inf_le_right fun m => ⟨su' m, s m⟩)).symm

theorem equivalent_chart_complex_of_interior_point (nb : y.Numbered) (h : 𝒜' = ⊥ ∨ 𝒜' = ⊤) (φ : A →+* C) (k : C →+* L) [IsLocalHom k] (disc : IsUnit (φ (x y.disc)))
    (int : S.IsInterior (y.torChr ((k.comp φ).comp x))) (j) :
    Eqv (fun T => hm φ j (D.patchedOperatorEnd x 𝒜 T y)) fun T => (HomologicalComplex.homologyMap (D.sop 𝒜' (φ.comp x) y T) j).hom := by
  obtain ⟨u, ne, -, i⟩ := y.exists_dvd_idle_of_not_contributes x (k.comp φ) (disc.map k).ne_zero
  obtain ⟨c, e, cc, ic⟩ := D.compare_ord ok (factorsThroughGerm_of_isLim l) h nb
  refine ((D.akin (𝒜' := 𝒜') ok full l su (by rcases h with rfl | rfl <;> exact fun _ _ m _ _ => m) fun m I f c =>
    (c (i _ (D.isFamily_fam f m) (int _))).elim).2 φ j (.of_map k _ ne.isUnit)).trans ((eqv_isog φ j ic (map_pow φ _ e ▸ disc.pow e) cc).symm.trans ?_)
  exact eqv_nat j (nonempty_patF_comp_tens_iso x φ).some _
end

variable [NeZero n] [NeZero n']

theorem mem_faces {I : Pos D.K} (f : IsFamily (n + n') I) {m b} (e : D.fam (n + n') S m I = faceFam S _ n b) (𝔈) : I ∈ D.faces n n' S 𝔈 m ↔ b ∈ 𝔈 := by
  have st : IsStd (D.lev S m) I (Face.endType n n' b) := by
    rintro _ ⟨v, hv, rfl⟩
    refine (D.fam_spec (S := S) f m ⟨v, hv⟩).trans ?_
    ext i; cases b <;> simp [e, faceFam, Face.endType, Fin.exists_iff] <;> grind
  have ty : D.X.HasType (D.lev S m) I (Face.endType n n' b) := fun v k => by simp [st v k]
  refine ⟨fun h => ?_, fun h => ⟨⟨_, ⟨b, rfl⟩, ty⟩, fun T s => ⟨b, h, D.X.type_unique (D.isLev S m) s ty⟩⟩⟩
  obtain ⟨c, k, e⟩ := h.2 _ st
  have := congr(0 ∈ $e)
  cases b <;> cases c <;> first | exact k | simp [Face.endType, NeZero.ne n, NeZero.pos n] at this

include D in
theorem faceFam_mem (b c) : faceFam S (n + n') n c ∈ S.ends (endsAt n b) (n + n') ↔ c = b := by
  have := NeZero.pos n
  have := NeZero.pos n'
  obtain ⟨v⟩ : Nonempty S.primes := by
    by_contra e
    have z (q) (k : q ∈ D.lev S 0) : False := k.elim fun v k => e ⟨v, k.1⟩
    simpa using D.X.type_unique (D.isLev S 0) (I := fun _ => ∅) (T := ∅) (T' := {0}) (fun q k => (z q k).elim) fun q k => (z q k).elim
  constructor
  · intro h
    obtain ⟨m, a, e, k⟩ := h.2 {i | i.1 < n ↔ c} fun _ => rfl
    have k0 := k ⟨0, by omega⟩ a
    have kn := k ⟨n, by omega⟩
    simp only [Finset.mem_filter_univ, endsAt, Function.update_apply, Fin.lt_def] at e k0 kn
    clear k h
    cases b <;> cases c <;> grind
  · rintro rfl
    refine ⟨⟨_, fun _ => ⟨rfl, fun _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩⟩, fun J e => ⟨⟨n, by omega⟩, ‹_›, ?_⟩⟩
    rw [← e v]
    cases c <;> simp [faceFam, endsAt, Fin.lt_def]

variable (x) (y : Datum (n + n') (StageRingProduct R) S) (b : Bool)

theorem face_op : Carries (D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅)) (fun T => D.patchedOperatorEnd x _ T y) fun T => D.patchedOperatorEnd x _ T y :=
  D.carries_ores_operator (D.faces_mono (Set.empty_subset _)) fun m => ⟨D.faces_isSupp _ m, D.faces_isSupp _ m⟩

def onFace (T : D.Ops (n + n') S R) : End (Limits.kernel (D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅))) := Limits.kernel.map _ _ _ _ (D.face_op x y b T).symm

theorem onFace_ι : Carries (Limits.kernel.ι _) (D.onFace x y b) fun T => D.patchedOperatorEnd x _ T y := fun _ => Limits.kernel.lift_ι ..
end Num

variable [NeZero n] [NeZero n'] {y : Datum (n + n') (StageRingProduct R) S}

variable (n n' x y u) in
structure Edge : Prop where
  ok : y.Ok
  full : S.Full
  lim : Pat.IsLim StageUltrafilter₃ x
  nb : y.Numbered
  dvd : p * x y.disc ∣ u
  idle : ∀ J, S.IsFamily J → ¬ y.IsNegligibleFamily x u J → ∃ b, J = faceFam S _ n b

theorem exists_edge (ok : y.Ok) (full : S.Full) (l : Pat.IsLim StageUltrafilter₃ x) (nb : y.Numbered) (φ : A →+* L) (ne : φ (p * x y.disc) ≠ 0)
    (h : ∀ J, S.Contributes (y.torChr (φ.comp x)) J → ∃ b, J = faceFam S _ n b) : ∃ u, φ u ≠ 0 ∧ Edge n n' x u y :=
  (y.exists_dvd_idle_of_not_contributes x φ ne).imp fun _ k => ⟨k.1, ok, full, l, nb, k.2.1, fun J f c => h J (not_not.1 (mt (k.2.2 J f) c))⟩

namespace Edge
variable (h : Edge n n' x u y) (b : Bool)
include h

theorem face : letI r := D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅)
    CyclicPatchedModules.IsSplit (Limits.kernel.ι r) r ∧ (∃ k, Betti u (Limits.kernel r) k) ∧ (∃ k, Betti u (D.patchedFlagComplex x (D.faces n n' S {b}) y) k) ∧ ∀ i > 0, Subsingleton ((Limits.kernel r).X i) := by
  have up {d} (dv : d ∣ u) {Y : ArtinAllFields.OperatorCalculus.Cx A} (h : ∃ r, Betti d Y r) : ∃ r, Betti u Y r := h.imp fun r hr i => (hr i).imp fun k hk => by
    obtain ⟨c, rfl⟩ := dv
    rw [mul_comm, mul_pow, mul_smul]; exact hk.smul _
  obtain ⟨y₁, y₂, sum, a, c⟩ := h.ok.exists_sum h.nb
  obtain ⟨e, k⟩ := D.face_ord h.lim h.ok a c sum b
  have sp := isSplit_ker k.split
  refine ⟨sp, up h.dvd k.betti, betti_mid sp (up h.dvd k.betti) ?_, fun i pos => ?_⟩
  · refine (up ((dvd_mul_left ..).trans h.dvd) (D.betti_and_perf_ocx h.ok (factorsThroughGerm_of_isLim h.lim) (.inl rfl) h.nb).1).imp
      (D.akin (𝒜' := ⊥) h.ok h.full h.lim (D.faces_isSupp ∅) (fun _ _ m _ _ => m) fun m I f c => ?_).1
    exact (h.idle _ (D.isFamily_fam f m) c).elim fun _ e => D.mem_faces f e ∅
  · have : Subsingleton ((D.patchedFlagComplex x (D.faces n n' S {b}) y).X i) := Tot.subsingleton_patF_obj_X_of_isZero x _ i fun _ => Tot.isZero_cx_X_of_pos _ pos
    obtain ⟨r, -, e, -⟩ := sp.2 i
    exact Function.Surjective.subsingleton (f := r.hom) fun z => ⟨_, congr($(e).hom z)⟩

theorem exists_cuts [ArtinSoluble.CA.IsCNL B] {f : A →+* B} {z : D.Ops (n + n') S R} {j : ℤ} {I : Bool → Ideal B} {t : ∀ b, End (D.patchedFlagComplex x (D.supp (S.ends (endsAt n b) (n + n'))) y) → B}
    (df : ∀ b, ArtinAllFields.OperatorCalculus.Defines f (maximalIdeal B) (D.patchedOperatorEnd x _ z y) j (I b) (t b)) :
    ∃ (v : Bool → FreeAlgebra B (D.Ops (n + n') S R) → B) (V : Polynomial B), (∀ b T, v b (.ι B T) = t b (D.patchedOperatorEnd x _ T y)) ∧ V.Monic ∧
      ∀ q, ArtinAllFields.OperatorCalculus.Mod.Drazin V q → ∀ b (C : Type) [CommRing C] (g : B →+* C), IsUnit (g (f u)) →
        ∃ c, Cut g (fun T => hm (g.comp f) j (D.patchedOperatorEnd x (D.faces n n' S {b}) T y)) z (q * .X) (I b) (v b) c := by
  have ak (b : Bool) := D.akin (u := u) h.ok h.full h.lim (D.supp_isSupp (S.ends (endsAt n b) (n + n'))) (D.faces_isSupp (n := n) (n' := n') {b}) fun m I f c => by
    obtain ⟨c, e⟩ := h.idle _ (D.isFamily_fam f m) c
    rw [D.mem_faces f e, D.mem_supp_iff f m (CyclicPatchedModules.isSupport_ends _), e]; exact D.faceFam_mem b c
  choose v V a mo k using fun b => exists_cut (fun T => D.patchedOperatorEnd x _ T y) z (df b) ((ak b).1 _ (h.face D b).2.2.1.choose_spec)
  refine ⟨v, V true * V false, a, (mo _).mul (mo _), fun q d b C _ g un => ?_⟩
  have dv : V b ∣ V true * V false := by cases b <;> simp
  exact ((ak b).2 (g.comp f) j un).cut (k b q ⟨dv.trans d.1, fun y => (d.2 y).of_isCoprime_of_dvd_left dv⟩ C g un)

theorem occurs [IsLocalRing C] {f : A →+* B} {g : B →+* C} (k : C →+* L) [IsLocalHom k] (un : IsUnit (g (f u))) {b' z j Q I I' v v' c c'}
    (ct : Cut g (fun T => hm (g.comp f) j (D.patchedOperatorEnd x (D.faces n n' S {b}) T y)) z Q I v c)
    (ct' : Cut g (fun T => hm (g.comp f) j (D.patchedOperatorEnd x (D.faces n n' S {b'}) T y)) z Q I' v' c') (ne : ¬ I'.map g ≤ I.map g) {w}
    (top : act (k.comp g) (fun T => hm ((k.comp g).comp f) j (D.onFace x y b T)) w = 0)
    (next : act (k.comp g) (fun T => hm ((k.comp g).comp f) (j + 1) (D.onFace x y b' T)) w = 0) : k (g (v w)) = 0 := by
  obtain ⟨sp, ⟨_, be⟩, -, ab⟩ := h.face D b
  obtain ⟨sp', ⟨_, be'⟩, -, ab'⟩ := h.face D b'
  by_contra nz
  refine ne fun a m => (ct.ann a).1 <| chase g j (g.comp f) sp sp' (D.onFace_ι x y b) (D.face_op x y b) (D.onFace_ι x y b') (D.face_op x y b')
    (w := Polynomial.aeval (FreeAlgebra.ι B z) Q * w) (faint_act g j k f be un ab _ (by rw [map_mul, top, mul_zero]))
    (faint_act g _ k f be' un ab' _ (by rw [map_mul, next, mul_zero])) (.of_map k _ (Ne.isUnit nz)) ?_ fun s => ?_
  · rw [map_mul, act_aeval]; exact ct.val w
  · rw [map_mul, act_aeval, Module.End.mul_apply, (ct'.span _).choose_spec, smul_comm, (ct'.ann a).2 m, smul_zero]

end ArtinAllFields.EF.Sh.Edge
