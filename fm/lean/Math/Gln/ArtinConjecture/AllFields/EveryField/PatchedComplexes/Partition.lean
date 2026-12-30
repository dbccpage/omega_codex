import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Summand
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.StepFunctionsDense
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.WeakLimits
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open IsLocalRing Polynomial
attribute [local irreducible] patchingFunctor
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {W B : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)] (𝒪 : OrdTh E W) [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [ArtinSoluble.CA.IsCNL B]

namespace Num
variable (x : StageRingProduct R →+* A) (y : Datum N (StageRingProduct R) S) (f : A →+* B)

variable (N S) in
def letters : Set (D.Ops N S R) := {Z | ∃ l la, CyclicPatchedModules.IsLetter l ∧ D.Approx x (T := S) l la ∧ Z = D.katz N S (D.kr 𝒪) S la}

def HasPart (r : Fin (codim N S) → B) (e : D.Ops N S R →₀ B) (val : D.Ops N S R → B → Prop) : Prop :=
  ∀ (C : Type) [CommRing C] [IsLocalRing C] (g : B →+* C) x', x' = (g.comp f).comp x → IsUnit (p : C) →
    S.IsInterior (fun a : S.Tor N => ∏ i, (y.map ((residue C).comp x')).δ i (a i)) → ∀ 𝒜, 𝒜 = ⊥ ∨ 𝒜 = ⊤ →
    ∃ (ι : kosLine (g ∘ r) (top N D.K) ⟶ D.borelChartComplex 𝒜 x' y) (π : _ ⟶ _), ArtinAllFields.OperatorCalculus.Htpy (ι ≫ π) (𝟙 _) ∧
      ArtinAllFields.OperatorCalculus.Htpy (π ≫ ι) (e.sum fun T c => g c • (D.sop 𝒜 x' y T).asHom) ∧ ∀ T v, val T v → ArtinAllFields.OperatorCalculus.Htpy (ι ≫ D.sop 𝒜 x' y T ≫ π) (g v • 𝟙 _)

def Riemann (𝔯 : Ideal B) {T : F.Lev} (μ : ArtinSoluble.Iwasawa B T.LevelClassGroup) (V : (∀ i : StageIndex₂, (Af D.K)ˣ → R i.1) → B) : Prop :=
  ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], 𝔯 ≤ RingHom.ker q → ∃ d, IsUnit (q (f d)) ∧
    ∀ (l : T.LevelClassGroup → A) la, D.Approx x l la → ∀ (𝔟 : Ideal A) (U : OpenSubgroup T.LevelClassGroup) (c : T.LevelClassGroup ⧸ U.toSubgroup → A), (∀ g : T.LevelClassGroup, l g - c g ∈ 𝔟) →
      ∃ b ∈ 𝔟, q (f d) * q (V la - (ArtinSoluble.Iwasawa.proj U μ).coeff.sum fun g a => a * f (c g)) = q (f b)

variable [∀ j, Module.Finite W (R j)] {x f} {y : Datum (N + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (N + 1)) A}

section
open PerfectComplexOperators
open ArtinSoluble.Iwasawa (proj)
variable (ok : y.Ok) (lm : Pat.IsLim StageUltrafilter₃ x) {𝒜 : ℕ → Set (Pos D.K)} (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) {v : End (D.patchedFlagComplex x 𝒜 y) → B}
include ok lm

theorem hasPart_of (full : S.Full) (nb : y.Numbered) (disc : IsUnit (f (x y.disc))) {Λ B₀ : Type} [CommRing Λ] [CommRing B₀] [ArtinSoluble.CA.IsCNL B₀]
    {Y : ArtinAllFields.OperatorCalculus.Cx Λ} {δ : Λ →+* A} (L : ArtinAllFields.OperatorCalculus.Lift δ Y (D.patchedFlagComplex x 𝒜 y)) {z w} (hw : L.map z = PerfectComplexOperators.act D y x su w) {y₀ : Λ →+* B₀} {h : B₀ →+* B}
    [IsLocalHom h] (eq : f.comp δ = h.comp y₀) {j I v₀} (hj : top (N + 1) D.K = j) (one : ArtinAllFields.OperatorCalculus.OneModule y₀ z j)
    (df₀ : ArtinAllFields.OperatorCalculus.Defines y₀ (maximalIdeal B₀) z j I v₀) (df : ArtinAllFields.OperatorCalculus.Defines f (maximalIdeal B) (L.map z) j (I.map h) v)
    (ne : I.map h ≤ RingHom.ker (residue B)) (r : Fin (codim (N + 1) S) → B)
    (kos : ∀ (P : ArtinAllFields.OperatorCalculus.Cx B₀) (ε : P.X j →ₗ[B₀] B₀ ⧸ I), ScalarKoszulComplex.IsRes ε → ∀ (C : Type) [CommRing C] [IsLocalRing C] (g : B →+* C), IsUnit (p : C) →
      S.IsInterior (fun a : S.Tor (N + 1) => ∏ i, (y.map ((residue C).comp ((g.comp f).comp x))).δ i (a i)) →
      Nonempty ((ArtinAllFields.OperatorCalculus.Mod.ho C).obj (kosLine (g ∘ r) j) ≅ (ArtinAllFields.OperatorCalculus.Mod.ho C).obj ((ArtinAllFields.OperatorCalculus.tens (g.comp h)).cx.obj P))) :
    ∃ Q : B[X], Q.eval (v (PerfectComplexOperators.act D y x su w)) = 1 ∧ D.HasPart x y f r (comb w Q) fun Z b => b = v (PerfectComplexOperators.act D y x su Z) ∧
      InWeakClosure₂ A (PerfectComplexOperators.act D y x (isSupp_lev_top D S) '' (PerfectComplexOperators.act D y x su ⁻¹' .range L.map)) (PerfectComplexOperators.act D y x (isSupp_lev_top D S) Z) := by
  subst hj
  obtain ⟨⟨_, be⟩, pf⟩ := D.betti_and_perf_ocx ok (factorsThroughGerm_of_isLim lm) (.inr rfl) nb
  obtain ⟨Q, P, ε, res, o, H⟩ := part_of_stalk (PerfectComplexOperators.act D y x su) (fun Z => PerfectComplexOperators.act D y x (isSupp_lev_top D S) Z) L hw eq one df₀ df ne be disc pf
    (act_res D su)
  refine ⟨Q, o, ?_⟩
  rintro C _ _ g _ rfl up int 𝒜' h𝒜
  obtain ⟨t, ut, is⟩ := PerfectComplexOperators.exists_isog D su lm ok full (g.comp f) int
  exact (H g (by simpa only [map_mul, map_natCast] using up.mul (disc.map g)) is ut (kos P ε res C g up int).some).eqv
    (eqv_tens_act_sop_of_isUnit_disc D lm ok full (g.comp f) int nb (disc.map g) h𝒜) (.refl _)

variable {z : End (D.patchedFlagComplex x 𝒜 y)} {j : ℤ} {I 𝔯 : Ideal B} (df : ArtinAllFields.OperatorCalculus.Defines f (maximalIdeal B) z j I v) (κ : D.KroneckerClassFamily₂ W) {T : F.Lev} (le : S ≤ T)
include df le

theorem val_riemann (sub : I ≤ 𝔯) {μ : ArtinSoluble.Iwasawa B T.LevelClassGroup}
    (mass : ∀ (U : OpenSubgroup T.LevelClassGroup) (q : T.LevelClassGroup ⧸ U.toSubgroup), v (PerfectComplexOperators.act D y x su (D.katz _ S κ T (cellAt D lm q))) - (proj U μ).coeff q ∈ 𝔯) :
    D.Riemann x f 𝔯 μ fun la => v (PerfectComplexOperators.act D y x su (D.katz _ S κ T la)) := fun C _ _ _ q _ z => by
  obtain ⟨d, u, ℓ, un, e⟩ := exists_form df q (sub.trans z)
  refine ⟨d, .of_mul_eq_one_right _ un, fun l la ap 𝔟 U c m => ?_⟩
  have := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  have k := Submodule.smul_top_le_comap_smul_top _ ℓ (PerfectComplexOperators.dense D su lm ok κ le ap c m)
  rw [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] at k
  have e (a) : q (f (ℓ a)) = q (f d) * q (v a) := by rw [e, ← mul_assoc, mul_comm _ u]; exact ((congrArg (· * _) un).trans (one_mul _)).symm
  refine ⟨_, k, ?_⟩
  rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simp only [map_sub, map_sum, ℓ.map_smul, smul_eq_mul, map_mul, e, fun a => (RingHom.sub_mem_ker_iff q).1 (z (mass U a)), mul_sub, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

end

section
open PerfectComplexOperators
variable {D} {T : F.Lev} {V : (∀ i : StageIndex₂, (Af D.K)ˣ → R i.1) → B} {l : T.LevelClassGroup → A} {la : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1}

theorem Riemann.integ {𝔯} {μ : ArtinSoluble.Iwasawa B T.LevelClassGroup} (h : D.Riemann x f 𝔯 μ V) (hl : CyclicPatchedModules.IsLetter (f ∘ l)) (ap : D.Approx x l la) :
    V la - CyclicPatchedModules.integ μ (f ∘ l) ∈ 𝔯 := AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ z => by
  obtain ⟨d, un, h⟩ := h C q z
  obtain ⟨n, k⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal C).1 ‹_›
  have k : maximalIdeal B ^ n ≤ RingHom.ker q := Ideal.le_comap_of_map_le (by
    rw [Ideal.map_pow]; exact (Ideal.pow_right_mono (map_maximalIdeal_le _) n).trans k.le)
  obtain ⟨U, m⟩ := letter_out hl n
  obtain ⟨b, hb, e⟩ := h l la ap ((RingHom.ker q).comap f) U (l ·.out) fun g => by rw [Ideal.mem_comap, map_sub]; exact k (m g)
  have := (RingHom.ker q).sub_mem (un.mul_right_eq_zero.1 (e.trans hb)) (k (hl.integ_spec μ n U (fun a => f (l a.out)) m))
  rwa [sub_sub_sub_cancel_right] at this

theorem Riemann.residue [ArtinSoluble.CA.IsCNL A] {μ : ArtinSoluble.Iwasawa A T.LevelClassGroup} (h : D.Riemann x f (RingHom.ker (residue B)) (ArtinSoluble.Iwasawa.mapCoeff _ f μ) V)
    (hl : CyclicPatchedModules.IsLetter l) (ap : D.Approx x l la) : residue B (V la) = residue B (f (CyclicPatchedModules.integ μ l)) := by
  obtain ⟨d, un, h⟩ := h _ (IsLocalRing.residue B) le_rfl
  refine sub_eq_zero.1 (un.mul_right_eq_zero.1 (CyclicPatchedModules.Sd.eq_zero_of_close ((IsLocalRing.residue B).comp f) fun n => ?_))
  obtain ⟨U, m⟩ := letter_out hl n
  obtain ⟨b, hb, e⟩ := h l la ap _ U (l ·.out) m
  have := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  refine ⟨_, sub_mem hb (hl.integ_spec μ n U (l ·.out) m |> Ideal.mul_mem_left _ d), ?_⟩
  rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _] at e ⊢
  simp only [map_sub, map_mul, map_sum, RingHom.comp_apply, ArtinSoluble.Iwasawa.proj_mapCoeff, MonoidAlgebra.coeff_mapRingHom] at e ⊢
  linear_combination e

theorem HasPart.mono {r e} {val val' : D.Ops (N + 1) S R → B → Prop} (h : D.HasPart x y f r e val) (le : ∀ Z b, val' Z b → val Z b) :
    D.HasPart x y f r e val' := fun C _ _ g x' eq up int 𝒜 k =>
  (h C g x' eq up int 𝒜 k).imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, fun Z b m => h.2.2 Z b (le Z b m)⟩
end

open PerfectComplexOperators in
theorem hasPart_word (large : S.Large) (ok : y.Ok) (nb : y.Numbered) (lm : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) (seed : S.IsSeedPt (δ.map f).centre)
    (tf : tors (OO W) _ ≤ RingHom.ker (δ.map f)) (disc : IsUnit (f (x y.disc))) {Pa : CyclicPatchedModules.Patched E (OO W)} {Th} (re : CyclicPatchedModules.IsReal Pa Th) {z}
    (hz : Pa.IsSeedWord (.id _) (δ.map f).centre z) (ad : Pa.IsAdapted (.id _) (δ.map f).centre (δ.map f).centre z) {𝒜} (su)
    (L : ArtinAllFields.OperatorCalculus.Lift δ ((Pa.ch (.id _)).Y (S.ends (fun _ => true) (N + 1))) (D.patchedFlagComplex x 𝒜 y)) {w v}
    (hw : L.map (Pa.on (.id _) (fun _ => true) z) = PerfectComplexOperators.act D y x su w)
    (df : ArtinAllFields.OperatorCalculus.Defines f (maximalIdeal B) (L.map (Pa.on (.id _) (fun _ => true) z)) (CyclicPatchedModules.topDeg F (N + 1)) (Th.T (δ.map f)) v) :
    ∃ r, Ideal.span (Set.range r) = Th.sheet (δ.map f) ∧ ∃ Q : B[X], Q.eval (v (PerfectComplexOperators.act D y x su w)) = 1 ∧
      D.HasPart x y f r (comb w Q) fun Z b => b = v (PerfectComplexOperators.act D y x su Z) ∧
        InWeakClosure₂ A (PerfectComplexOperators.act D y x (isSupp_lev_top D S) '' (PerfectComplexOperators.act D y x su ⁻¹' .range L.map)) (PerfectComplexOperators.act D y x (isSupp_lev_top D S) Z) := by
  obtain ⟨B₀, _, _, _, y₀, h, _, _, ch, eq⟩ := ScalarKoszulComplex.exists_chart _ seed
  obtain ⟨r, ind, sp⟩ := Ideal.Quotient.mk_surjective.comp_left.exists.1 (ScalarKoszulComplex.exists_gens re large ch)
  rw [eq] at tf df hz ad seed ⊢
  rw [Pt.centre_map] at hz ad
  have ne := (T_le re large seed).1.trans (T_le re large seed).2
  rw [(re.partI.atLevel large N).T_map y₀ h ch.near ⟨Top.ResolutionSupport.complete _ seed.eis_le, seed⟩] at df ne
  obtain ⟨v₀, df₀, -⟩ := word_spec re large ch.near.seed hz ad
  have tf : (tors (OO W) _).map y₀ ≤ RingHom.ker h := Ideal.map_le_of_le_comap tf
  refine ⟨h ∘ r, (ScalarKoszulComplex.span_gens sp tf).trans (ScalarKoszulComplex.sheet_hecke re large ch h).1.symm, D.hasPart_of ok lm su large.toFull nb disc L hw (y₀ := y₀) (h := h) eq
    (by rw [top, D.deg_eq]; rfl) (re.imports.oneModule large _ hz.par (by rw [Pt.pull_id]; exact ch.near.seed) ad ch.flat) df₀ df ne _
    fun P ε res C _ _ g up int => ?_⟩
  obtain ⟨b, bd, -, ub⟩ := ScalarKoszulComplex.exists_off (x := (δ.map f).map g) (by
    convert int using 1
    refine funext fun a => Units.ext ((congrArg ((IsLocalRing.residue C).comp (g.comp f)) (under_chr un a)).trans ?_)
    rw [map_prod, Units.coe_prod]; rfl)
  rw [eq] at ub
  obtain ⟨z₀, e⟩ := ScalarKoszulComplex.loc_eq re large ch (M := (IsUnit.submonoid C).comap (g.comp h)) (g.comp h) (fun a m => (congrArg g (tf m)).trans (map_zero g))
    (fun a k e => show IsUnit _ from e ▸ up.pow k) bd ub
  exact iso_kos res ind sp z₀ e (g.comp h) (·.2)

open PerfectComplexOperators in
set_option maxHeartbeats 1000000 in
theorem hasPart (large : S.Large) (ok : y.Ok) (nb : y.Numbered) (l : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) (seed : S.IsSeedPt (δ.map f).centre)
    (tf : tors (OO W) _ ≤ RingHom.ker (δ.map f)) (disc : IsUnit (f (x y.disc))) (m : ℕ := 1) (pos : m ≠ 0 := by omega) :
    ∃ (r : _) (e : _) (v : D.Ops (N + 1) S R → B) (θ : S.BoundedMeasures (δ.map f).centre),
    letI words := Submonoid.closure (D.letters (N + 1) S 𝒪 x)
    Ideal.span (Set.range r) = 𝒪.Th.sheet (δ.map f) ∧ 𝒪.Th.IsKatz θ ∧ 𝒪.Th.Extends θ ∧
    (D.HasPart x y f r e fun Z b => b = v Z ∧ (Z ∈ words ∨ (∃ w ∉ S.primes, ∃ k, Z = D.hecke _ S R w k) ∨
      ∃ T l la, S.DeepLE T ∧ CyclicPatchedModules.IsLetter l ∧ D.Approx x (T := T) l la ∧ Z = D.katz _ S (D.kr 𝒪) T la)) ∧
    (∀ Z ∈ e.support, Z ∈ words) ∧ residue B (e.sum fun Z c => c * v Z) = 1 ∧ v 1 = 1 ∧
    (∀ Z ∈ words, ∀ Z' ∈ words, residue B (v (Z * Z')) = residue B (v Z * v Z')) ∧
    (∀ w ∉ S.primes, ∀ k, v (D.hecke _ S R w k) - (𝒪.Th.hecke (δ.map f) w).coeff k ∈ 𝒪.Th.sheet (δ.map f)) ∧
    (∀ T l la, S.DeepLE T → CyclicPatchedModules.IsLetter (f ∘ l) → D.Approx x (T := T) l la →
      v (D.katz _ S (D.kr 𝒪) T la) - CyclicPatchedModules.integ (θ.val T ((δ.map f).germ T.LevelClassGroup)) (f ∘ l) ∈ 𝒪.Th.sheet (δ.map f)) ∧
    (∀ T ≥ S, D.Riemann x f (𝒪.Th.sheet (δ.map f)) (θ.val T ((δ.map f).germ T.LevelClassGroup)) fun la => v (D.katz _ S (D.kr 𝒪) T la)) ∧
    (∀ (l : S.LevelClassGroup → A) la, CyclicPatchedModules.IsLetter l → D.Approx x l la → residue B (v (D.katz _ S (D.kr 𝒪) S la)) =
      residue B (f (CyclicPatchedModules.integ (ArtinSoluble.Iwasawa.mapCoeff _ δ (eisMeas N 𝒪.real.imports large)) l))) ∧
    ∃ (z : List (D.Ops (N + 1) S R)) (Q : B[X]), m ∣ z.length ∧ (∀ Z ∈ z, Z ∈ D.letters (N + 1) S 𝒪 x) ∧ e = comb z.prod Q := by
  have re := 𝒪.real
  have su := isSupp_supp₂ D (S.ends (fun _ => true) (N + 1))
  have := ScalarKoszulComplex.under_local ok l un
  have : ArtinSoluble.CA.IsCNL A := have := StageRingComparison.complete l; {}
  have br := IsEventuallySameKroneckerClass.lift (κ := D.kr 𝒪) (D.exists_isEventuallySameKernel 𝒪.κ).choose_spec (𝒮 := S.ends (fun _ => true) (N + 1)) (.inl rfl) ok l un
  generalize 𝒪.real.imports = imp
  generalize Pat.real 𝒪.κ = Pa at re br imp ⊢
  simp only [← act_apply D su] at br
  obtain ⟨L, ze, he⟩ := br
  obtain ⟨z, len, hz, ad⟩ := exists_long re large seed pos
  obtain ⟨v₀, df₀, hk⟩ := word_spec re large seed hz ad
  obtain ⟨θ, K, ex, mass⟩ := exists_mass re large seed df₀ hz
  obtain ⟨G, mul, mem, res⟩ := exists_residual large imp (weak_of_seed seed) df₀ ((T_le re large seed).elim le_trans) ad
  obtain ⟨v₁, df, e₁⟩ := ScalarKoszulComplex.defines_lift L df₀
  obtain ⟨v, df, one, e₂⟩ := defines_one df
  obtain ⟨le₁, le₂⟩ := T_le re large seed
  have vv (a) {b} (h : v₀ a - b ∈ 𝒪.Th.sheet (δ.map f)) : v (L.map a) - b ∈ 𝒪.Th.sheet (δ.map f) := by
    simpa only [sub_add_sub_cancel] using add_mem (le₁ (add_mem (e₂ (L.map a)) (e₁ a))) h
  have vr (a) : residue B (v (L.map a)) = residue B (v₀ a) := (RingHom.sub_mem_ker_iff _).1 (le₂ (vv a (by rw [sub_self]; exact zero_mem _)))
  choose! la ap using fun a m => D.exists_approx l ((hz.letter a m).map δ)
  obtain ⟨w, len, lt, hw⟩ : ∃ w : List (D.Ops (N + 1) S R), m ∣ w.length ∧ (∀ Z ∈ w, Z ∈ D.letters (N + 1) S 𝒪 x) ∧
      L.map (Pa.on (.id _) (fun _ => true) z) = PerfectComplexOperators.act D y x su w.prod := by
    refine ⟨z.map fun a => D.katz _ S (D.kr 𝒪) S (la a), by rwa [List.length_map], List.forall_mem_map.2 fun a m => ⟨_, _, (hz.letter a m).map δ, ap a m, rfl⟩,
      (map_list_prod L.map _).trans (.trans (congrArg List.prod ?_) (map_list_prod (PerfectComplexOperators.act D y x su) _).symm)⟩
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun a m => ze S le_rfl a _ (hz.letter a m) (ap a m)
  have ww := Submonoid.list_prod_mem _ fun Z m => Submonoid.subset_closure (lt Z m)
  have ce (T) (le : S ≤ T) (U : OpenSubgroup T.LevelClassGroup) (q : T.LevelClassGroup ⧸ U.toSubgroup) := ze T le _ (cellAt D l q) (letter_cell q) (by rw [comp_cell]; exact approx_cell D l q)
  have wk {𝒜} (su) (G : Submonoid (End (D.patchedFlagComplex x 𝒜 y))) (h : ∀ (U : OpenSubgroup S.LevelClassGroup) (q : S.LevelClassGroup ⧸ U.toSubgroup),
      PerfectComplexOperators.act D y x su (D.katz _ S (D.kr 𝒪) S (cellAt D l q)) ∈ G) (Z) (m : Z ∈ Submonoid.closure (D.letters (N + 1) S 𝒪 x)) : InWeakClosure₂ A G (PerfectComplexOperators.act D y x su Z) := by
    induction m using Submonoid.closure_induction with
    | mem Z m => obtain ⟨_, _, a, b, rfl⟩ := m; exact katz_inWeakClosure D su l ok _ le_rfl a b h
    | one => rw [MonoidHom.map_one]; exact InWeakClosure₂.of_mem G.one_mem
    | mul _ _ _ _ a b => rw [MonoidHom.map_mul]; exact InWeakClosure₂.mul a b
  have wG := wk su (G.map L.map) fun U q => ⟨_, mem _ (letter_cell q), ce S le_rfl U q⟩
  have ch : ∀ Z ∈ Submonoid.closure (D.letters (N + 1) S 𝒪 x), ∀ Z' ∈ Submonoid.closure (D.letters (N + 1) S 𝒪 x),
      residue B (v (PerfectComplexOperators.act D y x su (Z * Z'))) = residue B (v (PerfectComplexOperators.act D y x su Z) * v (PerfectComplexOperators.act D y x su Z')) := fun Z a Z' b => by
    obtain ⟨_, u, ℓ, -, e⟩ := exists_form df (residue B) (le₁.trans le₂)
    rw [MonoidHom.map_mul, RingHom.map_mul]
    refine InWeakClosure₂.char (wG Z a) (wG Z' b) e ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← L.map.map_mul, vr, vr, vr, mul a ha b hb]
  have ri (T) (le : S ≤ T) := D.val_riemann ok l su df (D.kr 𝒪) le le₁ (μ := θ.val T ((δ.map f).germ T.LevelClassGroup)) fun U q => by
    rw [← ce T le]; exact vv _ (mass T le U q)
  obtain ⟨r, sp, Q, o, H⟩ := D.hasPart_word large ok nb l un seed tf disc re hz ad su L hw df
  refine ⟨r, comb w.prod Q, fun Z => v (PerfectComplexOperators.act D y x su Z), θ, sp, K, ex, H.mono fun Z b => .imp_right ?_, fun Z m => ?_, ?_,
    (congrArg v (MonoidHom.map_one _)).trans one, ch, fun u n k => ?_, fun T _ _ d => (ri T d.le).integ, ri, fun _ _ => ?_, w, Q, len, lt, rfl⟩
  · rintro (m | ⟨u, n, k, rfl⟩ | ⟨T, _, _, d, a, b, rfl⟩)
    · exact wk (isSupp_lev_top D S) (((MonoidHom.mrange L.map).comap (PerfectComplexOperators.act D y x su)).map (PerfectComplexOperators.act D y x (isSupp_lev_top D S))) (fun U q => ⟨_, ⟨_, ce S le_rfl U q⟩, rfl⟩) Z m
    · exact InWeakClosure₂.of_mem ⟨_, ⟨_, he u n k⟩, rfl⟩
    · exact katz_inWeakClosure D _ l ok _ d.le a b fun U q => ⟨_, ⟨_, ce T d.le U q⟩, rfl⟩
  · obtain ⟨n, -, m⟩ := Finsupp.mem_support_finset_sum _ m
    rw [((Finsupp.mem_support_single ..).1 m).1]; exact pow_mem ww n
  · have (n : ℕ) : residue B (v (PerfectComplexOperators.act D y x su (w.prod ^ n))) = residue B (v (PerfectComplexOperators.act D y x su w.prod)) ^ n := by
      induction n with
      | zero => rw [pow_zero, MonoidHom.map_one, one, pow_zero, RingHom.map_one]
      | succ n ih => rw [pow_succ, ch _ (pow_mem ww n) _ ww, RingHom.map_mul, ih, pow_succ]
    refine (congrArg _ (sum_comb w.prod Q (.id B) fun Z => v (PerfectComplexOperators.act D y x su Z))).trans (.trans ?_ (congrArg (residue B) o))
    simp only [eval_eq_sum, Polynomial.sum, map_sum (residue B), smul_eq_mul, RingHom.id_apply, RingHom.map_mul, RingHom.map_pow, this]
  · beta_reduce
    rw [← he u n]
    obtain ⟨u, rfl⟩ : ∃ t, F.prime t = u := ⟨_, F.prime_place u⟩
    exact vv _ (hk u (mt S.prime_mem_primes.2 n) k)
  · refine Riemann.residue (D.val_riemann ok l su df (D.kr 𝒪) le_rfl (le₁.trans le₂) fun U q => ?_)
    rw [RingHom.sub_mem_ker_iff, ← ce S le_rfl, vr, res]
    simp only [ArtinSoluble.Iwasawa.proj_mapCoeff, MonoidAlgebra.coeff_mapRingHom]; rfl

end ArtinAllFields.EF.Sh.Num

namespace ArtinAllFields.EF.Sh.Num
open CategoryTheory _root_.ArtinAllFields.Cx IsLocalRing PerfectComplexOperators
open ArtinSoluble.Iwasawa (proj mapCoeff)
attribute [local irreducible] patchingFunctor
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {W B₀ B : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)]
  (𝒪 : OrdTh E W) [IsLocalRing A] [IsNoetherianRing A] [CommRing B₀] [ArtinSoluble.CA.IsCNL B₀] [CommRing B] [ArtinSoluble.CA.IsCNL B]
  {y : Datum (N + 1) (StageRingProduct R) S} {x : StageRingProduct R →+* A} {δ : ArtinAllFields.Pt (OO W) (S.Tor (N + 1)) A} {f : A →+* B} (ok : y.Ok) (lm : Pat.IsLim StageUltrafilter₃ x)
  {z : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → D.Ops (N + 1) S R}
  (hz : ∀ a : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup, ∃ la, D.Approx x (fun h : S.LevelClassGroup => if h / a.2 ∈ a.1 then 1 else 0) la ∧
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, z a i = D.katz (N + 1) S (D.kr 𝒪) S la i)
include ok lm

theorem hasPart_words (full : S.Full) (nb : y.Numbered) (disc : IsUnit (f (x y.disc))) {t : A} {φ w r Q val}
    (wk : InWeakClosure₂ A (valued (PerfectComplexOperators.act D y x (isSupp_lev_top D S)) z φ) (PerfectComplexOperators.act D y x (isSupp_lev_top D S) w, t)) (h : D.HasPart x y f r (comb w Q) val) :
    ∃ e : List _ →₀ B, (e.sum fun l c => c * f (l.map φ).prod) = Q.eval (f t) ∧ D.HasPart x y f r (e.mapDomain fun l => (l.map z).prod) val := by
  obtain ⟨e, a, b⟩ := PerfectComplexOperators.exists_words _ z φ (D.betti_and_perf_ocx ok (factorsThroughGerm_of_isLim lm) (.inr rfl) nb).2 wk f Q
  refine ⟨e, a, ?_⟩
  rintro C _ _ g _ rfl up int 𝒜 h𝒜
  have q := eqv_tens_act_sop_of_isUnit_disc D lm ok full (g.comp f) int nb (disc.map g) h𝒜
  exact (b g _ (by simpa only [map_mul, map_natCast] using up.mul (disc.map g)) (PerfectComplexOperators.Part.eqv (h C g _ rfl up int 𝒜 h𝒜) q.symm (.refl _))).eqv q (.refl _)

include hz

theorem act_coset {𝒜 : ℕ → Set (Pos D.K)} (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) (U : OpenSubgroup S.LevelClassGroup) (a : S.LevelClassGroup) :
    PerfectComplexOperators.act D y x su (z (U, a)) = PerfectComplexOperators.act D y x su (D.katz _ S (D.kr 𝒪) S (cellAt D lm (a : S.LevelClassGroup ⧸ U.toSubgroup))) := by
  obtain ⟨la, ap, e⟩ := hz (U, a)
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  have k := PerfectComplexOperators.dense D su lm ok (D.kr 𝒪) le_rfl ap (U := U) (fun q => if q = a then 1 else 0) (𝔟 := ⊥) fun g => by simp [QuotientGroup.eq_iff_div_mem]
  simp only [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at k
  exact (act_eq D su _).trans (.trans (PerfectComplexOperators.patF_map_congr_of_eventually_eq lm (e.mono fun i e => by beta_reduce; rw [e])) ((act_eq D su _).symm.trans k))

theorem katz_action_coset_projection [ArtinSoluble.CA.IsCNL A] (μ : ArtinSoluble.Iwasawa A S.LevelClassGroup) {l : S.LevelClassGroup → A} {la} (hl : CyclicPatchedModules.IsLetter l) (ap : D.Approx x l la) :
    InWeakClosure₂ A (valued (PerfectComplexOperators.act D y x (isSupp_lev_top D S)) z fun a => (proj a.1 μ).coeff a.2) (PerfectComplexOperators.act D y x (isSupp_lev_top D S) (D.katz _ S (D.kr 𝒪) S la), CyclicPatchedModules.integ μ l) := by
  refine InWeakClosure₂.of_near fun n => ?_
  obtain ⟨U, k⟩ := letter_out hl n
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  have b := hl.integ_spec μ n U (l ·.out) k
  rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _] at b
  refine near_pair (PerfectComplexOperators.dense D (isSupp_lev_top D S) lm ok (D.kr 𝒪) le_rfl ap (U := U) (l ·.out) k) b (QuotientGroup.mk_surjective.forall.2 fun a => ⟨[(U, a)], ?_⟩)
  simp only [List.map_singleton, List.prod_singleton, D.act_coset 𝒪 ok lm hz]

set_option maxHeartbeats 1000000 in
theorem hasPart_weak [∀ j, Module.Finite W (R j)] (large : S.Large) (nb : y.Numbered) (un : y.Under x δ) (disc : IsUnit (f (x y.disc)))
    {y₀ : ArtinAllFields.Pt (OO W) (S.Tor (N + 1)) B₀} (st : S.IsWeakStalkPoint y₀) {h : B₀ →+* B} [IsLocalHom h] (eq : δ.map f = y₀.map h)
    (tf : (tors (OO W) _).map y₀ ≤ RingHom.ker h) : letI J := (tors (OO W) _).map y₀
    ∃ (_ : IsRegularLocalRing (B₀ ⧸ J)) (r : Fin (codim (N + 1) S) → B₀) (e : List (OpenSubgroup S.LevelClassGroup × S.LevelClassGroup) →₀ B),
      RegularLocalRings.Indep (Ideal.Quotient.mk J ∘ r) ∧ RegularLocalRings.Indep (Fin.cons (p : B₀ ⧸ J) (Ideal.Quotient.mk J ∘ r) : Fin (_ + 1) → B₀ ⧸ J) ∧
      D.HasPart x y f (h ∘ r) (e.mapDomain fun l => (l.map z).prod) ⊥ ∧
      residue B (e.sum fun l c => c * f (l.map fun a => (proj a.1 (mapCoeff _ δ (eisMeas N 𝒪.real.imports large))).coeff a.2).prod) = 1 := by
  have su := isSupp_supp₂ D (S.ends (fun _ => true) (N + 1))
  have := ScalarKoszulComplex.under_local ok lm un
  have : ArtinSoluble.CA.IsCNL A := have := StageRingComparison.complete lm; {}
  have br := IsEventuallySameKroneckerClass.lift (κ := D.kr 𝒪) (D.exists_isEventuallySameKernel 𝒪.κ).choose_spec (𝒮 := S.ends (fun _ => true) (N + 1)) (.inl rfl) ok lm un
  generalize 𝒪.real.imports = H
  generalize Pat.real 𝒪.κ = Pa at br H ⊢
  simp only [← act_apply D su] at br
  obtain ⟨L, ze, -⟩ := br
  obtain ⟨X, sh, np⟩ := exists_sh H large st
  obtain ⟨_, reg⟩ := stalk_facts st
  obtain ⟨r, ind, sp⟩ := Ideal.Quotient.mk_surjective.comp_left.exists.1 (weak_gens H large sh st (mt Ideal.mem_sup_left np))
  obtain ⟨u, v₀, ad, one, df₀⟩ := weak_word H large st
  have ne : (Pa.toWeakEnds.weakLinkIdeal (fun _ => true) y₀).map h ≤ RingHom.ker (residue B) := (Ideal.map_mono ((le_sup_left.trans sh.le).trans
    (le_maximalIdeal (Common.isPrime_of_regular sh.regular).ne_top))).trans ((map_maximalIdeal_le h).trans ker_residue.ge)
  have df₁ := df₀.map h ((pow_one _).trans_le (map_maximalIdeal_le h))
  rw [show h.comp y₀ = δ.map f from eq.symm] at df₁
  obtain ⟨G, mul, mem, res⟩ := exists_residual large H (by rw [eq, Pt.centre_map]; exact st.1) df₁ ne (by rwa [eq, Pt.centre_map])
  obtain ⟨v, df, e₁⟩ := ScalarKoszulComplex.defines_lift L df₁
  have vr (a) := (RingHom.sub_mem_ker_iff _).1 (ne (e₁ a))
  have ri := D.val_riemann ok lm su df (D.kr 𝒪) le_rfl ne (μ := mapCoeff _ f (mapCoeff _ δ (eisMeas N H large))) fun U q => by
    rw [RingHom.sub_mem_ker_iff, ← ze S le_rfl _ _ (letter_cell q) (by rw [comp_cell]; exact approx_cell D lm q), vr, res]
    simp only [ArtinSoluble.Iwasawa.proj_mapCoeff, MonoidAlgebra.coeff_mapRingHom]; rfl
  generalize mapCoeff _ δ (eisMeas N H large) = μ at ri ⊢
  have key (u : List (S.LevelClassGroup → S.𝔸 (OO W) (N + 1))) (lt : ∀ l ∈ u, CyclicPatchedModules.IsLetter l) : Pa.on (.id _) (fun _ => true) u ∈ G ∧ ∃ w t,
      L.map (Pa.on (.id _) (fun _ => true) u) = PerfectComplexOperators.act D y x su w ∧ residue B (v (L.map (Pa.on (.id _) (fun _ => true) u))) = residue B (f t) ∧
      InWeakClosure₂ A (valued (PerfectComplexOperators.act D y x (isSupp_lev_top D S)) z fun a => (proj a.1 μ).coeff a.2) (PerfectComplexOperators.act D y x (isSupp_lev_top D S) w, t) := by
    induction u with
    | nil =>
      obtain ⟨-, id, V⟩ := CyclicPatchedModules.Sd.cuts_ideal_val_comp_of_isArtinianRing df₁ (residue B)
      refine ⟨G.one_mem, 1, 1, L.map.map_one.trans (MonoidHom.map_one _).symm, ?_, InWeakClosure₂.of_mem ⟨[], rfl⟩⟩
      rw [vr, f.map_one]
      exact sub_eq_zero.1 ((id.trans ((Ideal.map_eq_bot_iff_le_ker _).2 ne)).le ((V 1).iff.1 ArtinAllFields.OperatorCalculus.val_one))
    | cons l u ih =>
      obtain ⟨hl, lt⟩ := List.forall_mem_cons.1 lt
      obtain ⟨m, w, t, a, b, c⟩ := ih lt
      obtain ⟨la, ap⟩ := D.exists_approx lm (hl.map δ)
      rw [show Pa.on (.id _) (fun _ => true) (l :: u) = End.of ((Pa.ch (.id _)).Z _ S l) * Pa.on (.id _) (fun _ => true) u from rfl]
      refine ⟨G.mul_mem (mem l hl) m, D.katz _ S (D.kr 𝒪) S la * w, CyclicPatchedModules.integ μ (δ ∘ l) * t, ?_, ?_, ?_⟩
      · rw [RingHom.map_mul, MonoidHom.map_mul, a, ← ze S le_rfl l la hl ap]
      · rw [vr, mul _ (mem l hl) _ m, f.map_mul, RingHom.map_mul, ← b, ← ri.residue (hl.map δ) ap, ← ze S le_rfl l la hl ap, vr, vr]
      · rw [MonoidHom.map_mul]; exact InWeakClosure₂.mul (D.katz_action_coset_projection 𝒪 ok lm hz μ (hl.map δ) ap) c
  obtain ⟨-, w, t, hw, vt, wk⟩ := key u ad.letter
  obtain ⟨Q, o, P⟩ := D.hasPart_of ok lm su large.toFull nb disc L hw (y₀ := y₀) (h := h) eq (by rw [top, D.deg_eq]; rfl) one df₀ df ne (h ∘ r)
    fun P ε res C _ _ g up int => by
      obtain ⟨b, bd, -, ub⟩ := ScalarKoszulComplex.exists_off (x := (δ.map f).map g) (by
        convert int using 1
        refine funext fun a => Units.ext ((congrArg ((residue C).comp (g.comp f)) (under_chr un a)).trans ?_)
        rw [map_prod, Units.coe_prod]; rfl)
      rw [eq] at ub
      obtain ⟨z₀, e⟩ := weak_loc sh (M := (IsUnit.submonoid C).comap (g.comp h)) (g.comp h) (fun a m => (congrArg g (tf m)).trans (map_zero g))
        (fun a k e => show IsUnit _ from e ▸ up.pow k) bd ub
      exact iso_kos res ind sp z₀ e (g.comp h) (·.2)
  obtain ⟨e, val, P⟩ := D.hasPart_words ok lm large.toFull nb disc wk P
  refine ⟨reg, r, e, ind, indep_cons (le_sup_right.trans sh.le) ind sp (Common.prime_mem_maximalIdeal_of_weakSeed st.1) np, P.mono fun _ _ => False.elim, ?_⟩
  rw [val, ← Polynomial.eval₂_at_apply, ← vt, Polynomial.eval₂_at_apply, hw, o, RingHom.map_one]

end ArtinAllFields.EF.Sh.Num
