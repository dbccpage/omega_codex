import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.SiteDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.RankOnePolynomial
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Word
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Polynomial
open Sh.OperatorProjectors (act hm Eqv)
variable {A B C G L H 𝓔 : Type} {κ ι P : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing G] [Field L] [AddCommGroup H] [Module C H] [Ring 𝓔] [Algebra C 𝓔] [Monoid P] {j : ℤ}

section
variable {M M' : Type*} [Ring M] [Ring M'] [Algebra C M] [Algebra G M'] {φ : A →+* C} {φ' : A →+* G} {t : κ → M} {t' : κ → M'}
@[simp] theorem evalAt_ι (k) : evalAt φ t (.ι A k) = t k := letI := Algebra.compHom M φ; FreeAlgebra.lift_ι_apply ..
@[simp] theorem evalAt_alg (a) : evalAt φ t (algebraMap A _ a) = algebraMap C M (φ a) := letI := Algebra.compHom M φ; (FreeAlgebra.lift A t).commutes a
theorem map_evalAt (F : M →+* M') (a : ∀ b, F (algebraMap C M (φ b)) = algebraMap G M' (φ' b)) (c : ∀ k, F (t k) = t' k) (w) : F (evalAt φ t w) = evalAt φ' t' w := by
  induction w using FreeAlgebra.induction <;> simp only [evalAt_ι, evalAt_alg, map_add, map_mul, *]
def freeAlgebraRenameMap (f : A →+* B) (τ : ι → κ) : FreeAlgebra A ι →+* FreeAlgebra B κ := evalAt f fun i => .ι B (τ i)
theorem evalAt_rename₂ (f : B →+* A) (τ : ι → κ) (w) : evalAt φ t (freeAlgebraRenameMap f τ w) = evalAt (φ.comp f) (fun i => t (τ i)) w := map_evalAt _ (fun _ => evalAt_alg _) (fun _ => evalAt_ι _) w
theorem act_rename₂ {t : κ → Module.End C H} (f : B →+* A) (τ : ι → κ) (w) : act φ t (freeAlgebraRenameMap f τ w) = act (φ.comp f) (fun i => t (τ i)) w := evalAt_rename₂ ..
theorem pol_rename_eq_evalAt (a : P →* 𝓔) (w) : RankOnePolynomial.pol a (freeAlgebraRenameMap φ id w) = evalAt φ a w := map_evalAt (RankOnePolynomial.pol (R := C) a).toRingHom (fun _ => AlgHom.commutes ..) (RankOnePolynomial.pol_ι a) w
end

theorem top_of_split [IsLocalRing C] [Algebra C L] [IsLocalHom (algebraMap C L)] {K Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {i : K ⟶ Y} {r : Y ⟶ Y'} (sp : CyclicPatchedModules.IsSplit i r) {t : κ → _} {T U}
    (ci : Sh.Carries i t T) (cr : Sh.Carries r T U) {u k} (be : Sh.Betti u K k) (bd : ∀ i > 0, Subsingleton (K.X i)) {φ : A →+* C} (un : IsUnit (φ u)) {g : B →+* C} {Z Q I v c}
    (ct : Sh.OperatorProjectors.Cut g (fun k => hm φ j (T k)) Z Q I v c) (τ : P → κ) {w z}
    (hw : act ((algebraMap C L).comp φ) (fun k => hm ((algebraMap C L).comp φ) (j + 1) (t (τ k))) w = 0) (hz : act φ (fun k => hm φ j (U (τ k))) z = hm φ j (U Z))
    (h : 𝓔 →ₐ[C] Module.End C H) (a : P →* 𝓔) (eq : Eqv (fun k => hm φ j (U (τ k))) fun k => h (a k)) (θ : P →* L) (χ : P → C) (res : ∀ k, algebraMap C L (χ k) = θ k)
    (nz : aeval (evalAt φ θ z) (Q.map g) ≠ 0) (nw : evalAt φ θ w ≠ 0) : RankOnePolynomial.Top h a θ (I.map g) fun k => g (v (.ι B (τ k))) := by
  obtain ⟨F, zF, uF⟩ : Sh.OperatorProjectors.Faint (act φ (fun k => hm φ (j + 1) (t (τ k))) w) := Sh.OperatorProjectors.faint_act φ (j + 1) (algebraMap C L) (.id A) be un bd (fun k => t (τ k)) hw
  obtain ⟨δ, -, ex, cδ⟩ := Sh.OperatorProjectors.exists_conn φ j sp ci cr
  obtain ⟨e, ce⟩ := eq
  have E (w) (F : C[X]) (x) : h (RankOnePolynomial.pol a (aeval (freeAlgebraRenameMap φ id w) F)) (e x) = e (aeval (act φ (fun k => hm φ j (U (τ k))) w) F x) := by
    rw [← aeval_algHom_apply, ← aeval_algHom_apply, pol_rename_eq_evalAt, show h (evalAt φ a w) = act φ (fun k => h (a k)) w from map_evalAt h.toRingHom (fun _ => h.commutes _) (fun _ => rfl) w]
    exact (Sh.OperatorProjectors.aeval_map e.toLinearMap (Sh.OperatorProjectors.act_map φ e.toLinearMap ce w) F x).symm
  have R := Sh.OperatorProjectors.aeval_map (hm φ j r) (Sh.OperatorProjectors.hm_comm_of_carries φ j cr Z) (Q.map g)
  have χw : algebraMap C L (evalAt φ χ w) = evalAt φ θ w := map_evalAt _ (fun _ => rfl) res w
  refine ⟨aeval (freeAlgebraRenameMap φ id z) (Q.map g), aeval (freeAlgebraRenameMap φ id w) F, by rwa [← aeval_algHom_apply, pol_rename_eq_evalAt], ?_, e (hm φ j r c), fun s m => ?_, e.surjective.forall.2 fun x => ?_, fun k => ?_⟩
  · rw [← aeval_algHom_apply, pol_rename_eq_evalAt, ← χw, aeval_algebraMap_apply_eq_algebraMap_eval]
    exact ((uF _ (.of_map (algebraMap C L) _ (χw ▸ nw.isUnit))).map _).ne_zero
  · rw [← map_smul, ← map_smul, (ct.ann s).2 m, map_zero, map_zero]
  · obtain ⟨y, k⟩ := (ex _).1 ((Sh.OperatorProjectors.aeval_map δ (Sh.OperatorProjectors.act_map φ δ (fun k => cδ (τ k)) w) F x).trans (by rw [zF]; rfl))
    exact (ct.span y).imp fun s q => by rw [E, E, hz, ← k, ← R, q, map_smul, map_smul]
  · have := ct.val (.ι B (τ k))
    rw [Sh.OperatorProjectors.act_ι] at this
    rw [← ce, E, hz, ← Sh.OperatorProjectors.hm_comm_of_carries φ j cr, ← R, this, map_smul, map_smul]

variable {p N n m m' : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} (𝔫 : Sh.Num D.K) {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [ArtinSoluble.CA.IsCNL A] [ArtinSoluble.CA.IsCNL B]
  {x : Sh.StageRingProduct R →+* A} {u : A}

variable (m m' x u) in
structure EdgeOfAnyRank (y : Sh.Datum N (Sh.StageRingProduct R) S) : Prop where
  out : ∃ (_ : NeZero m) (_ : NeZero m') (e : N = m + m'), Sh.Edge m m' x u (e ▸ y)

namespace EdgeOfAnyRank
variable {y : Sh.Datum N (Sh.StageRingProduct R) S}
theorem of_point (a : m ≠ 0) (a' : m' ≠ 0) (e : N = m + m') (ok : y.Ok) (full : S.Full) (l : Pat.IsLim Pat.StageUltrafilter₃ x) (nb : y.Numbered) (φ : A →+* L) (ne : φ (p * x y.disc) ≠ 0)
    (h : ∀ J, S.Contributes (y.torChr (φ.comp x)) J → ∃ b, J = Sh.faceFam S _ m b) : ∃ u, φ u ≠ 0 ∧ EdgeOfAnyRank m m' x u y := by
  subst e
  have := NeZero.mk a; have := NeZero.mk a'
  exact (Sh.exists_edge ok full l nb φ ne h).imp fun _ k => ⟨k.1, ‹_›, ‹_›, rfl, k.2⟩

variable (h : EdgeOfAnyRank m m' x u y) (b : Bool)
include h
theorem dvd : p * x y.disc ∣ u := by obtain ⟨_, _, rfl, h⟩ := h; exact h.dvd
theorem face : letI r := 𝔫.ordinaryRestriction x y (𝔫.faces m m' S {b}) (𝔫.faces m m' S ∅)
    Sh.Carries (Limits.kernel.ι r) (faceOp 𝔫 x y m m' b) (fun T => 𝔫.patchedOperatorEnd x _ T y) ∧ Sh.Carries r (fun T => 𝔫.patchedOperatorEnd x _ T y) (fun T => 𝔫.patchedOperatorEnd x _ T y) ∧ CyclicPatchedModules.IsSplit (Limits.kernel.ι r) r ∧
      (∃ k, Sh.Betti u (Limits.kernel r) k) ∧ (∃ k, Sh.Betti u (𝔫.patchedFlagComplex x (𝔫.faces m m' S {b}) y) k) ∧ ∀ i > 0, Subsingleton ((Limits.kernel r).X i) := by
  obtain ⟨_, _, rfl, h : Sh.Edge m m' x u y⟩ := h
  exact ⟨𝔫.onFace_ι x y b, 𝔫.face_op x y b, h.face 𝔫 b⟩

theorem eqv_bot (φ : A →+* C) (j) (un : IsUnit (φ u)) : Eqv (fun T => hm φ j (𝔫.patchedOperatorEnd x (𝔫.faces m m' S ∅) T y)) fun T => hm φ j (𝔫.patchedOperatorEnd x ⊥ T y) := by
  obtain ⟨_, _, rfl, h : Sh.Edge m m' x u y⟩ := h
  exact (𝔫.akin (u := u) (𝒜' := ⊥) h.ok h.full h.lim (𝔫.faces_isSupp (n := m) (n' := m') ∅) (fun _ _ m _ _ => m) fun m I f c =>
    (h.idle _ (𝔫.isFamily_fam f m) c).elim fun _ e => 𝔫.mem_faces f e ∅).2 φ j un

theorem exists_cuts {f : A →+* B} {z : 𝔫.Ops N S R} {I : Bool → Ideal B} {t : ∀ b, End (𝔫.patchedFlagComplex x (𝔫.supp (S.ends (Sh.endsAt m b) N)) y) → B}
    (df : ∀ b, ArtinAllFields.OperatorCalculus.Defines f (maximalIdeal B) (𝔫.patchedOperatorEnd x _ z y) j (I b) (t b)) :
    ∃ (v : Bool → FreeAlgebra B (𝔫.Ops N S R) → B) (V : B[X]), (∀ b T, v b (.ι B T) = t b (𝔫.patchedOperatorEnd x _ T y)) ∧ V.Monic ∧
      ∀ q, ArtinAllFields.OperatorCalculus.Mod.Drazin V q → ∀ b (C : Type) [CommRing C] (g : B →+* C), IsUnit (g (f u)) →
        ∃ c, Sh.OperatorProjectors.Cut g (fun T => hm (g.comp f) j (𝔫.patchedOperatorEnd x (𝔫.faces m m' S {b}) T y)) z (q * .X) (I b) (v b) c := by
  obtain ⟨_, _, rfl, h : Sh.Edge m m' x u y⟩ := h
  exact h.exists_cuts 𝔫 df

theorem occurs [IsLocalRing C] {f : A →+* B} {g : B →+* C} (k : C →+* L) [IsLocalHom k] (un : IsUnit (g (f u))) {b' z j Q I I' v v' c c'}
    (ct : Sh.OperatorProjectors.Cut g (fun T => hm (g.comp f) j (𝔫.patchedOperatorEnd x (𝔫.faces m m' S {b}) T y)) z Q I v c)
    (ct' : Sh.OperatorProjectors.Cut g (fun T => hm (g.comp f) j (𝔫.patchedOperatorEnd x (𝔫.faces m m' S {b'}) T y)) z Q I' v' c') (ne : ¬ I'.map g ≤ I.map g) {w} {q : B →+* L} (e : k.comp g = q)
    (top : act q (fun T => hm (q.comp f) j (faceOp 𝔫 x y m m' b T)) w = 0) (next : act q (fun T => hm (q.comp f) (j + 1) (faceOp 𝔫 x y m m' b' T)) w = 0) : q (v w) = 0 := by
  obtain ⟨_, _, rfl, h : Sh.Edge m m' x u y⟩ := h
  subst e
  exact h.occurs 𝔫 b k un ct ct' ne top next
end EdgeOfAnyRank

variable {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)] [Algebra A B] (𝒪 : OrdTh D.E W) (y : Sh.Datum (n + 1) (Sh.StageRingProduct R) S)
  (δ : ArtinAllFields.Pt (Pat.OO W) (S.Tor (n + 1)) A) (γ : B →+* G) (τ : P → 𝔫.Ops (n + 1) S R) (θ : P →* G) (𝔨 : Ideal G)

variable (x) in
structure Gen : Prop where
  seed : MC.MainConjecturePropagation.AtSeed B x y δ
  loc : IsLocalHom δ
  on : 𝒪.Th.sheet (δ.map (algebraMap A B)) ≤ RingHom.ker γ
  int : MC.MainConjecturePropagation.contributingFamilies δ (RingHom.ker γ) = ∅
  katz : ∀ (l : S.LevelClassGroup → A) la, CyclicPatchedModules.IsLetter l → 𝔫.Approx x l la → ∃ w, ∀ (C : Type) [CommRing C] (φ : A →+* C) i, IsUnit (p * φ (x y.disc)) →
    act φ (fun k => hm φ i (𝔫.patchedOperatorEnd x ⊥ (τ k) y)) w = hm φ i (𝔫.patchedOperatorEnd x ⊥ (𝔫.katz (n + 1) S (𝔫.kr 𝒪) S la) y)
  line : ∃ (Ω : Type) (_ : Field Ω) (ω : G →+* Ω) (H : ModuleCat.{0} Ω) (a : P → Module.End Ω H) (hk : HIx S → P), Function.Injective ω ∧
    Eqv (fun k => hm ((ω.comp γ).comp (algebraMap A B)) (Sh.top (n + 1) 𝔫.K) (𝔫.patchedOperatorEnd x ⊥ (τ k) y)) a ∧
    (∀ i, τ (hk i) = 𝔫.hecke _ S R i.1.1.1 i.2 ∧ θ (hk i) = γ ((𝒪.Th.hecke (δ.map (algebraMap A B)) i.1.1.1).coeff i.2) ∧ ∀ k, Commute (a k) (a (hk i))) ∧
    ∀ c, (∀ i, a (hk i) c = ω (θ (hk i)) • c) → ∀ k, a k c = ω (θ k) • c

variable (m m' x) in
structure Div : Prop extends Gen 𝔫 x 𝒪 y δ γ τ θ where
  edge : ∃ u, γ (algebraMap A B u) ∉ 𝔨 ∧ EdgeOfAnyRank m m' x u y
  meet : Sh.PatchedCrossing.Meet (𝔨.comap γ) (𝒪.Th.sheet (δ.map (algebraMap A B))) fun b => (Pat.real 𝒪.κ).toEnds.hat (Sh.endsAt m b) (δ.map (algebraMap A B))
  above : ∀ c, ∃ w, evalAt (γ.comp (algebraMap A B)) θ w ∉ 𝔨 ∧ ∀ (L : Type) [Field L] (ψ : A →+* L), RingHom.ker ψ = 𝔨.comap (γ.comp (algebraMap A B)) →
    ∀ i > Sh.top (n + 1) 𝔫.K, act ψ (fun k => hm ψ i (faceOp 𝔫 x y m m' c (τ k))) w = 0

variable {𝔫 𝒪 y δ γ τ θ 𝔨}
theorem Gen.word (h : Gen 𝔫 x 𝒪 y δ γ τ θ) : ∃ Z z, MC.MainConjecturePropagation.CutsOutEnds 𝔫 B 𝒪 x y δ Z ∧ ∀ {C H : Type} [CommRing C] [AddCommGroup H] [Module C H] (φ : A →+* C) {i} {a : _ → Module.End C H},
    IsUnit (φ (p * x y.disc)) → Eqv a (fun T => hm φ i (𝔫.patchedOperatorEnd x ⊥ T y)) → act φ (fun k => a (τ k)) z = a Z := by
  obtain ⟨z, hz⟩ := h.seed.exists_word 𝒪
  have := h.loc
  choose! la ap using fun (l : S.LevelClassGroup → S.𝔸 (Pat.OO W) (n + 1)) (k : CyclicPatchedModules.IsLetter l) => 𝔫.exists_approx h.seed.lim (k.map δ)
  let o := MC.MainConjecturePropagation.operatorMonoidHom 𝔫 x y (𝒜 := ⊥) fun _ _ m _ _ => m
  obtain ⟨w, k⟩ := List.prod_induction (l := z.map fun l => 𝔫.katz (n + 1) S (𝔫.kr 𝒪) S (la l))
    (fun Z => ∃ w, ∀ (C : Type) [CommRing C] (φ : A →+* C) i, IsUnit (p * φ (x y.disc)) → act φ (fun k => hm φ i (𝔫.patchedOperatorEnd x ⊥ (τ k) y)) w = Sh.OperatorProjectors.hr φ i _ (o Z))
    (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, fun C _ φ i u => by rw [o.map_mul, RingHom.map_mul, RingHom.map_mul, ha C φ i u, hb C φ i u]⟩)
    ⟨1, fun C _ φ i _ => by rw [o.map_one, RingHom.map_one, RingHom.map_one]⟩ (List.forall_mem_map.2 fun l m => h.katz _ _ ((hz.letter l m).map δ) (ap l (hz.letter l m)))
  refine ⟨_, w, h.seed.isCutter hz fun l m => ap l (hz.letter l m), fun φ i a un ⟨e, c⟩ => LinearMap.ext fun s => e.injective ?_⟩
  exact (Sh.OperatorProjectors.act_map φ e.toLinearMap (fun k => c (τ k)) w s).trans ((LinearMap.congr_fun (k _ φ i (by rwa [map_mul, map_natCast] at un)) _).trans (c _ s).symm)

theorem Gen.exists_cuts (h : Gen 𝔫 x 𝒪 y δ γ τ θ) (ed : EdgeOfAnyRank m m' x u y) (ne : γ (algebraMap A B u) ≠ 0) : ∃ Z z, MC.MainConjecturePropagation.CutsOutEnds 𝔫 B 𝒪 x y δ Z ∧
    (∀ {C : Type} [CommRing C] (φ : A →+* C) i, IsUnit (φ u) → act φ (fun k => hm φ i (𝔫.patchedOperatorEnd x (𝔫.faces m m' S ∅) (τ k) y)) z = hm φ i (𝔫.patchedOperatorEnd x _ Z y)) ∧
    ∃ (v : Bool → FreeAlgebra B (𝔫.Ops (n + 1) S R) → B) (V : B[X]), V.Monic ∧ ∀ q, ArtinAllFields.OperatorCalculus.Mod.Drazin V q → ∀ b, (∀ w, γ (v b (freeAlgebraRenameMap (.id B) τ w)) = evalAt γ θ w) ∧
      (q * X).eval₂ γ (evalAt (γ.comp (algebraMap A B)) θ z) = 1 ∧ ∀ (C : Type) [CommRing C] (g : B →+* C), IsUnit (g (algebraMap A B u)) →
        ∃ c, Sh.OperatorProjectors.Cut g (fun T => hm (g.comp (algebraMap A B)) (Sh.top (n + 1) 𝔫.K) (𝔫.patchedOperatorEnd x (𝔫.faces m m' S {b}) T y)) Z (q * X)
          ((Pat.real 𝒪.κ).toEnds.hat (Sh.endsAt m b) (δ.map (algebraMap A B))) (v b) c := by
  obtain ⟨Z, z, ct, hz⟩ := h.word
  refine ⟨Z, z, ct, fun φ i un => hz φ (isUnit_of_dvd_unit (map_dvd φ ed.dvd) un) (ed.eqv_bot 𝔫 φ i un), ?_⟩
  choose t df sh using fun b => ct (Sh.endsAt m b)
  obtain ⟨le, he⟩ := sh false (Function.update_eq_self_iff.2 rfl)
  obtain ⟨v, V, hv, mo, cuts⟩ := ed.exists_cuts 𝔫 df
  refine ⟨v, V, mo, fun q d b => and_assoc.1 ⟨?_, cuts q d b⟩⟩
  obtain ⟨Ω, _, ω, H, a, hk, inj, eq₀, hh, line⟩ := h.line
  obtain ⟨a, eq, rfl⟩ := RankOnePolynomial.extend (a := fun T => hm ((ω.comp γ).comp (algebraMap A B)) (Sh.top (n + 1) 𝔫.K) (𝔫.patchedOperatorEnd x ⊥ T y)) τ eq₀
  have un := ((map_ne_zero_iff ω inj).2 ne).isUnit
  replace hz := hz _ (isUnit_of_dvd_unit (map_dvd ((ω.comp γ).comp (algebraMap A B)) ed.dvd) un) eq.symm
  choose c k using fun b : Bool => (((h.seed.interior (D := 𝔫) (g := ω.comp γ) (by rw [RingHom.ker_comp_of_injective γ inj]; exact h.int)
    (𝔫.faces_isSupp (n := m) (n' := m') {b})).2 _).trans eq).cut (cuts q d b Ω (ω.comp γ) un)
  obtain ⟨ei, one, val⟩ := RankOnePolynomial.cut_eq (k false) (k b) (le.trans (h.on.trans (RingHom.ker_comp_of_injective γ inj).ge)) (fun i => τ (hk i)) fun i =>
    hz ▸ LinearMap.ext fun s => (Sh.OperatorProjectors.act_map _ (a (τ (hk i))) (fun k s => (LinearMap.congr_fun ((hh i).2.2 k).eq s).symm) z s).symm
  replace line := line _ fun i => (ei i).trans <| congrArg (fun t => ω t • c false) <| show γ _ = _ by
    rw [(hh i).1, (hh i).2.1, hv]; exact (RingHom.sub_mem_ker_iff γ).1 (h.on (he _ i.1.2 _))
  have K {A : Type} [CommRing A] (f : A →+* G) (w) : act (ω.comp f) (fun k => a (τ k)) w (c false) = ω (evalAt f θ w) • c false := by
    induction w using FreeAlgebra.induction with
    | grade0 r => rw [Sh.OperatorProjectors.act_alg, evalAt_alg]; rfl
    | grade1 k => rw [Sh.OperatorProjectors.act_ι, evalAt_ι]; exact line k
    | mul _ _ a b => rw [map_mul, Module.End.mul_apply, b, map_smul, a, map_mul, map_mul, mul_comm, mul_smul]
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b, add_smul]
  refine ⟨fun w => inj (val _ _ (by rw [act_rename₂]; exact K γ w)), inj ?_⟩
  rw [hom_eval₂, ← Polynomial.eval_map, ω.map_one]
  exact one _ (by rw [← hz]; exact K (γ.comp (algebraMap A B)) z)

theorem drazin_dvd {V V' q : B[X]} (d : ArtinAllFields.OperatorCalculus.Mod.Drazin V q) (dv : V' ∣ V) : ArtinAllFields.OperatorCalculus.Mod.Drazin V' q := ⟨dv.trans d.1, fun y => (d.2 y).of_isCoprime_of_dvd_left dv⟩

namespace Div
variable (h : Div m m' 𝔫 x 𝒪 y δ γ τ θ 𝔨) {s : G →+* L} (ker : RingHom.ker s = 𝔨)
include h ker

theorem occurs {b} (br : ¬ Sh.PatchedCrossing.LeAt (𝔨.comap γ) (𝒪.Th.sheet (δ.map (algebraMap A B))) ((Pat.real 𝒪.κ).toEnds.hat (Sh.endsAt m b) (δ.map (algebraMap A B))))
    {L' : Type} [Field L'] (r : B →+* L') (kr : RingHom.ker r = 𝔨.comap γ) {w}
    (top : act r (fun k => hm (r.comp (algebraMap A B)) (Sh.top (n + 1) 𝔫.K) (faceOp 𝔫 x y m m' b (τ k))) w = 0) : evalAt γ θ w ∈ 𝔨 := by
  have pr : 𝔨.IsPrime := ker ▸ RingHom.ker_isPrime s
  obtain ⟨u, nu, ed⟩ := h.edge
  obtain ⟨Z, _, -, -, v, V, mo, cuts⟩ := h.exists_cuts ed fun e => nu (e ▸ zero_mem _)
  obtain ⟨q, d⟩ := ArtinAllFields.OperatorCalculus.Mod.drazin_of_monic mo
  have un := IsLocalization.map_units (M := (𝔨.comap γ).primeCompl) (Localization.AtPrime (𝔨.comap γ)) ⟨algebraMap A B u, nu⟩
  choose c ct using fun b => (cuts q d b).2.2 _ _ un
  obtain ⟨k, _, e⟩ := RankOnePolynomial.exists_loc r kr
  obtain ⟨w', nw, z⟩ := h.above (!b)
  refine (pr.mem_or_mem ?_).resolve_right nw
  rw [← show evalAt γ θ (freeAlgebraRenameMap (algebraMap A B) id w') = evalAt (γ.comp (algebraMap A B)) θ w' from evalAt_rename₂ .., ← map_mul, ← (cuts q d b).1]
  refine kr.le (ed.occurs 𝔫 b k un (ct b) (ct !b) (fun l => br (h.meet.sum.trans ?_)) e ?_ ?_)
  · replace l := Sh.PatchedCrossing.LeAt.iff_map.2 l
    cases b; exacts [l.sup (.of_le le_rfl), .sup (.of_le le_rfl) l]
  · rw [act_rename₂, RingHom.map_mul]; exact mul_eq_zero_of_left top _
  · rw [act_rename₂, RingHom.map_mul, act_rename₂]; exact mul_eq_zero_of_right _ (z L' (r.comp (algebraMap A B)) (congrArg (Ideal.comap (algebraMap A B)) kr) _ (lt_add_one _))

theorem top_part_eigensystem [IsLocalRing C] [Algebra C L] [IsLocalHom (algebraMap C L)] (g : B →+* C) (res : ∀ b, algebraMap C L (g b) = s (γ b)) {Y : ArtinAllFields.OperatorCalculus.Cx C} (a : P →* End Y)
    (eq : IsUnit (g (algebraMap A B (p * x y.disc))) → ∀ i, Eqv (fun k => hm (g.comp (algebraMap A B)) i (𝔫.patchedOperatorEnd x ⊥ (τ k) y)) fun k => MC.GeneralisedEigenspace₂.hm i (a k)) :
    (∀ c : Vec Y (Sh.top (n + 1) 𝔫.K), (∀ k, algebraMap C L (c.val (a k)) = s (θ k)) → 𝒪.Th.sheet (δ.map (algebraMap A B)) ≤ RingHom.ker g) ∧
    (RingHom.ker γ ≤ RingHom.ker g → ∃ (χ : P →* C) (I : _), (∀ k, ∃ b, γ b = θ k ∧ g b = χ k) ∧ RankOnePolynomial.Top (MC.GeneralisedEigenspace₂.hm (Sh.top (n + 1) 𝔫.K)) a (s.toMonoidHom.comp θ) I χ) ∧
    (∀ i > Sh.top (n + 1) 𝔫.K, ∃ w : FreeAlgebra C P, RankOnePolynomial.pol (s.toMonoidHom.comp θ) w ≠ 0 ∧ MC.GeneralisedEigenspace₂.hm i (RankOnePolynomial.pol a w) = 0) ∧
    ∀ b, ∃ χ : P → C, RankOnePolynomial.Top (MC.GeneralisedEigenspace₂.hm (Sh.top (n + 1) 𝔫.K)) a (s.toMonoidHom.comp θ) (((Pat.real 𝒪.κ).toEnds.hat (Sh.endsAt m b) (δ.map (algebraMap A B))).map g) χ := by
  subst ker
  obtain ⟨u, nu, ed⟩ := h.edge
  obtain ⟨Z, z, ct, hz, v, V, mo, cuts⟩ := h.exists_cuts ed fun e => nu (e ▸ zero_mem _)
  have un : IsUnit (g.comp (algebraMap A B) u) := .of_map (algebraMap C L) _ (((res _).trans_ne nu).isUnit)
  obtain ⟨q, d⟩ := ArtinAllFields.OperatorCalculus.Mod.drazin_of_monic mo
  have hv (b k) : γ (v b (.ι B (τ k))) = θ k := by simpa only [freeAlgebraRenameMap, evalAt_ι] using (cuts q d b).1 (.ι B k)
  have ev (w) : evalAt (g.comp (algebraMap A B)) (s.toMonoidHom.comp θ) w = s (evalAt (γ.comp (algebraMap A B)) θ w) := (map_evalAt s (fun _ => (res _).symm) (fun _ => rfl) w).symm
  have K {q} (d : ArtinAllFields.OperatorCalculus.Mod.Drazin V q) {i} (le : Sh.top (n + 1) 𝔫.K ≤ i) {b : Bool} {I t}
      (k : ∃ c, Sh.OperatorProjectors.Cut g (fun T => hm (g.comp (algebraMap A B)) i (𝔫.patchedOperatorEnd x (𝔫.faces m m' S {b}) T y)) Z (q * X) I t c) :
      RankOnePolynomial.Top (MC.GeneralisedEigenspace₂.hm i) a (s.toMonoidHom.comp θ) (I.map g) fun k => g (t (.ι B (τ k))) := by
    obtain ⟨c, k⟩ := k
    obtain ⟨ci, cr, sp, ⟨_, be⟩, -, bd⟩ := ed.face 𝔫 b
    obtain ⟨w, nw, zw⟩ := h.above b
    refine top_of_split (L := L) sp ci cr be bd un k τ (zw L ((algebraMap C L).comp (g.comp (algebraMap A B))) (Ideal.ext fun a => (res (algebraMap A B a)).congr_left) _ (Int.lt_add_one_of_le le)) (hz _ i un) _ a
      (Eqv.trans ((ed.eqv_bot 𝔫 _ i un).imp fun _ c k => c (τ k)) (eq (isUnit_of_dvd_unit (map_dvd (g.comp (algebraMap A B)) ed.dvd) un) i)) _ _
      (fun k => (res _).trans (congrArg s (hv b k))) ?_ ((ev w).trans_ne nw)
    rw [ev, aeval_def, eval₂_map, show (algebraMap C L).comp g = s.comp γ from RingHom.ext res, ← hom_eval₂, (cuts q d b).2.1, s.map_one]; exact one_ne_zero
  have T (b) := K d le_rfl ((cuts q d b).2.2 C g un)
  refine ⟨fun c rv r mem => ?_, fun le => ?_, fun i lt => ?_, fun b => ⟨_, T b⟩⟩
  · obtain ⟨t, nt, l⟩ := h.meet.sum
    have : g (t * r) = 0 := sup_le (c := RingHom.ker g) (fun _ m => (T true).zero c rv (Ideal.mem_map_of_mem g m)) (fun _ m => (T false).zero c rv (Ideal.mem_map_of_mem g m)) (l r mem)
    rwa [map_mul, (IsUnit.of_map (algebraMap C L) _ ((res t).trans_ne nt).isUnit).mul_right_eq_zero] at this
  · have E {a b} (e : γ a = γ b) : g a = g b := (RingHom.sub_mem_ker_iff g).1 (le ((RingHom.sub_mem_ker_iff γ).2 e))
    exact ⟨⟨⟨fun k => g (v true (.ι B (τ k))), (E (by rw [hv, map_one, map_one])).trans g.map_one⟩, fun a b => (E (by rw [γ.map_mul, hv, hv, hv, map_mul])).trans (g.map_mul ..)⟩, _,
      fun k => ⟨_, hv true k, rfl⟩, T true⟩
  · choose t df _ using fun b => ct (Sh.endsAt m b)
    obtain ⟨v', V', -, mo', k⟩ := ed.exists_cuts 𝔫 fun b => MC.MainConjecturePropagation.defines_above (df b) lt
    obtain ⟨q, d⟩ := ArtinAllFields.OperatorCalculus.Mod.drazin_of_monic (mo.mul mo')
    obtain ⟨w, ne, z⟩ := (K (drazin_dvd d (dvd_mul_right ..)) lt.le (k q (drazin_dvd d (dvd_mul_left ..)) true C g un)).kill
    exact ⟨w, ne, one_smul C (RankOnePolynomial.pol a w) ▸ z 1 (by rw [Ideal.map_top]; trivial)⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.Div
