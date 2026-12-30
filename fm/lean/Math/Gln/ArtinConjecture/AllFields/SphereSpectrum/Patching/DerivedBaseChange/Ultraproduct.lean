import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedBaseChange.HigmanCriterion
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedBaseChange.Diagram
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function Filter
namespace ArtinAllFields.SphereSpectrum.Pat.Der
open Ch
variable {p : ℕ} [Fact p.Prime] {ι σ κ R G G' X Y : Type} {A B F : ι → Type} {U : Ultrafilter ι}

variable (U) in
def Over (f : (∀ i, F i) → X) : Prop := ∀ a b, (∀ᶠ i in U, a i = b i) → f a = f b

variable (U) in
structure IsUltraproductMap (f : (∀ i, F i) → X) : Prop where
  surj : Surjective f
  eq : ∀ a b, f a = f b ↔ ∀ᶠ i in U, a i = b i

theorem IsUltraproductMap.desc {f : (∀ i, F i) → X} (h : IsUltraproductMap U f) {g : (∀ i, F i) → Y} (k : Over U g) : ∃ g' : X → Y, ∀ a, g' (f a) = g a :=
  ⟨fun x => g (surjInv h.surj x), fun _ => k _ _ ((h.eq _ _).1 (surjInv_eq ..))⟩

theorem IsUltraproductMap.hom [∀ i, Monoid (F i)] [Monoid X] [Monoid Y] {f : (∀ i, F i) →* X} (h : IsUltraproductMap U f) (g : (∀ i, F i) →* Y) (k : Over U g) :
    ∃ g' : X →* Y, ∀ a, g' (f a) = g a :=
  let ⟨g', e⟩ := h.desc k
  ⟨⟨⟨g', by simpa using e 1⟩, h.surj.forall₂.2 (by simp only [← map_mul, e, implies_true])⟩, e⟩

variable [∀ i, CommRing (A i)] [∀ i, CommGroup (B i)] [CommRing κ] [CommRing R] [CommGroup G] [CommGroup G'] [Fintype σ]
  [∀ i, AddCommGroup (F i)] [∀ i, Module (A i) (F i)] [AddCommGroup X] [Module R X] {ξ : (∀ i, A i) →+* κ} {ρ : (∀ i, A i) →+* R}

def ind (s : Set ι) (i : ι) : A i := if i ∈ s then 1 else 0

theorem Over.ind (h : Over U ξ) {s} (m : s ∈ U) : ξ (ind s) = 1 := (h _ 1 (eventually_of_mem m fun _ k => if_pos k)).trans ξ.map_one

theorem exists_over [IsLocalRing κ] (ξ : (∀ i, A i) →+* κ) : ∃ U : Ultrafilter ι, ∀ s ∈ U, ξ (ind s) = 1 := by
  have mul (s t : Set ι) : ξ (ind (s ∩ t)) = ξ (ind s) * ξ (ind t) := by rw [← map_mul]; congr 1; ext i; by_cases i ∈ s <;> simp [ind, *]
  have compl (s : Set ι) : ξ (ind sᶜ) = 1 - ξ (ind s) := by rw [← ξ.map_one, ← map_sub]; congr 1; ext i; by_cases i ∈ s <;> simp [ind, *]
  have one (s : Set ι) (u : IsUnit (ξ (ind s))) : ξ (ind s) = 1 := u.mul_left_cancel (by simp [← mul])
  refine ⟨.ofComplNotMemIff ⟨{s | ξ (ind s) = 1}, (congrArg ξ (funext fun _ => if_pos trivial)).trans ξ.map_one, fun {s t} h l => ?_,
    by simp +contextual [mul]⟩ fun s => ?_, fun _ => id⟩
  · simpa [Set.inter_eq_left.2 l, h.out] using (mul s t).symm
  · change ξ _ ≠ 1 ↔ ξ _ = 1
    exact ⟨fun h => one s ((IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right fun u => h (one _ (compl s ▸ u))), by simp +contextual [compl]⟩

theorem over_of (h : ∀ s ∈ U, ξ (ind s) = 1) : Over U ξ := fun a b m => by
  simpa [h _ m] using congrArg ξ (show ind {i | a i = b i} * a = ind {i | a i = b i} * b from funext fun i => by simp +contextual [ind])

variable (A U) in
theorem exists_ring : ∃ (R : Type) (_ : CommRing R) (ρ : (∀ i, A i) →+* R), IsUltraproductMap U ρ :=
  let c : RingCon (∀ i, A i) := ⟨⟨productSetoid U A, fun a b => (Eventually.and a b).mono fun _ h => congrArg₂ (· * ·) h.1 h.2⟩,
    fun a b => (Eventually.and a b).mono fun _ h => congrArg₂ (· + ·) h.1 h.2⟩
  ⟨c.Quotient, inferInstance, c.mk', c.mk'_surjective, fun _ _ => c.eq⟩

variable (B U) in
theorem exists_group : ∃ (G : Type) (_ : CommGroup G) (π : (∀ i, B i) →* G), IsUltraproductMap U π :=
  let c : Con (∀ i, B i) := ⟨productSetoid U B, fun a b => (Eventually.and a b).mono fun _ h => congrArg₂ (· * ·) h.1 h.2⟩
  ⟨c.Quotient, inferInstance, c.mk', c.mk'_surjective, fun _ _ => c.eq⟩

variable (F) in
theorem IsUltraproductMap.exists_module (h : IsUltraproductMap U ρ) : ∃ (X : ModuleCat.{0} R) (f : (∀ i, F i) →ₛₗ[ρ] X), IsUltraproductMap U f ∧ IsBase f := by
  let N : Submodule (∀ i, A i) (∀ i, F i) := ⟨⟨⟨{x | ∀ᶠ i in U, x i = 0}, fun a b => (Eventually.and a b).mono (by simp +contextual)⟩, by simp⟩,
    fun _ _ a => Eventually.mono a (by simp +contextual)⟩
  have u : IsUltraproductMap U N.mkQ := ⟨N.mkQ_surjective, fun _ _ => (Submodule.Quotient.eq _).trans (by simp [N, sub_eq_zero])⟩
  obtain ⟨s, e⟩ := h.desc (g := fun a (x : _ ⧸ N) => a • x) fun a b m => funext <| u.surj.forall.2 fun x =>
    (u.eq (a • x) (b • x)).2 (m.mono (by simp +contextual))
  let _ : SMul R (_ ⧸ N) := ⟨s⟩
  let _ : Module R (_ ⧸ N) := h.surj.moduleLeft ρ fun a => congrFun (e a)
  refine ⟨.of R (_ ⧸ N), ⟨N.mkQ.toAddHom, fun a x => (congrFun (e a) (N.mkQ x)).symm⟩, u,
    fun g => exists_desc (fun _ => rfl) h.surj u.surj g fun x z => ?_, fun _ => u.surj.forall.2⟩
  simpa [Over.ind (fun _ _ => (h.eq _ _).2) (s := {i | x i = 0}) ((u.eq x 0).1 z)] using
    congrArg g (show ind (A := A) {i | x i = 0} • x = 0 from funext fun i => by simp [ind])

theorem RelativeHigmanCondition.ultra {f : (∀ i, F i) →ₛₗ[ρ] X} (h : IsUltraproductMap U f) {C : ∀ i, Set (A i)} {u v : σ → ∀ i, A i} (k : ∀ᶠ i in U, RelativeHigmanCondition (F i) (C i) (u · i) (v · i)) :
    RelativeHigmanCondition X (ρ '' {c | ∀ i, c i ∈ C i}) (fun j => ρ (u j)) fun j => ρ (v j) := by
  obtain ⟨s, k⟩ := skolem.1 k
  obtain ⟨S, e⟩ := h.desc (g := fun x => f fun i => s i (x i)) fun _ _ m => (h.eq _ _).2 (m.mono (by simp +contextual))
  refine ⟨.mk' S (h.surj.forall₂.2 fun x y => ?_), Set.forall_mem_image.2 fun c m => h.surj.forall.2 fun x => ?_, h.surj.forall.2 fun x => ?_⟩ <;>
    simp only [AddMonoidHom.mk'_apply, ← f.map_smulₛₗ, ← map_add, ← map_sum, e, h.eq] <;> refine k.mono fun i k => ?_
  exacts [map_add .., k.1 _ (m i) _, by simpa using k.2 (x i)]

variable {β : ∀ i, B i →* A i} {π : (∀ i, B i) →* G'} {β' : G' →* R} {γ : G →* κ}

theorem RelativelyPerfectCondition.ultra (hπ : IsUltraproductMap U π) (hρ : IsUltraproductMap U ρ) (e : ∀ b, β' (π b) = ρ fun i => β i (b i)) {h t : σ → ∀ i, B i}
    (c : ∀ᶠ i in U, RelativelyPerfectCondition p (h · i) (t · i) (β i)) : RelativelyPerfectCondition p (fun j => π (h j)) (fun j => π (t j)) β' where
  inj _ _ k := let ⟨_, a, b⟩ := (c.and ((hπ.eq _ _).1 k)).exists; a.inj b
  ker := hπ.surj.forall.2 fun g => by
    simp only [← map_pow, ← π.map_one, hπ.eq, ← Ultrafilter.eventually_exists_iff]
    exact eventually_congr (c.mono fun i c => c.ker _)
  cov := hπ.surj.forall.2 fun g => (Ultrafilter.eventually_exists_iff.1 (c.mono fun i c => c.cov (g i))).imp fun j k =>
    let ⟨b, k⟩ := skolem.1 k
    ⟨π b, by rwa [← map_pow, ← map_mul, hπ.eq]⟩
  hig := by
    simp only [← map_inv, e]
    exact (RelativeHigmanCondition.ultra (F := A) (f := ρ.toSemilinearMap) hρ (c.mono fun _ c => c.hig)).mono (Set.empty_subset _)
  surj := hρ.surj.forall.2 fun y => by
    obtain ⟨x, k⟩ := skolem.1 (c.mono fun i c => c.surj (y i))
    refine ⟨fun j => ρ (x · j), ?_⟩
    simp only [e, ← map_pow, ← map_mul, ← map_sum, hρ.eq]
    simpa using k
  rel := hρ.surj.comp_left.forall.2 fun x z j => by
    simp only [comp_apply, ← map_inv, e, ← map_pow, ← map_mul, ← map_sum, ← ρ.map_zero, hρ.eq] at z ⊢
    filter_upwards [z, c] with i z c
    simpa using c.rel (x · i) (by simpa using z) j

theorem piZero_apply (m : ∀ i, WithZero (B i)) : piZero β m = fun i => WithZero.lift' (β i) (m i) := rfl

variable (β γ) in
theorem Over.exists_idem (h : Over U ξ) {s} (m : s ∈ U) : ∃ e : mon β γ ξ, pullbackMonoidToRings β γ ξ e = Der.ind s ∧ ∀ i, e.1.1 i = if i ∈ s then 1 else 0 :=
  have : (piZero β fun i => if i ∈ s then 1 else 0) = Der.ind s := funext fun i => by simp [piZero_apply, Der.ind]
  ⟨⟨(_, 1), ((congrArg ξ this).trans (h.ind m)).trans γ.map_one.symm⟩, this, fun _ => rfl⟩

variable [∀ i, Algebra (ZMod p) (A i)] [Algebra (ZMod p) κ]

theorem Spans.isBase_id {B : Type} [CommMonoid B] {γ : B →* κ} (s : Spans γ) [Module κ X] [Module (ZModMonoidAlgebra p B) X] (h) :
    IsBase (semi (al p γ) (.id X) h) :=
  ⟨fun g => exists_desc (fun _ => rfl) (s.surj _ fun b => ⟨_, al_el_eq_apply p γ b⟩) surjective_id g (by simp), fun _ => id⟩

theorem isDer_linearComplexDiagram {J B B' : Type} [CategoryTheory.SmallCategory J] [CommMonoid B] [CommMonoid B'] [Algebra (ZMod p) R] (X : LinearComplexDiagram R J) (Y : LinearComplexDiagram κ J)
    (β : B →* R) (v : B →* B') (γ : B' →* κ) (f : ∀ j, X.obj j →+ Y.obj j)
    (h : ∀ j, letI := Module.compHom (X.obj j) (al p β); ∃ e, IsBase (semi (al p (γ.comp v)) (f j) e) ∧ Pieces (X.obj j) (al p (γ.comp v))) :
    IsDer (X.cx p β) v γ (Y.cx p γ) fun j => f j.1 := fun j => by
  let m := Module.compHom (X.obj j) (al p β)
  obtain ⟨e, h⟩ := h j
  exact ⟨m, (Y.obj j).mod, semi _ (f j) e, fun b (x : X.obj j) => (X.action_complex_eq_smul p β (j, .star _) b x).trans (congrArg (· • x) (al_el_eq_apply p β b).symm),
    Y.action_complex_eq_smul p γ (j, .star _), fun _ => rfl, h⟩

theorem IndepOn.pieces {B : Type} [CommMonoid B] {β : B →* ∀ i, A i} {γ : B →* κ} {M : ∀ i, DGModule (A i)} (h : IndepOn p (∀ i, M i) β γ) :
    letI := Module.compHom (Patched (.id _) M) (al p β); Pieces (Patched (.id _) M) (al p γ) := fun n => by
  let a : Patched (RingHom.id (∀ i, A i)) M →ₗ[∀ i, A i] ∀ i, M i := ⟨⟨fun x i => pat.proj M i x, by simp [funext_iff]⟩, by simp [funext_iff]⟩
  have (x : Patched (RingHom.id (∀ i, A i)) M) (m : x ∈ DifferentialGrading.X n) : pat.mk (RingHom.id (∀ i, A i)) M n (a x) = x :=
    pat.induct_deg m (fun c x m => by simp [show a (pat.mk _ M n x) = x from funext fun i => pat.proj_mk i m]) (by simp +contextual)
  let _ := Module.compHom (Patched (.id _) M) (al p β)
  let _ := Module.compHom (∀ i, M i) (al p β)
  exact ⟨.of _ (∀ i, M i), ⟨a.toAddHom, fun c => a.map_smul (al p β c)⟩, ⟨(pat.mk (.id _) M n).toAddHom, fun c => (pat.mk (.id _) M n).map_smul (al p β c)⟩, h, this⟩

variable (ov : Over U ξ) (val : ∀ b : ∀ i, B i, ∃ g, (ξ fun i => β i (b i)) = γ g)
include ov val

theorem IndepOn.of_ultra [Nontrivial κ] [Algebra (ZMod p) R] (inj : Injective γ) (hπ : IsUltraproductMap U π) {f : (∀ i, F i) →+ X} (hf : IsUltraproductMap U f) {γ' : G' →* κ}
    (eβ : ∀ b x, f ((fun i => β i (b i)) • x) = β' (π b) • f x) (eγ : ∀ b, γ' (π b) = ξ fun i => β i (b i)) (k : IndepOn p X β' γ') :
    IndepOn p (∀ i, F i) (pullbackMonoidToRings β γ ξ) (γ.comp (pullbackMonoidSnd β γ ξ)) := by
  have eA (m i) : pullbackMonoidToRings β γ ξ m i = WithZero.lift' (β i) (m.1.1 i) := rfl
  have (m : mon β γ ξ) : ∀ᶠ i in U, m.1.1 i ≠ 0 := Ultrafilter.eventually_not.2 fun z => ((Group.isUnit (pullbackMonoidSnd β γ ξ m)).map γ).ne_zero <| by
    rw [← map_pullbackMonoidToRings, ov _ 0 (z.mono fun i z => by simp [eA, z]), map_zero]
  choose b hb using fun m => skolem.1 ((this m).mono fun _ => WithZero.ne_zero_iff_exists.1)
  have eb (m) : ∀ᶠ i in U, pullbackMonoidToRings β γ ξ m i = β i (b m i) := (hb m).mono fun i e => by rw [eA, ← e]; rfl
  have eq (m c) : π (b m) = π c ↔ ∀ᶠ i in U, m.1.1 i = c i := (hπ.eq _ _).trans (eventually_congr ((hb m).mono fun i e => by simp [← e]))
  let q : mon β γ ξ →* G' := .mk' (fun m => π (b m)) fun m m' => by
    rw [← map_mul, eq]; filter_upwards [hb m, hb m'] with i x y; simp [x, y]
  have eg (m) : γ m.1.2 = γ' (q m) := m.2.symm.trans ((ov _ _ (eb m)).trans (eγ _).symm)
  choose e e1 e2 using fun s => ov.exists_idem β γ (s := s)
  have e3 (s m) : q (e s m) = 1 := ((eq _ 1).2 (eventually_of_mem m (by simp [e2]))).trans π.map_one
  refine k.of_loc q f (hπ.surj.forall.2 fun c => ?_) hf.surj eg (fun m x => ((hf.eq _ _).2 ((eb m).mono (by simp +contextual))).trans (eβ (b m) x))
    (fun m m' h => ?_) fun x z => ?_
  · obtain ⟨g, h⟩ := val c
    exact ⟨⟨(fun i => c i, g), h⟩, (eq _ _).2 (by simp)⟩
  · have : {i | m.1.1 i = m'.1.1 i} ∈ U := (((eq _ _).1 h).and (hb m')).mono fun _ h => h.1.trans h.2
    exact ⟨_, e3 _ this, Subtype.ext (Prod.ext (funext fun i => by simp +contextual [e2]) (congrArg (_ * ·) (inj (by rw [eg, eg, h]))))⟩
  · exact ⟨_, e3 {i | x i = 0} ((hf.eq x 0).1 (by simpa)), funext fun i => by simp [e1, ind]⟩

variable (gen : ∀ S : Subring (∀ i, A i), (∀ (b : ∀ i, B i) (a : ∀ i, A i), (∀ᶠ i in U, a i = β i (b i)) → a ∈ S) → (∀ a ∈ S, ξ a = 0 → ∀ r, r * a ∈ S) → ∀ a, a ∈ S)
include gen

theorem isBase_ofPi (M : ∀ i, DGModule (A i)) [Module (ZModMonoidAlgebra p (mon β γ ξ)) (Patched (.id _) M)]
    (sm : ∀ (b : mon β γ ξ) (x : Patched (.id _) M), el p b • x = pullbackMonoidToRings β γ ξ b • x) :
    ∃ e, IsBase (semi (al p (γ.comp (pullbackMonoidSnd β γ ξ))) (pat.ofPi ξ M).toAddMonoidHom e) := by
  refine ⟨fun b x => by simp [sm, map_pullbackMonoidToRings], ?_⟩
  refine ⟨fun g => ?_, fun S k => pat.induct (fun n c x m => S.smul_mem c (pat.ofPi_mk ξ m ▸ k _)) fun _ _ => S.add_mem⟩
  let S : Subring (∀ i, A i) :=
    { carrier := {a | ∀ x, g (a • x) = ξ a • g x}, one_mem' := by simp, zero_mem' := by simp, neg_mem' := by simp
      mul_mem' := by simp +contextual [mul_smul], add_mem' := by simp +contextual [add_smul] }
  have s1 (b) : pullbackMonoidToRings β γ ξ b ∈ S := fun x => by simp [← sm, map_pullbackMonoidToRings]
  have s2 (a) (m : a ∈ S) (z : ξ a = 0) (r) : r * a ∈ S := fun x => by simp [mul_comm r, mul_smul, m _, z]
  have all : ∀ a x, g (a • x) = ξ a • g x := gen S (fun b a m => by
    obtain ⟨c, k⟩ := val b
    obtain ⟨e, he, -⟩ := ov.exists_idem β γ m
    have : (fun i => β i (b i)) ∈ S := s1 ⟨(fun i => b i, c), k⟩
    convert add_mem this (s2 _ (sub_mem S.one_mem (s1 e)) (by simp [he, ov.ind m]) (a - fun i => β i (b i)))
    ext i; by_cases z : a i = β i (b i) <;> simp [he, ind, z]) s2
  exact ⟨pat.lift fun n => (⟨g.toAddHom, all⟩ : _ →ₛₗ[ξ] _).comp (pat.mk (.id _) M n),
    pat.induct (fun n c x m => by simp [all, pat.ofPi_mk _ m, pat.lift_mk _ m]) fun _ _ a b => by simp only [map_add, a, b]⟩

omit ov val gen in
theorem isMap_ofPi {J : Type} [CategoryTheory.SmallCategory J] (X : ∀ i, LinearComplexDiagram (A i) J) :
    IsMap (sc J (pullbackMonoidSnd β γ ξ)) (productLiftComplex p β γ ξ X) (patchedComplex p γ ξ X) 0 fun j => pat.ofPi ξ fun i => (X i).obj j.1 := by
  have nat {M M' : ∀ i, DGModule (A i)} {e} {f : ∀ i, M i →ₗ[A i] M' i} (k : ∀ i, Deg e (f i)) :
      ∀ x, pat.ofPi ξ M' (pat.map _ e f x) = pat.map ξ e f (pat.ofPi ξ M x) :=
    pat.induct (fun n c x m => by simp [pat.map_mk _ _ m, pat.ofPi_mk _ m, pat.ofPi_mk ξ fun i => k i (m i)]) (by simp +contextual)
  have deg (M : ∀ i, DGModule (A i)) : Deg 0 (pat.ofPi ξ M) := fun n x m => by
    refine pat.induct_deg m (fun c x m => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
    rw [LinearMap.map_smulₛₗ, pat.ofPi_mk _ m, add_zero]; exact pat.smul_mem _ (pat.mk_mem _ _)
  refine ⟨⟨fun j => (pat.ofPi ξ fun i => (X i).obj j.1).map_add, fun _ => deg _, fun {_ j} ψ x => ?_⟩, fun j x => (nat (fun i => ((X i).obj j.1).deg_D) x).symm⟩
  have := (pat.ofPi ξ fun i => (X i).obj j.1).map_smulₛₗ (pullbackMonoidToRings β γ ξ ψ.2) (pat.map _ 0 (fun i => (X i).map ψ.1) x)
  rw [map_pullbackMonoidToRings, nat fun i => ((X i).isHom ψ.1).deg] at this
  exact this

theorem patchable_of (sp : Spans γ) (h : ∀ M : ∀ i, DGModule (A i), (∀ i, Module.Projective (A i) (M i)) →
    IndepOn p (∀ i, M i) (pullbackMonoidToRings β γ ξ) (γ.comp (pullbackMonoidSnd β γ ξ)) ∧ IndepOn p (Patched ξ M) γ γ) : Patchable p β γ ξ := fun J _ X pr N hN => by
  replace h (j : J) := h (fun i => (X i).obj j) (pr · j)
  have a := isDer_linearComplexDiagram (p := p) (LinearComplexDiagram.pat (RingHom.id (∀ i, A i)) X) (LinearComplexDiagram.pat ξ X) (pullbackMonoidToRings β γ ξ) (pullbackMonoidSnd β γ ξ) γ
    (fun j => (pat.ofPi ξ fun i => (X i).obj j).toAddMonoidHom) fun j => by
    let _ := Module.compHom (Patched (RingHom.id (∀ i, A i)) fun i => (X i).obj j) (al p (pullbackMonoidToRings β γ ξ))
    obtain ⟨e, b⟩ := isBase_ofPi (p := p) ov val gen (fun i => (X i).obj j) fun b x => by rw [← al_el_eq_apply p (pullbackMonoidToRings β γ ξ) b]; rfl
    have := (h j).1.pieces
    exact ⟨e, b, this⟩
  have b := isDer_linearComplexDiagram (p := p) (LinearComplexDiagram.pat ξ X) (LinearComplexDiagram.pat ξ X) γ (.id G) γ (fun _ => .id _) fun j => by
    let _ := Module.compHom (Patched ξ fun i => (X i).obj j) (al p γ)
    rw [γ.comp_id]
    exact ⟨fun _ _ => rfl, sp.isBase_id _, Indep.pieces (h j).2⟩
  exact a.univ sp (isMap_ofPi X) b (sp.isLin hN)

end ArtinAllFields.SphereSpectrum.Pat.Der
