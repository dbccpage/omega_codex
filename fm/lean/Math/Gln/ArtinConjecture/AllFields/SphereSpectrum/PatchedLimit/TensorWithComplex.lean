import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Defs
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open Function
open ArtinAllFields.OperatorCalculus.CoefficientChange (one)

section
variable {R R' A A' V V' α β : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [AddCommGroup V] [Module A V] [AddCommGroup V']
  [Module A' V'] [Fintype α] (ρ : R →+* Module.End A V)

def comb (e : α → V) : (α → R) →ₛₗ[ρ] V := ⟨⟨fun r => ∑ k, ρ (r k) (e k), by simp [Finset.sum_add_distrib]⟩, by simp⟩

theorem comb_apply (e : α → V) (r) : comb ρ e r = ∑ k, ρ (r k) (e k) := rfl

variable (α β) in
def HasPresentation : Prop := ∃ e : α → V, Surjective (comb ρ e) ∧ ∃ a : β → α → R, (comb ρ e).ker = .span R (Set.range a)

@[elab_as_elim] theorem tens_ind {x : R →+* R'} {Y : OperatorCalculus.Cx R} {n} {P : ((OperatorCalculus.tens x).cx.obj Y).X n → Prop}
    (of : ∀ (r : R') y, P (r • one x (Y.X n) y)) (add : ∀ a b, P a → P b → P (a + b)) (a) : P a :=
  letI := x.toAlgebra
  TensorProduct.induction_on (R := R) (M := R') (N := Y.X n) (motive := P) a ((zero_smul R' (one x (Y.X n) 0)).subst (of 0 0))
    (fun r y => (TensorProduct.tmul_eq_smul_one_tmul r y).symm.subst (of r y)) add

namespace IsTens
variable {ρ} {Y Y' : OperatorCalculus.Cx R} {X : DGModule A} {X' : DGModule A'} {b : ∀ n, Y.X n →+ V →ₗ[A] X}

theorem base {x : R →+* R'} {ρ : R' →+* Module.End A V} (h : IsTens (ρ.comp x) Y X b) :
    ∃ b', IsTens ρ ((OperatorCalculus.tens x).cx.obj Y) X b' ∧ ∀ n y v, b' n (one x (Y.X n) y) v = b n y v := by
  have ex (n) : ∃ b' : ((OperatorCalculus.tens x).cx.obj Y).X n →+ V →ₗ[A] X, ∀ (r : R') y v, b' (r • one x (Y.X n) y) v = b n y (ρ r v) :=
    letI := x.toAlgebra
    ⟨TensorProduct.liftAddHom (R := R) (M := R') (N := Y.X n) (.mk' (fun r => .mk' (b n · ∘ₗ ρ r) fun _ _ => by ext; simp) fun _ _ => by ext; simp)
      fun a r y => LinearMap.ext fun v => (congrArg (b n y) congr($(ρ.map_mul (x a) r) v)).trans (h.bal n a y _).symm,
      fun r y v => congrArg (fun r => b n y (ρ r v)) (mul_one r)⟩
  choose b' e using ex
  have e1 (n y v) : b' n (one x (Y.X n) y) v = b n y v := by simpa using e n 1 y v
  refine ⟨b', ⟨fun n r y v => ?_, fun n y v => ?_, fun n y v => ?_, fun k => h.ind fun n y v => e1 n y v ▸ k .., fun T _ _ f k => ?_⟩, e1⟩
  · refine tens_ind (fun s y => ?_) (fun _ _ a b => by simp only [smul_add, map_add, LinearMap.add_apply, a, b]) y
    rw [smul_smul, e, e, mul_comm, map_mul]; rfl
  · exact tens_ind (fun s y => e n s y v ▸ h.deg ..) (fun _ _ a b => by rw [map_add]; exact add_mem a b) y
  · refine tens_ind (fun s y => ?_) (fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]) y
    rw [e, h.comm, ← e, LinearMap.map_smul]; rfl
  obtain ⟨g, hg⟩ := h.lift T (fun n => (f n).comp (one x (Y.X n)).toAddMonoidHom) fun n r y v =>
    (congrArg (f n · v) ((one x _).map_smulₛₗ r y)).trans (k ..)
  exact ⟨g, fun n y v => tens_ind (fun s y => by rw [e, hg, k]; rfl) (fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]) y⟩

variable (h : IsTens ρ Y X b)
include h

@[elab_as_elim] theorem ind_part {P : X → Prop} (n) (of : ∀ y v, P (b n y v)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P (X.isDG.part (-n) x) := by
  refine h.ind (P := fun x => P (X.isDG.part (-n) x)) (fun m y v => ?_) (fun _ _ a b => by rw [map_add]; exact add _ _ a b) x
  rw [X.isDG.part_apply _ (h.deg ..)]
  split_ifs with e
  · obtain rfl := neg_injective e; exact of ..
  · simpa using of 0 0

@[elab_as_elim] theorem ind_deg {P : X → Prop} {n x} (m : x ∈ DifferentialGrading.X (-n)) (of : ∀ y v, P (b n y v)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  X.isDG.part_self m ▸ h.ind_part n of add x

theorem exists_map {ρ' : R →+* Module.End A' V'} {b'} (h' : IsTens ρ' Y' X' b') (η : Y ⟶ Y') {π : A →+* A'} (g : V →ₛₗ[π] V')
    (e : ∀ r v, g (ρ r v) = ρ' r (g v)) : ∃ F : X →ₛₗ[π] X', IsHom 0 F ∧ ∀ n y v, F (b n y v) = b' n ((η.f n).hom y) (g v) := by
  obtain ⟨F, k⟩ : ∃ F : X →ₛₗ[π] X', ∀ n y v, F (b n y v) = b' n ((η.f n).hom y) (g v) := by
    let _ : Module A X' := .compHom _ π
    obtain ⟨F, k⟩ := h.lift X' (fun n => .mk' (fun y => ⟨((b' n ((η.f n).hom y)).comp g).toAddHom, ((b' n _).comp g).map_smulₛₗ⟩)
      fun _ _ => by ext; simp) fun n r y v => by simp [h'.bal, e]
    exact ⟨⟨F.toAddHom, F.map_smul⟩, k⟩
  refine ⟨F, ⟨fun n x m => ?_, h.ind (fun n y v => ?_) (by simp +contextual)⟩, k⟩
  · obtain ⟨n, rfl⟩ := neg_surjective n
    exact h.ind_deg m (fun y v => by rw [k, add_zero]; exact h'.deg ..) fun _ _ a b => by rw [map_add]; exact add_mem a b
  · rw [h.comm, k, k, h'.comm]; exact congr(b' _ ($(η.comm n (n + 1)).hom y) (g v))

theorem addLift {T : Type} [AddCommGroup T] {n} (f : Y.X n →+ V →+ T) (e : ∀ (r : R) y v, f (r • y) v = f y (ρ r v)) :
    ∃ g : X →+ T, ∀ y v, g (b n y v) = f y v := by
  let _ : SMul A (A →+ T) := ⟨fun a f => f.comp (.mulRight a)⟩
  have s (a c : A) (f : A →+ T) : (a • f) c = f (c * a) := rfl
  let _ : Module A (A →+ T) := .ofMinimalAxioms (fun _ _ _ => rfl) (fun _ _ _ => by ext; simp [s, mul_add]) (fun _ _ _ => by ext; simp [s, mul_assoc])
    fun _ => by ext; simp [s]
  obtain ⟨F, k⟩ : ∃ F : Y.X n →+ V →ₗ[A] A →+ T, ∀ y v a, F y v a = f y (a • v) :=
    ⟨.mk' (fun y => ⟨⟨fun v => .mk' (fun a => f y (a • v)) (by simp [add_smul]), fun _ _ => by ext; simp⟩,
      fun _ _ => AddMonoidHom.ext fun _ => congrArg (f y) (smul_smul ..)⟩) fun _ _ => by ext; simp, fun _ _ _ => rfl⟩
  obtain ⟨g, hg⟩ := h.lift (A →+ T) (Pi.single n F) fun m r y v => by
    obtain rfl | ne := eq_or_ne m n
    · ext; simp [k, e]
    · simp [ne]
  exact ⟨.mk' (g · 1) (by simp), by simp [hg, k]⟩

theorem sum_smul (e : α → V) (r : α → R) {n} (y : Y.X n) : ∑ k, b n (r k • y) (e k) = b n y (comb ρ e r) := by simp [h.bal, comb_apply]

theorem exists_coords {e : α → V} (su : Surjective (comb ρ e)) (n x) : ∃ y : α → Y.X n, ∑ k, b n (y k) (e k) = X.isDG.part (-n) x := by
  refine h.ind_part (P := fun x => ∃ y : α → Y.X n, ∑ k, b n (y k) (e k) = x) n (fun y => su.forall.2 fun r => ⟨_, h.sum_smul e r y⟩) ?_ x
  rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩; exact ⟨a + c, by simp [Finset.sum_add_distrib]⟩

theorem exists_rel [Fintype β] {e : α → V} (su : Surjective (comb ρ e)) {a : β → α → R} (ker : (comb ρ e).ker = .span R (Set.range a)) {n}
    {y : α → Y.X n} (z : ∑ k, b n (y k) (e k) = 0) : ∃ u : β → Y.X n, ∀ k, ∑ l, a l k • u l = y k := by
  classical
  let L : (β → Y.X n) →+ α → Y.X n := .mk' (fun u k => ∑ l, a l k • u l) fun _ _ => by ext; simp [Finset.sum_add_distrib]
  let q := QuotientAddGroup.mk' L.range
  obtain ⟨f, hf⟩ : ∃ f : Y.X n → V → _ ⧸ L.range, ∀ m r, f m (comb ρ e r) = q (r · • m) := by
    choose s hs using su
    refine ⟨fun m v => q (s v · • m), fun m r => QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (ker.le (show s (comb ρ e r) - r ∈ _ by simp [hs]))
    exact ⟨(c · • m), funext fun k => by simpa [L, Finset.sum_smul, sub_smul, smul_smul, mul_comm] using congr($hc k • m)⟩
  obtain ⟨g, (hg : ∀ y v, _ = f y v)⟩ := h.addLift (n := n)
    (.mk' (fun m => .mk' (f m) (su.forall₂.2 fun r s => by rw [← map_add, hf, hf, hf]; exact congrArg q (funext fun _ => add_smul ..)))
      fun m m' => AddMonoidHom.ext (su.forall.2 fun r => show f _ _ = f _ _ + f _ _ by simp only [hf, smul_add]; rfl))
    fun c m => su.forall.2 fun r => show f _ _ = f _ (ρ c • comb ρ e r) by
      rw [← LinearMap.map_smulₛₗ, hf, hf]; exact congrArg q (funext fun _ => (smul_comm ..).trans (smul_smul ..))
  have this (k) : g (b n (y k) (e k)) = q (Pi.single k (y k)) := by
    rw [hg, show e k = comb ρ e (Pi.single k 1) by rw [comb_apply, Fintype.sum_eq_single k] <;> simp +contextual, hf]
    congr 1; ext; simp [Pi.single_apply]
  obtain ⟨u, hu⟩ := (QuotientAddGroup.eq_zero_iff y).1 (show q y = 0 by
    rw [← g.map_zero, ← z, map_sum]; simp only [this, ← map_sum, Finset.univ_sum_single])
  exact ⟨u, congrFun hu⟩

end IsTens
end

variable {ι I κ Q α β : Type} {σ : ι → I} {R : I → Type} {A V : ι → Type} [∀ a, CommRing (R a)] [∀ i, CommRing (A i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module (A i) (V i)] [CommRing κ] (ξ : (∀ i, A i) →+* κ)

def Large (U : Set ι) : Prop := ∀ a a', (∀ i ∈ U, a i = a' i) → ξ a = ξ a'

def limFn (π : ∀ i, V i →ₗ[A i] Q → A i) : (∀ i, V i) →ₛₗ[ξ] Q → κ where
  toFun v q := ξ fun i => π i (v i) q
  map_add' _ _ := funext fun _ => (congrArg ξ (by ext; simp)).trans (ξ.map_add ..)
  map_smul' _ _ := funext fun _ => (congrArg ξ (by ext; simp)).trans (ξ.map_mul ..)

variable {ξ} {U : Set ι}

theorem Large.congr (h : Large ξ U) {T : Type} [AddCommGroup T] [Module κ T] (f : (∀ i, V i) →ₛₗ[ξ] T) {v w} (e : ∀ i ∈ U, v i = w i) : f v = f w := by
  classical
  let u (i) : A i := if i ∈ U then 1 else 0
  have := congrArg f (show u • v = u • w by ext i; simp +contextual [u, e])
  rwa [f.map_smulₛₗ, f.map_smulₛₗ, h u 1 fun _ m => if_pos m, map_one, one_smul, one_smul] at this

theorem pick (inj : Injective σ) (T : I → Type) [∀ a, Nonempty (T a)] {P : ∀ i, T (σ i) → Prop} (h : ∀ i ∈ U, ∃ y, P i y) :
    ∃ y : ∀ a, T a, ∀ i ∈ U, P i (y (σ i)) := by
  choose! y h using h
  refine ⟨fun a => Classical.epsilon fun z => ∀ i, σ i = a → HEq (y i) z, fun i m => Eq.subst (eq_of_heq ?_) (h i m)⟩
  exact Classical.epsilon_spec (p := fun z => ∀ k, σ k = σ i → HEq (y k) z) ⟨y i, fun k e => inj e ▸ .rfl⟩ i rfl

theorem isTens_pi [Finite Q] [Fintype α] [Fintype β] (inj : Injective σ) {Y : ∀ a, OperatorCalculus.Cx (R a)} {X : ∀ i, DGModule (A i)}
    {ρ : ∀ i, R (σ i) →+* Module.End (A i) (V i)} {b : ∀ i n, (Y (σ i)).X n →+ V i →ₗ[A i] X i} (h : ∀ i, IsTens (ρ i) (Y (σ i)) (X i) (b i))
    {π : ∀ i, V i →ₗ[A i] Q → A i} (hU : Large ξ U) (bij : ∀ i ∈ U, Bijective (π i)) (fp : ∀ i ∈ U, HasPresentation α β (ρ i))
    {ρ' : (∀ a, R a) →+* Module.End κ (Q → κ)} (act : ∀ r v, ρ' r (limFn ξ π v) = limFn ξ π fun i => ρ i (r (σ i)) (v i)) :
    ∃ b', IsTens ρ' (OperatorCalculus.pi Y) (Pat.pat ξ X) b' ∧ Submodule.span κ (Set.range (limFn ξ π)) = ⊤ ∧
      ∀ n (y : ∀ a, (Y a).X n) v, b' n y (limFn ξ π v) = Pat.pat.mk ξ X (-n) fun i => b i n (y (σ i)) (v i) := by
  classical
  have := Fintype.ofFinite Q
  choose! δ hδ using fun q i m => (bij i m).2 (Pi.single q 1)
  have sp : Submodule.span κ (Set.range (limFn ξ π)) = ⊤ := top_unique ((Pi.basisFun κ Q).span_eq.ge.trans (Submodule.span_mono (by
    rintro _ ⟨q, rfl⟩
    refine ⟨δ q, funext fun x => (hU _ (if x = q then 1 else 0) fun i m => ?_).trans (by simp [Pi.single_apply])⟩
    simp [hδ q i m, Pi.single_apply, ite_apply])))
  have ex (n) (y : ∀ a, (Y a).X n) : ∃ f : (Q → κ) →ₗ[κ] Patched ξ X, ∀ v, f (limFn ξ π v) = Pat.pat.mk ξ X (-n) fun i => b i n (y (σ i)) (v i) := by
    refine ⟨Fintype.linearCombination κ fun q => Pat.pat.mk ξ X (-n) fun i => b i n (y (σ i)) (δ q i), fun v => ?_⟩
    show ∑ q, ξ (fun i => π i (v i) q) • _ = _
    simp only [← LinearMap.map_smulₛₗ, ← map_sum]
    refine hU.congr _ fun i m => ?_
    have : ∑ q, π i (v i) q • δ q i = v i := (bij i m).1 (by ext; simp [hδ _ i m, Pi.single_apply])
    simpa using congrArg (b i n (y (σ i))) this
  obtain ⟨b', E⟩ : ∃ b' : ∀ n, (∀ a, (Y a).X n) →+ (Q → κ) →ₗ[κ] Patched ξ X, ∀ n y v,
      b' n y (limFn ξ π v) = Pat.pat.mk ξ X (-n) fun i => b i n (y (σ i)) (v i) := by
    choose f E using ex
    refine ⟨fun n => .mk' (f n) fun _ _ => LinearMap.ext_on_range sp fun v => ?_, E⟩
    rw [LinearMap.add_apply, E, E, E, ← map_add]; congr 1; ext; simp
  choose! e su rel using fp
  obtain ⟨a, rel⟩ := pick inj (fun c => β → α → R c) rel
  choose s hs using fun n (x : ∀ i, X i) => pick inj (fun c => α → (Y c).X n) fun i (m : i ∈ U) => (h i).exists_coords (su i m) n (x i)
  refine ⟨b', ⟨fun n r (y : ∀ a, (Y a).X n) => ?_, fun n y v => ?_, fun n y => ?_, fun of add => ?_, ?_⟩, sp, E⟩
  · refine LinearMap.congr_fun (f := b' n (r • y)) (g := b' n y ∘ₗ ρ' r) (LinearMap.ext_on_range sp fun v => ?_)
    simp only [LinearMap.comp_apply, act, E, ← (h _).bal]; rfl
  · exact (sp.ge.trans ((Submodule.span_le (p := ((Pat.pat.isDifferentialGraded_patched ξ X).piece (-n)).comap (b' n y))).2
      (Set.range_subset_iff.2 fun v => show _ ∈ DifferentialGrading.X _ from E n y v ▸ Pat.pat.mk_mem ..))) trivial
  · refine LinearMap.congr_fun (f := (Pat.pat ξ X).D ∘ₗ b' n y) (g := b' _ _) (LinearMap.ext_on_range sp fun v => ?_)
    rw [LinearMap.comp_apply, E, E, DGModule.D_apply, Pat.pat.d_mk fun i => (h i).deg .., neg_add']
    simp only [(h _).comm]; rfl
  · refine Pat.pat.induct (fun n c x m => ?_) add
    obtain ⟨n, rfl⟩ := neg_surjective n
    have : c • Pat.pat.mk ξ X (-n) x = ∑ k, b' n (s n x · k) (c • limFn ξ π (e · k)) := by
      simp only [LinearMap.map_smul, E, ← Finset.smul_sum, ← map_sum]
      exact congrArg _ (hU.congr _ fun i u => by rw [Finset.sum_apply, hs n x i u, IsDifferentialGraded.part_self _ (m i)])
    exact this ▸ Finset.sum_induction _ _ add ((b' 0 0).map_zero.subst (of 0 0 0)) fun _ _ => of ..
  intro T _ _ (f : ∀ n, (∀ a, (Y a).X n) →+ (Q → κ) →ₗ[κ] T) (bal : ∀ n (r : ∀ a, R a) (y : ∀ a, (Y a).X n) v, f n (r • y) v = f n y (ρ' r v))
  suffices ex : ∀ m, ∃ g : (∀ i, X i) →ₛₗ[ξ] T, ∀ n, -n = m → ∀ y v, f n y (limFn ξ π v) = g fun i => b i n (y (σ i)) (v i) by
    choose g hg using ex
    refine ⟨Pat.pat.lift g, fun n y => LinearMap.congr_fun (f := Pat.pat.lift g ∘ₗ b' n y) (g := f n y) (LinearMap.ext_on_range sp fun v => ?_)⟩
    rw [LinearMap.comp_apply, E, Pat.pat.lift_mk _ fun i => (h i).deg .., hg _ n rfl]
  refine neg_surjective.forall.2 fun n => ?_
  have cg {y y' : ∀ a, (Y a).X n} (k : ∀ i ∈ U, y (σ i) = y' (σ i)) (v) : f n y (limFn ξ π v) = f n y' (limFn ξ π v) := by
    let u (a) : R a := if y a = y' a then 1 else 0
    rw [← (act u v).trans (hU.congr _ (w := v) fun i m => by simp [u, k i m]), ← bal, ← bal]
    congr 2; ext; simp +contextual [u]
  let F : (∀ c, α → (Y c).X n) →+ T := .mk' (fun y => ∑ k, f n (y · k) (limFn ξ π (e · k))) fun _ _ => by
    simp only [← Finset.sum_add_distrib, ← LinearMap.add_apply, ← map_add]; rfl
  have key (x y) (z : ∀ i ∈ U, ∑ k, b i n ((y : ∀ c, α → (Y c).X n) (σ i) k) (e i k) = (X i).isDG.part (-n) ((x : ∀ i, X i) i)) : F (s n x) = F y := by
    obtain ⟨u, hu⟩ := pick inj (fun c => β → (Y c).X n) fun i (m : i ∈ U) =>
      (h i).exists_rel (su i m) (rel i m) (y := (s n x - y) (σ i)) (by simp [hs n x i m, z i m])
    rw [← sub_eq_zero, ← map_sub]
    refine (Finset.sum_congr rfl fun k _ => cg (y' := ∑ l, (a · l k) • (u · l)) (fun i m => by rw [Finset.sum_apply, ← hu i m]; rfl) _).trans ?_
    simp only [map_sum, LinearMap.sum_apply, bal, act]
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun l _ => ?_)
    rw [← map_sum, ← map_sum, hU.congr (limFn ξ π) (w := 0) fun i m => by
      rw [Finset.sum_apply]; exact (rel i m).ge (Submodule.subset_span ⟨l, rfl⟩), map_zero, map_zero]
  let g : (∀ i, X i) →+ T := .mk' (fun x => F (s n x)) fun _ _ => (key _ _ fun i m => by simp [Finset.sum_add_distrib, hs n _ i m]).trans (F.map_add ..)
  have hg (y v) : f n y (limFn ξ π v) = g fun i => b i n (y (σ i)) (v i) := by
    obtain ⟨r, hr⟩ := pick inj (fun c => α → R c) fun i m => su i m (v i)
    refine .trans ?_ (key _ (fun c k => r c k • y c) fun i m => by rw [(h i).sum_smul, hr i m, IsDifferentialGraded.part_self _ ((h i).deg ..)]).symm
    show _ = ∑ k, f n ((r · k) • y) _
    simp only [bal, act, ← map_sum]
    exact congrArg _ (hU.congr _ fun i m => by rw [Finset.sum_apply, ← hr i m]; rfl)
  refine ⟨⟨g.toAddHom, fun c x => ?_⟩, fun m k => by obtain rfl := neg_injective k; exact hg⟩
  show g _ = ξ c • ∑ k, f n _ _
  simp only [Finset.smul_sum, ← LinearMap.map_smul, ← (limFn ξ π).map_smulₛₗ]
  simp only [hg, ← map_sum]
  refine key _ _ fun i m => ?_
  simp [← Finset.smul_sum, hs n _ i m, IsDifferentialGraded.part_self _ (IsDifferentialGraded.part_mem ..)]

end ArtinAllFields.SphereSpectrum.Lim
