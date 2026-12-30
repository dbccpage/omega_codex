import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FiniteToriDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaMap
noncomputable section
namespace ArtinAllFields.SphereSpectrum.Lim.InducedChains
open Ch Function
variable {R A V T : Type} [CommRing R] [CommRing A] [AddCommGroup V] [AddCommGroup T] [Module A V]

variable (A V T) in
abbrev coMod : Module A (V →+ T) where
  smul a f := f.comp (DistribSMul.toAddMonoidHom V a)
  one_smul f := AddMonoidHom.ext fun v => congrArg f (one_smul A v)
  mul_smul a b f := AddMonoidHom.ext fun v => congrArg f ((mul_smul a b v).trans (smul_comm a b v))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b f := AddMonoidHom.ext fun v => (congrArg f (add_smul a b v)).trans (map_add f _ _)
  zero_smul f := AddMonoidHom.ext fun v => (congrArg f (zero_smul A v)).trans (map_zero f)

section sys
variable {Γ I : Type} [Group Γ] {Ψ : Sys A Γ I V}

theorem exists_addHom [Module R V] {Φ : Sys R Γ I V} (v : Φ.Valid) (act : Φ.act = Ψ.act) (eqv : Φ.ρ = Ψ.ρ) (sub : ∀ s, ∀ f ∈ Φ.sub s, f ∈ Ψ.sub s)
    (null : ∀ s, ∀ f ∈ Φ.null s, f ∈ Ψ.null s) : ∃ F : Φ.Ch →+ Ψ.Ch, ∀ s, ∀ f ∈ Φ.sub s, F (Φ.of s f) = Ψ.of s f := by
  let _ := coMod R R Ψ.Ch
  obtain ⟨c1, c2, c3, c4⟩ := Ψ.isCo_of
  have mem {s f} (m : f ∈ Φ.sub s) (r : R) := sub s _ (Submodule.smul_mem _ r m)
  have ex (s f) : ∃ η : R →+ Ψ.Ch, (s = [] → η = 0) ∧ (f ∈ Φ.sub s → ∀ r, η r = Ψ.of s (r • f)) := by
    by_cases m : f ∈ Φ.sub s
    · exact ⟨.mk' (fun r => Ψ.of s (r • f)) fun a b => by rw [add_smul, (c2 s).add _ (mem m a) _ (mem m b)],
        by rintro rfl; ext; simp, fun _ _ => rfl⟩
    · exact ⟨0, fun _ => rfl, fun h => (m h).elim⟩
  choose η h0 h using ex
  have co : Φ.IsCo η := by
    refine ⟨fun f => h0 _ f rfl, fun s => ⟨fun f m g n => ?_, fun a f m => ?_⟩, fun s f m z => ?_, fun γ s f m m' => ?_⟩ <;> ext r
    · rw [AddMonoidHom.add_apply, h _ _ m, h _ _ n, h _ _ (add_mem m n), smul_add, (c2 s).add _ (mem m r) _ (mem n r)]
    · rw [h _ _ (Submodule.smul_mem _ a m), smul_comm, smul_smul, ← h _ _ m]; rfl
    · exact (h _ _ m r).trans (c3 s _ (mem m r) (null s _ (Submodule.smul_mem _ r z)))
    · rw [h _ _ m, h _ _ m', ← (v.lin γ).map_smul, act, eqv]
      exact c4 γ s _ (mem m r) (by rw [← act, ← eqv, (v.lin γ).map_smul]; exact mem m' r)
  exact ⟨.mk' (Φ.desc η · 1) (by simp), fun s f m => by simp [co.desc_of m, h _ _ m]⟩

theorem exists_addEquiv [Module R V] {Φ : Sys R Γ I V} (v : Φ.Valid) (v' : Ψ.Valid) (act : Φ.act = Ψ.act) (eqv : Φ.ρ = Ψ.ρ)
    (sub : ∀ s f, f ∈ Φ.sub s ↔ f ∈ Ψ.sub s) (null : ∀ s f, f ∈ Φ.null s ↔ f ∈ Ψ.null s) :
    ∃ F : Φ.Ch ≃+ Ψ.Ch, ∀ s, ∀ f ∈ Φ.sub s, F (Φ.of s f) = Ψ.of s f := by
  obtain ⟨F, hF⟩ := exists_addHom v act eqv (fun s f => (sub s f).1) fun s f => (null s f).1
  obtain ⟨G, hG⟩ := exists_addHom v' act.symm eqv.symm (fun s f => (sub s f).2) fun s f => (null s f).2
  refine ⟨⟨⟨F, G, fun x => ?_, fun x => ?_⟩, F.map_add⟩, hF⟩ <;> induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s f m => simp only [hF s f (by simpa only [sub] using m), hG s f (by simpa only [sub] using m)]

theorem isHom_of [Module R T] {Φ : Sys R Γ I T} (v : Φ.Valid) (v' : Ψ.Valid) (F : Φ.Ch →+ Ψ.Ch) {θ : T → V} (sub : ∀ s, ∀ f ∈ Φ.sub s, θ f ∈ Ψ.sub s)
    (h : ∀ s, ∀ f ∈ Φ.sub s, F (Φ.of s f) = Ψ.of s (θ f)) : IsHom 0 F := by
  refine ⟨fun n x => Sys.mem_of_deg F fun s f m l => by rw [h _ _ m, add_zero]; exact Sys.of_mem l, fun x => ?_⟩
  induction x using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, a, b]
  | of s f m =>
    rw [h _ _ m, v.d_of m, v'.d_of (sub s f m), ArtinSoluble.Z.K.map_cob]
    refine ArtinSoluble.Z.K.cob_congr fun t le _ => ?_
    rcases eq_or_ne t [] with rfl | ne
    · simp
    · exact (h _ _ (v.sub_anti ne (by first | exact le | exact le.subset) m)).symm

end sys

section dg
variable {L M M' P P' : Type} [AddCommGroup L] [Module R L] [DifferentialGrading L] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup M'] [Module R M'] [DifferentialGrading M']
  [AddCommGroup P] [Module A P] [DifferentialGrading P] [AddCommGroup P'] [Module A P'] [DifferentialGrading P']

structure IsBalancedTensorProduct (ρ : R →+* Module.End A V) (b : M →+ V →ₗ[A] P) : Prop where
  bal : ∀ (r : R) y v, b (r • y) v = b y (ρ r v)
  hom : ∀ v, IsHom 0 (b · v)
  ind : ∀ {Q : P → Prop}, (∀ y v, Q (b y v)) → (∀ x y, Q x → Q y → Q (x + y)) → ∀ x, Q x
  lift : ∀ (T : Type) [AddCommGroup T] (f : M →+ V →+ T), (∀ (r : R) y v, f (r • y) v = f y (ρ r v)) → ∃ g : P →+ T, ∀ y v, g (b y v) = f y v

variable {ρ : R →+* Module.End A V} {b : M →+ V →ₗ[A] P} {b' : M' →+ V →ₗ[A] P'}

theorem IsBalancedTensorProduct.deg (t : IsBalancedTensorProduct ρ b) {n y} (m : y ∈ DifferentialGrading.X n) (v) : b y v ∈ DifferentialGrading.X n := by simpa using (t.hom v).deg m

theorem IsBalancedTensorProduct.comm (t : IsBalancedTensorProduct ρ b) (y v) : d (b y v) = b (d y) v := (t.hom v).comm y

theorem IsBalancedTensorProduct.ind' (t : IsBalancedTensorProduct ρ b) (h : IsDifferentialGraded R M) {Q : P → Prop} (of : ∀ n, ∀ y ∈ DifferentialGrading.X n, ∀ v, Q (b y v)) (add : ∀ x y, Q x → Q y → Q (x + y)) : ∀ x, Q x :=
  t.ind (h.induct (p := fun y => ∀ v, Q (b y v)) of fun x y a c v => by simpa using add _ _ (a v) (c v)) add

theorem IsBalancedTensorProduct.isTens (t : IsBalancedTensorProduct ρ b) (h : IsDifferentialGraded R M) (k : IsDifferentialGraded A P) : IsTens ρ h.cx (.of k) fun n => b.comp (h.val n).toAddMonoidHom := by
  have ind {Q : P → Prop} (of : ∀ n y v, Q (b (h.val n y) v)) := t.ind' h (Q := Q) fun n y m => of (-n) ⟨y, show y ∈ DifferentialGrading.X (- -n) by simpa⟩
  refine ⟨fun n r y => t.bal r (h.val n y), fun n y => t.deg (h.val_mem y), fun n y v => (t.comm _ v).trans (congrArg (b · v) (h.val_d rfl y).symm),
    ind, fun T _ _ f bal => ?_⟩
  let _ := Module.compHom V ρ
  let _ := coMod R V T
  let f' (n) : h.cx.X n →ₗ[R] V →+ T := ⟨⟨fun y => (f n y).toAddMonoidHom, fun _ _ => by ext; simp⟩, fun r y => AddMonoidHom.ext (bal n r y)⟩
  let π (n) : M →ₗ[R] h.cx.X n := (h.part (-n)).codRestrict (h.term n) (h.part_mem _)
  obtain ⟨F, hF⟩ := h.exists_glue fun n => f' (-n) ∘ₗ π (-n)
  obtain ⟨g, hg⟩ := t.lift T F.toAddMonoidHom fun r y => DFunLike.congr_fun (F.map_smul r y)
  have e (n y v) : g (b (h.val n y) v) = f n y v := by
    have := hF _ _ (h.val_mem y)
    rw [neg_neg, LinearMap.comp_apply, show π n (h.val n y) = y from h.val_injective (h.part_self (h.val_mem y))] at this
    exact (hg _ _).trans (DFunLike.congr_fun this v)
  have s (a : A) : ∀ x, g (a • x) = a • g x := ind (fun n y v => by rw [← map_smul, e, e, map_smul]) (by simp +contextual)
  exact ⟨⟨g, s⟩, e⟩

theorem IsBalancedTensorProduct.map (t : IsBalancedTensorProduct ρ b) (t' : IsBalancedTensorProduct ρ b') (h : IsDifferentialGraded R M) (k : IsDifferentialGraded A P) {f : M →ₗ[R] M'} {e} (hf : Deg e f) :
    ∃ g : P →ₗ[A] P', Deg e g ∧ ∀ y v, g (b y v) = b' (f y) v := by
  obtain ⟨g, hg : ∀ y v, g (b y v) = b' (f y) v⟩ := t.lift P' (.mk' (fun y => (b' (f y)).toAddMonoidHom) fun _ _ => by ext; simp) (by simp [t'.bal])
  have s (a : A) : ∀ x, g (a • x) = a • g x := t.ind (fun y v => by rw [← map_smul, hg, hg, map_smul]) (by simp +contextual)
  have dg (n) : ∀ x, g (k.part n x) ∈ DifferentialGrading.X (n + e) := t.ind' h (fun i y m v => by
    rw [k.part_apply n (t.deg m v)]
    split_ifs with c
    · rw [hg, ← c]; exact t'.deg (hf m) v
    · simp) fun x y a c => by simpa using add_mem a c
  exact ⟨⟨g, s⟩, fun n x m => k.part_self m ▸ dg n x, hg⟩

theorem IsBalancedTensorProduct.isog (t : IsBalancedTensorProduct ρ b) (t' : IsBalancedTensorProduct ρ b') (h : IsDifferentialGraded R M) (k : IsDifferentialGraded A P) (h' : IsDifferentialGraded R M') (k' : IsDifferentialGraded A P') {f : M → M'} {F : P →ₗ[A] P'}
    (hF : ∀ y v, F (b y v) = b' (f y) v) {r : R} {a : A} (e : ∀ v, ρ r v = a • v) (i : Pat.Isog r f) : Pat.Isog a F := by
  obtain ⟨g, hg, ⟨s, ds, hs⟩, s', ds', hs'⟩ := i
  obtain ⟨G, dG, hG⟩ := t'.map t h' k' hg.deg
  obtain ⟨S, dS, hS⟩ := t.map t h k ds
  obtain ⟨S', dS', hS'⟩ := t'.map t' h' k' ds'
  refine ⟨G, ⟨dG, t'.ind (by simp [hG, t.comm, t'.comm, hg.comm]) (by simp +contextual)⟩, ⟨S, dS, t.ind (fun y v => ?_) fun x y c c' => ?_⟩,
    S', dS', t'.ind (fun y v => ?_) fun x y c c' => ?_⟩
  · simpa [hF, hG, hS, t.comm, t.bal, e] using congrArg (b · v) (hs y)
  · simp only [comp_apply, map_add, smul_add] at c c' ⊢; rw [add_sub_add_comm, c, c']; abel
  · simpa [hF, hG, hS', t'.comm, t'.bal, e] using congrArg (b' · v) (hs' y)
  · simp only [comp_apply, map_add, smul_add] at c c' ⊢; rw [add_sub_add_comm, c, c']; abel

theorem isog_of_exact (_ : Module.Projective R M') (hL : IsDifferentialGraded R L) (h : IsDifferentialGraded R M) (h' : IsDifferentialGraded R M') {i : L →ₗ[R] M} {f : M →ₗ[R] M'}
    (ex : IsHom 0 i ∧ IsHom 0 f ∧ Injective i ∧ Exact i f ∧ Surjective f) {r : R} (H : Htpy R 0 (fun x : L => r • x) 0) : Pat.Isog r f := by
  obtain ⟨hi, hf, inj, ex, sj⟩ := ex
  obtain ⟨s, ds, hs⟩ := H
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f .id sj
  have tf := (ex.split_tfae inj sj).out 1 2
  obtain ⟨π₀, h₀⟩ := tf.1 ⟨σ, hσ⟩
  obtain ⟨π, hπ⟩ := h.exists_glue fun n => hL.part n ∘ₗ π₀
  have πi : ∀ x, π (i x) = x := hL.induct (fun n x m => by
    rw [hπ _ _ (hi.deg m), add_zero, LinearMap.comp_apply, ← π₀.comp_apply, h₀]; exact hL.part_self m) (by simp +contextual)
  obtain ⟨S, dS, fS, hS⟩ : ∃ S : M →ₗ[R] M, Deg 1 S ∧ (∀ x, f (S x) = 0) ∧ ∀ x, r • i x = d (S (i x)) + S (d (i x)) :=
    ⟨i ∘ₗ s ∘ₗ π, fun n x m => by simpa [hπ n x m] using hi.deg (ds (hL.part_mem n (π₀ x))), fun _ => ex.apply_apply_eq_zero _,
      fun x => by simpa [hi.comm, πi] using congrArg i (hs x)⟩
  obtain ⟨g, hg⟩ : ∃ g : M' →ₗ[R] M, ∀ x, g (f x) = r • x - (d (S x) + S (d x)) := by
    let u : M →ₗ[R] M := r • .id - (h.dLin ∘ₗ S + S ∘ₗ h.dLin)
    refine ⟨u ∘ₗ σ, fun x => show u (σ (f x)) = u x from ?_⟩
    obtain ⟨y, e⟩ := (ex (σ (f x) - x)).1 (by rw [map_sub, ← f.comp_apply σ, hσ]; exact sub_self _)
    rw [← sub_eq_zero, ← map_sub, ← e]; exact sub_eq_zero.2 (hS y)
  refine ⟨g, ⟨fun n y m => ?_, sj.forall.2 fun x => by simp [hf.comm, hg, h.dd, h.d_smul]⟩, .symm ⟨S, dS, by simp [hg]⟩,
    .of_eq (sj.forall.2 fun x => by simp [hg, ← hf.comm, fS])⟩
  obtain ⟨x, rfl⟩ := sj y
  have : ∀ x, h'.part n (f x) = f (h.part n x) := h.induct (fun j x m => by
    rw [h.part_apply n m, h'.part_apply n (hf.deg m), add_zero, apply_ite f, map_zero]) (by simp +contextual)
  rw [← h'.part_self m, this, hg, add_zero]
  have m := h.part_mem n x
  exact sub_mem (h.smul_mem r m) (add_mem (by simpa using h.d_mem (dS m)) (by simpa using dS (h.d_mem m)))

end dg

theorem exists_ring (ρ : R →+* Module.End A V) : ∃ (C : Type) (_ : CommRing C) (_ : Module C V) (φ : R →+* C) (ψ : A →+* C),
    (∀ r (v : V), φ r • v = ρ r v) ∧ (∀ a (v : V), ψ a • v = a • v) ∧ ∀ r a, (∀ v, ρ r v = a • v) → φ r = ψ a := by
  let C := Algebra.adjoin A (Set.range ρ)
  have c (x y : C) : x * y = y * x := Subtype.ext <| Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2 <| Set.forall_mem_range.2 fun r =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2 <| Set.forall_mem_range.2 fun s => (Commute.all r s).map ρ).symm
  exact ⟨C, { (inferInstance : Ring C) with mul_comm := c }, Module.compHom V C.val.toRingHom,
    ρ.codRestrict C fun r => Algebra.subset_adjoin ⟨r, rfl⟩, algebraMap A C, fun _ _ => rfl, fun _ _ => rfl, fun r a h => Subtype.ext (LinearMap.ext h)⟩

section stage
open ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K W : Type} [Field K] [NumberField K] [Algebra ℤ_[p] R] [CommRing W] [Algebra ℤ_[p] W] {X : Side p K}
  {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {B B' : Set (Pos K)} {ρ : R →+* Module.End A V} {τ : Representation A (Torus K N) V}

theorem isKernel_map (nil : IsNilpotent (p : R)) {c : Ker N N K W} (h : X.IsKernel c) (w : W →+* R) : X.IsKernel fun s U => w (c s U) := by
  have al (x : ℤ_[p]) : w (algebraMap _ _ x) = algebraMap _ _ x := by
    obtain ⟨n, z⟩ := nil
    obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (x.appr_spec n)
    rw [eq_add_of_sub_eq e]; simp [z]
  have o (a b : GA K N) : w (X.orientationGenerator W a b) = X.orientationGenerator R a b := al _
  suffices m : Kron.RestrictionOfScalars.Mor w (X.site N N R) (X.site N N W) id (.refl _) by simpa using! m.cocycle h
  refine ⟨fun _ => id, fun _ => id, fun _ _ => by rw [List.map_id]; exact id, ?_⟩
  rintro _ ⟨γ, rfl⟩
  exact ⟨_, ⟨γ, rfl⟩, fun _ => rfl, fun _ => rfl, by simp only [o]⟩

theorem alive_set_eq (ag : ArtinAllFields.Pat.Agree N B B') (s : List (SubspaceFlagVertex K N)) : X.alive B s = X.alive B' s := by
  have : X.Allows (N := N) B = X.Allows B' := funext₂ fun F g => by simp only [Side.Allows, ag _ (EndAndLeviPositions.pos_subset X F g)]
  simp only [Side.alive, this]

variable (e : ∀ t v, τ (part S ∘ t) (ρ (X.wt S δ t) v) = v)
include e

theorem mem_ind (f) : f ∈ ind X S τ ↔ ∀ b t, X.IsTri b t → ∀ a, f (a * part S b) = ρ (X.wt S δ t) (f a) :=
  forall₄_congr fun _ t _ a => (τ.apply_bijective _).1.eq_iff' (e t (f a))

theorem mem_coef (f) : letI := Module.compHom V ρ; f ∈ X.ps V S δ ↔ f ∈ coef S (cong p K N) (ind X S τ) :=
  and_congr_left' (forall_congr' fun x => (mem_ind e fun a => f (x * part S a)).symm)

theorem smul_mem {f} (m : f ∈ X.ps R S δ) (v) : (fun a => ρ (f a) v) ∈ coef S (cong p K N) (ind X S τ) :=
  let _ := Module.compHom V ρ; (mem_coef e _).1 (BorelIwasawa.smul_mem_ps X m v)

theorem exists_isBalancedTensorProduct_supportedChains (h : IsChar p S δ) (ag : ArtinAllFields.Pat.Agree N B B') :
    ∃ b : (X.ord S δ B R).Ch →+ V →ₗ[A] (X.sys (coef S (cong p K N) (ind X S τ)) B').Ch,
      (∀ s, ∀ f ∈ X.ps R S δ, ∀ v, b (Sys.of _ s f) v = Sys.of _ s fun a => ρ (f a) v) ∧ IsBalancedTensorProduct ρ b := by
  let _ := Module.compHom V ρ
  obtain ⟨E, hE⟩ : ∃ E : TensorProduct R V (X.ord S δ B R).Ch ≃+ (X.sys (coef S (cong p K N) (ind X S τ)) B').Ch,
      ∀ s, ∀ f ∈ X.ps R S δ, ∀ v, E (v ⊗ₜ Sys.of _ s f) = Sys.of _ s fun a => ρ (f a) v := by
    obtain ⟨E, hE⟩ := BorelIwasawa.tensor_sys V X h (δ' := δ) (fun _ _ => rfl) B
    obtain ⟨F, hF⟩ := exists_addEquiv (Φ := X.ord S δ B V) (Ψ := X.sys (coef S (cong p K N) (ind X S τ)) B') X.valid_sys X.valid_sys rfl rfl
      (fun _ => mem_coef e) fun s f => by rw [Side.sys_null, Side.sys_null, alive_set_eq ag]; rfl
    exact ⟨E.toAddEquiv.trans F, fun s f m v => (congrArg F (hE v s f m)).trans (hF s _ (BorelIwasawa.smul_mem_ps X m v))⟩
  have lin (y) (a : A) (v : V) : E ((a • v) ⊗ₜ y) = a • E (v ⊗ₜ y) := by
    induction y using Sys.Ch.ind with
    | add _ _ a b => simp only [TensorProduct.tmul_add, map_add, a, b, smul_add]
    | of s f m => simp only [hE s f m, map_smul]; exact ((X.sys _ B').isCo_of.2 s).smul a _ (smul_mem e m v)
  refine ⟨.mk' (fun y => ⟨⟨fun v => E (v ⊗ₜ y), by simp [TensorProduct.add_tmul]⟩, lin y⟩) fun _ _ => by ext; simp [TensorProduct.tmul_add], hE,
    fun r y v => congrArg E (TensorProduct.smul_tmul r v y).symm, fun v => ?_, fun of add => E.surjective.forall.2 fun x => ?_, fun T _ f bal => ?_⟩
  · exact isHom_of X.valid_sys X.valid_sys (E.toAddMonoidHom.comp (TensorProduct.mk R V _ v).toAddMonoidHom) (θ := fun f a => ρ (f a) v)
      (fun _ _ m => smul_mem e m v) fun s f m => hE s f m v
  · induction x with
    | zero => simpa using of 0 0
    | tmul v y => exact of y v
    | add x y a b => rw [map_add]; exact add _ _ a b
  · exact ⟨(TensorProduct.liftAddHom f.flip fun r v y => (bal r y v).symm).comp E.symm.toAddMonoidHom, fun y v => by simp; rfl⟩

theorem zeta_bilinear_tensor_comm [NeZero N] [Algebra ℤ_[p] A] (ag : ArtinAllFields.Pat.Agree N B .univ) (k : X.IsOrd S (X.ord S δ B R))
    {b : (X.ord S δ B R).Ch →+ V →ₗ[A] (X.sys (coef S (cong p K N) (ind X S τ)) .univ).Ch}
    (hb : ∀ s, ∀ f ∈ X.ps R S δ, ∀ v, b (Sys.of _ s f) v = Sys.of _ s fun a => ρ (f a) v) {c : Ker N N K R} {c' : Ker N N K A} {la la'}
    (z : X.IsStdZ S c la) (z' : X.IsStdZ S c' la') (hc : ∀ s U v, ρ (c s U) v = c' s U • v) (hl : ∀ x v, ρ (la x) v = la' x • v) (y v) :
    X.zeta S c' la' _ (b y v) = b (X.zeta S c la _ y) v := by
  obtain ⟨C, _, _, φ, ψ, hφ, hψ, eq⟩ := exists_ring ρ
  let _ := (φ.comp (algebraMap ℤ_[p] R)).toAlgebra
  let π : Submodule C (GA K N → V) := ⟨(ind X S τ).toAddSubmonoid, fun c f m => (mem_ind e _).2 fun b t h a => by
    simp only [Pi.smul_apply, (mem_ind e f).1 m b t h, ← hφ, smul_comm c]⟩
  let w : R →ₛₗ[φ] V := ⟨⟨(ρ · v), by simp⟩, by simp [hφ]⟩
  let w' : V →ₛₗ[ψ] V := ⟨.id V, by simp [hψ]⟩
  have m : IsChange w (X.ord S δ B R) (X.sys (coef S (cong p K N) π) .univ) :=
    ⟨rfl, fun _ _ => rfl, fun _ _ m => smul_mem e m v, fun s f h a n => (congrArg w (h a ((alive_set_eq ag s).ge n))).trans w.map_zero⟩
  have m' : IsChange w' (X.sys (coef S (cong p K N) (ind X S τ)) .univ) (X.sys (coef S (cong p K N) π) .univ) :=
    ⟨rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ => id⟩
  have su : X.IsSupp S .univ := fun _ _ _ _ => trivial
  have e1 := z.change k (.sys _ _ su) m m y
  have e2 := z'.change (.sys _ _ su) (.sys _ _ su) m' m' (b y v)
  obtain ⟨F, hF⟩ := exists_addHom (Φ := X.sys (coef S (cong p K N) π) .univ) (Ψ := X.sys (coef S (cong p K N) (ind X S τ)) .univ) X.valid_sys rfl rfl
    (fun _ _ => id) fun _ _ => id
  have inv : LeftInverse F (ArtinAllFields.Cx.change w' _ _) := fun x => by
    induction x using Sys.Ch.ind with
    | add _ _ a b => simp only [map_add, a, b]
    | of s f h => rw [m'.of h]; exact hF s f h
  have cb (y) : ArtinAllFields.Cx.change w' _ (X.sys (coef S (cong p K N) π) .univ) (b y v) = ArtinAllFields.Cx.change w _ _ y := by
    induction y using Sys.Ch.ind with
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
    | of s f h => rw [hb s f h, m.of h]; exact m'.of (smul_mem e h v)
  rw [show φ ∘ stdTest = ψ ∘ (stdTest : Mat K N N → A) from funext fun _ => by simp [stdTest],
    show (φ ∘ c ·) = (ψ ∘ c' ·) from funext₂ fun s U => eq _ _ (hc s U), show φ ∘ la = ψ ∘ la' from funext fun x => eq _ _ (hl x), ← cb, ← cb] at e1
  exact inv.injective (e2.symm.trans e1)

theorem isog_sys_map_induced_coef (h : IsChar p S δ) {r : R} {a : A} (ha : ∀ v, ρ r v = a • v) (H : Htpy R 0 (fun x : (X.rel (X.ps R S δ) ∅ .univ).Ch => r • x) 0) :
    Pat.Isog a ((X.sys (coef S (cong p K N) (ind X S τ)) .univ).map (X.sys (coef S (cong p K N) (ind X S τ)) ∅) id id) := by
  obtain ⟨b, hb, t⟩ := exists_isBalancedTensorProduct_supportedChains e h (B := .univ) (B' := .univ) fun _ _ => .rfl
  obtain ⟨b', hb', t'⟩ := exists_isBalancedTensorProduct_supportedChains e h (B := ∅) (B' := ∅) fun _ _ => .rfl
  have s0 : X.IsSupp S ∅ := fun _ => False.elim
  have res {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {𝒮 : Submodule R (GA K N → V)} (s) {f} (m : f ∈ 𝒮) :
      (X.sys 𝒮 .univ).map (X.sys 𝒮 ∅) id id (Sys.of _ s f) = Sys.of _ s f := by
    obtain ⟨c1, c2, c3, c4⟩ := (X.sys 𝒮 ∅).isCo_of
    have : (X.sys 𝒮 .univ).IsCo (X.sys 𝒮 ∅).of := ⟨c1, c2, fun s f m z => c3 s f m fun a _ => z a fun _ _ => .inr (.inr trivial), c4⟩
    simpa [Sys.map] using this.desc_of (s := s) m
  refine t.isog t' X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (fun y v => ?_) ha <|
    isog_of_exact (X.valid_sys.projective fun s _ => have := (X.free_stalk h s0 s0 s).1; inferInstance) X.valid_rel.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
      X.valid_sys.isDifferentialGraded₂ (X.exact_rel (Set.empty_subset _)) H
  induction y using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
  | of s f m => rw [hb s f m, res s (smul_mem e m v), res s (𝒮 := X.ps R S δ) m, hb' s f m]

end stage

open ArtinAllFields.Cx in
theorem isog_stage (p N s D : ℕ) [Fact p.Prime] : ∃ e : ℕ, ∀ {K G A Q ι : Type} [Field K] [NumberField K] [CommGroup G] [CommRing A] [CharP A p]
    [CommGroup Q] [Fintype ι] (X : Side p K) {S}, IsLev p S → S.ncard ≤ s → deg K ≤ D → ∀ (T : Torus K N →* G) (t : ι → Torus K N),
    (∀ i, IsLocallyConstant fun x => T (Pi.mulSingle i (part S x))) →
    (∀ I : Pos K, IsFamily N I → ∃ (j : ι) (u : Kˣ), IsSUnit S (princ u) ∧ ∀ i, part {v ∈ S | i.1 ∈ I v} (princ u) = t j i) →
    ∀ (χ : G →* A) (q : Torus K N →* Q) (l : ℕ), T.ker ≤ q.ker → (∀ x : Q, x ^ p ^ l = 1) →
    ∀ τ : Representation A (Torus K N) (Q → A), (∀ t f x, τ t f x = χ (T t) * f (q t * x)) → Pat.Isog (((∏ j, (χ (T (t j)) - 1)) ^ e) ^ p ^ l)
      ((X.sys (coef S (cong p K N) (ind X S τ)) .univ).map (X.sys (coef S (cong p K N) (ind X S τ)) ∅) id id) := by
  refine (strata N s D).imp fun e H K G A Q ι _ _ _ _ _ _ _ X S lev hs hD T t lc fam χ q l ker pw τ hτ => ?_
  obtain ⟨R, _, _, _, ρ, o, ho⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : CharP R p) (ρ : R →ₐ[A] Module.End A (Q → A)) (o : Q →* R),
      ∀ x, ρ (o x) = shift A x :=
    ⟨MonoidAlgebra A Q, _, _, charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective A _) p, MonoidAlgebra.lift A _ _ (shift A),
      MonoidAlgebra.of A Q, by simp⟩
  let _ : Algebra ℤ_[p] R := ((ZMod.castHom (dvd_refl p) R).comp PadicInt.toZMod).toAlgebra
  obtain ⟨θ, hθ⟩ : ∃ θ : Torus K N →* Rˣ, ∀ t, θ t = algebraMap A R (χ (T t)) * o (q t) :=
    ⟨((algebraMap A R).toMonoidHom.comp (χ.comp T) * o.comp q).toHomUnits, fun _ => rfl⟩
  let δ (i : Fin N) : (Af K)ˣ →* Rˣ := θ.comp (MonoidHom.mulSingle (fun _ => (Af K)ˣ) i)
  have pr (t : Torus K N) : ∏ i, δ i (t i) = θ t := (map_prod θ _ _).symm.trans (congrArg θ (Finset.univ_prod_mulSingle t))
  have fac {t t'} (h : T t = T t') : θ t = θ t' := Units.ext (by rw [hθ, hθ, h, q.eq_iff.2 (ker (T.eq_iff.1 h))])
  have ch : IsChar p S δ := ⟨lev, by simp, fun i => (IsLocallyConstant.iff_eventually_eq _).2 fun x => ((lc i).eventually_eq x).mono fun _ => fac⟩
  clear_value δ
  have ep (V : Set (Pl K)) (x) : eps p V R x = 1 := by
    obtain ⟨ζ, h⟩ := X.mu
    simpa [sub_eq_zero] using X.dvd_eps (R := R) V (m := 1)
      (fun v _ => ⟨algebraMap K _ ζ, by simpa using h.map_of_injective (algebraMap K (v.adicCompletion K)).injective⟩) x
  have rτ (t) : τ t = ρ (θ t) := LinearMap.ext fun f => funext fun x => by rw [hτ, hθ, map_mul, ho, ρ.commutes]; rfl
  refine isog_sys_map_induced_coef (ρ := ρ.toRingHom) (fun t v => ?_) ch (fun v => ?_) <|
    H p K R R X S δ ch hs hD ∅ .univ (fun _ => False.elim) (fun _ _ _ _ => trivial) (∏ j, ((θ (t j) : R) - 1) ^ p ^ l) fun I _ hI => ?_
  · have : X.wt S δ t = (θ (part S ∘ t))⁻¹ := by simp [BorelIwasawa.wt_apply, ep, ← pr]
    rw [this, rτ]
    change (ρ _ * ρ _) v = v
    rw [← map_mul, Units.mul_inv, map_one]; rfl
  · have (t : Torus K N) : ((θ t : R) - 1) ^ p ^ l = algebraMap A R ((χ (T t) - 1) ^ p ^ l) := by
      rw [sub_pow_char_pow, sub_pow_char_pow, hθ, mul_pow, ← map_pow o, pw]; simp
    simp only [this]
    rw [← map_prod, ← map_pow, Finset.prod_pow, pow_right_comm]
    exact LinearMap.congr_fun (ρ.commutes _) v
  · obtain ⟨j, u, hu, h⟩ := fam I hI
    refine Ideal.prod_mem _ (Finset.mem_univ j) (Ideal.pow_mem_of_mem _ (Ideal.subset_span ?_) _ (pow_pos (Fact.out : p.Prime).pos l))
    exact ⟨u, hu, by simp only [h, ← pr, Units.coe_prod]⟩

end ArtinAllFields.SphereSpectrum.Lim.InducedChains
