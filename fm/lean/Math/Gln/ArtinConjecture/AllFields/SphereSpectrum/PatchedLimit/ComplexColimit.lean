import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FiniteToriDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LadderDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.MayerVietoris
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim.ComplexColimit
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch TensorProduct
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram cycles)

theorem exists_part {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] [DifferentialGrading X] (h : IsDifferentialGraded R X) (n : ℤ) :
    ∃ f : X →+ X, ∀ i, ∀ x ∈ DifferentialGrading.X i, f x = if i = n then x else 0 := by
  let _ := h.internal.chooseDecomposition
  refine ⟨.mk' (fun x => DirectSum.decompose (DifferentialGrading.X (M := X)) x n) (by simp), fun i x m => ?_⟩
  split_ifs with e
  exacts [DirectSum.decompose_of_mem_same _ (e ▸ m), DirectSum.decompose_of_mem_ne _ m e]

theorem mem_of_parts {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] [DifferentialGrading X] (h : IsDifferentialGraded R X) (S : AddSubgroup X) (k : ∀ n, DifferentialGrading.X n ≤ S) (x) : x ∈ S :=
  let _ := h.internal.chooseDecomposition
  DirectSum.Decomposition.inductionOn (DifferentialGrading.X (M := X)) S.zero_mem (fun m => k _ m.2) (fun _ _ => S.add_mem) x

structure Col {V : ℕ → Type} [∀ l, AddCommGroup (V l)] (f : ∀ l l', l ≤ l' → V l →+ V l') {X : Type} [AddCommGroup X] (ι : ∀ l, V l →+ X) : Prop where
  nat : ∀ {l l'} h x, ι l' (f l l' h x) = ι l x
  surj : ∀ y, ∃ l x, ι l x = y
  ker : ∀ l x, ι l x = 0 → ∃ l' h, f l l' h x = 0
  desc : ∀ {T : Type} [AddCommGroup T] (g : ∀ l, V l →+ T), (∀ l l' h x, g l' (f l l' h x) = g l x) → ∃ k : X →+ T, ∀ l x, k (ι l x) = g l x

section
variable {m : ℕ} {J : Type} [SmallCategory J] (E : Cx m (J × ℕ))

def up (c : J) (l l' : ℕ) (h : l ≤ l') : E.M (c, l) →+ E.M (c, l') := E.map (i := (c, l)) (j := (c, l')) (𝟙 c, homOfLE h)

theorem map_eq {a b c : J × ℕ} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (e : f.1 ≫ g.1 = k.1) (x) : E.map g (E.map f x) = E.map k x := by
  rw [← E.map_comp, show f ≫ g = k from Prod.ext e (Subsingleton.elim _ _)]

theorem exists_col (c : J) : ∃ (X : DGModule (ZMod m)) (ι : ∀ l, E.M (c, l) →+ X), Col (up E c) ι ∧ (∀ l x, d (ι l x) = ι l (d x)) ∧
    ∀ n y, y ∈ DifferentialGrading.X n ↔ ∃ l, ∃ x ∈ DifferentialGrading.X n, ι l x = y := by
  obtain ⟨X, _, ι, C⟩ : ∃ (X : Type) (_ : AddCommGroup X) (ι : ∀ l, E.M (c, l) →+ X), Col (up E c) ι := by
    have : DirectedSystem (fun l => E.M (c, l)) (up E c · · ·) := ⟨fun l x => E.map_id (c, l) x, fun _ _ _ _ _ => map_eq E _ _ _ (Category.id_comp _)⟩
    exact ⟨_, inferInstance, AddCommGroup.DirectLimit.of _ (up E c), AddCommGroup.DirectLimit.of_f (f := up E c), fun y => y.induction_on fun l x => ⟨l, x, rfl⟩,
      AddCommGroup.DirectLimit.of.zero_exact, fun g h => ⟨AddCommGroup.DirectLimit.lift _ _ _ g h, fun _ _ => AddCommGroup.DirectLimit.lift_of ..⟩⟩
  have dg {l l' n x} (h : l ≤ l') (k : x ∈ DifferentialGrading.X n) : up E c l l' h x ∈ DifferentialGrading.X n := add_zero n ▸ (E.isHom _).deg k
  obtain ⟨D, hD⟩ := C.desc (fun l => (ι l).comp d) fun l l' h x => (congrArg (ι l') ((E.isHom _).comm x)).trans (C.nat h _)
  let _ : DifferentialGrading X := ⟨D, fun n => ⨆ l, (DifferentialGrading.X n).map (ι l)⟩
  have hd (l x) : d (ι l x) = ι l (d x) := hD l x
  have mem (n) (y : X) : y ∈ DifferentialGrading.X n ↔ ∃ l, ∃ x ∈ DifferentialGrading.X n, ι l x = y := AddSubgroup.mem_iSup_of_directed (Monotone.directed_le fun l l' h => by
    rintro _ ⟨x, k, rfl⟩; exact ⟨_, dg h k, C.nat h x⟩)
  have _ : Module (ZMod m) X := AddCommGroup.zmodModule fun y => by
    obtain ⟨l, x, rfl⟩ := C.surj y
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero]
  refine ⟨.of (M := X) ⟨ZMod.map_smul d, fun r _ _ h => ZMod.smul_mem h r, fun y => ?_, fun {n y} h => ?_, internal_of_part (fun n => ?_) fun S h y => ?_,
    fun n h => eq_bot_iff.2 fun y k => ?_⟩, ι, C, hd, mem⟩
  · obtain ⟨l, x, rfl⟩ := C.surj y
    rw [hd, hd, (E.isDG _).dd, map_zero]
  · obtain ⟨l, x, k, rfl⟩ := (mem n y).1 h
    exact (mem _ _).2 ⟨l, _, (E.isDG _).d_mem k, (hd l x).symm⟩
  · choose f hf using fun l => exists_part (E.isDG (c, l)) n
    obtain ⟨g, hg⟩ := C.desc (fun l => (ι l).comp (f l)) fun l l' h =>
      mem_of_parts (E.isDG _) ((((ι l').comp (f l')).comp (up E c l l' h)).eqLocus ((ι l).comp (f l))) fun i x k => by
        show ι l' (f l' (up E c l l' h x)) = ι l (f l x)
        rw [hf _ _ _ k, hf _ _ _ (dg h k)]; split <;> simp [C.nat]
    refine ⟨g, fun i y h => ?_⟩
    obtain ⟨l, x, k, rfl⟩ := (mem i y).1 h
    rw [hg, AddMonoidHom.comp_apply, hf _ _ _ k, apply_ite (ι l), map_zero]
  · obtain ⟨l, x, rfl⟩ := C.surj y
    exact mem_of_parts (E.isDG _) (S.comap (ι l)) (fun n x k => h n ((mem _ _).2 ⟨l, x, k, rfl⟩)) x
  · obtain ⟨l, x, hx, rfl⟩ := (mem n y).1 k
    exact (congrArg (ι l) (((E.isDG _).neg n h).le hx)).trans (map_zero _)

theorem exists_colim : ∃ (E' : Cx m J) (C : Pat.IsColim E E'), ∀ c, Col (up E c) (C.ι c) ∧ ∀ n y, y ∈ DifferentialGrading.X n ↔ ∃ l, ∃ x ∈ DifferentialGrading.X n, C.ι c l x = y := by
  choose X ι C hd mem using exists_col E
  have ex (c c') (φ : c ⟶ c') : ∃ k : X c →+ X c', ∀ l x, k (ι c l x) = ι c' l (E.map (i := (c, l)) (j := (c', l)) (φ, 𝟙 l) x) :=
    (C c).desc (fun l => (ι c' l).comp (E.map (i := (c, l)) (j := (c', l)) (φ, 𝟙 l))) fun l l' h x => .trans (congrArg (ι c' l')
      ((map_eq E _ _ (φ, homOfLE h) (Category.id_comp φ) x).trans (map_eq E _ _ _ (Category.comp_id φ) x).symm)) ((C c').nat h _)
  choose k hk using ex
  refine ⟨{ M c := X c, isDG c := (X c).isDG, map := k _ _, isHom φ := ⟨fun n y h => ?_, fun y => ?_⟩, map_id c y := ?_, map_comp φ ψ y := ?_ },
    ⟨ι, fun c l => ⟨fun n x h => (mem c _ _).2 ⟨l, x, by rwa [add_zero], rfl⟩, hd c l⟩, fun φ h x => ?_, fun c => (C c).surj, fun c => (C c).ker⟩,
    fun c => ⟨C c, mem c⟩⟩
  · obtain ⟨l, x, hx, rfl⟩ := (mem _ n y).1 h
    exact (mem _ _ _).2 ⟨l, _, (E.isHom _).deg hx, (hk ..).symm⟩
  · obtain ⟨l, x, rfl⟩ := (C _).surj y
    rw [hk, hd, hd, hk, (E.isHom _).comm]
  · obtain ⟨l, x, rfl⟩ := (C _).surj y
    rw [hk]; exact congrArg _ (E.map_id _ x)
  · obtain ⟨l, x, rfl⟩ := (C _).surj y
    rw [hk, hk, hk, ← E.map_comp]; rfl
  · refine .trans ?_ (((C _).nat h _).trans (hk _ _ φ _ x).symm)
    exact congrArg _ (map_eq E _ _ _ (Category.comp_id φ) x).symm
end

variable {R R' S A : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing A]

structure Cmp {X : Type} [AddCommGroup X] [DifferentialGrading X] (T : ChainComplex (ModuleCat.{0} S) ℕ) (a : ℕ) (π : ∀ i, X →+ T.X i) : Prop where
  comm : ∀ i x, T.d (i + 1) i (π _ x) = π i (d x)
  surj : ∀ i z, ∃ x ∈ DifferentialGrading.X (i + a : ℕ), π i x = z
  inj : ∀ i, ∀ x ∈ DifferentialGrading.X (i + a : ℕ), π i x = 0 → x = 0
  low : ∀ n : ℤ, n < a → ∀ x ∈ DifferentialGrading.X (M := X) n, x = 0

open GammaSpaceModel.Cell in
theorem Cmp.equiv {X H : Type} [AddCommGroup X] [DifferentialGrading X] [Module A X] [AddCommGroup H] {T : ChainComplex (ModuleCat.{0} S) ℕ} {a i : ℕ} {π : ∀ i, X →+ T.X i}
    (h : Cmp T a π) (dg : IsDifferentialGraded A X) (e : cycles X (i + a : ℕ) →+ H) (su : Function.Surjective e) (ker : ∀ x, e x = 0 ↔ ∃ y, d y = x.1) :
    ∃ k : H ≃+ T.homology i, ∀ x, Cls T (π i x.1) (k (e x)) := by
  choose c hc using fun x : cycles X (i + a : ℕ) => exists_cls (z := π i x) (by rintro j rfl; rw [h.comm, show d x.1 = 0 from x.2.2, map_zero])
  let f : _ →+ T.homology i := .ofMapSub c fun x y => (hc _).unique (by simpa using (hc x).sub (hc y))
  have dm {j} {x : X} (m : x ∈ DifferentialGrading.X (j + 1 + a : ℕ)) : d x ∈ DifferentialGrading.X (j + a : ℕ) := by convert dg.d_mem m using 2; omega
  have fs : Function.Surjective f := fun y => by
    obtain ⟨z, k⟩ := exists_cycle y
    obtain ⟨x, m, rfl⟩ := h.surj i z
    refine ⟨⟨x, m, show d x = 0 from ?_⟩, (hc _).unique k⟩
    cases i
    exacts [h.low _ (by omega) _ (dg.d_mem m), h.inj _ _ (dm m) ((h.comm _ _).symm.trans (k.d _))]
  have fk : e.ker = f.ker := AddSubgroup.ext fun x => (ker x).trans (.trans ⟨fun ⟨y, e⟩ => ⟨π _ y, by rw [h.comm, e]⟩, fun ⟨z, e⟩ => by
    obtain ⟨y, m, rfl⟩ := h.surj _ z
    exact ⟨y, sub_eq_zero.1 (h.inj i _ (sub_mem (dm m) x.2.1) (by rw [map_sub, ← h.comm, e, sub_self]))⟩⟩ (hc x).zero_iff.symm)
  let q := QuotientAddGroup.quotientKerEquivOfSurjective e su
  refine ⟨q.symm.trans (QuotientAddGroup.liftEquiv _ fs fk), fun x => ?_⟩
  rw [AddEquiv.trans_apply, q.symm_apply_eq.2 (show e x = q x from rfl)]; exact hc x

variable {P : OperatorCalculus.Cx R} {n n' : ℤ}

def one (f : R →+* R') (n : ℤ) : P.X n →ₛₗ[f] ((OperatorCalculus.tens f).cx.obj P).X n :=
  letI := f.toAlgebra
  { toFun y := (1 : R') ⊗ₜ[R] y, map_add' := tmul_add _, map_smul' r y := (tmul_smul ..).trans (algebraMap_smul R' r _).symm }

theorem exists_basis {ι : Type} (f : R →+* R') (β : Module.Basis ι R (P.X n)) :
    ∃ γ : Module.Basis ι R' (((OperatorCalculus.tens f).cx.obj P).X n), (∀ s, γ s = one f n (β s)) ∧ ∀ y s, γ.repr (one f n y) s = f (β.repr y s) :=
  letI := f.toAlgebra
  ⟨β.baseChange R', β.baseChange_apply R', fun y s => (β.baseChange_repr_tmul R' 1 y s).trans (mul_one _)⟩

variable [∀ n, Module.Free R (P.X n)] [∀ n, Module.Finite R (P.X n)]

section
variable {V : Type} [AddCommGroup V] [Module A V] {f : R →+* R'} {ρ : R' →+* Module.End A V} {X : DGModule A} {b} (h : IsTens ρ ((OperatorCalculus.tens f).cx.obj P) X b)
include h

theorem span {ι : Type} [Fintype ι] (β : Module.Basis ι R (P.X n)) {x : X} (m : x ∈ DifferentialGrading.X n') (e : n' = -n) : ∃ v : ι → V, ∑ s, b n (one f n (β s)) (v s) = x := by
  obtain ⟨γ, hγ, -⟩ := exists_basis f β
  obtain ⟨g, hg⟩ := exists_part X.isDG (-n)
  rw [← (hg _ _ m).trans (if_pos e)]
  refine h.ind (P := fun x => ∃ v : ι → V, ∑ s, b n (one f n (β s)) (v s) = g x) (fun k y v => ?_)
    (fun x y ⟨v, a⟩ ⟨w, c⟩ => ⟨v + w, by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, a, c]⟩) x
  rw [hg _ _ (h.deg k y v)]; split_ifs with e
  · obtain rfl := neg_injective e
    exact ⟨fun s => ρ (γ.repr y s) v, by simp only [← hγ, ← h.bal, ← LinearMap.sum_apply, ← map_sum, γ.sum_repr]⟩
  · exact ⟨0, by simp⟩

theorem ext {T : Type} [AddCommGroup T] (g k : X →+ T) (e : ∀ n y v, g (b n (one f n y) v) = k (b n (one f n y) v)) : ∀ x, g x = k x :=
  mem_of_parts X.isDG (g.eqLocus k) fun n x m => by
    obtain ⟨v, rfl⟩ := span h (Module.Free.chooseBasis R _) m (neg_neg n).symm
    exact sum_mem fun _ _ => e ..

theorem d_eq (e : n + 1 = n') (y v) : d (b n (one f n y) v) = b n' (one f n' ((P.d n n').hom y)) v := by subst e; exact h.comm ..

theorem desc (g : R →+* S) {M : ModuleCat.{0} S} (r : V →+ M) (bal : ∀ a v, r (ρ (f a) v) = g a • r v) (n) :
    ∃ π : X →+ M ⊗[S] ((OperatorCalculus.tens g).cx.obj P).X n, (∀ y v, π (b n (one f n y) v) = r v ⊗ₜ one g n y) ∧ ∀ k ≠ n, ∀ y v, π (b k y v) = 0 := by
  let β := Module.Free.chooseBasis R (P.X n)
  obtain ⟨γ, -, hγ⟩ := exists_basis f β
  choose c hc using fun s => h.lift V (Pi.single n (ρ.toAddMonoidHom.comp (γ.coord s).toAddMonoidHom)) fun k a y v => by
    obtain rfl | ne := eq_or_ne k n
    · rw [Pi.single_eq_same]
      show ρ (γ.coord s (a • y)) v = ρ (γ.coord s y) (ρ a v)
      rw [map_smul, smul_eq_mul, mul_comm, map_mul]; rfl
    · rw [Pi.single_eq_of_ne ne]; rfl
  refine ⟨.mk' (fun x => ∑ s, r (c s x) ⊗ₜ one g n (β s)) (by simp only [map_add, add_tmul, Finset.sum_add_distrib, implies_true]), fun y v => ?_, fun k ne y v => ?_⟩
  · have e (s) : c s (b n (one f n y) v) = ρ (f (β.repr y s)) v := by rw [hc, Pi.single_eq_same, ← hγ]; rfl
    simp only [AddMonoidHom.mk'_apply, e, bal, smul_tmul, ← LinearMap.map_smulₛₗ, ← tmul_sum, ← map_sum, β.sum_repr]
  · simp only [AddMonoidHom.mk'_apply, hc, Pi.single_eq_of_ne ne, AddMonoidHom.zero_apply, LinearMap.zero_apply, map_zero, zero_tmul, Finset.sum_const_zero]
end

abbrev byLev {G B : Type} [SmallCategory G] [SmallCategory B] : ((ℕ × G) × B) × ℕ ⥤ ((ℕ × ℕ) × G) × B where
  obj x := (((x.2, x.1.1.1), x.1.1.2), x.1.2)
  map f := ((homOfLE ⟨f.2.le, f.1.1.1.le⟩, f.1.1.2), f.1.2)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev cut (K : OperatorCalculus.Cx S) (a : ℕ) : ChainComplex (ModuleCat.{0} S) ℕ := K.restriction (ComplexShape.embeddingUpIntLE (-a))

abbrev tn (M : ModuleCat.{0} S) (K : ChainComplex (ModuleCat.{0} S) ℕ) := (((MonoidalCategory.tensoringLeft _).obj M).mapHomologicalComplex _).obj K

variable {Γ D B : Type} [CommGroup Γ] [TopologicalSpace Γ] [CommGroup D] [CommGroup B] {G : Grid Γ ((ℕ × ℕ) × SingleObj D)}

variable (D) in
abbrev pt (l c : ℕ) : (ℕ × ℕ) × SingleObj D := ((l, c), .star _)
abbrev arr {l l' c c' : ℕ} (h : l ≤ l') (k : c ≤ c') (t : D) : pt D l c ⟶ pt D l' c' := (homOfLE ⟨h, k⟩, t)

theorem exists_cmp {f : R →+* Iwasawa A Γ} {E : LinearComplexDiagram A _} (T : Tens G (.id _) ((OperatorCalculus.tens f).cx.obj P) E) (m : ℕ) [Algebra (ZMod m) A] (β : B →* A) (g : R →+* S)
    {a : ℕ} (top : ∀ n > -(a : ℤ), Subsingleton (P.X n)) {M : ℕ → ModuleCat.{0} S} (r : ∀ c l, (G.Q (pt D l c) → A) →+ M c)
    (bal : ∀ c l x v, r c l (G.act A _ (f x) v) = g x • r c l v) (lev : ∀ c {l l'} (h : l ≤ l') v, r c l' (v ∘ G.map (arr h le_rfl 1)) = r c l v)
    (surj : ∀ c x, ∃ l v, r c l v = x) (ker : ∀ c l, ∃ (l' : ℕ) (h : l ≤ l'), ∀ v, r c l v = 0 → v ∘ G.map (arr h le_rfl 1) = 0) :
    ∃ (E' : _) (_ : Pat.IsColim ((E.cx m β).comap byLev) E') (π : ∀ c (i : ℕ), E'.M ((c, .star _), .star _) →+ M c ⊗[S] ((OperatorCalculus.tens g).cx.obj P).X (-a - i)),
      (∀ c, Cmp (tn (M c) (cut ((OperatorCalculus.tens g).cx.obj P) a)) a (π c)) ∧ ∀ {c c'} (h : c ≤ c') (t : D) (b : B) (μ : M c →ₗ[S] M c'),
      (∀ l v, r c' l (β b • v ∘ G.map (arr le_rfl h t)) = μ (r c l v)) →
      ∀ i x, π c' i (E'.map (i := ((c, .star _), .star _)) (j := ((c', .star _), .star _)) ((homOfLE h, t), b) x) = μ.rTensor _ (π c i x) := by
  obtain ⟨E', C, hC⟩ := exists_colim ((E.cx m β).comap byLev)
  choose q q1 q0 using fun c l => desc (T.is (pt D l c)) g (r c l) (bal c l)
  obtain ⟨ι, hι⟩ : ∃ ι : ∀ c l, E.obj (pt D l c) →+ E'.M ((c, .star _), .star _), ι = fun c => C.ι ((c, .star _), .star _) := ⟨_, rfl⟩
  have ue (c l l' h x) : up ((E.cx m β).comap byLev) ((c, .star _), .star _) l l' h x = E.map (arr h le_rfl 1) x :=
    (congrArg (· • E.map (arr h le_rfl 1) x) β.map_one).trans (one_smul ..)
  have nat {c l l'} (h : l ≤ l') (x) : ι c l' (E.map (arr h le_rfl 1) x) = ι c l x := by rw [← ue, hι]; exact (hC ((c, .star _), .star _)).1.nat h x
  have ex (c n) : ∃ π : _ →+ _, ∀ l x, π (ι c l x) = q c l n x := hι ▸ (hC ((c, .star _), .star _)).1.desc (fun l => q c l n) fun l l' h x => by
    rw [ue]
    refine ext (T.is _) ((q c l' n).comp (E.map (arr h le_rfl 1)).toAddMonoidHom) (q c l n) (fun k y v => ?_) x
    rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, T.nat]
    obtain rfl | ne := eq_or_ne k n
    · rw [q1, q1, lev]
    · rw [q0 _ _ _ _ ne, q0 _ _ _ _ ne]
  choose π hπ using ex
  have mem (c n y) : y ∈ DifferentialGrading.X n ↔ ∃ l, ∃ x ∈ DifferentialGrading.X n, ι c l x = y := hι ▸ (hC _).2 n y
  have hd (c l x) : d (ι c l x) = ι c l (d x) := hι ▸ (C.isHom ((c, .star _), .star _) l).comm x
  have ext' {c} {W : Type} [AddCommGroup W] (u w : _ →+ W) (e : ∀ l n y v, u (ι c l (T.b _ n (one f n y) v)) = w (ι c l (T.b _ n (one f n y) v))) (y) : u y = w y := by
    obtain ⟨l, x, rfl⟩ : ∃ l x, ι c l x = y := hι ▸ C.surj _ y
    exact ext (T.is _) (u.comp (ι c l)) (w.comp (ι c l)) (e l) x
  refine ⟨E', C, fun c i => π c _, fun c => ⟨fun i => ?_, fun i z => ?_, fun i y h z => ?_, fun n lt y h => ?_⟩, fun {c c'} h t b μ e i => ?_⟩
  · have key (n n') (e : n + 1 = n') := ext' (((((OperatorCalculus.tens g).cx.obj P).d n n').hom.lTensor (M c)).toAddMonoidHom.comp (π c n)) ((π c n').comp d) fun l k y v => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hd, hπ, hπ]
      obtain rfl | ne := eq_or_ne k n
      · rw [d_eq (T.is _) e, q1, q1]; rfl
      · rw [d_eq (T.is _) rfl, q0 _ _ _ _ ne, q0 _ _ _ _ (by omega), map_zero]
    exact key (-a - (i + 1 : ℕ)) (-a - i) (by omega)
  · obtain ⟨γ, hγ, -⟩ := exists_basis g (Module.Free.chooseBasis R (P.X (-a - i)))
    obtain ⟨w, rfl⟩ := eq_repr_basis_right (M := M c) γ z
    refine AddSubgroup.sum_mem ((DifferentialGrading.X (i + a : ℕ)).map (π c (-a - i))) fun s _ => ?_
    obtain ⟨l, v, e⟩ := surj c (w s)
    dsimp only
    rw [← e, hγ, ← q1, ← hπ, show ((i + a : ℕ) : ℤ) = -(-a - i) by omega]
    exact ⟨_, (mem ..).2 ⟨l, _, (T.is _).deg .., rfl⟩, rfl⟩
  · obtain ⟨γ, hγ, -⟩ := exists_basis g (Module.Free.chooseBasis R (P.X (-a - i)))
    obtain ⟨l, x, hx, rfl⟩ := (mem ..).1 h
    obtain ⟨v, rfl⟩ := span (T.is _) (Module.Free.chooseBasis R (P.X (-a - i))) hx (by omega)
    obtain ⟨l', le, k⟩ := ker c l
    replace z := (hπ ..).symm.trans z
    simp only [map_sum, q1, ← hγ] at z
    have := sum_tmul_basis_right_eq_zero γ (Finsupp.equivFunOnFinite.symm fun s => r c l (v s)) (by rw [Finsupp.sum_fintype]; exacts [z, fun _ => zero_tmul ..])
    rw [map_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [← nat le, T.nat, k _ (DFunLike.congr_fun this s), map_zero, map_zero]
  · obtain ⟨l, x, hx, rfl⟩ := (mem ..).1 h
    have := top (-n) (by omega)
    obtain ⟨v, rfl⟩ := span (T.is _) (Module.Basis.empty (ι := Empty) (P.X (-n))) hx (by omega)
    rw [Fintype.sum_empty, map_zero]
  · refine ext' ((π c' _).comp (E'.map _)) ((μ.rTensor _).toAddMonoidHom.comp (π c (-a - i))) fun l k y v => ?_
    have n (x) : E'.map (i := ((c, .star _), .star _)) (j := ((c', .star _), .star _)) ((homOfLE h, t), b) (ι c l x) = ι c' l (β b • E.map (arr le_rfl h t) x) := by
      rw [hι]; exact (C.nat _ le_rfl _).symm
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, n, hπ, hπ, T.nat, ← map_smul]
    obtain rfl | ne := eq_or_ne k (-a - i)
    · rw [q1, q1, e]; rfl
    · rw [q0 _ _ _ _ ne, q0 _ _ _ _ ne, map_zero]

end ArtinAllFields.SphereSpectrum.Lim.ComplexColimit
