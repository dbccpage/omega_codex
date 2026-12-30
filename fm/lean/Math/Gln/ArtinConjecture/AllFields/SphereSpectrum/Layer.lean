import Gln.ArtinConjecture.AllFields.SphereSpectrum.ZetaOperatorDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.BrauerQuotientChains
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

section
variable {D : Type} [CommGroup D]

instance Mean.groupRing : Mean p (MonoidAlgebra k D) :=
  .ofInj (A := D → k) (fun v => .ofCoeff (.onFinset (v 0).coeff.support (fun x => mean fun i => (v i).coeff x)
    fun _ n => Finsupp.mem_support_iff.2 fun z => n (mean_eq_zero 0 z))) (.mk' (fun a => a.coeff) fun _ _ => rfl)
    (fun _ _ e => by ext x; exact congrFun e x) fun _ => rfl

@[simp] theorem coeff_mean (v : Fin p → MonoidAlgebra k D) (x) : (mean v).coeff x = mean fun i => (v i).coeff x := rfl

theorem isMean_single {Q : Type} (x : D) : IsMean₂ p fun (a : k) (w : Q → MonoidAlgebra k D) => MonoidAlgebra.single x a • w := fun v w => by
  ext q y
  simpa using IsMean₂.mul v fun i => (w i q).coeff (x⁻¹ * y)
end

section
variable {K R G J B α : Type} [Field K] [NumberField K] [CommRing R] [Group G] [MulSemiringAction G K] [SmallCategory J] [CommGroup B]
  {X : Side p K} {S : Set (Pl K)} {W : J → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)]

theorem map_smul_fn {Γ I A A' : Type} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] {Φ : Sys R Γ I A} {Ψ : Sys R Γ I A'} {q π f} (r : R)
    (m : Φ.IsMap Ψ q π f) (m' : Φ.IsMap Ψ q π fun a => r • f a) (x) : Φ.map Ψ π (fun a => r • f a) x = r • Φ.map Ψ π f x := by
  refine Sys.Ch.ind' (by simp) (fun s n a h => ?_) (by simp +contextual) x
  rw [m.map_of h, m'.map_of h, (Ψ.isCo_of.lin _).smul _ _ (m.sub s n a h)]

theorem quasiIso_srcSys_map_fst {W : Type} [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) :
    IsQuasiIsomorphism ((srcSys G X (coef S (cong p K N) π)).map (X.sys (coef S (cong p K N) π) .univ) Prod.fst id) := by
  have z {s f} (h : f ∈ (X.sys (coef S (cong p K N) π) .univ).null s) : f = 0 := funext fun a => h a fun _ _ => .inr (.inr trivial)
  refine (Sys.IsMap.isEquiv_of_inverse (q := id) (q' := id) (f' := id) (σ := fun v : SubspaceFlagVertex K N => (v, (1 : G))) ?_ ?_
    (Vals.valid_src (W := fun _ => W) (j := ()) X.valid_sys) X.valid_sys (fun _ => rfl) (fun _ => rfl) ?_ ?_).qis
  · exact ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, by rintro _ _ _ _ rfl; exact zero_mem _⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ => z⟩
  · exact fun _ _ _ m => ⟨rfl, m, id⟩
  · exact fun _ _ _ m => ⟨rfl, m, fun n => z n ▸ zero_mem _⟩

variable (X S) in
structure Vals.IsProj (V : Vals N K R G W) : Prop where
  src : ∀ j, Module.Projective R (srcSys G X (coef S (cong p K N) (V.π j))).Ch
  sys : ∀ j A, A = ∅ ∨ A = .univ → Module.Projective R (X.sys (coef S (cong p K N) (V.π j)) A).Ch

namespace Vals.HasMeans
variable [NeZero N] [Algebra (ZMod p) R] [∀ j, Mean p (W j)] {V : Vals N K R G W} {β : B →* R} (me : (V.scalars β).HasMeans p) (h : IsGalLev G X S)

theorem isMap_chains (A hA) : IsMap (𝟭 _) (me.layerChainDiagram h A hA).cx ((V.chains h A hA).cx p β) 0 fun _ x => x :=
  { IsMap.id (me.layerChainDiagram h A hA).cx with nat := fun φ => map_smul_fn (β φ.2) (h.isMap_sys (V.mem φ.1) hA) ((me.layerChainDiagram h A hA).isMap φ) }

theorem isMap_src : IsMap (𝟭 _) (me.sourceSystemDiagram h).cx ((V.src h).cx p β) 0 fun _ x => x :=
  { IsMap.id (me.sourceSystemDiagram h).cx with nat := fun φ => map_smul_fn (β φ.2) (h.isMap_src (V.mem φ.1)) ((me.sourceSystemDiagram h).isMap φ) }

variable [∀ j, Module (ZMod p) (W j)] [StableData p] [Stable p] (pr : V.IsProj X S)

abbrev obj (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ := by simp) : Pat.Obj p β J :=
  ⟨V.chains h A hA, fun j => pr.sys j A hA, ((me.layerChainDiagram h A hA).lift 1).target (me.isMap_chains h A hA) fun _ => quasiIso_id⟩

abbrev srcObj : Pat.Obj p β J := ⟨V.src h, pr.src, ((me.sourceSystemDiagram h).lift 1).target (me.isMap_src h) fun _ => quasiIso_id⟩

theorem sph_obj (A hA) : Sph (𝟭 _) ((me.layerChainDiagram h A hA).lift 1) (me.obj h pr A hA).lift 0 fun _ x => x :=
  StableData.Lift.sph_target _ (me.isMap_chains h A hA) fun _ => quasiIso_id

theorem sph_srcObj : Sph (𝟭 _) ((me.sourceSystemDiagram h).lift 1) (me.srcObj h pr).lift 0 fun _ x => x :=
  StableData.Lift.sph_target _ (me.isMap_src h) fun _ => quasiIso_id

omit [Fact p.Prime] in
theorem _root_.ArtinAllFields.SphereSpectrum.StableData.Sph.of_bijective {Y Y' Z : Cx p J} {a : Lift Y} {a' : Lift Y'} {b : Lift Z} {f} {g : ∀ j, Y'.M j → Z.M j}
    (h : Sph (𝟭 J) a a' 0 f) (bi : ∀ j, Function.Bijective (f j)) (k : Sph (𝟭 J) a b 0 fun j x => g j (f j x)) : Sph (𝟭 J) a' b 0 g :=
  h.cancel_source (fun j => h.isMap.quasiIso_of_bijective₂ (bi j))
    (h.isMap.of_surjective (v := 𝟭 J) Function.surjective_id inferInstance (fun j => (bi j).2) k.isMap) k

variable {h} in
def layer [Algebra ℤ_[p] R] {c : Ker N N K k} (Z : SphericalZetaLift h c) (ι : k →+* R) (la : α → (Af K)ˣ → R) (mι : ∀ j, IsMean₂ p fun (a : k) (w : W j) => ι a • w)
    (cl : ∀ a, IsClassFn S (la a)) (inv : ∀ a (σ : G) x, la a (ideleMap (gal K σ) x) = la a x) (ml : ∀ a j x, IsMean p fun w : W j => la a x • w) :
    Pat.Layer p β J α where
  R := me.srcObj h pr
  X := me.obj h pr .univ
  X' := me.obj h pr ∅
  π _ := Sys.map _ _ Prod.fst id
  ι _ := Sys.map _ _ id id
  Z a _ := eqZeta X S Z.f (fun s U => ι (Z.e s U)) (la a) _
  sph_π := (me.sph_srcObj h pr).of_bijective (fun _ => Function.bijective_id) ((me.sph_fst h).post (me.sph_obj h pr .univ (.inr rfl)) (add_zero 0) :)
  sph_ι := (me.sph_obj h pr _ _).of_bijective (fun _ => Function.bijective_id) ((me.sph_res h).post (me.sph_obj h pr ∅ (.inl rfl)) (add_zero 0) :)
  sph_Z a := (me.sph_srcObj h pr).of_bijective (fun _ => Function.bijective_id)
    ((Z.sph me ι (la a) (fun _ => mι _) (cl a) (inv a) fun _ => ml a _).post (me.sph_obj h pr ∅ (.inl rfl)) (add_zero 0) :)
  qis _ := quasiIso_srcSys_map_fst _
  z a _ := X.zeta S (fun s U => ι (c s U)) (la a) _
  isHom a _ := (Z.zeta ι _ _ (cl a)).1
  htpy a _ := (Z.zeta ι _ _ (cl a)).2

end Vals.HasMeans
end

namespace Stage
variable {n c₀ i : ℕ} [NeZero N] {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, NumberField (K k)] {X : ∀ k, Side p (K k)} {S : ∀ k, Set (Pl (K k))}
  {E D Q B C α : Type} [Preorder C] [CommGroup D] [CommGroup Q] [Finite Q] {ι : ∀ k, E → K k} {g : MulAut Q} {τ : ∀ k, Torus (K k) N →* D × Q}

theorem isProj {Y R : Type} [CommRing R] {la : ∀ i, (Af (K i))ˣ → Y} (T : Stage n X S ι g c₀ τ la) (l : i ≤ n) (U : Levels C g) (V : LatMap p B g n)
    (sm : SmithTheory.Smooth (S i) (τ i)) (χ : D →* Rˣ) : letI := T.act; (T.vals l U V χ).IsProj (X i) (S i) := by
  let _ := T.act
  have s (c) : SmithTheory.Smooth (S i) (T.θ l U c) := (IsLocallyConstant.iff_eventually_eq _).2 fun t => (IsLocallyConstant.eventually_eq sm t).mono fun u e =>
    congrArg (fun q : Pts p U i c => MulAction.toPermHom _ (Pts p U i c) q⁻¹) (a₁ := T.toPts l U c _) (a₂ := T.toPts l U c _)
      (Subtype.ext (congrArg (QuotientGroup.mk ∘ Prod.snd) e))
  have s' : SmithTheory.Smooth (S i) (χ.comp ((MonoidHom.fst _ _).comp (τ i))) := IsLocallyConstant.comp sm fun x => χ x.1
  refine ⟨fun j => (Vals.valid_src (W := fun c => Pts p U i c → R) (X i).valid_sys).projective fun _ _ => ?_,
    fun j _ => SmithTheory.projective_chains _ _ (T.galLev i l).1 (s _) s'⟩
  have := SmithTheory.projective_inducedCoefficientModule (X i) _ (T.galLev i l).1 (s j.1) s'
  exact .of_equiv (M := SmithTheory.inducedCoefficientModule (X i) (S i) (T.θ l U j.1) (χ.comp ((MonoidHom.fst _ _).comp (τ i))))
    (Submodule.quotEquivOfEqBot _ (Submodule.ker_subtype _)).symm

variable {la : ∀ i, (Af (K i))ˣ → α → k × D} (T : Stage n X S ι g c₀ τ la) (l : i ≤ n) (U : Levels C g) (V : LatMap p B g n)

omit [Finite Q] in
theorem hasMeans : letI := T.act; ((T.vals l U V (MonoidAlgebra.of k D).toHomUnits).scalars (Pat.mono D k)).HasMeans p :=
  letI := T.act
  Vals.HasMeans.scalars (V := T.vals l U V (MonoidAlgebra.of k D).toHomUnits) (β := Pat.mono D k) ⟨fun j => ⟨fun v m b t h a =>
    ((isMean_single (τ i (part (S i) ∘ t)).1).right (1 : k) fun r q => v r (a * part (S i) b) ((T.θ l U j.1 (part (S i) ∘ t)).symm q)).trans
      (congrArg mean (funext fun r => m r b t h a))⟩, fun _ _ => rfl⟩ fun _ b => (isMean_single b.1).right b.2.1

def toLayer [Algebra (ZMod p) k] [Algebra ℤ_[p] k] [StableData p] [Stable p] (sm : SmithTheory.Smooth (S i) (τ i)) (cl : IsClassFn (S i) (la i)) {c : Ker N N (K i) k}
    (Z : letI := T.act; SphericalZetaLift (T.galLev i l) c) : Pat.Layer p (Pat.mono D k) (C × SingleObj (GammaSpaceModel.LayerGroup B (p ^ i))) α :=
  letI := T.act
  (T.hasMeans l U V).layer (T.isProj l U V sm _) Z (algebraMap k _) (fun a x => .single (la i x a).2 (la i x a).1) (fun _ => isMean_single 1)
    (fun a => ⟨cl.smooth.comp fun y => MonoidAlgebra.single (y a).2 (y a).1, fun _ _ => by rw [cl.princ], fun _ _ u => by rw [cl.unram _ _ u]⟩)
    (fun a σ x => by rw [T.ideleFunction_gal_invariant i l]) fun _ _ _ => (isMean_single _).right _

end ArtinAllFields.SphereSpectrum.Stage
