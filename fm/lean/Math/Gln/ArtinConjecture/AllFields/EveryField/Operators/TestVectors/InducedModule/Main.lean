import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.Coefficients
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.Fubini
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.UniformSmoothness
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K R A₀ A B 𝒟 G M : Type} [Field K] [NumberField K] [CommRing R] [CommRing A₀] [CommRing A] [Algebra A₀ A] [Ring B] [Algebra R B]
  [AddCommGroup 𝒟] [Module A₀ 𝒟] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M] {X : Side p K} {S 𝔲 : Set (Pl K)}
  {L : At N G 𝔲} {J : Subgroup G} {σ H : G → B} {r : Representation A₀ (G × G) 𝒟} {v v' : 𝒟 →+ B} [NeZero N] {𝒜 : Set (Pos K)}
  {𝒟₀ : Type} [AddCommGroup 𝒟₀] {c : Ker N N K 𝒟₀} {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟₀} {ι : (Af K)ˣ → 𝒟₀ →+ 𝒟} {U : Subgroup (GA K N)} {S' : Set (Pl K)}
open Ind

variable (R X S L J σ 𝒜) in
abbrev Half : Type 1 := ∀ I : Ind R L J σ, (X.sys (I.src p S) 𝒜).Ch →ₗ[R] (X.sys (I.tgt p S) 𝒜).Ch

def Half.out (Y : Half R X S L J σ 𝒜) : IndOp R X S L J σ 𝒜 := fun I => Sys.map _ _ id I.out ∘ₗ Y I

variable (R X S L J σ r v 𝒜 c ι U S') in
def vecOp : IndOp R X S L J σ 𝒜 := Half.out fun I => op X S' 𝔲 U c (fun x => I.test r v (ι x)) _ _

variable (X S L J 𝒜 c ρ U S') in
structure Setup : Prop where
  sub : S ⊆ S'
  le : 𝔲 ⊆ S
  lvl : L.Lvl X S' J U
  hJ : Kron.IsTest .univ (J : Set G)
  supp : 𝒜 = ∅ ∨ 𝒜 = .univ
  ker : IsKer S' 𝔲 c ρ

section
variable {I I' : Ind R L J σ} (φ : I.V ⟶ I'.V) (e : ∀ b w, φ.hom (I.β b w) = I'.β b (φ.hom w))
include e

theorem isMap_tgt : (X.sys (I.tgt p S) 𝒜).IsMap (X.sys (I'.tgt p S) 𝒜) id id (φ.hom ∘ ·) := isMap_pt φ.hom.toLinearMap fun F ⟨h, C, c, z⟩ =>
  ⟨⟨fun a => (e _ _).symm.trans (congrArg φ.hom (h.one a)), fun g m k a => (congrArg φ.hom (h.away g m k a)).trans (Rep.hom_comm_apply φ _ _),
    fun j m a => (congrArg φ.hom (h.inc j m a)).trans (Rep.hom_comm_apply φ _ _)⟩, C, c, by simp +contextual [z]⟩

theorem test_map (x : 𝒟₀ →+ 𝒟) (f) : I'.test r v x (φ.hom ∘ f) = fun a => φ.hom.toLinearMap.toAddMonoidHom.comp (I.test r v x f a) := by
  ext a D
  refine .trans (finsum_congr fun q => ?_) (I.map_tr φ.hom _ _).symm
  rw [e]; exact congrArg _ (Rep.hom_comm_apply φ _ _).symm
end

theorem IndOp.Htpy.trans {Z Z' Z'' : IndOp R X S L J σ 𝒜} (a : Z.Htpy Z') (b : Z'.Htpy Z'') : Z.Htpy Z'' := by
  obtain ⟨h, n, a⟩ := a
  obtain ⟨k, m, b⟩ := b
  refine ⟨fun I => h I + k I, fun I I' φ e x => ?_, fun I => ⟨fun _ _ x => add_mem ((a I).1 x) ((b I).1 x), fun x => ?_⟩⟩
  · simp only [LinearMap.add_apply, map_add, n I I' φ e, m I I' φ e]
  · rw [← sub_add_sub_cancel _ (Z' I x), (a I).2, (b I).2, add_add_add_comm, ← map_add]; rfl

theorem integ_dens {μ : Set G → A} {ν : Set G → R} (d : Kron.IsDist .univ μ) (z : ν ∅ = 0) {f : G → A} (sm : IsLocallyConstant f) (ℓ : A →+ R)
    (e : ∀ U, Kron.IsTest .univ U → ν U = ℓ (integ μ (U.indicator f))) {φ : G → M} (s : IsSch .univ φ) :
    integ ν φ = vectorValuedIntegral₂ μ fun g => ((smulAddHom R M).flip (φ g)).comp (ℓ.comp (.mulLeft (f g))) := by
  have sc {w} (m : w ∈ s.finite.toFinset.erase 0) : IsSch .univ ((φ ⁻¹' {w}).indicator f) := by
    convert isSch_apply_of_locally_constant s (fun g x => if x = w then f g else 0) (by simp [(Finset.ne_of_mem_erase m).symm]) fun g _ => (sm.eventually_eq g).mono fun _ e => by rw [e] using 1
    ext; simp [Set.indicator_apply]
  rw [s.integ_eq z, ← Finset.sum_erase (a := 0) s.finite.toFinset (by simp)]
  refine (Finset.sum_congr rfl fun w m => (congrArg (· • w) (e _ (s.fibre (Finset.ne_of_mem_erase m)))).trans
    (map_integ_eq_vint d (sc m) (((smulAddHom R M).flip w).comp ℓ))).trans ?_
  rw [← vint_finset_sum d fun w m => (sc m).comp (fun a => (((smulAddHom R M).flip w).comp ℓ).comp ((smulAddHom A A).flip a)) (by simp)]
  congr 1; ext g a
  rw [Finset.sum_erase _ (by simp), Finset.sum_eq_single_of_mem (φ g) (by simp) fun w _ n => by simp [n.symm]]
  simp [mul_comm]

namespace Setup
section
variable (h : Setup X S L J 𝒜 c ρ U S')
include h

theorem isTest (hv : IsForm r J σ v ∧ IsCl X S' L r v ι ρ) (I : Ind R L J σ) : IsTest X S' 𝔲 U (fun x => I.test r v (ι x)) ρ (I.src p S) (I.tgt p S) :=
  Ind.isTest h.le h.hJ h.lvl h.sub hv.1 hv.2

theorem out (I : Ind R L J σ) : (X.sys (I.tgt p S) 𝒜).IsMap (X.sys (I.src p S) 𝒜) id id I.out := isMap_out h.le h.hJ h.supp

theorem isHom_out (I : Ind R L J σ) : IsHom 0 ((X.sys (I.tgt p S) 𝒜).map (X.sys (I.src p S) 𝒜) id I.out) :=
  (h.out I).isHom (valid_base fun _ => left_mem _) X.valid_sys

theorem nat_of {Y : Half R X S L J σ 𝒜} (k : ∀ (I I' : Ind R L J σ) (φ : I.V ⟶ I'.V), (∀ b w, φ.hom (I.β b w) = I'.β b (φ.hom w)) → ∀ s, ∀ f ∈ I.src p S,
    φ.hom ∘ f ∈ I'.src p S → Sys.map _ _ id (φ.hom ∘ ·) (Y I (Sys.of _ s f)) = Y I' (Sys.of _ s (φ.hom ∘ f))) : Y.out.Nat := fun I I' φ e x => by
  have a := Sh.isMap_sysOf X S (Sh.idRel N R S) φ (subset_refl 𝒜)
  induction x using Sys.Ch.ind with
  | add x y hx hy => simp only [map_add, hx, hy]
  | of s f m =>
    simp only [Half.out, LinearMap.comp_apply]
    rw [map_square (h.out I) a (isMap_tgt φ e) (h.out I') fun _ => map_out h.hJ φ, k I I' φ e s f m (map_mem a m), map_of a m]

theorem htpy_of {Y Y' Z : Half R X S L J σ 𝒜} (I) (dg : Deg 1 (Z I))
    (k : ∀ s, ∀ f ∈ I.src p S, Y I (Sys.of _ s f) - Y' I (Sys.of _ s f) = d (Z I (Sys.of _ s f)) + Z I (d (Sys.of _ s f))) :
    Deg 1 (Z.out I) ∧ ∀ x, Y.out I x - Y'.out I x = d (Z.out I x) + Z.out I (d x) := by
  refine ⟨fun n x m => by simpa [Half.out] using (h.isHom_out I).deg (dg m), fun x => ?_⟩
  induction x using Sys.Ch.ind with
  | add x y hx hy => simp only [map_add]; rw [add_sub_add_comm, hx, hy, add_add_add_comm]
  | of s f m =>
    simp only [Half.out, LinearMap.comp_apply]
    rw [← map_sub, k s f m, map_add, (h.isHom_out I).comm]

variable (hv : IsForm r J σ v ∧ IsCl X S' L r v ι ρ)
include hv

theorem nat : (vecOp R X S L J σ r v 𝒜 c ι U S').Nat := h.nat_of fun I I' φ e s f m m' => by
  rw [(h.isTest hv I).op_of h.supp h.ker m, (h.isTest hv I').op_of h.supp h.ker m']
  simp only [test_map φ e]
  exact (h.isTest hv I).natural h.ker m _ (Sys.map _ _ id (φ.hom ∘ ·)).toAddMonoidHom (by simp) fun _ _ => map_of (isMap_tgt φ e)

theorem linear (hv' : IsForm r J σ v' ∧ IsCl X S' L r v' ι ρ) (a : R) (I) :
    vecOp R X S L J σ r (a • v + v') 𝒜 c ι U S' I = a • vecOp R X S L J σ r v 𝒜 c ι U S' I + vecOp R X S L J σ r v' 𝒜 c ι U S' I := by
  simp only [vecOp, Half.out]
  rw [(h.isTest hv I).linear h.supp h.ker (h.isTest hv' I) (h.isTest ⟨hv.1.comb hv'.1 a, hv.2.comb hv'.2 a⟩ I) a fun f _ x => ?_, LinearMap.comp_add, LinearMap.comp_smul]
  have (D : 𝒟) : I.loc r (a • v + v') D = a • I.loc r v D + I.loc r v' D := by simp only [loc_eq, ← map_smul, ← map_add]; rfl
  ext; simp [test_apply, this]

end

theorem coeff (h : Setup X S (L.nat X) J 𝒜 c ρ U S') (hv : IsForm r J σ v ∧ IsCl X S' (L.nat X) r v ι ρ) {χ : Kˣ →* A} {la} (tw : IsTwFn S' χ la)
    (sm : IsLocallyConstant fun g x => la (x / (L.inc g).det)) {c₀ m m'} (hc : IsCoc S' ∅ c₀ (chi χ)) {ℓ : A →+ R} (sp : IsMu S' L J σ r v ι c c₀ la ℓ m m') :
    IndOp.Htpy (fun _ => op X S' ∅ (cong p K N) c₀ (coeffTest la ℓ .id) _ _) (vecOp R X S (L.nat X) J σ r v 𝒜 c ι U S') := by
  have dm := sp.dist
  have int := sp.int
  have T (I : Ind R (L.nat X) J σ) := isTest_coeffTest_le (X := X) (𝒮₁ := I.tgt p S) h.sub h.lvl.1.lev tw ℓ (I.β 1) left_mem
    (fun b F m => ⟨m.1.cut h.le (fun _ m => off_mono h.sub m.2) b, m.2.imp fun _ => .imp_right fun z a n => by simp [cutAt, z a n]⟩) (in_mem h.le h.hJ)
  have cv (I : Ind R (L.nat X) J σ) : IsConv X S' ∅ (I.src p S) (I.tgt p S) (coeffTest la ℓ (I.β 1)) (fun _ : Unit => 1) (fun _ => 1) 𝔲
      U (I.tgt p S) := by
    refine ⟨(h.isTest hv I).1, by simp, left_mem, (h.isTest hv I).cut, fun f m => by unfold hk; simpa, fun f m => ?_⟩
    obtain ⟨-, C, c, z⟩ := in_mem h.le h.hJ f m
    exact ⟨_, c.image (L.nat X).cont_inc.fst', fun x a n => AddMonoidHom.ext fun _ => smul_eq_zero_of_right _ (z a fun k => n ⟨_, k, by simp [At.kap, At.inc_loc]⟩)⟩
  choose Z dg eq ht using fun I => (T I).conv h.supp (cv I) hc
  refine ⟨Half.out Z, h.nat_of fun I I' φ k s f m m' => ?_, fun I => ?_⟩
  · rw [eq I s f m, eq I' s _ m']
    simp only [coeffTest_map _ ℓ (I.β 1) (I'.β 1) φ.hom.toLinearMap f (φ.hom ∘ f) fun _ => k _ _]
    exact (T I).conv_natural h.supp (cv I) hc.1 m _ (Sys.map _ _ id (φ.hom ∘ ·)).toAddMonoidHom (fun _ _ => rfl) fun _ _ => map_of (isMap_tgt φ k)
  refine (h.htpy_of (Y := fun I => (X.sys (I.tgt p S) 𝒜).map _ id (hk (R := R) (fun _ : Unit => 1) fun _ => 1) ∘ₗ
      op X S' ∅ (cong p K N) c₀ (coeffTest la ℓ (I.β 1)) _ _)
    (Y' := fun I => op X S' 𝔲 U c (fun x => I.test r v (ι x)) _ _) I (dg I) fun s f k => ?_).imp_right fun k x => ?_
  · rw [← ht I s f k, (h.isTest hv I).op_of h.supp h.ker k, ← (T I).split (cv I) L hc.dist h.ker.dist dm sp.box
      k (sm.comp fun la x => coeffTest la ℓ (I.β 1) x f) ((h.isTest hv I).isFn k) fun x hx b D => ?_]
    · refine congrArg (fun x => _ - trans X c₀ _ _ _ s x) ?_
      ext; simp
    obtain ⟨sc, E⟩ := I.loc_int int (f b)
    have (g : G) : f ((L.nat X).inc g * b) = I.act (((L.nat X).loc b)⁻¹ * g * ((L.nat X).loc b)⁻¹⁻¹)⁻¹ (f b) := by
      rw [← src_inc h.le k]; congr 1
      rw [Tr.eq_iff 𝔲]; simp [At.inc_loc, part_part, mul_assoc]
    rw [test_apply, E, int.integ sc]
    replace sc := isSchwartz_mul_left_right sc ((L.nat X).loc b)⁻¹ ((L.nat X).loc b)⁻¹⁻¹
    simp only [← this] at sc ⊢
    exact integ_dens (dm D) (int.dist _).empty ((sm.comp (· x))) ℓ (sp.eq x hx D) sc
  rw [← k]
  refine congrArg (· - _) ?_
  have T₀ := isTest_coeff_le X h.sub h.lvl.1.lev tw ℓ (Sh.indSub (Sh.idRel N R S) I.V)
  have i := isMap_pt (X := X) (A := 𝒜) (I.β 1) (in_mem (p := p) h.le h.hJ)
  have one : (hk (R := R) (W := I.V) (fun _ : Unit => 1) fun _ => (1 : GA K N)) = id := by ext; simp [hk]
  have j := isMap_hecke₂ (X := X) _ _ (cv I).maps h.supp
  simp only [Half.out, LinearMap.comp_apply]
  rw [← T₀.map_op (T I) h.supp hc.1 (I.β 1) (in_mem h.le h.hJ) (fun f _ => coeffTest_map _ ℓ _ _ _ f f fun _ => rfl) x]
  induction op X S' ∅ (cong p K N) c₀ (coeffTest la ℓ .id) (X.sys (I.src p S) 𝒜) (X.sys (I.src p S) 𝒜) x using Sys.Ch.ind with
  | add x y hx hy => simp only [map_add]; rw [← hx, ← hy]
  | of s f m =>
    rw [map_of i m, map_of j (map_mem i m), one, id, map_of (h.out I) (map_mem i m)]
    exact congrArg _ (funext fun a => (I.sum (f a)).symm.trans (by simp only [Ind.out, Function.comp, src_inc h.le m, Ind.act]))

end ArtinAllFields.EF.Op.TestVectors₂.Setup
