import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PushPull
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.Convolution
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.NaturalHomotopy
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N g : ℕ} [Fact p.Prime] {K R 𝒟 V W W' M M' : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup 𝒟] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [AddCommGroup M] [AddCommGroup M'] {X : Side p K} {S 𝔲 : Set (Pl K)} {U : Subgroup (GA K N)}
  {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟} {𝒮₂ : Submodule R (GA K N → V)} {𝒮₁ : Submodule R (GA K N → W)} {A : Set (Pos K)} {c : Ker N N K 𝒟}
  {t : Test N K 𝒟 V W} {f : GA K N → V} {s : List (SubspaceFlagVertex K N)} [NeZero N]

theorem IsKer.cup_map (hc : IsKer S 𝔲 c ρ) (L : W →+ W') (φ : M → M') {η : List (SubspaceFlagVertex K N) → _ → M} {η' : _ → _ → M'} (e : ∀ s, ∀ f ∈ 𝒮₁, φ (η s f) = η' s (L ∘ f))
    (r x) (m : x ∈ homValuedSchwartz 𝒟 S 𝒮₁) :
    φ (cup g (fun r => η (r.map forget)) (pairedIntegralPush c) r x) = cup g (fun r => η' (r.map forget)) (pairedIntegralPush c) r fun z => L.comp (x z) := by
  simp only [cup, hc.push_map m, e _ _ (hc.push_mem m _)]

variable {Q : Type} [Fintype Q] (w : Q → Module.End R W) (e : Q → GA K N)

def hk (f : GA K N → W) (a : GA K N) : W := ∑ i, w i (f (a * e i))

variable (𝒟) in
def post (w : Module.End R W) : Module.End R (𝒟 →+ W) := ⟨⟨w.toAddMonoidHom.comp, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

@[simp] theorem post_apply (w : Module.End R W) (x D) : post 𝒟 w x D = w (x D) := rfl

theorem isMap_hecke₂ {𝒮 : Submodule R (GA K N → W)} (m : ∀ f ∈ 𝒮₁, hk w e f ∈ 𝒮) (hA : A = ∅ ∨ A = .univ) : (X.sys 𝒮₁ A).IsMap (X.sys 𝒮 A) id id (hk w e) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => by ext; simp [hk, Finset.sum_add_distrib], fun _ _ _ => by ext; simp [hk, Finset.smul_sum]⟩,
    fun _ _ _ _ _ => by ext; simp [hk, mul_assoc], fun _ _ => m, fun s _ f _ z => mem_vanish.2 fun a al => Finset.sum_eq_zero fun i _ => by
      rw [List.map_id] at al
      rw [mem_vanish.1 z _ (fun F sh => by have := al F sh; unfold Side.Allows at this ⊢; generalize X.pos F a = x, X.pos F (a * e i) = y at this ⊢; obtain e | e := hA <;> simp_all), map_zero]⟩

variable (X c) in
def hConv (ℓ ℓ' : SubspaceFlagVertex K N → Pt N N K → Set (GA K N)) (η : List (SubspaceFlagVertex K N) → (GA K N → W) → M) : List (SubspaceFlagVertex K N) → (Pt N N K → 𝒟 →+ W) → M :=
  EndomorphismConvolution.hco (fib K N N) (dimX K N) (X.fund N N) ℓ ℓ' (fun i => post 𝒟 (w i)) (fun i z => (z.1 * e i, z.2)) (cup (dimX K N) (fun r => η (r.map forget)) (pairedIntegralPush c))

variable (X S 𝔲 t 𝒮₂ 𝒮₁) in
structure IsConv (𝔳 : Set (Pl K)) (U' : Subgroup (GA K N)) (𝒮 : Submodule R (GA K N → W)) : Prop where
  lvl : IsLvl X S 𝔳 U'
  le : 𝔲 ⊆ 𝔳
  target : ∀ g, ∀ f ∈ 𝒮, (fun a => f (g * a)) ∈ 𝒮
  cut : ∀ b, ∀ f ∈ 𝒮, cutAt (S \ 𝔳) U' b f ∈ 𝒮
  maps : ∀ f ∈ 𝒮₁, hk w e f ∈ 𝒮
  supp : ∀ f ∈ 𝒮₂, ∃ C, IsCompact C ∧ ∀ x a, part (𝔳 \ 𝔲) a ∉ C → t x f a = 0

namespace IsTest
variable {w e} (h : IsTest X S 𝔲 U t ρ 𝒮₂ 𝒮₁) (hA : A = ∅ ∨ A = .univ)
include h

theorem cup_isCo [Module R M] (hc : IsKer S 𝔲 c ρ) {η : _ → _ → M} (hη : (X.sys 𝒮₁ A).IsCo η) :
    (sys X S 𝔲 ρ 𝒮₁ A).IsCo (cup g (fun r => η (r.map forget)) (pairedIntegralPush c)) := hc.isCap.isCo (valid_sys h.target) h.valid₁ hη

theorem natural (hc : IsKer S 𝔲 c ρ) (m : f ∈ 𝒮₂) (L : W →+ W') (φ : M →+ M') {η : List (SubspaceFlagVertex K N) → _ → M} {η' : _ → _ → M'} (z : ∀ s, η s 0 = 0)
    (k : ∀ s, ∀ f ∈ 𝒮₁, φ (η s f) = η' s (L ∘ f)) :
    φ (trans X c g (lat X (S \ 𝔲) U) η s (corr X S 𝔲 (t · f))) = trans X c g (lat X (S \ 𝔲) U) η' s (corr X S 𝔲 fun x a => L.comp (t x f a)) := by
  have P := h.isPull (.inl rfl)
  have hf := (X.isFund N N).1
  refine (P.map_pull hf (s := s) m φ fun r => (congrArg (η _) (funext fun a => vint_const_zero (hc.dist _).empty)).trans (z _)).trans ?_
  rw [show (corr X S 𝔲 fun x a => L.comp (t x f a)) = _ from funext ((h.isFn m).testCorrespondence_map X L.compHom)]
  conv_lhs => rw [← List.map_id s]
  refine Fib.pull_eq_of_coef id fun u hu t r o => ?_
  simp only [Prod.map_id, List.map_id]
  rw [hc.cup_map L φ k _ _ (Ch.Pl.coef_sub P hf (s := s) m hu o).1]
  congr 1; ext; simp [Ch.Pl.coef]

include hA

theorem isCo [Module R M] (hc : IsKer S 𝔲 c ρ) {η : _ → _ → M} (hη : (X.sys 𝒮₁ A).IsCo η) :
    (X.sys 𝒮₂ A).IsCo fun s f => trans X c g (lat X (S \ 𝔲) U) η s (corr X S 𝔲 (t · f)) := (h.isPull hA).isCo_pull (X.isFund N N).1 (h.cup_isCo hc hη)

theorem op_of (hc : IsKer S 𝔲 c ρ) (m : f ∈ 𝒮₂) : op X S 𝔲 U c t (X.sys 𝒮₂ A) (X.sys 𝒮₁ A) (Sys.of _ s f) =
    trans X c (dimX K N) (lat X (S \ 𝔲) U) (X.sys 𝒮₁ A).of s (corr X S 𝔲 (t · f)) := (h.isCo hA hc (Sys.isCo_of _)).desc_of m

theorem op_eq (hc : IsKer S 𝔲 c ρ) : op X S 𝔲 U c t (X.sys 𝒮₂ A) (X.sys 𝒮₁ A) = (sys X S 𝔲 ρ 𝒮₁ A).cap _ forget (dimX K N) (pairedIntegralPush c) ∘ₗ
    (X.sys 𝒮₂ A).desc fun s f => (fib K N N).pull (dimX K N) (X.fund N N) (lat X (S \ 𝔲) U) (sys X S 𝔲 ρ 𝒮₁ A).of s (corr X S 𝔲 (t · f)) :=
  ((h.isPull hA).isCo (X.isFund N N).1 (h.cup_isCo hc (Sys.isCo_of _))).2

theorem isHom (hc : IsCoc S 𝔲 c ρ) : IsHom 0 (op X S 𝔲 U c t (X.sys 𝒮₂ A) (X.sys 𝒮₁ A)) := by
  have a := (h.isPull hA).isHom (X.isFund N N).1
  have b := (hc.isCocycle (A := A) (g := dimX K N)).isHom (valid_sys h.target) h.valid₁
  rw [h.op_eq hA hc.1]
  exact ⟨fun n x m => by simpa using b.deg (a.deg m), fun x => by simp only [LinearMap.comp_apply, b.comm, a.comm]⟩

theorem linear (hc : IsKer S 𝔲 c ρ) {t' t''} (h' : IsTest X S 𝔲 U t' ρ 𝒮₂ 𝒮₁) (h'' : IsTest X S 𝔲 U t'' ρ 𝒮₂ 𝒮₁) (r : R)
    (k : ∀ f ∈ 𝒮₂, ∀ x, t'' x f = r • t x f + t' x f) :
    op X S 𝔲 U c t'' (X.sys 𝒮₂ A) (X.sys 𝒮₁ A) = r • op X S 𝔲 U c t _ _ + op X S 𝔲 U c t' _ _ := Sys.hom_ext fun s _ f m => by
  have : corr X S 𝔲 (t'' · f) = r • corr X S 𝔲 (t · f) + corr X S 𝔲 (t' · f) := funext fun z => by
    simp only [k f m]
    exact (((h.isFn m).comp (r • ·) (smul_zero r)).corr_add_of_isFn X (h'.isFn m) z).trans (congrArg (· + _) ((h.isFn m).testCorrespondence_map X (smulAddHom R _ r) z))
  have L := Fib.pull_lin (𝔉 := fib K N N) (D := dimX K N) (f := X.fund N N) (ℓ := lat X (S \ 𝔲) U) (h.cup_isCo (A := A) (g := dimX K N) hc (Sys.isCo_of _)).lin s
  have a := (h.isPull hA).pullable (X.isFund N N).1 m
  rw [LinearMap.add_apply, LinearMap.smul_apply, h.op_of hA hc m, h'.op_of hA hc m, h''.op_of hA hc m, this, trans,
    L.add _ (Submodule.smul_mem _ r a) _ ((h'.isPull hA).pullable (X.isFund N N).1 m), L.smul r _ a]

theorem htpy {c' b} (hc : IsKer S 𝔲 c ρ) (hc' : IsKer S 𝔲 c' ρ) (hb : IsKer S 𝔲 b ρ) (k : ∀ r Y, Kron.IsTest (invOn N S) Y → c r Y - c' r Y = cob (b · Y) r) :
    ∃ H : (X.sys 𝒮₂ A).Ch →ₗ[R] (X.sys 𝒮₁ A).Ch, (Deg 1 H ∧ ∀ x, op X S 𝔲 U c t _ _ x - op X S 𝔲 U c' t _ _ x = d (H x) + H (d x)) ∧ ∀ s, ∀ f ∈ 𝒮₂,
      H (Sys.of _ s f) = ZetaCoefficients.sgn R (dimX K N - 1) (s.length - 1 + dimX K N) • trans X b (dimX K N - 1) (lat X (S \ 𝔲) U) (X.sys 𝒮₁ A).of s (corr X S 𝔲 (t · f)) := by
  have hf := (X.isFund N N).1
  have a := (h.isPull hA).isHom hf
  have v : (sys X S 𝔲 ρ 𝒮₁ A).Valid := valid_sys h.target
  have pos : 0 < dimX K N := Nat.mul_pos (Nat.mul_pos Fintype.card_pos (NeZero.pos N)) (NeZero.pos N)
  have E := ((h.isPull hA).isCo hf (h.cup_isCo (g := dimX K N - 1) hb (Sys.isCo_of _))).2
  rw [h.op_eq hA hc, h.op_eq hA hc']
  generalize ((X.sys 𝒮₂ A).desc fun s f => (fib K N N).pull (dimX K N) (X.fund N N) (lat X (S \ 𝔲) U) (sys X S 𝔲 ρ 𝒮₁ A).of s (corr X S 𝔲 (t · f))) = P at a E ⊢
  refine ⟨Sys.cap _ _ forget (dimX K N - 1) (pairedIntegralPush b) ∘ₗ Sys.scale _ (ZetaCoefficients.sgn R (dimX K N - 1)) ∘ₗ P, ⟨fun n x m => ?_, fun x => ?_⟩, fun s f m => ?_⟩ <;>
    simp only [LinearMap.comp_apply]
  · rw [Sys.scale_apply _ (a.deg m), show n + 1 = n + dimX K N + -(dimX K N - 1 : ℕ) by omega]
    exact hb.isCap.deg v h.valid₁ (v.isDifferentialGraded₂.smul_mem _ (a.deg m))
  · rw [← a.comm]
    induction P x using Sys.Ch.ind with
    | add x y hx hy => simp only [map_add]; rw [add_sub_add_comm, hx, hy, add_add_add_comm]
    | of r x m =>
      rw [← ZetaCoefficients.cap_htpy hb.isCap hc.isCap hc'.isCap v h.valid₁ ?_ m, Nat.sub_add_cancel pos]
      refine fun _ r _ _ x m => mem_vanish.2 fun a _ => ?_
      rw [Pi.sub_apply, hb.cob_push m, ← vectorValuedIntegral_congr₂ (isSch_apply_of_mem_sch m a) (k _), vint_measure_sub (hc.dist _) (hc'.dist _) (isSch_apply_of_mem_sch m a)]
      exact sub_self _
  · rw [Sys.scale_apply _ (a.deg (Sys.of_mem (n := s.length - 1) (by simp))), map_smul]
    exact congrArg _ ((LinearMap.congr_fun E _).symm.trans ((h.isCo hA hb (Sys.isCo_of _)).desc_of m))

variable {𝔳 : Set (Pl K)} {U' : Subgroup (GA K N)} {𝒮 : Submodule R (GA K N → W)} (cv : IsConv X S 𝔲 𝒮₂ 𝒮₁ t w e 𝔳 U' 𝒮)
include cv

omit hA in
theorem conv_fin (m : f ∈ 𝒮₂) (j l) (e : GA K N) :
    (lat X (S \ 𝔳) U' j '' {z | corr X S 𝔲 (t · f) (z.1 * e, z.2) ≠ 0 ∧ lat X (S \ 𝔲) U j (z.1 * e, z.2) = l}).Finite := by
  obtain n | cl := em' (IsCompact l)
  · exact Set.finite_empty.subset fun _ ⟨z, k, _⟩ => n (by rw [← k.2]; exact h.compact.smul _)
  obtain ⟨C, c, hC⟩ := cv.supp f m
  refine (finite_cosets cv.lvl.isOpen (cl.mul (c.image ((continuous_const_mul (part (𝔳 \ 𝔲) (X.emb j.g))⁻¹).mul_const (part (S \ 𝔳)ᶜ e)⁻¹)))).subset ?_
  rintro _ ⟨⟨a, y⟩, ⟨n, rfl⟩, rfl⟩
  obtain ⟨g, r⟩ := exists_rel (y := y) h.lev.finite (mem_invOn_of_corr_ne_zero n)
  obtain ⟨o, ho⟩ : ∃ o, part (𝔳 \ 𝔲) (mix S (X.nat (gOf (S \ 𝔲) y) * (a * e), o)) ∈ C := by
    by_contra! z
    exact n (by simp only [corr, term, hC _ _ (z _), smul_zero, finsum_zero, ite_self])
  refine ⟨_, Set.mul_mem_mul (Set.smul_mem_smul_set U.one_mem) (Set.mem_image_of_mem _ ho), congrArg (fun b : GA K N => b • (U' : Set (GA K N))) ?_⟩
  simp only [gOf_eq r Set.diff_subset, X.nat_part]
  generalize X.nat g = g, X.emb j.g = k
  refine ga_ext fun v => ?_
  by_cases hv : v ∈ 𝔳
  · by_cases hu : v ∈ 𝔲 <;> simp [hv, hu, cv.lvl.le hv, mul_assoc]
  · by_cases hS : v ∈ S <;> simp [hv, mt (@cv.le v) hv, hS, mul_assoc]

theorem data : EndomorphismConvolution.Data (fib K N N) X.latAct X.good (X.sys 𝒮₂ A) (sys X S 𝔲 ρ 𝒮₁ A) (sys X S 𝔲 ρ 𝒮 A) (mv X 𝔲) (fun f => corr X S 𝔲 (t · f))
    (lat X (S \ 𝔲) U) (lat X (S \ 𝔳) U') (fun i => post 𝒟 (w i)) (fun i z => (z.1 * e i, z.2)) {z | z.2 ∈ invOn N S} where
  pull := h.isPull hA
  valid := valid_sys cv.target
  wt _ _ _ := rfl
  act := rfl
  ρ := rfl
  eqv _ _ _ _ := by simp only [sys, mv, mul_assoc]
  comm _ _ _ := by simp only [mv, mul_assoc]
  dom _ _ _ n := (mem_invOn_of_corr_ne_zero n :)
  lat j z m := ⟨cv.lvl.good _, fun γ => lat_mv X h.lev.finite (Set.diff_subset_diff_right cv.le) m γ j⟩
  fin j f m l i := h.conv_fin cv m j l (e i)
  sub _ x m := by
    refine ⟨?_, fun y D => ?_⟩
    · convert m.1.comp (fun v a => ∑ i, post 𝒟 (w i) (v (a * e i))) (by ext1; simp) using 3
      simp [EndomorphismConvolution.op]
    · convert cv.maps _ (m.2 y D) using 2
      simp [EndomorphismConvolution.op, hk]
  null _ x z _ := mem_vanish.2 fun y n => by simp [EndomorphismConvolution.op, fun y => mem_vanish.1 z y n]
  cut _ _ m _ := cv.lvl.cut_mem cv.cut m

theorem conv (hc : IsCoc S 𝔲 c ρ) : ∃ H : (X.sys 𝒮₂ A).Ch →ₗ[R] (X.sys 𝒮 A).Ch, Deg 1 H ∧ ∀ s, ∀ f ∈ 𝒮₂,
    H (Sys.of _ s f) = hConv X c w e (lat X (S \ 𝔲) U) (lat X (S \ 𝔳) U') (X.sys 𝒮 A).of s (corr X S 𝔲 (t · f)) ∧
    Sys.map _ _ id (hk w e) (op X S 𝔲 U c t (X.sys 𝒮₂ A) (X.sys 𝒮₁ A) (Sys.of _ s f)) -
      trans X c (dimX K N) (lat X (S \ 𝔳) U') (X.sys 𝒮 A).of s (fun z => ∑ i, post 𝒟 (w i) (corr X S 𝔲 (t · f) (z.1 * e i, z.2))) =
      d (H (Sys.of _ s f)) + H (d (Sys.of _ s f)) := by
  have hf := (X.isFund N N).1
  have D := h.data hA cv
  have v : (X.sys 𝒮 A).Valid := valid_base fun _ => cv.target _
  have co := (hc.isCap (g := dimX K N)).isCo D.valid v (Sys.isCo_of _)
  obtain ⟨dg, E⟩ := D.homotopy hf co (hc.isCocycle.isHom D.valid v)
  rw [add_neg_cancel, zero_add] at dg
  refine ⟨_, dg, fun s f m => ⟨(D.isCo hf co).desc_of m, .trans (congrArg₂ (· - ·) ?_ ?_) (E s f m)⟩⟩
  · rw [h.op_of hA hc.1 m, trans, D.pull.map_pull hf (s := s) m _ fun r => ((h.cup_isCo hc.1 (Sys.isCo_of _)).lin r).zero]
    refine D.pull.pull_congr hf (s := s) m fun r _ _ x m => ?_
    simp only [cup]
    rw [(isMap_hecke₂ w e cv.maps hA).map_of (hc.push_mem m _), List.map_id]
    congr 1; ext a
    simp only [hk, pairedIntegralPush, EndomorphismConvolution.op, EndomorphismConvolution.tot_apply]
    rw [vint_finset_sum (hc.dist _) fun i _ => (isSch_apply_of_mem_sch m _).comp (post 𝒟 (w i) • ·) (smul_zero _)]
    exact Finset.sum_congr rfl fun i _ => (vint_addMonoidHom_comp (hc.dist _) (isSch_apply_of_mem_sch m _) (w i).toAddMonoidHom).symm
  · unfold trans; congr 1; ext1; simp [EndomorphismConvolution.op]

theorem conv_natural [Module R W'] (hc : IsKer S 𝔲 c ρ) (m : f ∈ 𝒮₂) (L : W →+ W') (φ : (X.sys 𝒮 A).Ch →+ M') {η' : _ → _ → M'} {w' : Q → Module.End R W'}
    (hw : ∀ i x, L (w i x) = w' i (L x)) (k : ∀ s, ∀ f ∈ 𝒮, φ (Sys.of _ s f) = η' s (L ∘ f)) :
    φ (hConv X c w e (lat X (S \ 𝔲) U) (lat X (S \ 𝔳) U') (X.sys 𝒮 A).of s (corr X S 𝔲 (t · f))) =
      hConv X c w' e (lat X (S \ 𝔲) U) (lat X (S \ 𝔳) U') η' s (corr X S 𝔲 fun x a => L.comp (t x f a)) := by
  have D := h.data hA cv
  rw [show (corr X S 𝔲 fun x a => L.comp (t x f a)) = _ from funext ((h.isFn m).testCorrespondence_map X L.compHom)]
  exact D.natural (X.isFund N N).1 (hc.isCap.isCo D.valid (valid_base fun _ => cv.target _) (Sys.isCo_of _)) φ _ (s := s) m L.compHom
    (fun i x => AddMonoidHom.ext fun _ => hw i _) (hc.cup_map L φ k)

end ArtinAllFields.EF.Op.TestVectors₂.IsTest
