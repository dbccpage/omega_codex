import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Rich
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Roots
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Tuples
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open RankInduction₂.Fr hiding const
open scoped PowerSeries
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W Λ A R C O : Type} [CommRing R] [IsCNL R] [CommRing C] [IsCNL C] [CommRing W]

def omap (f : R →+* C) [IsLocalHom f] : OO R →+* OO C := UltraRing.map (UltraRing.map f)
instance (f : R →+* C) [IsLocalHom f] : IsLocalHom (omap f) := inferInstanceAs (IsLocalHom (UltraRing.map (UltraRing.map f)))
theorem omap_limO_eq_limO_comp (f : R →+* C) [IsLocalHom f] (c) : omap f (ultraLimitHom R c) = ultraLimitHom C (f ∘ c) := rfl

theorem lim_mem_pow {c} {e : ℕ} : ultraLimitHom R c ∈ maximalIdeal _ ^ e ↔ ∀ᶠ i in StageUltrafilter₃, c i ∈ maximalIdeal R ^ e :=
  (UltraRing.mk_mem_pow (A := UltraRing R)).trans ((eventually_congr (.of_forall fun _ => UltraRing.mk_mem_pow)).trans (Pat.eventually_stageUltrafilter_iff (P := (c · ∈ maximalIdeal R ^ e))).symm)

local instance (priority := 50) algebraOOOfLocalHom [IsCNL W] [Algebra W R] [IsLocalHom (algebraMap W R)] : Algebra (OO W) (OO R) := (omap (algebraMap W R)).toAlgebra
local instance isLocalHom_algebraMap_OO [IsCNL W] [Algebra W R] [IsLocalHom (algebraMap W R)] : IsLocalHom (algebraMap (OO W) (OO R)) := inferInstanceAs (IsLocalHom (omap _))

theorem exists_lev (𝔫 : Sh.Num F) {X : F.Lev} (fx : ∀ w ∈ X, w.IsFixed) {s} (fin : Set.Finite s) : ∃ T, Mod X T ∧ s ⊆ 𝔫.lev T 0 := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨X, ⟨le_rfl, fx⟩, Set.empty_subset _⟩
  | @insert w s _ _ ih =>
    obtain ⟨T, m, le⟩ := ih
    obtain ⟨v, rfl⟩ := Sh.FieldType₂.under_surjective 𝔫.fld w
    refine ⟨T.add (.ofQ p v), ⟨m.le.trans (T.le_add _), ?_⟩, Set.insert_subset ⟨_, (Fld.Lev.prime_mem_primes _).2 (T.mem_add_self _), 𝔫.gen_const v 0⟩
      (le.trans (by apply 𝔫.lev_mono; exact T.le_add _))⟩
    rintro w (h | ⟨a, -, rfl⟩)
    exacts [m.fixed w h, ⟨v.char, (Place.char_smul _ _).trans (Place.char_ofSeq _)⟩]

variable [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S T : F.Lev} {P : Rep p n A} {𝔞 : Ideal A}
  {X : Set (Place p)} {Q : GPt F n A⟦X⟧} [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [Algebra W R] [IsLocalHom (algebraMap W R)] [Algebra W C] [IsLocalHom (algebraMap W C)]

theorem of_seqs (fx : ∀ w ∈ 𝔬.X, w.IsFixed) {G : ThetaCoefficientIndex F → Prop} (h : ∀ c, 𝔬.patchedTheta.IsSeq T c → ∃ m, G (c m)) : ∃ S₀, Mod 𝔬.X S₀ ∧ ∀ c, Mod S₀ c.S → G c := by
  by_contra! k
  choose V hV le using fun m => exists_lev 𝔫 fx (𝔫.isLev T m).finite
  choose c hc bad using fun m => k _ (hV m)
  exact (h c (.of_forall fun m => ⟨⟨(hV m).le.trans (hc m).le, (hc m).fixed⟩, (le m).trans (by apply 𝔫.lev_mono; exact (hc m).le)⟩)).elim bad

def IsCusp [CommRing O] [IsCNL O] [Algebra ℤ_[p] O] [Algebra (Witt p) O] (P : Rep p n O) (Θ : Sys F O) : Prop :=
  ∃ δ : _ → (wildLev F).H →* Oˣ, Numbers δ P ∧ (∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O) ∧ 𝔬.patchedTheta.IsEig δ (P.rep F) Θ

section
variable [CommRing Λ] [IsCNL Λ] [Algebra (OO W) Λ] {U : GPt F n Λ}

theorem Along.omap {φ : A →+* R} {z : Λ →ₐ[OO W] (OO R)⟦X⟧} (h : Along U Q ((Fr.const R).comp φ) z) (f : R →+* C) [IsLocalHom f] (w : f.comp (algebraMap W R) = algebraMap W C) :
    ∃ y : Λ →ₐ[OO W] (OO C)⟦X⟧, Along U Q ((Fr.const C).comp (f.comp φ)) y ∧ ∀ r, y r = (z r).map (omap f) :=
  ⟨_, h.map (R' := OO C) ⟨TupleFiniteness.omap f, (Sh.Tot.ultralimit_surjective (A := W)).forall.2 fun c => congrArg (ultraLimitHom C) (funext fun i => RingHom.congr_fun w (c i))⟩
    (l := inferInstanceAs (IsLocalHom (TupleFiniteness.omap f))), fun _ => rfl⟩

theorem splits_diag {𝔣 : Frame W n T} {κ θ} (h : 𝔬.Splits 𝔣 κ (.span (.range U.t)) (fun i g => U.χ i g) θ) (fx : IsFixedField F.G) [IsArtinianRing C] [PComplete p C]
    (fin : (algebraMap W C).Finite) {x χ} (d : Diag (R := C) x χ) {z : Λ →ₐ[OO W] OO C} (l : IsLocalHom z) {b} (e : U.map z = diagPt b fun k g => Fr.const C (χ k g)) {c}
    (hc : 𝔬.patchedTheta.IsSeq T c) : z (θ (𝔬.patchedTheta.seq 𝔣 c)) = ultraLimitHom C fun k => (c k.2).of fun T =>
      glob (wildLev F) T (measureRingMap (algebraMap W C) κ) * ∏ i, tw (T.desc (χ i)) (measureRingMap (algebraMap W C) (𝔬.one W T)) := by
  obtain ⟨T', st⟩ : ∃ T', Stages T T' := by apply MC.exists_stages; exact fx
  refine h C _ z.toRingHom (fun _ => χ) T' fin ⟨l.1⟩ (Ideal.span_le.2 (Set.forall_mem_range.2 fun j => congrFun (congrArg GPt.t e) j)) (fun _ => z.commutes _) st
    (.of_forall fun m i => ⟨(d.has i).mono (wild_le _), d.one i, fun w a g b => (d.triv w a g b).2 i⟩) (fun i s a b => ?_) c hc
  refine ((congrArg (fun V => (V.x ⟨_, a⟩).y i i) e).trans (Matrix.diagonal_apply_eq _ i)).trans ?_
  beta_reduce
  rw [Fr.const, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, Sh.Tot.ultralimit_eq_zero_iff₂]
  exact fun _ => Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun _ => (d.terms fx i s a b).mono fun m e => by simp [e])
end

theorem exists_coeffs [IsCoef p W] [OverWitt p W] (inp : Inputs) (hn : 0 < n) (tu : IsTuple (wildLev F) P) (ne : 𝔞 ≠ ⊤) (base : F.IsBase (n + 1) X) (d : IsDisc P 𝔞 X S Q)
    (fx : ∀ w ∈ 𝔬.X, w.IsFixed) (φ : A →+* R) [IsLocalHom φ] [IsArtinianRing C] [PComplete p C] (f : R →+* C) [IsLocalHom f]
    (wf : f.comp (algebraMap W R) = algebraMap W C) (fin : (algebraMap W C).Finite) {x χ} (dg : Diag (R := C) x χ) (con : IsConst (OO W) X S Q (f.comp φ) (χ ·))
    {J : Type} [Finite J] [Nonempty J] {O : J → Type} [∀ a, CommRing (O a)] [∀ a, IsScal p (O a)] [∀ a, Algebra ℤ_[p] (O a)] [∀ a, Algebra (Witt p) (O a)]
    (m : ∀ a, R →+* O a) [∀ a, IsLocalHom (m a)] (wm : ∀ a, ((m a).comp (algebraMap W R)).comp (algebraMap (Witt p) W) = algebraMap _ _) (e : ℕ) :
    ∃ (Θ : ∀ a, Sys F (O a)) (κ : _), (∀ a, IsCusp 𝔬 (P.map ((m a).comp φ)) (Θ a)) ∧ IsUnit κ ∧ ∃ S₀, Mod 𝔬.X S₀ ∧ ∀ c : ThetaCoefficientIndex F, Mod S₀ c.S → ∃ r,
      (∀ a, m a r - c.of (Θ a) ∈ maximalIdeal _ ^ e) ∧ f r = c.of fun T => glob (wildLev F) T κ * ∏ i, tw (T.desc (χ i)) (measureRingMap (algebraMap W C) (𝔬.one W T)) := by
  obtain ⟨S₁, l₁, dp, con⟩ := con
  obtain ⟨T, l₂, Λ, _, _, _, _, _, _, _, U, 𝔰, u, on, fc⟩ := exists_sheet (OO W) inp hn base dp
  have : (Ideal.span (.range U.t)).IsPrime := by simpa using (fc .univ).1
  have := u.loc
  have : PComplete p Λ := .of_mem (maximalIdeal _) u.pt.p_mem
  obtain ⟨𝔣⟩ : Nonempty (Frame W n T) := MC.nonempty_frame
  let _ (a) := ((m a).comp (algebraMap W R)).toAlgebra
  have lo (a) : IsLocalHom (algebraMap W (O a)) := RingHom.isLocalHom_comp _ _
  have sim (a) := simple_end 𝔣 𝔫 inp tu ne d u (l₁.trans l₂) on ((Fr.const (O a)).comp ((m a).comp φ))
  have s := (sim (Classical.arbitrary J)).1
  obtain ⟨θ, v, int⟩ := exists_normal (h := ((pointData U).hom (OO W)).toRingHom) s
  obtain ⟨κ, uκ, sp⟩ := on.splits 𝔬 inp s v (𝔯 := .span (.range U.t)) (Ideal.span_le.2 (Set.forall_mem_range.2 on.seed.t)) (fun j => Ideal.subset_span ⟨j, rfl⟩)
    ⟨fun j => .span (U.t '' {i | j ≤ i.1}), fun _ _ l => Ideal.span_mono (Set.image_mono fun _ => l.trans), Ideal.span_mono (Set.image_subset_range ..), (fc _).2.1,
      fun j => ⟨(fc _).1, fun i => ⟨not_imp_not.1 ((fc {i | j ≤ i.1}).2.2 i), fun h => Ideal.subset_span ⟨i, h, rfl⟩⟩⟩⟩
  obtain ⟨z, hz⟩ := exists_along ((Fr.const R).comp φ) d u (l₁.trans l₂)
  choose y hy ey using fun a => hz.omap (m a) rfl
  have := local_hom (O := OO W) (pointData_mem u.pt)
  choose δ Θ nb sm eig line using fun a => exists_line 𝔬 (h := ((pointData U).hom (OO W)).toRingHom) s v (algebraMap W (O a)) (wm a) (fun _ => rfl) (tu.toIsRep.map ((m a).comp φ))
    (g := (((P.dat F).map ((Fr.const (O a)).comp ((m a).comp φ))).hom (OO W)).toRingHom) (by rw [dat_map]; rfl) ((hy a).ker_le d ne u.pt) (sim a).2
  refine ⟨Θ, _, fun a => ⟨δ a, nb a, sm a, eig a⟩, uκ.map (measureRingMap (algebraMap W C)), of_seqs (T := T) 𝔬 fx fun c hc => ?_⟩
  replace int := int _ (𝔬.central hc)
  have near (a) : ∀ᶠ k in atTop, psum k (y a (θ (𝔬.patchedTheta.seq 𝔣 c))) - ultraLimitHom _ (fun i => (c i.2).of (Θ a)) ∈ maximalIdeal _ ^ e := by
    obtain ⟨x, w, a1, a2, a3⟩ := line a c hc
    exact psum_frac (u := (y a).toRingHom.comp _) ((hy a).near d ne u.pt) (int.map (y a).toRingHom) a1 ((map_mul (y a) _ _).symm.trans (congrArg (y a) a2)) a3 e
  obtain ⟨k, near⟩ := ((tendsto_add_atTop_nat 1).eventually (eventually_all.2 near)).exists
  obtain ⟨r, hr⟩ := Sh.Tot.ultralimit_surjective (A := R) (psum (k + 1) (z (θ (𝔬.patchedTheta.seq 𝔣 c))))
  simp only [ey, psum_map, ← hr, omap_limO_eq_limO_comp, ← map_sub, lim_mem_pow] at near
  obtain ⟨w, hw, ew⟩ := hz.omap f wf
  obtain ⟨z₀, l₀, e₀, con⟩ := con T l₂ Λ (OO C) U (Fr.const C) w u hw
  have eq := congrArg (psum (k + 1)) (con _ int)
  rw [psum_C, splits_diag 𝔬 sp tu.field fin dg l₀ e₀ hc, ew, psum_map, ← hr, omap_limO_eq_limO_comp, ← sub_eq_zero, ← map_sub, Sh.Tot.ultralimit_eq_zero_iff₂] at eq
  obtain ⟨N, nil⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal C).1 ‹_›
  obtain ⟨i, a, b⟩ := ((eventually_all.2 near).and (eq N)).exists
  exact ⟨i.2, r i, a, sub_eq_zero.1 (nil.le b)⟩

end ArtinAllFields.EF.MC.TupleFiniteness
