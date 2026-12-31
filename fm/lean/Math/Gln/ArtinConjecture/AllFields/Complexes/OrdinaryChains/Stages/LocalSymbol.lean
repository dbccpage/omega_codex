import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.StageDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.UnramifiedPlaces
noncomputable section
open scoped Classical
open ArtinSoluble NumberField Function Filter
open ArtinSoluble.C.Zeta (pl grp)
open ArtinSoluble.C.Zeta.ArtinReciprocity (pt D_eq)
namespace ArtinAllFields.StageFunctoriality
open Cx.Lc (evU)
variable {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]

theorem exists_extend {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {D : Subgroup G}
    (ψ : D →* A) (c : Continuous ψ) : ∃ f : G → A, IsLocallyConstant f ∧ ∀ d : D, f d = ψ d := by
  obtain ⟨O, o, h⟩ := isOpen_induced_iff.1 ((isOpen_discrete {1}).preimage c)
  obtain ⟨U, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (h.ge (map_one ψ))
  have k : FactorsThrough ψ fun d => (d.1 : G ⧸ U.toSubgroup) := fun a b e => by
    simpa [inv_mul_eq_one] using (Set.ext_iff.1 h (a⁻¹ * b)).1 (l (QuotientGroup.eq.1 e))
  exact ⟨_, (IsLocallyConstant.of_discrete (extend (fun d : D => (d.1 : G ⧸ U.toSubgroup)) ψ 1)).comp_continuous QuotientGroup.continuous_mk, k.extend_apply 1⟩

open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R CharactersWithLocalConditions AutomorphyLiftingStatement in
theorem exists_sep (x : WeilDeligneTheory.Pt) (n : ℕ) [NeZero n] {a : x.Kˣ} (h : ¬ ∃ b, b ^ n = a) : ∃ f : x.Kˣ →* rootsOfUnity n ℂ, IsLocallyConstant f ∧ f a ≠ 1 := by
  let P := (powMonoidHom n : x.Kˣ →* x.Kˣ).range
  let q := QuotientGroup.mk' P
  have := QuotientGroup.discreteTopology (N := P) (PolarisedDeformation.GreenbergWilesCohomology.IsPerfectModEll.pow_open x.v (NeZero.pos n))
  have t (y) : q y ^ n = 1 := (QuotientGroup.eq_one_iff (y ^ n)).2 ⟨y, rfl⟩
  obtain ⟨π, e⟩ : ∃ π : x.Kˣ, od π = 1 := ⟨weilReciprocityMap x ⟨_, (WeilDeligneTheory.weil.phi x).1⟩, by rw [ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, (WeilDeligneTheory.weil.phi x).2.1, neg_neg]⟩
  have : Finite (x.Kˣ ⧸ P) := Set.finite_univ_iff.1 <| (((isCompact_completionUnits x.v).image (QuotientGroup.continuous_mk (N := P))).finite_of_discrete.mul
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, t π⟩).finite_zpowers).subset <| QuotientGroup.forall_mk.2 fun y _ =>
      ⟨_, ⟨y * π ^ (-od y), show od _ = 0 by rw [completion_ord_mul, completion_ord_zpow, e]; ring, rfl⟩, _, ⟨od y, rfl⟩, by simp [q]⟩
  obtain ⟨φ, k⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (x.Kˣ ⧸ P) ℂ (a := q a) (mt (QuotientGroup.eq_one_iff a).1 h)
  let ψ := φ.codRestrict (rootsOfUnity n ℂ) (QuotientGroup.forall_mk.2 fun y => show φ (q y) ^ n = 1 by rw [← map_pow, t, map_one])
  exact ⟨ψ.comp q, (IsLocallyConstant.of_discrete ψ).comp_continuous QuotientGroup.continuous_mk, fun e => k (congrArg Subtype.val e)⟩

theorem evalUnits_surjective {K : Type} [Field K] [NumberField K] (v : Cx.Pl K) : Surjective (evU v) := fun y => by
  let f : v.adicCompletion K →* Cx.Af K := ⟨⟨RestrictedProduct.mulSingle (fun v : Cx.Pl K => v.adicCompletionIntegers K) v,
    RestrictedProduct.mulSingle_one ..⟩, RestrictedProduct.mulSingle_mul _ _⟩
  exact ⟨Units.map f y, Units.ext (Pi.mulSingle_eq_same (M := fun v : Cx.Pl K => v.adicCompletion K) v y.1)⟩

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {m : ℕ} {u : QPlace} {x y : (Cx.Af (F.StageField m))ˣ} {g g' : GQ}

def evalAtPlace₂ (u : QPlace) : (Cx.Af (F.StageField m))ˣ →* (pt (F.field m) u).Kˣ := evU (F.under m u)

def Sym (u : QPlace) (x : (Cx.Af (F.StageField m))ˣ) (g : GQ) : Prop := ∃ w : (pt (F.field m) u).W, w.1 = g ∧ WeilDeligneTheory.weilReciprocityMap _ w = evalAtPlace₂ u x

theorem sym_symbol (u x) : Sym u x (F.symbol m u x) := ⟨_, rfl, invFun_eq (WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity _ _)⟩
theorem sym_one : Sym u (1 : (Cx.Af (F.StageField m))ˣ) 1 := ⟨1, rfl, by rw [MonoidHom.map_one, MonoidHom.map_one]⟩

theorem exists_sym (h : g ∈ (pt (F.field m) u).W) : ∃ x : (Cx.Af (F.StageField m))ˣ, Sym u x g :=
  (evalUnits_surjective (F.under m u) (WeilDeligneTheory.weilReciprocityMap (pt (F.field m) u) ⟨g, h⟩)).imp fun _ e => ⟨⟨g, h⟩, rfl, e.symm⟩

namespace Sym
theorem mul : Sym u x g → Sym u y g' → Sym u (x * y) (g * g') := by
  rintro ⟨w, rfl, a⟩ ⟨w', rfl, b⟩; exact ⟨w * w', rfl, by rw [MonoidHom.map_mul, MonoidHom.map_mul, a, b]⟩

theorem congr (h : Sym u x g) (e : evU (F.under m u) x = evU (F.under m u) y) : Sym u y g := h.imp fun _ h => ⟨h.1, h.2.trans e⟩

theorem mem : Sym u x g → g ∈ u.D ⊓ grp (F.field m) := by rintro ⟨w, rfl, -⟩; exact (D_eq _ _).ge (WeilDeligneTheory.weilGroup_le_loc w.2)

theorem deg (h : Sym u x g) (n) : WeilDeligneTheory.IsDeg (F.field m) u.ideal g n ↔ Z.K.Ad.val (F.under m u) x.1 = WithZero.exp n := by
  obtain ⟨w, rfl, e⟩ := h
  have := WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity _ w
  rw [e] at this
  rw [show Z.K.Ad.val (F.under m u) x.1 = _ from this, WithZero.exp_inj]
  exact ⟨WeilDeligneTheory.weil.uniq (pt (F.field m) u) _ _, fun e => e ▸ WeilDeligneTheory.isDeg_deg w.2⟩

theorem inertia (h : Sym u x g) : g ∈ u.I ⊓ grp (F.field m) ↔ Z.K.Ad.val (F.under m u) x.1 = 1 := WeilDeligneTheory.isDeg_zero.symm.trans (h.deg 0)

theorem conj (h : Sym u x g) {s} (k : s ∈ grp (F.field m)) (e : F.under m (s • u) = F.under m u) : Sym (s • u) x (s * g * s⁻¹) := by
  obtain ⟨w, rfl, h⟩ := h
  have a : s * w * s⁻¹ ∈ WeilDeligneTheory.WW (F.field m) (s • u).ideal := (WeilDeligneTheory.weil.conj (pt (F.field m) u) s _ k).1.2 (by simpa [mul_assoc] using w.2)
  suffices ∀ v, v = pl (F.field m) u → ∀ o, WeilDeligneTheory.weilReciprocityMap ⟨F.field m, inferInstance, v, (s • u).ideal, (s • u).isMaximal, o⟩ ⟨_, a⟩ = evU (K := F.field m) v x from
    ⟨⟨_, a⟩, rfl, this _ e rfl⟩
  rintro _ rfl o
  exact (WeilDeligneTheory.F.rec_conj ClassFieldsTheory.classFieldTheory_of_reciprocity (pt (F.field m) u) _ (s • u).isMaximal o w ⟨_, a⟩ s k rfl rfl).trans h
end Sym

theorem toIdele [Finite A] {f : GQ → A} (c : IsLocallyConstant f) (h : ∀ a ∈ u.D ⊓ grp (F.field m), ∀ b ∈ u.D ⊓ grp (F.field m), f (a * b) = f a * f b) :
    ∃ χ : (Cx.Af (F.StageField m))ˣ →ₜ* A, ∀ x g, Sym u x g → χ x = f g := by
  rw [D_eq] at h
  obtain ⟨χ, c, e⟩ := C.Zeta.ArtinReciprocity.toK (pt (F.field m) u) (ψ := .mk' (f ·) fun a b => h a a.2 b b.2) (c.continuous.comp continuous_subtype_val)
  refine ⟨⟨χ.comp (evalAtPlace₂ u), c.comp (Cx.Lc.continuous_evalUnits (F.under m u))⟩, ?_⟩
  rintro x _ ⟨w, rfl, k⟩; exact (congrArg χ k).symm.trans (e w)

theorem Sym.sep (h : Sym u x g) (n : ℕ) [NeZero n] (k : ¬ ∃ b, b ^ n = evU (F.under m u) x) : ∃ f : GQ → rootsOfUnity n ℂ,
    (IsLocallyConstant f ∧ ∀ a ∈ u.D ⊓ grp (F.field m), ∀ b ∈ u.D ⊓ grp (F.field m), f (a * b) = f a * f b) ∧ f g ≠ 1 := by
  obtain ⟨χ, c, ne⟩ := exists_sep (pt (F.field m) u) n (a := evalAtPlace₂ u x) k
  obtain ⟨ψ, c, e⟩ := C.Zeta.ArtinReciprocity.ofK _ c.continuous
  obtain ⟨f, c, k⟩ := exists_extend ψ c
  obtain ⟨w, rfl, h⟩ := h
  rw [← h, ← e, ← k] at ne
  rw [D_eq]
  exact ⟨f, ⟨c, fun a ha b hb => by rw [k ⟨a, ha⟩, k ⟨b, hb⟩, ← ψ.map_mul, ← k]; rfl⟩, ne⟩

end ArtinAllFields.StageFunctoriality
